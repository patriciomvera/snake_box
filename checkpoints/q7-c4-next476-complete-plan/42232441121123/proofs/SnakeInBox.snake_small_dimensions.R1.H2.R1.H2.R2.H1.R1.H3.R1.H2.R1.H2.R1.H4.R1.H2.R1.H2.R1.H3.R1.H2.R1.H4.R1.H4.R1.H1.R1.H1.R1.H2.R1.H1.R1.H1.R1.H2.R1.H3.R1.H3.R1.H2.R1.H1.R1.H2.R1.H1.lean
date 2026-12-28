import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2475635 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362312790) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 121510599237829) (lf 3162383)) (node (lf 401425) (lf 12416508055) (lf 2883664) (lf 3359063)) (node (lf 50031738724379) (lf 4228358177) (lf 8389500973) (lf 3408255)) (node (lf 3422871587) (lf 129206509478091) (lf 9445818464107209818288) (lf 11274616849))) (node (node (node (lf 303109) (lf 136355548954736) (lf 303109) (lf 303109)) (lf 12685025453) (lf 119311441649815) (lf 3162395)) (node (lf 10403111059) (lf 16711622825) (lf 195720318058532) (lf 3539297)) (node (lf 981886983952629915) (lf 13624729795) (lf 69826572574799) (lf 14227767301)) (node (lf 1368103) (lf 13758980293) (lf 140754200232120) (lf 16644186232))) (node (node (lf 11342651529) (lf 11745452199) (lf 16711884953) (lf 3359035)) (node (lf 47830433718291) (lf 105015911211163) (lf 136904835915945) (lf 3285391)) (node (lf 14832345237) (lf 13893165251) (lf 140203907735759) (lf 17046683653)) (node (lf 31339370061861) (lf 14027448523) (lf 141304358756543) (lf 102265856147496))) (node (node (lf 647185) (lf 132503030833321) (lf 121510733455565) (lf 3227975)) (node (lf 18143619768341) (lf 1564735) (lf 16040943787) (lf 3424633)) (node (lf 12819095703) (lf 15638077637) (lf 1657386792662171728) (lf 14630469639)) (node (lf 8560118009301034123400) (lf 16174948559) (lf 3326211) (lf 136351925076026)))) (node (node (node (node (lf 1335429) (lf 131956025983066) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 120960776315028) (lf 3293455)) (node (lf 1450129) (lf 12349390998) (lf 23622975520) (lf 3490135)) (node (lf 10404368998033204142098) (lf 11806195463340117327904) (lf 131957302051020) (lf 3539327)) (node (lf 1351843) (lf 129207314800843) (lf 24830951474) (lf 14227767313))) (node (node (node (lf 1351813) (lf 139654620758136) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 118761685827734) (lf 3326245)) (node (lf 46731190509587) (lf 16711622809) (lf 196819494158374) (lf 3457381)) (node (lf 4093878299) (lf 46734412128323) (lf 61030076833839) (lf 14630469637)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 208915598770236) (lf 17046839422))) (node (node (lf 630801) (lf 16040452263) (lf 190221619183642) (lf 3350935)) (node (lf 87421443301523) (lf 103366643761306) (lf 16175145129) (lf 3408241)) (node (lf 2214846491) (lf 15503909063) (lf 140203773485231) (lf 1105937)) (node (lf 10920724719606218145800) (lf 13893198023) (lf 140754602934462) (lf 126455112319016))) (node (node (lf 1433745) (lf 3959840803) (lf 121510666272924) (lf 3244363)) (node (lf 10330428896601853558792) (lf 8523341871) (lf 7584194667) (lf 3539321)) (node (lf 2214846493) (lf 972891882010476680) (lf 1657386792527724592) (lf 15704342535)) (node (lf 58827831894059) (lf 6107603027) (lf 3482023) (lf 119860995244116)))) (node (node (node (node (lf 1597575) (lf 131956831289446) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 1761367) (lf 3277077)) (node (lf 1812111379) (lf 3825541145) (lf 1925315) (lf 3490139)) (node (lf 120407060603027) (lf 1441185969377509408) (lf 1957999) (lf 1089553)) (node (lf 1351717) (lf 1679437) (lf 25233924152) (lf 14630920282))) (node (node (lf 188423) (lf 3288719399) (lf 136903762043093) (lf 3457321)) (node (lf 10537312403) (lf 33539064487963) (lf 16040911047) (lf 3424615)) (node (lf 10478020867438799962132) (lf 14295802051) (lf 110621361578709332567638062) (lf 15704342533)) (node (lf 15503532199) (lf 8707854109071898132676) (lf 208915598770236) (lf 117657945423896))) (node (node (lf 1417361) (lf 3288719401) (lf 122610379350171) (lf 3506497)) (node (lf 118208171548823) (lf 4094124061) (lf 61030211084363) (lf 3539313)) (node (lf 4228112411) (lf 14027382981) (lf 9372026984762366017710) (lf 11274616839)) (node (lf 101716705222821) (lf 16040714439) (lf 17249059056) (lf 11275305000))) (node (node (lf 1695879) (lf 12684927125) (lf 122610245099679) (lf 3211601)) (node (lf 101715094462601) (lf 12819325087) (lf 7315742765) (lf 3391869)) (node (lf 270365) (lf 1044953874766004360) (lf 141303419347177) (lf 16643981319)) (node (lf 102816082665643) (lf 5839151171) (lf 3211529) (lf 136353669906516)))) (node (node (node (node (lf 873787397950718084) (lf 131957099724906) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 188022327394326) (lf 3375385)) (node (lf 5570224147) (lf 1515689) (lf 23891640388) (lf 3440993)) (node (lf 120409073901723) (lf 5033746499) (lf 62129856929839) (lf 11274616837)) (node (lf 11342749859) (lf 5436448837) (lf 141303956054201) (lf 15704662122))) (node (node (lf 1237127) (lf 7449600047) (lf 136903762043033) (lf 3457327)) (node (lf 14295441557) (lf 11584834534455803985946) (lf 1071984270166769830) (lf 3441003)) (node (lf 10805813397) (lf 56630687883331) (lf 132507192090799) (lf 16643981317)) (node (lf 8486285992611741450374) (lf 7449747535) (lf 25636626494) (lf 131951596797976))) (node (node (lf 1679533) (lf 7583703081) (lf 122060556427418) (lf 3227973)) (node (lf 14429642899) (lf 11658900734477227884572) (lf 1630363545428901930) (lf 3506547)) (node (lf 14966595743) (lf 14027382921) (lf 9372022478413690945710) (lf 14227767303)) (node (lf 128105521225897) (lf 7583965263) (lf 3195139) (lf 119859250413626))) (node (node (lf 927837191354318982) (lf 12617810068) (lf 140202699579551) (lf 3391829)) (node (lf 7969822186296669536392) (lf 17114325167) (lf 7584194637) (lf 3506557)) (node (lf 1335331) (lf 58829979607107) (lf 141303419314385) (lf 17046683655)) (node (lf 102816082649251) (lf 186922681647124) (lf 3244301) (lf 126458199326806))))) (node (node (node (node (node (lf 548899) (lf 139652339056726) (lf 548899) (lf 548899)) (lf 1417261) (lf 121510599237781) (lf 3211535)) (node (lf 663569) (lf 12819161239) (lf 2883616) (lf 3408215)) (node (lf 50031738740763) (lf 4228325409) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 3422904355) (lf 120410282221763) (lf 9445818464106941382832) (lf 11275477032))) (node (node (node (lf 565253) (lf 16107143280) (lf 565253) (lf 565253)) (lf 15906250925) (lf 122609976533143) (lf 3277083)) (node (lf 84672462880915) (lf 16711622809) (lf 1892455) (lf 3375461)) (node (lf 1286173) (lf 1630403) (lf 69826572574767) (lf 14228168788)) (node (lf 56627600613411) (lf 14832738507) (lf 136904768684216) (lf 1015825))) (node (node (lf 6198790635083801870468) (lf 12819226795) (lf 1117012018962530456) (lf 3391803)) (node (lf 47830836387863) (lf 104466222637226) (lf 15638257833) (lf 3309935)) (node (lf 14832607389) (lf 14430036163) (lf 140203907735727) (lf 17046741118)) (node (lf 26940786647049) (lf 14027448519) (lf 140203773386943) (lf 116559507521576))) (node (node (lf 647199) (lf 797232803100295312) (lf 121510733455517) (lf 3342663)) (node (lf 31337759301653) (lf 4228341807) (lf 15772246187) (lf 3449251)) (node (lf 14966579351) (lf 15638143173) (lf 1657386792662171696) (lf 14630838362)) (node (lf 8560118009301034107016) (lf 16174948557) (lf 3350935) (lf 12483264570)))) (node (node (node (node (lf 1597573) (lf 136354072559706) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 118761551593620) (lf 3326223)) (node (lf 1712273) (lf 104465954029718) (lf 1925351) (lf 3359067)) (node (lf 87421711769747) (lf 1441185969646010416) (lf 131957302050988) (lf 1105925)) (node (lf 11476983971) (lf 129207314768067) (lf 2039929) (lf 14228267092))) (node (node (node (lf 1613957) (lf 17046683772) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 999917878962077846) (lf 3211559)) (node (lf 46731190542357) (lf 136901614182553) (lf 1612349146650951718) (lf 3539301)) (node (lf 2214830101) (lf 5704818755) (lf 69826438291535) (lf 14630821978)) (node (lf 11342766243) (lf 14832738501) (lf 25502392380) (lf 92369177608216))) (node (node (lf 630829) (lf 16040583343) (lf 190221619118106) (lf 3408193)) (node (lf 10268893331) (lf 104466155389082) (lf 16712016041) (lf 3441009)) (node (lf 2214846487) (lf 118211393151171) (lf 140203773452495) (lf 1187975)) (node (lf 10920724719606218129416) (lf 14966972619) (lf 140203706269886) (lf 128654135607336))) (node (node (lf 1695889) (lf 3959840787) (lf 121510263619740) (lf 3293515)) (node (lf 10330428900450345598984) (lf 8523341855) (lf 68727060930667) (lf 3187075)) (node (lf 2214846489) (lf 1044949476048404616) (lf 141303419363565) (lf 15704580202)) (node (lf 58827831861283) (lf 5704933443) (lf 3514795) (lf 126458065109076)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 188022327492678) (lf 3227927)) (node (lf 3422724115) (lf 8120639529) (lf 1925283) (lf 3318163)) (node (lf 120409073885339) (lf 1441184869865881632) (lf 62129856929895) (lf 1187973)) (node (lf 2751766563) (lf 5436448843) (lf 25233924152) (lf 15435874321))) (node (node (lf 319495) (lf 7449485359) (lf 119311441764505) (lf 3195179)) (node (lf 117108525670547) (lf 34638576115755) (lf 16040911015) (lf 3457383)) (node (lf 10537361557) (lf 14295867589) (lf 132507192090855) (lf 15704563818)) (node (lf 11745419427) (lf 1695823) (lf 2089087) (lf 119856968712216))) (node (node (lf 1679505) (lf 7583703087) (lf 121510733373595) (lf 3522881)) (node (lf 14429659287) (lf 8389107771) (lf 1630363545496281162) (lf 3359091)) (node (lf 4228112407) (lf 14564253893) (lf 8855513644349823500462) (lf 11275395112)) (node (lf 97318121808009) (lf 16040845519) (lf 17249009904) (lf 139649252048936))) (node (node (lf 1433759) (lf 12617973924) (lf 140202699612367) (lf 3260753)) (node (lf 6789122479188201341064) (lf 17114325179) (lf 68726792478797) (lf 3416479)) (node (lf 270361) (lf 1663051) (lf 132507057856721) (lf 16644104312)) (node (lf 129204361732267) (lf 5839151123) (lf 3227913) (lf 14228095060)))) (node (node (node (node (lf 1089541) (lf 136355146301546) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 1540278906820018198) (lf 3408153)) (node (lf 3422773267) (lf 1515673) (lf 23891640356) (lf 3473761)) (node (lf 120409073868947) (lf 13356277955) (lf 69826572574823) (lf 11275378728)) (node (lf 11611185315) (lf 7315529805) (lf 136904835801273) (lf 16107044881))) (node (node (lf 1368199) (lf 91277957943850287122169894) (lf 16711885013) (lf 3309873)) (node (lf 14295474325) (lf 11584825526706189451290) (lf 136905372803303) (lf 3457387)) (node (lf 12684894365) (lf 56630687948871) (lf 140203907735783) (lf 16644087928)) (node (lf 1384489) (lf 5302214727) (lf 210015244632126) (lf 136349643374616))) (node (node (lf 918828892453732484) (lf 91882494582086001678942224) (lf 999920078253801626) (lf 3342661)) (node (lf 14429708439) (lf 12685107373) (lf 15906726091) (lf 3252619)) (node (lf 10671579287) (lf 15638143175) (lf 1974385) (lf 14228185172)) (node (lf 6789194545579406164104) (lf 7583965261) (lf 3219847) (lf 126456320278586))) (node (node (lf 1187857) (lf 103366442385556) (lf 1004422578034032798) (lf 3424597)) (node (lf 7969822190145161576584) (lf 17114325151) (lf 7584194605) (lf 3539325)) (node (lf 2617548835) (lf 12175256455500821782594) (lf 141303419314353) (lf 17046757502)) (node (lf 129205167055019) (lf 1531270608053633044) (lf 3260685) (lf 128657222615126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458467762266) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703019) (lf 121510330671253) (lf 3244303)) (node (lf 1187977) (lf 12752191654) (lf 23622975520) (lf 3424599)) (node (lf 50031738707987) (lf 4094107681) (lf 132507057873101) (lf 3473791)) (node (lf 11208532131) (lf 129207314784459) (lf 9445818463007429755056) (lf 12482723857))) (node (node (node (lf 1122437) (lf 139654083887216) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 122060287959238) (lf 3440925)) (node (lf 1220629) (lf 12416524441) (lf 196819964190790) (lf 3391845)) (node (lf 2214830107) (lf 1663171) (lf 69826438324327) (lf 14362001413)) (node (lf 56628003282983) (lf 15906480331) (lf 1153058409375531192) (lf 1187964))) (node (node (lf 237585) (lf 16040452267) (lf 1794139) (lf 3277117)) (node (lf 10256524826167014998022) (lf 104466222637210) (lf 16712081641) (lf 3342703)) (node (lf 8117414157133615939732) (lf 14430101703) (lf 140203773485287) (lf 139271)) (node (lf 10920724719606218145828) (lf 14966989007) (lf 140754603065566) (lf 117659019165736))) (node (node (lf 9961593105864873607174) (lf 1080961229026328720) (lf 121510666338508) (lf 3162443)) (node (lf 84626873552489231146975240) (lf 4228341791) (lf 1071986469458493610) (lf 3473785)) (node (lf 14966841503) (lf 15637979273) (lf 13577312605488510795824) (lf 15435874311)) (node (lf 1400875) (lf 1080978823360118928) (lf 3416479) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 14630748250) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 120960574849172) (lf 3178773)) (node (lf 1204243) (lf 12752044182) (lf 1892547) (lf 3391835)) (node (lf 120407194837147) (lf 1441185969646010400) (lf 130307833036972) (lf 1089543)) (node (lf 1368227) (lf 981897982156300482) (lf 3080313) (lf 14362484822))) (node (node (lf 1105927) (lf 1433647) (lf 122060220711062) (lf 3408169)) (node (lf 10182728842672787832836) (lf 1531963) (lf 15638257863) (lf 3359079)) (node (lf 4093911069) (lf 5704884293) (lf 69826438291503) (lf 15435874309)) (node (lf 11745435815) (lf 15906480325) (lf 208915598770236) (lf 102264782405656))) (node (node (lf 9887797121271134814212) (lf 8781505959783715651750) (lf 1558295504352788506) (lf 3440961)) (node (lf 118207768879251) (lf 1548349) (lf 1117024664621465768) (lf 3457393)) (node (lf 4228128799) (lf 127008023109831) (lf 140203773452463) (lf 10200743943)) (node (lf 97318121824421) (lf 16040714443) (lf 141304358969585) (lf 131952670539816))) (node (node (lf 1302663) (lf 1378133375235407890) (lf 122610245099727) (lf 3342667)) (node (lf 10330428900450345582600) (lf 11732696719070832476190) (lf 8389501035) (lf 3219847)) (node (lf 270367) (lf 1044953874094915720) (lf 141303419363561) (lf 16107044871)) (node (lf 10994520702001000833058) (lf 5704933395) (lf 3547567) (lf 128657088397396)))) (node (node (node (node (lf 1597587) (lf 15436054630) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 188022327492630) (lf 3277079)) (node (lf 1812127763) (lf 8120639513) (lf 128658297077922) (lf 3375457)) (node (lf 102815008776339) (lf 4765294659) (lf 69826572574827) (lf 10200743941)) (node (lf 3020234789) (lf 5167996997) (lf 25233924152) (lf 15436226662))) (node (node (lf 581639) (lf 4228243495) (lf 16711885015) (lf 3244331)) (node (lf 14295408787) (lf 11584834534455804051498) (lf 15503777959) (lf 3359083)) (node (lf 12684861595) (lf 954875284410613892) (lf 140203907735787) (lf 16107044869)) (node (lf 15503515811) (lf 5436465227) (lf 25636626542) (lf 126454038577176))) (node (node (lf 1417373) (lf 3288703017) (lf 122610245001371) (lf 3178821)) (node (lf 10671546515) (lf 8389107757) (lf 1630363545496281130) (lf 3391859)) (node (lf 10805829783) (lf 15637995717) (lf 9372026984762365821102) (lf 12482723847)) (node (lf 128105521160357) (lf 8781650092566125297862) (lf 3162371) (lf 116560715481146))) (node (node (lf 1695903) (lf 12617973908) (lf 140202699612319) (lf 3342673)) (node (lf 7969714099905612644488) (lf 140200551866543) (lf 68726792478765) (lf 3441021)) (node (lf 88521290514576) (lf 58829979623499) (lf 141303419347153) (lf 1015815)) (node (lf 102815948431523) (lf 1744981) (lf 3178765) (lf 139652204838996)))) (node (node (node (node (lf 73733) (lf 15704490090) (lf 73733) (lf 73733)) (lf 15906218155) (lf 122610110881991) (lf 3424537)) (node (lf 10134659219) (lf 2039993) (lf 23891312676) (lf 3490145)) (node (lf 837756402579759250) (lf 13624713411) (lf 62129856897103) (lf 12482723845)) (node (lf 11611218085) (lf 7315497029) (lf 140754200363224) (lf 16107315312))) (node (node (lf 1630343) (lf 11879702699) (lf 14564368537) (lf 3227955)) (node (lf 7822122132367603810436) (lf 105016045559979) (lf 16175145191) (lf 3342701)) (node (lf 14832378013) (lf 12027664488512300269574) (lf 132507192058063) (lf 1015813)) (node (lf 26940786663461) (lf 7449731147) (lf 141304358887647) (lf 10201563160))) (node (node (lf 253969) (lf 132503030849709) (lf 120960977551514) (lf 3162439)) (node (lf 7895918115861830975622) (lf 12685107357) (lf 15906726059) (lf 3375481)) (node (lf 12819095707) (lf 15637995657) (lf 62129856946257) (lf 14362001415)) (node (lf 8560118009301034123428) (lf 12396716465226540220432) (lf 3227907) (lf 128655343566906))) (node (node (lf 139273) (lf 12819308711) (lf 1144036915530023070) (lf 3473749)) (node (lf 7969822190145161560200) (lf 1144019321196232862) (lf 68727060930605) (lf 3359103)) (node (lf 2885984291) (lf 12175328513094859710530) (lf 9445818464107210014928) (lf 10200743953)) (node (lf 129205167022243) (lf 1531270608053633044) (lf 3293453) (lf 131955757547606))))) (node (node (node (node (node (lf 1204357) (lf 128657491050586) (lf 1204357) (lf 1204357)) (lf 3020251173) (lf 120960776315076) (lf 3260687)) (node (lf 1319057) (lf 12752191638) (lf 23622975520) (lf 3473751)) (node (lf 10404224882845128286226) (lf 4094042145) (lf 132507057873069) (lf 3506559)) (node (lf 11476967587) (lf 120410416439491) (lf 679987) (lf 12483436602))) (node (node (node (lf 1220741) (lf 16644014200) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 122060287959190) (lf 3309861)) (node (lf 46730922074131) (lf 16711622825) (lf 196819964190758) (lf 3424613)) (node (lf 1946378261) (lf 1613893) (lf 61030076833871) (lf 14362386518)) (node (lf 56628003266595) (lf 14027432133) (lf 25502392428) (lf 17046683665))) (node (node (lf 368657) (lf 12819226791) (lf 190221619183690) (lf 3277119)) (node (lf 10256777031044682629126) (lf 855787295844155546) (lf 136905372803241) (lf 3375473)) (node (lf 1302559) (lf 15503843527) (lf 140203773485263) (lf 1187847)) (node (lf 10920724715757726105608) (lf 16040730831) (lf 140754603065534) (lf 119858042454056))) (node (node (lf 1302673) (lf 1080961229026295952) (lf 121510666338460) (lf 3195211)) (node (lf 10330428900450345598996) (lf 8523341883) (lf 1941613) (lf 3506553)) (node (lf 1318945) (lf 1044953874766020804) (lf 1657386792661942320) (lf 15436144742)) (node (lf 58827831877675) (lf 5839167571) (lf 3449251) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 128658296356966) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 990910679573102740) (lf 3227925)) (node (lf 1543675923) (lf 1515577) (lf 1892515) (lf 3440987)) (node (lf 102814874558611) (lf 1441185969645944864) (lf 131957301805228) (lf 1187845)) (node (lf 1400995) (lf 1053955576194228418) (lf 25233924152) (lf 14630469649))) (node (node (lf 73735) (lf 3288719403) (lf 14564384981) (lf 3424553)) (node (lf 10268876947) (lf 33539064487979) (lf 15638257831) (lf 3408231)) (node (lf 4093878293) (lf 11953868503918561476612) (lf 110620845065368920025317422) (lf 15436128358)) (node (lf 127005338443943) (lf 15906611405) (lf 208915598770236) (lf 116558433779736))) (node (node (lf 1286289) (lf 1450033) (lf 122610379350219) (lf 3473729)) (node (lf 10671562903) (lf 4094124077) (lf 1925227) (lf 3482023)) (node (lf 2080595991) (lf 8486466157489704943750) (lf 9372026984762366017742) (lf 10201653272)) (node (lf 128105521160359) (lf 14966972615) (lf 17249059064) (lf 136350717116456))) (node (node (lf 1433735) (lf 12685090965) (lf 140202699612375) (lf 3178833)) (node (lf 119307280507029) (lf 12819325103) (lf 7315742797) (lf 3375485)) (node (lf 2214830105) (lf 1044953874766020744) (lf 141303419363537) (lf 16107233392)) (node (lf 96218878664867) (lf 6107619411) (lf 3383707) (lf 131955623329876)))) (node (node (node (node (lf 1597603) (lf 139653412798566) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 1540278906820018198) (lf 3326231)) (node (lf 3422740499) (lf 66524279021593) (lf 7315431461) (lf 3408225)) (node (lf 120407194820755) (lf 5033730115) (lf 62129856929871) (lf 10201636888)) (node (lf 10773096719422698307588) (lf 7315497035) (lf 141303956185273) (lf 15704342545))) (node (node (lf 1122439) (lf 7449468967) (lf 14564384921) (lf 3457325)) (node (lf 10537345173) (lf 11584834534455804051482) (lf 131407143297191) (lf 3391851)) (node (lf 14832345243) (lf 1630279) (lf 132507192090831) (lf 16107217008)) (node (lf 15503581351) (lf 5436465223) (lf 210015244632126) (lf 128653061865496))) (node (node (lf 1679517) (lf 7583703085) (lf 122060556427466) (lf 3195205)) (node (lf 118208171532435) (lf 8389107741) (lf 13355938164705535279146) (lf 3424627)) (node (lf 12819112095) (lf 14564335815) (lf 9372026984762097385646) (lf 12483354682)) (node (lf 101716705222793) (lf 1712209) (lf 3187075) (lf 117660227125306))) (node (node (lf 1695919) (lf 12349374612) (lf 140202699579599) (lf 3375445)) (node (lf 7969822190145161576596) (lf 140200551866527) (lf 8389533805) (lf 3473789)) (node (lf 88521290481808) (lf 58829979639883) (lf 141303419347121) (lf 1106044)) (node (lf 129205167038635) (lf 186922681647172) (lf 3195149) (lf 119861129461846)))) (node (node (node (node (lf 172037) (lf 139653681234026) (lf 172037) (lf 172037)) (lf 11879686309) (lf 122610110881943) (lf 3490073)) (node (lf 10403094675) (lf 12416524441) (lf 195720318058532) (lf 3514795)) (node (lf 981871590655615122) (lf 1614019) (lf 62129856897071) (lf 12483338298)) (node (lf 774711505958748292) (lf 14027432139) (lf 140754200363192) (lf 16643981329))) (node (node (lf 9739988966106397196292) (lf 12819243183) (lf 136903762026649) (lf 3277107)) (node (lf 1237015) (lf 105016045559963) (lf 16712016103) (lf 3162479)) (node (lf 12684861589) (lf 12027736546106338197510) (lf 132507192058031) (lf 1089660)) (node (lf 31338833174565) (lf 7449731143) (lf 141304358887615) (lf 139648178307096))) (node (node (lf 385041) (lf 132503030849705) (lf 122060489179290) (lf 3211591)) (node (lf 1253401) (lf 103916332482716) (lf 16040943819) (lf 3408249)) (node (lf 14966579355) (lf 14564335813) (lf 62129856716849) (lf 14362402902)) (node (lf 8560118005452542083208) (lf 14027448525) (lf 3260675) (lf 131953878499386))) (node (node (lf 270353) (lf 12819308695) (lf 1144036915261587614) (lf 3490133)) (node (lf 1269787) (lf 4228358201) (lf 8389501005) (lf 3383707)) (node (lf 3422855203) (lf 120410416455883) (lf 8892402629997261095088) (lf 10201735192)) (node (lf 837765199746654370) (lf 186922681532436) (lf 3326221) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2416c0b90815 0x1bfc36e482f866e 0x20c62c4858f0da6 0x169c419c5e70de9) (w 0x20de3018064906b 0x1942ec86ed0c05 0xd242124839800a 0x20f623984569077)) (q (w 0x1bac337483f8712 0x17bc36e858c9083 0x210642086009087 0x17d2422c1910935) (w 0x1402685d50dd6 0x12442498018908f 0x17562ea80049093 0x17da425c513094d))) (q (q (w 0x180c2edc04d0bb6 0x180e2f786768bef 0x10541fc884d8d02 0x21462f486a8909f) (w 0x172a429c11b08b1 0xfe242ac2f708f2 0x1b3c3594857814a 0x1a9437986de90b3)) (q (w 0x2176247801890b7 0x1e242fc5cd0b89 0x1bfc35a48618496 0x134a431c6ef0d6b) (w 0x13a426a486589da 0x15341e8807890cf 0x21861e8886090d3 0x21ae33286eb0ca9)))) (q (q (q (w 0x109a0f6c22f03d9 0x2d4204486d8862 0x21c637f86ac90df 0x10a2439c29d0511) (w 0xfa41fd4875885e 0x21e619d841290ef 0x1b6c330487b87de 0x21f637187028cc3)) (q (w 0xd2443a487f8d0a 0x12f429d84b89103 0x17bc36e85949107 0x19062f78640910b) (w 0x1272443c6cf0dc9 0x222636f85e50d4a 0x222e01180210b26 0x1b72446c46f0859))) (q (q (w 0x2246252888f90e2 0x1b74449c6ff0df9 0x225e15385a2912b 0x19f244cc6f30cf1) (w 0x19fa354c6a90d9e 0xa64144489b8bd6 0x227e44a8590913b 0x1794450c6df0b21)) (q (w 0x221c31846798cf2 0x8c00f8876910f 0x228e37986f090ef 0x16542d588a58dbe) (w 0x22a629d85c6914f 0x22ae236838908bd 0x16aa2f4c5e90c61 0xa74143463185a6))))) (q (q (q (q (w 0x7c1f383fa915b 0x1b1c2b148af8046 0x16d2458c6fd0bde 0x16e21dfc413077e) (w 0x126a44ac591112a 0x132c44b48b389ee 0x1b84371864c916b 0x18863758620916f)) (q (w 0x16da45cc5e70dc1 0x1a7c30f48bb90fa 0x164407686e7117b 0x230637986a4917f) (w 0x164244fc89f0b69 0x187c461c5eb0dce 0x23161dc85b48c3f 0x1292463c29d0b41))) (q (q (w 0x12ec2ce48c9866e 0x180e30186fc9197 0x19fc2d585eb0df1 0x19fe2f386988bd7) (w 0x1e2466c435118d 0x224c34a48cf848e 0x234e0d8889c91a3 0x22fe00f801d117d)) (q (w 0x16dc421c8430df9 0x5cc14a88be91ab 0x235e2a585c4917f 0x129a46cc2f30589) (w 0x146c25248db8a36 0x237e419867a91bb 0x1c822f5c5eb115d 0x17ae2f588e18876)))) (q (q (q (w 0x1272471c4cb0b3d 0x1a8a472c0230042 0x1b8c31748e79126 0x14ae29585b48c5f) (w 0x168a474c11b0595 0x13dc2d348eb853a 0x179c34c848291db 0x5cc076861d11df)) (q (w 0x1e2478c01f003a 0x10a421383cf02ca 0x1c644568873035a 0x10d4387870b0522) (w 0x23c639280bf11e2 0x1c72479c11b08bd 0x1d04179873d05a6 0x22b4170830d0b72))) (q (q (w 0x193430c85ef0dfa 0x7c076861d0bce 0x112247ac173003a 0x2fc47a48f787de) (w 0x22d4148871891eb 0x19dc45788e091f3 0x1d042dc86fd0bde 0x17aa470c2e105e6)) (q (w 0x1cf4470871d05a6 0x16e22f5c8f9115a 0x17ac47a48e185c2 0x121a2f5c8f1017e) (w 0x182a2afc3110abe 0x109a2f1c0650bc6 0x7c1ff460b885e 0x22fc39c48f18046)))))) (q (q (q (q (q (w 0x1b0432345eb8bd6 0x11042d146478c0e 0x11042d048bf8552 0x1a0637f868091eb) (w 0x1a12426c84d0825 0x21fc20946858dc6 0x23ee29a885e91f3 0x1bba47ec4390b45)) (q (w 0x24062d388ff9126 0x1682481c8af0e49 0x226436f49058552 0x24262768730920f) (w 0x16e2485c8b90b19 0x1b7c2c6490d9086 0x1632488c5e5121f 0xd24214491390b6))) (q (q (w 0x109c1ab842c922b 0x246629f8582922f 0x78248dc3ab0669 0xe8419a491d8362) (w 0x1bac332491f863a 0xde41ba88468ccb 0x11242238101020a 0x1b0a490c1e703d6)) (q (w 0x19429786090d26 0x248e48886f08c13 0x249e27589258b4e 0x1264494c8350d4d) (w 0x226e44d83f89257 0x226c373492d8df2 0x24be27685a69137 0x1b7c498c5e50de2)))) (q (q (q (w 0x175c2ea49338b1a 0x175e48984988bab 0x13249ac8350dc1 0x5cc07349378bea) (w 0x24ee0d084a69273 0x1e64378892f0f49 0x13541cb837a927b 0x17dc032493f89b2)) (q (w 0xc4a4a0c1710bef 0x1bb42ec494382e6 0x2516170828c8bb3 0x9ca4a3c4e90931) (w 0x13b42d44949859a 0x253605282769297 0x12624a7c4ed0f49 0x16524a8c4ef065a))) (q (q (w 0x5bc2414953851e 0x255e14d827692ab 0x16524acc3f10ba9 0x1494253495b852e) (w 0x2446488893c92bb 0x1a9a4afc29d04e5 0x212c3ca48339066 0x68426384c10f3a)) (q (w 0x22404281db03c6 0x258e419894a92c3 0x2596488829d0f41 0x3b24b3c19104ed) (w 0x70c18449698522 0xb840b9829101da 0x2fc13982cd050e 0x2940c882911272))))) (q (q (q (q (w 0x1dfa184c78312ce 0x6444b083090882 0x16be46f85ae8613 0x24443d089650611) (w 0x179430d864b0d5e 0xfe2184c799127a 0x1ea22d7c3e70b5e 0x1a9c24d461b8b6a)) (q (w 0x16d246fc6f50bce 0x17b432949398a2a 0x4c00a84948bdb 0x24f614a85928ca7) (w 0x16e24b0c1730619 0xe3c22f496585ce 0x164447786e092cf 0xa544b5c17311df))) (q (q (w 0x25be4a7879892db 0x1b7c2f286a50935 0xf9c41846a58b22 0x25ce489849a92e3) (w 0x224042828f1239 0x25de0b5848692eb 0x1e944bcc9290935 0xf9c1fc497b8612)) (q (w 0x25fe153859e92fb 0x24724b7c96f12f5 0x25ee04480850542 0xfda4c0c5110949) (w 0x14442bf498387ce 0x14c02885b50a1a 0x158a4c2c08b0112 0x230c344498784b2)))) (q (q (q (w 0x213a4c4c4151187 0x3f2427c0a507ce 0x19c3a580dd0536 0x120a4c5c087010a) (w 0x263e34b898d82e6 0x25f24c8c2590391 0xb342d5484d909a 0x19fe33f86e09327)) (q (w 0xa3c14a80fb0efd 0x21724cac087010a 0x21763a58713091a 0x1c4c1a7833506d5) (w 0x214035874b00a6 0xa742cf49978116 0x17bc36985889333 0x14c027846a8da7))) (q (q (w 0x267606980fa9337 0x1ac22c9c89b0b25 0x267e381889b8dc6 0x16324d0c4350b45) (w 0x139c24c467f8cfe 0x179c38185b49347 0x146c2da45e78d62 0x269e1628786934b)) (q (w 0x26a626284350b39 0x120a4d5c8430b69 0x2e407e49ad8602 0x3ea4d8c77f135f) (w 0xa543bf80d30866 0x26ce0438085051e 0x26024dac0b504f1 0x25b43bf4981866e))))))) (q (q (q (q (q (q (w 0x12642ae8480936f 0x26ee28984a49373 0x13c029846f08d1 0x26fe15180fa937b) (w 0x27062f286f111d9 0x16ac4e1c8a30d2d 0x22b24e3c483138b 0x272e17089c9817e)) (q (w 0x168c2d084c50ba1 0x273e218829d139b 0x26aa4e8c9bd1336 0x26cc2c749d38a36) (w 0x23b437885e50dbe 0x1e944e887a11336 0x275e49a858e93ab 0x139c4ecc5cf0b01))) (q (q (w 0x1bc42da85a70a22 0x1b7c2f785e50dfa 0x22c04489db8dba 0x26f43d289d10f52) (w 0x16d24dec9d50f3a 0x23fc2d549d591fe 0x1e844de858c93bb 0xb4c4d349bd93a2)) (q (w 0x23b24d3c5ab059a 0x274637e85ef0dde 0x24d2438c8710ddd 0x27862c789df89ee) (w 0x26f4035806708fd 0x179437885a693c7 0x1e6429a858093cb 0x27a621d859c93cf)))) (q (q (q (w 0x27ae29a89330f31 0x24d62c684e71269 0x27ac04580890b02 0x13144f449eb8f4a) (w 0x278c4cd89eb0f42 0x2e44c9827493d3 0x163436f85e50de2 0xa6c3d2896d0efe)) (q (w 0x1e844b6877f1336 0x27a64f189e90b9a 0x269e2f286f1134d 0x1e944f488ed0f39) (w 0x32c05c898a93d7 0x262e14a89950efe 0x2656029804f08d1 0x16443bf843d1315))) (q (q (w 0x1b7c4de899b12da 0x262e4f586f10bca 0x5cc3bf843b1209 0x1bc42f286970906) (w 0x23b44c587a11336 0x24163d289e90f3a 0x1dfc21d82a9135d 0x21c042848302e6)) (q (w 0x26bc4d38696935f 0x170423d84510f4a 0x26f40358067120a 0x266c4c587a113c6) (w 0x262e2708200920b 0x138442480a10595 0xa7414284b30aa6 0x1d2c38985cd115a))))) (q (q (q (q (w 0xa124d3c06b00d2 0x1b7c4a987951276 0x1bc42f785e50d5a 0x174c29d85ab0dde) (w 0x172c28889a70f42 0x17963d282cd120a 0x1c4c42e88490aa5 0x17be03580690e96)) (q (w 0x16c249dc4f70931 0x46c2f748a5914a 0x47c009898a8bdf 0x172c16182c50bde) (w 0x1a40338051009e 0x13522f7c5e5120a 0x63c100495390c6 0x262e161806900a2))) (q (q (w 0x262c4d3c5350b95 0x17962f289050bde 0x17be00a811b12cd 0x17924c5c92f0f31) (w 0x13ac2d345e585e6 0x1a7634f869c937b 0xa5e14b89750f05 0x120a4bac5251355)) (q (w 0xc0c2ca48d191a2 0x12224d5c4830b72 0x1acc25249e382e6 0x27a620986870d9e) (w 0x1632448c8910b19 0x181403249df93be 0x163448383f68c0b 0x1b3636786cc920f)))) (q (q (q (w 0x16da4f5c2e10509 0x12fc2d149ed8a22 0x27c625f859c93df 0x9643bf82ab0f05) (w 0xa3c186830b02e6 0x16d443e86d693e7 0x1b34327487d8b12 0x1ab644286ac93eb)) (q (w 0xdbc1b88331069d 0x22c042874b00d6 0x27de42c8686910b 0x212425285130f31) (w 0x1d2c06c83490f2a 0x109421383370e26 0x163437286cf0d66 0x36442e49f9920a))) (q (q (w 0x27ee4828349085a 0xa3c17081730abd 0x10dc144828d0efe 0x108425484a50342) (w 0x2442210c795066e 0x108421680d91092 0x193434c87130e96 0x1b3c35986e10dc6)) (q (w 0x27e44fd858d0dca 0x122c3cc4421920a 0x138e27182ca8d67 0x244631885e50f0d) (w 0x1b7c37986f10b8a 0x24143d289f98b1a 0x27ec29a898a93f7 0x163436f86f30de2)))))) (q (q (q (q (q (w 0x262e3d284210f3a 0x120a4fdc58b0b9d 0x13b43cc49fd825a 0x22427385810a66) (w 0x138416145338116 0x16dc17086310f0e 0xb342c085590a22 0x169c2d584e70a66)) (q (w 0x1bcc37186f10e06 0x1ac2c886df0dc2 0x1e74045808900d2 0x262c3d487a50842) (w 0x11aa210c98b13f6 0x108402780531366 0x14ce217883a8843 0x273a210c4210f19))) (q (q (w 0xc8c4b3483b8b66 0x231c2f2811d1092 0x1c4c3a5806b00a6 0x1e842128067009e) (w 0x26543c689050842 0x21b406c883b0f52 0x13c029846b0862 0x1e3421087a1120a)) (q (w 0x1876371861c8843 0x25e241dc6e30d4d 0x253e3cc894f0612 0x13ac3d489011271) (w 0x250a4bcc7a50f3a 0xa8c3c1877f04b2 0x1bc4379864b12f6 0x17943c382d30b5a)))) (q (q (q (w 0x13ac2d1828f12f2 0x1e644b787a50f3a 0x17344c287a892f3 0x1bfc34a89ae92f7) (w 0x25e4235897b0dfa 0x25bc02780530b3a 0x1bf63548498809f 0x1b22027c4bf009d)) (q (w 0x25ee2b0897993ca 0xfdc41ac8350cf5 0x19ee371867a930b 0x1ea2027c48b009d) (w 0x262e288851b0b8a 0x1e924cac43b1335 0xc9c49d49af91da 0x21419b83689367))) (q (q (w 0x1bc44d749cf8116 0x1e5425286af0de6 0xc9c49549af809e 0x265427b89af139e) (w 0x24443d449af8f4a 0x1e544d7898b0a36 0x27ee3d28905009e 0x12a24ffc2590ad1)) (q (w 0x27414489cf0342 0x27cc4d988490816 0x1bcc35386b10c96 0x27ec37a86f10dc6) (w 0x172c3c382e105a6 0x262c3cc87a90bca 0x26bc28885130a36 0x2414389874b132a))))) (q (q (q (q (w 0x266c3d2804f0f2a 0x104426288848bcb 0x1e744cd804f0842 0x13e4cd843b0bca) (w 0xa32210c0e112f9 0x1b0430a45e585e6 0x1a9e03280c50c0e 0x14bc2fa86eb0d7d)) (q (w 0x13fc4628239009a 0x4b410984f709da 0x120424185b50b72 0x1a6438185ab0b4e) (w 0x1b8437986e30de2 0x1ec387858d0dbe 0x17d63d2804f0f42 0x1e84482853b13f1))) (q (q (w 0x17d43d487a5009e 0x174c2e245f58f2a 0x1e9449287a08d7f 0x17d43ce86e189ee) (w 0xe3a2fac7a5009e 0x1bac30046f1863a 0x1e1e3b980788c03 0x212617d84790b91)) (q (w 0x22162a182f50b8d 0x25fa467c03b119d 0x1b542c44905898e 0x262e16987dc8dab) (w 0x9dc139813f0179 0x16762e6859c827f 0x109a4cac16505f9 0x266e09c817502b2)))) (q (q (q (w 0x3ec1aec35d0851 0x3ee15180d31336 0x1ac24cdc2450401 0x27f42d546b19176) (w 0xa1245dc6f50d32 0x1bac32e49af8362 0x142402c850a8cbb 0x142e45186c88a13)) (q (w 0x1fa2375c5630b52 0x13dc37549b387de 0x27ce23785ca939f 0xb0a4fcc4eb0fd9) (w 0x210403249fb83fa 0x14942da484187ba 0x280e2a285ca9403 0xb0a502c2190585))) (q (q (w 0x1040794a078316 0x132c22085a481e7 0x195e37686568b4b 0x1962504c1fb0585) (w 0x176400246598db6 0x191e32380648bb3 0x282e49c88ff1379 0x104a506c4eb0b51)) (q (w 0x1a4c2fe4a0f87de 0x87410045fd809a 0x180630080649423 0x284e282850700b5) (w 0xb1250ac3ef0fcd 0x1bcc35b4a1782be 0x286602080fc8d6f 0x1aea452c8a50b21)))))))) (q (q (q (q (q (q (q (w 0xe241ea46bb8d9e 0x28761c484569437 0x1bc248fc02b123d 0xa40cf43a18742) (w 0xcd60158334833f 0x5d20dcc03b0371 0x2241324175810e 0x37601c80dc84cb)) (q (w 0x7b2378c03d10c1 0xdc02141ed840a 0x5de04381768087 0x98a133c08904cd) (w 0x9c05e42638112 0xf9604583e4817b 0x246a1a7c03d069d 0x7c056402b8056))) (q (q (w 0xf7604183dc815b 0xcba01fc01d007d 0xd419f432f8046 0xcf601a833c867f) (w 0x3120d4c0330351 0xc406340c58062 0x65e0108196818f 0x21a212dc08104b5)) (q (w 0xaac2d24861807a 0x16962ee80048557 0x122eec5df0009 0x17ec02640058bc2) (w 0x17862fc804c8bbf 0x192026c5ff0099 0x189409840658c0e 0x85631b82148263)))) (q (q (q (w 0x9b211dc6390475 0x18fc13645f98c7a 0x17ee36b858884db 0x8522c4c6d90b11) (w 0x1b3c11d42158d9e 0x17fe34f86888477 0x1a2a303c69f0d21 0x1bcc32146258dfe)) (q (w 0x18e6379868c8c6f 0x17ea31ec6f30da9 0x1bb431945fb8dc6 0x18fe37686668c67) (w 0x183a2f9c6db0be5 0x1b6c309460f8db6 0x169636d85a48c27 0x19ca2fcc6db0bf1))) (q (q (w 0x1b042ee46438d82 0x177e36085de8bbb 0x19aa032c6c100c9 0x192430b46678d26) (w 0x18a632486288c2f 0x132002c6490009 0xe400c404d8c92 0x1c603880188073)) (q (w 0x62324c70b0031 0xdc00c402d805a 0xee01d8018806f 0x6201ec03d0031) (w 0x1bc00c406d80da 0x19ae3a4801880df 0x62339c74b0031 0x1d5c00c46898ec6))))) (q (q (q (q (w 0x1a363a980188d17 0x62348c7670031 0x1dac00c46938e9e 0x1b063bd80188d3f) (w 0x62367c7730031 0x1d6c00c46d58eee 0x1b663af80188daf 0x1e200cc76f0031)) (q (w 0x3c03c400d801a 0x460088078801f 0xfe03e802f007d 0x1922021c0250085) (w 0x1c34016401b8036 0x960128036805b 0x19ca01bc7110cd5 0x1cac34440798e26))) (q (q (w 0x19ae38f868a8c93 0x1a42339c71b0d19 0x1c5c34946898e5e 0x1a36399869e8d17) (w 0x1b3a348c7430d81 0x1cfc36a46938e76 0x1b0639186d68d3f 0x62367c7270db1)) (q (w 0x65424d40198e6e 0x5cc14883128dab 0x1b6621d89ee8daf 0x9d436dc225033d) (w 0x1bb605a86e384ee 0x1bb2379c0570239 0x36414346ed8026 0x102c0a084068dff)))) (q (q (q (w 0x1c2c23484068e17 0x1c4608e845c8e1b 0x372389c18904e5 0x1b423f471782c6) (w 0x9c13b471b80e2 0x1cc23f40278052 0x1c7e1e985570053 0x1c8e27b84ed1031)) (q (w 0x472393c4ed0931 0x144c269472b82be 0x1cce276881e8e5f 0xf3c1a747378932) (w 0xf401c84288e77 0x1ac033847c8e7f 0xd7c1b1857e8e87 0xf6c1ec85f68e93))) (q (q (w 0xf141e7836e8e97 0x7ce0f984e48e9f 0x19a23a9c3ef0829 0xcb41fb47578b4a) (w 0xcfc00286628eb7 0x1b523afc0350776 0x13c410a476389e2 0x2540928106842b)) (q (w 0x248426a47678296 0x19223b5c6250d6a 0x1e44008800d001e 0x1dbe15188f48c93) (w 0x1dce041807f090d 0x211a3bbc43b13e1 0x2fc143477b820a 0x9540f382148f23)))))) (q (q (q (q (q (w 0x167a10ac195059e 0x38424148698976 0x21f6292887c91eb 0x120248dc5ed0e11) (w 0x96436b49f18d3a 0x288632e8654943f 0xc2a511c0d3050d 0x180432a4a2584b2)) (q (w 0x68c41c4a2782d6 0x34c2134a29834a 0x28b628989869457 0x140e281804d0d79) (w 0x1af617382931129 0x28be1f583ed0ba9 0xe82518c3b506f9 0xf6c2b04a338796))) (q (q (w 0x3401d4a3589f2 0x5c42414a378022 0x28ee0b6830c9473 0x120251ec3e70829) (w 0xca41fb4a3f918a 0x8dc0e2432987d6 0x2040e542338466 0x145440d4a4180fa)) (q (w 0x34c21b89149487 0x29161f38802922b 0x18142d28329126d 0xfb42ec43298c02) (w 0x2a42ec4a4787d6 0xfdc196832b126e 0x180441b8a470b26 0x23e647c852a8153)))) (q (q (q (w 0x120a524c4391455 0x25420a4a4b829a 0x17ac0744a4d87e6 0x204a00ec01f003a) (w 0xfcc20a40e98a4a 0x1a7424145eb811e 0x3c3494a4f8df2 0x294e007867294a3)) (q (w 0x19b402687450009 0x4f407e474586fa 0x2586169896094ab 0x51252bc8a30c61) (w 0xb9c4b040b38166 0x296e28086d494b3 0x117252ec1b30509 0x4042244a5f82be))) (q (q (w 0x297e52f845694c3 0x26fa531c6250d29 0x27ba4dfc0d30872 0xf9c20949ef8882) (w 0x1d2e041874a94cb 0x1022533c3f10825 0x10bc2034a698866 0xb8c172883894d7)) (q (w 0x29be0d184a694db 0x29c614881730621 0x1a744be88f51479 0x1c0c383867b0d0a) (w 0x19ec2108a3c94e7 0x70418744218d0a 0x6fc18541c1861a 0x29de1488a5894eb))))) (q (q (q (q (w 0x19d253cc4bb0b45 0x14542db4a7b809a 0xd4018841694fb 0x2a0629185b694ff) (w 0x2a0e04180810acd 0x24e2542c6cd0ac1 0x111a543c94711ce 0x2622544c6ef0c4a)) (q (w 0xfa4224498987ce 0x2a3619384069517 0x2a3e00780110071 0x2a46246848f0d19) (w 0x1092549c4f712f1 0x189c0cb4a958862 0x27442da4a978bfa 0xa7414249d18a36))) (q (q (w 0x2a6e17d80dc9533 0xb0a54ec395065d 0x2a3424c4a9f85e6 0xb1410d82ca951b) (w 0x2a8e18d834e9543 0x2a9619c833b1071 0x12a2553c4c506e1 0x9e24fbc41713ee)) (q (w 0x1542864aa9859a 0x2e413a4aab80ae 0x140416a85b0955b 0x2ac61e5845c955f) (w 0x62559c6d30ddd 0xcac4234ab589ee 0x132c2d14ab7865a 0x2aee34e898c9573)))) (q (q (q (w 0x5540ba4abd8df2 0x24f20aac0fd01f2 0x5cc186864d1172 0x2b0616985a8957f) (w 0x109a561c16d0905 0x4bc4be4ac5886e 0xc34095897c958f 0xe644c14ac9958e)) (q (w 0xc44096830a9597 0x2b3e36986dc959b 0xb12568c4750b91 0x248c2d54ad39326) (w 0xdea56bc2cd15ab 0x13b44524ad9862e 0x2b6e27f85a6914b 0xb22322c5df0c89))) (q (q (w 0xbd41654add8402 0x7ec1654adf83f6 0x2b8e29a85d295c3 0xb0a0d7c1af0971) (w 0xfa41fc4ae585ea 0x2aa655485aa95cf 0x192a574c2990509 0x91c0dc4aeb9146)) (q (w 0x2bbe17985ca95db 0x2bc62e5856d0b91 0x16e2132c23f04c9 0x11cc2e54af3829a) (w 0xf9c20b4af58a8e 0x2bde17585f6882f 0xdaa57cc2f30b8d 0xf5c1b54afb897e))))))) (q (q (q (q (q (q (w 0x2bfe29285b695fb 0x62580c6851479 0x36c1464b0393a2 0x2b4e4518ad2960b) (w 0x1a4a583c2d70b55 0x25b43454b098d7a 0xa74349829b1617 0x2c0048007004e)) (q (w 0x9540ca81c4800f 0x2e0618a3c8013 0x372013c64705d9 0x36c143425582b6) (w 0x191e0c9884685db 0x8cc2534b0d832a 0x8342ed4233834a 0x7165148837038a))) (q (q (w 0x191e24d86d50c8d 0x2c3432382330389 0x8ce1f28368838b 0x9d413c82a7033d) (w 0x2c3e538868a9453 0x472588c21903fd 0xa5455f4b13826a 0x1c218873e957f)) (q (w 0x2c5e21e80f4962b 0x1022567cacf0b19 0x2a143724b198176 0x50c09b82c6950b) (w 0x230e4618412858f 0x4fa02dc00700b5 0x1c509413f800e 0xf6003803c9427)))) (q (q (q (w 0xea39fc0070e7d 0x1c038403b800e 0xe6003803880e3 0x1c6a036c00700d9) (w 0x1c037471b800e 0x28de0038a3680df 0xc4a003c007151d 0xc545334a8f859a)) (q (w 0x2c6e12b85f694cf 0x3c008800d0d15 0x2ac422c4b1d8efe 0x8c01084a09563) (w 0x41c134863c963f 0x19430286230b4a 0x54404881270472 0x111c54585b9077a))) (q (q (w 0x50c02d40658c72 0x10c42034151875e 0xb6c16e805a8863 0xa1a591c2731643) (w 0x134a592c28915da 0xc8c1a74b2789d2 0x2cae05c84089653 0x13fc2968a4b0bed)) (q (w 0x16d429585b90a02 0x224c34e88bb0b4e 0x1b7437388b91146 0x1ec387858d0dbe) (w 0xf742434a4b8e8e 0x19d4596c83715e6 0x1e92597c04d0bb6 0xa5c4d84b319496))))) (q (q (q (q (w 0x21e0438085051e 0x17643ce8521106d 0x127427381930afe 0xa340d887830932) (w 0x1444170823902a6 0xfc405f85b50b72 0x1a04209841907e6 0x1b7c36e88c11126)) (q (w 0xc9c19a80870b22 0xdbc1b883370636 0x21403d870f00a6 0x1e543a3808b0112) (w 0x24e435940879662 0x1e5425e879d0f2a 0x21c2c686dd1126 0x139c2bf40879662))) (q (q (w 0x9b62ee826c852f 0x1a0a18dc4a30be9 0x13b44f345f59182 0x1ace045808909ce) (w 0x26c636488a31379 0x1e924f3c11b08b9 0xc7c19a4b3189ee 0x2cd60c889489667)) (q (w 0x2304451849b0b62 0x2bc50f877e966f 0xcac32386e305ae 0x1d1c03d870f0932) (w 0x16c259cc08d0f06 0x2ce442886f71292 0x1e642498079033e 0x12944ff851307b6)))) (q (q (q (w 0x2cdc32586af0d92 0xc8c3c187950f4a 0x165c26584ad066e 0x214028837106d2) (w 0xfd459988c70116 0x1e72256cb3100a6 0xfd459984ad154e 0x12b6045808500a6)) (q (w 0x124c28685590afd 0x14403580b500f2 0x1024045808900d2 0xc7c26288c70b9a) (w 0x13c256878b080e 0x2d442e464b80a6 0x1e2c204864b10bb 0x1e0a325c04f095a))) (q (q (w 0x23043648987116a 0x13a428987a50e4e 0x1e2c20383270f32 0x1e743ca804f095a) (w 0x2d403c464b8c96 0x102432589498926 0x12b43c58407063e 0x1e2c204885d009e)) (q (w 0x10d4027c04f095a 0x13c245896e895b 0x166c59b898e8c97 0x166e02784410efe) (w 0x1dfe4cb832306d5 0x14c21d8b330b36 0x13dc027808b010a 0x12b6256864b0f4a)))))) (q (q (q (q (q (w 0x2ccc21a84c50efd 0x13c045808500a6 0x10ec32584ad0f3a 0x226c252404f809e) (w 0x166e2758984895b 0x2242bf85bd0b09 0x13dc2eb45bd8116 0x192e02787a1064e)) (q (w 0x126427689490f31 0x163436f88c10eff 0x1e742de83630812 0x1e840298b330c96) (w 0x192e18f8327009e 0x103242ec4f71255 0x13c370492b816a 0x252633883dc8dc3))) (q (q (w 0x111c1ce85db076a 0xfa42d388bb120e 0x228c45c807b0e1e 0x1a7424086df0c72) (w 0x13c3d0858d0dce 0x261653d83dc92df 0x25f456588790256 0x1924237878d07ce)) (q (w 0x296c240848312de 0x230444c86810d3a 0x163436f86dd0dce 0x1a4033870f00d6) (w 0x4ae02787a100f6 0x1e2c203843d136d 0x1e5426487830256 0x1b843ce85bd097a)))) (q (q (q (w 0x4ae02787a10c96 0x4ac02789350f41 0x296c0a683288257 0x16e4241852d0346) (w 0x129425487830a56 0x2164449869d1176 0xcdc26488c11132 0x1b9436e86e71172)) (q (w 0x16341b483710dbe 0x1c3c029878b1666 0x1d1c045808500f6 0x1e4046804f0f42) (w 0x27443ce84910926 0x15fa03dc48b0f2a 0x21d426d84df06aa 0x102404f809d08ba))) (q (q (w 0x2243a1807b080e 0x1e84043878d0116 0x12442498079009e 0x4ac3d489d10f3a) (w 0x1e8203dc48b0f2a 0x1ec3cc804f1266 0x16344ed879c80f7 0x22c044879513a2)) (q (w 0x13c3d0812b0f52 0xc242768972810f 0x1ec043848b0f32 0x192203dc04f0f42) (w 0x2d422c878b15ce 0x19c03580a5013e 0x15fa033c07b00d2 0x139c264836b1302))))) (q (q (q (q (w 0x21445989730f3a 0x1b7c460808b0112 0x1e842c686e510b2 0x6445544069809e) (w 0x226403388a300d2 0x13c3d0858d0dbe 0x1a40cf8aa880d3 0x228c02880531666)) (q (w 0x163436f889900ce 0x13c3d0848b0f2a 0x146248849300f2 0x15fc28885350c35) (w 0xd8c27384f70f3a 0x14420683270932 0x1e4045808900ce 0x226446084910926))) (q (q (w 0x163436e88930dbe 0x14e02787a1129e 0x1e62033c60f0159 0x1a62d384ed00a2) (w 0x228402984091146 0x126a035c04f0f42 0x1e6441d807989da 0x6442d580510dea)) (q (w 0xa3c13a8277059a 0x146029840900d6 0xfd448586f500d1 0x142034c04f0f42) (w 0x101c18f83270efe 0x244c02980690f16 0x1aca028c04f0f42 0x14427b879d1222)))) (q (q (q (w 0x1a608d82c880a7 0x1b7c45180530b4d 0x1e84525858d0f52 0x14418d8795009e) (w 0x146444858c809f 0x14e14681cf050d 0xc2a027c04f0f49 0x364216406b841a)) (q (w 0x9dc04e813e80f7 0x21e2748972810b 0x16da044c38b08ad 0xefa045c2e90a5a) (w 0x1052095c6811126 0xf9c48341a38186 0x13f412b8562839f 0xc261298b1a841b))) (q (q (w 0x16e418dc1530829 0xefe21d88b48653 0x13f62658435112d 0x24da2decb010e05) (w 0xa4c2c7461b89f6 0x192e0c2819e8c93 0x13b44a58b350935 0x1b8617585b88d67)) (q (w 0x96a387c29b050d 0xb542ed420b8416 0x1d0e1cd848884b7 0x25ca3a3c9dd0b6d) (w 0x8d4253477f8322 0x2a6211ac52d0b6e 0xb3413a478385c2 0x5ee0bd849a8f17))))))))) (q (q (q (q (q (q (q (q (w 0x238a3c6c2cd11b1 0x13142ce4795854e 0x1e760d582848f33 0x67a16cc64505b1) (w 0x4c5924645830e 0xa223d0c13f010a 0x16e23d2c0d30536 0xbcc14247a990fe)) (q (w 0x225e44c89829113 0x2002450c16d1281 0x28da471c7f3147a 0x13c4674911801e) (w 0x9560508254919f 0x3c00680110d11 0xf0c1b84935809e 0x122c54843c386da))) (q (q (w 0x253e0c38b109283 0x1d7a4b7c3171539 0xd4552475f8632 0x265e0108b0c9303) (w 0x1196232805708cd 0x119e2a780770aa1 0x153e027813300b5 0x24422a8c29312d5)) (q (w 0x36c2134911809e 0x26de124891092d7 0xcd24edc1610de1 0x27761b6836f074e) (w 0x3c008800d0d3d 0x15242e34a37809e 0x11dc2a385c49497 0x292e17c8a4a94f7)))) (q (q (q (w 0xa84165818b0371 0x4e402080f89523 0xa1207cc17502ee 0xeac2354a9d835a) (w 0x247c22f8457026e 0xf041cf83e4954b 0x4dc1d4846a954f 0x2aa6553845f08ae)) (q (w 0x2c060d0824f03b9 0x1e027800d000d 0x13c2e489db0b89 0x2c36050811c93b7) (w 0x11aa588c4f70fbd 0x4dc08e4b1b80aa 0x169a598c45f08ae 0x2cd61f38ab39566))) (q (q (w 0x182259bc3a3071d 0x16d42238239077a 0xef644986250b72 0xdea304c8ff12c9) (w 0x18fc52381ed14c2 0x8bc3a588370c66 0xcac0be820707b2 0x254424d85610ac6)) (q (w 0x1bd441d84ed10ba 0x219437786250d9a 0x24bc37b86bb10ce 0x8be12d8836840f) (w 0x144412dc9d5125d 0x1d1609387448c67 0x23fe02781d70085 0x4bc19d85011309))))) (q (q (q (q (w 0x169c2d58481065a 0x1a744c1897d0826 0x1c1c33d86851146 0x291e1f387030e02) (w 0x28a530cabd0b4d 0x35c0364b3982c2 0x2cf62a085c49677 0x1d5a52bca570dbd)) (q (w 0x57422c475783d6 0x2d061a28424967f 0x2c325a1c165167d 0x15342e54b0d82b6) (w 0x2d1e00a80dc968b 0xe325a4c0d90519 0x9d25a5c3c90642 0x90c0ff4b4d8282))) (q (q (w 0x171c5a8c493169f 0x13925a9c53509ca 0x443354b5196a2 0x2d56027800f001a) (w 0x1ac628d86b111b5 0x16ee2dd899f094d 0x2c3250bc165142d 0x223422b8b57826e)) (q (w 0x2d6e1e68b5988be 0x294e027801114a5 0xdac1b384410085 0x26125aec04f097e) (w 0x2b025afc4811472 0x9ea52cca5915d6 0xb7a5b0c229044e 0x2d961128b638286)))) (q (q (q (w 0x2c825b3caad04ee 0x295c2c74b21809e 0x171c4db828c96d3 0x11cc23a878696d7) (w 0x445284787809e 0x89c13c4a51809e 0x123c246869296db 0xa6c05c8b6696df)) (q (w 0x4f609e840896cf 0x10cc2054b718172 0x118c230805a96e7 0xa7c4ce4b75809e) (w 0x3c01e84b8933b 0x13c488800d0022 0x2de61a384b896ef 0x16a5bdc4bd0a7a))) (q (q (w 0x13c378405b809e 0x10e02780428de3 0x284a430c04f10c1 0x13c07d4a13809e) (w 0x46027801081f7 0x3a006c04f0019 0x13c591400f809e 0x13e02781509647)) (q (w 0x54629b85390019 0x1aa5a7c2c1169d 0x13b44a9406b8426 0x23b43fe4b7d9296) (w 0x2e061ba85f696ff 0x29c25c1c54d0b8d 0x23442dc4b8584b2 0x2e1e21d879891a3)))))) (q (q (q (q (q (w 0x115c089838500b5 0x15c41154b8988b2 0x14241154b8b8af6 0x47c1c48b8b04ce) (w 0x2e3603b807500b6 0x22e4449869d1355 0x26ae37a86ef0df2 0xbfe17f830511a1)) (q (w 0x224c34e89ad0b71 0xbfc2c886dd0dce 0xa2217fc9ab0b56 0x150400348d18362) (w 0x15fa4d5c8850b8e 0xa125c7c53904be 0x67a5c8c1b705f2 0x4fc5c9c0bd00aa))) (q (q (w 0x123c2468038827f 0x2e5e14c8a9c972b 0x1c17c89b70b95 0x2e662e985c8936f) (w 0x31a5cdc2d10e95 0x3c367408f811e 0x1baa063c011001a 0xa644d74b9d84b2)) (q (w 0x36c25b842c973f 0x88c13144b788f2 0x1a42111c5830afa 0x2e522c1c00d0022) (w 0x22064408ba181b2 0x2c12330c6610bc1 0x2d245ca4b0585f6 0x11dc0064ba3851a)))) (q (q (q (w 0x152c5bc4ba580f6 0xbec06a828c96f3 0x1ec23c8ba4974f 0x2ea62618b78974b) (w 0x3be20680ef080d 0x2eae17c82fb0021 0x2d025d6c1ad0519 0x18840834b41885e)) (q (w 0x2ec601d828c975f 0x2d225d9c2f916d5 0x2e8a5a4c00d036e 0x86c1004ba3836e) (w 0x285e0af82cb142e 0x4825dac91f06d5 0xa4c5124bb7826a 0x1dee080877a944b))) (q (q (w 0x2caa5b9c0b916e5 0x4143af44338866 0x2ee613586d28ebf 0x260c1fb83e90fed) (w 0x14dc29c80069777 0x2ac41d0845c977b 0x2f0627b8972977f 0x129a2c1c00f0b05)) (q (w 0x129a5e1c1a50a52 0x56c16546ad8d5a 0xf342e24bc582c2 0x2f1e2e9847308ae) (w 0x1aae5c285ed0d55 0x6242e284cb1719 0x44c22b837f079a 0x4c55882c1057e))))) (q (q (q (q (w 0x1fea5c6c473178e 0x1cda5e3c7fd128e 0x19f444988510b72 0x2a1c40e467d8cee) (w 0x2f2543c8231056 0x4c1398279054a 0xafc24784cd0312 0xcd448f805708ba)) (q (w 0x29f44144bc9802e 0x224c372858d1036 0x126253ec6a310a2 0x20945e5c5b911ce) (w 0x16345218562979b 0x1c0c38288b90d9a 0x93c53e87370b72 0x29f42504a438456))) (q (q (w 0x1c8c1708a430322 0x2a1c1708723179a 0xc9c249833300b6 0xafc08982c1171a) (w 0xf52250cbc91562 0x1fc2233c49308ce 0x1fd22cdc81b0b36 0x166c4104a439306)) (q (w 0x2f2c52188028b37 0x2a1c39182e10cfa 0xd5425f846708da 0xcd448f83a70926) (w 0x12845c68017064e 0x1dc133822a88cf 0xa9c139467d8312 0xccc33e805a9487)))) (q (q (q (w 0xafc08982c10996 0x119e25084671562 0x20a2250c26313b1 0x3a440d467d80a2) (w 0x216e42d873681d3 0x29f6414882b0b1a 0x209c57f88e70e4d 0x209a473c81b1026)) (q (w 0x1634543c81b0e4e 0x22e41938493171b 0xb842dc87031076 0x124c19382f314fa) (w 0x116a233c467098a 0x15c08e82fd08e6 0x5c0098335123e 0x2f26233807700ea))) (q (q (w 0x2f2e3eb83e70fa9 0x2f363f783e70ff9 0x12625e7c9471039 0x2f3c4114bd18e46) (w 0x2f464608bd1179f 0x4cc5e9c3630811 0x4c5588bd5823a 0x119e5e4846700ea)) (q (w 0xbf2558c1330239 0x2f5e03a8bc980ee 0x2f6617d82f9001d 0x116a388c0130e21) (w 0x1c4422dc16502ba 0x16e42c788288e23 0x1a8c42888930dca 0x239e47388288d47))))))) (q (q (q (q (q (q (w 0x96428982d3139d 0x205c3f2881f104a 0x1c425edc7d31056 0x5c19a891f00ae) (w 0x2f7632487d28e23 0x208a42dc82b10b6 0x2f7e391881d09d2 0x5945f0c2ef001d)) (q (w 0x1c44233891f08ae 0xbd417b800e8e23 0x4c5ea8bbe97c7 0x2f5624980730e22) (w 0x276611f824b13b1 0x168248dc91b14ed 0x3a53bc27f0ba2 0x2f562338b4317aa))) (q (q (w 0x1c4a5f2c3631655 0x66c11547138b2e 0x8fc121833300b6 0x3c5df82bf0226) (w 0x2f5423387111686 0x16416f44678926 0x1cdc415471180ae 0x2f564e888208e6f)) (q (w 0x1dc53b841f08fd 0x1c8c2d4441f80e6 0x13142e085ce97cf 0x8fc12583610b02) (w 0x1ffc1f3859a97d3 0x1b7a2cdc7f1104e 0x166c5f5c58d17a2 0x2b025f6c3270b37)))) (q (q (q (w 0xc7c0374bef8dee 0x2fb425f865317e3 0xc7c01c4bed88de 0x11741aa84290142) (w 0x115c23f8363123e 0x2fb40398077123e 0x2ac25f6c91f08ae 0x2fa45f64bf3813e)) (q (w 0x2fa648f846708ae 0x206c5f6c92f104d 0x1c0445c88a30b1a 0x2fd653e85b90e06) (w 0x4400686f30669 0x247c41e86f388ba 0x2fa448f845b05fa 0x22e42c78a8697d3))) (q (q (w 0x1a8c39b85b90e06 0xb841938bf48d47 0x1602543c2f30e6f 0x12fc24a4bf584c6) (w 0x2fa42338a87063e 0x2fa65f98bd2950f 0x2fde5438bbf02ba 0x20525fcc2a504e9)) (q (w 0x25925fdc81d0a4a 0x364037491b9236 0x21d61aa833110ea 0x21cc59580b501b9) (w 0xc740384bfd8812 0x2c5438d4bff8742 0x115c1798737063e 0x119c5df811b17fe))))) (q (q (q (q (w 0x3f2543ca8717ee 0x1c5258ac0f504fe 0x13ac3fd401d803a 0x1f6c28d87de97ef) (w 0x2f341f38bf69803 0x341e589e6979b 0x214c5ff84568797 0x1a4c486869097ef)) (q (w 0x92c0f98b509807 0x1bce48f86f2980b 0xf4c599805916a1 0x116c60286f308ae) (w 0x2f544094c07923e 0x21ba5eac829104e 0x301c18f806f06c6 0x1162437c467150e))) (q (q (w 0x2cac5874be997d2 0x1604264824f0ce6 0x17b424c84f70032 0x163436f86e91182) (w 0x1a4a587c011001a 0xd841b18b0f17fa 0xc9c5f485c30b82 0xf4003888d05c2)) (q (w 0x20fc008800d119e 0x2a1c6038b4310de 0x2d0c41f8a3708ce 0x29425fec86f150e) (w 0x2ff417e4c07921a 0x32437c86f1686 0xb0422e4a1d943a 0x12fc2ab4bfd89ca)))) (q (q (q (w 0x1c46018557898a 0x2ff42e183d30022 0x116c4f3845717e2 0x2a1c23382e1123e) (w 0x2e2c00c445b90de 0x2a3424e84f70322 0x2e2e179886e951b 0x14442ab88d514a1)) (q (w 0x1a44037807105c2 0x2f944ad868a91ab 0x2c3c54688510dca 0x13142648a510ce6) (w 0x122c49a89d10032 0x28dc5c5869111aa 0x7dc15f836306c2 0x2e2422c806f00e2))) (q (q (w 0xb84193808910a6 0x2d0c4378a8708ce 0xbbc437468b88b6 0x1a440388c0691ab) (w 0x644e8893492b7 0x1a7c4ad84c5097e 0xb8419880710d22 0x1a2c46a83cb08ce)) (q (w 0x2e2c22d8b4310de 0x119e590827888b7 0x1a2e09b815d0239 0x1fcc40081cf104d) (w 0x1a2e345845e90df 0x235648f802b002a 0x2cca4adcbc908fd 0x2082543c45b0756)))))) (q (q (q (q (q (w 0x174a546c82710ba 0x171432984bf097a 0x92c1d0845f023a 0x2a1c231807700e6) (w 0xe8422f4b0f88b6 0x1a2a599c07502ba 0x2d0e59983a1001a 0x228c2d58abf0f79)) (q (w 0x1c9a55fc58d0dbe 0x209c2768bef10a2 0xb3455f87e11036 0x63c0c4857b0456) (w 0x12f42a084950b8a 0xf34329868a957f 0x2c5455f86bf0a96 0x2a3255fc2e102ea))) (q (q (w 0x3744394b8997d6 0x2c5424a8653031a 0x2d0c55f84bf02ea 0xd941aa8425161e) (w 0x10042028463064e 0x2a1c599845b16ea 0x5418e868a957f 0x2e2218ec45b157e)) (q (w 0x2c3e11f8abf8b02 0x3434684ed0bad 0x1e1c58ac011001e 0x5945878b43946e) (w 0x170e23985c30b82 0x1314587c85d0031 0x440068a37001e 0x11cc1b085c305f2)))) (q (q (q (w 0xc76193831d02ca 0x8fc12585cf157d 0x231e2e888c68b87 0xc7419385c3098a) (w 0x116c54383610802 0x20ec45c8b8c8b87 0x2afe28885b70e06 0x87e10f822104f1)) (q (w 0x2afe55f8b8b8b02 0x170c18e8b3305f9 0x27664ec82fc8b87 0x131439bc31d0e6d) (w 0x11b42148007083e 0xc74543840106aa 0x1cdc2e1816508b6 0xc742e1816512b6))) (q (q (w 0xb4c14988a6863b 0x2d545288a53083f 0xbec17c8a37001a 0x14d442f84c90b87) (w 0xd841aa85351436 0x345874737863a 0x286c249895b946e 0x151c5ec895a950f)) (q (w 0x2a1e17d82f9150e 0x1b2587c0a300d9 0x114c0514b8d8926 0x2f964ef80189793) (w 0x124c51b800d0d26 0x1cdc5434bef9436 0xcc41b08355064e 0x1cde22d831d11aa))))) (q (q (q (q (w 0x124c0b0815d161d 0x276626289d9150f 0x64433e890d1519 0x1334051827f03b6) (w 0x3014037848b08a6 0x124c5f788cf047e 0x1a7a0edc2e11436 0xbf233ec69317ca)) (q (w 0x2f220edc1db0496 0xbf4602806f14ee 0x276454381db0926 0x235420283310e6e) (w 0xc9c1b1836506c2 0x76e18e845b06aa 0x132417e84730b85 0x256a2e1c165098a))) (q (q (w 0x170c17e816508e6 0x30140b28493064e 0xc7422d81db089e 0x19e44c141db863e) (w 0xc7614c827685fb 0x170e0a0814304f1 0x9e4139829b0179 0x1fcc1f388008cf3)) (q (w 0x541c5868a8e6f 0x23560b080068d17 0x10924adc02b08b5 0x151c50d49d988de) (w 0x1bc42e24a1b88e6 0x1a4a378c46f13b2 0x66c164811b00a2 0x2c8423381910432)))) (q (q (q (w 0xe242724a7796ea 0x2c3a543c007177a 0xc9c53b4a8d8926 0xeac4ad840503b6) (w 0x594599495b88b6 0x256e18f895a94ef 0x2b72587c19d0455 0x66c24a4add85de)) (q (w 0x10145ba84bf08ce 0xeac4ad81db066a 0x1aac58e4b3388b6 0x6458b84f70932) (w 0x340038a3714a6 0xbdc50d81750926 0x1c2355c2e105ea 0x92c2ab83d311e6))) (q (q (w 0x2c84164455789ca 0x1aac249855708a6 0xd941b084cb03ee 0xcd4231840516ea) (w 0x13140ed832706aa 0x2ccc22d83ab12b6 0x149440c41db863e 0x145440744539022)) (q (w 0x262a229c4530a36 0x93222dc5ab125e 0x6342a185c70af6 0x155e24a818f001e) (w 0x12f4578847508e6 0x1d41d0457b83b6 0x472355c45717d2 0x11d45a148f3801a)))))))) (q (q (q (q (q (q (q (w 0xb9c3ee495b88e6 0x1f8417388e6962f 0x2cce17387e291cf 0x2afc36f88a308b6) (w 0x1aac2028b750b1a 0x173c1938a7d11ce 0x12f455283610af6 0x14943938814957f)) (q (w 0x128258bc5b5162e 0x2ef623f807707a6 0x164586815f0852 0xcd448f845d00ae) (w 0xc9c53e4bc98056 0x23044498b1694fb 0x1a8c2c786df0dba 0x297439f46a3851e))) (q (q (w 0x11c421486ff000e 0x1cac5df46ff88da 0x61413b84050176 0x1bb438d87170516) (w 0x1a8c473428b8dfe 0xa2c5b38b2a8d47 0xc9c5e48a7d0d46 0xd541b084bd0992)) (q (w 0x2afc2bd81db06c6 0x15ee0db828c8517 0x2fca351c85b1051 0x156425046ed82be) (w 0x1a2acc07500e6 0xa1c14280390366 0x15c58c83348dff 0x904586828c8e7f)))) (q (q (q (w 0x247c37984e508ba 0x2d438b8bb08de7 0x1cfc37984091656 0xd544ec883f0926) (w 0x2bc423a853506c6 0x9e2379c1db0516 0x1c4422e819f17e6 0x1cfe19a891f00b2)) (q (w 0x11645f4809f1719 0x239e0ed8af090b7 0x86453ec21b04f1 0x1014473844f09ca) (w 0x1bcc29a802b16ea 0x1bb422e46f38516 0x124c01c4abf88ae 0x2c662148b1781b2))) (q (q (w 0x1a443398b090cd5 0x2c2620480b50926 0xd8c58484930e7d 0x128239fc28b0de6) (w 0x2c24039833500b2 0xa2c1b083630de6 0x137c52f4b098e7e 0x1cfe145873f1612)) (q (w 0x1cfa584c1171719 0x107c349473f8992 0x3c34f86730cd6 0x2e2c29c81510a6e) (w 0x173c5c5441f8b9e 0x117c0b180a296cf 0x137c249806d022e 0x13241b0841f16ce))))) (q (q (q (q (w 0x1cfc015840516ea 0x171a145c6f30516 0xf341d0441f8ba6 0x2efc376840889bf) (w 0xc9c5c446ab8d56 0x75413c46ed8516 0x67413941d584ea 0x172c26f84568de7)) (q (w 0xa2c24584cc8e7f 0x45c0364b678dda 0x216e42d84089717 0x2dd45d8c19d0639) (w 0x2a941b1885b080a 0x6242dc6ed16ce 0x3451b800f1276 0x2f262a481f29277))) (q (q (w 0x107a5f4c9131275 0x2fa43c34bef8a92 0x286c23a8bef17e3 0xd841aa81db064e) (w 0x2fbe42d828b0dda 0x11fc272807703fd 0x1cac00984290e3e 0x16422e8a5f161a)) (q (w 0xac19a891f00ae 0x3c58185828e57 0x2c0e0068a37126a 0xd54395849310e9) (w 0x130c2368b0306c6 0x1bb45b3885b17de 0x101455f48758516 0x253c0ff821b04f2)))) (q (q (q (w 0x1dc1c484e50926 0x1cac43a871f08fe 0xd8c1aa885b17de 0xa2c3768b670986) (w 0x86c0b180528437 0x14e0ed8b6710b6 0x1bfa10dc09d0071 0x241c360428b8532)) (q (w 0x239a376ca51001e 0x43402d46ff88ea 0x1ebc50f87c28e3f 0x216e14c82728e57) (w 0xe243aca450fe9 0x13ac2b140a18142 0x2916453881c91cf 0x1f7a0a9c153106d))) (q (q (w 0x169c4c584eb0c62 0x295c2c6498b8b56 0x1826304863094af 0x9e413982a90179) (w 0x9e40c48a2896cf 0x247c3888059157e 0x28a6029802b066a 0x1024249821b1159)) (q (w 0x1b8a355c3630d56 0x2fbe14e82770312 0x28a426586ab080a 0x2fca029c1db00a6) (w 0x2afc5df83a100ea 0x1c40368b028d57 0x2afc2044a2980de 0xa603b80289607)))))) (q (q (q (q (q (w 0x17da5fec293113d 0x19243e54c03846a 0x1b45f44c059036 0x2fa6349806f00e2) (w 0x115c52f846d0515 0x13345f484930b36 0x76c48f89e7064e 0x4bc2d5428b80a6)) (q (w 0x2264451899707fe 0x1b7c02883eb07da 0x1c4036858d0dda 0x1bc01680370d3e) (w 0xb634986c10ce6 0x124c41e86ff0aad 0xe4414584c9005a 0x247c19389e7066a))) (q (q (w 0x115a1f5c1db00a6 0x1642498559177a 0x279c19a8391005a 0xa4c5224559864e) (w 0x2ff22cdc81b0f96 0x209c3e888150a4a 0x1bb64b187268ce7 0xb34351859b0ce6)) (q (w 0x11b400781f90586 0xfac2ac845714be 0xa2c264802d0926 0x76c48f89e7064e) (w 0xcd41c8805306c2 0x12f4247867c805b 0x14c48f89e7005a 0x13dc37e8982805b)))) (q (q (q (w 0x1b0400c869f0d9e 0xb0c0c38b668517 0x208c516881c830f 0x1b245f387d1102a) (w 0x126442888c10dee 0x124c0c382cd17be 0x28a44ec828a830f 0x131426584bf030e)) (q (w 0xcd41aa8057005a 0x76c48f89e7064e 0xb6015836300a6 0x1a4c34f80711629) (w 0x7d40fb81f10232 0x2c8402d82c3058a 0x2ec05a83270666 0x14c01681db0812))) (q (q (w 0x7dc24a418786c6 0x2c8402d82c303ea 0x14c0ed80bb0666 0x61c25f802d0812) (w 0x2814233418786c6 0xeac2028b751642 0x14c0ed802d030e 0x14e0fe82ca805b)) (q (w 0x61e27589531419 0x22c20edc45313a9 0x209a145c9390a2a 0x21f21aac81b0dda) (w 0x1154271436187ce 0xfae2e6888486c7 0xb0a271c1ad0499 0x15522acc1f11642))))) (q (q (q (q (w 0x6e454c459b87a6 0x19f64c387d08ce7 0x2dd2016c31f0059 0x1ef2351c4511542) (w 0x228c22d86cf92da 0x1f9237ec58d0dbe 0x119a37fc5ab05a6 0x249c34647278322)) (q (w 0x46422f48518032 0x2b7416248b18022 0x247e22f83a31642 0x4249cc0591635) (w 0x345284953870e 0x50c1d1846a92c7 0x2a84162845f16ea 0x208a4eac11b10a6))) (q (q (w 0x16a4ecc81d1376 0x116422b81130706 0x46c48f8852940b 0x28365ba840c923f) (w 0x2f82480c9010b6d 0x11445784a2985e2 0x11cc59e4451858a 0xf2e1e58852948b)) (q (w 0x2a8416d811b0cf1 0x2dd422c467980aa 0x283605d8a0c94a3 0x297e216835b084d) (w 0x20b258ac0cb0071 0xb4c5ce4b1b887a 0x2e76060898096cf 0x2ef614982950f55)))) (q (q (q (w 0x2f8606c83430079 0xcba5f3c0bf0511 0x149444f4be98cb6 0x230445186b297fb) (w 0x243c4988814980f 0x13fc24c497592ea 0x2b1c2d54c09865a 0x1ae03586d4958f)) (q (w 0x191236acb0715ed 0x28ec41b46458432 0xb251dc5db05b2 0x2cba4d1c3271346) (w 0x1a7452d88bb15b6 0x1b9c45c88c11146 0x1cc43b487970dbe 0x203c2da852d0a56))) (q (q (w 0x301436e8893103a 0x25d62ad89750f96 0x2bde01a80330951 0x2c1a605c8a315b5) (w 0x16a606c6df1146 0xcb44374c0f83ee 0x23040354c118fe6 0x1ae37485ed0dbe)) (q (w 0x7dc0cf854f04f1 0x2c8416189fb058a 0x129a4fdc2e11666 0x12620d2c1a50a5a) (w 0x5cc3a184890732 0x1b9c34e86df1182 0x228c60586d48e87 0x14ac2dc89fb1827))))))) (q (q (q (q (q (q (w 0x230447286dd1126 0x21640d28af70dbe 0x44c6074c158dca 0x2c84607c2c50586) (w 0x305452d89fa982f 0x230436e88930b72 0x8f427249fb8dbe 0xf8c250c4a10b02)) (q (w 0x144402c8505070a 0x1924149889f13f6 0x1b9c34e87730b9e 0xf722c0c9750c92) (w 0x1404597489f8cde 0x1a742d382350a56 0x228c60588591126 0x1b7437388b91176))) (q (q (w 0x1f442c686df0dca 0x160438c87510f02 0xf8c1d845818ab6 0xedc2524719870a) (w 0x294e0068a5293f7 0x224c2dc82e1182d 0x192435e86dd0fb6 0x140411c8b2e8d7b)) (q (w 0x169c2da85b9147e 0x22ec45188930d3a 0x1b7c36e86e71172 0x205435e83910b1a) (w 0x1cb43b287930ab6 0x16064ba85810f92 0x24ac2068b091561 0xc4235ec4590112)))) (q (q (q (w 0xec24bac07f0102 0xe141f1833308c2 0x2ec5e94ab18a0a 0x284c597cb75141a) (w 0x20cc5574bd38a0e 0x24a4604483394b6 0x5b4242492989fe 0x258a60ac83707ba)) (q (w 0x30541d982f105de 0x2c1c02685db0cea 0x226c451869d034a 0x16e438187010e0e) (w 0x1e7c3b8873905c2 0x12862e784a09833 0x258c380811915a5 0x144429b85390b6a))) (q (q (w 0x1641c283e30942 0x156c4948c19182e 0x12863e788271066 0x209c25086090fc1) (w 0xf7424044a18fe2 0x160425088128a6f 0x2b4e4c687ba8943 0x1c1c34e8c199636)) (q (w 0x2ac460b82e10b72 0x20dc1ee89769837 0x19d602685db0cea 0x1eec60d891b0fc1) (w 0xb43e784a11636 0x1b52250c581104e 0x2ac07346d585d2 0x206c292825a81cf))))) (q (q (q (q (w 0x209c250891b9026 0x19c460a44a18b02 0x12042ed83b712ef 0x2cb260eca391837) (w 0x1a7433881a50a56 0x1be42ed889b1126 0x24a441986f50dde 0x1dc439c87f10b4e)) (q (w 0x209c09184e70f3e 0x284c59788130f9e 0x1604250855b0a0e 0x12862c088271236) (w 0xb6c13081f7161d 0x275459c800c8b03 0x2c3e318866a9237 0xe3a596c6310fb5))) (q (q (w 0xb6c3794b3980e2 0x160628385808de7 0x259260fcaf30905 0x83c2d448439086) (w 0x1282610c50112e6 0x14e40f944a18992 0x7c416141f39426 0x90e12182c48a73)) (q (w 0x308e250890b1051 0xad415d82e50211 0x4134817d0213 0xaee0d086ac856b) (w 0x1ab62938c1d0949 0x67a4bbc5db12ed 0x2ee42ea4c258312 0x2d840164bb9945e)))) (q (q (q (w 0x30a621e8b2a984f 0x19c41ee83b913f5 0x302451c84810bb6 0xee63a087a70fea) (w 0xee44b68b1b0f7d 0x230442c89a314b6 0x2f7434c86df0dca 0x205c414855b1846)) (q (w 0xee625087d31056 0xee2250c3ed0159 0x274440043b98992 0x27443f94c238ffa) (w 0x18c43de4c2b8fde 0x4ec13a4c2d8f5a 0x30846094c2f8272 0x146c296879b1046))) (q (q (w 0x239445185b50b72 0x1b74449852b1182 0x27443b6858d0dbe 0x16dc1708ae89827) (w 0x236c0d088230a36 0x1b9436e88591126 0x16de60988230b1a 0x16dc40889df1029)) (q (w 0x16de1dc84cd17aa 0x2052379c6f316e9 0x309c5ba49d393a6 0x2ba661480b91636) (w 0x2f52609cb6116e9 0x20ac1dc882513be 0x11c446743b98b6e 0x28ac3d28a2308da)))))) (q (q (q (q (q (w 0x216e0ce885a8b6f 0x65c56c86670c4d 0x199e08d80708c4f 0x158a35cc90b0d71) (w 0x1b3428f84a70462 0x2d3c22f423190b2 0x21e45af4b4f8b82 0x222e3b9888b14b6)) (q (w 0x11d416685ab146d 0x2d3c57a8af108a2 0x124c1c284e503f6 0xee429a85c308d6) (w 0x228c2648939184a 0xf8c4428bf488a3 0x170c49c853508d6 0x24e4612845117eb))) (q (q (w 0xee4264858d0dbe 0x7fc057806e88a3 0xe140cf84e504f2 0x14d423582df0926) (w 0x170a0ffc9390922 0x7fc2e1c493033e 0x13241dc84511272 0x1146221836883ff)) (q (w 0x2d3c57889f30e76 0x124c248838509ca 0xb41dc853508d6 0x15e426480431272) (w 0x4dc0a188d8969f 0xee46128bf5169e 0x2d4a5fac4c91272 0xee42358b4f070a)))) (q (q (q (w 0x7fc5fa85c31272 0xe20ffc9390992 0x3436040cd819a 0x2d3e17b8be30022) (w 0xee40fb82db153d 0x7fc016871900b6 0xb7408988d88e33 0xb761dc87190227)) (q (w 0x1a7c335ca570cd5 0x2d4e3b98b5e8e33 0x1c64057829b0dc5 0x2c3c34f47198922) (w 0x124c16e871896bf 0x9dc0578b5e8e33 0x124c0ce82a50922 0xe1455f8bf897eb))) (q (q (w 0x228c5fa805b05be 0x7fc38c858d0dbe 0x11d459f471985ba 0x1cec2bc8450967f) (w 0xee457885c713e6 0x2d7c17c800c88a3 0x11462288b3f1146 0x7fc0168491107e)) (q (w 0x124c2c686df05ba 0x132402183b90a6a 0x2dc4ab47198e32 0x1b7a39dc055033e) (w 0x1cec2c6804308a2 0x124c41f84c90772 0x7fc01683b90a6a 0x7fe16e87190922))))) (q (q (q (q (w 0xb7640086310fad 0x28a089c1131425 0x228c5af81110196 0x1712065c0b70dbe) (w 0x1244065445188de 0xda441f834e8197 0x10c2218491066a 0x124c228858d0196)) (q (w 0x284c2b981130b86 0x7fc2b885050a0e 0x32e26483b90a6a 0x32089c2f3182d) (w 0x2e9c17c835b1436 0x1a2c5af80b50816 0x7fe1dc85c115da 0x12445e4800d16bd))) (q (q (w 0x2bc419ac475089e 0x124c01681ff15ea 0x2c2a0ffc5790772 0x10344958abf0716) (w 0x291419a45739636 0x44c2b981ff0b8a 0x228c55885350926 0x32c016858d0dbe)) (q (w 0x2cbc02d41138772 0x32c558811303ff 0xcd602a8a0c8227 0x32c5e984c90225) (w 0x44e1b18af08197 0x102a1b1c5350b89 0xe241ad845f013e 0x10321adc02d1436)))) (q (q (q (w 0x445af457397e6 0x124c03745c3801a 0xb458d86fc8e33 0x25da37ec0cb0ae2) (w 0x1ef4356817301ce 0x34c149806b1786 0x132452f87d1017e 0x21642ad8af105c2)) (q (w 0x1b9c34e88bd0dca 0x20543d187750e7a 0x207446087f312a2 0x163436f88a308b6) (w 0x1ae06583b90dfa 0x1f443378bc31829 0x9ac2648bb90bb2 0xcac369887904d2))) (q (q (w 0x1ac400886f07ce 0x1f8c40e87f312a2 0x1cf43ba87a3102a 0x2164340869d08b6) (w 0x1b7437388c11146 0x1bf42c686df0dca 0x1782035c0cb0ab6 0xce43e885a5042a)) (q (w 0x104c264826904d6 0xf9c6088a390da6 0x20543f1881d0fe6 0xb743b9873d0eea) (w 0x228c340869d08b6 0x1b7c37286dd0dce 0x1ac23786fd0b1a 0x297a035c0cb0772)))))))))) (q (q (q (q (w 0x1bc2073c46f02c2 0x11bc57880e7085e 0x1b7c451845a8cdf 0x32c378c58d0d5b) (w 0x1cee17d8a368dfb 0x21be2e28af10a86 0x11d438b8bb3146d 0x291458d865310de)) (q (w 0x163436f88c11346 0x32c1dc866f0dfa 0x39c51b466f80d6 0x11445788a450a86) (w 0xbe42e340e788de 0x2a40a38a370a86 0x2f0c10a8293148a 0x1b4c43c87d104d2))) (q (q (w 0x39c16e83e70992 0x20543f1881d0fe6 0x116c39e87750f46 0x226445188590d02) (w 0x163436f86e50dba 0x32c03583b90cde 0x23cc008896680d7 0x2bc42a188d48153)) (q (w 0x39e2288a5f148a 0x1b8c13b819b16e9 0x24e448f4451881a 0x2bbc035466f90a6) (w 0x7fa37ec3b90ada 0x4435183b10ab2 0xb42bc8557064a 0x170423a84730ae2)))) (q (w 0xa4c44545578772 0x1f2c3fd8c0907ce 0x2304407881d0fda 0x1a7436e86810dbe) (w 0x2acc58d0dce 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897751),(4,1333096279047479334),(5,1540278907021025305),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106663500726277),(14,153941828894725),(18,106663500726409),(19,311984466277949301900057903110),(20,139652943757487),(21,121510263562434),(22,129758010237125),(27,106663500726289),(28,106663500767378),(29,106663836401810),(30,109414427410578),(31,17716936713),(33,11275534473),(38,15089778950057228369924),(39,130306960498860),(40,8120729636),(41,1058450378587398298),(45,13691617436),(50,4650225346454036124864693963181632453989154820),(51,1787944446839660562),(52,986391685037899923),(53,74962293196215708548546681),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,195721459228708),(61,122060220711059),(66,954864287079399575),(67,66528037658660),(68,1058467972988494019),(69,210015244574767),(71,1252047977422446613),(80,106663500800151),(84,4746633558828223189341617905713308),(86,1243008891927830546),(89,66498779238544706291056787),(94,954848893111279762),(98,1252017190694215698),(99,963883581633183830),(101,74962293205224557809197177),(102,968380583385440407),(110,963857191877664914),(115,77380661380309477253406935),(116,9150639029325103300719),(119,990909029164458135),(121,6789163015433339715732),(124,7969822195093500838038),(125,9187528006182219489429),(132,6369374840931826283952350211309586),(137,631422266487194895373143883963),(149,1860056470931521615),(152,15495535255487798001684),(158,972894628306198676),(159,64079857598088279416283282),(168,1085498917607686291),(169,118477608298061224646672390),(170,7969822187946138304648),(186,10805821596),(187,10805821592),(189,195720317820963),(195,4612194985665601437738),(203,1315075283132653602),(207,94569275629730),(209,1540278906819698713),(210,1612358492499599401),(212,1324083581899038754),(215,8781695141206178521257),(220,1035923583082487970),(224,11806195463339110604832),(226,2194800032385321308686015562851482927395126465505192361988),(231,66526292648004),(234,128105722486932),(237,1716003415128850559),(246,1342104578082299938),(249,8892389100502855819420),(255,1049459123996426412),(259,2535581008154745324392071835992068),(261,11216124833512066236456),(262,1657393389933281325),(266,1914088669464338473),(269,106663500767381),(271,11879686292),(273,77380144857964063808143528),(279,20770769650273719131777556246398287876),(280,1914091971288031279),(281,72543519098171279722184840),(282,1720571878760570927),(285,128452426897000134244384806),(289,846779546028302490),(298,117658147291287),(301,69827377873003),(305,97318457409704),(306,131954214576300),(307,131953275027624),(310,19949416075656205592215556),(325,572019282331656240),(331,8892402627796626964589),(341,140754199847065),(346,777511577262185825676904652828),(349,752167665607172152),(355,995399983804268701),(364,307032101584110996091390001156),(366,208921572098134),(374,118210252177567),(382,544983389372448824),(383,8523849849),(388,2292105426830165765949484571869188),(397,1540278906819960863),(398,11342741652),(404,14094852773211485650975),(407,1459212463857246274),(410,120410819035293),(414,1468220762757849154),(415,1468229558850871362),(423,1035945575865442498),(426,1117021358501953596),(429,42373929596212901827490957107138257043),(430,1049457474862760073),(432,4685954936513042751538),(433,1153061708514549982),(464,128656686538949),(476,1144050660432199899),(478,68623971425746554798493513723249033222),(479,16711852201),(481,1044953874698895496),(485,8117553783566612283539),(494,1513271052884099148),(498,131955422773452),(501,1148554810351902895),(523,1540278907021344790),(527,1148554260529397950),(528,1896063277583310873),(536,1121517267924459716),(537,120960709206169),(552,8080633278769902452884),(553,1080992568865448047),(557,208922914275453),(562,14832845012),(563,112162736734356),(592,10182985580287610781717),(598,231454580465734),(603,9408915964910835654815),(623,131407344656581),(625,8781505959783715651753),(638,16711868585),(641,2515296122368746694291070814126084),(644,16108069098),(645,3121521),(661,210015244574799),(665,127008492937429),(667,1585451794304712780),(668,855787295844196525),(679,112161730027669),(680,8120508441),(683,42706479998929957724519377911114539195),(684,579425459516347128866124202090),(687,106397278551262326436593696),(697,8117526766917455691931),(701,127006345126038),(704,1085496715363328169),(705,1144027566728003710),(708,28723265586),(713,544982289659396116),(717,9372026984762365960366),(718,1148554810352271576),(722,14647012050793696116740),(727,4612172455021604470804),(731,986407080079851673),(733,572017632728301606),(734,210562315886614),(737,14020453339808757203102),(746,14351864145614343290884),(747,8121057348),(748,14499438098204019703812),(749,14499483139698522718212),(750,14794586003383372529668),(751,14794631044877875544068),(752,14610163604140780027908),(753,15089787958356128956422),(754,140200283259030),(755,24093122670),(756,3481897),(757,188022326992915),(758,3547457),(759,70730351788226115544768659),(761,3252489),(762,2924887),(763,1582216129875072045039775274549252),(764,1787960941326123026),(765,28253503538),(766,14942204997467551956996),(767,3514711),(768,14351918195407746891782),(769,3137877),(770,14610172612439680614406),(771,3514715),(772,8523849787),(773,122060220833942),(775,3252501),(777,3252503),(779,3350807),(781,117269973957713831009583108),(782,3449113),(783,18858582072),(784,3186971),(786,3383643),(787,1825610005947136752539713860313122),(788,3350821),(791,3449129),(792,25502392379),(793,131400163369067),(795,3416379),(796,3416411),(798,27985068082),(799,3219787),(800,3383611),(801,3285329),(802,11476992165),(803,59152836500852785484785768382091804676),(804,25233924137),(805,94569275646117),(809,15705358483),(811,3219781),(812,3252549),(814,3187015),(816,12064512921968861904900),(818,3187019),(819,8080606256072827879579),(821,7158174459200237707385),(823,70730351788229412938596499),(825,9187514481086934876322),(826,479136183398838475253724136593700318920708),(828,8080628771871941566628),(829,3449173),(830,13577560311164933357676),(831,2891897),(832,3383639),(834,3449175),(836,1035934577795940454),(837,71032583252144118314819770),(838,1053948976305422442),(840,1144020968852832382),(841,1116999371088609400),(846,3514721),(847,106663500726396),(849,8228243272802927886523),(850,66527701696548),(851,193132549882357634578994298886),(852,2924885),(853,8634067138823836876949),(854,207273646833789),(856,572019281995743270),(857,1711563583819587691),(858,3383659),(859,3416427),(860,2973817),(861,3481963),(862,71032583247640519895449786),(863,1148554260529397982),(864,954869784503271508),(870,3481969),(871,10201563257),(873,27716632626),(874,63140905975311754404091080828623306756),(875,1441184869328953369),(876,136904701550776),(877,103915124465826),(880,25636626463),(881,101166345371796),(885,4612194985665668546608),(886,68726657941564),(888,128655343722617),(889,8154447286008555176105),(894,636376142485881677006899994745),(895,1711507508860797053),(901,118761551593629),(902,981903480318427332),(903,12751937686),(904,13758865594),(905,1157562009069781155),(907,1004420374849577106),(908,129205636817042),(909,9371950409822120460434),(911,986400480124199067),(913,131957099831405),(915,112162736603173),(917,96721887745345894692323388),(919,13355951675504417628234),(921,1144042956669296749),(923,117661972267091),(925,1148531167496355964),(927,77077655076579184211435710),(929,25300672537),(930,144292685089085652270550895188233391587332),(931,572025879535271996),(932,8892402629996254372016),(933,279798931323641768027426439172),(935,1044957723593662600),(937,188022595969046),(939,819548647207832387062027304964),(941,186922681647181),(943,252567273843945207960996896772),(945,195720250761257),(947,1270046982970499095),(949,68623626614880074231399253414498058244),(951,17181909145),(953,2883601),(955,140754200355029),(957,15121510078609214046209153087049875460),(959,11073953900),(961,16711467071),(963,9408956492909703970936),(965,12349243453),(966,140200283160637),(968,12752191511),(970,17181909161),(972,140204444623064),(974,104465954054307),(976,8486457138193741676696),(978,14429765785),(980,23019380798),(1046,118761551593625),(1047,196825936879654),(1048,66525956866098),(1049,8388976681),(1050,22885146732),(1051,14462598659850004201478),(1052,1582191371073917402547305542893572),(1053,3449189),(1054,1148538865957069002),(1055,1148547112361484495),(1056,277323052425806752179342671878),(1057,8523817019),(1058,23892107372),(1059,1541626551262151142884897198227460),(1060,140754602877087),(1061,1612350796187099174),(1062,391859902328913940),(1063,81919455436822),(1064,72544183126891644503171193),(1065,999920078253678739),(1066,1148548761293119647),(1067,186926976639058),(1068,3481959),(1069,12617883817),(1070,8389533764),(1071,1148554810352320734),(1072,1148549312122773662),(1073,3121515),(1074,1630371791967707210),(1075,1630365194897940522),(1076,1153058409979633848),(1077,2711877),(1078,1121518367436087446),(1080,3121511),(1081,16711467158),(1082,1144031967324389459),(1083,186923084324869),(1084,1540287703248683087),(1085,1540287703517159503),(1086,572015983461023794),(1087,3137879),(1088,15503909077),(1089,1148550411634393254),(1090,1153061708514156719),(1091,3088681),(1092,140200283406502),(1094,1148538315932745878),(1095,3088743),(1096,66527836299334),(1097,3383679),(1098,69827109044280),(1099,229254013558852),(1100,3416405),(1101,3449191),(1102,11342758038),(1103,1747458233507364940),(1104,193141617416390632146481496068),(1105,3416445),(1106,563016481055932472),(1107,68727597400120),(1108,1153061708514517182),(1109,1058466323385409690),(1110,16711663766),(1111,186922815889413),(1112,67103463590368790980288686),(1113,195721459277860),(1114,16711876777),(1115,3088705),(1116,3449209),(1117,28186746909),(1118,3514649),(1119,16712007833),(1120,3416421),(1121,544983389171138616),(1122,210015244394575),(1123,139654688800984),(1124,196825936937063),(1125,1153058409979633880),(1126,17181909207),(1127,113262516822174),(1128,127005942423702),(1129,15503532182),(1131,1153061707843354831),(1132,140200350539930),(1133,1612358493171146790),(1134,1612358493171146822),(1135,25569361956),(1136,25637150847),(1137,1540348734532976662),(1138,2916357),(1139,13577366650333441122352),(1140,986392784549527699),(1141,16712007896),(1142,25502392433),(1143,8120631328),(1144,22817710085),(1145,7600896323567142273179),(1146,193515724398613),(1147,190221619224602),(1148,4685936913318104653894),(1149,1148554810352296158),(1150,1121523864993988761),(1151,101716705083529),(1152,572025879535648830),(1153,186931338715141),(1154,140754200436905),(1155,66526158405700),(1156,128651249950725),(1157,3448953),(1158,8523817022),(1159,3407993),(1160,113261375971486),(1161,2924665),(1162,15503909017),(1163,122060220801174),(1164,77380144830941916288123055),(1165,549711573732233570169027461267),(1166,8560329682882036834440),(1168,7017978669537972966061498037223428),(1169,3121273),(1170,8389599340),(1171,68727597834347),(1172,8389304397),(1173,120960574849171),(1174,209462670016532),(1175,25502392427),(1176,27985420395),(1177,8389599339),(1178,1035941175671111782),(1179,14315015698961427202052),(1180,14832795821),(1181,107603253310705564678078532),(1182,25233924121),(1183,896368328881499156793367478314),(1184,15503343722),(1185,1441184869865881625),(1186,11141300287),(1187,195720653922372),(1188,1765472632016846924),(1189,208915598762044),(1190,12349374485),(1191,102266259726501),(1192,195720251088973),(1193,986399931912011934),(1194,23622557721),(1195,11007107220),(1196,117571246064808974679588868),(1197,77078171639458092874580036),(1198,1612358492768493606),(1199,16711647396),(1200,11806479191216354689049),(1201,1117005968963780728),(1202,25636626491),(1204,10330361346455935025160),(1205,122060287959199),(1206,991257),(1207,178126521458757),(1208,544983389372350514),(1209,8121057316),(1210,175926021652497),(1211,58488303637553524811245622142181621764),(1212,24764194924),(1213,563012083211141200),(1214,186922815889428),(1215,140754200363177),(1216,2089303612203088261587729672962052),(1217,186922815889476),(1218,277323052425806751079696826372),(1219,1657386792662171689),(1220,544983389372350486),(1221,1711499815501119613),(1222,2883609),(1223,3407897),(1224,10920981429183024775176),(1225,25502916733),(1226,1144036913717919918),(1227,188186834760201105790816354310),(1228,17181909224),(1229,1076488965346123938),(1230,7969961806681882173576),(1231,3137895),(1232,136904768676024),(1234,210015244656743),(1235,1148550411903025342),(1236,140754200436951),(1237,77380661380285835404099735),(1238,23622836285),(1239,127006345199785),(1240,202868284858475),(1241,981901272838471763),(1242,117110606168211),(1243,9408839389970053709975),(1244,1603474988974596164),(1245,1612350796187099206),(1246,208915598811243),(1247,1121514515453911176),(1248,27985420401),(1249,3121505),(1250,23690453052),(1251,8389099552),(1252,16711663639),(1253,16710623255),(1254,139654688604344),(1255,563012083210747952),(1256,69827377897575),(1257,1035897741606068337),(1258,999919526551707795),(1259,68727597793336),(1260,13208949749337790668870),(1261,1153061707239186583),(1262,8560262144282265665672),(1263,8389599345),(1264,68727597834296),(1265,23622975513),(1266,27985420396),(1267,990912328102273171),(1268,495452589698728006),(1269,12349390911),(1270,210022760964158),(1271,136904701313177),(1272,3514448),(1273,1148548761561784510),(1274,3023169),(1275,3800421137436423536662),(1276,8634031058344133632084),(1277,1612349146651041871),(1278,23622819869),(1279,1657386792527724585),(1280,210015244607591),(1281,1148547113099706558),(1282,8191345281054673428652),(1283,855787295844130979),(1284,1058450378654703791),(1285,69827377897579),(1287,188022595969094),(1288,1067481766225600674),(1289,132507057873052),(1290,963886874597425235),(1291,70730388551099426396192927),(1292,7969822195093433688212),(1294,71032583247640517277892755),(1295,1441214007192395801),(1296,2679109),(1297,118210252177561),(1298,11806461204855593074729),(1299,98228100742947845613682694),(1300,113262516986019),(1301,122060287959193),(1302,13577312604388932247593),(1303,14351949740946371952644),(1304,12175328514744127152194),(1305,128657827389637),(1306,202317723713613),(1307,113261375897724),(1308,2883613),(1309,29231415499001094665654242567843471907301810552836),(1310,188022327517206),(1311,210030344265807),(1312,1333096278779002897),(1313,136901815509156),(1314,1153061708514418895),(1315,948299853156998838841457639428),(1316,136904097587353),(1317,140754603040943),(1318,188022327042067),(1319,3121184),(1320,999919528095088794),(1321,927837192025522216),(1322,66801121355896757796634760),(1323,8389599291),(1324,4686036004053235204121),(1325,195721458720809),(1326,104465954103459),(1327,128108004565142),(1328,8389492761),(1329,2892123),(1330,188022327517254),(1331,188022327386179),(1332,990910129816936596),(1333,120960709206212),(1334,1582191376212774491127563522457604),(1335,1612349146650714147),(1336,1441185968840581145),(1337,210562315886617),(1338,96716353235677842633973797),(1339,1053962722549948575),(1340,1121528813870317752),(1341,1153061708111732943),(1342,95119232762004),(1343,188022327492615),(1344,1720444884227702831),(1345,202317723713553),(1346,1697919189308506192),(1347,596758434229866654253490356375),(1348,209463072669770),(1349,190221619208218),(1350,8670843500392709537940),(1351,1441255788365873184),(1352,616563659809352240933761245338),(1353,24764194929),(1354,1121518367436087494),(1355,188180185631299740482142339076),(1356,16711663782),(1357,9408803352925690847378),(1358,104465954103465),(1359,140200350539946),(1360,104466155413658),(1361,1035945575865442501),(1362,122060489261253),(1363,16107839691),(1364,1080985971058180305),(1365,15906717853),(1366,117110606332057),(1367,25502392365),(1368,1085496717511139533),(1369,68726725165106),(1370,8855310942778535420013),(1371,1724175665335251888982071854546948),(1372,136903694680233),(1373,3514393),(1374,3121177),(1375,990912328102264981),(1376,208915598770235),(1377,2883615),(1378,122060220342422),(1379,14021056788617881100317),(1380,102770500975310554949681181),(1381,1531271707766693965),(1382,1441185969377509405),(1383,8120844338),(1384,1153061707037786271),(1385,193530690732152),(1386,8389599292),(1387,12684599417),(1388,12175256455500821782597),(1389,25502392397),(1390,70729207950471509595930778),(1391,1148547110146531482),(1392,1058450378587496602),(1393,1157565308611715307),(1394,1148521271623278762),(1395,186923084324884),(1396,1049459123996262553),(1397,3121473),(1398,1035932928931324066),(1399,140203706269883),(1400,1148550411768807614),(1401,210015244001311),(1402,1148547112294277310),(1403,24025817095),(1404,140754603065531),(1405,9187518994583777738888),(1406,1044943978355556433),(1407,1720444883825385534),(1408,8560118005452406923303),(1409,8117553799512148492474),(1410,140202162307231),(1411,25502392349),(1412,1058466321975730331),(1414,102265051635863),(1415,14020399296612423319677),(1416,1080966173539803194),(1417,851282594758877330),(1418,106663500783767),(1419,129207046258839),(1420,1058464674117894338),(1421,14295793817),(1422,927837191354384408),(1423,23891640325),(1424,13691756731),(1425,112162736898212),(1426,1035929080640585878),(1427,1630365194897940554),(1428,126458200178887),(1429,120960776315033),(1430,1711494314721255526),(1432,8191340768108593004690),(1433,102263105224767),(1434,563009332888379442),(1435,1053963822665654466),(1436,8633995072433504403602),(1437,968380583385489559),(1438,1153061708514443471),(1440,122060220833999),(1441,5172628537921050188437159993917508),(1442,1148544913472209071),(1443,963877533245440151),(1444,8523364149236147142803),(1445,119860459299015),(1446,121508652843165),(1447,77076843347766401886961748),(1448,71939794188730202729169068),(1449,12987012273935843950596),(1450,927843789497942074),(1451,121508518387863),(1452,77077212341207866380173498),(1453,631421661544606689548570247354),(1454,9187518994583777738920),(1456,130304477339796),(1457,121508719968428),(1458,121508719968421),(1459,4612194985665668538409),(1460,68727597391928),(1461,9445881496906719543446),(1462,130304745775252),(1463,136354945187960),(1464,972894628306198681),(1465,118211795779737),(1466,121510733455532),(1467,8781695141206715383966),(1468,1148545463832141990),(1469,132506654990502),(1470,563010433741979690),(1471,1711499814158442582),(1472,145655974592827369775372087065332959723524),(1473,1153061707843092655),(1474,1441214007326613529),(1475,140204444623061),(1476,136355549888580),(1477,986394981894971547),(1478,129205636685970),(1479,72846488553457668425375913),(1480,140203236196527),(1481,64079267288767121828520082),(1482,15503384722),(1483,12752117929),(1484,1148554260529266878),(1485,2292112849937298661624139822972932),(1486,17115575191167699038926685329665687556),(1487,15503704233),(1488,15503909015),(1489,127008022970543),(1490,1148536115768443027),(1492,1148544912465404070),(1493,140201558565055),(1494,104465350074518),(1495,14351828114618972332050),(1496,11611218068),(1498,8560244127685068505224),(1499,981888635099136155),(1500,1022656043621925392297821782020),(1501,1531343734435389508),(1502,92369178271801),(1503,1053963273782206618),(1504,68727597834276),(1505,1612347497383321641),(1506,102815747006615),(1507,13135162773048992120900),(1508,9408902456310104449197),(1509,963886880972759098),(1510,594281948913591283153782874195),(1511,1603413424443719748),(1512,229264282435652),(1514,1144050660901961848),(1515,139651869827258),(1516,140201558532259),(1517,76775645036653102304133246),(1518,1693493109143355513),(1519,16108044397),(1520,118210855977111),(1521,1148531167496462499),(1522,8855310942778535420025),(1523,12349390871),(1524,1837514832556367938),(1525,131957099798596),(1526,208923853258859),(1527,16711483540),(1528,42374172997504523615101788965152473156),(1529,102265185853589),(1531,70730351792736861527957666),(1532,103365435662484),(1533,1053968765165731951),(1534,572023680311025720),(1535,1053953926456688786),(1536,8855473085557985108026),(1537,4259929638372363518329334689455885696635027460),(1538,1693489815038001258),(1539,229260523446379),(1540,195721459048525),(1541,27985420365),(1542,25301065757),(1543,8670956115124821655739),(1544,1117010369560150093),(1545,8744752106866795282580),(1547,1058466322647072955),(1548,1585403422572052600),(1549,58488303632600253496829582756116742148),(1550,7139685502026398131937204120895492),(1551,210030344265759),(1553,1080981566836760662),(1556,14765695129),(1557,1080980467325132884),(1558,208919692771352),(1559,12349350045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475635,get4 s2475635 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475635 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c2ed81531475 0x28f41498bc310f2 0x30443e88a3907ce 0x1dd440a87f31002) (w 0x13242ac892f0e7a 0x1a0434e85ed0ee6 0x1ba446088a310b2 0x1b7c37286dd0dce)) (q (w 0x1bf423785570b1a 0xab4065855b0772 0x11bc07340cb80d6 0x54e1798af081cf) (w 0x2daa2acc3b900d6 0x11d437ec2f31356 0x32c035855908e6 0x24bc400406b8772))) (q (q (w 0xbec17c89628197 0x1a2c249869306b6 0xee401685790d7a 0x269c035881b0ae2) (w 0xd6e1dc806b1036 0x2f24037844f1255 0x124c55881ff0922 0x15c4016835b0f0e)) (q (w 0x7fe1dc806b1036 0x1ac1dc82f90f0d 0x14d40ff83630b8e 0x7fe03583b91036) (w 0x1a7437683271831 0x1f84169894b0df2 0x7fe0ff806b104e 0x115a1adc5430b8d)))) (q (q (q (w 0xd8e1c48b511272 0x1e44bb81710381 0xecc1b18c051786 0x296c17d82f912c6) (w 0xb842e084c90f9e 0x1e7c3b887390ab6 0x1be434e88b91136 0x20ec60486fb0bda)) (q (w 0x1f8416985ab0dea 0x15b42b888270fe2 0x176433885368383 0x1b4c43c809304d2) (w 0x260c1f3897d0656 0x7044f983638ffe 0x1dc439c855b0ada 0x1a74342867b0dde))) (q (q (w 0x1bd441d8c090df2 0x1fc43f082d30b56 0x39c1b141c1904e 0x1a1434e8c090382) (w 0x1bbc37c883b0cf6 0x7fc3f885ab0dea 0x1dc439c855b0772 0x1f8441382d31026)) (q (w 0xee40a980e780d6 0x70625686f482a7 0x150c17a811309c9 0x15c4442411383f6) (w 0x64c3e741138226 0x20ec264898100f2 0x2acc37a80970296 0x24bc51e84130906))))) (q (q (q (q (w 0x1e7c39c87f107ce 0x1a5c34184ed0ffe 0x7fc2ab86fc83ff 0x11cc41388131262) (w 0x206c116846f08ea 0x39c0a987870226 0x1162035c06b0772 0x5745f940e78ae6)) (q (w 0x117a089c459081a 0x4d416f41538746 0xbdc4ea806c83ff 0xd8e1d7845685bf) (w 0x172a256c06b0ba5 0x3c55a453782ba 0xb4c5884557801a 0x228c2acc5a70b56))) (q (q (w 0x155c560456d8dbe 0x15b42c6455796aa 0xee22bcc06b0ae7 0x1d5a338c4ad0b8a) (w 0x135451a8ad9062e 0x1b9435b86cd09a6 0x16340468b890dbe 0x117c22b8137023a)) (q (w 0x151c1e68bdf103a 0x208c22280750766 0x14443f187750e7a 0x1724125873a8d7b) (w 0xee433886bd0ddb 0x12b62bc806b095a 0x2d6a2bcc2fb1731 0x1cc2a943d187a2)))) (q (q (q (w 0x1c441c746bd80ea 0x89409a805a8e77 0xe1c08e845e8eaf 0x172a437c075002a) (w 0x144c3fe488b85f2 0x5cc3db48d58ff2 0xf361e6838e923f 0x1f7c4b3c9870f81)) (q (w 0x65e314819692ef 0xed431346298cda 0x22cc2b0872f0732 0x20ec36686bb03d6) (w 0x1bdc1aa818704ae 0x2b0416989cf0dea 0x13a44098513104e 0x1ad436341879036))) (q (q (w 0x1ac2bc43558ac6 0xee42a4854712c6 0x11622bcc4ad0ce2 0x61a313c0891716) (w 0x20843f084cd0376 0x1ac2bc8445095a 0x115c5ab845e830f 0x1fb429287f4895b)) (q (w 0x200c29287fa8af3 0x268e52487a08ce3 0x257457f81a10f05 0x24c43c1c6af0e02) (w 0x2c94248821a92bb 0x269e14e849317de 0x20624d5c4c5030d 0x25324e7c9d112ba)))))) (q (q (q (q (q (w 0x19ec459897d0322 0x25362ac86f51076 0x132c506c9a7030d 0x16bc3f74a1b830e) (w 0x144c5b34a3b8ffa 0x2d9a55ac7ed0f86 0x25343e287fb11aa 0x2941668a3b156a)) (q (w 0x64414e827704e6 0x1bd441d849b129b 0x61c50d8bdf08b6 0x28ee0c384cb1356) (w 0x1a7420a814b0905 0x169c37a86f90d0a 0x2f2c3aa8513040e 0x1f7c3ee87d70faa))) (q (q (w 0x2f7c51d871d0f0a 0x2b32103c9ab1436 0xcac0df86470566 0x126c253826b09aa) (w 0x1adc2f68bcf12a2 0x1b4441d889b0bf6 0x9644c386cb0d92 0x2f7c3d187750e7a)) (q (w 0x2834411881d0a26 0x20041f384cb0fa2 0x61c10387e30fe6 0x2d9c3e141bf9356) (w 0x26ac4e78bda840f 0x61c2658a0d030e 0x273e10d86e28567 0x273c249873b0e25)))) (q (q (q (w 0xd141a189db0b2e 0x10d452f8425095a 0x1c4e0c384cb030e 0x268a159c1bf0566) (w 0x230424d8191053a 0x109419b84a50d5e 0x61c506843517be 0x6fc389882b0a36)) (q (w 0x132c15989ab1046 0x10ec46341bf830e 0x1cee01d88728567 0x22b2463c4cb134d) (w 0x21bc1928bab095a 0xbec05c80dc9347 0x6244398a9904ee 0xcd44d18495031a))) (q (q (w 0x231c2848653005a 0x6fc4d582b30e26 0x207a0dfc187053a 0x8ca4edc4530a26) (w 0x2a2119c03d00e2 0x2836036807100de 0x20aa1d7c3af0a1d 0x81a51dc8230a36)) (q (w 0x2d9c3e4420793f2 0x286c407845309d6 0x26ac4088817102a 0x61c26581bf0fb6) (w 0xa744ab87a093f3 0x269c40780790322 0x20ec33d83f9014a 0x13dc0c385a70dea))))) (q (q (q (q (w 0xf9c40a89ab1022 0x1fac4fc87130ff2 0x1c4e0c384cb037e 0xb845c28ae90f69) (w 0x17142e585ed0b2e 0x2d9c56085110df6 0x132c40884f70f92 0x61c38989f90fb6)) (q (w 0x61e0df88151356 0x2c920dfc4e9130d 0x18243fa471381b2 0x9d24d5c7d50fe6) (w 0x268242bc58710ae 0x4cc05e49a1853a 0x6740ff40bd813e 0x2f413b827517de))) (q (q (w 0x1c443ab41ff88b2 0x2f605e827504ee 0xe8c5b18b4d08d5 0x7fc05e845f1272) (w 0xa740c385a30882 0xcdc1eb8366817b 0x1d5e61587f483ff 0x5da4fcc2a90b45)) (q (w 0x25620a2c14502ae 0x2f84212495987e6 0x77a50dc435084e 0xcdc57e4acd833a) (w 0x23f615488fc95d3 0x20da2ffc5ff0825 0x69c2534af18a3a 0x20418941a78a3e)))) (q (q (q (w 0x69c2ea4afd80fe 0x69e2ed8937106e 0x2b62027c229009d 0x1a2c0444ad9872a) (w 0x276e25189da8d17 0x16da0f9c05503e5 0x11bc5ac45b78536 0x2c2e1fa8bcc95ff)) (q (w 0x285a355c4050d55 0xcec47c4a1780e6 0x8ce012823291f3 0x246a07dc44101f5) (w 0x4449d491b8236 0x191e58f86469277 0x19233ac7730ce9 0x1dcc60e4065803e))) (q (q (w 0x276e2ad89da963f 0x285a546c4911519 0xbe45d14a1782ca 0x1c4e0098712965f) (w 0x2d4a4dbc0db136d 0xfa40324b3f803e 0x2c7e01a8b1e80cb 0x16725a6c6091005)) (q (w 0x1fb22cec4c50882 0x3c3604b538a26 0xd6e2e6835a8d83 0x1b0600680110d81) (w 0xd6a5abc4f71049 0x132c5804b5985f2 0x144c47384a7054e 0x22d2473c7ed156a))))))) (q (q (q (q (q (q (w 0x2e5c4d34ab58882 0x64447382f91603 0x20ec44d86cd1166 0x13dc2d486f50dee) (w 0x2f423a84730d82 0x1b045ac87ef05a6 0x1fcc05e847508e6 0x1ac40d08a9891cf)) (q (w 0x239c4d542e785ce 0x1c48888728d63 0x11d42398b5911cf 0x73414b49ab817a) (w 0x61445181b91582 0x110420a80850d06 0xf9c05f84c50b46 0x22b454c829d169a))) (q (q (w 0x2ccc3d488e2810b 0xf141e980851056 0x22b405f8163000e 0x2f44d58029132a) (w 0xa5e55e8630810b 0x17540b9860d0159 0x9ac1348a390906 0x260c4be8a7f14ce)) (q (w 0x1a142fd869d115e 0x18c437a86f90cf6 0x264c42b47a987ce 0x264e44c88a30c7a) (w 0x253445949ab8d06 0x2e5c41d8b0109ee 0x1ff416e82f90dea 0x11cc23a87a9018e)))) (q (q (q (w 0x20724a6c0bd010a 0x1a1c42c884b134e 0x22b40d080bf082a 0xf9c17c8b971532) (w 0x25344008a371046 0x2f423a8473010a 0x25943d4882a929b 0xf9c20a86850e06)) (q (w 0xa44ca88ad017e 0x1ff25a6c94d017a 0x26545a6880305ce 0x1ac4042894d0052) (w 0x2d645aa4085817a 0x28f2173c47308ea 0x265445680bf1356 0x2f2c3f182e70052))) (q (q (w 0xb9e14e87d70faa 0x1f8c45189a71315 0x22b405f84150d06 0x11d45aa82f9172e) (w 0x236a358c0bd08e6 0x2fc51e868710b2 0x265454c88ad0342 0x1f7c35880290fca)) (q (w 0x1f5c5e587d505ce 0x2052042c0bd010a 0x1f6c3fc87eb0f52 0x1ea43ff4085810a) (w 0x2f604287f10fc2 0x273a173c4930c4d 0x2e5c1438a5d0922 0x21405e88268c4f))))) (q (q (q (q (w 0x2f624986e2810b 0x6c01b8a4711c1 0x4400780c7051a 0x24d43608911000e) (w 0x168a00dca37001a 0xa3201bc441098a 0x1c2343c2871522 0xcba358c4910926)) (q (w 0x23862528a350672 0x139249ac2f5169d 0x117c49c83af0582 0x2bd41c48547107a) (w 0x124438c42c188e6 0x20f61c588b0875f 0x22c6039847505be 0x2b7a4a6c11900a6))) (q (q (w 0x25321d7c3af0236 0xcc4fb499585ee 0x158a4d5c0350062 0x13ec3a5425384a6) (w 0x24d456886c093ef 0x24d61f585cd148a 0x27d62b189f50625 0x297623a82f70b91)) (q (w 0x802548c3390949 0x1c2f24ad19542 0x11d416f45e59222 0x1d5e3ab87ea85bf) (w 0x2d362e88795134d 0xebc0078be31299 0x253445885e4929b 0x2145a683af0582)))) (q (q (q (w 0x3240514b4d8b16 0xf9c42640c9815e 0x1bc036801a909b 0x6e2ad86b10d22) (w 0x1ac617880d51159 0x15fc15e81cd1531 0x9c402780a3150e 0xf141e58151098e)) (q (w 0x3408d838908be 0x73443942718d62 0x9d426e821b0afe 0xa9c248827100d2) (w 0x117c1e28151098e 0x1ac4006811b0712 0x139415e88ac839b 0x290c13b804f0436))) (q (q (w 0x341e58389039a 0x1ac40a882a70922 0x5441778b0082a3 0x12442c580850036) (w 0x5464d38b4d0037 0x23ec52284750bc9 0x124c0a883af0b9a 0x5462c58085169a)) (q (w 0x208a0e6c5d10f29 0x1b342d382718cfa 0x16d438087051146 0x261a15ecbdf08a6) (w 0x276c263c92f0a16 0x2094415881f0fa6 0x2f7c0e682bd102e 0x2ad412a41cd82a2)))))) (q (q (q (q (q (w 0x21417988ad0596 0x86433c42bd8b16 0xbcc5cb82bd0402 0x1a3215ec58b010a) (w 0x732285c853140a 0x1e7215ec151057a 0xa9c15e867985e6 0xaf60e6858b010a)) (q (w 0xa7415e884f0dc5 0x73417988ad017e 0x22240c6858b010a 0x162c04281cd053a) (w 0x19f657586d6839b 0x1fcc3e18513098d 0x7343f587ef0fda 0x7360a88bdf057a))) (q (q (w 0x17e43328183127d 0x25c19c85e1126e 0x1a7451e84131472 0x1c0438386850d6e) (w 0x21f427884ef0e06 0x20745fd88f90b6a 0xf9c39e882b0f46 0x22c58f8412857b)) (q (w 0x264c52386830d2e 0x13fc28087310f2e 0xf9c15e873309da 0xce40c1826c857b) (w 0x28f420984d5012e 0x1c0c38086850d6e 0x20745fd887d1402 0xf9c39e882b0eea)))) (q (q (q (w 0x2944228276898f 0x1bd441d867b12fa 0x173415e84c70b4e 0x7342ad82a7120a) (w 0x162c04282ad02a2 0x272c2dc45f9888a 0x1a0c3808a3d0d63 0x211640b88151326)) (q (w 0xa9c48285cd0bf2 0x24122fcc3e7039a 0x96c3f9484f8b9a 0x1fac3fa85790fda) (w 0x7340a8884f0bf2 0x1b8c0bc826c8bf3 0x25f419580a50126 0x19ec53f88af1306))) (q (q (w 0x169c4c986f50d06 0xf9c15e84c7166a 0xa74422829d088a 0x156c2c58085055a) (w 0x7340a883e70bf2 0x291452e85e4857b 0x21415e83eb0b9a 0x1fd215ec1cd0b16)) (q (w 0x1fb43f9893512ba 0x5440e682bd0fd6 0x269a0a8c58b010a 0x1fe461184930036) (w 0x200200dc1511006 0x6c3fd867104b6 0x6e0a887f91006 0x17345228a5d018d))))) (q (q (q (q (w 0x22c406341cd87d6 0x7341d782c1129a 0xdec0be8628857b 0x261c106872f10ce) (w 0x1b3435d832b1166 0x21741ed83d91076 0x32c4bd86f50dee 0x1fec5ef88d51002)) (q (w 0x6c0e687fd057a 0x11140a887e70ff2 0x280200dc58b010a 0x180c4be40cb8b7a) (w 0xb842dd41518b72 0x13dc41a897c82fb 0x7363ab8811102a 0x83601c803b0511))) (q (q (w 0x277215ec2ef1539 0xa32160c36d063e 0x2cdc22c44c7831a 0x13f400d45bb88be) (w 0x16de21a85b68b7b 0x1c4c5f781891725 0x16f42db829d0f42 0x1744466401b8036)) (q (w 0xdb41d383e48b6f 0x131447543a786de 0x90e12182c88b7b 0x20522fcc98d1859) (w 0x6b40f04603965a 0x10d455c41e184be 0xf401c842c8c53 0x1da43cb85f68ce3)))) (q (q (q (w 0x15e43f545f78e62 0x76e0ed85a68af3 0x1c4e03980751079 0x4644ea805300d9) (w 0x27443dc40538e26 0x308c3fc47138f6a 0x7c4502806e8e63 0xb0a3cbc85303f2)) (q (w 0x20d613182170442 0x1ef241ec3830761 0xf241b347138e26 0xaf615082bc908b) (w 0x16c65ef88df0b61 0x21f617b82f50bc9 0xdaa458c2a1135d 0x2fdc01e8025154e))) (q (q (w 0x2d7246fc85308ae 0x115c5fb803d154e 0x122c247848d10a6 0x9457d49058036) (w 0x123c5528aa9007a 0x3c3384935891a 0x130446f46718022 0x1234247848b120a)) (q (w 0x24d400d49058036 0x25ee1a38b5c926b 0xf434f86330971 0x123c4a086910076) (w 0x92c2aa4633891a 0x54e0a985ee8497 0x122c49a89050236 0x50c03445558036)))))))) (q (q (q (q (q (q (q (w 0x1a649c846b0402 0x46c429845f0746 0x1234247848b00e2 0x155600d855500ee) (w 0x54e08d815310a5 0x123c245866f0c65 0x155600d85550976 0x1cc2f7cad10595)) (q (w 0x914474806e8cdf 0x904474459b8b36 0x166c5bb84b900de 0x233c12584b88b37) (w 0x17442cf424b8b36 0x12e408d85ef04fa 0x92c03b83d300e2 0x122c247848d0aaa))) (q (q (w 0x9bc2d1424b8036 0x108c20e82430146 0xf45bb847f0236 0x155412584b1079e) (w 0x12fc00d848f091a 0x12fc00d424b8036 0x168c0788042883b 0xd2421a82c10852)) (q (w 0xb060db84b881e3 0x98c56e804f0afd 0x12e42f789390362 0xf141e9811b0796) (w 0x11fc014871b079e 0x12345ca873a8053 0xbbc5a443cb891e 0xa423683cb001a)))) (q (q (q (w 0x122c247848d0aaa 0xa6125801b0976 0xa408c81650cdd 0x6c2aa848f0916) (w 0xdac1d483e48053 0x9403888df0056 0x6c246848b007a 0xf639587ee8057)) (q (w 0xae015848f0035 0x1a2125c2f51689 0x3422f838906fe 0x92c009811b10a6) (w 0x5d2034c01b0052 0x107401543cb985e 0x1234037402b80d2 0x11cc00d85e5079f))) (q (q (w 0x27ba015c0290056 0xa745c8441d8552 0x1a423985e50847 0xa400d848f0056) (w 0x1a629d8b768057 0x12ec2e683eb148a 0xae014801b0056 0xfae08c82f70cdd)) (q (w 0x11d417b8a03091e 0xa600d80290056 0x117c22b813710dd 0x12c61c58b308057) (w 0x1a209fc13f0dc5 0x24ac03740698976 0xb42d145558922 0x304c21f82a9105a))))) (q (q (q (q (w 0x10fc59580b90552 0x5d409c813c805b 0x3400880248273 0x117c2488666804b) (w 0xa1209ec4730712 0x5d614e88731536 0x2bb459287170b95 0x42124c1b90492)) (q (w 0x115a2cdc47308ea 0xcd42cd89a30de6 0xc9412481ad063e 0x194c0ba818d0076) (w 0xe9a016c02d053a 0x269c016403b9546 0x26dc54c402d877e 0x21b45a08a1b17b2))) (q (q (w 0x2ce2016c02d08de 0x5d65988953091e 0x15ea0d6c2f91705 0x14ec42f424985f2) (w 0x1a462e688688ccf 0x119c16d82190591 0x16ec02b8b0c8433 0x23aa34fc4ad071e)) (q (w 0x1ba379c43b097e 0x1bcc016471b891e 0x206c2768826805b 0x1cee4288a368e57) (w 0x258c51b86b910c9 0x20b605a82188d73 0x21462748a850b19 0x2072429c1130b95)))) (q (q (q (w 0x1afa434c823164e 0x123c036486d8a9a 0x14ec2e948cf891a 0xb42e948df8b92) (w 0x5d22a2c5450b8a 0x11bc03b834d00f6 0x89c11489b480f7 0x8a6561860082eb)) (q (w 0x1504482c1190bc9 0x24d65778aa10a86 0x676130819d03c5 0x14da0f1c2f31269) (w 0x85c2bf42618d7a 0x169c40a453789ca 0x4f6249813c926b 0x139405a894f14f9))) (q (q (w 0x1dc1c4802b00e2 0xbd420f402b8926 0x1c6e246871a929f 0x268e266804306d5) (w 0x12024dbc2f9083d 0xc9c5f549cb8732 0x21642d389d893ab 0x276636f86e51146)) (q (w 0x26da4eec00f0e75 0x344ee4a03805a 0x11d42398a030b36 0x120c19d8a2693bb) (w 0x208c40087bd11c2 0x169c5e889d915ee 0x216434e8773126a 0x1b9437388a30d9a)))))) (q (q (q (q (q (w 0xfd458d858d0dbe 0x8b45ef851108de 0x24d64ea89dd0a9a 0x21ae4b7886b15b1) (w 0x214435c895b07b2 0x3400780190d1a 0x277428889350b36 0x11cc01683f5088a)) (q (w 0x217441346b988ea 0x16c41e8692926b 0x2c820f8c1f103f2 0xb2c16184550762) (w 0x1b242b083d703e2 0xbd441385091262 0x24ac19a84e90f0e 0x206c41088130a26))) (q (q (w 0x2b0441341f1805a 0xdcc39786bb0dee 0x204c0f887e1157e 0x13a4495840d16de) (w 0x1ae4016881b1042 0x5bc0b5874a83e3 0x1be434e84810906 0x2dd41018827125e)) (q (w 0x1ce458d87bb03e2 0x8b4410881b0ee2 0x5ae01686b90f0e 0x5ac0b7c3271269) (w 0x5ae01686b91042 0x7c617b81191541 0xdcc4de886310c9 0x152c4b1811908be)))) (q (q (q (w 0x208412586bf0a22 0x21920fcc02d104e 0x217437b86bb10d6 0x441194203937a) (w 0x250449380188467 0xb7c2a58153146e 0x92c247848d0d7e 0x1cbc00c42df805a)) (q (w 0x1156502850b0d12 0xdfc22a8be31731 0x24ac5ef802d0a9e 0x116422b8373081a) (w 0x142e3cb8ae488ab 0x254c2a7c3cd0d7d 0x115402c82db0a16 0x4642c686df0d6e))) (q (q (w 0x5ac16f845708b2 0xbd429c4455805a 0x14e6008873a8a17 0x1afc1e3885b1345) (w 0x2c6c29c80710646 0x7c4016816b05be 0x11545ba82db0a16 0x100c0ec83c285bf)) (q (w 0x2c8c233826711fe 0x7d40cd800f0456 0x20b20ecc2db0a16 0x7c40ec82df0236) (w 0x142422a8b7508c2 0x153c22b41d99636 0x7c61998331005a 0x7c4202877f08cd))))) (q (q (q (q (w 0x5ac0ec833317be 0x15841ec820283b3 0x204c28989310d92 0xfd4222882703f2) (w 0x206c41084e902d6 0x4720ecc02d03b2 0x15e02b838300da 0x7c61e483210b75)) (q (w 0x5ac22c826101cd 0x57447941f583b2 0x12cc2dd869f051a 0x1afc436854b091a) (w 0xc941e641f9805a 0x194c35e84611662 0xcd435f81f903ea 0x5ae0ec816b005a))) (q (q (w 0x5aa0ecc117119d 0x5bc0b541f593aa 0x5ae01681f51042 0x11cc0b583af0bc9) (w 0x122c0b5416f88ea 0x7e617c8bac83eb 0x163436f88a30aad 0xb438c8787146e)) (q (w 0x80e23a847302d6 0x24ac2068abf0716 0x80a115c16f02d6 0x13c1138491136a) (w 0x5ac2278b751792 0x166c0068202844f 0x11d40b7822b044e 0xebc08e416f88e6)))) (q (q (q (w 0x2e34073420380e6 0xcd44958203120a 0x5ac41f808908b2 0x152435f408982de) (w 0x265411940e7805a 0x80e0b5813d129a 0x89e03a83891661 0x3c51b801117c9)) (q (w 0x2654006422b92c6 0x21c42544233827a 0x643938bc084cf 0x444b18a370806) (w 0x4f44a689950406 0x11840b5802d075e 0x1cc25887188033 0xb6e2488b8c8407))) (q (q (w 0x169a16fc4a51029 0x70640984f70382 0x89c10182db0455 0x5bc044802d0032) (w 0x4f448d401982d6 0x13c5b64203875e 0xb6e05a8bb08457 0xc861f2834f1345)) (q (w 0xb6c19085470055 0x102c21782030456 0x2c6c00c8015016a 0x2245ba84610a8a) (w 0x660b5802d02de 0x89a044c71f14a1 0x250c3da413d827a 0x80e4a187ac82df))))))) (q (q (q (q (q (q (w 0x1c62119c3af0465 0x5ac00c83218662 0xcc4193802d17e2 0xc8e23a84730032) (w 0x3419ac549136d 0xb423984750646 0xc840b5432382d6 0x258c489893a8643)) (q (w 0x4f4193802d171a 0xc8c190816b0662 0x5d4287413d8032 0x5ac19180e68643) (w 0x151c0158b7481cf 0x10a015c00d143a 0x100406b803b05b6 0x22422c80c90146))) (q (q (w 0x39c0158075022e 0x2d411981870642 0xccc19181f5027a 0x138a00cc16b0032) (w 0x1040f0402b84be 0x6cc146403b853e 0x6cc126408985f2 0x90416140c985f2)) (q (w 0xbd4143828d04de 0x224192806e81af 0x11bc38b80d7157e 0x1a8a06bc40d1636) (w 0x27c437340e785ea 0x12044e1845a822f 0xf5c08b8591104e 0x2ca4147804306d6)))) (q (q (q (w 0x39c17c828703f2 0x6406b871b00d6 0x11bc38b802d08e6 0x24cc3c340d79636) (w 0x11cc23a8a37005a 0x35c2cd800f0d1a 0x22206bc47508e6 0x1bc2378c290e2e)) (q (w 0x7bc06440e78662 0x1bc0738b7504ba 0x35c19880190a86 0xb406b83271686) (w 0x15fa064c47508e6 0x12f40db888306ae 0x102c115825d0ca6 0x150c49580b516ea))) (q (q (w 0x11cc23a80c9001a 0x12f403540d78032 0xd4410e857e81cf 0x194c0db84b9049a) (w 0x2dd412e854305f2 0x5d43a441178032 0x2c0c088805b04ba 0x45c1998bbf13ce)) (q (w 0x3406b85431466 0x39c064847308ea 0x2112064c02d0032 0x80454f40d787c2) (w 0x4f60f8845e822f 0x25aa0b5c1b116f1 0x3245774175885e 0x12520d9c0c910a6))))) (q (q (q (q (w 0x44c1468325031a 0x14ec2a18541120a 0x6453582550366 0x30a4064845908ae) (w 0x44c26f8aee8227 0x1b8a0d9c0c908ae 0x234c5bc873f04fa 0xe845a08255091e)) (q (w 0x1aac22c8c2908ae 0x2c4c0c4827883df 0x1aac0f7865317fe 0x44c1d080750366) (w 0x64073845708b2 0x62089c0c9005a 0x2dd4064818983c6 0xc7402141b38226))) (q (q (w 0x35c0cd836b0806 0x2cc408e8a0d03e2 0xf8458d846116ea 0x114206bc46310de) (w 0x2d45bc816b04fa 0xbec05480d70ca6 0x118c00c888b0b96 0x2ec402140d788c2)) (q (w 0x78e1b3836b0806 0x15bc0f181751651 0x150405482fb0b92 0x39c06b853b0a86) (w 0x118c064802d0032 0x2c6c089846116ea 0xf8405440d78366 0x222c2e5857f14ee)))) (q (q (q (w 0x2f6426340a98032 0x137c2a08495095a 0x8ac10f80a90a76 0x35c19884050312) (w 0x44c2318b7508c2 0x324016801901ce 0x2ce08880b28153 0x7ca064c3390bfd)) (q (w 0x155206bcb75089e 0x9743a441138926 0x1f420baca1300b6 0x3220d9c7bd0dae) (w 0x5cc2d287b107e2 0x22f400e8313056a 0x13fc49b85e10c42 0x22f400e80510422))) (q (q (w 0x5bc57b84990366 0x1a742f687730406 0x1ba4460863710b2 0x164436f86e50dce) (w 0x1b5c55d86508193 0xa3c06487bb0f9e 0x2e3c3a48627049e 0x444166845d09b6)) (q (w 0xd7c0ba81230166 0x23405a848b0812 0x44c193833100de 0x14d422285c10926) (w 0xebc00c80e71562 0x5dc016846f0152 0x2a452584751852 0x2ce054801901ae)))))) (q (q (q (q (q (w 0x2e421e813901e9 0x3c012896d163a 0xb40598787000e 0x222a059c47508e6) (w 0x2cc00c80a90a6a 0x20fc48284588193 0x170c05480b30192 0xa542c886df1146)) (q (w 0x2c74007802d12c6 0xb9c064883f1852 0x14da06bc0a90166 0x62207ac3e10712) (w 0x44e06b8b750166 0xa3c149819d14a5 0x18c437a88b90b22 0x258c51b802516aa))) (q (q (w 0x284c07a84930192 0x39c06b8b7508c6 0x640548535005a 0x5842e5402d8226) (w 0x1b458480b50146 0x124c24880b3005a 0x6600c80a90a6a 0x6ba016c32b132d)) (q (w 0x68414640a98986 0x1abc51e884b017e 0x15344a740b38d06 0x35e05f857a8193) (w 0x7ac28b83bb09ad 0x105420c8959067e 0x1b7434086df0d6e 0xbe406b40f58cba)))) (q (q (q (w 0xcbc32a80f501af 0x13a44a389cb14ce 0x1a0436f88c10946 0x1634373869d0dba) (w 0x1f9c3ea87590e42 0x28f207ac01908de 0x1b7434080d781ae 0x44e06480f50b1a)) (q (w 0x1f1438d808d132d 0x254419582f9173e 0x1b7c4608bc7010e 0x44c51c875d0b1a) (w 0x1b9c34e877301ea 0x326064846f0b1a 0x3243f780d70ff9 0x11bc2c686dd0d02))) (q (q (w 0x35c3fd40c98032 0x1b7434080c90fda 0x32600c846f0b1a 0x126c24c8a390059) (w 0x1a14460869912a2 0x1f3c04684150d06 0x9245cb871b017e 0xf9c3cf877105f2)) (q (w 0x208427487f10ffe 0x64064846f1036 0x196c12b8196805b 0x23844c3856302f6) (w 0x21c4a385131096 0x1fb43f787eb09d2 0x216436686df1182 0xe9a043c58d0dca))))) (q (q (q (q (w 0xa6c26684430086 0x2fc17c8287172e 0x21c5328a3d066e 0x163436e868108e6) (w 0x21e00c802d08de 0x158c19e82570cc1 0x28d4274832b07b2 0x2f1c51c89bb10a2)) (q (w 0x1f9c3fd87fd11aa 0x1dcc04387f90e4a 0x230436688590d3a 0x163436f86e50dce) (w 0x21e237802d0032 0xbd405988a317d9 0x1fc4410881b010a 0x204c00c846f0ffe))) (q (q (w 0x6a016c02d010e 0x6401680878846 0x1fb445287f2805b 0xe944f340b38fe2) (w 0x2c841f1857f009e 0x46c47482c5047a 0x2e42027c54305ea 0x1fcc16980b3051e)) (q (w 0x299416e40b38faa 0x1b7c36e88a30d02 0xa3c19b85910193 0x35e0db8b911106) (w 0x1ffc41387a90fc1 0xf3c02780b301ae 0x11bc01680e7091e 0x24cc3f9404f8032)))) (q (q (q (w 0x248c16e40b38fda 0x3d619c85d481af 0x68400486750f79 0xa343e8828f0536) (w 0xcec4a881f9050e 0x8b440e88151472 0x2abc60d4113817e 0x1dcc0898a391812)) (q (w 0x22bc5328a3d14fe 0x228c2f486810d3a 0x1b7437388c11132 0xf9c11686df0dca) (w 0x156c2c682f50166 0x2ce00c802d009e 0x2cc3fd89331001 0xcec42040b388de))) (q (q (w 0x1d6c53284811586 0x1be433d86850d3a 0x209c1f3892f0dea 0x206c3ff88130fe2) (w 0x8b405987710f3e 0x13c01680190ab6 0x7ac08440b388de 0x18842c383f312b2)) (q (w 0x9ac13480f48213 0x24dc084863d0826 0x22ec56084f509e6 0x22e445186370d02) (w 0x3d616986df0dba 0xa543e1803b0f5d 0x1fcc07a85910526 0x1d643f687eb0faa))))))))) (q (q (q (q (q (q (q (q (w 0x1ef207ac7210f12 0x260414380c30536 0x8b43f1826905f2 0x8ba061c097017e) (w 0x252c4e58a391586 0x8b431e80c31306 0x22bc01a88a307ce 0x2072061c33b1132)) (q (w 0x1dcc06187dd0f52 0x1a0434e8603147a 0x1b7437380c91146 0xec3e440c38dbe) (w 0x42649e82930f6a 0x111407a80c30b19 0x2cc042802d00d6 0x30e027846f0032))) (q (q (w 0x1644149803b0f89 0x25b437a87b11172 0x2cc04280c305ba 0x11bc00c804f00d6) (w 0xd5c48c404f805a 0x91c11f88cb0972 0x6c1ad85cd0976 0x640168543009e)) (q (w 0x1a9a027c48b005b 0x124403740b38bd6 0x295c3f940c3811a 0x6401683af0faa) (w 0x11bc01683af010a 0x4242c840f58032 0x42630186f51172 0x25f451e8ac30165)))) (q (q (q (w 0x2264340869d0676 0x1b7c36e86e70192 0x16344b687850eaa 0x2428186468167) (w 0xa3414981a10eb6 0x2fc2678b970fa2 0xbe40618a390c62 0x2243b988af07ce)) (q (w 0xd419c8a3d017e 0x228c2f486810d3a 0x1b9c06488c11132 0x156c36f86e50dba) (w 0x1ac07a81090166 0xebc0278085066a 0x64237822d005a 0xb41d780850b1a))) (q (q (w 0x35c00c846f009e 0x13c01683af010a 0x6a004c01908de 0xb400480190916) (w 0xb601886a68013 0x2d52027c89d14a5 0x1b0451b85e50f52 0x2423780c70032)) (q (w 0x2ed2004c47508e6 0x150c2e9406b954e 0x2417c85c90b96 0x2ea2043c019010e) (w 0x105c3ae40b38362 0x1c3a061c0350062 0x1aa44a840c7819e 0x2b2c18440c98eb6))))) (q (q (q (q (w 0x2a0c45785630ac2 0xabc51281a8819f 0x18ac336893f03d2 0x9ac13485d9000a) (w 0x1b4c135826914da 0x46417b82c481af 0x46400b85ba81eb 0x15042f2801787d6)) (q (w 0x2bbc17985c90ba6 0x1fca084c0870012 0x44e08480190de2 0x174c35f88d70dd9) (w 0x24dc10a87d08273 0x2b241958bb90166 0x22642f6875b1306 0x1b9436e86e904d2))) (q (q (w 0xf9c2c889710dbe 0x1f8c3ba873d0f46 0x234c2478b1482df 0xa5414987bd0fa2) (w 0xb840b7881c82eb 0xbec51b848d02ea 0x21c004853b0b96 0x44c08480090272)) (q (w 0x5be24786e28273 0x4e608486f10271 0x42409c86f11001 0x129c54880d68273) (w 0x1ba435b88590bda 0xecc36f86e50dba 0x1afc2a9858d0a26 0x1dd439e87a31046)))) (q (q (q (w 0x35e40e881507ce 0x5d640a88c906cd 0x110c0ba83271305 0x1b9444c8859018e) (w 0x15bc28881870dbe 0x28dc17d85c90b96 0x200408487e301ae 0x21c00c81130272)) (q (w 0x1ef206bc4450012 0xbec06b893d018e 0x136206bc087146e 0x20dc56c81e90a52) (w 0xcac00285d90cda 0x1cf43d189831586 0x1a7413582690eea 0x1b9c44c86b70c7a))) (q (q (w 0x207440a83e70dbe 0x4243f180d70766 0x111408981391002 0x42435640058b1a) (w 0x341064005800a 0x163206bc2fb1756 0x237c2e54005800a 0x44e00482f30213)) (q (w 0x2dea059c0b302dd 0x152c35f80b304fa 0x25f405282fb12c6 0x1f8431886f50cf6) (w 0x209c3f881090226 0x21c00c80050ffe 0x1cac26a40b38012 0x1bdc2e586bb0a22)))))) (q (q (q (q (q (w 0xb2c16681e51296 0x258c08c82f701ea 0x209c40d80870012 0xbcc2e485d30a82) (w 0x14059808515de 0x1792002c0090032 0x14e1798af500a6 0x2ce00280870012)) (q (w 0x172207ac06b1661 0x19aa089c5cb15c6 0x2f6417d8a37001a 0x1405981130d16) (w 0x2d4209cc009010e 0x117c49c81111426 0x151c00c8227107e 0x17142e981758712))) (q (q (w 0x2409c854715ea 0x21209cc0b3000a 0x1405981390916 0x5c33840058032) (w 0x14043800902a6 0x2160068670802f 0x5840ae813d1119 0x21c04281090167)) (q (w 0x180a084c009000a 0x164436f88911146 0x144400b8287051e 0xcdc05989f30212) (w 0x21c04280db111a 0x2b1209cc0050012 0x58454640d181a2 0xe14235814102ba)))) (q (q (q (w 0x640ae845908be 0x21c04281390226 0x2cc2042c0050012 0x15042e941398ca6) (w 0xbcc57785c9027b 0x1fba0a9c0850012 0xdfc57f417793be 0x62603a834d00f6)) (q (w 0x62403a83c90271 0xf444f986bf02ea 0x15fc0e9827a8273 0x2c4c08e8aab032f) (w 0x65a08ec04317e6 0x2d8c235850d0282 0x10c08e84591272 0x9fc1bf83c106d6))) (q (q (w 0x223457f8ba501a6 0x1d40438aa50272 0x5d40c481870032 0x2141e889f30d7e) (w 0x2160a98009000a 0x5a08ec4b71609 0x4f4004808700a6 0x241798aef0b92)) (q (w 0xe441da8840802f 0x4340b9805b0912 0x115c22f87bb1272 0x21940f4837301a2) (w 0x1dc4002800916fa 0x1aec16981470f3e 0x18c437c869d0dee 0x21441380170fc2))))) (q (q (q (q (w 0x4242a9855b0032 0x258c05989f30a22 0x206c00280870012 0x141a28053810a) (w 0xdfc03a807a8167 0x14c00b80b315fe 0x6640ee407b800a 0xc3c148824f0f9e)) (q (w 0x1eec2f6817312c2 0x9fc14186fb0d26 0x18c41698ba501a6 0x2bfc1c3807b030e) (w 0x27cc17080b3111a 0x21c004805307a2 0x209c00b87e1000a 0xd240024053810a))) (q (q (w 0x14440e0882080f7 0x21441380090d7e 0x27cc29a807b066e 0x258c002805305f6) (w 0x2d4203dc085010e 0x44449c846b06c6 0xe24455883f044e 0x2ce00c8af50a8e)) (q (w 0x1ec44681610225 0x21400b80b312c6 0x140048053010e 0x9425f80f4800b) (w 0x152c430800d001e 0x242e485cb0b9a 0x64014801b010e 0x15c1c74017800a)))) (q (q (q (w 0x342dd8b31001a 0x2a94554897a804b 0x16fc25f8b7702d6 0x6c04380090b9a) (w 0x5e00b80050032 0x235c008800f0049 0xa400d80870012 0x5e00b80050032)) (q (w 0x16ea012c2070fe5 0x1d400d848d03b2 0x140048019002e 0x5e0da8a988013) (w 0x1400d848b0011 0xbcc2e440058032 0x1b341eb89fe8013 0x1c488804e8033))) (q (q (w 0x9601287ee809f 0xaa421f8b7101f9 0x4bc42340538176 0xc9c57440578126) (w 0x1a744c18a0f0902 0x1b7437388990d02 0xb8c53840758dbe 0x6ac0ef407b84a2)) (q (w 0x1cc440140858332 0xd1c1ef836a810f 0xfa41f387f68167 0xee207ec3f901eb) (w 0x11dc2124109800a 0x11ec002847e821b 0x163444784a88223 0x4f652785a68273))))))) (q (q (q (q (q (q (w 0x2cc29e83ad0afd 0x3f43f840b387c6 0x1dec04d826c8283 0x11240c98395062e) (w 0x126c24c8a5b088e 0x1bd4377883b0c4a 0x2ad43e685a71566 0xfbc39a876d0f36)) (q (w 0x51e41184cf17be 0x54e55a841d134d 0x167a0a3c1471032 0x6f454b41758982) (w 0x126c2b1817b0412 0x61e27c861a82f7 0x6264158a3b0b69 0x26ca0cbc98d0f61))) (q (q (w 0x13b4403419981ea 0x1ccc415419d901a 0x66407a87e68353 0x66643a800501eb) (w 0x6ae2dc887f14c9 0x4fa0d7c92f0fd9 0x1b6a04ec6e3013a 0x9dc13a88d3091e)) (q (w 0x25f447180a5017e 0x120c34c867b0d0a 0x10443de87f302e6 0x22b40c2809c827f) (w 0xb8413989af1532 0x228c2d585b9059a 0x6ce34a88930d2e 0x6cc497848b103d)))) (q (q (q (w 0x1b6434886971146 0x29417081508367 0x54604e86e3115a 0xaf41788b7b000d) (w 0x5445cf81b111a2 0x1ebc30487ad091e 0x6cc24181730f7e 0x4fe34886d9027e)) (q (w 0x4fa0a8c8970d05 0x10d4400413f883a 0x6d621a8a788367 0x65a0dec6090fad) (w 0x9d420e82cd138a 0x6f401480fd014a 0x1b6409f81b3036a 0x2bc31941b594f2))) (q (q (w 0x6f644c8697032e 0x23f4245892f123d 0x16ac1668275037a 0x4fc0d9867b0dea) (w 0x120c25d8a790d22 0x6ce0da88990d2e 0x4fc0d984351005 0x6ba0d9ca790d22)) (q (w 0x120c34b88a30916 0x1f9c47e87af02e6 0x12ec09f81b30fe6 0x154234413f8db2) (w 0x6ce14e813e835f 0x18f20dac0911515 0x177c30880ad0126 0xfdc109812f073a))))) (q (q (q (q (w 0x22641f485ab0b4e 0x149c269412f9146 0x2e8446941bd86ee 0x288c0ab83ca8383) (w 0x16d20abc2a9137e 0x74e195806580ca 0x4fa0ecc0ab07f1 0x170414341dd854e)) (q (w 0x12e20efc2a30ede 0x6ec02741e393da 0x3c0068b0e809f 0x163436f88a30022) (w 0x28dc2f288e712c6 0x3444a8582801b 0x258c0278a530526 0x272c1fb400d91ce))) (q (q (w 0x24444a2800c801f 0x1d3c1d34007800e 0x55c069835c801b 0x9d2008c43911fa) (w 0x2d4c3f7404f853a 0x79617d800682af 0x16e20f7c5c71051 0x3e20f8c5b50472)) (q (w 0x28ac069899d02b2 0x189437740f98082 0xbec0b5800682b3 0xfa4559416b85f2) (w 0x7d614d8a2283e7 0x11e41a480a9000d 0x4f441141f988ee 0x1a09ec17317be)))) (q (q (q (w 0x20aa101c53f0a7a 0x1bc00342078b4e 0x2082036c06d00e2 0xb84486406f8a2a) (w 0x82654485a680e3 0x19ca0fec1fd0591 0xa74592807302c2 0x6260c48814841b)) (q (w 0x5ea10ac479000d 0x24840f6417b89f6 0xdf4274828b10ce 0xeec2d286350cd2) (w 0x2a2c2238a830136 0x1c1431c86b70d9a 0x2bdc2da81810e02 0x236c28d88dd0bf6))) (q (q (w 0xcb4011889b07d2 0xbbc57041ed8656 0x87e24589a6843b 0x89e28e89fb0ac1) (w 0x1af4115c3d30221 0x1b2116c5c90b8e 0x98c2bf40b18162 0x8ce0068424845f)) (q (w 0x1a11cc0b714a9 0x8f653d8a4b1092 0xb8c17282cf1735 0x93e27687ca8493) (w 0xe2128c2a704e9 0x150c42f403981aa 0x1b206ac0070222 0x2f6406b40a38146)))))) (q (q (q (q (q (w 0x95e1bb8b8081af 0x9762a38549000d 0x1efa12fc4771679 0xbdc003426d8e26) (w 0xa0e2e8897e84df 0x27320eec1dd0982 0x2e40aa428b8876 0x16cc22089cc856b)) (q (w 0x77c52442cf8552 0x20240a387fd01a6 0x51e1678825000a 0x255a0efc43f0b45) (w 0x63459242cf8172 0xf9c46142db8512 0x1f9c49685a685bb 0x5cc3de42e79002))) (q (q (w 0x51e0a387b885ef 0xc762da89651801 0xc861f48399120d 0xc8e1a284370855) (w 0x1fac3ea81570049 0x37600980dc804b 0x47a009c013023d 0x2340364015802a)) (q (w 0x27e04f806c811b 0x1b208dc11b00d9 0x36403640af815e 0x45608a806c81b3) (w 0x1b2085c10b00d9 0x2d4036410f821e 0x2d608a866e80db 0x15a08fc15f04c1)))) (q (q (q (w 0x27445234057803e 0x98607a82e682af 0x69a025c04b02f5 0x123c10d417b95ee) (w 0x10dc07c41a7891a 0x4bc57340f9853e 0x302c601412f9132 0xbf41ce85a68437)) (q (w 0xb9e2c886df1146 0x188a17ec0ab0b25 0x41c1da83dd0c86 0x2440938ac30902) (w 0xfdc1968449088e 0x19ec312869d15ce 0x156c37a86ef0df2 0xdf2192c7d507d2))) (q (q (w 0x111c0da810700c6 0x1f92031c3e90892 0x17e459f859d0a56 0x18c31c86970e02) (w 0x2abc49b86210cca 0xcac192892f160e 0x156c38e87850eb6 0xfa41fb8ae707ea)) (q (w 0x84c4c241b58fc6 0x16ac2d38397076a 0x1bd445d84470902 0x226433d86250d2e) (w 0x6cc3ed81b50cee 0x1f8c2ad871d0f0a 0xd2411941b587d2 0x10d445a8043097e))))) (q (q (q (q (w 0x6ec25189a68467 0x9a192c5130fba 0x9645128313029a 0x26343d640278526) (w 0x644139829b029b 0x9c16686e70d3a 0x16cc32486e90bda 0x121219ac7550f0a)) (q (w 0x13ec2ae82d9025a 0x23b419a86a509f2 0x1b7c45182930e3a 0x17b401386e70d3a) (w 0x16cc3f086490dd2 0xc943aa87850fbe 0x9e3ef851d0a3e 0x19240c8895f0fc1))) (q (q (w 0xb3441d88b91166 0x2c444b386eb0d96 0x6ec12c80270fc6 0x2af42ac40278fbe) (w 0x167c22084c50f5a 0x11040a6412d8b42 0x1f041928976829b 0x1b3434e814d116a)) (q (w 0x2c442ac86f70df2 0xa7409685cd0fbe 0x27da096c7e30fb6 0x25dc2b38ac31472) (w 0x226c366869d034a 0x96438187050e0e 0x1f043ef831d0a36 0x110415188b5006e)))) (q (q (q (w 0x1f943ed871d0eaa 0x7b41fb41a5825a 0xfa44d287030cf6 0x224c0da831c85b3) (w 0x1eb40b984830d2a 0x1f6409687e5034a 0xa2a096c7d50036 0x6d609681a5853a)) (q (w 0x9e3ed87c1004e 0x6d40138b870259 0x9c1df812c804f 0x4b6249806c804f) (w 0x6d6247848d00d9 0x168a192c1b3004d 0x1be434e829d029a 0xc943f18b110b4e))) (q (q (w 0x283a013c027097e 0xe6c450414d866e 0x52192c4810906 0x4a19ac0a102b6) (w 0x15f20adc33502b6 0x1eda19ac4bd07c2 0xa443de433d89da 0xa4419e434f8fa2)) (q (w 0x5521a7c34f049e 0x14e05c843f00a6 0x55614980370e55 0x93c1a7828f17be) (w 0xd440aa87d086a3 0x5561a7828f17be 0x1fea1a7c4ed0fd9 0x14042fb435189da)))))))) (q (q (q (q (q (q (w 0x123406c435789da 0xd760d9801a86b7 0x15f417d83c500d1 0x6b429d86671152) (w 0x229a034c4bb0b9a 0x13b440741ad82aa 0x2a41ac857e86bf 0x1c101823f03c2)) (q (w 0x12f44d788d102c2 0xa64054c1b116f6 0x1caa0f0c4e70e46 0xcf4214843512da) (w 0x123c1ad8349122a 0x69c140816e847f 0x12f40f082030972 0x123401c42818e46))) (q (q (w 0x106201cc48f0502 0x2fc2ca86dd0d02 0xa040d9872a8503 0x5543918039066e) (w 0xe611f835103c2 0x142140c1b30e45 0x13fc4cb804d17d2 0xc404c83f10a02)) (q (w 0x22ec20c84130ee6 0x22f434e801d05ba 0x1b7437388b90d02 0x93c140872b0b2a) (w 0x8fc1a881e102aa 0xb84387401d866e 0x67400281a90b72 0x1b744498681141e)))) (q (q (q (w 0x55420e872b0b22 0xe411f835103c2 0x6a200ec337003a 0xa1c17082fb112a) (w 0x1cac01c81e102aa 0x6a201cc7230366 0xb8417d827d03c6 0x26405a86ac8133)) (q (w 0xe42ca86dd1126 0x7840aa81b30e56 0xe639184bd091e 0xe410182c1000d) (w 0x123439184bd003a 0xe62d985ce803b 0x85c1108a9f08b5 0x228c01c81a904c6))) (q (q (w 0x1cac0aa85910dbe 0xcd41f0857f0502 0x78400e80770a7a 0x7639184e7097a) (w 0xd7a01cc1550b1d 0xac45d74099803a 0x11240a58097126e 0x27f424187730c7a)) (q (w 0x52e31c83ef082a 0x52a0f0c4770429 0x1a0434e85ab0426 0x1b7c36e86e71146) (w 0x78e1f489928297 0x2ab2101c14b0b19 0x8dc25242158536 0x2c1c1ab42218952))))) (q (q (q (q (w 0x8fe16b88a6846f 0x13fc29586e1046d 0x224c04586df1146 0x26604c858d0dba) (w 0xad211bc2d715a9 0x1d42c6424f854a 0x10f421b834f06a2 0xcf402087230992)) (q (w 0x6a4002819d12da 0xd041b742638132 0x1c14383e1162a 0x132401d8085018e) (w 0xcf439182a50082 0xd42042c26312da 0x1a1419b8345141e 0x116c1f086f506de))) (q (q (w 0x132401d82f301ae 0xcf415280410e46 0x6a4002819d12da 0xee04282630132) (w 0x7845a080d1000d 0xeac09b8468810b 0x2142198b730486 0x6b422d8351059a)) (q (w 0x67448484ff0296 0x228c04c81a9000a 0x21601d80390dbe 0x17402f806106ad) (w 0x2141a740d189fe 0x674484833d025e 0x1b7c04c81a9000a 0x8dc068803b0072)))) (q (q (q (w 0xee1f781a28073 0x264a01cc96d0071 0x5cc2418697053a 0xfd400d819d07d2) (w 0x7601c872b003a 0x741a7843b0b79 0x7601c872b0e46 0x27e2042c43b11d5)) (q (w 0xcf42208723098a 0x7601c872b003a 0x1e0a01cc26f0b91 0x147c5784099980e) (w 0x35e099815a81a3 0x782099c491015d 0x6762e285c705ea 0x236a0d4c8f50ea5))) (q (q (w 0x24720d6c9a5133e 0x2c405142378986 0x9be166804e84c7 0x9ba140c5d11331) (w 0x270434b42b1814a 0xb0651d8814856b 0x205441185131039 0x25bc114865485bb)) (q (w 0x1e4c1f785af0412 0xb3400288050eca 0xa7413b80a512be 0x1b5c07d87b48453) (w 0xb3411487f904b2 0x1f2414e895f04ee 0x17b437c869d0996 0x64425f88ed0df6)))))) (q (q (q (q (q (w 0x217437a883b00f2 0x145c28c881711da 0x12fc16e84530a26 0x3ec3fd422997be) (w 0x1edc16787ed0b5e 0x132c3e582590dae 0x9dc052895f059a 0x17b424d8191053a)) (q (w 0x23b437a86fb1076 0x2f7c25f82dd0452 0xb844e480e48453 0xb3436b830d0386) (w 0x64413b8273014a 0x18742f6829d00f2 0xa4437a86fb1076 0x51c5ef85a702e6))) (q (q (w 0xb7426587cd1032 0x205a114c229097e 0xaa4029433593b6 0x16cc114828080a7) (w 0x1b8443f81a2867b 0xd064c681468347 0x1f7a1a7c2291341 0x3fc56085ad0f1a)) (q (w 0x18e4223844909a2 0xfbc24186971146 0x51c0b9834f0ffa 0x1440488191046) (w 0x14ca0a3c33d104a 0x8a445f41f983f2 0xb3407f88d886a3 0x2b042d684490fb6)))) (q (q (q (w 0x120c34b88a30c72 0xd3c0b987f907de 0x201427583510f6a 0xcf419a8005101e) (w 0xad40a34335828e 0x22fc3db4351931a 0x51c289822906a2 0x77a19ac2dd066a)) (q (w 0x54453243518546 0xd5e19e882a82a3 0x1f441acc16b173d 0x29402782cd143e) (w 0x1a8433d85ed12fa 0x1ef43f984830d32 0xbdc379835b883a 0x51c1148357083a))) (q (q (w 0x16640064357866a 0x361468287096a 0x172c00681a717dd 0x8a420e80430b8e) (w 0xf52006c3350a22 0x1ac2e086f70032 0x9f436c859f08b6 0x1c1a38b7917be)) (q (w 0x3417982f905f6 0x8a4288841d0086 0xa041ab8147066a 0x444125400d8452) (w 0x120a00cc07700e6 0x10743d58173056a 0xd5c19a8147001a 0x1ae0b588b0801b))))) (w 0xa0c1148335001a 0x6c229001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2089179),(3,13825851550),(4,140754602934459),(5,1540278907021025305),(6,1121528264314970199),(7,1585453991516061773),(8,16711868569),(9,981874339568910491),(10,981891931754954907),(11,136904701362339),(12,1148544912935313583),(13,136904634491092),(14,15704498285),(18,72544183289048721563910228),(19,16711630906),(20,136903896236219),(21,8892402604704668139689),(22,23575750718061234689818640),(27,136905372401817),(28,9445881505703886545070),(29,1540281106178498585),(30,96722920961181204741783612),(31,17716936713),(33,11275534473),(37,7464808181607998797261232524099588),(38,15089778950057228369924),(39,16711647380),(40,8120729636),(41,136903493099656),(43,1541626556400713137611967782060038),(45,13691617436),(49,471005632193306940237365983933411050618901),(50,8458710629299513060344171772116998),(51,1787944446839660562),(52,1148554810352304359),(53,1148554809748283561),(54,117111008805013),(55,9150665994297548857451),(56,12818833529),(58,13909889941463450181717),(60,195721459228708),(61,1441184319506030617),(66,16712007893),(67,1144046262184230998),(68,140199477928086),(69,210015244574767),(70,13020446739),(71,1252047977422446613),(76,9187307280866170724455),(78,7822248241954135670935),(79,106663500800149),(80,106663500800151),(81,873787398487720084),(84,1085497268072022185),(86,1243008891927830546),(87,106663500783765),(88,106663500816533),(89,72846340961476936142815368),(90,8633950029289935356063),(94,129204965671060),(97,188030850342919),(98,1252017190694215698),(99,12751986841),(100,58829577011277),(101,4685954936513042751510),(102,968380583385440407),(103,500952138589626941808174621418806397075462),(104,118478899786350502980222982),(106,9408961006404600709278),(107,119857170538645),(108,118210520432791),(110,963859941059395735),(115,136355616989403),(116,9150639029325103300719),(119,990909029164458135),(120,9187523510828929810600),(121,6789163015433339715732),(122,119861130461267),(124,14429790361),(125,1121524414749548693),(126,1531343734435389460),(132,136355080093915),(133,873787398823321755),(134,1148536666665377990),(135,873801142919995547),(136,122609909481630),(137,1148554260193722558),(138,873801142920011931),(139,77077654923438651918876834),(141,986394983572717723),(142,1148549312122904735),(143,9408920470160737034395),(149,1860056470931521615),(150,129206912041109),(151,126035128790717815796662276),(152,15495535255487798001684),(153,129203489153173),(156,66527366266918),(158,131957099724825),(159,136905372786872),(160,102767845234206420526628884),(162,66497967581803813602001044),(163,1121528264314978415),(165,113945870675639620105502724),(166,188029843759191),(168,47834460635204),(169,16712032409),(170,128654135631929),(171,948300458099523992072493334532),(172,3121499),(173,119857237680279),(183,127005942415508),(186,1153058409308160169),(187,1080980467191062612),(189,3991987215282222468387090580906244691193888772),(190,860257355198947366),(195,14315182367881767813124),(196,1720514711740268668),(203,193528409030742),(204,117661972283475),(206,1153061708313059515),(207,94569275629730),(209,572004986935042073),(210,17047691477),(211,15503384725),(212,12988048108997702787093),(213,572004987136688190),(214,69826572509222),(215,121510666272941),(217,16712081639),(218,15503892629),(220,1035923583082487970),(222,13355929156956256428111),(223,1657386792662163497),(224,15503909033),(226,2194800032385321308686015562851482927395126465505192361988),(230,76775645018628802552193044),(231,66526292648004),(233,8458710629299513060345821039558662),(234,128105722486932),(236,1531270608053313561),(237,8855491124145750515820),(238,139654688727209),(239,1121523864859771033),(240,140202699579566),(241,1878102208072605781),(242,140201558532270),(246,127244128496397831713235013),(247,9445849989301513732216),(248,25636626479),(249,563009333156814898),(250,14429962393),(252,9408911461311208661161),(254,1058449279075770522),(255,1044953873959755847),(257,37783396465965392422600708),(259,208924255961196),(260,563009333156790346),(261,11216124833512066236456),(262,1121522762328064159),(266,14295728281),(268,918837139931873428),(269,38094646352575030115476774174121510233378448785412),(270,129205167055002),(271,16712032424),(272,196819494158383),(273,77380144857964063808143528),(275,13578415989046484197455),(276,1121528264315969647),(277,131406606549150),(278,77380661375806427918680254),(279,596759038729728515202618851496),(280,1914091971288031279),(281,1121528264114495640),(282,1720571878760570927),(283,1040432680804884616),(284,8154433759264740941960),(285,128452426897000134244384806),(286,140754603040983),(287,68727597367325),(289,103366643802266),(292,34155143060413530721271812),(295,7969952799482358997128),(296,136901815509140),(297,1657386792662171695),(298,117658147291287),(299,17780270328602092265278209970992627716),(301,69827377873003),(302,140203773485214),(303,1153061708514386127),(304,8043744303013102796820),(305,873787398689079446),(306,131954214576300),(307,209463877877798),(310,1144046262183723032),(311,16711319613),(312,13577884594528098041964),(320,139654688801000),(325,139654688579768),(331,8389091353),(341,140754199847065),(344,16710606869),(345,139654688800981),(349,752167665607172152),(350,136901748449449),(352,1144046262183493743),(355,995399983804268701),(359,14295531673),(364,572019281995980885),(365,126456186601622),(366,1080992568865423471),(367,1612415118758232134),(371,4612231001816760426552),(374,118210252177567),(379,10201563169),(382,4464494916889773056025),(383,8523849849),(388,2292105426830165765949484571869188),(397,1540278906819960863),(398,1720507014487425151),(400,544985588395810893),(401,999917328669024406),(402,871542733763391477445872893956),(404,14094852773211485650975),(407,1459212463857246274),(410,1121528264315945071),(414,1121528264315101295),(415,1468229558850871362),(416,193530758561904),(423,1121528264315822191),(424,136904768659609),(426,1634868794525319216),(428,140203303690409),(429,5172631013196960965725293095084064),(430,136905372688596),(432,4685954936513042751538),(478,68623971425746554798493513723249033222),(479,16711852201),(498,131955422773452),(526,16711999641),(527,1148554260529397950),(528,1896063277583310873),(536,1121517267924459716),(562,14832845012),(563,112162736734356),(592,10182985580287610781717),(638,16711868585),(644,16108069098),(661,210015244574799),(665,127008492937429),(680,8120508441),(684,208923316928637),(687,106397278551262326436593696),(694,207274049486973),(697,131953878605945),(700,9371999958215322099796),(704,1085496715363328169),(708,28723265586),(713,544982289659396116),(722,14647012050793696116740),(728,1080992561818468388),(731,139654688800983),(734,16712081624),(746,14351864145614343290884),(747,8121057348),(748,14499438098204019703812),(749,14499483139698522718212),(750,14794586003383372529668),(751,14794631044877875544068),(752,14610163604140780027908),(753,15089787958356128956422),(755,24093122670),(756,3481897),(757,188022326992915),(758,3547457),(759,8633932013241286017178),(761,3252489),(762,2924887),(763,579387977797812130688010534940),(765,28253503538),(766,14942204997467551956996),(768,14351918195407746891782),(770,14610172612439680614406),(771,3514715),(772,8523849787),(773,122060220833942),(775,3252501),(777,3252503),(779,3350807),(782,3449113),(783,18858582072),(784,3186971),(786,3383643),(788,136903627571369),(791,3449129),(792,25502392379),(796,3416411),(798,27985068082),(799,3219787),(800,3383611),(802,11476992165),(804,25233924137),(805,94569275646117),(811,3219781),(812,3252549),(818,3187019),(828,1148520721666089123),(829,3449173),(830,1715904446598553625),(831,2891897),(832,3383639),(834,3449175),(835,75264118629071317734998166),(840,1148554810352263352),(846,3514721),(856,210023432052759),(857,1711563583819587691),(858,3383659),(859,3416427),(861,3481963),(870,3481969),(871,10201563257),(873,27716632626),(874,63140905975311754404091080828623306756),(875,1441184869328953369),(876,136904701550776),(880,25636626463),(881,101166345371796),(888,128655343722617),(889,16711999701),(894,9445881516149247008926),(895,1711507508860797053),(901,118761551593629),(902,981903480318427332),(904,13758865594),(917,136355146301549),(923,117661972267091),(929,25300672537),(930,144292685089085652270550895188233391587332),(931,572025879535271996),(937,188022595969046),(939,1144046262184214612),(941,186922681647181),(943,252567273843945207960996896772),(945,195720250761257),(947,1270046982970499095),(949,68623626614880074231399253414498058244),(951,17181909145),(953,2883601),(955,140754200355029),(957,15121510078609214046209153087049875460),(965,12349243453),(968,12752191511),(970,17181909161),(972,140204444623064),(974,104465954054307),(976,8486457138193741676696),(978,14429765785),(980,68725315903547),(1047,196825936879654),(1048,66525956866098),(1049,8388976681),(1050,855786745417285800),(1051,14462598659850004201478),(1052,1582191371073917402547305542893572),(1053,3449189),(1057,8523817019),(1061,1612350796187099174),(1062,47834460635156),(1063,140204444623017),(1066,1148548761293119647),(1067,1531327239747706931),(1068,3481959),(1070,8389533764),(1076,13356523701927467139146),(1081,16711467158),(1083,186923084324869),(1084,1540287703248683087),(1085,1540287703517159503),(1086,140201558532283),(1088,15503909077),(1090,1153061708514156719),(1091,3088681),(1092,140200283406502),(1097,3383679),(1100,3416405),(1101,3449191),(1103,1747458233507364940),(1105,3416445),(1107,68727597400120),(1108,1153061708514517182),(1110,16711663766),(1112,136904701362345),(1113,195721459277860),(1114,16711876777),(1115,3088705),(1116,3449209),(1118,3514649),(1119,16712007833),(1120,3416421),(1122,210015244394575),(1123,136904970150118),(1126,17181909207),(1128,127005942423702),(1129,15503532182),(1132,140200350539930),(1137,1540348734532976662),(1138,2916357),(1141,16712007896),(1142,25502392433),(1143,8120631328),(1144,22817710085),(1147,190221619224602),(1148,572013783364026447),(1149,1148554810352296158),(1152,572025879535648830),(1153,186931338715141),(1155,66526158405700),(1157,3448953),(1158,8523817022),(1159,3407993),(1162,15503909017),(1163,122060220801174),(1169,3121273),(1170,8389599340),(1172,8389304397),(1179,14315015698961427202052),(1188,1765472632016846924),(1192,195720251088973),(1194,23622557721),(1198,1121466134593101927),(1199,16711647396),(1202,25636626491),(1204,10330361346455935025160),(1206,991257),(1207,178126521458757),(1209,8121057316),(1210,175926021652497),(1212,24764194924),(1214,186922815889428),(1217,186922815889476),(1219,1657386792662171689),(1220,544983389372350486),(1221,1711499815501119613),(1222,2883609),(1223,3407897),(1224,10920981429183024775176),(1225,1878102208072556626),(1227,188186834760201105790816354310),(1228,17181909224),(1229,1076488965346123938),(1232,16712007895),(1234,210015244656743),(1235,136904970125480),(1236,140754200436951),(1237,56630687973383),(1238,23622836285),(1239,127006345199785),(1240,202868284858475),(1244,1603474988974596164),(1246,208915598811243),(1251,8389099552),(1253,23622950981),(1254,139654688604344),(1255,873799494055248023),(1256,69827377897575),(1257,1035897741606068337),(1259,68727597793336),(1263,8389599345),(1264,68727597834296),(1265,23622975513),(1266,27985420396),(1268,495452589698728006),(1269,12349390911),(1271,136904701313177),(1272,3514448),(1274,34156213174231239150141472),(1279,1657386792527724585),(1280,210015244607591),(1283,855787295844130979),(1284,1058450378654703791),(1285,69827377897579),(1287,188022595969094),(1288,1067481766225600674),(1289,132507057873052),(1290,963886874597425235),(1291,1053964920901877919),(1292,7969822195093433688212),(1295,1441214007192395801),(1296,2679109),(1297,118210252177561),(1300,113262516986019),(1302,13577312604388932247593),(1303,14351949740946371952644),(1304,12175328514744127152194),(1305,128657827389637),(1306,202317723713613),(1308,2883613),(1309,1144046255069847655),(1310,188022327517206),(1311,210030344265807),(1312,1333096278779002897),(1318,188022327042067),(1319,3121184),(1323,8389599291),(1324,4686036004053235204121),(1327,128108004565142),(1328,8389492761),(1329,2892123),(1330,188022327517254),(1331,188022327386179),(1332,990910129816936596),(1333,120960709206212),(1335,1612349146650714147),(1337,210562315886617),(1338,96716353235677842633973797),(1341,1153061708111732943),(1344,1720444884227702831),(1349,190221619208218),(1351,1441255788365873184),(1352,1612349146651091011),(1353,24764194929),(1354,1121518367436087494),(1355,188180185631299740482142339076),(1356,16711663782),(1359,140200350539946),(1360,104466155413658),(1366,117110606332057),(1367,25502392365),(1370,16711491737),(1371,1724175665335251888982071854546948),(1377,2883615),(1379,14021056788617881100317),(1382,8560118007651766681736),(1383,8120844338),(1385,193530690732152),(1386,8389599292),(1387,12684599417),(1389,25502392397),(1391,1148547110146531482),(1395,186923084324884),(1399,140203706269883),(1401,210015244001311),(1404,140754603065531),(1406,175925887434769),(1411,25502392349),(1413,72544183216943293602111571),(1418,106663500783767),(1419,129207046258839),(1420,1058464674117894338),(1424,13691756731),(1426,1035929080640585878),(1430,1711494314721255526),(1431,140203236450479),(1433,102263105224767),(1437,968380583385489559),(1440,122060220833999),(1443,963877533245440151),(1445,119860459299015),(1448,71939794188730202729169068),(1451,1144046255204180077),(1452,140204444623023),(1454,9187518994583777738920),(1456,130304477339796),(1457,121508719968428),(1458,121508719968421),(1459,4612194985665668538409),(1460,68727597391928),(1465,118211795779737),(1467,8781695141206715383966),(1469,132506654990502),(1471,1711499814158442582),(1475,140204444623061),(1483,12752117929),(1486,17115575191167699038926685329665687556),(1487,15503704233),(1488,15503909015),(1499,981888635099136155),(1500,1022656043621925392297821782020),(1501,1531343734435389508),(1502,92369178271801),(1505,1612347497383321641),(1506,102815747006615),(1514,1144050660901961848),(1515,139651869827258),(1518,1693493109143355513),(1519,16108044397),(1523,12349390871),(1532,103365435662484),(1534,572023680311025720),(1541,27985420365),(1542,25301065757),(1543,8670956115124821655739),(1547,1058466322647072955),(1551,210030344265759),(1556,14765695129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475635 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b402782cd143d 0x169c13086fb014a 0x1ec43e2829d0db2 0x8a4275841d00d6) (w 0x143fd8335028e 0x341a7833d1006 0x361a7800d1002 0xb0c17882ef000d)) (q (w 0x5ae13785aa828f 0x8a60b9829101d5 0x92e14e84351399 0xec3a9807b1739) (w 0x1a8434285ed141e 0x263c3df42618d32 0x1fd40cc84411326 0x92c415828b139a))) (q (q (w 0x7fc532424b853a 0x7fe4c183270902 0x9be3f78a0b0fd9 0x208c40682d91029) (w 0x6c5ef875703b6 0xfe447687f283b7 0x1c0445187030cf6 0x21c0e689a501ea)) (q (w 0xeec0498744839b 0x111c51a81950632 0xb7c53783fd0892 0x7b431c86cd093a) (w 0x20ec33d889b0bf6 0xfa438187010e0a 0x203440a82c10312 0x62639e87d11046)))) (q (q (q (w 0x92c12d821f1031 0x269c19e41ed9046 0xa020f6c24b03da 0x62213ec01b097e) (w 0x133c0528a4f02d6 0x76c0f681cd02e6 0x1dbc25f826d0eae 0x9f42e8824b0502)) (q (w 0x111a0b5c5d1119a 0x6262f085a5062e 0xcba0e6c2690da5 0x20aa0edc33f1442) (w 0x7b6414882513be 0xda41b883490211 0xf642404281886e 0xad6248806c8507))) (q (q (w 0xb663b887391071 0x17f216fc327081d 0x16ac2d382d709fe 0x2034507880085f7) (w 0x163c45b8afc8633 0x290219ac279059a 0x275a1a3c58f110e 0xa4c19a434f803a)) (q (w 0xd5e1668afc866b 0x1df41ab829b04e5 0x1ba445e85ed01da 0x1f403f858d0dce) (w 0xcd61498335014a 0xd5e19a841d0f3d 0x20404184e90ac9 0x1b2c30e896886bf))))) (q (q (q (q (w 0x1df4052807d00fe 0x341af435786ae 0x11402e85f70ab6 0x11c030804900be) (w 0xd7c0d9879a86bf 0x1e7c245835706bf 0x1b341af4357866a 0xa3c1668afd0c9e)) (q (w 0x1e7c1ab827704f2 0x1df21abc48b066a 0xd7e14789ef0522 0x18b446080790f45) (w 0x11402e85f71482 0x11c030804900be 0x122c1ab819106be 0x6441498346808b))) (q (q (w 0x116022879f06ae 0x1df2023c331080d 0x2940728049806e 0xa744398277017e) (w 0x29040e481910342 0x1874040807d00fe 0x51a02ec64d0c5e 0x6140dc80770482)) (q (w 0xb843c2895f1532 0x2bf44ba82cd05a6 0x11602281bb00ba 0x11414782910091) (w 0x13dc5498568808b 0x1263cd80810106 0x1e7a022c7a3008a 0x29040c88045066a)))) (q (q (q (w 0x176022879f0526 0x1e7c2f486e50c91 0x1dca022c05d008a 0x187c075405d8cfe) (w 0x114153878080bf 0x122030c05d0f3e 0x1743cf80610d22 0x1e7a024c7a30f4e)) (q (w 0x1143c0805d03ba 0x1e02024c0490b66 0x1743cf80450c52 0x1e7c0228781054e) (w 0xac407e406180ba 0x228c1df87890b56 0x121434c86970cf6 0x1e0403f8083088a))) (q (q (w 0x18402e879f008a 0xefc3c040618f46 0x1843c7801b008a 0x11602e879f0092) (w 0x2c92024c66d06f9 0xfbc4d5405d813a 0x162c08480618ec2 0x26943bc407d8946)) (q (w 0x26ac1f78761000a 0xcc25488590e0a 0x13143b6407f806a 0x1f603e877100fe) (w 0x1fe01880350831 0x1a641a8898d0e99 0x6c03e807f0d0a 0xd409c407d8946)))))) (q (q (q (q (q (w 0x1f4040c7710066 0x99c476406180c2 0xd42e687750eda 0x179c255407d8066) (w 0x22b2041c033006a 0x12442dc82e101b2 0x1c14030875d0926 0x1da4254877910b2)) (q (w 0xcc01a80830a4a 0x1dc201ac07d0ef2 0xd4040407d8b1a 0xc40b9805e806b) (w 0x23343ae405f805e 0xd6040803500c2 0x264414889150e99 0xbc2d386f50c5e))) (q (q (w 0x13dc01a87650066 0x13f43a840618eea 0x6cc3b6406180c2 0x18601a876500c2) (w 0x8a43a8806b03b9 0xbc018841d0e9a 0x186401a8765097e 0x18403f875c8063)) (q (w 0x1f4018c0310d02 0x1a0448a80c280c3 0x1d6401a87650dba 0xa5402f406180c2) (w 0x1dc4030807d8e9a 0x17c3a640618062 0x1b74340807e80bf 0x1dc4069875d0b1a)))) (q (q (q (w 0xc43b8807d0062 0xd601a876511a6 0x17a40e38191059d 0xcc017858f0dca) (w 0xa4c03080310ee2 0xc43b880350ea2 0xd43a8829300be 0x3da017c0310ee2)) (q (w 0x8aa018c0af019a 0xce2e382cb02be 0x1b5201ac83b0939 0x111c28086070df2) (w 0xce4494837d0412 0x1a0a02fc045005e 0x2134532815103a6 0x1b842f1866d00be))) (q (q (w 0x23e42dc8a0103e2 0x24da02fc045005e 0x1142ed4061808a 0x1fe02285e080fb) (w 0x17f2026c0450099 0x1142ef4081808a 0xbc02285e28107 0x1140178600813b)) (q (w 0xbc02286048187 0xbc0228836819b 0x3ae01785d481cb 0x176207bc02f0b49) (w 0xbc2ee4109805e 0x5460178a2e8273 0x716022802f0389 0x71e0178045132d))))) (q (q (q (q (w 0x72601780450ed5 0x74e01780450779 0x1dea0abc04502ad 0x1b520eec02f008a) (w 0x2ee2115c02f008a 0x1141844267805e 0x1140bd42b1805e 0xb6022802c82f7)) (q (w 0x2a5a067c02f019d 0x11455b4309808a 0x1140324335805e 0x11402b4065805e) (w 0x1140c34057805e 0x9260178248830f 0x4ba025c0450095 0xbc10d412f808a))) (q (q (w 0xbc12b421b808a 0x1140684257808a 0x11419240d1805e 0x1141304325805e) (w 0xbc022818884c3 0x62602282d8805f 0x182022c04505f5 0x3ac03042d98186)) (q (w 0xd1e07b80cc85f7 0x7fa024c04d0091 0x147c12941ff8d3a 0xa1c0d0817c84a7) (w 0x1bc40d417d8512 0xd4600e85a680df 0xc4a037c00d00dd 0x92615883110492)))) (q (q (q (w 0x3920f2c2f903c9 0xac44fa43138c7e 0xd7e036840886af 0x2d020d7c059035d) (w 0xc4c1be436388ee 0x1b41068b468627 0xd9e06c8b24841b 0x7a60f481e704ad)) (q (w 0xa44114808f01d9 0x60c11d408f82e6 0x1cc08840ed8302 0x57c343418180ee) (w 0xf4c5ac86fd02c6 0x263a0b1c2f30b8e 0xfd407a82a71326 0x8a640688b5086a))) (q (q (w 0x8a61148ab50f65 0x8a611483bf0fd1 0x12fc2cf81b30ba1 0x269c403423b853a) (w 0x20340ab8a0104af 0x8a4394823b100a 0x7fa153c7f70496 0x201a0ffc67b0d0a)) (q (w 0x8a44028099043e 0x4fc2db4099853a 0x2034125829d0132 0x17443bb4099854e) (w 0x156c40689d1100a 0x26604c87e90496 0x6cc402895d04ad 0x26440688090452))))))) (q (q (q (q (q (q (w 0x17344cc40998496 0x261a09fc4c50132 0x8a43e3800d12f2 0x8a609f880909ee) (w 0x4ca12bc67d0b51 0x64411482770926 0x1bd441d82a91166 0x4fc40484f70b4e)) (q (w 0x1be434e898d0f66 0x4fc40484f70b4e 0x2dfc4004133901a 0x206040863a827f) (w 0x1041528239049d 0x8e6260806a8453 0xbcc46c80d71159 0xb4c027802701af))) (q (q (w 0x35c027424f859a 0xa9e09a815a81af 0x11a21b7c1810b95 0x7ec16384e50746) (w 0x22a2163c00505ea 0x73413042f58b9a 0x1f4439e84830d2a 0x4cc1f782f70996)) (q (w 0x205440087bd000a 0xca130c4bf0ede 0x242e3822d09c2 0x131413087e305e6) (w 0x231a019c8cd097e 0x3ec3de422d897e 0x257c13b82cd143e 0x20ec2f6849b0322)))) (q (q (q (w 0x2f7c51686cb0da2 0x208c26587d1103a 0x165c26284bf102a 0x6e207dc22d0066) (w 0xabc53a4261830a 0x1b4c24d82e1004e 0x13540d08a991112 0x226c35b85ed1096)) (q (w 0x1b2436386d11076 0x345ef8a2d0d96 0x20041f7822d103a 0x964019859701f6) (w 0x132c3e880050266 0x12fc40a84c51046 0x208a07dc9990067 0x8cc40082f706b6))) (q (q (w 0x21401980fb0b9a 0x22fa07dc41d0066 0xcc475422d8066 0x345ef83568467) (w 0x4f405580e3059a 0x2c43d88570b9a 0xa7407e875b147a 0x19ec34285fb1332)) (q (w 0x66417b898d0d32 0x10d421d88010fe6 0x1cf411687bd0466 0xcc00281330b66) (w 0x33a09ec0fb102a 0x1b3407e800b0156 0x1a6434d867b0d0a 0x1fcc3de833b131a))))) (q (q (q (q (w 0x1421d844113d2 0x66407d88151002 0x16cc11984350876 0x268440040cf9046) (w 0xcc002813307de 0x8ce01989a0845b 0x2c05580a702f5 0x19ec342889b01fa)) (q (w 0xcec19c898d0d32 0x200439e87f313d2 0x8cc45f87bd010a 0x33c27d84f9045a) (w 0x20544118033000a 0x2a3c12840cf81f6 0x29405582b101c6 0x1d6c51e800b134e))) (q (q (w 0x19ec34285ed01fa 0x1fcc24186990d42 0x208c067851d0e7a 0x4cc1f7813d05ee) (w 0x1ef44008815000a 0x21401980fb117e 0x2e01989a10066 0x3541f0884f0445)) (q (w 0x14d42e3818102ca 0x2c2e689a911f6 0xacc005c033027a 0x2314061889e8067) (w 0x10ec2de8032810b 0x33e17b84828067 0x35637081f101c9 0x3ee4158a3b02f9)))) (q (q (q (w 0xa8c07d841d1029 0x38418840fb8016 0x3b419a83fb01c6 0x39429182e90bf6) (w 0x19ec0d180c10562 0x38407d87bc81c3 0x1cdc41187f30e7a 0x1c242f687050066)) (q (w 0x1c0c3428753017e 0x200400580991056 0xfe4093844881c3 0x1c0431c87030cf6) (w 0x396196898281c7 0x1cf451d804b0359 0x1262025c8231056 0x13ec025833f0656))) (q (q (w 0x20ec411865f01c2 0x1a1418c87050d9a 0x19ec072873701c6 0x200400580990e06) (w 0x32070c0330fe6 0xaac17b40fb8916 0x261c3e884830ba2 0x13ec025881501f6)) (q (w 0x208c39e80e100fa 0x1a7438286cd1076 0x39439b80e30e0e 0x2c04c87030cf6) (w 0x12e01987f31002 0xeec40a848b10d1 0xc6402585210676 0x1c0c38086850d6e)))))) (q (q (q (q (q (w 0x2004411800b1056 0x16d407d82c08097 0x12e025800b1056 0x38638181ff0e0d) (w 0x260c1fc832b00c9 0x1a0c34288990e06 0x110421087bc80cb 0xcc3f980e10906)) (q (w 0x386383869d0e06 0xcc025800b04f9 0xcc005816b09fa 0x38e21a85bd0097) (w 0x19407086b111c5 0x131441580e31002 0x6c04c83e90096 0x6cc01987f30016))) (q (q (w 0x79c17d400b8096 0x1354134837906ea 0xce35a86d309a6 0x21dc2418173025d) (w 0x1c04383867b0d3a 0x214242404b8e06 0x24409381068133 0x2fc0328a3c81c3)) (q (w 0x92c2dc82e1115a 0xfd400d80f50266 0x2ad41368a73010e 0xfd40b585b7010e) (w 0x16d4245833c80cb 0x2c2a071c0650496 0x13c05283f90916 0x228c2d385ab059a)))) (q (q (q (w 0x38c38187010cf6 0xd72027c0650b6e 0x2b2027c04f07ea 0x11244c68a390122) (w 0x19ec312869d07f2 0xfa437a86ef0df2 0x3342d5860f00cb 0x1a5c2418a3f0602)) (q (w 0x16e40f886e103c6 0x13c099829d0096 0x58c004404f8496 0x269c2d840a58b9a) (w 0x1e840c8824f01c7 0x141fa88b5053a 0x1e6402784350022 0x13a008c04f086a))) (q (q (w 0xb8c07640fb8f32 0x3ac070837d0a32 0x183431086650186 0x52418b80650562) (w 0xfdc14189cb024a 0x1bdc4e388f107f2 0x1be434e86f50cf6 0x1894224809b088e)) (q (w 0x1b4c1f485ab0dde 0x4cc1f485ab0dde 0x1a741a0804f000a 0x26e07d85ab0df2) (w 0x13c070c005049d 0x38a04dc4410136 0x13143d080e10322 0x26c1fa87950b3e))))) (q (q (q (q (w 0x35a071c29d009e 0x142ac85ab059a 0x3b6071804f0b9a 0xb43da84f70461) (w 0x2440a48421147a 0x120c0cb83410506 0x189434e83f90892 0x1bbc37c867b0d0a)) (q (w 0x173407686f50dee 0xfa4008809b01c6 0x4602780050266 0xcdc25f806b16b9) (w 0xfdc193868514ca 0x1409983e90cf6 0xf5c02786f50022 0x1be434e81970902))) (q (q (w 0x169c273806880d7 0x35c245898a80d3 0x1ac2d582cd00d2 0x1a6008804f000a) (w 0x7941a68ba10859 0x153408e800680d7 0x1ac2e540918a96 0x44034806b8122)) (q (w 0x2cbc0f04091809e 0x13c03480910137 0x46008841d0022 0x221412f81e10071) (w 0x5ba027c5cd0073 0x1a6247848d015e 0x271a048c0f70cd1 0x224c60f40d782e2)))) (q (q (q (w 0x38e373869d0dba 0x1f9a076c54903c1 0x52c2d340f783ea 0xd4207dc6df1146) (w 0x9ac019411d9246 0x3ec2c640338c7a 0x4ac17382d8824b 0xfda093c5910dba)) (q (w 0x164436f889902a2 0x184099880b092e 0xb0a09ec7290422 0x8a46144149854e) (w 0x14ac10d4163887a 0x16ac182848282cb 0x1b7c37388a30d3a 0x5ae099880b0b1a))) (q (q (w 0x1f20b7c34507a9 0xa9c165417b89fe 0xd7a0a3c14702fb 0x4d40094047808e) (w 0x246048837a8347 0x2fe20d6c9cb065d 0xc1c0e541e78172 0x4f201fc483007e)) (q (w 0x1b942f4803f0326 0x5ac2c886e70d3a 0x1fc2f981331016 0xb5439482d709fe) (w 0x18f402b8592827b 0x228c2d384ff02a2 0xc41a1836c80af 0x405680fd086e)))))))) (q (q (q (q (q (q (q (w 0x13240b3805702f2 0xc9c19584830082 0x1b9c34e88991012 0x13fc03f860f00c2) (w 0xa9416a872905ae 0x228c2d3813d0f8e 0x202c4f085910dbe 0x606f816b0266)) (q (w 0x41fb84a107fd 0x169c27f807f0c1e 0xb5c36f88991146 0x1ca40b5859105aa) (w 0x37c099880b0fd2 0x83c109849e8003 0xfb405686110106 0x226446083f707fe))) (q (q (w 0x15e417842c8063 0x79406984770645 0x224c4b240fd83ea 0x16aa09ec5910dba) (w 0x58c000c80d0002 0x5ac2c886df1146 0x5ae099880b101a 0x1acc3718493100d)) (q (w 0xa6c40680010172 0x192436f88a31182 0x5ac3e381331016 0x202c14a88ee8003) (w 0x43d981730266 0x4ce03e89488003 0xbea0b5c645153d 0x5e6226837906ea)))) (q (q (q (w 0x1f820e5c24b1051 0x70407841ff804e 0x1d4c3f340f1897e 0x129c2888aef03c2) (w 0x68415e80290002 0x2fc45887eb1112 0x4415082f3050e 0x5d43ab41c18016)) (q (w 0x1a1444d81c10ba2 0x13dc15085a70dea 0x5d600580110fde 0x1ebc05f875301ed) (w 0x120c1708173050e 0x1a14449869d0b72 0x3de37a86ef0df2 0x1eba06ac52b01a9))) (q (q (w 0x1a742418173006e 0xb5c03e80d50e0e 0x3dc56d85ab155e 0xa8405287eb0496) (w 0x5d401487210002 0x5d40d9800b0022 0x3de248836681ab 0x124426e810f0591)) (q (w 0x6cc2bc825a82eb 0x4412587ed04de 0x3c43f541c18016 0x26f437b86cd145a) (w 0x1f0c02787ef09d6 0x13e00887ed01aa 0x3fc00c848f0bdd 0x189451684490fd6))))) (q (q (q (q (w 0x26f437b86ef0d9a 0x443f6800109d6 0x29200cc02901ea 0x643f7802985ea) (w 0x1f0c0e082f3009e 0x6606a800b0022 0x2c52014c2f30051 0x124c06a8b250922)) (q (w 0x6424582a30032 0x2962458018809f 0x124c06a829d00b9 0x66052804f0032) (w 0x1a1434e8753032d 0x17615f80a2809f 0x2c5a052c1a50031 0xbcc00b40d58922))) (q (q (w 0x5f45034017814a 0xbcc54c80f18316 0x47c00940f5814a 0x2245038687026a) (w 0xbcc00b80f5051a 0x22b2009c0a50052 0xdba00bc0a505e6 0xb2c55085ef1336)) (q (w 0x95418f80ee8053 0x10c2014c0290142 0x5c01480d9063e 0x29417980190026) (w 0x3c44564013843e 0x5e05282f31532 0x9040dc848b0401 0x236409b815b051a)))) (q (q (q (w 0x17ba014c2f3153e 0xb2c12081b90916 0x50c54c88ad02b6 0x29417981af0052) (w 0x1be2009c0170026 0xb342d586f5009e 0x3540508b1511b2 0xa1c05f86790922)) (q (w 0x29417980130542 0x45a00bc0010016 0x17bc0ad8055026a 0xaf433c8287002e) (w 0x29417980130542 0x64002828a8027 0x2c92009c29d0026 0xf200bc6e3041a))) (q (q (w 0x17b420e823b0472 0x6cc16986310df6 0x9c379800b0022 0x7a426940198026) (w 0x2d94207402989aa 0x4c1b28aad04ee 0x10fc15481df00a6 0xefc10f403d8172)) (q (w 0x1a744c687ae809f 0x4c01386310df2 0x54c029c00b0022 0xefc029404f809e) (w 0x2a5406e80168143 0x2a645eb816108fa 0x12940d0833710e6 0xc74381889b094e)))))) (q (q (q (q (q (w 0x111400c80130496 0x36027800d053a 0xc9c4af87110e19 0x20ec24d84990322) (w 0x2f7c07085ad0dea 0x23ac262800d0016 0x111405080530876 0x6a006c04f0026)) (q (w 0x5e00c8005034a 0x200dc0110015 0x2042006c017001a 0x1fac12c828b170e) (w 0x4400e82d304ae 0x4c01387c90016 0x28414e8019009e 0x2e00c800d0f6a))) (q (q (w 0x92006c0050001 0x2c55a804f0026 0x2c01e801b0032 0x2e00582a9006e) (w 0x7b2008c09b00d5 0x28a414640138016 0x11f43054017831a 0x5c051811b022a)) (q (w 0x2c3678826802f 0x6e14a87be8033 0x107a012c09d0d89 0xa3c15d40278016) (w 0x14444138287051a 0x68c16540378016 0x2a2c3f9403d8586 0xf2027c0050002)))) (q (q (q (w 0x1540ad4053978a 0x15fa035c5ef0402 0x2ddc1e28027106a 0x123425980b515de) (w 0xa340c681b9095e 0x10c059409b85e6 0x784088829b1642 0x2bbc2b88577142e)) (q (w 0x284429d88a90586 0xbcc143828d0372 0x2204ec09b0a12 0xb2c0af8aef0ad6) (w 0x142404e818b007a 0xbcc14680050136 0xde01b88148013 0x241798299050d))) (q (q (w 0x17bc03581488013 0xf40c78052807b 0x261798009000a 0x51c122818115dd) (w 0x24002807705e6 0x1cac53087ba807b 0x2c01e80d3104e 0x14c1a786ce80a7)) (q (w 0x2224147803d01a6 0xbcc00281470482 0x5201ec00900ee 0xb0c1658495026a) (w 0xa340448241036e 0x140048073007a 0x2c2e9400985e6 0x1ffc1f78446802b))))) (q (q (q (q (w 0xf600580050002 0x52a029c2210a61 0x4cc240406b89fe 0x7842e08a0880e7) (w 0x2c8424981748113 0x28a04dca130a0a 0x192c0588279026a 0xbe406c802b049a)) (q (w 0x124c2838a130a6a 0x1c2bb84dd0922 0x2cec08582628057 0xac23b816e813b) (w 0x124404e84db0aea 0x8f429a8a130926 0x2760058ad28057 0x1f44079813b04f5))) (q (q (w 0x2fc0e3829b016e 0x9ac3a98a671396 0x2b3c340869d0322 0xfbc36e86e712e6) (w 0x1f8c400858d0bae 0x1852050c9250246 0x1d4c06283390272 0x1a0c0b6826b141e)) (q (w 0x1bd437785fb039a 0xb4c1f789e5138e 0x1f8440987ff0b4e 0x37c0508739104e) (w 0x139c04d802b1426 0xae00580050002 0x209c3f082970f75 0x2494052c00b0143)))) (q (q (q (w 0x139c01580a50d9e 0x3da015c48b0136 0x122c216827f0926 0x26e0f085350b96) (w 0x2d4410b89170afd 0x172c43e802b09ca 0xe7c11740a58a6a 0x140528b4b00b2)) (q (w 0xd1400381610056 0x14d40f085cb0136 0xd14003816114be 0x14d40f085cb0136) (w 0x1eb2052c2f90137 0x25b45de87bd16d2 0x2940fa80a10167 0x16ac41340a18016))) (q (q (w 0x181c45c86f90b1e 0x9dc147844b0d1e 0x16407f809f033e 0x12441b9838d15be) (w 0x7ec16184e5059a 0x1dc24980a50142 0x14d400280010136 0x112a03bc00b0056)) (q (w 0x3fc2d5837302b2 0x7ec56f82cd09ca 0x1400081e10112 0x209c01c8aef0113) (w 0x26e00585350056 0x1be434e80f915a5 0x27e00587e10c62 0x209a050c2b504e9))))))) (q (q (q (q (q (q (w 0x2eda04fc00b013e 0x28c143827502ba 0xa6424880d9025a 0x27a052c493000a) (w 0x33a04dc0770136 0x163437380f90d3a 0x18c40f187d4813f 0x27c14c890f1146)) (q (w 0x26c0028001014a 0xb1c00340a580ee 0x124c2178363008e 0x29429a802b10aa) (w 0xec41a983d4808f 0x7442bf40b58702 0x2c84233827503aa 0x124c05a805b0162))) (q (q (w 0x2942c085350056 0x11dc002846500ee 0x1dc1a2810c80ef 0x242c347407787c2) (w 0x2b7c07f8089009e 0x215443e80070b96 0x22424880768113 0xac05280390136)) (q (w 0x79a01cc0470a6a 0x11e005881315ae 0xa4c324806b13ad 0x25b43da80470f92) (w 0x204c39688150ff2 0x5ac13c40478016 0x854059849300da 0x71203bcad5059a)))) (q (q (q (w 0x112419c80950726 0x12041498171088e 0x283c43c87531586 0x20043e8848307de) (w 0x14000804700ee 0x1b9442c85e90c72 0x1b9c34e86dd0d02 0x163436f88c111ca)) (q (w 0xce40298a9080ef 0x1624303844880a7 0x1d4c1f78097149a 0xcbc01a86988113) (w 0x1fc09986590902 0xe4c2404035838e 0x13fc4f282090d2e 0x26e16b80d6812b))) (q (q (w 0xd424e85f510f5 0x1fc32c81c7065e 0x11245618106806b 0x228c31c86990c62) (w 0xce450786830d0a 0x26c0308621006a 0xd61f780951066 0x1ce401a84930119)) (q (w 0x209c3ff87cf0016 0x402383f500ee 0x1e2a01ac00b000a 0x124c4e3806d0532) (w 0x209c0b187bb02e6 0x25407d40478016 0x25b438a80778b1a 0x25b43d840a587de))))) (q (q (q (q (w 0x11c052c6cf014a 0xe4245855b006a 0xd40b180050002 0x124424580390ab6) (w 0x9e405780a4806b 0x139424984910c8a 0x18e40cc844706e6 0x2b54166858d0dbe)) (q (w 0xa4c19c81c4808f 0x21ec0728a39149a 0x13c3e88ac3141e 0x11c40088150fe6) (w 0x2164340869d11ca 0x230444c86390bd2 0x1b7c37286dd0dce 0x1400085b30b1a))) (q (q (w 0x26345318062808f 0x5045dd80ad0656 0x1ca027c00b0fe2 0x2264340869710f2) (w 0x124c046804f0cee 0x1ea431086650c1e 0x26c419806100fe 0x12443f887cf012a)) (q (w 0x1ce441388130ffe 0x1400084cf008e 0x11e00585b30332 0x21ec2408aaf0265) (w 0x19ec34086970dea 0xdaa027c6771132 0x4bc0208683029a 0x12044c683d70f76)))) (q (q (q (w 0xf2039c00b0e72 0x18e443d8aaf0092 0x1a6434b86851146 0x13c5dd832b00e6) (w 0x1fc404a809b0992 0x1ce441388130ffe 0x66400280010ab6 0x28c2024c00b0b66)) (q (w 0x111c33289cb062e 0x19ec312860d1776 0x16ac37a86ef00ca 0x120c2408591060a) (w 0x25b409786970dbe 0x1ce09989e280cb 0x19603280770fcd 0x8c39081cf0e49))) (q (q (w 0x1324020807480ef 0x20043f980190b1a 0x14000807700ca 0x260a032c5b30332) (w 0x26c04a8327009e 0x204c3ff87f10092 0x11c0328739104e 0x122c01c80350332)) (q (w 0x1400085350056 0x2c267855b0b66 0xf9c39c805e800b 0x2c00281cb0096) (w 0x1a544d685aa8057 0x16e401581d30dde 0x133c2ad804b0dc2 0xae1f380050396)))))) (q (q (q (q (q (w 0x272c24083b70265 0x1c1c33d869d1306 0xb842dc81ab0e06 0x2c39c82d5182e) (w 0x17ac0f8802c806b 0x224c09583f9082a 0x5cc0b6867b0d0a 0x16ac4e386f50dde)) (q (w 0x7c4061403987ce 0x23e40ab80478dc2 0xe44030848b1026 0x401c82d5006a) (w 0x26c30481ff0056 0x1ce42ad87ff07ce 0x209c3f880050396 0x75c50c402b8016))) (q (q (w 0xa043e78585015e 0xfc0738491086e 0xc42f88497064e 0xf5c1cd849300fa) (w 0xb543dd8167060a 0x2634241848109ce 0x1a7400085a70b56 0x1c1c025862f1146)) (q (w 0x26c39c87030e02 0x204a018c00b0fe2 0xd6005852b0916 0x271c0b981f50f75) (w 0x1ce403082d50073 0x2c2dc82e10136 0xe600580388093 0x303c00083e90129)))) (q (q (q (w 0x1241c88039059a 0x16e41708035008e 0x72c30481ff0062 0xac00587f1000a) (w 0x2c00285cf104e 0xc600588128057 0x1fc201ac00b0f75 0x2c3ff40398016)) (q (w 0x12e00588268093 0x206a027c00b1041 0x2c39c405f8016 0x1f600587ce80cb) (w 0x1caa046c00b17a9 0x2c08940a58016 0x2be00581ee815b 0x3a2058c00b0311))) (q (q (w 0x274c025400b8016 0x9944d740b59046 0x2de0d88237159a 0x205fc45f0001) (w 0x130c05b40cf88ae 0x130c1ac40b78082 0x3765ee81ca81af 0x862070c58d0095)) (q (w 0x84184405980b2 0x39618a81da8043 0xba03bc07700c9 0xe14000401f803e) (w 0x39e2368000805f 0x2074c3890001 0x46400040ef88e2 0x3ce231800081e3))))) (q (q (q (q (w 0x207ac4610001 0x116400040f78236 0x622e800081ff 0x11a2083c4450241) (w 0x91c0fa410b888a 0x141a8410d8f4a 0x2a45b0850c8223 0xbbc38882990916)) (q (w 0x69c00389cf04ea 0xa145bd8161091a 0x1a054c48f0512 0x36c06c84250696) (w 0x5a40bc411383c2 0x8140f5858704d6 0xae415b830b061a 0x44208ac2e50206))) (q (q (w 0x4462c786df1146 0x34432b81ad1371 0xcac5618346822f 0x31452684488233) (w 0xfbc19f86630c2e 0x234403440c5876e 0x123c246829b162a 0x1a400e801880d3)) (q (w 0x36c01b411b8916 0x7840f280070b96 0x1f445e18118806f 0x21640e6869d04d6) (w 0x1b9c567809f120e 0xecc07086e50dba 0x243f1873d103a 0x1fcc1f48815000a)))) (q (q (q (w 0x2e5c059409f801a 0x79401b80b383ea 0x27e0028009013e 0x29400482f90165) (w 0x2d0401b40b3800a 0x29404f80b303c2 0xde08d8005003a 0xdc5ef80150479)) (q (w 0x27e00e86ce806f 0x18f4545826903b9 0x10f416f40b38c72 0x8940c88b6300a2) (w 0x36e10a82cf0172 0x73c36f832b0165 0x13bc39e83ef0b1a 0x243f1881d09e2))) (q (q (w 0x36c3f9800d003a 0x200400e809f0012 0x5b416c409f803a 0x57c08340b382e2) (w 0x3bc073800681b7 0x224c095804681cf 0x3be1b08048808f 0xda41d483c507c9)) (q (w 0x2dcc1a485330086 0x3da021c42f14d6 0x282083c4910926 0x3a406740a18926) (w 0x46614987d2819f 0x46e14988430f81 0x47e248812d04f1 0x5c05180db084d))))))))) (q (q (q (q (q (q (q (w 0x4b458c80d9068a 0x1f4a00bc42f0922 0x3fa06cc7bf0aa2 0x8206dc0011466) (w 0x36c206402182fe 0x2de14f80b681b7 0x601781070001 0x1d0c4aa8133090d)) (q (w 0xbe373869d02e6 0x45c18d816d0abd 0x1b9c34e86df1182 0x104c19c86e90bda) (w 0x45e2c886dd0d02 0x1d6a012c0250a5d 0x61c2b1412187d2 0xe744c141238562))) (q (q (w 0xc44105830c826b 0xcac0ee8a8a8273 0x50602380608277 0x1e9406981a100ad) (w 0xb40b9809880af 0x1d6c370863d012e 0x15c08680e68287 0xce40c1809080af)) (q (w 0x1d6c53284d509a6 0x1c0433d86850d6e 0x280447c80970e06 0x19402480ef0196) (w 0x32e34e809c8123 0x7c429583170625 0x1a7400783f7088e 0x226431c889303a6)))) (q (q (q (w 0x1b7c36e86e701c6 0x6a4062400f87d2 0x1fe450787530902 0x34451c8122818b) (w 0x99c31e826b0212 0x1a0431c8ac3018a 0xcac1fc88770242 0x734141889907ee)) (q (w 0xac41aa40c587d2 0x19ec09840298052 0xfa408081d90156 0x2b0c14180288157) (w 0x1a5c01986948053 0xd2014c3e90052 0x5c416880ab01fa 0x17c28980c90052))) (q (q (w 0xc41f4804f00ca 0xfa450a4029801a 0x3fc07880068067 0x1e92055c0e7019e) (w 0x1632064c10d04c2 0x4bc36f400f801e 0x224c1948126819f 0x3462c886dd0d02)) (q (w 0x14424c82110041 0x146067858c8043 0x7c401240cf80ee 0xfbc2da812b0652) (w 0x72012c6811126 0x83c24d40e38916 0x592077c5010b52 0x20409c40f1847e))))) (q (q (q (q (w 0x3c457982eb181a 0x228c07786e90bda 0x8d436f8c0b1182 0x1b7444986e510b2) (w 0x3be0dd80818b1e 0x3c640a8a011039 0x2fe07380e9017d 0x275a000c0f50001)) (q (w 0x14040bd40e789fe 0x21f407680ac81d3 0x16a056ca7b033a 0x50c47140ed81e6) (w 0x3fe29588990e6e 0x120a080c2f105d9 0x42647b87530ece 0xb3a056c0150159))) (q (q (w 0x2da43f240c98192 0x14ac19285a6821b 0x224c3728859046a 0x1404373869d0dba) (w 0x1b7c45185a70243 0x228c4728b2d021a 0x4362c786df1182 0x49e3f1813d1055)) (q (w 0x240c390410d821a 0x20ac5fe800e825f 0x444086400f8fe6 0x4c602887ae8223) (w 0x1fcc03a80f91001 0x10626481630082 0x444086800d0b1e 0x1c2c388810a80eb)))) (q (q (q (w 0xa64217827314d6 0x44403a80188273 0x272c04b81c68033 0x175c4b9883114ce) (w 0x27c1f787531472 0x1f44002800d1002 0x1b9c34e86dd0d02 0x43407e80758b1e)) (q (w 0xba04bc0190222 0x1d43b18037037a 0x230439e855b001a 0x1440e86df0d6e) (w 0x1ef407087d1102a 0x4440868019012e 0x642b6858e8033 0x6145f38752805f))) (q (q (w 0x3f416786e31002 0x3405c81630536 0x1fcc07e80c480eb 0x1a043f1800d00ea) (w 0x1b9c366869d00eb 0x163c36f86e50dba 0xbc00c8823021a 0x64409c8270812f)) (q (w 0x126424d82dd064e 0x540068037047a 0x45c0758122806f 0xce401d81cd0182) (w 0x1d4c5078a3910f6 0x1cf401b880107de 0x1b9436686df1182 0x1b9c34e86dd0d02)))))) (q (q (q (q (q (w 0x1654006874307ea 0x25c3de88151046 0xbc08680190fc6 0x12241908248806f) (w 0xfa456181d90506 0x17b417b80370fe6 0x1b9c37488990d3a 0x208c3de85950dbe)) (q (w 0x25c017873d0fc6 0x6600c810d001a 0xbe0d882990151 0xde1a7848b0031) (w 0x49a01dc3e701a1 0x1d7c2234097806e 0x7341f78a0f0892 0x1a04008880107de))) (q (q (w 0x163c36f86dd0c72 0x25c006873d0946 0x4601b87e30032 0xa543df88430f59) (w 0xde00881630033 0x3e414a8a570f59 0x4bc09040978022 0x1b7c45185a71132)) (q (w 0x228c59686ff0b1a 0xdc04b858d0dbe 0x20ac599890c806f 0x46c0084037806e) (w 0x4401b80978232 0x2a614987d0806f 0xbc05482ff0231 0xda060c011006e)))) (q (q (q (w 0x9b201bc0c1016e 0xdc00c40b7852a 0x6600880970022 0xde483802300a1) (w 0x3f4002809f1249 0x10407040518032 0x10600c800d00a2 0x1a742ac80751045)) (q (w 0x1b7437388a30d9a 0x1042c686df0dca 0x2a2020c01901ae 0x640028155124a) (w 0x2a2028c0110082 0x10402880110ae6 0x2e5c08982868083 0x1461b181e50f3a))) (q (q (w 0x6600c80050de1 0x10400882950f79 0x4400c85728023 0xbac17480988023) (w 0x302c449869d0606 0x1b7c36e86e7121a 0x1fd43f5858d0102 0xb12020c7210033)) (q (w 0x1d6008810700e2 0x1b7c4518ad706a2 0x24c03340978b1a 0x18f44be875b00fe) (w 0x6641038ac70a02 0x228c47280971006 0x163436f88c11132 0x3e4017804101be))))) (q (q (q (q (w 0x19e0b181bb0ab6 0x3fa03acad700e9 0xba444986810d3a 0x243436f86dd0dce) (w 0x1a407c88150b1a 0x58c3f9882b0ab6 0x102033c0670127 0x37c03480f9019e)) (q (w 0x19c0b181bb0ab6 0xde1f480368083 0x24a033cad70429 0x3dc02c40418082) (w 0xcc402d84670336 0x30a420580f301ea 0x592049c0b9087a 0x1fac37088330136))) (q (q (w 0x224c37288590f86 0x1b7c46088e50dba 0x1a406f80370b1a 0x7f40cf403780ce) (w 0x42c2338055026e 0x2dcc19983511642 0x59202ac0b914d2 0xdc04b409985ae)) (q (w 0x54448340378082 0x17c401f84970326 0x229c58380e900c2 0x1d043fa8207155e) (w 0xed4099403f81ce 0x12041f78a39088e 0x24c02a8803155e 0x18e42f4869d007e)))) (q (q (q (w 0x1b9437380e71146 0x1f4c06e81190dbe 0x37c00880370e82 0x26201bc0410ab6) (w 0x3c201fc7eb0dc2 0x20ac14d8069017a 0x2a42c786dd1126 0x15605c80370082)) (q (w 0x1b8c0c289eb0b71 0x224c415829b059e 0x2e4054858f0dba 0x15c04580fe8127) (w 0x156c0348815001e 0x1b9442c86df1056 0x1a7436e86811126 0x104054858f0dce))) (q (q (w 0x3e01b80550fe6 0x3c01bc0050011 0x3e416d400f8022 0x20a020c29b01a6) (w 0x188c1098447072e 0x4242d583ef0252 0xab409f85a711ee 0x4a02ac00f0022)) (q (w 0x15e006800f05fe 0x18e4340869d00a9 0x1b7c36e86e71146 0x15c020858d00ee) (w 0x2434009404180ce 0x4451182e105e6 0x2f7a009c29b001e 0x1b7c45185a70916))))))) (q (q (q (q (q (q (w 0x106020800f0b1a 0x15640885010435 0xbcc063825d004d 0x1c45cf40278012) (w 0x3c013882b016a 0x24a02bc0410022 0x3c013804102c6 0x1e444c440678022)) (q (w 0x15c48680a905c2 0x4c40080670fe6 0x3c00880271056 0x512007c29b0082) (w 0x16c16280bb01e6 0x160400081071642 0x202009c011001e 0x20445ab80b70e6a))) (q (q (w 0x740dd800f0026 0xa1c096805c8027 0x124c06a84910142 0x74013c0110532) (w 0x8432c832e8083 0x1b0c0298c0d00fe 0x13fc022887b0da6 0x3bc40183ef0a02)) (q (w 0x7426783f50376 0x1b7c46088e51146 0x216436e86810082 0x86009858f0dca) (w 0x843fc8025102d 0x133c2c786dd0082 0x1ec2010c013003a 0x13fc14a87150406)))) (q (q (q (w 0x740078021004e 0x1405640138026 0x4943fe40218022 0x1439a84ff0042) (w 0x13dc00e8013001a 0xa640504013924a 0x87405f8006804b 0x4408382990202)) (q (w 0x3c4b68130800f 0x163436f88c111ca 0x1ca003c0070026 0xbf4557875b10f2) (w 0x205c3df88030036 0x228c44c80750332 0x1b9c34e86dd0d02 0x2304472855b0032))) (q (q (w 0x3c003858d0dbe 0x18a00dc1bb0026 0x20c001866d0c46 0x29c1ce801f009a) (w 0x2c1c16a83f70b4e 0xcc57385ab0262 0x228c44c8011055a 0x1b7c46088e50c72)) (q (w 0x6400d800f0b1a 0x239426781bb0ab6 0x1c2c686df1182 0x2a0402a40038026) (w 0x1b84095822b0076 0x2b545ab81350426 0x224c37288590b4e 0xf9c46088e50dba))))) (q (q (q (q (w 0x1b7c4518899158e 0x21c05b87570b1a 0x4c00780070006 0x140bb4003823a) (w 0x18a003c0130006 0x19b43118447062e 0x169c1ce804d0106 0x2264451863915ce)) (q (w 0x1b7c16b82d50046 0xab42c68ad5120e 0x1c009c3e90022 0x474001800d099e) (w 0x2ac0fb80ec8007 0x41c59082430592 0x43c00b40078002 0x354248806d0146))) (q (q (w 0x4400380178926 0xb24322811e8033 0x6e00081071642 0x1a744eb806b032d) (w 0x1b7c46088e50dce 0xc0078bbd0b1e 0x4400180190036 0x3c03a80d88033)) (q (w 0xfc3fa401f8006 0x275c45382130026 0x216444988e5003e 0x1b7c37286dd1182) (w 0xc0078bbd0b1e 0x275a009c019099e 0x74001800f177a 0xdc00840138026)))) (q (q (q (w 0x3ec3fe40198026 0x6400684ff09ee 0x163436f88c111ca 0x2ef44eb80130042) (w 0x440048003001e 0x3dc06d40038026 0x4624781b5091a 0x228c1a8848b0005)) (q (w 0x1b3a001c58d0dbe 0x12c001c003001e 0x4e0018064801f 0x72c02f800b04b5) (w 0x72a00cc003001e 0xc00781ff0c12 0x64003802a803b 0x72003c003003a))) (q (q (w 0x1c00c802b002e 0x2c8401240078006 0x600e80190002 0x74000801b0031) (w 0x5e001802a8003 0x12401c83e70121 0x17c052800b0006 0x72c0038001002e)) (q (w 0x1a52000c0030062 0x14041928061008e 0x1202005c00f0026 0x1a5c3808ac3010a) (w 0x23e404a800b13ca 0x27c2005c00f07de 0x1d1c38382d50266 0x2c174852d0116)))))) (q (q (q (q (q (w 0xfbc04a88f90136 0xc00780130092 0xc400181cb0ab6 0x600180070002) (w 0x1e14c842f00a1 0x184c047400b8002 0x1b5c08a80cd0386 0x1e401a829100f6)) (q (w 0x1044005807d0192 0x190437a861d1076 0x1bec2f686ef0c4a 0x169c37b86bb037a) (w 0x294006803100be 0x1400481ff05a6 0xc00780130002 0x41429480b08017))) (q (q (w 0x7241bc81cd0206 0x12401e83ef11ee 0x189400481ff0016 0x1bdc35d81bd0dde) (w 0x34018805f0b4e 0xc0008005014a 0x1be2005c00f0026 0x1405285a70196)) (q (w 0xc0078001002f 0x3f43d480488033 0xe400481ff0032 0x3c00080050016) (w 0xc04e40018006 0x2e0348000800b 0x296200cc02f0001 0x6403e829101c6)))) (q (q (q (w 0x72c00580350002 0x66001800f03fe 0x16a00dc8810001 0x3d407980f700b2) (w 0x123c00881b5091a 0xb540a040118916 0x144e380950d2a 0x12404d801107de)) (q (w 0xd400081730036 0x4c00c81cb0016 0x5a008c003001e 0xc00780110016) (w 0x2c01580a48017 0x1a4002400b8006 0x169c37c869d0002 0x13a000c00b001e))) (q (q (w 0x7fa005c0010006 0x8f401c80090052 0x5427b808d000e 0x3c00580010006) (w 0x22406f802c800f 0x1411387531586 0x1a7412980070092 0x1be4342889b0d9a)) (q (w 0x13dc47686f50dee 0x2c046800d0062 0x16000800f0006 0xb840ff82d3061d) (w 0xf6c0578af90166 0x94c4ff85110a3a 0x1bec36685ed130e 0x5447688330dee))))) (q (q (q (q (w 0x23401889d109ee 0x4c001800f04b2 0x1403e80010016 0x1e25180058006) (w 0x4600584f7001d 0x17a00ac48b0009 0x6fa00bc0150006 0xc0e5806f1362)) (q (w 0x54005800f002e 0xb8448040198002 0x1bc00c807d173e 0x14001800f0396) (w 0x6600080150022 0x7e4021400d801a 0x600c80050002 0x3c000832710b9))) (q (q (w 0x53c06140018016 0x39432a88f70836 0x1a0c1ba896f0c4a 0x279410486ef10ba) (w 0xfbc28c8517137a 0x5c003800d0092 0xc008800f0016 0x61fa85110002)) (q (w 0x35c09d819500f9 0x34001817f03fe 0x2400c80050026 0x2544377862503e6) (w 0xd4437a883b00f2 0x34000803910ba 0x3c00a80190006 0x600b800b0022)))) (q (w 0x7fc5b380d700f9 0xc00c80050002 0x24008800b001e 0x19002a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h32 h44 h46 h47 h48 h50 h52 h58 h59 h61 h64 h89 h90 h91 h100 h105 h114 h122 h123 h125 h126
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2475635 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),Z2154,Z3382⟩,⟨(R u7 (R u6 Z318 6) 7),(R u91 Z1356 91),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3716⟩,⟨Z590,(R u32 Z1590 32),(R u50 Z2771 50),Z3882⟩,⟨(R u1 Z806 1),Z1881,Z2909,Z3981⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4162,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),Z2205,Z3441⟩,⟨(R u65 Z405 65),(R u91 Z1410 91),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3764⟩,⟨(R Z630 u69 69),(R u65 Z1679 65),Z2814,Z3917⟩,⟨Z898,(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123),Z4010⟩⟩,⟨⟨(R u100 Z187 100),(R u71 Z1148 71),(R u100 Z2269 100),Z3589⟩,⟨Z478,Z1468,Z2682,Z3823⟩,⟨(R u70 Z677 70),(R u100 Z1773 100),Z2840,Z3937⟩,⟨Z962,(R u71 Z1988 71),Z3247,Z4034⟩⟩,⟨⟨(R u7 Z287 7),Z1202,Z2360,Z3645⟩,⟨Z528,Z1534,(R u113 Z2739 113),Z3860⟩,⟨(R u71 Z729 71),(R u100 Z1837 100),(R (R Z2880 u52 52) u64 64),Z3961⟩,⟨Z1002,(R u100 Z2043 100),Z3327,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1069 6),(R (R Z2166 u105 105) u122 122),Z3388⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3722⟩,⟨(R Z602 u5 5),(R u32 Z1608 32),(R (R Z2800 u114 114) u126 126),Z3886⟩,⟨(R u113 (R u65 Z828 65) 113),Z1892,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4166,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R (R Z2220 u105 105) u123 123),Z3496⟩,⟨Z428,(R u90 Z1417 90),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3780⟩,⟨(R u6 Z641 6),Z1698,Z2819,Z3921⟩,⟨(R Z919 u27 27),(R u70 Z1946 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4014⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1155 71),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3613⟩,⟨Z501,(R (R Z1479 u89 89) u125 125),(R u100 Z2692 100),Z3827⟩,⟨(R u7 Z688 7),(R u100 Z1780 100),Z2847,Z3941⟩,⟨(R Z976 u52 52),(R u71 Z1997 71),(R (R Z3260 u123 123) u125 125),Z4042⟩⟩,⟨⟨(R u71 Z302 71),(R u57 Z1234 57),(R (R Z2379 u112 112) u126 126),Z3665⟩,⟨(R Z551 u44 44),(R u32 Z1543 32),(R u50 Z2754 50),Z3864⟩,⟨(R u32 Z742 32),(R u100 Z1847 100),(R (R Z2885 u52 52) u64 64),Z3969⟩,⟨Z1019,(R u57 Z2070 57),Z3335,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1076 6),Z2170,Z3417⟩,⟨(R u1 Z373 1),(R u32 Z1392 32),(R u121 (R u113 Z2531 113) 121),Z3739⟩,⟨Z613,(R (R u32 Z1612 32) u64 64),Z2806,Z3901⟩,⟨Z845,Z1905,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1116 7),Z2252,Z3512⟩,⟨(R u90 Z453 90),Z1434,(R u113 Z2632 113),Z3787⟩,⟨(R Z656 u46 46),(R u100 Z1721 100),Z2830,Z3929⟩,⟨(R u91 Z933 91),Z1952,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4022⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1168 32),Z2306,Z3618⟩,⟨Z507,(R u32 Z1484 32),Z2703,Z3832⟩,⟨(R u7 Z700 7),(R u100 Z1826 100),Z2854,Z3945⟩,⟨Z988,(R u71 Z2003 71),(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z4046 u126 126)⟩⟩,⟨⟨(R u71 Z310 71),(R u90 Z1312 90),Z2421,Z3690⟩,⟨Z561,(R u91 Z1572 91),(R u50 Z2760 50),Z3874⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1851 100),Z2896,Z3973⟩,⟨Z1032,(R u57 Z2078 57),Z3352,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3432⟩,⟨(R u1 Z383 1),(R u91 (R u90 Z1403 90) 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3760⟩,⟨Z622,(R u1 Z1653 1),Z2810,Z3905⟩,⟨(R u90 Z873 90),(R u6 Z1918 6),Z3097,Z4006⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1130 7),Z2259,Z3540⟩,⟨(R u90 Z463 90),(R Z1452 u61 61),(R Z2645 u123 123),Z3805⟩,⟨(R u70 Z670 70),Z1760,Z2836,Z3933⟩,⟨Z947,(R u7 Z1968 7),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4028⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1181 32),(R (R Z2325 u105 105) u125 125),Z3635⟩,⟨(R u91 Z516 91),(R Z1506 u26 26),(R (R Z2726 u49 49) u61 61),Z3840⟩,⟨(R u71 Z721 71),(R u100 Z1832 100),Z2858,Z3957⟩,⟨Z995,(R u48 Z2019 48),Z3319,Z4081⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2427,Z3708⟩,⟨Z577,(R u91 Z1578 91),(R u50 Z2765 50),Z3878⟩,⟨Z792,Z1869,Z2902,Z3977⟩,⟨Z1041,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3375,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4131,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1057,Z2156,Z3384⟩,⟨(R u7 (R u6 Z319 6) 7),(R u91 Z1365 91),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3718⟩,⟨Z596,(R u32 Z1593 32),Z2777,Z3883⟩,⟨(R u1 Z809 1),Z1883,Z2910,Z3982⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4163 u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),Z2214,Z3446⟩,⟨(R (R Z417 u89 89) u105 105),(R u91 Z1411 91),Z2594,Z3775⟩,⟨Z633,(R u113 (R u65 Z1682 65) 113),Z2815,Z3918⟩,⟨Z902,(R u70 Z1940 70),(R (R Z3102 u122 122) u123 123),(R Z4011 u126 126)⟩⟩,⟨⟨Z188,(R u71 Z1150 71),(R Z2272 u112 112),Z3591⟩,⟨Z481,(R (R Z1476 u89 89) u125 125),(R u100 Z2683 100),Z3824⟩,⟨(R u70 Z679 70),(R u100 Z1774 100),Z2841,Z3938⟩,⟨Z963,(R u71 Z1991 71),Z3257,Z4037⟩⟩,⟨⟨(R u7 Z296 7),(R Z1210 u96 96),Z2362,Z3651⟩,⟨Z530,(R u32 Z1536 32),(R u113 Z2745 113),Z3861⟩,⟨(R u71 Z730 71),(R u100 Z1839 100),(R (R Z2881 u52 52) u64 64),Z3962⟩,⟨Z1003,(R u100 Z2049 100),Z3328,(R Z4088 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1071 6),(R (R Z2167 u105 105) u122 122),Z3390⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u91 Z1373 91) u123 123),(R u121 (R u113 Z2525 113) 121),Z3733⟩,⟨Z607,(R (R u32 Z1609 32) u64 64),(R (R Z2801 u114 114) u126 126),Z3896⟩,⟨(R u65 Z830 65),Z1895,Z3052,Z3994⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4167 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R Z2221 u123 123),Z3500⟩,⟨Z434,Z1421,(R (R Z2620 u49 49) u59 59),Z3783⟩,⟨(R u6 Z644 6),(R u50 Z1701 50),Z2823,Z3922⟩,⟨(R u91 Z926 91),(R u70 Z1949 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4015⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1156 71),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3615⟩,⟨(R u91 Z503 91),(R (R Z1480 u89 89) u125 125),(R u100 Z2693 100),Z3828⟩,⟨(R u7 Z691 7),Z1783,Z2849,Z3942⟩,⟨(R Z977 u52 52),(R u71 Z1999 71),(R (R Z3263 u123 123) u125 125),Z4043⟩⟩,⟨⟨(R u71 Z303 71),(R u57 Z1235 57),(R (R Z2381 u112 112) u126 126),Z3668⟩,⟨(R Z552 u44 44),(R u32 Z1544 32),Z2755,Z3866⟩,⟨(R u48 Z746 48),(R u100 Z1848 100),Z2887,Z3970⟩,⟨Z1022,(R u57 Z2072 57),Z3337,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3425⟩,⟨(R u1 Z376 1),(R u32 Z1393 32),(R u121 (R u113 Z2532 113) 121),Z3756⟩,⟨Z616,(R (R u32 Z1613 32) u64 64),Z2807,Z3902⟩,⟨(R u50 Z849 50),(R u6 Z1909 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4003⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1120 7),Z2253,Z3519⟩,⟨Z454,Z1439,(R u113 Z2633 113),Z3789⟩,⟨(R u70 Z664 70),(R u100 Z1730 100),Z2833,Z3930⟩,⟨(R u91 Z935 91),Z1958,Z3211,Z4023⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1172 32),Z2311,Z3619⟩,⟨(R u91 Z510 91),(R u32 Z1485 32),(R (R Z2721 u49 49) u61 61),Z3833⟩,⟨(R u7 Z703 7),(R u100 Z1827 100),Z2855,Z3946⟩,⟨Z989,(R u71 Z2004 71),(R (R (R Z3316 u96 96) u112 112) u126 126),Z4047⟩⟩,⟨⟨(R u71 Z311 71),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2422,Z3692⟩,⟨Z574,(R u91 Z1573 91),Z2761,Z3875⟩,⟨(R u48 (R u32 Z758 32) 48),Z1852,Z2897,Z3974⟩,⟨Z1034,(R u57 Z2080 57),Z3353,(R Z4121 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4159,Z35,Z35⟩,(R u70 Z1091 70),(R (R Z2196 u47 47) u59 59),Z3433⟩,⟨(R u1 Z385 1),(R u91 (R u90 Z1404 90) 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3761⟩,⟨Z625,(R u65 Z1670 65),Z2811,Z3906⟩,⟨(R u90 Z876 90),(R u6 Z1921 6),Z3098,Z4007⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1132,(R u100 Z2263 100),Z3550⟩,⟨(R u90 Z466 90),(R Z1453 u61 61),Z2678,Z3806⟩,⟨(R u70 Z673 70),Z1763,Z2837,Z3934⟩,⟨Z951,(R u7 Z1971 7),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1186,(R Z2326 u125 125),Z3641⟩,⟨(R u91 Z519 91),(R u90 Z1512 90),(R u113 Z2732 113),Z3854⟩,⟨(R u71 Z723 71),(R u100 Z1833 100),Z2859,Z3958⟩,⟨Z998,(R u48 Z2025 48),Z3320,Z4084⟩⟩,⟨⟨Z315,(R (R u90 Z1321 90) u122 122),(R Z2430 u112 112),Z3710⟩,⟨Z578,(R u91 Z1579 91),(R u50 Z2766 50),Z3879⟩,⟨(R u1 Z795 1),(R Z1874 u5 5),Z2903,Z3978⟩,⟨Z1045,(R (R Z2141 u44 44) u58 58),Z3376,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1060 6),Z2161,Z3385⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3719⟩,⟨Z599,(R u32 Z1599 32),Z2782,Z3884⟩,⟨(R u65 Z821 65),Z1886,Z2911,Z3987⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4164,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R (R Z2217 u105 105) u123 123),Z3454⟩,⟨Z421,(R u90 Z1415 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3776⟩,⟨(R u6 Z635 6),(R u113 (R u65 Z1685 65) 113),Z2817,Z3919⟩,⟨Z905,(R u70 Z1941 70),(R Z3103 u123 123),(R Z4012 u126 126)⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1152 71),Z2276,Z3602⟩,⟨(R Z495 u27 27),(R (R Z1477 u89 89) u125 125),(R u100 Z2690 100),Z3825⟩,⟨Z682,(R u100 Z1777 100),Z2843,Z3939⟩,⟨(R Z973 u52 52),(R u71 Z1993 71),(R (R Z3258 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1213 u96 96),(R (R Z2376 u112 112) u126 126),Z3661⟩,⟨Z548,(R u32 Z1537 32),(R Z2750 u125 125),Z3862⟩,⟨(R u71 Z732 71),(R u100 Z1841 100),(R Z2883 u64 64),Z3967⟩,⟨Z1004,(R Z2061 u112 112),Z3331,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4138 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),(R (R Z2168 u105 105) u122 122),Z3412⟩,⟨Z368,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u121 (R u113 Z2528 113) 121),Z3735⟩,⟨Z610,(R (R u32 Z1610 32) u64 64),(R (R Z2804 u114 114) u126 126),Z3897⟩,⟨(R u113 (R u65 Z834 65) 113),(R Z1900 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3996⟩⟩,⟨⟨Z88,Z1110,(R (R Z2222 u105 105) u123 123),Z3509⟩,⟨(R Z442 u26 26),Z1428,(R u113 Z2623 113),Z3784⟩,⟨(R u6 Z647 6),(R u50 Z1710 50),Z2824,Z3927⟩,⟨(R u91 Z929 91),(R u70 Z1950 70),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4018⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1158,(R (R Z2301 u46 46) u61 61),Z3616⟩,⟨Z504,Z1481,(R Z2695 u114 114),Z3829⟩,⟨(R u7 Z694 7),Z1789,Z2850,Z3943⟩,⟨Z978,(R u71 Z2000 71),Z3295,Z4044⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1237 u26 26) u27 27),Z2419,Z3670⟩,⟨(R Z553 u44 44),(R Z1560 u27 27),(R u50 Z2758 50),Z3868⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1849 100),Z2890,Z3971⟩,⟨(R Z1025 u5 5),(R u57 Z2074 57),Z3339,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4156 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3427⟩,⟨(R u1 Z379 1),(R u32 Z1394 32),(R (R u113 Z2537 113) u114 114),Z3758⟩,⟨Z618,(R u1 Z1644 1),Z2808,Z3903⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1127 7),(R u100 Z2257 100),Z3521⟩,⟨(R u90 Z457 90),(R Z1450 u61 61),(R u113 Z2636 113),Z3801⟩,⟨(R u70 Z667 70),(R Z1744 u114 114),Z2834,Z3931⟩,⟨(R u91 Z939 91),(R u7 Z1962 7),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1174 32),Z2317,Z3632⟩,⟨(R u91 Z512 91),(R u32 Z1496 32),(R (R Z2722 u49 49) u61 61),Z3835⟩,⟨(R u71 Z717 71),(R u100 Z1828 100),Z2856,Z3951⟩,⟨Z992,Z2005,Z3317,Z4079⟩⟩,⟨⟨(R u71 Z312 71),(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2424,Z3696⟩,⟨Z575,Z1575,Z2762,Z3876⟩,⟨(R (R Z789 u96 96) u112 112),Z1860,Z2899,(R Z3975 u126 126)⟩,⟨Z1035,Z2117,Z3372,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4160 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),Z2201,Z3434⟩,⟨(R u65 Z396 65),(R u91 (R u90 Z1405 90) 91),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3762⟩,⟨(R Z627 u69 69),(R u65 Z1673 65),Z2812,Z3911⟩,⟨(R u90 Z882 90),(R u6 Z1924 6),(R (R Z3099 u122 122) u123 123),Z4008⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1139 71),(R u100 Z2264 100),Z3557⟩,⟨Z469,Z1456,(R u100 Z2679 100),Z3817⟩,⟨(R u70 Z674 70),(R Z1768 u36 36),Z2838,(R Z3935 u126 126)⟩,⟨Z952,(R u7 Z1974 7),Z3245,(R Z4030 u126 126)⟩⟩,⟨⟨(R u7 Z285 7),Z1193,(R (R Z2327 u105 105) u125 125),Z3642⟩,⟨Z522,(R u90 Z1513 90),(R u113 Z2733 113),Z3858⟩,⟨(R u71 Z726 71),(R u100 Z1835 100),Z2862,Z3959⟩,⟨Z999,(R Z2034 u36 36),Z3321,Z4085⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u91 Z1353 91),(R Z2432 u112 112),Z3712⟩,⟨Z579,(R Z1584 u96 96),Z2768,Z3880⟩,⟨(R u1 Z798 1),(R Z1875 u5 5),Z2906,Z3979⟩,⟨Z1048,(R (R Z2142 u46 46) u58 58),Z3378,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1063 6),(R (R Z2164 u105 105) u122 122),Z3386⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3721⟩,⟨(R Z601 u5 5),(R u32 Z1601 32),Z2783,Z3885⟩,⟨(R u65 Z824 65),Z1889,(R u57 Z2928 57),Z3988⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4165 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R (R Z2219 u105 105) u123 123),Z3495⟩,⟨Z425,(R u90 Z1416 90),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3778⟩,⟨(R u6 Z638 6),Z1693,Z2818,Z3920⟩,⟨Z911,(R u70 Z1944 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4013⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1153 71),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3610⟩,⟨(R Z500 u27 27),(R Z1478 u125 125),Z2691,Z3826⟩,⟨Z686,(R u100 Z1778 100),Z2846,Z3940⟩,⟨(R Z975 u52 52),(R u71 Z1994 71),(R (R Z3259 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u71 Z301 71),(R Z1214 u96 96),(R (R Z2378 u112 112) u126 126),Z3663⟩,⟨(R Z550 u44 44),(R u32 Z1538 32),Z2753,Z3863⟩,⟨Z739,(R u100 Z1846 100),(R (R Z2884 u52 52) u64 64),Z3968⟩,⟨Z1013,(R u57 Z2067 57),Z3333,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),(R Z2169 u122 122),Z3415⟩,⟨(R u1 Z370 1),Z1375,(R u121 (R u113 Z2529 113) 121),Z3737⟩,⟨Z612,(R (R u32 Z1611 32) u64 64),(R (R Z2805 u114 114) u126 126),Z3900⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1901 u69 69),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3997⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1113 7),(R u100 Z2251 100),Z3510⟩,⟨(R u90 Z450 90),Z1433,(R u113 Z2624 113),Z3786⟩,⟨(R u6 Z650 6),(R Z1715 u36 36),Z2829,Z3928⟩,⟨Z931,(R u70 Z1951 70),(R (R (R Z3183 u46 46) u58 58) u61 61),Z4021⟩⟩,⟨⟨(R u70 Z271 70),Z1163,Z2304,Z3617⟩,⟨(R u91 Z506 91),(R u32 Z1483 32),Z2700,Z3830⟩,⟨(R u7 Z697 7),Z1798,Z2853,Z3944⟩,⟨Z986,(R u71 Z2002 71),(R (R (R Z3313 u96 96) u112 112) u126 126),Z4045⟩⟩,⟨⟨(R u71 Z309 71),(R u90 Z1307 90),Z2420,Z3689⟩,⟨Z557,(R u91 Z1571 91),(R u50 Z2759 50),Z3873⟩,⟨(R u48 Z752 48),(R u100 Z1850 100),Z2893,Z3972⟩,⟨Z1031,(R u57 Z2076 57),Z3341,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4157,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R (R Z2194 u44 44) u59 59),Z3430⟩,⟨(R u1 Z382 1),Z1395,(R u50 Z2560 50),Z3759⟩,⟨Z619,(R u1 Z1647 1),Z2809,Z3904⟩,⟨(R Z866 u26 26),(R u6 Z1915 6),Z3096,Z4005⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1129 7),(R u100 Z2258 100),Z3531⟩,⟨(R u90 Z459 90),(R Z1451 u61 61),Z2639,Z3803⟩,⟨(R u70 Z668 70),Z1746,Z2835,Z3932⟩,⟨(R u91 Z942 91),(R u7 Z1965 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1178 32),(R (R Z2323 u105 105) u125 125),Z3633⟩,⟨Z513,(R u32 Z1497 32),(R Z2724 u61 61),Z3837⟩,⟨(R u71 Z720 71),(R u100 Z1830 100),Z2857,Z3952⟩,⟨Z994,Z2011,Z3318,Z4080⟩⟩,⟨⟨(R u71 Z313 71),(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2425,Z3707⟩,⟨Z576,Z1576,(R u50 Z2764 50),Z3877⟩,⟨(R (R Z790 u96 96) u112 112),Z1866,Z2900,(R Z3976 u126 126)⟩,⟨Z1039,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3373,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4161,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),Z2203,Z3437⟩,⟨(R u65 Z399 65),(R u91 Z1409 91),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3763⟩,⟨(R Z628 u69 69),(R u113 (R u65 Z1676 65) 113),Z2813,Z3912⟩,⟨(R Z894 u114 114),(R u70 Z1935 70),(R (R Z3100 u122 122) u123 123),Z4009⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1144 71),Z2265,Z3559⟩,⟨Z474,Z1457,(R u100 Z2681 100),Z3818⟩,⟨(R u70 Z676 70),(R Z1769 u36 36),Z2839,(R Z3936 u126 126)⟩,⟨Z953,(R u7 Z1977 7),Z3246,Z4031⟩⟩,⟨⟨(R u7 Z286 7),Z1196,(R (R Z2328 u105 105) u125 125),Z3644⟩,⟨Z527,(R (R Z1531 u96 96) u126 126),(R u113 Z2738 113),Z3859⟩,⟨(R u71 Z727 71),(R u100 Z1836 100),Z2869,Z3960⟩,⟨Z1001,(R u100 Z2038 100),Z3323,Z4086⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u91 Z1354 91),(R Z2433 u112 112),Z3713⟩,⟨Z580,(R u32 Z1588 32),(R u50 Z2770 50),Z3881⟩,⟨(R u1 Z800 1),Z1880,Z2908,Z3980⟩,⟨(R Z1051 u69 69),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3380,Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
