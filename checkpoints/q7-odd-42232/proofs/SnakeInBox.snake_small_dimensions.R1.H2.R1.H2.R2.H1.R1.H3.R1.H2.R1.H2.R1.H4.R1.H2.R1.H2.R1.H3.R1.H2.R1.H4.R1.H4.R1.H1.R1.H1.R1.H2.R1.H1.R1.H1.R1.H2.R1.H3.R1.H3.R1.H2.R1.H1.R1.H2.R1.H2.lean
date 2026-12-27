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
private def s2102980 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131957099724906) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 122610110881943) (lf 3326229)) (node (lf 401425) (lf 1515673) (lf 128658297077922) (lf 3490133)) (node (lf 50029859659795) (lf 5033730115) (lf 69826572574827) (lf 3408255)) (node (lf 11476983971) (lf 14027432133) (lf 140754200363192) (lf 14227767313))) (node (node (lf 1122437) (lf 3288719399) (lf 136903762026649) (lf 3359007)) (node (lf 84672462880915) (lf 32439015923739) (lf 131407143297191) (lf 3514795)) (node (lf 1286173) (lf 954875284410613892) (lf 140203907735787) (lf 14227767301)) (node (lf 10846892702916925472774) (lf 14966989007) (lf 210015244632126) (lf 102264782405656))) (node (node (lf 237585) (lf 1450033) (lf 120960977551514) (lf 3277107)) (node (lf 47830836387863) (lf 12685107373) (lf 1630363545496281162) (lf 3506539)) (node (lf 2214846487) (lf 14564253833) (lf 9372022478413690945710) (lf 139271)) (node (lf 10920724719606218145800) (lf 1080978823360118928) (lf 3187075) (lf 136350717116456))) (node (node (lf 385041) (lf 12617810068) (lf 140202699579551) (lf 3162439)) (node (lf 10330428896601853558792) (lf 17114325179) (lf 62129722712109) (lf 3424627)) (node (lf 2214830105) (lf 129207314784459) (lf 9445818464107209818288) (lf 15435874311)) (node (lf 58827831861283) (lf 186922681532436) (lf 3227913) (lf 139652204838996)))) (node (node (node (node (lf 1204359) (lf 139654083887216) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 122060287959190) (lf 3326231)) (node (lf 1450129) (lf 16711622809) (lf 195720318058532) (lf 3473751)) (node (lf 10404368998033204142098) (lf 1614019) (lf 62129856897103) (lf 3539327)) (node (lf 2751766563) (lf 15906480325) (lf 17248919741) (lf 14630920282))) (node (node (lf 1105927) (lf 7449468967) (lf 50033349713947) (lf 3309861)) (node (lf 46731190542357) (lf 105016045559979) (lf 132506789404841) (lf 3424613)) (node (lf 4093911069) (lf 56630687948871) (lf 132507192058063) (lf 14630469637)) (node (lf 127005338443943) (lf 14966972615) (lf 141304358756543) (lf 126454038577176))) (node (node (lf 368669) (lf 7583703085) (lf 121510733455517) (lf 3309887)) (node (lf 118207768879251) (lf 12685107357) (lf 1630363545428901930) (lf 3285391)) (node (lf 4228112407) (lf 1044949476048404616) (lf 1657386792662171728) (lf 10200743943)) (node (lf 128105521160359) (lf 5704933395) (lf 3260675) (lf 119859250413626))) (node (node (lf 1433745) (lf 12819161239) (lf 1144036915530023070) (lf 3162443)) (node (lf 101715094462613) (lf 17114325151) (lf 7584194605) (lf 3375481)) (node (lf 88521290481808) (lf 981897982156300482) (lf 24830951474) (lf 16107044871)) (node (lf 102815948431523) (lf 121510330671253) (lf 3260685) (lf 131955757547606)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 14564384981) (lf 3473689)) (node (lf 1812111379) (lf 136901614182553) (lf 196819964190758) (lf 3440987)) (node (lf 120407194820755) (lf 1613893) (lf 61030076833871) (lf 1089553)) (node (lf 11342749859) (lf 5436465227) (lf 17181802684) (lf 15704662122))) (node (node (lf 581639) (lf 16040468655) (lf 1558295504352788506) (lf 3408169)) (node (lf 10537312403) (lf 104466222637210) (lf 16712081641) (lf 3359079)) (node (lf 12684861595) (lf 14430101703) (lf 140203773485287) (lf 15704342533)) (node (lf 15503581351) (lf 1712209) (lf 140754602934462) (lf 139648178307096))) (node (node (lf 1286289) (lf 1080961228892078224) (lf 14832803997) (lf 3440961)) (node (lf 14429642899) (lf 4228341807) (lf 15906726059) (lf 3408241)) (node (lf 12819095707) (lf 1663051) (lf 1657386792527724592) (lf 12482723847)) (node (lf 8560118005452542083208) (lf 6107586627) (lf 3416479) (lf 136351925076026))) (node (node (lf 1695879) (lf 104465954029718) (lf 23622975520) (lf 3342667)) (node (lf 119309428007061) (lf 4228259873) (lf 132507057873069) (lf 3473785)) (node (lf 2885984291) (lf 5167996997) (lf 25233924152) (lf 17046683655)) (node (lf 129205167022243) (lf 120960574849172) (lf 3211535) (lf 128657491050586)))) (node (node (node (lf 73733) (lf 15906349229) (lf 14564384921) (lf 3244315)) (node (lf 3422773267) (lf 33539064487979) (lf 15638257863) (lf 3408225)) (node (lf 981871590655615122) (lf 11953868503918561476612) (lf 69826438291535) (lf 11274616837)) (node (lf 1368103) (lf 7449731147) (lf 25636626542) (lf 16644186232))) (node (node (lf 1630343) (lf 12819226791) (lf 122610245001371) (lf 3244331)) (node (lf 14295474325) (lf 1548349) (lf 1117024664621465768) (lf 3359083)) (node (lf 14832345237) (lf 127008023109831) (lf 140203773452463) (lf 16643981317)) (node (lf 26940786647049) (lf 12396716465226540220432) (lf 141304358969585) (lf 119858042454056))) (node (node (lf 1679517) (lf 12685090965) (lf 122610245099679) (lf 3547567)) (node (lf 18143619768341) (lf 8523341855) (lf 15772246187) (lf 3506545)) (node (lf 14966841503) (lf 12175256455500821782594) (lf 141303419347153) (lf 14362001415)) (node (lf 32438747504683) (lf 186922681647172) (lf 3547567) (lf 126458065109076))) (node (node (lf 927837191354318982) (lf 8120639529) (lf 1892547) (lf 3375445)) (node (lf 7969822190145161576584) (lf 1441185969645944864) (lf 16175177901) (lf 3219847)) (node (lf 3422904355) (lf 14027432139) (lf 141303956185273) (lf 11274616849)) (node (lf 1417261) (lf 188022327492630) (lf 3326223) (lf 128658296356966))))) (node (node (node (node (node (lf 1204357) (lf 136355146301546) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 119311441649815) (lf 3162391)) (node (lf 663569) (lf 2039993) (lf 23891640388) (lf 3359063)) (node (lf 50031738740763) (lf 5033746499) (lf 62129856929871) (lf 3441023)) (node (lf 1368227) (lf 14832771277) (lf 140754200232120) (lf 14228267092))) (node (node (lf 1220741) (lf 7449485359) (lf 16711884953) (lf 3522847)) (node (lf 1220629) (lf 11584834534455804051482) (lf 1071984270166769830) (lf 3539297)) (node (lf 1946378261) (lf 1630279) (lf 132507192090831) (lf 14228168788)) (node (lf 10847144907794593103878) (lf 13893198023) (lf 210015244632126) (lf 116558433779736))) (node (node (lf 368657) (lf 3288719401) (lf 122060489179290) (lf 3391803)) (node (lf 10256524826167014998022) (lf 12685107357) (lf 1630363545496281130) (lf 3309933)) (node (lf 4228128799) (lf 15638143173) (lf 1974385) (lf 1187847)) (node (lf 10920724719606218129416) (lf 5839167571) (lf 3195139) (lf 139649252048936))) (node (node (lf 647185) (lf 103366442385556) (lf 1144036915530088654) (lf 3211591)) (node (lf 10330428900450345598984) (lf 140200551866543) (lf 7315742797) (lf 3473779)) (node (lf 270365) (lf 120410416439491) (lf 9445818464106941382832) (lf 15436144742)) (node (lf 10994520702001000833058) (lf 121510599237829) (lf 3178765) (lf 119861129461846)))) (node (node (node (node (lf 1335431) (lf 139654620758136) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 118761685827734) (lf 3375385)) (node (lf 1712273) (lf 12416524441) (lf 195720318058532) (lf 3490135)) (node (lf 120407060603027) (lf 13624729795) (lf 62129856897071) (lf 1105925)) (node (lf 3020234789) (lf 15906611405) (lf 17248788669) (lf 15435874321))) (node (node (lf 73735) (lf 7449600047) (lf 190221619183690) (lf 3326245)) (node (lf 10182728842672787832836) (lf 105016045559963) (lf 16712016103) (lf 3457381)) (node (lf 4093878293) (lf 12027664488512300269574) (lf 132507192058031) (lf 14630821978)) (node (lf 15503532199) (lf 16040714439) (lf 140203773386943) (lf 128653061865496))) (node (node (lf 630813) (lf 7583703081) (lf 14832853197) (lf 3350935)) (node (lf 10671562903) (lf 1548461) (lf 16040960235) (lf 3309935)) (node (lf 10551816850933027127318) (lf 1044953874094915720) (lf 1657386792662171696) (lf 10201653272)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 3293443) (lf 126456320278586))) (node (node (lf 1695889) (lf 12752191654) (lf 1144036915261587614) (lf 3195211)) (node (lf 119307280507029) (lf 1144019321196232862) (lf 13429734148749316948012) (lf 3408249)) (node (lf 88521156264080) (lf 1053955576194228418) (lf 2039929) (lf 16107233392)) (node (lf 129205167038635) (lf 120960776315076) (lf 3293453) (lf 136353804124246)))) (node (node (node (lf 1597603) (lf 15906250925) (lf 136903762043093) (lf 3490073)) (node (lf 3422724115) (lf 1531963) (lf 1612349146650951718) (lf 3490139)) (node (lf 120409073901723) (lf 46734412128323) (lf 61030076833839) (lf 1187973)) (node (lf 11611185315) (lf 5436465223) (lf 17181671612) (lf 16107044881))) (node (node (lf 1122439) (lf 11745452199) (lf 1558295504352788506) (lf 3424553)) (node (lf 14295408787) (lf 855787295844155546) (lf 136905372803241) (lf 3408231)) (node (lf 14832345243) (lf 15503843527) (lf 140203773485263) (lf 15704563818)) (node (lf 8486285992611741450374) (lf 5436465229) (lf 140203706269886) (lf 102265856147496))) (node (node (lf 1417361) (lf 3959840803) (lf 995415378645057692) (lf 3473729)) (node (lf 14429708439) (lf 4228341791) (lf 130307900137643) (lf 3441009)) (node (lf 14966579355) (lf 58829979623499) (lf 141303419363565) (lf 12483354682)) (node (lf 8560118009301034123400) (lf 6107586579) (lf 3449251) (lf 139650460008506))) (node (node (lf 1433759) (lf 12752044182) (lf 23622975520) (lf 3178833)) (node (lf 6789122479188201341064) (lf 11806195463340117327904) (lf 15906726093) (lf 3506553)) (node (lf 3422855203) (lf 7315497035) (lf 25233924152) (lf 17046757502)) (node (lf 837765199746654370) (lf 990910679573102740) (lf 3244303) (lf 131956025983066)))) (node (node (node (lf 172037) (lf 8707709976289488486564) (lf 136903762043033) (lf 3277083)) (node (lf 10134659219) (lf 33539064487963) (lf 15638257831) (lf 3440993)) (node (lf 981886983952629915) (lf 14295802051) (lf 69826438291503) (lf 11275378728)) (node (lf 56627600613411) (lf 7449731143) (lf 210015244632126) (lf 17046683665))) (node (node (lf 9739988966106397196292) (lf 16040452263) (lf 122060556427466) (lf 3457325)) (node (lf 7822122132367603810436) (lf 4094124077) (lf 1925227) (lf 3391851)) (node (lf 14832607389) (lf 8486466157489704943750) (lf 8855513644349823500462) (lf 16644087928)) (node (lf 10920724719606218145828) (lf 14027448525) (lf 17249018097) (lf 126455112319016))) (node (node (lf 1679533) (lf 12617973924) (lf 140202699612367) (lf 3178821)) (node (lf 18143619768329) (lf 11732696719070832476190) (lf 1071986469458493610) (lf 3539313)) (node (lf 1318945) (lf 12175328513094859710530) (lf 141303419314385) (lf 14362402902)) (node (lf 58827026571307) (lf 186922681647124) (lf 3383707) (lf 128657088397396))) (node (node (lf 1187857) (lf 8120639513) (lf 1892515) (lf 3391829)) (node (lf 7969822190145161560200) (lf 1441185969377509408) (lf 1080994218401956012) (lf 3416479)) (node (lf 11208532131) (lf 13758980293) (lf 141303956054201) (lf 11275477032)) (node (lf 3288703019) (lf 1540278906820018198) (lf 3178773) (lf 131956831289446))))) (node (node (node (node (node (lf 1335429) (lf 139653681234026) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 122609976533143) (lf 3211543)) (node (lf 1187977) (lf 12416524441) (lf 23891640356) (lf 3408215)) (node (lf 50031738707987) (lf 13356277955) (lf 62129856929839) (lf 3473791)) (node (lf 1400995) (lf 15906513101) (lf 136904768684216) (lf 14362001425))) (node (node (lf 1351813) (lf 3154468903) (lf 1117012018962530456) (lf 3178789)) (node (lf 46730922074131) (lf 11584834534455803985946) (lf 136905372803303) (lf 3375461)) (node (lf 4093878299) (lf 56630151012419) (lf 132507192090799) (lf 14362001413)) (node (lf 11342766243) (lf 14966972619) (lf 141304358887647) (lf 117657945423896))) (node (node (lf 630801) (lf 7583703087) (lf 121510733455565) (lf 3277117)) (node (lf 10256777031044682629126) (lf 1548475) (lf 13355938164705535279146) (lf 3342701)) (node (lf 2080595991) (lf 1044953874766020804) (lf 62129856946257) (lf 1105937)) (node (lf 92919941079177) (lf 6107603027) (lf 3219847) (lf 116560715481146))) (node (node (lf 9961593105864873607174) (lf 12819308711) (lf 1004422578034032798) (lf 3227975)) (node (lf 10330428900450345582600) (lf 140200551866527) (lf 7315742765) (lf 3506547)) (node (lf 270361) (lf 129207314800843) (lf 9445818463007429755056) (lf 15704342535)) (node (lf 102816082665643) (lf 121510599237781) (lf 3195149) (lf 126458199326806)))) (node (node (node (lf 1597575) (lf 15906218155) (lf 999917878962077846) (lf 3408153)) (node (lf 1204243) (lf 16711622825) (lf 1892455) (lf 3359067)) (node (lf 120409073885339) (lf 1630403) (lf 69826572574799) (lf 1089543)) (node (lf 10773096719422698307588) (lf 8707854109071898132676) (lf 15906611389) (lf 15436226662))) (node (node (lf 188423) (lf 91277957943850287122169894) (lf 190221619183642) (lf 3211559)) (node (lf 10268876947) (lf 103916399583387) (lf 136904835915945) (lf 3506533)) (node (lf 10478020867438799962132) (lf 12027736546106338197510) (lf 140203907735759) (lf 15435874309)) (node (lf 11745419427) (lf 16040845519) (lf 140754603065566) (lf 131951596797976))) (node (node (lf 630829) (lf 797232803100295312) (lf 14832853149) (lf 3375425)) (node (lf 14429659287) (lf 1548445) (lf 131407546245323) (lf 3342703)) (node (lf 14966595743) (lf 1044953874766020744) (lf 13577312605488510795824) (lf 11274616839)) (node (lf 8560118009301034123428) (lf 5839151171) (lf 3326211) (lf 128655343566906))) (node (node (lf 1302663) (lf 12752191638) (lf 2883664) (lf 3244363)) (node (lf 101715094462601) (lf 4228358177) (lf 16175177963) (lf 3424633)) (node (lf 1335331) (lf 1053962173263995074) (lf 3080313) (lf 16643981319)) (node (lf 102816082649251) (lf 120960776315028) (lf 3326221) (lf 139652339056726)))) (node (node (node (lf 873787397950718084) (lf 12684992677) (lf 119311441764505) (lf 3162395)) (node (lf 1812127763) (lf 34638710399019) (lf 196819494158374) (lf 3318163)) (node (lf 120409073868947) (lf 5704818755) (lf 69826438324303) (lf 10200743941)) (node (lf 11611218085) (lf 7449747535) (lf 15839494332) (lf 16107315312))) (node (node (lf 1237127) (lf 12819226795) (lf 122610379350219) (lf 3457321)) (node (lf 10537345173) (lf 103366643761306) (lf 16175145129) (lf 3424615)) (node (lf 10805813397) (lf 15503909063) (lf 140203773485231) (lf 16107044869)) (node (lf 1384489) (lf 7583965263) (lf 17249067257) (lf 116559507521576))) (node (node (lf 1679505) (lf 3959840787) (lf 122610245099727) (lf 3506497)) (node (lf 7895918115861830975622) (lf 8523341883) (lf 16040943819) (lf 3457393)) (node (lf 12819095703) (lf 58829979639883) (lf 141303419363561) (lf 14227767303)) (node (lf 8560118009301034107016) (lf 1744981) (lf 3482023) (lf 117661971955796))) (node (node (lf 1695903) (lf 1515577) (lf 23622975520) (lf 3211601)) (node (lf 7969714099905612644488) (lf 1441185969646010416) (lf 15906726061) (lf 3539321)) (node (lf 2886000675) (lf 5436448837) (lf 25233924152) (lf 10200743953)) (node (lf 1053937981860438178) (lf 1761367) (lf 3260687) (lf 136354072559706)))) (node (node (node (lf 303109) (lf 1433647) (lf 16711885013) (lf 3440925)) (node (lf 10403094675) (lf 34638576115755) (lf 16040911047) (lf 3473761)) (node (lf 981886983818403986) (lf 117111747289283) (lf 110620845065368920025317422) (lf 12482723845)) (node (lf 56628003282983) (lf 14027448523) (lf 25636626494) (lf 17046839422))) (node (node (lf 11342651529) (lf 16040583343) (lf 122060556427418) (lf 3440943)) (node (lf 1237015) (lf 4094124061) (lf 61030211084363) (lf 3441003)) (node (lf 8117414157133615939732) (lf 15637995717) (lf 9372026984762365821102) (lf 17046683653)) (node (lf 10920688686960707141640) (lf 16174948559) (lf 141304291852528) (lf 128654135607336))) (node (node (lf 918828892453732484) (lf 12617973908) (lf 140202699612319) (lf 3293509)) (node (lf 31338296188951) (lf 12819325103) (lf 1941613) (lf 3359091)) (node (lf 2214846489) (lf 120410416455883) (lf 9445818464107210014928) (lf 14630469639)) (node (lf 58827831877675) (lf 1531270608053633044) (lf 3178761) (lf 131955623329876))) (node (node (lf 139273) (lf 66524279021593) (lf 1925315) (lf 3424597)) (node (lf 1269787) (lf 1441184869865881632) (lf 1957999) (lf 3359103)) (node (lf 11476967587) (lf 14832738507) (lf 136904835801273) (lf 12482723857)) (node (lf 3288703013) (lf 188022327394326) (lf 3195157) (lf 136354877866086))))) (node (node (node (node (node (lf 1597573) (lf 136355548954736) (lf 1597573) (lf 1597573)) (lf 90673421238059478307651620) (lf 122060287959238) (lf 3277079)) (node (lf 1319057) (lf 16711622825) (lf 23891312676) (lf 3424599)) (node (lf 10404224882845128286226) (lf 13624713411) (lf 69826572574823) (lf 3506559)) (node (lf 1351717) (lf 14832738501) (lf 17248919773) (lf 14362484822))) (node (node (lf 1613957) (lf 4228243495) (lf 1794139) (lf 3195173)) (node (lf 46731190509587) (lf 11584834533905444192282) (lf 16175145191) (lf 3391845)) (node (lf 2214830101) (lf 56630687883331) (lf 140203907735783) (lf 14362386518)) (node (lf 11745435815) (lf 16040714443) (lf 141304358887615) (lf 119856968712216))) (node (node (lf 368645) (lf 3288703017) (lf 14832853205) (lf 3277119)) (node (lf 10268893331) (lf 12685107373) (lf 1630362445917274154) (lf 3244399)) (node (lf 4228112411) (lf 972891882010476680) (lf 62129856716849) (lf 1187975)) (node (lf 128104447402149) (lf 5704933443) (lf 3227907) (lf 117660227125306))) (node (node (lf 1302673) (lf 12819308695) (lf 1144036915530088606) (lf 3342663)) (node (lf 84122774184073) (lf 17114325167) (lf 7584194637) (lf 3252619)) (node (lf 88521290514576) (lf 129207314768067) (lf 679987) (lf 15704580202)) (node (lf 129204361732267) (lf 119311307415701) (lf 3244301) (lf 128657222615126)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 122060220711062) (lf 3424537)) (node (lf 1543675923) (lf 16711622809) (lf 196819964190790) (lf 3391835)) (node (lf 102815008776339) (lf 1663171) (lf 69826438324327) (lf 1187845)) (node (lf 95119098552483) (lf 1695823) (lf 17181802716) (lf 15704342545))) (node (node (lf 319495) (lf 12819243183) (lf 190221619118106) (lf 3227943)) (node (lf 117108257235091) (lf 104466222637226) (lf 15638257833) (lf 3539301)) (node (lf 10537361557) (lf 14430036163) (lf 140203907735727) (lf 15436128358)) (node (lf 15503515811) (lf 8781650092566125297862) (lf 140754603065534) (lf 136349643374616))) (node (node (lf 9887797121271134814212) (lf 1080961229026328720) (lf 14832804045) (lf 3408193)) (node (lf 10671546515) (lf 1564735) (lf 15906726091) (lf 3375473)) (node (lf 10671579287) (lf 1044953874766004360) (lf 1657386792661942320) (lf 11275395112)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 3350935) (lf 131953878499386))) (node (node (lf 1433735) (lf 12349390998) (lf 2883616) (lf 3260747)) (node (lf 101715094446217) (lf 4228325409) (lf 132507057873101) (lf 3449251)) (node (lf 2617548835) (lf 1679437) (lf 25233924152) (lf 16644104312)) (node (lf 129205167055019) (lf 118761551593620) (lf 3162383) (lf 126458467762266)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 16711885015) (lf 3195163)) (node (lf 3422740499) (lf 34638710399003) (lf 1612349146650951718) (lf 3375457)) (node (lf 837756402579759250) (lf 5704884293) (lf 69826438324271) (lf 10201636888)) (node (lf 774711505958748292) (lf 5302214727) (lf 2089087) (lf 16643981329))) (node (node (lf 1368199) (lf 16040452267) (lf 122610379350171) (lf 3162411)) (node (lf 14295441557) (lf 104466155389082) (lf 16712016041) (lf 3457383)) (node (lf 12684861589) (lf 127008023044291) (lf 140203773452495) (lf 16107217008)) (node (lf 26940786663461) (lf 7583965261) (lf 17249067249) (lf 117659019165736))) (node (node (lf 1417373) (lf 1378133375235407890) (lf 140202699612375) (lf 3522881)) (node (lf 1253401) (lf 8523341871) (lf 16040943787) (lf 3482023)) (node (lf 14966579351) (lf 58829979607107) (lf 141303419347177) (lf 14228185172)) (node (lf 1400875) (lf 46734814781461) (lf 3514795) (lf 119860995244116))) (node (node (lf 1695919) (lf 3825541145) (lf 1925351) (lf 3342673)) (node (lf 7969822186296669536392) (lf 1441185969646010400) (lf 16175177933) (lf 3187075)) (node (lf 3422871587) (lf 7315529805) (lf 141303956185305) (lf 10201735192)) (node (lf 1053944578930204834) (lf 188022327492678) (lf 3293455) (lf 139652607492186)))) (node (node (node (lf 565253) (lf 3288719403) (lf 14564368537) (lf 3490077)) (node (lf 10403111059) (lf 34638576115739) (lf 15503777959) (lf 3490145)) (node (lf 981886983952621714) (lf 14295867589) (lf 110621361578709332299202606) (lf 12483338298)) (node (lf 56628003266595) (lf 14027448519) (lf 210015244632126) (lf 92369177608216))) (node (node (lf 6198790635083801870468) (lf 8781505959783715651750) (lf 999920078253801626) (lf 3227955)) (node (lf 47830433718291) (lf 1423171021246398492) (lf 59930564976683) (lf 3457387)) (node (lf 1302559) (lf 15638143175) (lf 9372026984762097385646) (lf 17046741118)) (node (lf 10920724715757726105608) (lf 16174948557) (lf 3162371) (lf 131952670539816))) (node (node (lf 253969) (lf 12349374612) (lf 140202699579599) (lf 3342661)) (node (lf 10330428900450345598996) (lf 12819325087) (lf 7584194667) (lf 3391859)) (node (lf 270367) (lf 120410282221763) (lf 8892402629997261095088) (lf 14630838362)) (node (lf 58827831894059) (lf 1531270608053633044) (lf 3211529) (lf 136353669906516))) (node (node (lf 270353) (lf 1515689) (lf 1925283) (lf 3473749)) (node (lf 50031738724379) (lf 4765294659) (lf 62129856929895) (lf 3383707)) (node (lf 1351843) (lf 15906480331) (lf 140754200363224) (lf 12483436602)) (node (lf 4094042157) (lf 122610110881991) (lf 3277077) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc08b806700b9 0xfba406c023013a 0x334205480f816e 0x204e19184949023) (w 0x15bc36e86ff0dd1 0x17c403248158ad2 0x170c37c85f0902f 0x101a40cc00100ca)) (q (w 0x116c21d481b866a 0x17240fc365103b 0x19ca410c4f509e6 0x1ba42b648238dee) (w 0x209e34188258bb6 0x1212411c8230bdd 0x1bdc2f14829830e 0x20ae000804f0b7e))) (q (q (w 0x20b623e847f0029 0x1242417c5bf0001 0x17142f2483189fe 0x17962f885c5809e) (w 0x1722f8c2c91041 0x176c33c48338896 0x174433d83da906b 0xf6c41a8682906f)) (q (w 0x1754355483587f2 0x20ee37884831073 0x10f241ec323075d 0x28c1ed483f822a) (w 0x210e36b86b69083 0x211635386fb0dd5 0x14b4423c5b70b59 0xace0f282b29093)))) (q (q (q (w 0x172425c37f0b1d 0x52426c37f041a 0x1bfc35c484f88f6 0x214626f84c28d73) (w 0x214e29c83ab00f1 0x102210fc21f03c5 0xdf442548558826 0x215e05983ec9097)) (q (w 0x9ba42cc6ff0d61 0x149c2b1485b8506 0x217e208840a90bb 0xfda430c3c507b9) (w 0x21961e588638652 0x1c0a332c6e70cc9 0x21a634388678dde 0x128a435c33510bd))) (q (q (w 0x15d2436c4a70a4e 0x18ba437c5db0dd2 0x1b5c378462f8dce 0x1744353848690e3) (w 0x21d62b988738dd6 0x103a43bc01f003a 0x1bbc369487988ae 0x2164374487b8dda)) (q (w 0x1bf243fc48f10fb 0x220e37488818dfe 0x19ea442c28d0b09 0x1b5c33f48878df6) (w 0x175c34048898d56 0x222e13f826e8d03 0x15c2446c8830ae1 0x223e33d85d10dd6))))) (q (q (q (q (w 0x2182438c8710c69 0x16ba430c01f0036 0x6fc38c48918a4e 0xc7618e83ea9127) (w 0x9b244ac5d50c69 0xf0c1ee48978506 0x152a44cc01f0036 0x226e37e85db0d9e)) (q (w 0x167244ec2c50561 0x22862ed889f8dfa 0x228e1fb839b0b31 0x22962b888830b39) (w 0x221230bc6f90c2d 0x1bb42b748a7896e 0x1942454c6510ba6 0x1852455c6ed0dde))) (q (q (w 0x174c37646158dee 0x22be258857e915b 0x229a458c8670b35 0x1a8430948b38826) (w 0x15c407286f3116b 0x22e627c805c916f 0x166245dc6fb0d4d 0x1bcc2b8488d911a)) (q (w 0x22fe30988bd8bae 0x7400c84b71125 0x23061ca85989127 0x123a461c2830b05) (w 0x174c34d48c58646 0x232620b88c2918f 0x1a5a465c23900f1 0x233e2cc88cd9102)))) (q (q (q (w 0x22da468c1ab1115 0x1bf245bc01b0032 0x9ec45b4825904a 0x14dc2d648b782ca) (w 0x18c645d863091a7 0x160246ac2e10561 0x216c14181991126 0x2366283849091af)) (q (w 0x1c8246dc507091d 0x12dc2c048dd883a 0x9d413b871911bf 0x22e627b88b891c3) (w 0x238e00f801d090d 0x15b437585d10d4e 0x239e11c82ea91cb 0x220435248e982b2))) (q (q (w 0x18ce377863291d7 0xada476c5190b31 0x18c447148ef822a 0x23c60b280e48c63) (w 0xf82479c2830b09 0x11ba47ac5d10cf6 0x23e62e988f78d36 0x640b280e50c1e)) (q (w 0x56403c48fb8036 0x69c20584090752 0x9dc38c889710b6 0x1a6247ec70f0e16) (w 0x23f247fc67b0df6 0x9d42c148fd882e 0x2f447e88fa9203 0x16d439e48fb8e4a)))))) (q (q (q (q (q (w 0x1bf444b82cf0b3a 0x6c072860b0bb6 0x10b247ec1650032 0x18d446b49038796) (w 0x6407286110baa 0x2f447e81650036 0x229c13b87188c23 0x19e444c88dc8c6b)) (q (w 0x1cf42ce86fd0bb6 0x18d444b82cf0b6a 0x23ec05e861111c2 0xbec2a384728c23) (w 0x1942e785f88c6b 0x17e620884088b9f 0x184630888b70e71 0x191e2fa86c90c8d))) (q (q (w 0x1a92449c6311125 0x66444948b790b2 0x108c2c2489390b6 0x184438a88d7851e) (w 0x224e05e889311bb 0x1a0a470c4230b05 0x1bbc34348fb8dfe 0x241643483f691fb)) (q (w 0x6f2449c8930e71 0x229a0dec24b0c62 0x6f438c46318aee 0x66425887350c62) (w 0x2f400e801910b6 0xfda0dec73911ba 0x108c48046318d06 0x9ba38cc6110e2a)))) (q (q (q (w 0x226439248dd8332 0x224c0de87189203 0xa3c2c141bd8e72 0x224e44386ea8e33) (w 0x23d62b888f50dd5 0x15b2483c8250b39 0x6f2484c5d10dd6 0x69413741bd91ca)) (q (w 0x242e422856c91cb 0x20ca486c3350815 0x113408b4833889a 0x110c21d840f013e) (w 0x24462958562921f 0x74a489c3870641 0x114445c49158356 0xc8248bc5930b22))) (q (q (w 0x19a248cc30706f6 0xb542cf46698dee 0xd5c1a9882a8b3f 0x10b421580ff020a) (w 0x1b2a48dc1dd03c2 0x19428e85f70d2a 0x247634083da8d97 0x1bca48fc5650f29)) (q (w 0x1704417491d923a 0xc8c1888348905f 0x248e1fb83dd1243 0x1dea492c90b0905) (w 0x13a493c4af04fa 0x16dc42e49298bc6 0x37a42ec08b0112 0x664248492b82ca))))) (q (q (q (q (w 0xa1c3cc492d89fa 0x1ac42ed86e90ae6 0x66419182750926 0x73c1a481d509fa) (w 0x22404284b50ac6 0x61c24183110116 0x12d42b241cf8d4e 0x22c04481cf09ba)) (q (w 0x143c2db879c839f 0x1ba42ed86b10922 0x6642bb87990ada 0x22404281cb03aa) (w 0xd62249c79104fe 0xdce26484c306e6 0x73e0c38493039d 0x21425b828703a9))) (q (q (w 0x9fc0e544938112 0x1ac42488199125f 0x1e642b686e90bb6 0x61c04480850926) (w 0x24ce22384649263 0x73c3ca84ff1261 0x7f417e41cf8f22 0x7f417a49318406)) (q (w 0x179403249358406 0xd2249bc1630bcb 0x22c04284af066a 0x170e37c85c29273) (w 0x24ba49dc2cf04e5 0x61c04480850356 0x120a0e7c1cf0f1a 0x16d42c7492f89be)))) (q (q (q (w 0x24fe15c825a927b 0x21724a0c5bb0b1d 0xc3c1b54943894a 0x294054882a928b) (w 0x251e3a1870f00f6 0xc5c18a83c307b6 0x107421187830eee 0x62c33d84170f0e)) (q (w 0x25260e7877b0312 0x22426e84df123d 0x15f4241891f8116 0x97a4a5c7910af6) (w 0xf0c1ee894d8146 0x25041f2825e929f 0x120c26e84df0f2a 0x16ec2c049518f22))) (q (q (w 0x25443c14953894a 0xf1c4a3494f929e 0x120c27183e107b2 0x104c3bb878312a3) (w 0x252c4a787870836 0x19ec0c387911292 0x1dec0c4818b0d4e 0x6e40724949839e)) (q (w 0x175c328861305fa 0x15d437686f30ba6 0x120a4a5c27d02ca 0x252a4a7c4e3062e) (w 0x25564a6894b8572 0x25243cc818704b6 0x1dda4abc1cf0ef6 0x15d24abc9570832))))))) (q (q (q (q (q (q (w 0xc441f8495984ea 0x2576208878692b7 0x170407186030189 0xbf42f182d30372) (w 0x1dfc0b2804f05ee 0x252c16280a50152 0x194430982610572 0x1bb437985d30bae)) (q (w 0x1d0c387807b12b2 0x1e0c4a7877704ea 0x62c3c3895712ba 0x1e640e7877b030e) (w 0x3163c886a71292 0x13c0b0c16108dd 0x42df85c10bc6 0x174c34d8951062a))) (q (q (w 0x1c3c03d89590dda 0x2ec046894f0e86 0x1e440288713018a 0x1e0c3bb87990cf6) (w 0x25243c3895712ba 0x73c3bd818b0312 0x3163c384190d4e 0x28c2dfc28104bd)) (q (w 0x61c21283db0b83 0x19ec3c183c307ea 0x97a062c949018a 0x25543cc45e3816e) (w 0x3142f187771292 0x96c0c381cf0ef6 0x9d449545e3830e 0x252e1e6882e8c07)))) (q (q (q (w 0x174c34d80db08dd 0x184c05186030dda 0x9d42b986f30bae 0x23c42f189490f32) (w 0x1bcc2eb86130146 0x1e642f182750ae6 0x36e0c382611292 0x31406d841f0eed)) (q (w 0x149c248878c818b 0x1e542db85af09fa 0xb5412581b70f3a 0x59417b82fd059e) (w 0x176c35882c50efe 0x1bb42e986510dd2 0x1ddc15c82750ae6 0x1e642f180c50502))) (q (q (w 0x3160e7877b1292 0x31206dc50f0921 0xa0c12d41cf9212 0x1e54418878c8bc7) (w 0x7540cc84b3095a 0x75604480850396 0x1e62301c1b70a95 0xa0c3cc4613882e)) (q (w 0x5943bb48f1839e 0x25260c3825e9213 0xbca4a8c27701c9 0x59413b80e50372) (w 0x96c15c826d059e 0x61c13b892b017a 0x6e63bd89490146 0x7540dc84230eed))))) (q (q (q (q (w 0x73c3cc88f1030e 0x1744306864f0d66 0x1212062c791018a 0x16620dcc5d30d52) (w 0x1e543ce81d58a02 0x123a179c5bb0b6a 0x9642c0460d8a1e 0x26c0d9826e91e3)) (q (w 0x12dc25580bb001e 0x1d1c0288713083a 0x23c6478857d00d2 0x1bf42ed86a50909) (w 0x1e4447882f31293 0x195a179c0d7018a 0x1c2417b85d98bb2 0x3c00884808caf))) (q (q (w 0x12941f280bb11e3 0x1e542dd85651282 0x1c4c17984dd09be 0x1e44045808900a2) (w 0x9ec2b942f381ae 0x1a9c2e886eb1283 0x1e640628955890a 0x16dc2c7495785e6)) (q (w 0x25760b282f692b3 0x258613d895f85aa 0xc8c3c388790f11 0x26c24783c3078a) (w 0x1e0c05d878d07b6 0x15841f284fd0a4e 0x25843ce85b712b2 0x174c358867b0ca2)))) (q (q (q (w 0x1bac37685db0ba2 0xb143bf89410dd2 0x255c26e84df0f2a 0x1c4c15c82f30f32) (w 0x1e44045808900a2 0x1642179c0d70146 0x13742c849578b6e 0xb542ce496185e6)) (q (w 0x25961b5844292c7 0x15c447cc8f90dd9 0x9ec4b4c16512cf 0x16ec4b6c79912d7) (w 0x1e4426f879512c2 0x2584062848492c3 0x23342cf496f9216 0x7d415a877f08de))) (q (q (w 0xf9405d800f013a 0x13ec280859502ca 0x25bc3cc85bb0f2a 0x15402980510e26) (w 0x1e7417980d700d2 0x1a9c24249718f22 0x25ce2b886eb0ba2 0x114a4aac9550f31)) (q (w 0x25242cc497587ca 0x184a4bbc5011293 0xdac221846b12de 0xf9405d8011013a) (w 0x15402887130b26 0xbcc4b8806b00ce 0x1444ba461381ae 0xbcc309859300aa)))))) (q (q (q (q (q (w 0x250c240461392e2 0xf9405d800f0022 0x16d42c8859309f6 0x15402980510e26) (w 0x20561e188149287 0x314309894312a9 0xbce4b082f301ae 0x2452309c90b0909)) (q (w 0x2456044808504ea 0xf6a0aec15d08e5 0xa342c049438786 0x174433d894292ab) (w 0x28c3c1856d0dd6 0x1e641798777016e 0x258420c878692c3 0x1ddc21182f30eee))) (q (q (w 0x16ec48f42f385e6 0x25be26f897692c3 0x248a4b8c3230691 0x176c2e986790d0e) (w 0x22c04286fd0e06 0x250c3c149238786 0x24842444975883a 0x175434186ab07ee)) (q (w 0x25d433c867f0bb6 0x1e44045808512c2 0x10743c183c3018a 0x24840ea87949243) (w 0x1e0c3c8879d1246 0x19fc4a14921883a 0x175624286ab0baa 0x1e0c0628791123e)))) (q (q (q (w 0x247e49085b5083a 0x12c43ca84df0ba9 0x1e4420e8783123e 0x5fc0cb45d5818a) (w 0x14c38984b704be 0xf6248fc57d05e6 0x13f42af49218786 0x158c27e85989247)) (q (w 0x1a942ed86fd0b76 0x25bc3ca8961090a 0x247c062808b0112 0x152a4bac79d0f22) (w 0x25843ca49778496 0xc24190496189be 0xc8c20e834912f3 0x158c3c684fd091e))) (q (q (w 0x15438985b910ba 0x25d40458089010a 0x121435285db0d62 0x1e44062891f12c2) (w 0x1484276856092f7 0x1a2a4bec08b0112 0x25fe1fc88bd917a 0x250a4c0c0a304b9)) (q (w 0x23ec374488f911e 0x20d61e188349307 0x2f43c389858146 0x35414080fa930f) (w 0x21c04280670e8e 0xcec49385729313 0x1ac3a3834f068e 0x31c3bb808b010a))))) (q (q (q (q (w 0xf6418889890022 0x1a0c2ed86790dd2 0x2f43c383c307f2 0x249c4618798924f) (w 0x28c4934987930e 0x20d63c380bd106a 0x20d43cc85b5130d 0x1e0c035806708d6)) (q (w 0x249e0b2846e906b 0x261e33d85d10d32 0x1a0c2ed869708dd 0x230a4c4c16507f2) (w 0x19c235898b8b6a 0x92c0e0498d80d6 0x231e46386ec931f 0x3d413a80a3111d))) (q (q (w 0x2144b5877701f2 0x26343cc8835010e 0x213a41ac7830f0e 0x213e3a3871308f2) (w 0x2f4051828101e5 0x1a0c33d83f91286 0x1ba437585db0ba2 0x15b41e18087010a)) (q (w 0x1e0c3c3856b084a 0xcec1908348911f 0x1ac3a380550e26 0xd224c6c08b010a) (w 0x26344c8c30d0612 0x26024c9c08b010a 0x250c17e89958572 0x17442eb867b0caa)))) (q (q (q (w 0x92c23786990d3e 0x5943bd879504ee 0x1ddc2be84b70962 0x1e0c3c384231326) (w 0x264e14185808baf 0x16d42eb8477123e 0x1b7a2ebc88f0f32 0x15a2447c6850df6)) (q (w 0x265e2ed86dd8dba 0x19c23585d71069 0x34405d45d780d6 0x20d60288713019a) (w 0x15ca4ccc0cd01f1 0x13b42a0499b923a 0x267e37786b4933b 0x249c3bb49a18e06))) (q (q (w 0x105c1a649a3851e 0x22c04283350956 0x15b24d3c78d134b 0x137424148c7918e) (w 0x214462834c9353 0x180c4b748c58116 0x12dc248877b09be 0x174c36786b5118a)) (q (w 0x166437e87030bb6 0x1c0c2cc46038a0e 0x123c462c6b50ba6 0x11f419083470646) (w 0x1e3428386030f22 0x1543898417134a 0x180e3ce808b010a 0x1e344b7c5070b31)))))))) (q (q (q (q (q (q (q (w 0x1dfa4d2c4770f3a 0x26943c849ab8562 0x1ba42ed86fd03aa 0x175c30187990ada) (w 0x105c2bf46038f3a 0x15b43cc85bb0962 0x269637e85db0dd2 0x2242dd84a50ac5)) (q (w 0x161c2af49ad8116 0x26be04580890ac6 0x13f4287878d094e 0x1e443ce89a50b32) (w 0x26c64128598934b 0x13f42b285bb0f32 0x13b40458089135e 0x176c167889e9367))) (q (q (w 0x15b40f986e90562 0x16ec26d8799030a 0x1a4029858b0aaa 0x1c6244fc9b309da) (w 0x5943bb89b38836 0x1ba42b6879908de 0x135c15b49b58d2e 0x168416782d50efe)) (q (w 0x13f44da85db0dfa 0x22404584ed0ac2 0x180c3ca89a5113e 0x1e742298435086e) (w 0x180e2eb805500a2 0x175c301845708a5 0x22ba2ebc05500a2 0x180e2db85d70826)))) (q (q (q (w 0x25ac44fc0b70eed 0x1a9c241831107de 0x13742b786eb0ba2 0x180c2eb82750f32) (w 0x26d60628612915f 0x26de3bb80b701f5 0x21c04288af12d6 0x13743018799136a)) (q (w 0x180e2eb85b712fa 0x1ac424783231021 0x1ddc2b686e90bb6 0x25ac3bb841512d6) (w 0x22bc2588798915f 0x158427e85270f1a 0x2242db86030aca 0x3e2301c5d70116))) (q (q (w 0x9ec3bb80cd082a 0x22be043808504ea 0x3d24dac4131315 0x25ac3bb49b9816e) (w 0x120c2a2846c9377 0x1ac4353869b091e 0x1bb42ed85d10ba6 0x1e342b786e90dd6)) (q (w 0xd341888323066a 0x22c0428411069e 0x1e542eb89b50f32 0xa144dd45d18c06) (w 0x176e27f848e8ba7 0x12e24dec3350971 0x26f442f80d1109e 0x1e6413a85d10ba6))))) (q (q (q (q (w 0x17462eb8603136a 0x10142e9c3e9068d 0x21c04280f901f6 0x26ec2eb84110116) (w 0x175c4da87990ba2 0x19c22384688ba3 0x1e32301c5d700d6 0x141c4dac79108ee)) (q (w 0x174430149bd83aa 0x180e457856e8ba3 0x26fe37e86ff0d9d 0x175c03580671265) (w 0x2f41fc45d18ba2 0x174e2e980f48baf 0x24ce008811512c9 0x174e05e83230ba5))) (q (q (w 0x1dea4e0c6a10d3d 0x26c248ac27d122a 0x233423749c38a1e 0x26261e58988938b) (w 0x249a4e3c2ef0ae9 0x1bb437789c98d36 0x27360b284749397 0x1b5c4e7c6b7091d)) (q (w 0x274e1fb868913a3 0x107c4dd841d0f31 0x14402a845313ab 0x21fe43f856c93af) (w 0x12122f9c5f300c9 0x73e3c884df039e 0x224e2b6889307b1 0xfda4ecc6d70da9)))) (q (q (q (w 0xa7c4d549db8646 0x10b42ce80fd059e 0x27c20446dd8dba 0xb543bf82b10232) (w 0x2776167806700a2 0x1bfc34787030db9 0x1bb437486fb0dde 0x1b762b683cb0dd6)) (q (w 0x26ae16782d51355 0x1bbc35a88db134d 0x101c191859d0e06 0x12ac2c249a793ba) (w 0x236a4f0c27513bf 0x27843c68507118a 0x9dc3bb49e18646 0xfa425b80fb0ef6))) (q (q (w 0x21c0428347069a 0x275c4f082750116 0x16d43ce85bb0f2a 0x26f64de859893c3) (w 0xbec2bc80fb1211 0xfa425b877b0496 0x21c0428347069a 0x3f44d589db0116)) (q (w 0x1a1c347864d085a 0x1bf437786fb0dfe 0xf2c4de87030e02 0x16ec3ca858b13ae) (w 0x27843c485b50f3a 0x15e44d387868af3 0x16d42dd879d0f2a 0x15e64eb85d10b16)))))) (q (q (q (q (q (w 0xd32484c4ab0afd 0x1dea4d3c77b096e 0x59412587770522 0x26ae13a82f705ea) (w 0x15a42cc88670dc1 0x15924f0c50710cf 0x1a403589af133a 0x194a4cec08b0112)) (q (w 0x15e446149e393b2 0x272c3bb457993ae 0x15e43cc856f0502 0x13b43c849e584ea) (w 0x22427e850f0ac2 0x3ea4f3c9b10116 0x272c3bb834707d2 0x1b5c35b848f0646))) (q (q (w 0x21c042856d0de2 0x15e43cc89d70116 0x279c3ce85ad09fa 0x1e643c685d113ca) (w 0x22bc45249e58af2 0x1b743c349dd93ba 0x162c2db879d13ba 0x1e644eb87890ba2)) (q (w 0x1ac236ec9e50af2 0xc6c19d486f90de 0x1d1c035834d069e 0x1a224eec08b010a) (w 0x149c2d646899086 0x2f44dc49e58b6e 0x2724341877707f2 0x1bb437486ef0dfe)))) (q (q (q (w 0x21c04283cb0ada 0x15e43cc878913ae 0x26e440d87869373 0x1b764eb85d10dba) (w 0x13fc3c880d11059 0x1bc436b86b7091e 0x22bc38987470ade 0x1e5420383230812)) (q (w 0x275c2bc87990dba 0x206c3c646dd8ba2 0x1b762e889d70dba 0x1a0c1fb85d307f1) (w 0x272c37487770dfe 0x1b743c383cb0ada 0x21c04285790f32 0x114c4eb87890116))) (q (q (w 0x1e422bcc05100aa 0x1e34416848f09fe 0x1c4c3a380d1066a 0x1adc20384090646) (w 0x17442b686f10dae 0x1b76167859a8ba7 0x213c457c8db0f19 0x103c068884e9373)) (q (w 0xbea4e4c5d1066a 0x59431a45478a8e 0x9cc3bb8275059e 0x123c0cc841904de) (w 0x1e341918403092a 0x34441681ce8807 0x1c4c3a38403081e 0x1bb437786510d36))))) (q (q (q (q (w 0x1a9c37886d70d6e 0x27242b686eb0df6 0x7d2201c5d10ba6 0x1e422e9c185105a) (w 0x14044da463588ee 0x136415b49b58a0e 0x4404f896489b3 0xb844a2890e9393)) (q (w 0x1b5c35b848f0646 0x1e3427e856d0de2 0x25f44f285b10b5a 0x19c03580550b6e) (w 0x100c3ca85790ba2 0x1c4c3a3882c8d6f 0x1e544d280d1121f 0x1ade3c386b70806))) (q (q (w 0x26bc36b84fd139d 0x1ddc4a0833f0de2 0x100c3ca878d0646 0x12744d749458832) (w 0x103c20489450932 0x100c3ca85d10d6e 0x1d1c2e944038f0e 0x174e03480530e26)) (q (w 0x259235bc4111035 0x1c1240dc82d061a 0xabc08b482d93a2 0x1ac02a85d31036) (w 0x19c02887130e8e 0x174e377860e80a3 0x162c028826704b9 0x3442038447106a)))) (q (q (q (w 0x1e1c2e885790812 0x105c20187991186 0x1463c384030f32 0x1a2c35087070b31) (w 0x183e37786a88807 0x264c2c5857b1301 0x15ee028891f0baa 0x1a1c1fb83230699)) (q (w 0x14042cc87030dde 0x16d42dd879d0f2a 0x111c3c1857f0786 0x1442bc808b010a) (w 0x12ac2bd87910bab 0x206e377867c8af7 0x1e722bdc4770af5 0x20d627e85070b5a))) (q (q (w 0x22c0428323068d 0x25161258550923f 0x17524b2c1990929 0x26722eac7910962) (w 0x26062dd857b0962 0x26044be897b0ba9 0x16d42d645d58b76 0x2f4079877692f7)) (q (w 0x11bc4d180a301b2 0x1a1c34b83db07f2 0x1bf437786ff0cfa 0xf0c04380850e06) (w 0x17543ca85070b32 0x15e422387830f3a 0x19f6028857b0f1a 0x160413b84b70ef5))))))) (q (q (q (q (q (q (w 0x1a1e0b289ab05ee 0x1a1a37ec4e90909 0xd243bb857d132a 0xf6c19183110846) (w 0x214328848f07b2 0x25f62da83c30116 0x20a6141882904b5 0x1a1c15c859109ba)) (q (w 0x11bc34f86a10caa 0x1aa4211877702ca 0x111c3c1897d0dde 0x15ec3c6883500a2) (w 0x16d42e885b1059e 0x17543ca85790cfa 0x92c249877a8d3f 0x1374242854b030e))) (q (q (w 0x1ddc34382b90b22 0x1b4435584938846 0x19fc37d86d70c9e 0x1e3441a869f0cf6) (w 0x17442d882cf0af6 0x17543ca867d0b6a 0x19fe0c3825a8c9f 0x1a9c367864d0925)) (q (w 0x1acc35886fb0dfe 0x17543ca88350c9e 0x16c4167857b0f1a 0x124e33e85b50ba2) (w 0x141c4e98979123d 0x1c4c02a898b0f3a 0x15e422387830786 0x15ec3c6849300a2)))) (q (q (q (w 0x18c2249c5d50f2a 0x1ba418886ff123e 0x15ee1e1856d1126 0x1e0a2e8c2e104e5) (w 0x17f4055457b8af6 0xee433a85d58df2 0x17f603d870f0a86 0x3cc2fe82850971)) (q (w 0x11bc05e808f02c6 0x21c04283f908da 0x1a6c19480d7091a 0x1e642b686ed0dde) (w 0xb3c2d945fd8146 0x19ec2fe83da8c9f 0xc4418b86fb0692 0x2142b688930dd6))) (q (q (w 0x10943c183c30116 0x124c1fa87990af6 0x1441918579088e 0x15ee2498799104e) (w 0x30c2fa86c90c0d 0x1bfc31845f580ca 0x1e642bd856d0dd2 0x111c3c183c30926)) (q (w 0x198a2bdc0510af2 0xe4c093832d0baa 0xfe4236846f011e 0x35c3a1870f07ee) (w 0x19ec34d868307b6 0xc5437d86ef0dfe 0x224c37586ed0dd2 0xf0c24987990ada))))) (q (q (q (q (w 0x1442bc84470f06 0xd1c34189da811f 0x1ba418884250dfe 0x2142b68893011e) (w 0x1e0c1e183f50116 0x1e642bc8051088e 0xfc2028c57b0926 0xfda047c023004e)) (q (w 0x22e22bcc569111e 0x120a2bdc023026e 0xdaa2eac48f116e 0x1bdc2f745fd860e) (w 0x18c63b780788bdf 0x19ee17484610b61 0x16ba33ec2c50b25 0x232a341c52f05c6))) (q (q (w 0x12cc4aa4687806e 0x1a7e36f85688967 0x97c12d81370175 0x15fe2dc857e8d4f) (w 0xfda354c15905d5 0x172355c4730726 0x1ad2358c451089e 0x20b42cd46b59162)) (q (w 0x4c4425805c8dbf 0x1bb621e843b0432 0x13ea413c4470b26 0x9ca416c05900ae) (w 0x6ac1354835835e 0x198637b8660911f 0x1f5a458c3b10699 0x115c2d948b78796)))) (q (q (q (w 0x7c60f882ae9197 0x208e1dc882300c9 0x16ca4bcc50f0b31 0x824157497d8a62) (w 0xf421180f89303 0x26560c082ae9317 0x1f6a4cec03d01e5 0x22c423949a389be)) (q (w 0x197634a865c9163 0x1922e1c5c30001 0x1b5c34e46478c8e 0xf2c1fb46d58daa) (w 0x13c34a85ea934b 0x26ae10681f48bd7 0xaba2f7c5ef00c9 0x13c402e49af83d6))) (q (q (w 0x54c15849cf89de 0x1aee37d86ba93a3 0x3ea269c4d30881 0x1b5c35f40fb807a) (w 0x275e46684728d7f 0x166a4f3c365075d 0x6540fa49e9937e 0x9c48c49eb8322)) (q (w 0x17f61bd85fc9233 0xc820cbc025032d 0xdc0d94321804e 0x59e04381668367) (w 0x352127c089049d 0x7ec10f40d5806a 0x5ae043816a843f 0x5a201fc033007d)))))) (q (q (q (q (q (w 0x2241284169810e 0x936044824c84a3 0xf0205dc0230175 0xe419d43c18116) (w 0x9e01389128677 0xee2055c01b0155 0x6401d43b98106 0xc6600f83188077)) (q (w 0xcaa196c0310659 0xbc0d1432b8062 0x68601781a08347 0x632061c02d0185) (w 0xe4429418d803a 0x244e148898a90a7 0x22e3c5c70001 0x172c00045c98b92))) (q (q (w 0x62e680008b97 0x13a2e6c5e9009d 0x17b402745e78bce 0x1962fb8064809f) (w 0x4b22f4c61d0259 0x18840a5412d8c3e 0x52e311814a8bdb 0x8b2103c63b040d)) (q (w 0x18fc12b422d8c7a 0x95e32082568bef 0x15a230ec6e30ad1 0x1b942b4461f8dc2) (w 0x81e36b82068ad3 0x1a4a310c6a10d15 0x1a8409646238d42 0x52e32c814a825b)))) (q (q (q (w 0x17b231dc6ff0d19 0x1bec32145ed8dfe 0x18fe37d868e8c7b 0x187a320c6fb0d3d) (w 0x1bdc31b461f8dde 0x189e37c86268c6f 0x1782321c6f90cd5 0x1b9c2e345e18dce)) (q (w 0x17de37385f68b8f 0x172232cc6c90cdd 0x1b242e645c98d92 0x172e34a85ca8b9b) (w 0x1802032c69500c9 0x192c30446018c96 0x18ae325862a8c13 0x13a000c64b0001))) (q (q (w 0xd400a404f8c96 0x1c60388014806b 0x52325c70b0029 0xcc00a40298052) (w 0xde01b80148067 0x5201cc0390029 0x1bc00a406d80da 0x19ae3a2801480df)) (q (w 0x52337c7470029 0x1d4c00a468b8ebe 0x1a3e3a780148d1b 0x52349c7630029) (w 0x1d9c00a46958e96 0x1a863b980148d3f 0x52364c76f0029 0x1d6c00a46d78eae))))) (q (q (q (q (w 0x563b580148dc3 0x1e2004c00900f1 0x3403c400b8016 0x1f4015803a801b) (w 0xfe010803e8077 0xa200bc0170c95 0x8401940298e1a 0xce388866a8043)) (q (w 0x1a2a03cc7130cdd 0x1c7c346464b8e56 0x19be38d868e8cd7 0x1a52345c72f0d25) (w 0x1ccc34f468d8e2e 0x1a4e39f86a08d1f 0x1b5a34ac73b0d91 0x1c9c370469f8e46))) (q (q (w 0x5639b80148d43 0x1b2623886d50aa1 0xbf236ac18b0909 0x65a36bc16504ee) (w 0x1b8612f825d042a 0x1102371c059022d 0x2e42fe86e5822e 0x96a373c3ed07d6)) (q (w 0x55c06a46ef82fe 0x119c03a84628def 0x94011825e88c7 0x96039846a8047) (w 0x45a233c3ad0a7e 0x13fc260453f82a6 0x201440487ff0df3 0x1bfe1d4833a8df7)))) (q (q (q (w 0x1c2e3d689450f3d 0x1c361db83b50bc9 0x1c461d083a90699 0xfe20f3c1e709b5) (w 0xc5c1ec47138796 0x1c6e38089628e2f 0x81a38fc4e50da9 0x246c261420789ca)) (q (w 0x192a391c63b0d72 0x1e2400680090016 0x1c9e14488e08c97 0x1cae041807f08e5) (w 0x30a397c41d1211 0x2022302c5c30c0a 0x41441547338496 0x91c0ee82068e6f))) (q (q (w 0x11ba103c18b0576 0x143c43340d981b2 0x1cee12185e4848f 0x114a39fc5d90e11) (w 0x270423647458276 0x1d2e125854e8e8f 0x196a3a7c24b0dad 0x5bc0d147538cc2)) (q (w 0x9b20d1c1c30382 0x92c17a41c1819a 0x1d6e2f7865a8eaf 0x20623afc3b108d9) (w 0x10223b1c19d0336 0x13fc4bb4767819a 0x1e2c3b085e48ed7 0x13ac02786c48edf))))))))) (q (q (q (q (q (q (q (q (w 0x1dce13c88a48d8b 0xf4c2e3478985aa 0xf1c1e4882e8f17 0x111c20e83ec90cf) (w 0x110404e853e91c3 0x238409b805d1096 0x163c10c808f104e 0x17f2047c4470b26)) (q (w 0x20842c84827874a 0x164c376858e9213 0x139c1db85488ddb 0x3400480369317) (w 0x27be0b1846e93db 0xfe24f8c3c30c3d 0x230423649f38786 0xf1c18983d893eb))) (q (q (w 0x24a418b83e08627 0x8a40dd49f78bde 0x2040e149f98446 0x106448649fb80fa) (w 0x1fb24fec0cd121b 0xc4c49449ff8786 0xc4e2f785f30b8e 0x28061e383c90b85)) (q (w 0x170a501c643102d 0xc5c18a8929014e 0x205c500899b07b2 0x24144764a058bde) (w 0x282620d8766940f 0x282e1e7809507f1 0x6c00c861101c1 0x6e28787fc8033)))) (q (q (q (w 0x19ba070c00b0d29 0x2540844a0d8016 0x1d040004095828a 0x5161ad8671009e) (w 0x1d063ec85070fb9 0x1102507c1ad04d5 0x3fc2164a1182a6 0x2846508843a9427)) (q (w 0xf0250ac4e90a95 0x18ec34b439f873e 0x28662c3843a942f 0xfda4efc42313bd) (w 0x20c3864a1b8786 0x28761e683f68e1b 0xfb250fc37b0881 0x10441f54a21888e))) (q (q (w 0xb4416988189447 0x289e0cd8490944b 0xbea514c4190ecd 0xfea515c27702ca) (w 0x153a516c031005a 0x1522517c0830102 0x23ac0ea454993b2 0x1a042b448eb925e)) (q (w 0x25fe1e1897e9463 0xfaa519c3c50859 0x3401a4a358622 0xc7c5114a378016) (w 0x117c29b85b29447 0x104e20984069473 0x28ee2f586290319 0x35251ec28304d5))))) (q (q (q (q (w 0xdc418c4a3f85d2 0x290e17082ae9483 0x9ac04d82df01a9 0x25da522c28310b6) (w 0x1b424dfc59f137e 0x8d44d54a479176 0x78a524c2b1056a 0xada0f1c22502ea)) (q (w 0xd2a112c2b10416 0x1acc2484a4b8646 0x293e182833a949b 0x294616582cd00b9) (w 0x294e19383291031 0x125252ac4b1069d 0x295e1fd86898d12 0xa3c52cc0b704b9))) (q (q (w 0x29760a6816694b7 0x20aa52fc3a50881 0x1612530c317062a 0x3043b14a63896e) (w 0x23fc2374a65892a 0xd2c1cf834e91ff 0x219c312818c873f 0x1944456894094cf)) (q (w 0xfc24a0c16505ee 0x57c2374a69888e 0x29b6095894294d7 0x29b417b81271285) (w 0xbec09482f4824f 0x29c613a81ca94df 0xd62539c9970dd1 0x17343224a758602)))) (q (q (q (w 0xb3c07e82b08c8b 0xfea53bc59d085a 0x14542f749839306 0x15c445582f694f3) (w 0x29f60fa82b494f7 0x29fe0f782e3056d 0x128a0f7c1ef056d 0xf141ed41a98352)) (q (w 0x2a0e16282609503 0xbd2542c2b912b9 0x6ca543c2270442 0xb842d94a898472) (w 0x2a36117824e9517 0x16ca547c1430b39 0xfea548c53308b6 0x16dc2d843fb8786))) (q (q (w 0x2f4167826c9527 0x237605e88dc952b 0x157a54bc3b10691 0x166a54cc3b10482) (w 0x23f44f94a9b8a1e 0x2a7e0698272953b 0x1a54140896b0d19 0x1400180230506)) (q (w 0x191c16d4003800e 0x1e0a780d4800b 0x20aa011c5b70b5d 0x2a860c586478312) (w 0x27e60ce89f90921 0x205c0dd82010b89 0x1b5432347638ec6 0x27e43b14647890a)))))) (q (q (q (q (q (w 0x16823b1caa10c8e 0xa340cb49f985b2 0x216a551c25d04c2 0x2a960018037006a) (w 0x9ec12e80b50d19 0x28ac3464aa784ea 0x19bc16782810496 0xd4445827304de)) (q (w 0x13b400a8003006e 0x2a9c2ba86f50bb2 0x1a5403c8821059a 0x462553c003154a) (w 0x8240f94aa98266 0x2ab609881169557 0x93a4a0c27b1281 0x29cc2b64aaf8422))) (q (q (w 0x2ac605c83ec94e7 0xfda2a4c5490de1 0xc2f848bd917a 0x208600188208be3) (w 0x213202ec00300b9 0xc419484d8006 0x22e600188b89067 0x1a9a48bc003122d)) (q (w 0xc4e746a78006 0x1ac600186b0939f 0xda01cc0030071 0xc03840378006) (w 0xd6001803480e3 0x1ba036c00300d9 0xc4f6406f8006 0x1bb600186ec93db)))) (q (q (q (w 0x28da484c0031211 0xc5284a378006 0x287617f8a1c8007 0x11b2528c2490bc9) (w 0x243464ab3876e 0x1a363bb800b001a 0x19661ad86590c35 0x46252fca5f0879)) (q (w 0x24ba55ac0b30172 0x122a55bc56f108a 0x164a245c01f003a 0x22e255cc821059a) (w 0x2aee2c9858f0592 0x11b40a3822b1045 0xc5c519859d13ea 0x224c31f88811382))) (q (q (w 0x1bac37486f31362 0x94c3204abd8ada 0x1e2e1e8878a957f 0x2b061c5813b00b9) (w 0x92c2b7887b0a95 0x2b0e311870690f7 0x2b16146828f007d 0x2992563c859091d)) (q (w 0xff428c83cd079e 0x216447d8ac707ee 0x2b1e10c805c94cb 0xb0e16082c300b9) (w 0x4dc5634ac984b6 0x2ea563c25f04b6 0x2a241364acb8022 0x137c2604acd84de))))) (q (q (q (q (w 0x2b4616282ae959f 0xfb2569c30d0675 0xc441ec4ad5816e 0x1e0c1e183f7123e) (w 0x2fc0b98a52923f 0x19041fb822b0182 0xf2c2ce87131362 0x1bac3a1807b0e1e)) (q (w 0x15b437488fb1102 0x10f4162880c95af 0x192c02980550b2a 0x120c24384dd15ae) (w 0x22ec034806700d6 0xfb451a856d0dd6 0x19c035846b123e 0x1bac443859707ea))) (q (q (w 0x20362b686e911f6 0x20343bb8ad5123d 0x1ba447d86eb110e 0x26da406c0510ada) (w 0x21c0428275122a 0x1e542868816922b 0x13740c4855f0b86 0x6ac3bd8483090e)) (q (w 0xb3c115814904e6 0x2f42cc859d09fa 0xfdc1fe83cf079a 0x1ba445d888111f6) (w 0xc8448a85710dd6 0xd3c19183050622 0x1ec3878055069a 0x1d0c0458089010a)))) (q (q (q (w 0x18d2182c80d0f1a 0x129c3ca878d03aa 0x15b437488810f1a 0x95a182c80d060a) (w 0x159c1ed42578b92 0x143608a8440879b 0xd1c24c8323115d 0x18d60458085069e)) (q (w 0x26f2406c3090641 0x18d631a88430e0a 0x18d4457c5b50f39 0x1541ea880d1186) (w 0x247e0b289c48c6b 0x203431a8a550f29 0x22c042805507aa 0x26de2dd88c28c6b))) (q (q (w 0x269a51ac0b3109d 0x27644dc89770646 0x7543818705133e 0x13fc26f808b010a) (w 0x23c445789b70f2a 0x22be3c688c30f22 0x269e23f80b300f1 0xfac18483ed115e)) (q (w 0x28d424986350f06 0x124c31a878307da 0x25d2457c4170c6b 0x15423b84fb127a) (w 0x150c31a849300a6 0x10744068348927b 0x1c0c4cf88db0646 0x15dc2da879d137a))))))) (q (q (q (q (q (q (w 0x18d4045808500aa 0x74a4bac93d0f1a 0x6643bd84b7051a 0x267c4ec88d912ee) (w 0x26d42cf87030e0a 0x24f43c68089010a 0xb143bf858f09ba 0x26d624989750b26)) (q (w 0x110404f84b71599 0x25ec14184650b02 0x11f455389b50f3a 0x13ec26784cb08fe) (w 0x1ac02a89750b1e 0x150c249806700a6 0xd22249c93d115e 0x243a265c98d061a))) (q (q (w 0x22be1f882f30166 0x25843ce84fd1291 0x1e44062885d135a 0x1e5431a8477094a) (w 0x12c4265490f8926 0x21402a880d082e 0x124c3ca86350116 0x124e31a841d121e)) (q (w 0xee2265c0b307e1 0x22bc1f546358cea 0x243e08a82b4915f 0x15b2457c051115d) (w 0x2adc3ca487390e6 0xc444ee885d122a 0xc143ce83f5115e 0x2176249879913aa)))) (q (q (q (w 0x1bac3ca88bb125d 0x22bc188856d094e 0x245642e84930f32 0x1e5425c8a71156d) (w 0x124c3cc8089010a 0x256426e8924927b 0x12040bf8183127a 0xc143ce885d122a)) (q (w 0xc44249879900a2 0x1e444ea88af0612 0x11a416286e6860b 0x120c26e859512b2) (w 0xc44028806700d6 0x227a373c9d5115e 0x20e4378856f04fa 0x24f425a877b0dce))) (q (q (w 0x213c03c817f0306 0xcf442f84070136 0xc2418884930f32 0x1444ea83ed115e) (w 0x1b9e18287870f22 0x1e7427e85b70ac5 0x22c044860d091e 0x210c378860290bb)) (q (w 0xcd43c6832310ba 0x27540458085069a 0x1752301c4930f32 0x180c3ca84ff09be) (w 0xd3419183350f1a 0x21418287870dce 0x275445783110116 0x27541f689a70f22))))) (q (q (q (q (w 0xc1602888af0612 0x1e0c2eac0a31285 0x71c0e4825f060a 0x123403481830366) (w 0x1e642b686eb110e 0xa2c21241c78926 0x2140e583050926 0x49c55040898112)) (q (w 0x1c3c16780890ef6 0xc5c3c3874300f6 0x61c1828783062a 0x11fc23e8079011a) (w 0x120c2428273018a 0x176437588871176 0x124c3cc856d0dea 0x72610082f48113))) (q (q (w 0x171a301c0ad01e5 0x1ec38785e7157e 0x15b437583c30e86 0x1dfc24987990f0e) (w 0x14426e8595058a 0xc143c18315062e 0x1ec12a864080f7 0x1bac44381270786)) (q (w 0x1dfc49d82f50402 0x15b437a85d9058a 0x1e6418287830f0e 0x13742ca82b90926) (w 0x71c490808900a2 0x1e1c2b686eb110e 0x124c3cc83050f06 0x9ec301877680f7)))) (q (q (q (w 0x1e540e7847d00f2 0x9b40c18a89096a 0x21403d827504de 0x1bac45d848d010e) (w 0x1ee24987990ada 0x1ea044c09f0879 0x2141a483470bae 0xf0c02a880d0116)) (q (w 0x1e1c2b686e911f6 0x124c3cc83050f06 0x1ee035848d15a6 0x25b20e3c0d1081d) (w 0x1ea301c7770926 0x682301c6030ece 0x12e42e181b50c5a 0x120403c84ed011a))) (q (q (w 0x8a424687430e1e 0x12140b78483062a 0x15b437588bb09ba 0x124c3cc83050f06) (w 0x192c4a38a808dcf 0x1e743bd84570316 0x1e4427d850f096a 0x1ac02a86e708fe)) (q (w 0x1ec034806700a6 0x120c18a8317110e 0x22ec26e848502de 0xc143c1856d0dd6) (w 0x164a033c4930f32 0x11fc27d82590aae 0x14e028805300aa 0x3d402980ad00f1)))))) (q (q (q (q (q (w 0x21c033877701f2 0x1ec202830d069e 0xc8c24a848f0c06 0x20340458085068e) (w 0x15b4378884300aa 0x14e2498799060a 0x21407c825901e9 0x24ec17b4067810e)) (q (w 0x1ddc15c827502ca 0x14c2ca806704de 0xc8c20284950332 0x1440458085068e) (w 0x180c03d8055101a 0x1bd42ec86f11086 0x124c3cc83050ada 0x97c04d86a680a3))) (q (q (w 0x1ec20c89ba80a7 0x146249879900a2 0x1e542ba8845039d 0xd243bd84a704fa) (w 0x35c21283351272 0x124c3cc808b010a 0x11dc02a8305101a 0x184a033c0510f1a)) (q (w 0x124c3cc806989be 0x1e3423b80c50f22 0x31c079406b80a2 0x213c043808504ea) (w 0x1e1a03cc0510f1a 0x1e6405e80c912fe 0x213c18287830926 0xfda03dc0510f1a)))) (q (q (q (w 0x1e1c1e184a712e2 0x20343c1808b010a 0x1ba447d8055060a 0x1ac3ca80790ae2) (w 0x11dc17980670eee 0x124c3cc80510f1a 0xbcc03c807b121a 0x1ddc028878d08ee)) (q (w 0x12641a3406780ce 0x20340458085069e 0x1443c68055060a 0x92c17e405180ce) (w 0x19e1b3843a80ab 0x1ae16b851b0b35 0x1e647d88811145 0x224a03dc0c107f1))) (q (q (w 0x91452840858786 0x22e0a483f8810f 0x2212062c41d114d 0x229a07ac4b7082e) (w 0x13b42c740f98836 0x14044f48976839f 0xbce54e870284fb 0x15ba182c4e91251)) (q (w 0x5ec0cb441b84f2 0x126616c859c8927 0x11d2301c28104d9 0x81417e464b86ee) (w 0xc5c44942018402 0x1c3e45d84828dcf 0x12123a1c1870c25 0x189c0c6477782de))))) (q (q (q (q (w 0x3c0bd86a68c4f 0x1dfe14688de8ef7 0x3ea2bfc4b10afd 0x3ee145841f016e) (w 0x9823c1c1a504d5 0x107c1f64787816e 0xafe32282be8f1b 0x65a322c2c50b29)) (q (w 0x27644a2479182fa 0x14c0078acc8f2b 0xa0413747998d4e 0x221c490479d819a) (w 0x21760af8936909f 0x1a1a44fc00b13d9 0x27c003468780a2 0x24006868a800f))) (q (q (w 0x2aaa345c0510016 0xc0452048a382fa 0x1dbe396876e915f 0x2a8246fc03114a5) (w 0x4bc02e4915803a 0x9e44b4492580a2 0x227e028889e926f 0xe0419049398476)) (q (w 0x14ea49ec34b069a 0x14d42d74947847a 0x117c29985ac9293 0x2526173894892c3) (w 0x5a409a803d01ed 0x69c13540f782ce 0xe741bc83c0826b 0x1440048a3682cf)))) (q (q (q (w 0x25a604f811686f3 0x110c21d8133022d 0x25d61be836a92db 0x10ac11583990d95) (w 0x220431d859d0b32 0x190438085a28d97 0x269e0af870c931b 0x10f24d6c52d0b59)) (q (w 0xcc420349b582a2 0x26e608682b4936f 0x25a24dac1591369 0x141c55e4969829e) (w 0x16ca4ddc9b1078a 0x4406a49bd8a72 0x2776068827293ab 0x27a60288ab90b1d))) (q (q (w 0x112c22680031211 0x8d40f949ed80a2 0x19aa51ac4db08fe 0x1440058009001a) (w 0x28561248a148cd7 0x144004800d154d 0x16844d08490946f 0xa0c04d86e09483)) (q (w 0x2742528c00f10b6 0x4cc4b449d182b2 0x110c43c843b14a7 0x2832538c3a714ab) (w 0xfa506c051001a 0x12ac1a483450846 0x85c1314a8180a2 0x14416142638432)))))))) (q (q (q (q (q (q (q (w 0x116c22e86308587 0x34070463180a2 0x85c13040e180a2 0x1440018591153b) (w 0x11ec23c86949543 0x2ae620a83ee9557 0x144224844500b9 0x2af627684da8893)) (q (w 0x128a4ccc2851331 0x24006800b0072 0x128a55fc051113e 0x54455443338666) (w 0x17c2554c2b5055e 0x14441045f180a2 0x176028805c9043 0x213201fc051007d))) (q (q (w 0x144429484d80a2 0x20ce028883290a7 0x245a45cc0511171 0x1442bd491780a2) (w 0x273e02889ce8af7 0x32358c0510d61 0x144004400d80a2 0x2e028800a8013)) (q (w 0x1bb2047c051011d 0x14448446ed80a2 0xe02880029213 0x2b2255dc0511575) (w 0x1445634ac980a2 0x2b160288ac4958f 0x1e32028c0511581 0x7a415740af815e)))) (q (q (q (w 0x46402e8151058e 0x72610281c88f1b 0x1f643dd80fb0f51 0x2aec2ab864481f7) (w 0x2b5e1a985e49583 0x2b6615a81510231 0x163c56dc4f70005 0x64412d4add8b26)) (q (w 0x2b861258a2a95bf 0x1672571c4df0fcd 0x231406d4ae5938a 0xb9c4de4ae78a1e) (w 0x163c227800295d3 0x10742bf4aeb8b22 0x245c56d8aea8aff 0x2bbe13d87aa95db))) (q (q (w 0x1724d7c2c7135d 0x10f421d810d06c2 0x2bce1e2899a95e3 0x22e257ac1ab04dd) (w 0x191457bc25d016a 0x163457b4af9858a 0xf0c4c1856c8b1b 0x29e628b8a789307)) (q (w 0x2bde26d818503e5 0x2bee29b853906f1 0x2bf60d882e704d5 0x2bfe05d8057032d) (w 0x11e401a46a78d4e 0x9fc09a4b0188f6 0x744107824e826b 0x24e42d941d183a6))))) (q (q (q (q (w 0x2b82127c37905ce 0xaf438648a99152 0x2400586a09607 0x9fc44746a1801a) (w 0x34c250840e960b 0x84c12644a188c2 0x1a4a2b1c5630aba 0x1ec2583c009001a)) (q (w 0x23fc1ed4b0992d6 0x2c2e117856091ff 0x179a586c0d11601 0xba454f4b0f8cca) (w 0x9cc4ee8b00953f 0x71c22f80089623 0x2bee0698afa9627 0xcca19bc3370071))) (q (q (w 0x33c13943338a6e 0x11845894b1585d2 0x6144d541c7838e 0xb9c174800c830b) (w 0x26de20889b69627 0x2c4258bc52f0045 0x82c0fa4b118362 0x82e0a982b713a2)) (q (w 0x2bb24e8c45f113d 0x2c0443c4b198b6e 0x274623089d09637 0x1d5a58ec9190691) (w 0x3fc39b4b1f84f2 0x2c864d382fa8e6f 0xb6a55cc0b71571 0x9544cb42db8c92)))) (q (q (q (w 0x297c2fe84408c93 0xb2c27c85909647 0x2c1e0058b06964b 0x674593c5130921) (w 0x21be43784909653 0x16524dcc2c31371 0x17643574b2b8556 0x1fa449787e68d5f)) (q (w 0x2cbe2de858e965b 0x752598cb2b14bd 0x2002441c56d1106 0x2cce40487fb15ce) (w 0x96a59ac73f15c1 0x15b43fe4b37851a 0x6e00d88029673 0x45c175845b087d))) (q (q (w 0x3c190891900b2 0x2cc403b80750026 0x1f1c1e187c49677 0x1f741e187e8967b) (w 0x2d061a183ec967f 0x297c5a1c117025e 0x2cec5988075001e 0x2cc6097811694bf)) (q (w 0x2cee03a807705d5 0x2d1617482e70015 0x10fa372c00f0dc9 0x1b945a3c15902a2) (w 0x2d262ec8ae08dcb 0xc8448c80590dc9 0xaac22046e58026 0xb740054b4b8b2a)))))) (q (q (q (q (q (w 0x246421d8159169b 0x2a372c6e514be 0x2c8a5a7c2e305ca 0x1cc372800f1686) (w 0x297c4da800b08fe 0x1740c9821a9687 0x4341178235063e 0x26d40058b230556)) (q (w 0x11fc5a18a5f0dca 0x1b96205846a8437 0x163a52fc09d1661 0x4c42ca4b318b52) (w 0x2d0e235840b12d2 0x2d46402892f1011 0xd0c03b833d1685 0x2464220843b1662))) (q (q (w 0x1b8c1904b3180e6 0x1104371c00d0012 0xbac48c881d1687 0x2cc65988919168e) (w 0x2d2a5a9c0090029 0x2d02598cb311232 0x2c8c0a88b4b94be 0xa2c12e4b319662)) (q (w 0x1f4455b87ce96ab 0xd0c5104b578f9a 0x17f4183807096b3 0x2cc45958b22860f) (w 0x6600c87149657 0x1f3a38ac87d1061 0x1432598c7cb0a0e 0x10ea5adc009074a)))) (q (q (q (w 0x2a6a183c83f060e 0x79c51a4b5d9342 0x24645a141e7847a 0x203402d8a349687) (w 0x79c5a1843b075a 0x215a5a3c919168e 0x2d1c184806f0686 0x10f210dc21b1656)) (q (w 0x16a417548579696 0x26d410d858f10ae 0x17210dcb2b168e 0xb1c16482ab143e) (w 0x98210dc21b0b2a 0x54408b42ab8586 0x1faa164c4430266 0x1bc42b687df1242))) (q (q (w 0x1a0635688390d02 0x1ab610d83871019 0x1d40a885fd0885 0x20e64788116901b) (w 0x86e10d84470d59 0x83e107821104c1 0x1b2108c23d1615 0x11fc03646ad8142)) (q (w 0x22a613d88a8943f 0x982585c27f04bd 0x2ea09dc1390276 0x2cae130825b0502) (w 0xb2600883670591 0x279a41dc83b0add 0x1ab24f3c45b0a66 0x56440646ad88fe))))) (q (q (q (q (w 0x200c4978806901b 0x2163408b2d010a 0x2143ee892f0fb5 0xb7453e40858d02) (w 0x1fec28788008d03 0x141c28087f894fb 0x126c11f4a7d94fa 0x16441c41f783ee)) (q (w 0x1d42fe48398882 0x9a42bc43b10ae 0xb543e64b47888e 0x2d7e0d882729697) (w 0x215e21d88571231 0x11045b0c8f10a7d 0x2d960a98a5e96c7 0x23c2510cb231442))) (q (q (w 0x110402c853f094e 0xd0c51083211232 0x16725b3cb4710ae 0x25a41394b699696) (w 0x2d0c26d84410466 0x2d942204b6b9232 0x11fc01a4b6d8876 0x287a5b7c40b01a2)) (q (w 0x14840114b718222 0x27c03b86e48047 0x11045088af70a7e 0x246402c805b0876) (w 0xa372cb470642 0x15543728b73863e 0x2d1c01181cf0b2a 0x2d9c19e83430436)))) (q (q (q (w 0x15560ca825a8047 0x7ca372c11100d9 0x119c23584db00ee 0x25a429f800f0816) (w 0x16402d84411422 0x7ce01383211232 0x14e4128847b03ed 0xc84371805b095e)) (q (w 0x17f42208b6d16b2 0x215c011821b08b6 0x8c59741f7968e 0x20e20fbc1f7168e) (w 0xd0c51083211232 0x7de5a3885703ee 0x14d45b5425188ee 0x10ec0f9845b1686))) (q (q (w 0x2d1c190891900b2 0x1b8e04d803488cf 0xcf42338b730b29 0x8c10d82510686) (w 0x1652011c1f7168e 0x17f41b081f78006 0x2d1c0118a1100ea 0x94613f825a8047)) (q (w 0x1f2a233c9ff0fc1 0x27c01a483985aa 0x27fe287883890af 0x284644f837904e1) (w 0x27fe2ce89ff1695 0x2ea510c5070b3d 0x2cbe130825b051e 0x97c5a1c17f0dc1))))))) (q (q (q (q (q (q (w 0x9c2c74b598506 0x2d9e01185b5011e 0x17f45b5c07514bd 0x2d825bacb6d1646) (w 0x2d9c21d844103e6 0x16419e8919004e 0x12ac25883430642 0x2db41f641f38046)) (q (w 0x9603b80248643 0x7ca19ec9f30fc9 0x1654001837b0642 0x8c5a3858f0aee) (w 0x200c20d87bc8047 0xc86322802283e7 0xd0e13080f104b5 0xaaa5b0c0270641))) (q (q (w 0x11244c0c2c31302 0x2d84190838707d2 0x1ef2011c0230436 0x226a02ac80100aa) (w 0x166210dc1d50a02 0xf0c123432194fa 0x10e621c84d8870f 0x86a26cc5b90d05)) (q (w 0xeb42b0468389be 0x27fc2cc489b8742 0x2d861d6853c93ff 0x8a5b3c1b31479) (w 0xb1c15940238612 0x2dde1618b2e8567 0x200a1a1c0030685 0xac25bcc7fd0c1a)))) (q (q (q (w 0x4ec59546818d02 0x2df61b1800c96f7 0x3825bfc36300e1 0xd7c02e40e18012) (w 0x2e0621e843b021a 0x2d325c1c44907e1 0x116c4d64b4d85be 0x2dfe5bf881c935b)) (q (w 0x166a5adcb5b107d 0x11f434a4b8594fa 0x2e0e05c8b82970f 0xcfe207833f0811) (w 0x203a5c4c0c70069 0x2fc46f4b8b883e 0x1afe35f8704971b 0x2e3e13c827b0f3d))) (q (q (w 0x36e3fd80db1001 0x2e46068832f0071 0x2dea5c9c65f0631 0x191441984470412) (w 0x227408a810d1172 0xb3c41c82c515a2 0x270c3dd87731073 0x1e4610487908ee7)) (q (w 0x227408681151656 0x241c16282cf15a2 0x1ba444089630f9a 0x26a40114b958ada) (w 0x19143e649a98622 0x111c576855712c6 0x2e540f986e91102 0xd841c641f38ee6))))) (q (q (q (q (w 0x2bb64198af08ee7 0x2bc6018802f0929 0x12425cac1eb00b9 0x120a5cbc19d0a36) (w 0x594325847506ea 0x1bcc4e086eb1176 0xabc0868b948c97 0xee25cac2c30562)) (q (w 0x6240e14b998ce6 0x7e4178803b140a 0x9e4419846f126e 0xe322eec5ef0bba) (w 0x7dc1b08a05877e 0x23b427682d90bba 0xddc24145dd8b3a 0x17bc33983b9062e))) (q (q (w 0x2a3e237846d151e 0xd841df844b0719 0x1cac2ee4b9b89da 0x22044e088e315e2) (w 0x22ec44388951086 0x1bc437486f30a36 0x9e420d888d0dd6 0x16741678b948bbb)) (q (w 0x1e2437487c51102 0x17765cd85dd0836 0x17725cec39308d9 0x2a3a2eec4ed0046) (w 0x1d342cc88ed0a36 0x245064a8f8ef2 0x22044e08a8e941b 0x1bac37486f31176)))) (q (q (q (w 0x150c2ee87b50ada 0x20e42ce45dd83e6 0x17742b686e91102 0x1fc04082fa8bbb) (w 0xc7c222838c9073 0x11162778361077e 0x2e543c4896b0f41 0x1ba4440859d059e)) (q (w 0x1e7a277cb8b0ada 0x13be277896b1716 0x13ba0e1c03b0385 0x7cc2ee84450046) (w 0x2e0c05c8b40888b 0x111427889cf0892 0x1a520f9c1f30bba 0x57c2384445921e))) (q (q (w 0x13c640b83b909df 0x1eba2eec3b908d9 0xee40ae4789924e 0xca4247415d902e) (w 0x19dc0ae45198a32 0x11120aec04f0b8a 0x20cc0f5847f08fa 0x8c5cd800303ee)) (q (w 0x2b45c3444583e6 0x11fc3c4828104ba 0x258c38380031382 0x8c5cd84450fa2) (w 0x19d4278444583e6 0x11b42e2839309e3 0x20cc0fc867593de 0x1e5c3b687390c8a)))))) (q (q (q (q (q (w 0x2de43ef894f0a86 0x1c1c307899f1382 0x2b9c2cc819d0e06 0x1114401850f0f82) (w 0x19124e7c1f30ffa 0x2aa4e7c9cf088e 0xc5419283dd02ba 0x17fc12382550b8e)) (q (w 0x24a42e685e710ce 0x1ce42a1820713de 0x206c38287970eda 0x166438389c10e06) (w 0x1f7c4a787df0a1e 0x2b9c0cd819d0fa2 0x267c5bc860f0f82 0x1ff428785990e06))) (q (q (w 0x9dc4af43259006 0xfac15c841f0f5e 0x176419284470b2a 0x273c3e885990e12) (w 0x8c22288030a1e 0x7ce0f987c10ffa 0x13dc41980030b25 0x7ce0f9855709f2)) (q (w 0x982192c9b900b9 0xb042aa4445830e 0x273e41289629373 0xad2547c1650155) (w 0x163a5a0c2c703d6 0x7dc1b0838d0ab6 0x224a2adc4ed0046 0x12d40f94b79862a)))) (q (q (q (w 0x2e1e00780ba83e7 0x15ec0988b2307e1 0x245c0e7858f1172 0x8d41584b9b888e) (w 0x11fc4878692973f 0x184a5d0c1eb08fa 0x11fc3494445888a 0x20ca349c83f00ce)) (q (w 0xafa349c6931742 0x2e8639e879b13de 0x19d62888675091d 0x2602278c5c509e1) (w 0x4b417b80a3059e 0x2ca433a84f102c6 0x150c25a87c304f2 0x7e43b8873d0f36))) (q (q (w 0x1bcc4e086f11086 0x3f42b686f50bb2 0x270445d894f1742 0x202c2b686eb0de6) (w 0x1ffc14987e103f2 0xa043d8412d83e6 0x2b2413a82f702ca 0xac415a82cf0412)) (q (w 0x7e41498ba1025a 0x1bd42ec86f31382 0x15b437588bb129e 0x20cc0f987e11016) (w 0x7cc40284470896 0x155e2ab8594825b 0x7cc349812d1581 0x24540468b7a8d27))))) (q (q (q (q (w 0x1c3c2428315030e 0x22ec2f586c309d6 0x17ae169882289d7 0x1702275c9ef09d5) (w 0x21cc1f087b1030e 0x1f0c27583170c96 0x1cf43cd8543096a 0x270437588870ee2)) (q (w 0x7e43f0856d0de6 0x17ac17b44eb9016 0x13c40b182bd08ea 0x1f0c13c8b290cea) (w 0x1cf43cd8543096a 0x270437888430ee2 0x15b437a85d90de6 0x22ec275894f09e3))) (q (q (w 0x1f840fc856d0dd6 0x1ffc40584471066 0x164a275c1f30fa6 0x1a4c27585578aae) (w 0xa2f5c2c50b83 0xb4c40b46758896 0x1f0c10384f08d27 0x13c62b686f1096a)) (q (w 0x156c40287d31016 0x1ffc2f5867506de 0x17062e0800303e6 0x20ba2f5c17f032d) (w 0x24a4324c8670c92 0x208e20f8ad48d87 0x4b25bdc3c90155 0x2b0441984371682)))) (q (q (w 0x13aa096c5c1058a 0x253c27844eb8cea 0x1f4c275855b100a 0x1bac45d87e1025a) (w 0x202c3e182790ade 0xc62096c1f30ffe 0x249c3d844eb8eb6 0x4b422383eb083e)) (w 0x1bcc45d89c11352 0x1f0c13c856f0dd6 0x4b625a81f31016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,1671357),(2,311984466277949301900057903110),(3,117658147291287),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(12,153941828894725),(13,9150639029325103300719),(16,106663500726409),(17,129758010237125),(18,139652943757487),(19,121510263562434),(20,106663500726279),(25,106663500726289),(26,106663500767378),(27,106663836401810),(28,109414427410578),(29,17716936713),(31,11275534473),(39,15089778950057228369924),(40,130306960498860),(41,954864287079399575),(42,792354169325653143197533536288),(46,13691617436),(50,14942214005766452543494),(51,1058467972988494019),(52,66528037658660),(53,210015244574767),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,1860056470931521615),(61,1540278906819698713),(66,9150666053127730004036),(67,2292105426830165765949484571869188),(68,999920078253383827),(69,1540278906819960863),(71,1153058408503091386),(74,1270064574820999191),(85,1243008891927830546),(87,120960574496915),(93,954848893111279762),(97,1252017190694215698),(98,16711852201),(106,963857191877664914),(108,193515724398613),(109,108207716346633456886612006),(112,1117005968963780728),(122,16711868585),(123,7969822195093500838038),(124,136903627448473),(125,8486222905927503511576),(147,102770500975310554949681181),(150,9372063014658829500635),(154,12752117929),(157,14832402589),(162,17613853160288775911932482322849480708),(165,15975159608603635302422),(174,479136183398838475253724136593700318920708),(176,23622557721),(179,16107839691),(180,10805821592),(181,10805805208),(194,130307832791211),(198,1315075283132653602),(203,94569275629730),(208,1324083581899038754),(209,732949363068074816991870132232),(212,8781695141206178521257),(217,1035923583082487970),(220,28253716516),(222,188421),(224,118210252177561),(225,89470250784581447735083032),(227,1148536115768443027),(228,1441211808303480877),(231,140753663516892),(232,72544109294885952004866184),(234,210015244656747),(241,1342104577746755623),(243,8707921659766834151599),(247,1058450378587496602),(248,1058450378654703779),(251,15839494348),(256,1441211807900737568),(259,1914088669464338473),(261,70730388551099426396192927),(263,11879686292),(264,9445818463005819003055),(269,572019282331656240),(271,1342104578082299938),(274,104466155413658),(278,126941269622481847776002086),(291,572015983461023794),(294,97318457409704),(295,9408839389970053709975),(296,12617851044),(299,19949416075656205592215556),(305,130304477339796),(318,4685981960860928032809),(341,112162736734356),(345,855786745283059866),(351,22971841336687916407193604),(353,13691756731),(356,71032583252144118314819770),(365,14905536699748875354142),(377,210562315886614),(386,117269973957713831009583108),(387,70730351792736861527957666),(393,3791242392715865111832347824879312316426928132),(396,1459212463857246274),(398,990910679573176515),(400,1720507014756221055),(402,986400481130938538),(405,1468220762757849154),(406,1468229558850871362),(409,1148545463832141990),(411,1040449724778561682),(413,1035945575865442498),(414,12618608891986218491926),(415,128108004565142),(417,119310703165593),(441,896368328881499156793367478314),(444,113261375897751),(451,4685954936513042751538),(463,8855482109255082344584),(476,1513271052884099148),(480,131955422773452),(486,186922681393172),(509,1540278907021344790),(513,23019380846),(521,1121518367436087494),(525,25233924137),(540,8670974137770540777659),(546,103364026114156),(548,121510733455532),(561,139652943790294),(563,1144031967324389459),(581,23891640325),(585,94569275646117),(588,25636626463),(592,9408915964910835654815),(601,140754200436905),(613,120960574849171),(617,8744815157811736830106),(620,1148554810351902895),(629,1703915548325005355557445796233222),(631,23622975519),(646,990912328102273171),(652,1612358492499927119),(671,1004404981955256466),(675,96718235033275085355417632),(676,1697919189308506192),(682,103366442459305),(683,132506789314748),(689,77380144857964063808143528),(692,28723265586),(700,47834259308594),(701,132507057496213),(703,140204444623061),(710,1085497817156747417),(719,210015244632123),(735,11007107220),(737,14499438098204019703812),(738,14499483139698522718212),(739,14647012050793696116740),(740,14794586003383372529668),(741,14942159955973048942596),(742,14794631044877875544068),(743,15089787958356128956422),(744,140200283259030),(745,3449113),(746,186926976655445),(747,188026622500946),(748,3547457),(749,1612350796187099206),(750,1585451794304712780),(752,3252489),(753,16711647396),(754,1582216129875072045039775274549252),(755,14610163604140780027908),(756,15495535255487798001684),(757,11544101029),(758,15237289845655253237782),(759,14351918195407746891782),(760,130307900022971),(761,14610172612439680614406),(762,193132549882357634578994298886),(763,1787960941326123026),(764,122060220833942),(766,128656686538949),(768,3350805),(769,12751937686),(770,163418362162049664093891117060),(772,3350807),(774,1612358492768493638),(775,3449189),(776,1677910021),(777,8121057316),(778,3186971),(779,3219739),(782,28454830130),(783,28253503538),(784,3514711),(785,3514715),(787,1769938845497073698),(789,3350821),(791,3252519),(792,9408956492909703970936),(793,3449129),(794,1765472632016846924),(795,3186987),(797,3383643),(798,3416379),(799,3416411),(800,27985068082),(801,3219787),(802,15839494331),(803,59152836500852785484785768382091804676),(804,1022656043621925392297821782020),(805,25300672537),(807,140203706269759),(811,1724912746170351648),(812,10441334570166161858626),(814,3318085),(816,3187015),(818,3252551),(820,3187019),(821,927843789497942074),(823,873790697559441448),(829,140754602877087),(830,17181671611),(831,12617973797),(832,8633923006041897058458),(833,69826572542000),(835,113262516822174),(836,188573156950054),(837,1035941175671111782),(838,927837191354384408),(839,1053948976305422442),(841,118477608298068373015756806),(842,1116999371088609400),(847,954869784503271508),(848,963883581633183830),(851,64079857598088279416283282),(852,1144036913717919918),(853,12988048106798344429600),(854,8670843500392709537940),(855,2924865),(856,14832804012),(858,197370860912702),(859,127008492937429),(860,3383659),(861,3416427),(863,3137899),(865,562160594742472112168636382775622680756228),(866,277331515939561721611654660100),(868,508966136889868320),(869,68623971425746554798493513723249033222),(874,195720317870121),(875,1441184869328953369),(878,210019539738734),(879,572017632728367166),(880,101166345371796),(881,106663500767381),(882,986394981894971547),(883,66526158405709),(886,140752388325595),(887,12617973923),(891,1004420374849577106),(892,13355951675504417628234),(893,896345364087651972125243048010),(894,195720653414436),(895,1035950524204638402),(901,111230030598389572188110872),(902,279798931323641768027426439172),(903,27985281092),(904,1044957723593662600),(905,188022595969046),(906,1697919189107138598),(907,186922681647181),(908,140754200232089),(909,27918327867),(911,195720250761257),(913,68623626614880074231399253414498058244),(915,17181909145),(917,2883601),(919,140754200355029),(921,1144046255203557417),(923,15121510078609214046209153087049875460),(925,12961514543364230834515504117107965956),(927,3137857),(928,8855473099851636269140),(929,11073953900),(930,995415378645057725),(931,3514448),(933,1657386792661942313),(935,1441214007192395801),(937,2679109),(939,11806425148020893351977),(943,2883793),(945,2194800032385321308686015562851482927395126465505192361988),(947,122060287959193),(949,13577312604388932247593),(951,569483248557709473859642834972),(953,71335294317890093301997764),(955,195720317820963),(957,954864287280816280),(959,17181909161),(961,104465954054307),(963,117110606168217),(964,193530690732152),(965,14647124667723489001476),(966,65893984282842114504745106),(968,11476992165),(970,1914091971287842857),(972,8486457138193741676696),(974,14429765785),(1030,1053962722549948575),(1031,118761551593625),(1032,118761685827737),(1033,196825936879654),(1034,544983389372350514),(1035,14462598659850004201478),(1036,1582191371073917402547305542893572),(1037,3449173),(1038,1148538865957069002),(1039,1148547112361484495),(1040,15906726044),(1041,14765695129),(1042,3137657),(1043,128657827389637),(1044,195729781391468),(1045,1541626551262151142884897198227460),(1046,131957302050973),(1047,14351864145614343290884),(1048,1612350796187099174),(1049,14832853164),(1050,127006345027734),(1051,229253879316500),(1052,175926021652497),(1053,66527701794872),(1054,8781650092566125297735),(1055,999920078253678739),(1056,186926976639058),(1057,3481959),(1058,3088741),(1059,140203907727582),(1060,140203907596495),(1061,17181548747),(1062,130305752391836),(1063,229254013558852),(1064,1630365194897940522),(1065,1148549312122773662),(1066,1121518367436087446),(1067,106663500800151),(1068,3383655),(1069,16711467158),(1070,193141617416390632146481496068),(1071,118211795796118),(1072,186923084324869),(1073,1540287703248683087),(1074,1540287703517159503),(1075,14351949740946371952644),(1076,3137879),(1077,127008023158934),(1078,1148550411634393254),(1079,544996034964029478),(1080,3088681),(1081,8120729636),(1082,66525017341988),(1083,8120631301),(1084,1148538315932745878),(1085,4464621033075992100905),(1086,3088743),(1087,66527836299334),(1088,3383679),(1089,69827109462123),(1090,136904768684201),(1091,3416405),(1092,2924885),(1093,11342758038),(1094,69827109437496),(1095,127006345199785),(1096,1153061708514517182),(1097,66526158405700),(1098,3481897),(1099,16711663766),(1100,186922815889413),(1101,9445818463006825767088),(1102,12752216218),(1103,113261375971486),(1104,27717001278),(1105,102266259726501),(1106,69827109044280),(1107,16711876777),(1108,544997681479884825),(1109,3088705),(1110,3449209),(1111,178126521458757),(1112,12987552781765618761760),(1113,136903627808937),(1114,3514649),(1115,981901272838471763),(1116,16175177884),(1117,3416421),(1118,544983389171138616),(1119,18858582072),(1120,210015244394575),(1121,17181909208),(1122,24093122670),(1123,2891897),(1124,17181909207),(1125,1148548761561784510),(1126,3137889),(1127,23690469486),(1128,15503532182),(1129,1153061707843354831),(1130,140200350539930),(1131,16712007833),(1132,1612358493171146790),(1133,1612358493171146822),(1134,12348350487),(1135,2089303612203088261587729672962052),(1136,136903896244372),(1137,2916357),(1138,101166412488854),(1139,1144019321196175518),(1140,1144036913717919911),(1141,69826572542020),(1142,210015244574799),(1143,986392784549527699),(1144,15705358483),(1145,16712007896),(1146,544982288719872020),(1147,3440672),(1148,3088416),(1149,3383639),(1150,3449175),(1151,46734747369492),(1152,186931338715141),(1153,190221619224602),(1154,210562315862086),(1155,8523817022),(1156,140753260478620),(1157,2924665),(1158,127008022667414),(1159,986391685037899923),(1160,77380144830941916288123055),(1161,1121489226686472342),(1162,188186834760201105790816354310),(1163,140753663336636),(1164,14228742341),(1165,7017978669537972966061498037223428),(1166,207263646760980),(1167,3137561),(1168,186922815889476),(1169,8892393620597372223599),(1170,112161730027669),(1171,2883609),(1172,14315015698961427202052),(1173,1261038683667218452),(1174,196828621758567),(1175,195720653922372),(1176,1441182670104338464),(1177,70730351788226115544768659),(1178,1441185969377484837),(1179,8120508441),(1180,131405465313438),(1181,11141300287),(1182,8560262144282265665672),(1183,12349374525),(1184,66524614721561),(1185,186922815889428),(1186,1657386792527724585),(1187,8855513644349823500479),(1188,140754603040943),(1189,117571246064808974679588868),(1190,12349374485),(1191,195720251088973),(1192,10330361346455935025160),(1193,136905372786872),(1194,140754200363177),(1195,140203907711164),(1196,140203907711196),(1197,120960574455877),(1198,1441185969646010393),(1199,11806488197316097802265),(1200,1153061708111732943),(1201,25636626491),(1202,196823789396038),(1203,8120631328),(1204,102265051635863),(1205,991257),(1206,8191340768108593004690),(1207,210015244656743),(1208,1044949475913695303),(1209,66527701696548),(1210,1053963822665654466),(1211,1657386792662171689),(1212,210015244607591),(1213,140204444598494),(1214,1148547113099706558),(1215,544983389372350486),(1216,918838790138994836),(1217,544983389372465174),(1218,81919455436822),(1219,2793497),(1220,50033617739798),(1221,202317723713613),(1222,572017631319015474),(1223,10920981429183024775176),(1224,127557309063304),(1225,17181909224),(1226,855787295844130979),(1227,27716632626),(1228,7969961806681882173576),(1229,544982289659396116),(1230,6789163015433339715732),(1231,3449191),(1232,3137895),(1233,1053958868621434964),(1234,188022595969094),(1235,279798931323641769676693880836),(1237,1067481766225600674),(1238,1153061708514418895),(1239,129205368479917),(1240,8523817070),(1241,140754200223897),(1242,120960977461407),(1243,122060220833999),(1244,102816686645417),(1245,38387859348751109111021574),(1246,1148544913472209071),(1247,4685981961960506744873),(1248,3514721),(1249,69827109412967),(1250,3137568),(1251,206716306710561),(1252,70730351788226115544473747),(1253,3088409),(1254,23622975513),(1255,8523817019),(1256,1148540514955804839),(1257,495452589698728006),(1258,963877533245440151),(1259,25703350304),(1260,3481969),(1261,188029843726418),(1262,118210252030099),(1263,136904701313177),(1264,572019281995907122),(1265,3023169),(1266,140203907670238),(1267,9408897943914786971846),(1268,17181794524),(1269,1053937981793312933),(1270,140753260749019),(1271,2883613),(1272,231453036814386),(1273,188022327517206),(1274,210030344265807),(1275,462798143642073377909074563627525817286660),(1276,210015244632095),(1277,1333096278779002897),(1278,15503909017),(1279,1720503715952541823),(1280,14499523693536048365572),(1281,12212095882857438904326),(1282,8892393614000101343428),(1283,4685936913318104653894),(1284,136904097587353),(1285,188022327042067),(1286,927837192025522216),(1287,104465954103459),(1288,927845989192417438),(1289,1558295504352665629),(1290,202317723713581),(1291,2892123),(1292,1157555411262070986),(1293,188022327517254),(1294,188022327386179),(1295,129205636685970),(1296,1720444884228038715),(1297,120960709206221),(1298,1582191376212774491127563522457604),(1299,1612349146650714147),(1300,14899929241),(1301,1441185968840581145),(1302,188022327492615),(1303,202317723713553),(1304,22884794418),(1305,190221619208218),(1306,71939794188730202729169068),(1307,8744815150112135463070),(1308,1148544913002586302),(1309,188180185631299740482142339076),(1310,16711663782),(1311,9408803352925690847378),(1312,572017632728301606),(1313,140200350539946),(1314,9187442421843092504725),(1315,3023205),(1316,8744810636617775857818),(1317,1044953873960206407),(1318,228705801396262),(1319,1035945575865442501),(1320,136900473307283),(1321,121508518387863),(1322,77077212341207866380173498),(1323,3800421137436423536662),(1324,117110606332057),(1325,136903493386393),(1326,14966595740),(1327,102265185853589),(1328,1724175665335251888982071854546948),(1329,136903694680233),(1330,68623971403457890512896667250684116996),(1331,210474893512765293103008497668),(1332,120410819035284),(1333,2883615),(1334,1531271707766530077),(1335,1441185969377509405),(1336,631421661544606689548570247354),(1337,8120844338),(1338,12175256455500821782597),(1339,115465181766875636000579666),(1340,117572721930475793989894150),(1341,544969643799281696),(1342,1080992568865448047),(1343,1148547110146531482),(1344,9187518994583777738920),(1345,12550701204),(1346,1441255788768591897),(1347,1441184869865873447),(1348,1035932928931324066),(1349,140203706269883),(1350,131954214576300),(1351,1243011640975335442),(1352,1148547112294277310),(1353,140203907596478),(1354,12348547095),(1355,1044943978355556433),(1356,8892402629997260054577),(1357,1720444883825385534),(1358,130304745775252),(1359,140202162307231),(1360,140751179980948),(1361,1121499672852316308),(1362,136902218104978),(1363,1067482317323518098),(1364,8154442768665032343698),(1365,136354945187960),(1366,851282594758877330),(1367,131954080358574),(1368,120960776315037),(1369,23623245901),(1370,981901827359596693),(1371,544997684500004920),(1372,118211795779737),(1373,140753663393979),(1374,1085498367852232874),(1375,8781695141206715383966),(1377,3137883),(1378,16711622793),(1379,130305819607204),(1380,112162736898212),(1381,954870333856481429),(1382,1035929080640585878),(1383,1630365194897940554),(1384,12752216234),(1385,126458200178887),(1386,120960776315033),(1387,145655974592827369775372087065332959723524),(1388,65893504672012992762839186),(1389,16175177917),(1390,17181843676),(1391,103366442426531),(1392,1441214007326613529),(1393,1053959968133062742),(1394,8523333664),(1395,69826169856038),(1396,140203236507823),(1397,17181802709),(1398,1058467972921122988),(1399,1053925883809447993),(1400,24025817095),(1401,544985588395606036),(1402,127005942423702),(1403,71939794188730202393526444),(1404,1085488469026209945),(1405,1148549312122904727),(1406,140203236196527),(1407,64079267288767121828520082),(1408,15503384722),(1409,2292112849937298661624139822972932),(1410,15503704233),(1411,1144027566728003710),(1412,139648178307193),(1413,11342741652),(1414,15503909015),(1415,12064512921968861904900),(1416,127008022970543),(1417,140201558565055),(1418,140198873915539),(1419,140203907334319),(1420,17114734805),(1421,9408879929516747178130),(1422,8560244127685068505224),(1423,11806461204855593074729),(1424,435580206647270394557213524506863172894724),(1425,1053963273782206618),(1426,17181843629),(1427,1612347497383321638),(1428,1612347497383321641),(1429,954866486102687890),(1430,13135162773048992120900),(1431,9187433415193459392658),(1432,8855473085557985108026),(1433,9372026982013317546022),(1434,1724940783850954777),(1435,136901815509156),(1436,206724830904422),(1437,139651869827258),(1438,963886880972759098),(1439,1080981572541087827),(1441,101166345396372),(1442,140201558532259),(1443,121510733324482),(1444,1950120765219479577),(1445,1053944575909773375),(1446,113262516986019),(1447,1148531167496462499),(1448,13135225826743652696132),(1449,72543150109230114912059504),(1450,103365435662484),(1451,74962256307206961366515768),(1452,16711483540),(1453,8117553783566612283539),(1454,1616862092395864126),(1455,127006345126038),(1456,9372026984762365960366),(1457,579425459848424579032898027676),(1458,122608030015637),(1459,9187514481086934876322),(1460,1720503712999268458),(1461,113811936993429),(1462,990912328102264981),(1463,1058464674117894338),(1464,1058466321975730331),(1465,14295802045),(1466,8634067138823836876949),(1467,75263454609335058303254674),(1468,66526158405699),(1469,10182985580287610781717),(1470,986399931912011934),(1471,9408830389920308936850),(1472,8191345281054673428652),(1473,986405429537243293),(1474,14094393464882962882622),(1475,954852741670437013),(1476,106663500783767),(1477,14295793817),(1478,17115575191167699038926685329665687556),(1479,92369178271801),(1480,118210855977111),(1481,1837514832556367938),(1482,1058466322647072955),(1483,1612358492499599401),(1484,1747458233507364940),(1485,140753663385813),(1486,23622967367),(1487,846779546028302490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2102980,get4 s2102980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2102980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11220f9c9b90891 0x65402e426384c6 0x13c64f689e88893 0x70422a84590d0d) (w 0x9422adc7670f3a 0x20cc00185c1832a 0x212c5b146758896 0x164c41682c50006)) (q (w 0x13c433a86ed0b1e 0x4b609685bd0972 0xc9608684d30649 0x2b3a269c5bd0b25) (w 0xb0c2c846ed8d76 0x7ac487475b8896 0x11342f885929353 0x195c54d49ed9042))) (q (q (w 0xdfc5b683f08caf 0x163c16280030712 0x152a560c4470b26 0x276428584910442) (w 0x32401a42219086 0x2d0602b8b828193 0xfc25b1c5210b59 0x11fc0374b8394be)) (q (w 0x2e8e4b587aa9743 0x16ba5d2c5b70259 0x2ea62978ba785ce 0x155a5d5cb251065) (w 0x2e945d5895915b6 0x94c3614557825a 0xb9c4d680e0974b 0x16dc5b14bab85d2)))) (q (q (q (w 0x2af421a81ce96c7 0xd7421d41cf846a 0x10d65c1843c846b 0x16ca5c1c1510b65) (w 0xdf421e4bad8a76 0x272604f89c90886 0x110a538c3ab14e1 0x1cc29d4b7196e2)) (q (w 0xa0406a4baf80ea 0x20043a587bc9763 0x20cc2c585c09767 0x2e9618a8ba4976b) (w 0xba434383791115 0x2ed42d9881f05ce 0x13c25dbc12d09e2 0x13340fb4bb9976a))) (q (q (w 0x2edc5dc843b06c2 0x2ede1b0843a899b 0x13362ab84cd0971 0x441b181170885) (w 0xba42d9436380ea 0x2eee17385b29773 0x45c5dec82d0b29 0x2efe5dc88f1155a)) (q (w 0x12e25e0c2cb0b81 0x1fa233ac5570cea 0x1eb25e1c7e509fe 0x2efc21e4bc59282) (w 0x155c266812d0cea 0x2f1e03487ce977f 0xe9c4a381350a75 0x2efc25c86750876))))) (q (q (q (q (w 0x10d2266c557099a 0x5943d54557888e 0x1f3c4bb87b28ceb 0x27c64f887ea977f) (w 0x1b3a315c62b0319 0x2f2e2a58bc98d72 0x1b9603386e50879 0x294e21d8a530885)) (q (w 0x16b42d88a71128d 0x1f6c28787e094e3 0x1fb428787e6979b 0x2f465048798979f) (w 0x2d64566847d0dc5 0x25325e9c28308fe 0x2f4c266494d830e 0x2f5e37186e097ab))) (q (q (w 0x20c25e8c28317a1 0x225c0cc82cf16ba 0x2c5a94b5d90b6 0x2c4c529889697b3) (w 0x20121b1c363061e 0x1e625edca7d09fe 0x164a5eec2830b7e 0x20cc56e4adb95b6)) (q (w 0x1fa25efc5bb164a 0x101a5f0c0bd13e6 0xc8c42d8be1082e 0x267c06d860d0332) (w 0x29f42cf870311fa 0x1f3c40487dd1002 0x36e2668bd517be 0x137c4bb8a470909)))) (q (q (q (w 0x137c13e460d900a 0x1f34125868284fb 0x1f9a341c7d30f66 0x25da523c7db13e6) (w 0x27cc3db4be189be 0x2f45238be10f6a 0x2764248819910b6 0x1c0c38288fd133e)) (q (w 0x206c4a14be38b3e 0x2f7436980a317cb 0x183426f818712ee 0x1fb43e187e1100a) (w 0x2f7c5ed868317c6 0x5fc1878bd68c1b 0xa0c5e8833f14a6 0x183406d433f899a))) (q (q (w 0x36e5ea84cd067e 0x7da19fc21704b5 0x12dc06d460d8ee6 0x137c4df40db899a) (w 0x1eec5e987f914fa 0x13345ef87fb0f96 0x133425b80db0ffe 0x1a0e0688acc81b7)) (q (w 0x20cc00182170b21 0xa0c3cc47738896 0xe9c21d87730e4e 0x13c44bd85b1128e) (w 0x133406d85b517be 0x112c3b9800304a2 0x13c44a383a70876 0x16d42d8897b17be)))))) (q (q (q (q (q (w 0x2dd206dc0db099a 0xfac09780231042 0x111c2bb83ed087a 0x23e26680db011e) (w 0x210412e44cd9326 0x2ea4a3c5671083 0x1a825e8c09d025e 0x1cfc2ce4bd585d2)) (q (w 0xf3e1e7894a97bb 0x264a084c6150211 0x2e4420346158b6a 0x2ea4a5c4170812) (w 0x1134141825d11e2 0x23c46b84cd0b16 0x2e461bf84fa899b 0xc3c240817f04bd))) (q (q (w 0xa0c21e843b17a2 0xc8c54b44cd899a 0x23c46b84cc952f 0x2464267860c899b) (w 0x2f4c5da843b02ce 0x133626684f117be 0x18362db8bab1525 0x124246bc509102d)) (q (w 0x7420cfc50b033e 0x1e0e3c181a505ce 0x2eae03f808105f9 0x29ee169815f14f5) (w 0x24a440b819f105d 0x8640284be38b8a 0x8661b88a7480a3 0x19a1b8c44707d5)))) (q (q (q (w 0x12345ed42c98592 0x156e140855a94eb 0x28da52ac45714a9 0xfa45ba4a378016) (w 0x260602d898096eb 0x82a550c05b1541 0x74533420b80e6 0x281e1948a06803b)) (q (w 0x17208ec78d0239 0x122c3234325864a 0x576395815c8c8f 0x1ab23c6c54314e9) (w 0x56410546ad88fa 0x299e1738b108417 0x21ea341c00f0d05 0x3c08e487b84f2))) (q (q (w 0x93e069824e823b 0x1a7a53ac3850781 0x534489469f8016 0x12dc388846b02ae) (w 0x1a7a489c423007a 0x2ab234fc009001a 0x42c09e4bdb91e2 0x73e0e78b1697cf)) (q (w 0x2c5e567894f06b1 0x216a5f4c423114d 0x2aa5f5c379113e 0x27bc48a4bed8bf6) (w 0x27044a7848504aa 0x1b4c36c860f0c3e 0xf0c4e98977064e 0x1dfa5f7c4df09fe))))) (q (q (q (q (w 0x4dc05d4bf18b6a 0x1dcc5ac859311e2 0x13c414187270f32 0xbca5f9c5b517e2) (w 0x1c2204bf5817a 0xe943bf8913176a 0x225c0ab802506f2 0x2fcc26680250d52)) (q (w 0x28f40c181b297ef 0x2fcc01286a917ee 0x16d42d744cd899a 0x25625fbc23b17e7) (w 0x16dc592883315b6 0x27cc46e883092b3 0x15a430e86211086 0x2a3c237461d8786))) (q (q (w 0x27044a188dd93de 0x2b3c35e86c11036 0x17ec33680850432 0x954129882f0b8e) (w 0xca4193827f0c3a 0x13fc5f789d30f82 0x1db440383c31006 0x1f7c3f587390f2e)) (q (w 0x227c3af89e68c3b 0x9bc136823905d2 0x270419189f3017a 0xf0c2b485790c42) (w 0xc9c0b286048c43 0x27cc1fb8a6b08de 0x19e444388fb0d32 0x162c5db46058786)))) (q (q (q (w 0x1f7c30289470006 0x954278876d0e72 0x65a35ec7d104a6 0x1af431046c188fe) (w 0xc8c45846218fbe 0x15e62b485791382 0xc4447e89db0695 0x181423789210d36)) (q (w 0x15e412a82530786 0x1ebc212803f02ca 0x36c310828104fe 0x1ce43b6861d0786) (w 0x1f443ef89590fd6 0x36e21384cd0ffa 0x9b4507847d17ad 0x2b4c49e4579826a))) (q (q (w 0xa04212803f08fa 0x15e609a84b90af2 0x36c2d4845b0c62 0x1ff4213861d09e2) (w 0x36e26687d112b2 0x76417c815f11bd 0xaec04a82a503f6 0x20bc2e389290c32)) (q (w 0x1c5c320825504a6 0xf0c3b687970e72 0x109c193863d0fbe 0x27bc38485d91036) (w 0xfdc4f987071382 0x258c380870311fa 0x1ff43ef83c305aa 0x1f4406d87eb1016))))))) (q (q (q (q (q (q (w 0x12c42c24095899a 0x22e42c840db8846 0x2aec225844d0586 0x285449441d98b76) (w 0x2acc03589f90bde 0xca434d86d30e06 0xc620fdc3c313a6 0xa96247898b064e)) (q (w 0x29fa266c47d1741 0x163a266c4cd022a 0xbc52b46058eb6 0x152a30ec031005a) (w 0x1cac0fd4621848a 0x13a438641fb8d36 0x152c4f182fc8d7b 0x117417285b08eb7))) (q (q (w 0x22c6193848e8ebf 0x17424edc22503e9 0xd222e8c89f06f2 0x13cc19249e7877e) (w 0x2a92192c8330c8a 0xc9616283251352 0x1e440cb8215121d 0x11f423f83249353)) (q (w 0x13c24fcc56b012a 0x5943d84a0f8b6a 0xb7c0678896942b 0x15c3c88b76819f) (w 0x295e34082b500b6 0x1a045c0891317a1 0x2cdc12e81951066 0x15ac04a82c5051a)))) (q (q (q (w 0x2e12489c9f90902 0x9f43da4a7f9102 0x2a3e3ee87e10fb6 0x2b345ac80bd1309) (w 0x2b441678a8f0506 0x295c0868b2f0f22 0x15ac04a88f1058a 0x1bba489c9f91226)) (q (w 0x15ac04a82c50506 0x243c59749139226 0x20b44198773041a 0xb142da85910b26) (w 0x295e33a8054930b 0x244a547c9c114d5 0x27e42b58095130a 0x75c568491397be))) (q (q (w 0x1ae453f8851059e 0x96c0c384850d4a 0x1fa426f82c50506 0x1fb42b5809517be) (w 0x1f944fc87e7179e 0x1d7c35046a59226 0x1d7e26c85b9135a 0x1a943af8a0f1309)) (q (w 0x1a962b580951226 0x29023afc2f312f1 0x27ac3c84913859e 0xd401b826e930b) (w 0x18164f6860493d7 0x27b623988cd12f1 0x27e63fd8be10f75 0x24f61a583091279))))) (q (q (q (q (w 0x10f2520c9f90ff1 0x225a4bac44312ea 0x3d43524a7f8d0e 0x29fe53f885a81eb) (w 0x2bfa2adc4170ab5 0x1e643418b5902fe 0x1a9407a855b0506 0x156e4e2896281eb)) (q (w 0xf02341c91f12c5 0xe061a6834b0702 0x15942ae82310499 0x15965cf82b48463) (w 0x103a352c41714c5 0x179201ac039006a 0x179639887650f1e 0xad2531cbcd0fb1))) (q (q (w 0xa1c4474aa597a2 0x16141a081d2850f 0x840b3834883a7 0x20fc21d83070072) (w 0xe401083488683 0x112c5a383c11266 0x11e423d84770682 0x2a02447c0f5095a)) (q (w 0x10ec183803902ce 0x11dc23d8479107e 0xe4540430781ea 0x112c5a383c11266) (w 0x11e423d8477060e 0x10ea183c0f5111e 0x223e03b807516fa 0x45441f82251065)))) (q (q (q (w 0xc1c23c847b00e2 0x2c01a422581ea 0x7641124933801a 0x14f611e853c844b) (w 0xad23abc7570f85 0x99412d41e983d2 0x126c5284ab38946 0x82455984ad0937)) (q (w 0x89441982c3121e 0xe8c1d3883f06fa 0x11e403881150886 0x76418380f508f6) (w 0x20244bb87c2844b 0xade4ed82b6860f 0x23bc03749db80e6 0x23ba56dcb61046e))) (q (q (w 0x2afc251806f0466 0x14f425148ef95b6 0x2aca29ec8ef0d0e 0x9944d485810b16) (w 0x4545ad82b70356 0x1dc1d680710946 0x11ec23c82250a7a 0x161229ec0f508ee)) (q (w 0xffc2b280a104b2 0x2afc2358115080a 0x14f424e83a90072 0x3d423d8479044a) (w 0x3d21ffc0f50956 0x3b401f44058956 0x105c49e840b0b0a 0x7641ff40ed866a)))))) (q (q (q (q (q (w 0x44c0ac89da83b3 0x89423d847703b2 0xe0c1e041d981ea 0xd040138349044b) (w 0x11dc01c802100e2 0x3d2013c0f508f2 0x9e013834188f6 0x25ea1ffc2e31379)) (q (w 0x7641ff80090a6e 0x1014013449d81ea 0x11e40374027893a 0x9c22d80f50ba2) (w 0xa340e9402783b2 0x101614789de83a7 0x174429ec28315f9 0x11ec013849d08b6))) (q (q (w 0x2afa013c1d901ea 0x16e426c89ad0a4e 0x76407a8027094a 0x44c17289da804f) (w 0x1174172897d08f6 0x9e07a81d9004e 0x234a24ec6a70dc1 0x8c2c244a588b6)) (q (w 0x98c210828f101e 0x108456a80b7051e 0x2400680208047 0x216c51f826a8043) (w 0x1bdc2d942638506 0x6cc11d8a89159a 0x116c22e800c8477 0xd8c0f9843a89b3)))) (q (q (q (w 0x69c1848b4109b2 0x60c01b830f0476 0x8c14188f104c6 0x7ce00382728047) (w 0x8a11dca4f0701 0x28f2011c0c517a6 0x26dc4a58b45049e 0x8e011845710aa)) (q (w 0xad2127c2e716bd 0x98e15582c10412 0xdac4ba805912d1 0x12ac479436394a6) (w 0x11ec037436b883a 0x8e1b580228d4f 0x152626f85490ad9 0x1b2407c5b71735))) (q (q (w 0x14fa42ac47908f6 0x14fe4788aad177a 0x2c0f68b4f055d 0xab4426859483db) (w 0x23be08985d0909b 0x2b42491c3b11245 0x10f4086884d05c2 0x2e0a426c4470876)) (q (w 0xab42ca494b975e 0x10e427984db0882 0x16942d48447172a 0x4460888442855b) (w 0x1c21cc23304e5 0x115c4118ad1113a 0x11e435349a985c6 0x116c4d485d08d4f))))) (q (q (q (q (w 0xfc1a449a988ba 0xdd423649ad8972 0x1bfe18586fe86eb 0x9cc0d6830f006d) (w 0x115c37b83f116da 0x2b042d488231352 0x1bc23d853e806f 0x117401b831b1646)) (q (w 0xc54e40379352 0x42c02e853f83ee 0x132c059831f1646 0xcb41fb4037806e) (w 0x1be40f08503079e 0x2db41a884c70982 0xc6432d866107e2 0x120c1888a1d06ea))) (q (q (w 0x22ec35d88fb1382 0x15b437586e90de6 0x1a3c00b802909be 0x2c350866b002a) (w 0x26a401b84d90012 0x117422d845707aa 0xb0c0f64037888e 0x117422d850d0d2a)) (q (w 0xb8c21c8ad08217 0x132c37b80230c62 0x4d221cc4571716 0x8c3188ac10b52) (w 0x2db40b386ff135a 0x132c1f88aab0872 0x2e2c01b802308ae 0x14fc27d4439888e)))) (q (q (q (w 0x42c5ba869583ee 0xc7c18d8023006e 0x8e2238439104e 0xc2c4ba4037909a) (w 0x21542ab410b8746 0x155c4a584470996 0xdc0118447087a 0x2dd422386948047)) (q (w 0x8e0118037063e 0x7da01bc2ad0c09 0x2db41b08b411042 0x8c2238a69006e) (w 0x1cc2668116806f 0x23bc50f8434822f 0x10f45a084cb022e 0xdc011881f00ce))) (q (q (w 0x19e0288a9c806f 0x2a9a01bc447006d 0x8c22381f708fe 0x45e01b831f0636) (w 0x2bc0b48be71041 0x2cc22381f70006 0x8c22e8117015f 0x2ba156c037063e)) (q (w 0x45c00784470dca 0x8c01b831f055a 0xb9c0d682728047 0x8e4078022806f) (w 0xcca057c10b0885 0x10dc159410b8356 0xc5448a41179066 0x6a625781a8835b)))))))) (q (q (q (q (q (q (q (w 0x20c405e819904e5 0xab634286b313e6 0xb8c44e81150d4d 0xcce05e8b5e8567) (w 0x78428183970989 0xfe41fe83cf065a 0x1ba447d86eb0d76 0xb9c19943cf8cc2)) (q (w 0xc6432d83cf0667 0x137c4978375143a 0x23ec37588bb091a 0x15b437989c10dd2) (w 0x1f543e287550e42 0x27ca1e7c02308ae 0x1ba447d83338666 0x10d615983cf0ada))) (q (q (w 0x1edc353808d1229 0x253c18a82e7160a 0x1bac45d8b2d00d2 0x10d44f787590ada) (w 0x1bcc4e0872b079e 0xace15984570ada 0xacc3ee83330fd1 0x115c2b686e911f6)) (q (w 0xccc3f342b38046 0x1ba447d82b30fb6 0xace01184570ada 0x121424189ef0359) (w 0x23f445d869b129e 0x1f0404683f90d0a 0x93c09a86a7017a 0xf0c3cb876d05ce)))) (q (q (q (w 0x201c26f87df0fd6 0x8c15984571006 0x197c124862a835b 0xa944bb854b0eee) (w 0x1a449784ff1062 0x1f6c3ee87d909be 0x210c4ec86eb1176 0xd1a127c56d0de2)) (q (w 0x2ec07880ef14ea 0x23c412d8595021a 0xb1444e81171506 0x61c171845b0046) (w 0x109401f838081e3 0x9b409a82810972 0x27cc19180bd05ce 0x23ec22d824f1436))) (q (q (w 0x6b422b856d0dd2 0x92458741178046 0xc541da854b0656 0x176c2a4898b09be) (w 0x1fa45e18b2d13de 0x1f9439287d50fce 0x210c4e0872b022e 0x1bc437988bb13b2)) (q (w 0x6b4011856d0dd6 0xc44078411788ae 0x22ec26f8483090a 0xc8c04a82e3055a) (w 0x201c40184ff13a6 0x115c3f587df0786 0x6b408b87fd0046 0x45e29e80f481e3))))) (q (q (q (q (w 0x3c64ac802301e2 0x16dc0e741ad88ee 0xb9c2bc41cf8a6a 0x115c01181ad08b6) (w 0xfc49e41ad81e2 0x3c40e781ac854b 0x17d2078c0f1141e 0x24d441541ad805a)) (q (w 0x176412a825313de 0x205418b83151382 0x1a455b86f30dea 0x9bc2b682cf04ea) (w 0x5c014837904e6 0x1a7c22b86a10066 0x1a3c2e8866b0046 0x24005889f08ee))) (q (q (w 0x73e26c845d08b6 0x73c156c9590029 0x117422d80090016 0x73e078863109b2) (w 0x2fbc159c88b1419 0x9ca199c379113e 0xccc34784f10b52 0xde444f84570d42)) (q (w 0x136400480330052 0x1a7c2e8866b0016 0x1a2c011845b08ba 0x3c40e7845b08ba) (w 0x2c26c8009055a 0x73e078845b08ba 0x116c22e80f117d5 0x73e57480f1839e)))) (q (q (q (w 0xbd2156c2bb0b89 0x20e404385c50576 0x70a1a3c1270667 0x59c58e41c3830e) (w 0x10d629a8bba879f 0x16ca21cc52f108d 0x2b4222bc2e301e2 0x8de1718457046e)) (q (w 0x115e1358bb104e5 0x2eec478893905ce 0xfd4039807701e2 0xd1c40b41cf839e) (w 0x10d40e743479132 0x272413941cf81e2 0x20c40cc82e708ae 0x1f942b686f11086))) (q (q (w 0x3c43f387e915d2 0x116e0e7807300ee 0x11e41b1833510f1 0x116c11b807701e2) (w 0x13f437686ea88bb 0x24e44ee896d06a2 0x8dc22d82e71776 0x131603b807301e2)) (q (w 0x21e406681351359 0x13f4173848f0646 0x210c3fc84cd9776 0x11742b686f1098a) (w 0x27744b685fd02ce 0x116c1738bbb1272 0x1dc03980f1046e 0x210c26687fa898b)))))) (q (q (q (q (q (w 0x17f4262856d0de2 0x24e44ee896d02ce 0x116c22e8bbb05ce 0x8dc039807701e2) (w 0x11762678a1888b7 0x1dc1b1803700dd 0x3c421c845a806f 0xfa1b1c0f1086a)) (q (w 0x21e40668349026a 0xdc0b385fd0616 0x24e404789dd12da 0x2eec17385350a72) (w 0x73c3f5807300ee 0xd8c11b80f10872 0x227201bc023022e 0x14dc2e841178226))) (q (q (w 0x24d43094117822e 0x2a2c1708116839f 0x152208bc0f1006e 0x260c3ac42378a06) (w 0x1b0a185c031005a 0xc54167836394de 0x1c5c12582070312 0x19bc0348ab708ae)) (q (w 0x28b444580330d1e 0x2c33583c31132 0x227c0048379001a 0x221c378869f0d42) (w 0x176437488fb0dd6 0x286a019c5710dea 0x13c3338439865a 0x1c5c0938315126a)))) (q (q (q (w 0x1f1c3e68b57178e 0x221c3e28b3d0e3a 0x20e437488fb0dd6 0x116e2b886f50bb2) (w 0x14c0738aaf0395 0x6ac585825104fe 0x14144d340e791a2 0x21ec4a282fb14de)) (q (w 0x24d407387b50496 0x1f6c26f8069030e 0x1bc44ec87210eaa 0x72e2b886f50bb2) (w 0x223c0c8808900e1 0x8c4688bb501ce 0x2e92044c4a513ca 0x2adc4a78815126a))) (q (q (w 0x20e445d86e900d2 0x1bd42ec81271132 0x39e2b886eb110e 0x92c103818906c5) (w 0x1edc034894f062a 0x1bc40738725165a 0x20e437588bb0dd2 0xc2c2b886f50bb2)) (q (w 0x17840e1825a81cf 0xaec3d585e70502 0xf0c09387170572 0x1f9c1258b1f1152) (w 0x22407387bd0e62 0xb3c41c845b0396 0xdc1c785370b66 0x45c07889e5091a))))) (q (q (q (q (w 0x1bc444a86eb110e 0x8c2b886f50bb2 0x137c5828bbe81cf 0xed427541c38f9a) (w 0x2b3c2a4898b0602 0x1f6c0e58ab705a2 0x1bac35d87810eaa 0x72e2b886f113b2)) (q (w 0x1aec428829d1029 0x1d621b1c5710dd6 0xfee018802d07f6 0x2c141b18be10f6d) (w 0x16cc27e86f113b2 0x29b402a43638ae2 0x21ec274870d02c6 0x1f9c58287bd1766))) (q (q (w 0x221c16883630e62 0x176437889d90dd6 0x16cc27e813f0dea 0x1ba447d83fb05d2) (w 0x77c50140558ae2 0x2b3c42883b50432 0x1bac35d8ab70a92 0x1ba447d83fb027e)) (q (w 0x15c437a85d91072 0x116e065860286c7 0x2c143de88a90f56 0x70c0e5805506c6) (w 0x4fc17485b309fa 0x1bc44ec80e70066 0x279401b84270ae2 0xce011811701e2)))) (q (q (q (w 0x2c1413680cb0f3d 0x9d42d985371422 0x2344044837880ab 0xd741dd838c8113) (w 0xc2c585890622 0x61c45d825b125e 0x15b425280690dd6 0x32e13a8089141a)) (q (w 0xba406580890f79 0xcc13d827900aa 0x11ca019c03701e2 0x1ba447d89f30282) (w 0x22202ac6f31382 0x1952044cb0505d2 0x32e0af82fb151e 0x39e38b8889129d))) (q (q (w 0x1ebc57082950dad 0x1aec2ec885108b6 0x13f44bb86d10db6 0x92c26f82e90b66) (w 0x70e53783328283 0x171401d80a91285 0x206c31982070346 0x18bc0e186510ca6)) (q (w 0x39c40b85f30bc2 0x32e12580cb0786 0x77c4bb8bc910a1 0x2aaa0d1c4df0a0a) (w 0x8d20e1c25d015a 0x1ebc0e180030b16 0x68c065827504ee 0xe3c29b84a50c9e))))))) (q (q (q (q (q (q (w 0x2243e0814101c2 0x1ce4078848d006e 0x1f7c3e887970eda 0xcc3f588030046) (w 0x2c4c5a94033822e 0x115a065c2e9168a 0x224a0a0c009113e 0x205c26486430432)) (q (w 0x28aa0e1c2d1053a 0x1aac0e181270e76 0x4fc22d87ad02ca 0x32c2d984fd0282) (w 0x205439a87690f26 0x221c07387e904f2 0x1bc410386eb0d76 0x1bcc4e086e911f6))) (q (q (w 0x4fe20d86f50bb2 0x20ba0a0c2b91281 0xb3c093892916f2 0x176409f85370b66) (w 0x9541298887040e 0x1bac37886f501ce 0x1efc13c841b102a 0x1f3c4008b3f0112)) (q (w 0x1da439a87e9100e 0x45c01987dd0f26 0x27940118037084e 0x13842a5403381e2) (w 0xca450d40898492 0x4fe4ac87fa822f 0x2cac0c0820903e9 0x2274086811508ae)))) (q (q (q (w 0x2ebc0c0c2c515a2 0x8c54581c385c2 0x150c019803701e2 0x14ec5dc868a8397) (w 0x170c331843883eb 0x24bc12a8253062a 0xf0c3b0872d0c82 0x15211ac8bb0ff2)) (q (w 0x1bd42ec815f0a8e 0x17643758887068e 0x23ec11a429d8dea 0x1f2c2b686eb0dd2) (w 0x7d41c780230fb2 0x7d60788543006e 0xe044f582810849 0x2c4c00480210072))) (q (q (w 0x14ec2d982e9168a 0x2c7c0d042358a86 0x19c41b981df0532 0x94c2e180010c5a) (w 0x150c127433384aa 0xcca127c0230066 0x265c12a8253144a 0xb3407580ba8667)) (q (w 0x944585888b068a 0x61c5df83110762 0x23c426f892f0a92 0xccc2a18023178e) (w 0x28bc45883230332 0x23c27f85db1062 0x1ba418583c301e2 0x210c4ec86bb1176))))) (q (q (q (q (w 0x226437a85d90de2 0xe3c2b686eb110e 0x24b422b40eb884e 0x1e0c5bf43458b66) (w 0x2bbc3de803d176a 0x16b414e827504f2 0xe3c2a184fd0a16 0x1bca14ec78f0ada)) (q (w 0x28c5aa4363951e 0x19d44a182b90f7a 0xd1c17d82f5033a 0x17640938363010e) (w 0x1c5c3c788990dea 0x15b41e186eb110e 0x1ef401e81d0868f 0xd1c13a827915de))) (q (q (w 0xb3c14e84910332 0x150c4788717068a 0x221c18583c300ea 0x15b437888430dd6) (w 0xe3c12780eb0f9a 0x23c0fa8037046a 0x8c07880330396 0x14ec5dc86a081d7)) (q (w 0x1ddc00e833283eb 0x137c034831512ee 0x1e143928543165a 0x763f380890eb2) (w 0x7211aca6f1641 0x176441881f5071e 0x22ec35d89d91086 0x1bac37886e90dea)))) (q (q (q (w 0x2f0c3f287c70ada 0x72c07587d50fce 0xdc07884270a86 0x1a7a00ec0330046) (w 0x1f74549884905d2 0x25640658bac81d7 0x602065c0f1006e 0x1d4011803705c2)) (q (w 0x60600e80330196 0x1bc442188f10689 0x3c403a80330ada 0x94455781cc8397) (w 0x2ed45bf8191034a 0xee402a41cd84fe 0x154594831280ab 0x81c093804f0cee))) (q (q (w 0x1bc4421888704f2 0x94c12a86f50bb2 0x22ec4a783c30c82 0x25b202ac56d0dd6) (w 0x1efc0e685ad074e 0xe3c03a88f100aa 0x23c39a87690f26 0x8c07588490f9e)) (q (w 0x32c0c081cb059e 0x7409f80f1006e 0x2434740558066 0x21241748b451626) (w 0x2f52065c8011526 0x1543f48a931092 0xdc078801d0196 0x2a2c30681c2803b)))))) (q (q (q (q (q (w 0xdc019809501e2 0x2e2200ec01d0046 0x11ec370403388f6 0x161c0f584da80ab) (w 0x32e1b2881d15da 0x20cc1b08113087d 0x2a444d78b950ba2 0x32c2d640eb85c2)) (q (w 0x3c407540cb8a66 0xf3a075c01d006e 0x24089c96d0042 0xb245a282e90676) (w 0x23c5b180230b66 0x4fe078803708ee 0x1a2c23e84d516e1 0x606078803708ee))) (q (q (w 0x44a0e1c3cf12d9 0x3c401180090016 0x2c5450f4113806e 0x44c27e84910332) (w 0x23c0c0847d0676 0x1bc442180eb027e 0x3c45b184770ada 0x228c1304113803a)) (q (w 0x110c26d858b14be 0x16b403a845d103e 0x44c09fc53306ca 0x3c401b801d01d6) (w 0x606051899c8227 0x3ac08984770129 0xd200ec023003a 0x2561728b4f001a)))) (q (q (q (w 0x11f404a81f10069 0x2bb40f582c7121e 0x3ae0048932812b 0x21e441a89dd066d) (w 0x2a4c29d8afb0942 0xdc00e80eb1196 0x2bc43c411381e2 0x3ac089815502a2)) (q (w 0x44e078801d006e 0x11fc26a81110069 0xdc075832f006b 0x44c078801d1196) (w 0x29541b380348223 0xdc04a80eb0222 0x44c078801d1196 0x3c401b80eb05d2))) (q (q (w 0x71c58d4035803a 0xd400e80370672 0x33405d8980812b 0x21e40e38833089a) (w 0x2a2c1d383ab0876 0x74011803705c2 0x25b2075c0f1006a 0x7344d6411191e2)) (q (w 0x246443c81c7019a 0x29c408883a3073a 0xdc04a80eb011e 0x74078884900ea) (w 0x4fa00ec023006a 0x3c401b801d0196 0x128454f401d806a 0x214c0a880ae806b))))) (q (q (q (q (w 0x16c407a897b0a62 0x8c00e80f10b6a 0x8425581c2811f 0x9c01b80090016) (w 0x3c42da88d313ca 0x23c011801d01ea 0x59c3bf8a808043 0x14c44f2880d0886)) (q (w 0x23c01180f512f6 0x16d42d8802102a2 0x2a8a00ec0f1003a 0x4ec59740218272) (w 0xde25689548047 0x34004800b0d1d 0xde444f82b2811f 0x2be0068bd8812b))) (q (q (w 0x32e48b85530b29 0x2b2405c821700b9 0xf143fb40eb84ba 0x11b41888a9681e3) (w 0x23ec4e08921134a 0x1bac37486f3110e 0x90c1688a2a8223 0xf141e187e28227)) (q (w 0x4b600e812c827f 0x201c3fe88311005 0x71e1c584528387 0x72e232801d08d5) (w 0x7362b6887d0929 0xf720fac1570395 0x4040a5424f929a 0x2f42f785c702be)))) (q (q (q (w 0x9bc28c88b1059e 0x66c0ce899f04d6 0x1fec38187090332 0x1e4c1908a7d1666) (w 0x101440487350ed2 0x1e4c25d89290bce 0x96a080c2830e6a 0xb142b282b5130a)) (q (w 0x284c21687cf01fa 0x1c642da81010297 0x13941e5863f0846 0xa7614184bb09c6) (w 0x225a0a5c3cb0295 0xf2c2ce82cf0bae 0x1c9a159c7010d0a 0xace15988090b6a))) (q (q (w 0x96c080836f0005 0x12ec0a581870316 0x1c6414485b50c7e 0xa7424282b30846) (w 0x1efa080c2b31176 0xfca080c10117d2 0x162c001814b863e 0x2f4a14eca5b016e)) (q (w 0x2004159cbe9080a 0x14457541018202 0x7f40db8a3a8593 0x6de242854b0eee) (w 0xc120fec2ff0655 0x155402e42ff89ce 0x1f3c46d87ca860b 0xc4e49387a48617))))))))) (q (q (q (q (q (q (q (q (w 0x1f52199c13f116d 0x7409fc333027e 0x21a450d433388ce 0xe940fa43378b3a) (w 0x2bd421e84410802 0x2f5c00886f68677 0x1aa451e8897035e 0x1272012c283004a)) (q (w 0x1a121a2c6e10136 0xaf41564347909e 0xd8e33a846e855b 0x1c1a1b3c28312a5) (w 0x49417e439d8e8e 0x1444260412582c6 0x13440c243a786aa 0xaac49282b50aca))) (q (q (w 0x2a41ed41858586 0xf7620187128557 0x100e5f5856d01c1 0x167221cc8210b29) (w 0x22041bc889f1276 0xd6a201c4030dd2 0xf2c21583f70606 0x2560da8094887f)) (q (w 0xb3c14088a90d19 0x2c44f8273159a 0x28345f580e106f2 0x2a144ab4457812a) (w 0x283413c8457015e 0x9cc1678beb01c2 0x2b34140868d113e 0x1234005809506f2)))) (q (q (q (w 0x38420d86f50bb2 0x115e04a8a0d17d6 0x16dc56e813b1171 0x23c0c3876b015e) (w 0x115c26e8a37090a 0x283420d86f113b2 0x22ec5f580e1012a 0x2fac13c80e0815f)) (q (w 0x1baa22bc095141a 0x38422b8573015e 0x229458340af97d6 0x2545068279015e) (w 0xf62057cbeb01c2 0x24ec057445d86ea 0x21b2057c379113e 0xe4057868b113e))) (q (q (w 0x2c1c005800d0012 0xde449d40398806 0x25142828235113e 0x5c014824b12ee) (w 0x1bd42ec86f113b2 0x1bac45d84850316 0x2fac07084570ae6 0x23c01c801509be)) (q (w 0x24057868b08ee 0x254506800b001a 0x2e16585908013 0x36440863b14ed) (w 0x2b4200ac7110701 0x250c3f1401795b2 0xb1400b40298fae 0x5c5f48790802f))))) (q (q (q (q (w 0x2d452c802704b6 0xb14147825d015a 0x4e40be8aa2804f 0x834358805d0046) (w 0x16442c9838b1552 0x15c0104039858a 0x292404e8aa08043 0x3c010890900ba)) (q (w 0xb142c885930716 0x25622381d8811f 0x164c0478039003a 0x2ec5514039858a) (w 0x8c0be82090042 0x1ac410485e28047 0xb1404a8aa90046 0x8e01c85b5004e))) (q (q (w 0xb1402d828301d5 0xdc2047c0230c8a 0x2ac441040af883a 0x13ec1c483ea81c3) (w 0xe432285bb01c2 0x23e0478023083a 0x612070c2170bd5 0x384597805900ae)) (q (w 0x8c32282c5051a 0x134415a4185811e 0x97405d8bd1105a 0x8c322808f030a) (w 0xe42dd8027058a 0x1864332832c8047 0x10ac1c981070606 0x27bc2368a6b085a)))) (q (q (q (w 0x23f431f89c107ee 0x167438187010e0e 0x9743c88aa4811f 0xa0c13488d104b6) (w 0x4fc149808f0fde 0x92c13b81ba811f 0x2cc141825c8177 0x9740478a44830b)) (q (w 0x23e04681850506 0x227404e89811545 0xdc6011800f058a 0x14342658325104d) (w 0x16d40ec8095107e 0x8c008800f0072 0xa0c40d8840812b 0x6143f0846f0d36))) (q (q (w 0x1fdc3d883cb02ca 0xb141b882cf011e 0x16d404a8023004e 0x228434b408f8072) (w 0x1eda192c7ed0626 0xc9213ec7e704fa 0x9c0478371059e 0x2d62047c0390b6a)) (q (w 0xde601180b31166 0x16c02b84530a7d 0x8c00782c51546 0x114c3224381812a) (w 0x23fa1c4c05b041a 0x1fbc201c165078a 0x1a0423b87a90fb2 0x2f4405882b50712)))))) (q (q (q (q (q (w 0xb141bc83810146 0x8c04a800f004e 0x15c1c4408f811e 0xde616282b50d02) (w 0xebc191868907ed 0x33c42d8a7f0332 0x33e231813f064a 0xc9614186a517a5)) (q (w 0xe0c24684d7019e 0xad41c4805d06fa 0xde405888210c8a 0xe0404d800f17a2) (w 0x2540478371059e 0x9c01c85b50046 0xb140118185058a 0xe60b4813c8047))) (q (q (w 0x1672047c2e90011 0x3da058c5990456 0x1d9c0668999029a 0x42c00440cf807a) (w 0x191207bc2e705d2 0x42e13f89b90d62 0x1c4a09ec9050b39 0x10aa0a6c59d10d2)) (q (w 0xa040e0416986ae 0x12e4112834e830b 0x14ac2948008844b 0x1c4037800886e3) (w 0x1a43f9406d80da 0xf2c09e40698fe2 0x1c6280880680df 0x65a09ec335081d)))) (q (q (q (w 0x5545b34379842e 0xe061418acd00e6 0x16421c4c4610011 0xe4432c43f7905a) (w 0x118646681d488af 0x6da19fc33f0015 0x246c10f41b789d2 0xd6c26f821b10a2)) (q (w 0xe5c2e386390cda 0x28cc2158a2f0132 0x1c1431f86bb13b2 0x2bc42cc81770e02) (w 0x236428388db0c3e 0xc5c00f899f078a 0x1bf42f34465862a 0x1ec412f80a9030e))) (q (q (w 0x7c30788a70846 0xf6c051879b062e 0x1f4a233c81b078a 0x24c2e382530046) (w 0x7c23387710c3e 0x206c1e283db062a 0x119e2da8465051a 0x9b40b282cf15c9)) (q (w 0x27cc5f480bd0f5a 0xa3440486a50fd2 0x23f42dd85b508ce 0x8f40e984a288cf) (w 0x5540ca82eb151a 0x234458281ab00a6 0x14e4a98405096e 0x119c1ec41d38046))))) (q (q (q (q (w 0x594237869b1036 0x1ffc3fb8be90f62 0xf0c1ea81d301ea 0x74e14686a50fda) (w 0x1dfc0e980c50fc1 0x3b625580ec83a7 0x2b8211ec3d503a6 0x176451986d7052e)) (q (w 0x11bc34c86a30c7e 0xa5e12581650fee 0x2f444ba8b3b112d 0x11e423b8025068a) (w 0xa0c14b847b16b2 0x1f4c3d883d5047a 0x7ba11ec7c30046 0x6644c741ef85ba))) (q (q (w 0x119e23b8bd2852f 0xc1c3e183951289 0x23a450443078a86 0x70614481c10f3a) (w 0x11ae29185250011 0x26c3d8814104b9 0xb3c4058b01018e 0x9fc4688b0512a6)) (q (w 0x31e1d681ca8137 0x9720a0c01d08a5 0x128605a83ad8502 0x12962c787450b21) (w 0x101a262cac30859 0xbcc0ea4015802a 0x252433d800885e7 0xe744b144cb92c2)))) (q (q (q (w 0x133605e8b5c873b 0x16421fbc2cd07ed 0x28aa0e3c593038e 0x133e16a89630e7e) (w 0xb4416982bb1605 0xcbc20c88108577 0x274097801689a3 0x13561628a83056a)) (q (w 0x16c1c184b30461 0x163c2c880030b76 0x5fc01042318b76 0x3c43f040218276) (w 0x14401088b881e3 0x5642d640218462 0x28403640518b5e 0x8c616a87c88143))) (q (q (w 0x862dd802115b9 0xe0e3f783c50fb1 0x2b5a010c4b10041 0x14d400444b386aa) (w 0x2dd447044d78a66 0x1b204ac0af012a 0x2541a040af88f6 0xd0423c806c8683)) (q (w 0x2ba1a0c09501ea 0x26d447340af88f2 0x136600e889710b6 0x27c256833b1109) (w 0x76414184d9068a 0x3d41a0800f003a 0x3b407a409f812a 0x101407a40ed812a))))))) (q (q (q (q (q (q (w 0x27e04f833b812a 0x110a1a0c1650f59 0x29445e8849f079e 0x3b40578b59004a) (w 0x8407a801d03b2 0x9619d803f012a 0xa0c23d849b0939 0x15f42bb833e815f)) (q (w 0x12ac01240ed8596 0x2cda012c09501ea 0x20cc1658025032a 0xf4c5094025813e) (w 0x18dc417804f043e 0x2422027c65b0cbe 0x163a04ac59308a2 0x25416385f10d62))) (q (q (w 0x3d408087f2813f 0x108c2028727053a 0x9c2da81c08203 0x9e08087e91366) (w 0x16fa080c4210b09 0x60c56641d9816e 0x82400b421f84de 0x4e435884470166)) (q (w 0xb1e1e18078802f 0x133a19dc3c31179 0x9c3d6433f8496 0x16644b18b308887) (w 0x1cc0e584348937 0x1064206443580ee 0x3c06a440d8662 0x47e007811e81ab)))) (q (q (q (w 0x462007c00f0231 0x23403640118022 0x27604e806c811b 0x1b208ac11500d9) (w 0x34403640ad815a 0x43e087806c81a3 0x252a036c0b300d9 0x31402940b382a6)) (q (w 0x13602681b680a7 0xfc208ccaf117c5 0x11ec37141b780da 0x1064067449d88f2) (w 0xcd400a40cf850a 0x105c453803f0956 0x6d42468bd2802b 0x1220cc4ff0f9a))) (q (q (w 0x92c58f82fd0286 0x249c3d0400584f2 0x61c12d8281093f 0x1415c86f31382) (w 0x165c20d86f50bb2 0x11c2267c7510efa 0x13a42a282bf0252 0x1c74267897309ce)) (q (w 0x1437989c104f2 0x1f4420d86f50bb2 0x1d443be87cf0b2e 0x1f3c284850b0832) (w 0x2f406f87a08253 0x9ac139812b0502 0x1416782ed057e 0x262c27483b5046a))))) (q (q (q (q (w 0x22d42ec8bbf0a9e 0x1bd40cc819d13b2 0x9e443786f10de6 0x1d442da87d10836) (w 0x6d42cb871d0efa 0x1609487cf0496 0xd2c11d807703a1 0xa4401e8423096e)) (q (w 0x2364191819901f2 0x1c0c4cf87cf0616 0x1f2c3e980210936 0x13a40cd8a6081f3) (w 0xc5448a86470176 0xf6c1ec80a9014a 0x183c40d86330e2e 0x1ecc3d0816511ee))) (q (q (w 0x1df43a8877f0e4e 0x843e785b50e3a 0x3d43e487cb078a 0x108c24f40bb8f8a) (w 0x29ac4f786bc8253 0x27045cb8bbf0a9e 0x1c14383899f13b2 0x126c283824b0e06)) (q (w 0x229c06d87b30f9e 0x1c743a884230512 0x74605d87d30f96 0x1c0c40d846507b1) (w 0x126a11dc3c512de 0x11bc34b88810042 0x1f4c0e887a102ca 0x2e5c38640bb8176)))) (q (q (q (w 0x3e42a587b309d2 0x57c1da87a1010e 0x11bc236816502c6 0x262c38e877d0ea2) (w 0x27043e587d30a0e 0x267c38289d90e0e 0x1f4c28385990e06 0x3e601087cf0f96)) (q (w 0x25604a82c913d1 0x2ec0e8c41d1185 0x1f2c3d980f9000a 0x142bf80ba800b) (w 0x31405d400581f2 0x271424d4005800a 0x3e623f806c8177 0x216c148c15501a9))) (q (q (w 0x11e403642c984d6 0x6bc16442ed88f6 0xd9c00242c98506 0x4a423087cc8617) (w 0x16042da84770fa6 0xc2c3e782830b0a 0x2172002c0050956 0x4a6236846f06ee)) (q (w 0x42185c19304c1 0x3a1a5c857029e 0x21ca1a5c34b029e 0x115400443778622) (w 0x6ac251441988b2 0x117c1c444238952 0x11861408a588713 0x8a624a8229091d)))))) (q (q (q (q (q (w 0x235a24fc3cb00f5 0xecc23644a98a16 0x36606c87128767 0x236225bc35b0855) (w 0x1662267c96f1342 0x134a26cc49914f2 0x742a1856b0572 0x2434206822489a7)) (q (w 0xd0c14580ef01d2 0x250c21b8bd10fda 0x1bac05182b5110e 0x2a843b98ac7041a) (w 0x112c2de800b0ada 0xae43e984d31066 0xf5418885430ad6 0x33410f40e9803a))) (q (q (w 0x1e3425587fe81df 0x1e343ff42259012 0x124c06a885a8687 0x10740768799032e) (w 0x14425582831186 0x25ec2da8ba70712 0x1c9c2da877f09fa 0x29f2028c2250b6a)) (q (w 0x121a028c0510956 0x3b645d8887049e 0x110c01186830009 0x22040118b68844b) (w 0x140433a846f0d2e 0x1ea127ca7d080a 0x892269c49910d2 0x249c2214225849e)))) (q (q (q (w 0x110e0288614849f 0xd0a270c2251012 0x110e11284e10886 0x11ec23c806d00a9) (w 0x406144810089d7 0x2413283a90945 0x16d417381590b02 0x1a720acc97b17e6)) (q (w 0xd1c50d42898f2a 0x14061b58442868f 0x1014280823d0fc1 0x89422184e103a6) (w 0x8f607b8b04844b 0x14427e81590449 0x3dc14340518886 0x25dc39186ce82b3))) (q (q (w 0x137c3cd873d0ee2 0x1f0c07887f71012 0x20140288023000a 0x89601283d503a6) (w 0xa1e06080bf1031 0x1b4c15c860f1051 0x59426f854b0eb6 0x1f0c402805104ee)) (q (w 0x74c3e187331012 0xa7446144438f62 0x1f84221829d8842 0xb740044225844a) (w 0x38a157c2af05be 0x89216ec16504ee 0x2e32210c02117a6 0x269424f87130226))))) (q (q (q (q (w 0x1a6c35188fd0bb2 0xd9c23b82248887 0xb5c35a42258842 0x164a210cb970a36) (w 0xae407487e1088e 0x17643ab40e98526 0x2f4437a80e90516 0x2b04167856f156e)) (q (w 0x135456882b504ea 0x85c033820d1592 0x16442c9838b00ba 0x12ec40482c507ee) (w 0x1212074c5bd1016 0x2a0c2c8818709ba 0x15bc37588bb058a 0x3c43f0899b0146))) (q (q (w 0x71a078c605013e 0xb1412e87b1016a 0x202c078827504f6 0x3a44028605013e) (w 0x28044cb409f8b7a 0x14140ef822c81d3 0x22b41228a8705a2 0x1a4a078c6f50bb2)) (q (w 0x9fc3ab80f1060e 0x97c2e182b904ea 0x29cc129825504c2 0x1cf43b880a307ae) (w 0x137c30981870f36 0x1bd42ec86f113b2 0x221c1e640f1862a 0x22a210bc56d0dd6)))) (q (q (q (w 0x205c3d8818d05a6 0x131c28289fd03ba 0x1dc410c8b170df6 0x137c40584270f36) (w 0x86618a88051012 0x862116c3b5046d 0x219c00086250ce2 0xc5439e877101d2)) (q (w 0x294c09e40e98792 0xd4419a81a90832 0x131c3e187ff09fa 0x5c40c4883110a2) (w 0xccc11680e902de 0x2d44078821714e6 0x1ba445d86bb1086 0x15b430986eb0de2))) (q (q (w 0x2b0440287e109be 0x16f4405880909e2 0x265a074c09f0fa6 0xf1453940f184a6) (w 0x5be40580e90fee 0x95432485fb11b9 0xc541ed80f102de 0x1bcc44988871382)) (q (w 0x15b41e286eb0dd2 0x3a43fb873d0ee2 0x27e405809f0fa6 0xc044578777009d) (w 0x262c42880890a96 0x1ffc1a186fb0922 0x137c3cd873d0ee2 0x210c4ec88051012)))))))) (q (q (q (q (q (q (w 0x6a655c8b0882df 0x287419687530631 0x6a43f689a506ea 0x23ec4e0816f091a) (w 0x1ba4379863f0d76 0x15b411686eb0de2 0x1f8440588090fee 0x242c5a88311100a)) (q (w 0x202c04f87e1012a 0x46204fc0e90b7a 0x11b2074c161017e 0x28c47a416f876a) (w 0xc12d826104ea 0x1db439c88188353 0x74e0e98224842f 0x66c24a839b0655))) (q (q (w 0x22ac5d5419b944e 0x86613082b90ade 0x8962b7887113f5 0x2eaa10cc2790431) (w 0xa0412d42378572 0x17640728775046e 0x15b437986f5116a 0x864051807d00fe)) (q (w 0x10143cb40e584f2 0x137c2a6421981ca 0xc1e0408083046f 0x1fc36985d312a1) (w 0x8643ba80a300fa 0x150c028830680fb 0x184020805f0bca 0x8660218063008a)))) (q (q (q (w 0x86610c83670f25 0x3943cb847700fa 0x194c4ec821880fb 0x98413a82b91756) (w 0x3943cb807d04be 0x9dc3ba407d88ee 0x8da10cc27513be 0x1b4c010879300a2)) (q (w 0x20404189fb0c66 0x184020805f0bca 0x8640218063008a 0x86623b807d030e) (w 0x8de2b683c51239 0x1f40c382790449 0xfaa03ec2190f2e 0x1b7451e42198636))) (q (q (w 0x1b4c4cf88d90332 0x141c51786cf1102 0x1f43b780210f26 0x10c0318041008a) (w 0x1caa020c05f00c2 0x1e4c51786d91382 0x16d404a40438042 0x1e6c021802100a2)) (q (w 0xaa451a40458082 0x129402d884b09b6 0x11436484dd0b22 0x10c27e805117e6) (w 0x1e4c040807f0106 0x1e6c2da801d0042 0x3943cb40418082 0x9e44fd81870082))))) (q (q (q (q (w 0x106a021c0410f2e 0x1043cb88950de2 0x231c39540418086 0x11645f80e28087) (w 0x12b43cd85b512a9 0x1043bc80430f2e 0x20c4eb859c80bf 0x8c3be82d500fe)) (q (w 0x17e02f80430f2e 0x1fc05d8bf10f35 0x17c01080410ef2 0x10602187970046) (w 0x10e3f980210fe9 0x43a02fc075055d 0xb9415881f108fa 0x2444117889080c3))) (q (q (w 0xf2c30e4063894e 0x15ac09680758eba 0x25bc3b8407d891a 0x18741e5875d003a) (w 0xbc24a88430e0a 0x12c43b4407f8062 0x1f603e876d00fe 0x1fe016803107f9)) (q (w 0x1a6c08089270e91 0x3d403e807f11fa 0xc40e6407d891a 0x1f4040c76d005e) (w 0x231424b407580ea 0x225a03ec02f0062 0x11f42ce82cf01a2 0x1c1403a875908fe)))) (q (q (q (w 0x1d9424a87711086 0xbc018807d0a1e 0x1db2018c5b50ee2 0xc4040407d8ada) (w 0xb40b280448063 0x2ea41c440458056 0x1d446487588107 0x1d82018c0810062)) (q (w 0x1d8400a8031080a 0x14a03ac0210062 0xb743a681590046 0xb420282830e92) (w 0xc43b084ab0056 0x1fc3ac402d8c16 0xb601688fb00ea 0x27f41fd407580fa))) (q (q (w 0xc43b086e911f6 0x11203ac0750eaa 0x1d403ec74904f6 0x1d2203ac02d0eda) (w 0x23ec03f4045808a 0x3343ac856d0dd2 0x1db403e802d0eda 0xc43b088d1005a)) (q (w 0x6fc0c381d88063 0xac2b786f1112a 0x1d4016876d005e 0x1db4018874d04f2) (w 0x1d3413c8045005a 0xae016876d0062 0x9aa016c4170b05 0x932017c26f0522)))))) (q (q (q (q (q (w 0x95a018c5610422 0x10449440458056 0x1f602085c480eb 0x173203fc0410bcd) (w 0x10403240818082 0x1042e740658056 0xac2f740bb8056 0x1042f940e38082)) (q (w 0x10440b40e58056 0xac41741018056 0x56601585c6825b 0x17220dfc02b0b85) (w 0xac00041cd8056 0x7c601585ca8003 0x27da108c02b0e19 0x219a112c0410056))) (q (q (w 0x10446f422f8056 0x104015864684af 0x10401587628523 0xac020891485bb) (w 0x1040158a64860f 0xd0e015878a8633 0xd9e01580410e45 0xdd6020802b1375)) (q (w 0x1b2a15fc041057d 0x29e21dac02b0082 0x1cda1fdc02b0082 0x5721fec02b0082) (w 0xac324415d8056 0xac0208086882f 0x7ee01581fa810f 0x46220cc0410d89)))) (q (q (q (w 0x1040d641198082 0x8d60158234835b 0x106e015804114c1 0xaea17fc04105fd) (w 0x10415642bb8056 0x136020804c855b 0x125e020802b0965 0x13e0158041009d)) (q (w 0x127e01580410951 0x1296015804109b1 0x4a601580410251 0xae0158041050d) (w 0x3a2143c0410885 0x10410b40e98082 0x85e07180748083 0x392096c12d00e9))) (q (q (w 0x42403a444382b2 0x1882084c16302be 0x66448944a98a16 0x200a256c26f04da) (w 0x21bc3ff407180e2 0x14403844b39016 0x123c1cb86f880e3 0x1c0c380899f0d76)) (q (w 0xfca26ac5070b32 0x57c04343f3883e 0xbec0ff82be89b3 0x23e173808e83ff) (w 0x40217dc16d00d9 0xc7c50244e18c86 0xfb2278c44f09ee 0x7cc46a450180da))))) (q (q (q (q (w 0x64458541f385c2 0x142622f89b68a07 0xeba270c4e106b5 0x143604785a70b52) (w 0xe06036838113a9 0x392287c0d11599 0x77424b45118cca 0x285c0b0451b83be)) (q (w 0x18bc0d045239426 0xb3412e41a181ca 0x1cc0e541398272 0x61c37e41cb80ee) (w 0x2a4060825f0232 0x218c18a80a3014a 0x24844a189f30e2e 0x206c30787290786))) (q (q (w 0x1f8a08cc99f11fa 0x10c14681190d4a 0x258c0e941198ad6 0x464381877f0b6a) (w 0x4663f78023000a 0xdc12fc5b500a5 0x8c1468119006f 0x4645f487a68233)) (q (w 0x46406287d68233 0x8c459a89628233 0x8c08c87b9000a 0x1e9c0e9856b0086) (w 0x2fd42564525880a 0x8401182830936 0x1fbc2b580430a0e 0x14a63f181d30a4a)))) (q (q (w 0x220400a8a210fdd 0x1ee416a8ae10c9a 0x15ac02187a70232 0x70401180050042) (w 0x14a629481d30046 0x25dc2a784e90469 0x1c1438489d90bb2 0x1fbc28384210b3e)) (q (w 0x1ee412587290a4a 0x74c11880050232 0x9dc14e87a68463 0x8c211ac1190f72) (w 0x14a43eb82350046 0x21c56b0086 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098308),(1,1671357),(2,16711630906),(3,117658147291287),(4,13825851550),(5,17181802669),(6,15237857384426896056402),(7,981874339568910491),(8,981891931754954907),(10,1121528264114495640),(11,995412628187947157),(12,153941828894725),(13,9150639029325103300719),(14,2089179),(16,2040049),(17,2039995),(18,16712024283),(19,136905305038960),(20,12544767872503233855508),(21,215425143324316055107249823748),(22,140754200223928),(23,963871486468448408),(24,633898146676459625115962146984),(25,127006613381271),(26,1148549312122904735),(27,1121523313292017833),(28,66497856766231382523576468),(29,17716936713),(31,11275534473),(32,614054530138126393590352691218),(33,139654688620634),(34,2435231454547876659204),(38,911231467481445165681302798340),(39,57495702826146857471680244503296622596),(40,136905305702511),(41,9372067512757744238761),(42,127005942415508),(46,13691617436),(47,103366643761311),(48,1148547110213738655),(49,9445881516150924902575),(50,222656339492894),(51,130306960367764),(52,8855491117548277809188),(53,210015244574767),(54,117111008805013),(55,572007186294161470),(56,1080992561953177711),(58,1747438439814627332),(60,1860056470931521615),(61,1540278906819698713),(62,1769956437951479812),(63,1783467236833591300),(64,1805985234970443780),(65,1153061708514451671),(66,9150666053127730004036),(67,34155032438489284604035076),(68,1657386792662163501),(69,1540278906819960863),(70,13020446739),(71,17114448063),(74,17181794517),(77,1144046812006785150),(78,106663500800149),(79,139654621692030),(80,873787398487720084),(85,1243008891927830546),(86,106663500783765),(87,9187528014428355494040),(88,25636626479),(89,9408920470160737034395),(93,224855362748446),(97,1252017190694215698),(98,16711852201),(99,131406606549150),(100,968380583385440407),(101,1085498916601503932),(103,14429790361),(104,118210520432791),(106,963859941059395735),(108,12988048108997702787093),(109,136905372401817),(112,15906177189),(113,213860246470686),(114,217708537167902),(115,58829577011277),(116,32705024220258639607953051831601365028343946338308),(117,8744716069821761413304),(118,1878102205388177476),(119,1035946124144607385),(120,227054654545955),(122,136904634491092),(123,1148545463832010921),(124,129206912041109),(125,8486222905927503511576),(128,215509513912350),(132,27203635044604887640981508),(133,129756667797673),(135,873801142920011931),(136,13909889941463450181717),(137,1441184319506030617),(138,986394983572717723),(139,1540287703248707663),(140,136903828775002),(142,981896879892824219),(143,981886984288190619),(146,1441182670305599515),(147,102770500975310554949681181),(148,12986998763134948573188),(150,22972025741072761161400324),(154,12752117929),(156,14832566429),(157,14832402589),(158,127008492937366),(159,119861130461267),(160,1148539415243096220),(162,17613853160288775911932482322849480708),(165,990910679573176468),(166,572007186294095894),(172,1787965338231652356),(174,7139685502631045509185256609226756),(176,23622557721),(179,16107839691),(180,1558304301049856067),(181,10805805208),(183,23623245903),(192,6789163015433339715605),(194,14429962393),(198,1315075283132653602),(203,94569275629730),(205,108210888596563414812532771),(207,1612350795918204963),(208,2877899263074399174686),(209,508965585724760105),(212,918824492057927748),(214,2877899257575834312722),(217,1035923583082487970),(219,990909029164794018),(220,28253716516),(222,188421),(223,1769950939722170372),(224,1144051208979693721),(225,108208011521562439939194918),(227,1153041365602893980),(228,1441211808303480877),(229,14967029935),(230,1805979736741134340),(231,11806461202106813972525),(232,17181909205),(233,17047691390),(234,210015244656747),(236,14295531673),(241,1342104577746755623),(243,8707921659766834151599),(244,846779545894019226),(246,9408767322481753350302),(247,129205167055002),(248,1823994135250616324),(249,9408803351278772338840),(250,122609909481623),(251,15839494348),(253,8518926504459893216375756283936772),(254,1468220762757849157),(255,6490559258795106881508216712429572),(256,1441211807900737568),(259,1914088669464338473),(261,1053964920901877919),(263,11879686292),(264,34155142983842989261160452),(267,23576857594774246886965252),(268,120960776315075),(269,572019282331656240),(271,126456186601622),(272,1914091971288031279),(274,6896229738623997239903726631813124),(276,196819494158383),(278,66528037658703),(279,1751946989861617668),(283,66526561083412),(285,572019281995980885),(286,140203303690409),(291,572015983461023794),(294,97318457409704),(295,193530758561904),(296,12617851044),(299,255041944849009797557095907332),(303,9482747977200001548457),(305,918837139931873428),(318,70730056410593918379016254),(323,7159945633243404843426568395235332),(324,1589832798117167145),(328,107598382784731776127565842),(331,10921224654899990831112),(334,16711852185),(338,8560262144282265452696),(341,1531270608053313561),(342,1769956439092584452),(343,113262315659434),(345,16712032409),(347,8633932013241286017178),(349,4169328986866886074372),(351,2804179850669911670788),(353,13691756731),(355,1860056470931546191),(356,1121523315170893976),(365,14905536699748875354142),(366,32705069070835729072779648942522450199650622390276),(374,15503892629),(377,4685981960309830230038),(381,117111008698403),(383,1747458785141817348),(386,918837690426007708),(387,2804202359321729925138),(389,103365704179860),(393,193528409030742),(396,1022576859644918002380381036548),(398,990910679573176515),(400,1720507014756221055),(402,136904970125527),(405,1468220762757849154),(406,1468229558850871362),(409,117661972283475),(411,572004987136688190),(413,544983389372465208),(414,12618608891986218491926),(415,572019279042781209),(416,131951596797985),(417,1787979085415464964),(418,7822248241954135670935),(419,47834460635204),(421,119857237680279),(433,193529751208042),(435,1022571721894742164483655294980),(437,16711999701),(440,132507192058014),(441,896368328881499156793367478314),(442,572023680042491989),(443,13221437476),(444,130303403532450),(448,5050889508412727629541188325007509),(449,1035947775290556499),(451,4685954936513042751538),(452,140202699579566),(462,8523481147),(463,8855482109255082344584),(467,13355929156956256428111),(470,12617719956),(473,23622967373),(474,1022576859977044981695614959646),(476,1513271052884099148),(480,131955422773452),(486,186922681393172),(487,8855482107055991996552),(494,572017631923200022),(505,990909029164458132),(507,140753596399773),(509,1751970081485447198),(510,225328059175747842285173432324),(511,1148544913472184495),(513,50033483522068),(514,16711999641),(518,999917328669024406),(521,1121518367436087494),(523,124835942824942064489480196),(524,33853944816841030470172676),(525,25692219515670119061798916),(529,1085498367583764649),(538,140203504877743),(540,129207381754012),(543,856757882518388721267054854220),(545,23576488659887275137712132),(546,103364026114156),(548,112161528783004),(555,10441334571815429300290),(557,12751986841),(558,1585453991516061773),(560,14295728281),(561,139652943790294),(562,127244128496397831713235013),(563,16712032424),(565,132507192090782),(581,23891640325),(585,94569275646117),(587,264946674236686412472698241028),(588,25636626463),(589,1720507014487425151),(590,15503384725),(591,1765473183786131486),(592,12617752729),(594,213880648228971),(596,1657386792527913007),(598,828744803331981415),(601,76775940166486703441641510),(603,856754247476720973414834733122),(610,210562584297498),(613,140754603040983),(614,9187050567989621219351),(615,69826572509222),(616,14430003353),(617,572004986935042073),(618,4685981960860928368719),(619,140203773485214),(620,34155032438489284805361668),(624,32039412254177979615526942),(629,127007888703656),(631,23622975519),(632,132505447014602),(640,990910679573086370),(641,11342733460),(644,140202162692303),(646,9482774986154455908543),(647,8486470654491255701666),(648,179775386009630),(652,1612358492499927119),(653,264946674236744958718098243588),(657,409872650027114521),(671,120959970680980),(685,8523309088),(689,77380144857964063808143528),(690,103366643802266),(692,28723265586),(701,132507057496213),(710,1085497817156747417),(719,210015244632123),(735,11007107220),(736,12617883817),(745,3449113),(746,186926976655445),(748,3547457),(749,1612350796187099206),(750,1585451794304712780),(753,16711647396),(756,15495535255487798001684),(758,15237289845655253237782),(763,1787960941326123026),(764,122060220833942),(766,128656686538949),(768,3350805),(772,3350807),(775,3449189),(776,1677910021),(777,8121057316),(778,17114800360),(779,3219739),(783,28253503538),(784,1657386792662171695),(785,3514715),(787,1769938845497073698),(794,1765472632016846924),(797,3383643),(798,3416379),(799,3416411),(800,27985068082),(801,3219787),(802,15839494331),(805,25300672537),(811,38387342839901100647579680),(814,3318085),(816,3187015),(818,3252551),(820,3187019),(826,128653061865505),(830,17181671611),(831,12617973797),(835,113262516822174),(850,136903627571369),(852,1144036913717919918),(853,12988048106798344429600),(854,1058433333942468756),(855,2924865),(856,14832804012),(859,127008492937429),(860,3383659),(861,3416427),(863,3137899),(864,129204160364709),(874,195720317870121),(875,1441184869328953369),(879,572017632728367166),(880,101166345371796),(881,106663500767381),(883,66526158405709),(887,12617973923),(892,13355951675504417628234),(901,111230030598389572188110872),(903,27985281092),(905,188022595969046),(906,1697919189107138598),(907,186922681647181),(909,27918327867),(911,195720250761257),(915,17181909145),(919,140754200355029),(928,8855473099851636269140),(929,11073953900),(933,1657386792661942313),(935,1441214007192395801),(941,34156213174231239150141472),(943,4685954936513042751510),(955,195720317820963),(957,954864287280816280),(959,17181909161),(963,117110606168217),(964,193530690732152),(968,11476992165),(972,8486457138193741676696),(974,14429765785),(1033,196825936879654),(1034,544983389372350514),(1037,3449173),(1040,15906726044),(1041,14765695129),(1042,3137657),(1043,128657827389637),(1046,131957302050973),(1048,1612350796187099174),(1051,229253879316500),(1053,66527701794872),(1054,8781650092566125297735),(1057,3481959),(1058,3088741),(1060,140203907596495),(1064,1630365194897940522),(1068,3383655),(1069,16711467158),(1071,118211795796118),(1072,186923084324869),(1073,1540287703248683087),(1074,1540287703517159503),(1077,127008023158934),(1079,544996034964029478),(1082,66525017341988),(1083,8120631301),(1087,66527836299334),(1088,3383679),(1089,69827109462123),(1091,3416405),(1092,2924885),(1093,11342758038),(1094,69827109437496),(1096,1153061708514517182),(1097,66526158405700),(1098,3481897),(1099,16711663766),(1101,9445818463006825767088),(1102,12752216218),(1104,27717001278),(1108,544997681479884825),(1110,3449209),(1111,178126521458757),(1114,3514649),(1116,16175177884),(1117,3416421),(1120,210015244394575),(1121,17181909208),(1127,23690469486),(1128,15503532182),(1130,140200350539930),(1132,1612358493171146790),(1133,1612358493171146822),(1137,2916357),(1138,101166412488854),(1141,69826572542020),(1142,210015244574799),(1145,16712007896),(1148,3088416),(1149,3383639),(1150,3449175),(1152,186931338715141),(1153,190221619224602),(1155,8523817022),(1156,140753260478620),(1158,127008022667414),(1167,3137561),(1168,186922815889476),(1169,8892393620595224207441),(1171,2883609),(1173,1261038683667218452),(1175,195720653922372),(1176,1441182670104338464),(1179,8120508441),(1183,12349374525),(1184,66524614721561),(1185,186922815889428),(1187,1531327239747706931),(1191,195720251088973),(1195,140203907711164),(1197,120960574455877),(1198,1441185969646010393),(1199,11806488197316097802265),(1201,25636626491),(1202,196823789396038),(1203,8120631328),(1204,102265051635863),(1205,991257),(1208,1044949475913695303),(1209,66527701696548),(1211,1657386792662171689),(1212,210015244607591),(1214,1148547113099706558),(1215,544983389372350486),(1217,544983389372465174),(1218,128654538793125),(1219,2793497),(1220,50033617739798),(1221,202317723713613),(1222,572017631319015474),(1224,127557309063304),(1225,17181909224),(1226,855787295844130979),(1227,27716632626),(1229,544982289659396116),(1231,3449191),(1233,1053958868621434964),(1234,188022595969094),(1237,1067481766225600674),(1238,614090803521164625594140655768),(1240,8523817070),(1243,122060220833999),(1246,1148544913472209071),(1247,4685981961960506744873),(1248,3514721),(1249,69827109412967),(1251,206716306710561),(1253,3088409),(1254,23622975513),(1255,8523817019),(1256,1148540514955804839),(1257,495452589698728006),(1258,963877533245440151),(1260,3481969),(1264,572019281995907122),(1265,3023169),(1266,140203907670238),(1267,8892375591354784841864),(1268,17181794524),(1270,572015983461007392),(1271,2883613),(1272,15533275520426828275762),(1273,188022327517206),(1274,210030344265807),(1276,111230030877621545312542822),(1278,15503909017),(1279,1720503715952541823),(1283,572013783364026447),(1285,188022327042067),(1289,1558295504352665629),(1290,139648178307105),(1291,2892123),(1293,188022327517254),(1294,188022327386179),(1297,120960709206221),(1299,1612349146650714147),(1300,14899929241),(1304,22884794418),(1305,190221619208218),(1306,71939794188730202729169068),(1308,1148544913002586302),(1310,16711663782),(1312,111230030895670032574824550),(1313,140200350539946),(1315,12618626906392110120982),(1316,8744810636617775857818),(1317,1044953873960206407),(1318,228705801396262),(1323,792354169325653168489388015672),(1326,14966595740),(1327,102265185853589),(1329,9371999958215322099796),(1331,140203236450479),(1333,2883615),(1337,8120844338),(1339,115465181766875636000579666),(1341,544968544220545055),(1342,1080992568865448047),(1345,12550701204),(1347,1441184869865873447),(1349,140203706269883),(1353,140203907596478),(1354,12348547095),(1356,8892402629997260054577),(1357,1720444883825385534),(1359,140202162307231),(1360,17181286548),(1370,981901827359596693),(1373,140753663393979),(1374,1085498367852232874),(1378,16711622793),(1381,954870333856481429),(1382,1035929080640585878),(1384,12752216234),(1385,126458200178887),(1390,17181843676),(1391,103366442426531),(1392,1441214007326613529),(1393,1053959968133062742),(1395,69826169856038),(1399,1053925883809447993),(1401,544985588395606036),(1402,127005942423702),(1403,71939794188730202393526444),(1404,1085488469026209945),(1410,15503704233),(1412,139648178307193),(1413,11342741652),(1414,15503909015),(1416,127008022970543),(1420,17114734805),(1423,11806461204855593074729),(1426,17181843629),(1427,1612347497383321638),(1433,9372026982013317546022),(1436,206724830904422),(1437,139651869827258),(1438,963886880972759098),(1441,101166345396372),(1444,1950120765219479577),(1445,1053944575909773375),(1446,113262516986019),(1450,103365435662484),(1458,122608030015637),(1461,113811936993429),(1463,1058464674117894338),(1465,14295802045),(1469,10182985580287610781717),(1474,14094393464882962882622),(1475,954852741670437013),(1476,106663500783767),(1479,92369178271801),(1480,1080994218401947820),(1481,1837514832556367938),(1483,1612358492499599401),(1484,1747458233507364940),(1486,23622967367),(1489,128653061988458),(1492,140754603090095),(1495,1080995317913796767),(1504,1417385),(1505,8855473100950074122326),(1506,8855121769051915272252),(1509,1634868794525319216),(1512,116558635663509),(1513,136904970125480),(1517,8634112158326697738395),(1518,21542985790),(1520,1657386792662163497),(1522,231453036814356),(1524,16711491737),(1526,1747412050193326098),(1531,1148554806929252519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2102980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc00780110159 0x1e4415a805f17a2 0x264a118c25d04b6 0x8d625880430b72) (w 0x742210c11908cd 0x1e9a0e8c0430b6a 0x71c15c86d70e4e 0x1b6c1fb85d903a2)) (q (w 0x1fc402884df0a96 0x1fcc2da824b0842 0x4643dc8043046a 0x10c2b687f48087) (w 0x149c03185628233 0x13c4574063894e 0x1be4261898b0a96 0x2e24137404f89fe))) (q (q (w 0x7a20e8c285038f 0x1ac422382c3023a 0x3c4143411d889e 0x6ca0f4c46f0d2e) (w 0x7d4136417b82f6 0xa160718b98846b 0xfec03a42879182 0x1086565848087ef)) (q (w 0x149624c80b10201 0x206c1ed81230859 0x14a6380863f0e06 0x4b2295c47700a1) (w 0x94c1ab835303ba 0x1ae44cb84c10986 0xa1e143847083bb 0x11c60488123020d)))) (q (q (q (w 0x103a022c3fd0089 0x23c19cc339161a 0xd601a80088a5f 0x16ca298c5370a72) (w 0xe22297c5310a5e 0x25c450d453194ce 0x14f623683130762 0x14942168617020d)) (q (w 0x151e440863b00f2 0x11ec23c80ad00a9 0x10ac19384e080ab 0xc645cb851900f6) (w 0x1ee42c88fb0c76 0xd6c18cc1590cd9 0x73e0e481ce89c3 0x1f5228cc3530855))) (q (q (w 0xea40474549830a 0x279429388910846 0x108e30b84708753 0xe9426d82a90b21) (w 0x2429684ed1092 0x2122154c2e505c6 0xb9604782e39136 0x13e37c8357009d)) (q (w 0x68624a82290341 0x776320825503b9 0x1fba032c06505b5 0x23a16dc7ff003a) (w 0xc224aca931092 0xa042c6855d096a 0x2c9456e896b0f4e 0x125404785ab0742))))) (q (q (q (q (w 0xc602187f50b6e 0x116c1d0c96b0f4d 0x16bc06380430fea 0x2ea424a83890062) (w 0xc7428040318b6e 0xc76268813e818f 0x1346021856f0fe9 0xa0444e8bd11505)) (q (w 0x86610c85008a9b 0x3ac0c384f300d1 0x10c3fa827f04a2 0x5244f940eb858a) (w 0x1bc44ec8be08a03 0x53c13682750aea 0x6ac0d787b9056e 0xb844be87f109fa))) (q (q (w 0x14dc00485270fe6 0x10c3fa8a8b07fe 0x53c16288d4835f 0x14dc00481af04e6) (w 0x53e1ff82e11516 0x1d2c45482bb0e9d 0x2c1422d87b90f4e 0x14dc29c808f0012)) (q (w 0x10c3fa872909fa 0x1bd42ec86f113b2 0x9440c38068835f 0x2b8417b87b90572) (w 0x10c3fa854302ca 0xa04019826e856f 0x16cc16782b70f4e 0x1f2437a85d9035e)))) (q (q (q (w 0x134423c8477029e 0x11e423d81d08067 0x9ec3dc81d18f4e 0x10c3fa803304f2) (w 0xcc4f287f28067 0x61c49f8b1e8067 0x16cc0dd82cf04ca 0x1bd40d788950bb2)) (q (w 0x1fcc12584d10de2 0x1f2402187f513ca 0x6ac3dc8199029e 0x6ac3dc82790066) (w 0xce02187f50066 0x53e02182790fe9 0x1ee40d5827b03a1 0x53e02187f5029e))) (q (q (w 0x6ea0d7c479038d 0x2c7c12582b90cfe 0x6bc0cc81ab0f72 0x176415b87a70502) (w 0x134437886f5112a 0xc423b87f308f6 0x10c3fa814f059e 0x25fc27587d68063)) (q (w 0x14c43f1826d017a 0x10c3fa814f0066 0x2242019c1ab0062 0x23e426841ab8b6e) (w 0xa043d38165029e 0xa041d040338066 0xc402187f504d6 0x114408e40318066)))))) (q (q (q (q (q (w 0x476288832c8067 0x14842db82a90b5d 0x6ee18c8358829f 0x28c05b892b0f4d) (w 0x3ae075810a838f 0x2a0c55a80610165 0x290c46a80eb0f22 0x1860188b19058a)) (q (w 0x22a43a782bb08e9 0xa045a140b382ca 0x2cc3d381d9016e 0x10c3fa87290f72) (w 0x121c358895a81d7 0x76405b8187032a 0xc4423e81b683a3 0x65424380690d62))) (q (q (w 0x10c3fa818702fe 0x71c54a82f680d3 0x1a412d8b0b0572 0x9fc0e887a702ca) (w 0x176403087c901d6 0x1bd445d88b51382 0x1fcc2b786eb0de6 0x10c3fa87f71632)) (q (w 0x744422811880c3 0x9e413d87b90f4e 0x18602187f500c2 0x20410182050911) (w 0xf841e480ab0bfe 0x1a644388bb07b2 0x1fd4101820512e5 0x66c3f740eb8086)))) (q (q (q (w 0x3245aa890d0f72 0x8bc0b6831d015a 0x1ca41ed89430052 0x1bc442186eb110e) (w 0x1f5c02187f50ae2 0x66e07884168193 0x1d433280c907ae 0xc5407582bf00fe)) (q (w 0xae406b872900d2 0x1fd42b886e90dd6 0x1a603087d70086 0x32637989c113dd) (w 0x22ec0d48187090d 0x10c3fa85710dd6 0x1a41b783170fae 0x10c3fa85710192))) (q (q (w 0x105a034c0610fae 0xc7441b40c9862a 0x28c2b680ad0dd6 0x1ee41288b550322) (w 0x1f5c15c806904f2 0x1a602187f500c2 0x32607680f10191 0x2744075c813081d)) (q (w 0x1e740668199034e 0x27bc05541a9827e 0xb143e480c90bf6 0xf6c32089470126) (w 0x1ee401887ef0352 0x1fdc394827504f2 0x210c375888701ae 0x1bcc4e086e90de2))))) (q (q (q (q (w 0x10c3fa87d70ada 0x140417b40d780c2 0x88c43741b782be 0x49c03a80e3150e) (w 0x27ca0e3c2f50392 0x71c167826d017a 0x1c5c3948863036e 0xc43f780430fea)) (q (w 0x58c1118216838f 0xbd40e4838f02be 0xb3c047886f05ee 0x1f8c3ce81850332) (w 0xc414087ef038e 0x10c3fa87170e52 0x74620d8892838f 0x221c03481c70fed))) (q (q (w 0x176437488fb0dd6 0x1fd43eb856d0dea 0x71e06b80610086 0x612101c2cf0309) (w 0x42415187c905c2 0x1ca410182f70392 0x4fc1e485670c7a 0x1bd42ec80d7038e)) (q (w 0x10c3fa856d0dd6 0x1fdc03087d700d2 0x1fcc001895680d3 0x1a426e836f09ce) (w 0x6a407740698fee 0x1bac40a86410fc6 0x1fd42b686f11086 0xa0403087d70086)))) (q (q (q (w 0xf343fb80310fde 0x61c2df80a3110e 0x1a42b686eb0c26 0x10c3fa80610fae) (w 0xa606780288063 0x28c01882790f72 0x221c30981870b7e 0x1fd4034856d0dd6)) (q (w 0x9b2018c0610086 0xb8425088d50696 0xc41d040618502 0x1032018c0430fea) (w 0x61404780cd08be 0x1ba4440896280d3 0xc250830481af 0xc406b811881df))) (q (q (w 0x1bac44380288063 0x97423080a30232 0xa0401887c9058a 0xb1423082308053) (w 0xa414080310f92 0x1fd413d89668053 0xa43d381650086 0xc603e86348053)) (q (w 0x10e137877b1599 0x130206bc5050c41 0xecc27183530a3e 0x1bac35d86c700fe) (w 0x10c203fc6f31382 0xa6c12a815906ae 0xaf403f8343132e 0x1ba40b2811305ee))))))) (q (q (q (q (q (q (w 0x1bd42ec86eb0c7e 0x4b203fc6f1040e 0x10c4084c35706a6 0x1bac31f82bd0536) (w 0x44e12a86f1040e 0x1f4208cc1d31015 0xc441c6412d800a 0x57c16c82f68353)) (q (w 0x2484188853c838f 0x1c1c40d88fd1382 0x74a101c5990e06 0x23b429242058476) (w 0x8c619e87d8845f 0x1a5c440852b0b31 0x80c189423b8042 0x270438983128407))) (q (q (w 0x996381870711fa 0x1c1426789d91481 0x74c02883211666 0x2fdc0bd426b8042) (w 0xae451e81190bc6 0x2b8436b82cf05aa 0x92c01180050ad6 0xa0c2da802c8547)) (q (w 0x1b841c08acc805b 0x8ec29582028553 0x80e255802107ea 0x15ac10186150231) (w 0x1602101c4ab080a 0x2b1401f823b84be 0x12ac20280230406 0x14c19f87b48407)))) (q (q (q (w 0xa0c4c985b503a6 0x1425582030f46 0x14e1b584050046 0x28c255823b0dc1) (w 0xb2434d881b1286 0x14c3ee824f0506 0xdac20280210046 0xa3401b405387ea)) (q (w 0x14ac2cf40378046 0x1e94570864d1102 0x8c00282d5080a 0xdc3db80210fd2) (w 0x2bc4c9405380a6 0x130c28d84c0815f 0x16d401b80ae8407 0x10142b580530232))) (q (q (w 0x14c08c85b50e5e 0x101400a40378ad6 0x136200ac0370042 0x314233403782c6) (w 0x2be00a832480a7 0xf6c3ec84cf0fb9 0xbac0a886ad0146 0x222c44b8199034e)) (q (w 0x1c0c40d8265017a 0x1dfc2da81d30936 0x84057813f17a6 0x14c07a80290566) (w 0x1f72029c023002a 0x74c53183dd099a 0x1f6c2da87d50042 0x54062877f0d4a))))) (q (q (q (q (w 0xa8a057c28300a6 0x137c4bb813f93c6 0x1ed401080510fba 0x14c00a87db0f46) (w 0x104c06a82a8834f 0x28f459d815508d2 0x123c0cc832310b6 0x126c381899f0922)) (q (w 0x109c00a802303a6 0x16d402980510506 0x107446188f30962 0x92057c0af034e) (w 0x814127402580a6 0x74c24d87071382 0x54011877f0b6a 0x110a06ac0210052))) (q (q (w 0x10ac0818303072e 0x183c31f88e31466 0x1c0c38082550dbe 0x74c10e849b131a) (w 0xb3c0aa802d05d6 0x5b43bd8a3d005e 0xa0c06a8043068a 0xf541e2802100a2)) (q (w 0x140128029015e 0x9600a80530046 0x1443fd813f13f1 0x1eec02987f90042) (w 0x137c1b3402d802a 0x8434b80510ff6 0x3d41c18029124e 0x8c002802d018a)))) (q (q (q (w 0x943fc87a90e5a 0xa2010c01500a6 0x26fc0e94025803a 0x144d187b50b6a) (w 0x14c02880270046 0x160108be90e4e 0x2f416789f304f9 0x1c0c42d8a3d11fa)) (q (w 0x70413583210332 0x8c00285b503a6 0x2fa43938053004e 0x8414e8021002a) (w 0x16010828f01b6 0x14ba00ac3fd085d 0x1404f40218a62 0x60c5a682728047))) (q (q (w 0x43c23485f8804f 0x9e01380a1022a 0xb616081e50569 0x984184817f01a1) (w 0x3fc084404387de 0x1ce43e88803020a 0xd4c0224051800a 0x238c5d1809906ae)) (q (w 0x10b445d80510c82 0x74014863f0856 0xf6c054841a808b 0x2ec366405387b2) (w 0x16bc1be8a34813f 0x2c942c889e90006 0x13b42db814f0a42 0x31620883ec815f)))))) (q (q (q (q (q (w 0x181a06ac0050f11 0x30c19380db839a 0x15a4311842c81eb 0x1c4c1e580971416) (w 0x126405880e28213 0x4fe00284b8821f 0x1eba0a7c0050ff9 0x143ef4155800a)) (q (w 0x69e00287ea82ff 0x200a0e0c005100d 0x1421241d3800a 0x81600285bc83cb) (w 0x1f0211dc0050e71 0x1459c424f800a 0x216002808484bf 0x26b2132c00513e1))) (q (q (w 0x140e1426b800a 0x10600280408387 0x6a13ec0050965 0x3441394005800a) (w 0x11cc54c82fc8037 0x2142141c16504f6 0x53c0e989790d7e 0xa2146ca7d0382)) (q (w 0x21dc11d428f8876 0xa8e57781d2853b 0x3da154c44f1445 0x12bc11e40f7895e) (w 0x3be14080ee847b 0x106a131c05b04c5 0x1844015401f803e 0xace1e285188057)))) (q (q (q (w 0xb8a00ec01d00c1 0xf1429440618b6e 0x11e023804c856f 0xa2026c50703f5) (w 0xd7401441fb86c2 0xb2622a80288583 0xa2171c3650051 0x112c01442eb88b2)) (q (w 0xc161af802885fb 0xa2184c4470051 0x10dc014410d821a 0xc862268028863b) (w 0xa208ac1150051 0x11040144325887a 0xcf621384628053 0xda208dc4270235))) (q (q (w 0x109c1b6433f884e 0x4621380108687 0x3a08fc427023d 0x109c229400f884e) (w 0xd2e2138468868b 0x14fa1acc5b70751 0xa8c52b435d80b6 0x11e024804686bf)) (q (w 0x1263ce82390309 0x8e637581dd0dd1 0x12521b0ca87164d 0x2ea041c5b70106) (w 0x198c33381bf033e 0xbfc110419f8656 0x199c33080a70176 0xc54535832b033e))))) (q (q (q (q (w 0x1bc44218af31126 0x29e2b786f31382 0x10c205dc2430359 0x18fc2b384c70542) (w 0x282c216419f8d76 0xcb433386090186 0xd2110c3930796 0x14c451c85b3137a)) (q (w 0x2e2457a8054806b 0x15623d84790502 0x1f72121c7130f49 0x3643d642a19346) (w 0x57c110432b8fd2 0x2694237846d143a 0xcac57180d90e26 0xf6c05186e10502))) (q (q (w 0x1bac31f8887010a 0x1bcc4e086e911f6 0xccc01282a10ada 0x2c14246847b0b2e) (w 0xc2042c1ab006a 0x5940b084730d56 0x1eb41e584e509c6 0x58600c88010fd2)) (q (w 0x1bcc4e084df06c5 0x22d44e081610aea 0x15d437486f311f6 0x9402a84eb04ea) (w 0x21401a8b050356 0x137c0e0403588ee 0x6ac01a808583a6 0x2c126403588ee)))) (q (q (q (w 0x2e1ac85b700c2 0x137404782e7010a 0x23c298833882c3 0xa0414b81ae8657) (w 0x9e445487ab0076 0x177c468847b0f7a 0x284c389807d017a 0x1ba431f889511f6)) (q (w 0x15b41e586eb0de2 0x9427484e715c6 0x1cc40b0832b059e 0x11dc26f82e10f9a) (w 0x2ec17a403b806a 0x176403f8a7b0e26 0x954129811311f6 0x29cc13c86e90dea))) (q (q (w 0xf2c07b87bf0ada 0x200439a87e90f9e 0x2c0b0832b0076 0x23c17382e1071e) (w 0x942cb8035059e 0x2e23b848d09ba 0x11f40688331081d 0xe242d9808f08fe)) (q (w 0x9fc23f81b2806b 0x169c54f80d304da 0xd6265803509ae 0x137c3d588a90f79) (w 0x65c0b6801e8077 0x48402b813b0126 0x7dc0a088931336 0x29cc2ec83bb0392)))))))) (q (q (q (q (q (q (q (w 0xf3c1e286f5075e 0x26dc19882a10ada 0x9409f803f171e 0x23c167808509ba) (w 0x162c4a340578b66 0x19d426f834080fb 0x9ec26f87ac80ff 0x1ac421040bb8546)) (q (w 0x97409c8191032a 0x44e13f859504a2 0xc3418783bb075d 0x140a09dc3890902) (w 0x16cc047813b170e 0xc16689b70712 0x137401a80570226 0x15e1c485b3011e))) (q (q (w 0x23c02b80cd0819 0x103a02bc3890b66 0x21fa09dc3ab019a 0xf1426f87f9014e) (w 0x2bcc0548030814f 0x20043d684e308ea 0x1fc05d8201014e 0x22ec4e085d911c6)) (q (w 0x15b437586f30dea 0x4ec4db82a1010a 0x15c27e853b071e 0xe241fa8025006a) (w 0x28202bc0830016 0xdf408d859504b2 0x2b4426d833f00b2 0x34428782730466)))) (q (q (q (w 0x9429a847f08fa 0xb9c09a807300ee 0x270403f846e80ef 0x2145c785750de6) (w 0x1dc17381350092 0x29400f40a789ba 0x20c0538056826b 0x25ac04240578016)) (q (w 0x3c400a40a78f5a 0xb8424887cf097a 0x2f4137826d0332 0x23ec4d28713064e) (w 0x1ba4140863f1086 0x15b405386eb0de2 0x1fec1e584e309ca 0x9440087350fd2))) (q (q (w 0x29e04280570016 0x3c450981450029 0x1fe43e68097064e 0x137c27484e70c82) (w 0x2694389863f0796 0x23c170838f11f6 0x1c4c05e81bd04da 0x9437586e911f6)) (q (w 0x214140856d0277 0x21405d85748283 0x1aac19380e88177 0x1fc3fc87ab0292) (w 0x137c27484e70076 0x9fc38989a50032 0x23ec45a89c104ea 0x1ba4379813b1086))))) (q (q (q (q (w 0xf2c0a080bb0de2 0x9404280a715c6 0x5ea01dc00b00ae 0x16fc13780f3038a) (w 0x250c1fc80a3017a 0x1bac374888711f6 0x94c1fe407f8502 0x29e31f86411466)) (q (w 0x2ee1938315068d 0x3a631f8169014d 0x97a079c8650061 0x11b44f780f30016) (w 0x3a434286990dd6 0x16440bf82c5025a 0x137c11d84dd1632 0xf2c2db84e509c6))) (q (q (w 0x94c02840f3804a 0x3cc0e94051825a 0x20c0d340f3810a 0x85a079c08501e6) (w 0x12f4217810301fe 0x5209dc5150a2e 0x132421581e107a2 0x159c21482a6802b)) (q (w 0x10b4028898c8283 0x4ee31f813a80a3 0x4ec35d863f0029 0x8ec0e984e309ca) (w 0x14200ac0f30232 0x4ec00a84bf0282 0x138c11d863d0c7e 0xb5414981d309ca)))) (q (q (q (w 0x46438d80f30232 0x2704094401581e6 0x46411d859d0e0e 0x144167889c80a3) (w 0x5409684e501fa 0x3cc08c85170a2a 0x1a64094405183a6 0x145411d842f0c7e)) (q (w 0x14425e81190a2e 0x14607981d309ca 0x139411d88cf0251 0x4a6079811903a6) (w 0x4ee0b1815f042d 0xad2094c0510251 0x75c0d382a90586 0x10bc26483cb01fa))) (q (q (w 0x1c0431f86bb0856 0x4b40e983550b32 0x5407981190252 0x1182094c05102fe) (w 0x249c0aa8141858a 0x1c1c4e0812d02fe 0x4a408c82d70b42 0x56079801500a2)) (q (w 0x7da028c3090c89 0x9d44af412986f6 0x234402a84eb02aa 0xb542ce87090bb2) (w 0xa40988969025a 0x165415c83f10252 0xc92098c1190612 0x52641385fd16d6)))))) (q (q (q (q (q (w 0x5861478b650051 0x9b2098c2ed0261 0x297c4b4815104b2 0x12d42af4137826e) (w 0x9dc12083b1049e 0x5944af82f913da 0x72c2a0841f02aa 0x53c54d87090bb2)) (q (w 0x54608c82d503a6 0x5544af82750959 0xe940a884150802 0x5241f58137064a) (w 0x176400282b902c2 0x74c0a78a9b0e12 0x4de08c812d05aa 0xa3c014815317b5))) (q (q (w 0x4c409b83f10252 0x54184859500a2 0x5fc079808509ba 0x1460a9811a802b) (w 0x4f2042c9f3034d 0x46e23d847901a2 0x1c1c4e0805501a9 0x212094c11912c6)) (q (w 0x12b4042c0bd019a 0x53c06a81190502 0x23f44e08119000a 0x142cf87030e0e) (w 0x4a609481318232 0x6c413486a90279 0xbac1648008826f 0x3cc09480148293)))) (q (q (q (w 0x12740a4813c8253 0x17408a8263005a 0x11ec19082fd08f2 0x4b426e802d8c8a) (w 0xfdc2cc413d8252 0x1a6c381849913de 0x4f40d383c30c3e 0x46427284e30476)) (q (w 0x4f600a81d301e6 0x24408381470b45 0x1c0c2158a33097a 0x186c1e2861f0d22) (w 0x1a4451981230102 0x138c11d83db0c3e 0x28c41e2811909ca 0x74c079813d078a))) (q (q (w 0x91a040c129002a 0x91c0a74107878a 0x3cc040811903a6 0x13741628112827b) (w 0x33c0408129025a 0x5409e83c3034e 0x13241cb837282a3 0x56431c866d03c6)) (q (w 0x93c5138491091e 0x1c044cf86bb02a2 0x139411d8a9b0e06 0x2040a78005020e) (w 0x74c07981190252 0x5409e83c70792 0x1e442a68798820f 0x6141628ad10226))))) (q (q (q (q (w 0xf0c0d38107059e 0xf5426e8081027a 0x206094812d002a 0x974130827f0f21) (w 0xb14568889d17a2 0xb3c1ea812d020f 0x27400882fc8227 0x26140be80ef00e6)) (q (w 0x4cc12d825d0f22 0xb141408ad1113a 0x4b416781130c8a 0x1cc4c2805e813b) (w 0x1ce450867880bf 0x2612089c2c5128e 0x46209ec2b50aca 0x54040809d0226))) (q (q (w 0x4a409684dd01e6 0x54617e805c8227 0x3e099800f0326 0x1c0c15f812b17c9) (w 0x103c54d8657034e 0x45423c830d029e 0x5941338345063a 0x65c0aa810700b6)) (q (w 0x4cc007827f0502 0x46411d805f027a 0x4b416283d503a6 0x1cc1ed400f84ea) (w 0x44c0078a830146 0x159c09681190c8a 0x540948081013a 0x74c27184e501e6)))) (q (q (q (w 0x13142cc400f89ba 0x1e408740158ace 0xc840a8405f9102 0x1e64c383d880e7) (w 0x11ba040c387034d 0xa204ec42b142e 0x52414740f3821a 0x44e27e8af6821f)) (q (w 0x602094c1fb051d 0xf2c4f983db017a 0x1664491846c8257 0x11f423f81148267) (w 0x4f656f806c822b 0x5462b3829f0859 0xd3c02b83111075 0xc377803f04ea))) (q (q (w 0xaa428483c1016e 0x1024203832f0dc6 0x1adc2db813f0822 0x1b5c14a812c82d3) (w 0x21440aa81ed15c2 0x176405b800301a6 0x92c36886db0d76 0x53c12784ff12ee)) (q (w 0x5a40e081d3001e 0x16dc35b82a90a12 0x1024203832f0dc6 0xc12840d38822) (w 0xcbc37180d3031e 0xaa42088409080e 0x234421c800481a7 0x1c0978791002e))))))) (q (q (q (q (q (q (w 0xac4568825d04b6 0xb5409682c50282 0xfd41ee814d059e 0x4be45c8204800f) (w 0x5062c985950172 0xfc2017c1a5005d 0x69a0b4c25d16e6 0x9441181551312)) (q (w 0x1741548bc10d62 0x2f0435881690172 0x584102867c82f7 0x1b4003830509e2) (w 0x17415481a7005e 0x1ac441181690172 0x9d40bd81191782 0xc358814a800f))) (q (q (w 0x2dc230841f042a 0x9dc0aa814b83b2 0x23a003c007049e 0xec44f681190776) (w 0x11f418781d3071a 0x9b413781a500da 0x2f4468814f01ba 0x2f043588275000e)) (q (w 0x3760aa8277049e 0x148c35986bb0405 0x69c06083cb0386 0x8ec13781990552) (w 0x70427f8155017a 0x5840bec1d3029e 0x13742bd837f1042 0x2f44688bc10d62)))) (q (q (q (w 0x55413b824f000e 0xb14096805904ea 0xf9c47280c68303 0x2f413a818101ba) (w 0x93c5e086b1000e 0x164a063c15504ee 0xc3428640dd840a 0xe1406e859304da)) (q (w 0x60602c837f1172 0x2f4063813d0b2a 0x93c5e086b1000e 0x5a413a815504ee) (w 0x9dc1278bc10d62 0x972003c27502aa 0x1c001805d0172 0x55413b824f1782))) (q (q (w 0x2e3a003c14b04ea 0x96c05c805d032a 0x9d4001846104ba 0xc7c1f940c7800e) (w 0x64613c87c2831f 0x1e943d882d50299 0x1ec20a6c27b0f42 0xc920cac27b120e)) (q (w 0x5340b082c103ea 0x9b402c80bd12d2 0x113c0b48195059e 0x9d4003814b018e) (w 0x4be0978592829b 0x113c02c82c50216 0x1c0a58b8f018e 0x42c154814c8217))))) (q (q (q (q (w 0xaa4063410b818e 0x2ebc0ab85b2829b 0x15b20abc26d13aa 0x9ec3d680fb0e2a) (w 0xba44ea826f0332 0x1b423e82a302ae 0x5340b4802f05da 0x5ac0da810b1632)) (q (w 0x164227814b171e 0xf5413a8007018e 0xbe1768042800f 0x21aa021c31f07e1) (w 0x982017c411005e 0x1ba063c47d01f2 0xb3c1a1833d107a 0xabc15a8ad1021a))) (q (q (w 0x4b455d80cb0ab2 0x4c06281a70ab6 0x97413f81970f22 0x22e427b80b904c2) (w 0x5540b2859509f2 0x257a009cb190232 0xb1409682d517ba 0x2c6408c80130572)) (q (w 0x167a009c155000e 0x1c44af864d1102 0xe22037c12d0572 0x34c0c185a5047e) (w 0xfb410c820d0426 0x142420884fb011e 0x8cc4d540c58552 0x7cc52182e1132a)))) (q (q (q (w 0x13ec05e81808197 0x2f0412e817b027a 0x4c06e859504fe 0xd7402184fa81a7) (w 0xa2423940438b2a 0x1d3c103865281f7 0x42e16982bb0422 0x81c06f80c10421)) (q (w 0x2b8432886530ba6 0x10c05180fb0216 0x148c069824f0346 0x69c1e580cb025a) (w 0x942c98595018a 0x74c11d800701ba 0x7040aa8165001e 0x5f40bd40438026))) (q (q (w 0x4b4007827f047a 0x1bc08c80250006 0x5540098043058a 0x3042f640d3800e) (w 0x42c10382110206 0x1d3c07d86530c9a 0x148c069824f0346 0x4640d380250796)) (q (w 0xc096806f0552 0x70402182b9058a 0x1c0aa81650026 0x208c00781d30476) (w 0x53c48f89788027 0x2c64017811903a6 0x1ac4165846102aa 0x2c408e402f8026)))))) (q (q (q (q (q (w 0x23f444089a512f2 0x1a6c34b835706aa 0xf2c269846f013a 0x2c6408c802f034e) (w 0x5540b281d30612 0x4c35882cb08c2 0x74c10d8118805f 0x7042e0824f0496)) (q (w 0x4c35882cb005e 0xc2c2404043801e 0x4fc1cf899107d2 0x104428480210782) (w 0x1be23085c1007e 0x2b840a38125092d 0x27642ec842d01ae 0x1a6434e86a30c7e))) (q (q (w 0x69c1e5846f013a 0x704125804300de 0x93c0aa8165005e 0x7e416585c108c2) (w 0x4c18486b1089e 0x8ec00381d3001e 0x28402884088027 0x2dbc0688331004e)) (q (w 0x9e208847d01f2 0x4244b1804b0a8d 0x1a5c47e888100f6 0xf2c269846f0d36) (w 0x93c0a78027034e 0x1ac422885c108ee 0x13b42ca847f0612 0x12ec11d8119040a)))) (q (q (q (w 0x5540b28013012a 0x9fc360402f88c2 0x13d405c826104ba 0xd2021c5950872) (w 0xf2c0f4403580ee 0x290c0968035034e 0x31c1278791029e 0x1ac42c385c108ee)) (q (w 0x59401780250086 0x55400980950476 0x11dc01a402f88c2 0x14605b818e8097) (w 0x1be23e80f907e1 0xbc001858b063e 0x1f3a009c013012a 0x16744b18b4b03aa))) (q (q (w 0x99c00882b0805f 0xc34203840b0416 0xcc00b806d04b6 0x461f284510612) (w 0x191200bc03b0889 0xbb409f4033825e 0xf2c53b4077873e 0x1ec449b87c280f7)) (q (w 0x270403d83128173 0x1ba4379863f1102 0x1c2ba807b8dd6 0xc2435885c10172) (w 0x2692069c0130282 0x27fc18984a71496 0x1bcc44088fb1382 0x2e406985710dd2))))) (q (q (q (q (w 0xf942e0803f00ee 0xc24358844f07d2 0x34e00980070282 0x220400889ff1611) (w 0x504176856f0dd2 0x46003801301a6 0x98412e827f01c1 0x4ca069c0110b2a)) (q (w 0x1ba437988811382 0x81403d89ff094e 0x15c437488811542 0x1704033820f0172) (w 0xc240088013000e 0xd2a03dc0d30d62 0x1024050833102a6 0x9840c980d110be))) (q (q (w 0x1ec20883ef0636 0x4406983090d62 0xfbc18888748023 0x2dc20f8787030e) (w 0x4600980070022 0xc340ab83850a19 0x2f0409e84fb1722 0xbb42c98b1904fe)) (q (w 0x2734385407b8b2a 0x28601f89910762 0x27643dd804f0f7d 0x941e58044809f) (w 0x1fa45e18976808b 0x941ea804f008a 0x122c4ec86bb0c7e 0x1f32022c8bb0906)))) (q (q (q (w 0x1eac40087bd0166 0x28417d8044809f 0x1bcc4e086eb03f2 0x15d437889d9027e) (w 0x1edc0c580448143 0xc8c03689a502da 0x13ec1c283491322 0x23ec012804f0142)) (q (w 0x176437989c10dd2 0x4fc01f848b0dea 0x120c18886130de2 0x1c2ba86eb1176) (w 0x4406582ed1632 0x165403d84dd0026 0x164c2ca80c50022 0x1da022c0111632))) (q (q (w 0x13e58c85c1007e 0x10ac1e983d103e1 0x634314865d115e 0x13a03bc4850906) (w 0x1ac422783e907ca 0x4c00b8011008a 0xfba008c0111632 0x107c3c3818706ee)) (q (w 0x460098011016e 0x82406340178086 0x10ac27e835109b6 0xc4c05c83cb0b32) (w 0x11fc2288309004e 0x1bac31f80950b0e 0x1bcc4e086e91102 0x4435885c10ade))))))))) (q (q (q (q (q (q (q (q (w 0x9e0038013002e 0x136a021c96b0f59 0xf040b380458a66 0x2b4c1d18044809f) (w 0x9ac1f1834c808b 0x31c104804f008a 0x9c58c804b027e 0x161c2e08477007e)) (q (w 0x25400b86b1089e 0x4ea008c4610022 0x9241228675045a 0x176400c82f505ee) (w 0x5e37986f5116a 0x4043e38643087d 0x9e16c82d705aa 0xfe3d089630f61))) (q (q (w 0x1bd444085d912ba 0x26943e340458dd2 0x166416a80270736 0xbdc4ff8a14804f) (w 0x1ba437a88810bb2 0x9c412b89648097 0x59406f80bd017e 0x1fb416d82d114f6)) (q (w 0x644ff87b10fa6 0x210c44088b5059e 0x1bc437486f30096 0x1b40b6847b0ae2) (w 0x9640b081fb060a 0x4c00383f10146 0xc7c22782c50572 0x6600880030552)))) (q (q (q (w 0x13f425384f70505 0x12e2cc89ff005e 0x265c1a8829f0865 0x1fb401183cb09e2) (w 0x2204154804b0fa6 0x1aac14284728097 0xb4453d83cb02ca 0x8143e987ed0a86)) (q (w 0x12c25d8095004e 0x23ec4e085d9007e 0x1bd4022863f1102 0x15c437586e90de6) (w 0xb1415c8013000e 0x4400182a906de 0x1bc00b40198032 0x2f1418f836f000e))) (q (q (w 0xc22780191632 0x5e00980110572 0x9e00389670025 0x13fc4d28a1d0441) (w 0x152c49787a50486 0xd0433a81650aa2 0xec013814305e2 0x18fc45d8017004a)) (q (w 0x23ec37889d90dd6 0x6458c85750dd2 0xc7c0378013000e 0xaa40088003089e) (w 0x113c02880110006 0xa2003c0110006 0x9f2008c1fb022a 0xedc09d4013844e))))) (q (q (q (q (w 0x5e237846d02de 0x18a00cc4a90055 0x6ac07b808f077a 0x2e1c5e88a48804f) (w 0xfe0c281068057 0x1c5a022c09f0a39 0xbfc2a5404b878a 0x146071804f810e)) (q (w 0x18e00382cf007d 0x4a036c3970855 0x4e04580650456 0x1c3ed88830fb9) (w 0xb1401940658046 0x139402f80748067 0x1be162859080bf 0x11ec01584790159))) (q (q (w 0xcc1c5805d00ce 0x1bc003882d058a 0xbc011402b840a 0x1fea015c02b104a) (w 0x1ba4440880112f2 0x1fe44f7804c805f 0x22b403281d50fce 0x1bcc4e086e91102)) (q (w 0xbc37588bb11c6 0x2e12019c0230056 0xcc374888100c6 0x1f32019c0230056) (w 0x167c017803303aa 0x2204011802b14fa 0x74a015c56d0dd2 0xac0e0802303aa)))) (q (q (q (w 0x190404b801e805f 0x69c1e182f313de 0x27bc00f403382fe 0x5c423c847b011a) (w 0x5fc24184850112 0x27644e086bb0986 0x1c0438287070c1e 0x1c0e0802f0e06)) (q (w 0xac0e98071001e 0x2704019401f8046 0x1c0438381750492 0x2b9c146821b11d6) (w 0x53c00781c112f2 0x18c096403383a6 0x7f43138662809b 0x130c5f0808902e2))) (q (q (w 0x276424184850bb6 0x1c14307899f0d76 0xfd401787030e02 0x1c0e084d50066) (w 0x53c0118071001e 0x7e01581d3003e 0xc484402b88ee 0xbe4f4832105fa)) (q (w 0x8dc51984230a49 0x18fc017849912c6 0x27044fa856d0dd6 0x15b437486f31102) (w 0xcc3a089b08067 0x7c1028023000e 0x11dc0a740338056 0xcc01181c10a0e)))))) (q (q (q (q (q (w 0xbf40944065803e 0x7c102802e80cf 0x48c181814480df 0x262c023817700da) (w 0x236446d83df0856 0x267c232863f13b2 0x5404c860f1036 0x278438187010e0a)) (q (w 0x8c03783c50b32 0x70411d801f0976 0x53c032800702fe 0x1ca00fc0330056) (w 0x2922011cadd164a 0xb416288b9021a 0x154083402b88f6 0x3aa019c2cf005b))) (q (q (w 0x11e3ce80cd0332 0x258c2ce80330f89 0x15b400386e91102 0x6b40b2828680cb) (w 0x190438b806d812e 0x17c36a807480df 0x1ecc3e38b3d0e2e 0xfec4808b05005a)) (q (w 0x16742cc8499059e 0x22044b188bb000e 0x1bcc4e089ef0dd2 0x11202fc6eb110e) (w 0x16640588499058e 0x150c02f87e71102 0x17e374848d003e 0x1c608d8b110291)))) (q (q (q (w 0x220402f859d059e 0x17e2b680650dd2 0x1963ed89c30fb1 0x1f9411883c300dd) (w 0x126405888fb110e 0x22042cc851512f2 0x1bac2ce82cf007e 0x1bcc4e086e91102)) (q (w 0x12640368640807f 0x1be15f81b680db 0xf0c08b871700d9 0x1bac44387e7148e) (w 0x1ac37989c111f6 0x1944ff803f0ff2 0x17c003801f0a86 0x167201fc6e91102))) (q (q (w 0x220402f89ff00c6 0xfe2b6803f0dd2 0x1c3ec802d0f89 0x25e44b1859d059e) (w 0x177202fc6e91102 0xacc031c6f31382 0x129428a867300be 0x1bac31f801f0a86)) (q (w 0x17e37488810b32 0x1f6c1e283750769 0x7c2a1800700be 0x1ba4440803f0932) (w 0x11c4519403f8ada 0x19da02fc63f07b6 0xd541dc80ab0c02 0x1ae236809300cb))))) (q (q (q (q (w 0x1b60b281ff1281 0x1ce145807d15f1 0xb4167812700d9 0x176437588870526) (w 0x1543d8402d8dea 0x221c38b873d005a 0x38a016c7e10dd6 0x49c15f807506c2)) (q (w 0x221c39e8013039e 0x1ba447d86f11086 0x1ffc4a786f50bb2 0xdca009c6eb1176) (w 0x5640ef85130cda 0x14a036c32704ae 0x8a40d081ad0e3e 0x954129806d1306))) (q (q (w 0x210c35d88871176 0x45c37586410de2 0x1ec2029c6e911f6 0x4c0c8827b00e6) (w 0x1bac443801f0046 0x1ba447d87ff022e 0x4e3e980070fc2 0x22ec27289310909)) (q (w 0x1b637a85d90dd6 0x96c05a82fd0891 0xb141458b5515f2 0x1f0c38f81d080e7) (w 0xb43e982530136 0x1fb4320897f012e 0x27044f7873d0666 0x22ec3f088050de6)))) (q (q (q (w 0x27f43d8402d8dd6 0x1c01f802d1396 0x304009402d803e 0x1c7c03782dc8027) (w 0x4c3d880730f86 0x225439e801f0526 0x1bd42ec86f11086 0x253c37989c113de)) (q (w 0x23ec08b86eb1176 0xc9c4bf80970dd2 0x1ffc00387e10676 0x57c03681d08027) (w 0x4c3e9805301e2 0x1fb4320897f012e 0x27bc374873d0666 0x1f843ff86f31382))) (q (q (w 0x522009c6eb000e 0x11e02380538092 0x1bc442189cb0f62 0x201401687ff0026) (w 0xf44f34013807e 0x286c1888323096a 0x11c19987ed01da 0x1ec404d80ef0ffe)) (q (w 0x7c13a819104f6 0x210c37580070fc2 0xb637488fb0de2 0x11b2009c03f0026) (w 0x27bc493842b00ca 0xf6c04983c50a86 0x4c1e2804b0c82 0x1bcc443863f1382))))))) (q (q (q (q (q (q (w 0x1f84402801f0dd6 0x4e2b68007007e 0x258c2ce80330259 0x1540f282a48067) (w 0x2f419188d1094e 0x1c0c47e89f31436 0x1c0bf801f0066 0x130a01fc1a70232)) (q (w 0x81c14c815d0a2a 0x222c13a824f12be 0x554068821d04de 0x27f423c8149026e) (w 0x1c5c4f7811b00e2 0x187c35d89c10bb2 0x1c1c384812d1036 0x11ec38187010e0a))) (q (q (w 0x8ec2a180330056 0x74c01f811902fe 0x4c00f8007001e 0x129c19a84a28057) (w 0xb24175868706e2 0x69c00f811b00e2 0x1c0bf802b0786 0x5e40dd402b8026)) (q (w 0x286c26184c1064e 0x206c47e86bb0e2e 0x281c04b87030e02 0x69c040875f12f2) (w 0x1342cd403f8476 0x4d2026c1190b3e 0xf641ed805d03f2 0xaba032c32105fa)))) (q (q (q (w 0x4c4096406d858a 0x19414782c900da 0x5e40eb881b0556 0xd44381861f0986) (w 0x13438086bb0982 0x140bf814f007e 0x74c003800f0056 0x43a032c0130232)) (q (w 0x554140804900fa 0x1aec260835100ca 0x1c0c380881b0c3e 0x1401f8023009a) (w 0x3c0e9802b029e 0x4c08c817f003e 0x270406a4023800e 0x159c040804d0e0e))) (q (q (w 0x140a7817f0046 0x4640e980070056 0x524514403f8026 0x159c040803f0092) (w 0x53c08c802302fe 0x4c00381d30056 0x10ac493806a8047 0x18fc4e0871707b6)) (q (w 0x1c1c15b881b0c3e 0x150c01987030e02 0x5fc1e28119003e 0x76c020402b800e) (w 0x11b418a803102f2 0xf641d384c314d6 0x206c35d89c10e2e 0x1c0438382b70132))))) (q (q (q (q (w 0x25e412380150e06 0x74c11d814f000a 0x3c2a1802b078a 0x8c08c81d3003e) (w 0x16009800702fe 0x4e1e2888700bd 0x1a6437589c708dd 0x8bc24c86170026)) (q (w 0xaf417b40138b3a 0xc84079401582c6 0x7ac004805d05c6 0xb0c15882b505be) (w 0xbf4008402383de 0x7da008c1150046 0xae276802380ce 0x192c5bd403185fa))) (q (q (w 0xa7411280750dce 0x17ec2b886eb110e 0xbf402e81f901c6 0x8cc00d40338642) (w 0x2bdc55e847f0396 0x7dc011805b03f6 0x223427e847d0066 0x8e00884ed11da)) (q (w 0x27044f78b9d0065 0x72a01fc56d0de6 0x11f457b847f0036 0x6e0fb81fb00b6) (w 0xb5c16789ef0045 0x2704374888105b2 0x11dc3e5856d0de6 0x6a2011c2d50022)))) (q (q (q (w 0x2cf40768041877e 0x3bc02382fd03f6 0x9e413d87b30f42 0x1bc4421802304ea) (w 0x11dc3e5856d0dd6 0x4416a87c509da 0x7c0028007120e 0x106402084828047)) (q (w 0x150c0fb836f03f6 0x10639e84ed0976 0x11c12e85d50fd9 0x162c49387b10502) (w 0x1f4c00a81cf0082 0x221c45d87ff0022 0x270437888430dd6 0x15b437a85d90de6))) (q (q (w 0x15b200ac02f0fc2 0x2af2016c023005a 0x4400d8af70466 0x13b40fb81fb00b6) (w 0x11ac0a980288037 0x7dc01581fb0036 0xe54247401b89da 0x6c01f803308da)) (q (w 0xb3c16982d113de 0x11dc3ff802d002a 0x210c00f80110fa6 0x15b437989c10de2) (w 0x8c00387e1000a 0x214140821e802b 0x249c02e81550b82 0x13b400181f70642)))))) (q (q (q (q (q (w 0x1c0c47e800702fe 0xb542ce87071382 0x1423b8011025a 0xe00a8119003e) (w 0x3d200dc0db0185 0xcdc1fc825504a6 0x8ec0d382650786 0x1c0c47e814f02fe)) (q (w 0xc402980238b3a 0xae44af81c702aa 0x176400182fd0b2a 0x13b4003859d0e12) (w 0x464008812d05aa 0x5400f800508ee 0x11cc0b280228057 0x433b83b909de))) (q (q (w 0x281c12a8253064e 0x69c13283c3066e 0x1c0c0a7817f0476 0xb542ce87071382) (w 0x25a40f3826c8047 0x8c03380290292 0x1641b782fd03f6 0x11dc01582750006)) (q (w 0x4642768543000e 0x7c0028011025a 0x258c0094003802a 0x15243d14011876a) (w 0x227407e896b1206 0x16744b182cf0f8a 0x1ba444086eb0c7e 0x541e28010802b)))) (q (q (q (w 0x15c437488810932 0x1425d8543000e 0x15b2008c003003e 0xe6404e4015802a) (w 0x166400982ef008a 0xf1424c859d0162 0xc0422b84708027 0x10ac5198a6b08da)) (q (w 0x270422e83db07b2 0x1c04383881b0c7e 0x273c1e280130e06 0x7c2a18007002a) (w 0x4400180050976 0xa0413f80b88023 0x2bcc05182c504ba 0x1c00880030fc2))) (q (q (w 0xd6c04883188027 0x10ac519846d0722 0xc5400987d301e2 0x1cf400284bb0e2e) (w 0x270431f86e915e6 0x1bac44383d90de6 0x443f083c50ae2 0x1fb2009c003000e)) (q (w 0xf425a80cf0222 0x64413d87b10ada 0x1c00887e10026 0x552008c003003e) (w 0xf6c49380a3075a 0xb1400686790d2e 0x440bf83c50232 0x19c2006c003000e))))) (q (q (q (q (w 0xe441ad80ab0c02 0x10ac49383150122 0xf6c1ec87171466 0xadc40d863f1382) (w 0xe7438187010e0e 0x12ec006812d12c6 0x5fc1e28119000a 0xe00180070022)) (q (w 0x1606b8a6b01c9 0x41a006c2ab0269 0x1c16282e1003a 0x45c940118006) (w 0x9540cf835306ae 0x1c840128a7301e2 0x1bac45d892f0dd2 0x1ddc03b40018ada))) (q (q (w 0x13fc4bb88310112 0x419980210fb2 0x22ec31f89d91086 0x1f142b686eb0de2) (w 0x165c39087db0fba 0x17da000c03b004a 0x8dc00281730126 0x163e78485045a)) (q (w 0x77c261850500c5 0x66c0df86730202 0x29ac0cf835706aa 0xec00280f104aa) (w 0x276435d88bb0dd2 0x12c37989c10de2 0x1bac320888710c2 0x42b68025078a)))) (q (q (q (w 0x98415c835e800b 0x28c3a185bf1616 0x1bd42ec8005046e 0xec01280010ada) (w 0x29ac1ab801a8003 0x270421582550e26 0x18fc32088fb01e2 0x25ac37586e90de6)) (q (w 0x1f6c3e287d50ada 0x20c19980250e42 0x1600380030b2e 0x15b409c8a5d00fd) (w 0x9c3d080138502 0x12545d487c712d6 0x20c19985b715ba 0x5600380030b2e))) (q (q (w 0x88c055827b05e9 0x139411c81010bfe 0xa6c1aa81bf039a 0x3a418a81230206) (w 0x10b4215815104aa 0x12c43083d907b6 0x18fc32080f10bb2 0x1bac37486f5110e)) (q (w 0xccc01280150ada 0xc00385970106 0x1c0018001000a 0x9c00940158022) (w 0x543f3896b0f56 0x20c19984951752 0x16dc56e80050b2e 0x4400380030002)))))))) (q (q (q (q (w 0xedc18184e08003 0x240c236842b020a 0xccc3ea80f1134a 0x160b788fb0e42) (w 0x2084250896b0f45 0x132c23b80350b12 0x1bcc31f89c1000a 0x1f142b686eb0dd2)) (q (w 0x942cb80070fba 0xc00080af0976 0x56c03f40058022 0x27043f4804308de) (w 0x36411040138de6 0x1f944d2871308da 0x56c03f87a0802b 0x23ec3e3846f01b2))) (q (q (w 0xf6c37989c10dd2 0x6e1e286eb110e 0x6fc24f89ef009d 0x5420b864104aa) (w 0x12c47d863f14d6 0xf6418a83db10c2 0xf14078816f110e 0x10d423b80130036)) (q (w 0x1ba437889d90022 0x15b437586f31382 0x941e28001015e 0xe2009c0050006) (w 0x124c1bc8a9f023e 0x97413084a104fe 0x16242c384f51042 0x4c2658477006a)))) (q (q (q (w 0x1bac44383db0146 0x9400283c50ada 0x600880030002 0x184172845b0011) (w 0xf6c4448484800b 0x1a6a004c0a3030e 0x249c05283070372 0xc541e284030a46)) (q (w 0x552009c3c500f2 0xf14073801300aa 0x93c005802502fe 0x1c23b81d3047a) (w 0x4008812d0006 0x27bc06b80508017 0xca434b86cf14d6 0x13fc07389d306ce))) (q (q (w 0x941e2823b0382 0x8d200ac1d3001e 0xefc2ae852d011e 0x2b7409c83451172) (w 0x1c2db8495096a 0x6e13f8003004a 0x1c4c08b84e90031 0x23f405389d901e2)) (w 0x1a6c34c869d0d2e 0xf1403c8927062e 0x198176 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,254),(2,77380661380311123433472153),(3,213),(4,743175859380854866),(5,231),(6,841824919413302198455559725077),(7,15704457325),(8,187),(9,32644354819864156583567385),(10,631421964218337533031078338619),(11,1585329194328752132),(12,279805582076050300144374194180),(13,16174989481),(16,17114652887),(18,2089050),(26,1148547663124021463),(27,4169315483214024024068),(43,17114521709),(52,17114521753),(65,17114734807),(67,34155032438489284604035076),(83,8457990135502595781144853279506436),(87,17114734827),(93,56630687998019),(100,1032566828707277958140372934660),(115,58829577011277),(119,13691592857),(132,188022595969043),(137,71335294236807155785498735),(149,6937425939292408766006806335643733),(150,12483231802),(167,15436021862),(170,10201530392),(183,23623245903),(191,14228062292),(211,14362280022),(224,16107110512),(233,15704457322),(238,69294386187834501602922393121289633796),(257,7342504655975492619816148031209476),(264,34155142983842989261160452),(285,983045),(294,97318457409704),(295,11275272232),(296,12617851044),(328,107598382784731776127565842),(341,1531270608053313561),(342,1769956439092584452),(349,4169328986866886074372),(383,1747458785141817348),(538,140203504877743),(591,1765473183786131486),(592,12617752729),(603,856754247476720973414834733122),(613,140754603040983),(710,1085497817156747417),(756,15495535255487798001684),(775,3449189),(799,3416411),(801,3219787),(820,3187019),(855,2924865),(874,195720317870121),(903,27985281092),(935,1441214007192395801),(941,34156213174231239150141472),(1037,3449173),(1040,15906726044),(1150,3449175),(1211,1657386792662171689),(1271,2883613),(1289,1558295504352665629),(1318,228705801396262),(1333,2883615),(1390,17181843676),(1426,17181843629),(1444,1950120765219479577),(1492,140754603090095),(1509,1634868794525319216),(1526,1747412050193326098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2102980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x7640d88fd0255 0x10ac2a583510225 0xdc00e86910da6 0x8ec237816f02b6) (w 0x94003817f078a 0x284c5f6401f8006 0x18fc06483db0212 0x1a6434b881b11fa)) (q (w 0x12da011c3c50d36 0xbfc00e86690d22 0x11bc0b7801f02b6 0xdbc279802313de) (w 0x640aa80ef00b6 0x70400a84bb086a 0xf1411d827f0036 0x53c05d8011025a))) (q (q (w 0x69c00180250016 0x6e000800702fe 0x554140858d0009 0x4c56e8b25049a) (w 0x5407385b71752 0x5fc1e2800f03a6 0xc0d38025000e 0x6c1278011025a)) (q (w 0x16000800b029e 0x25dc1ad8643093d 0x3e34886d30856 0x183c47e81090521) (w 0x674526400f801e 0x13a42a28017014e 0x27bc0b783b7001e 0xa040118a6b08da)))) (q (q (q (w 0x2bc0e0801902aa 0x6c12780050976 0x4b4005814f0176 0x69c1e2823b0022) (w 0x94003800102fe 0x2412840058006 0x2f2a004c27f04ba 0x17a2005c203010e)) (q (w 0x3fc15580a91036 0x5bc005400f878a 0x77434b400b94d6 0x2e1e2800b0d32) (w 0xaf4007806902a9 0x13fc073800b02c6 0xf140e0823b03a6 0x1d3a005c025029e))) (q (q (w 0x84415686d50d5e 0x3e1db850b093e 0x1d6c36d82bb1691 0x29ac23a800f12ee) (w 0x3e13b824b02ca 0x12141ed81890019 0x183c40d870f0daa 0x93c007869b0d32)) (q (w 0x484250800902aa 0x132c01a88210b12 0x7040a7812d0016 0x20c01080570022) (w 0x40bf83c50476 0x140018025000e 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2102980 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1073 6),Z2203,Z3420⟩,⟨(R u7 (R u6 Z318 6) 7),(R u91 (R u90 Z1404 90) 91),(R (R u113 Z2537 113) u114 114),Z3713⟩,⟨Z593,(R u1 Z1647 1),Z2808,Z3882⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),(R (R Z3100 u122 122) u123 123),Z3993⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1116 7),Z2265,Z3460⟩,⟨(R (R Z417 u89 89) u105 105),Z1445,Z2639,Z3763⟩,⟨Z633,(R Z1744 u114 114),Z2834,Z3917⟩,⟨(R Z919 u27 27),(R u71 Z1993 71),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4018⟩⟩,⟨⟨(R u6 Z255 6),Z1163,(R (R Z2327 u105 105) u125 125),Z3559⟩,⟨Z481,(R u90 Z1512 90),(R (R Z2721 u49 49) u61 61),Z3808⟩,⟨(R u7 Z691 7),(R u100 Z1834 100),Z2858,Z3939⟩,⟨(R Z976 u52 52),(R Z2061 u112 112),Z3318,Z4045⟩⟩,⟨⟨(R u7 Z286 7),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2427,Z3642⟩,⟨(R Z551 u44 44),(R u91 Z1573 91),Z2757,Z3837⟩,⟨(R u48 Z752 48),Z1886,Z2909,Z3967⟩,⟨Z1022,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3353,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R (R Z2219 u105 105) u123 123),Z3430⟩,⟨(R u71 (R u70 Z344 70) 71),(R u91 Z1411 91),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3721⟩,⟨(R Z602 u5 5),(R u113 (R u65 Z1676 65) 113),Z2812,Z3886⟩,⟨(R u50 Z849 50),(R u70 Z1950 70),(R u126 Z3199 126),Z3998⟩⟩,⟨⟨Z88,(R u7 Z1129 7),Z2294,Z3495⟩,⟨Z434,Z1456,Z2680,Z3778⟩,⟨(R u6 Z647 6),Z1763,Z2838,Z3921⟩,⟨Z931,(R u71 Z2002 71),Z3247,Z4026⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1178 32),Z2362,Z3611⟩,⟨Z504,(R u126 Z1517 126),(R (R Z2726 u49 49) u61 61),Z3823⟩,⟨(R u7 Z703 7),(R u100 Z1848 100),(R (R Z2880 u52 52) u64 64),Z3943⟩,⟨Z986,(R u57 Z2074 57),Z3323,Z4081⟩⟩,⟨⟨(R u71 Z302 71),(R u91 Z1365 91),(R Z2432 u112 112),Z3661⟩,⟨Z556,(R u91 Z1579 91),(R u50 Z2766 50),Z3858⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1900 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3971⟩,⟨Z1035,Z2161,Z3376,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1097 70),(R u100 Z2251 100),Z3436⟩,⟨(R u1 Z373 1),Z1421,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3737⟩,⟨Z619,Z1693,Z2818,Z3901⟩,⟨(R u90 Z873 90),(R u7 Z1962 7),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4006⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1146 71),(R (R Z2301 u46 46) u61 61),Z3509⟩,⟨(R u90 Z453 90),(R (R Z1477 u89 89) u125 125),(R u100 Z2690 100),Z3784⟩,⟨(R u70 Z667 70),(R u100 Z1777 100),Z2843,Z3929⟩,⟨(R u91 Z942 91),Z2011,(R (R Z3260 u123 123) u125 125),Z4031⟩⟩,⟨⟨(R u70 Z271 70),(R Z1215 u96 96),(R u126 Z2374 126),Z3616⟩,⟨(R u91 Z516 91),(R u32 Z1536 32),(R u113 Z2733 113),Z3827⟩,⟨(R u71 Z726 71),Z1852,(R (R Z2885 u52 52) u64 64),Z3951⟩,⟨Z1001,(R u57 Z2081 57),Z3331,Z4087⟩⟩,⟨⟨(R u71 Z310 71),(R (R u91 Z1373 91) u123 123),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3670⟩,⟨Z569,(R u32 Z1595 32),Z2783,Z3862⟩,⟨(R u1 Z798 1),(R u6 Z1912 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3977⟩,⟨Z1048,(R (R Z2168 u105 105) u122 122),Z3384,Z4135⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1103 70),(R u100 Z2258 100),Z3445⟩,⟨(R u1 Z385 1),Z1433,(R u113 Z2623 113),Z3759⟩,⟨(R Z628 u69 69),(R Z1715 u36 36),Z2823,Z3905⟩,⟨Z898,(R u7 Z1974 7),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4010⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1153 71),Z2317,Z3521⟩,⟨(R u90 Z466 90),Z1481,(R Z2695 u114 114),Z3801⟩,⟨(R u70 Z677 70),Z1789,Z2850,Z3933⟩,⟨Z963,(R Z2034 u36 36),Z3295,Z4039⟩⟩,⟨⟨(R u70 Z278 70),(R u90 Z1307 90),Z2421,Z3620⟩,⟨Z528,(R u32 Z1544 32),(R u113 Z2745 113),Z3831⟩,⟨(R u71 Z732 71),(R Z1874 u5 5),Z2899,Z3959⟩,⟨Z1006,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3339,Z4117⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1393 32),(R u121 (R u113 Z2528 113) 121),Z3707⟩,⟨Z578,(R (R u32 Z1611 32) u64 64),(R u126 Z2794 126),Z3868⟩,⟨(R u1 Z809 1),(R u70 Z1935 70),Z3096,Z3981⟩,⟨Z1057,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3390,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4159,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1074 6),Z2205,Z3422⟩,⟨(R u7 (R u6 Z319 6) 7),(R u91 (R u90 Z1405 90) 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3716⟩,⟨Z596,(R u1 Z1653 1),Z2809,Z3883⟩,⟨(R u113 (R u65 Z834 65) 113),(R u70 Z1946 70),(R (R Z3101 u122 122) u123 123),Z3994⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1120 7),(R u100 Z2269 100),Z3467⟩,⟨Z421,(R Z1451 u61 61),(R Z2645 u123 123),Z3764⟩,⟨(R u6 Z638 6),Z1746,Z2835,Z3918⟩,⟨(R Z924 u27 27),(R u71 Z1997 71),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4021⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1168 32),(R (R Z2328 u105 105) u125 125),Z3591⟩,⟨(R Z495 u27 27),(R u90 Z1513 90),(R (R Z2722 u49 49) u61 61),Z3816⟩,⟨(R u7 Z694 7),(R u100 Z1839 100),Z2859,Z3940⟩,⟨(R Z977 u52 52),(R u57 Z2067 57),Z3319,Z4047⟩⟩,⟨⟨(R u7 Z287 7),(R (R u90 Z1321 90) u122 122),(R Z2429 u112 112),Z3644⟩,⟨(R Z552 u44 44),Z1575,(R u50 Z2759 50),Z3839⟩,⟨(R u48 (R u32 Z755 32) 48),Z1889,Z2910,Z3968⟩,⟨(R Z1025 u5 5),Z2154,Z3372,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R (R Z2220 u105 105) u123 123),Z3432⟩,⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1415 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3722⟩,⟨Z613,(R u65 Z1679 65),Z2813,Z3896⟩,⟨(R u50 Z858 50),(R u70 Z1951 70),(R u126 Z3200 126),Z4003⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1130 7),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3496⟩,⟨(R Z442 u26 26),Z1457,(R u100 Z2681 100),Z3780⟩,⟨(R u6 Z650 6),(R Z1768 u36 36),Z2839,Z3922⟩,⟨(R u91 Z933 91),(R u71 Z2003 71),Z3257,Z4027⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1181 32),(R u126 Z2363 126),Z3613⟩,⟨(R u91 Z506 91),(R u126 (R u90 Z1525 90) 126),(R u113 Z2727 113),Z3824⟩,⟨(R Z709 u47 47),(R u100 Z1849 100),(R (R Z2881 u52 52) u64 64),Z3944⟩,⟨Z998,(R u57 Z2076 57),Z3325,Z4084⟩⟩,⟨⟨(R u71 Z303 71),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2433 u112 112),Z3663⟩,⟨Z557,(R Z1584 u96 96),(R Z2777 u62 62),Z3859⟩,⟨(R (R Z791 u96 96) u112 112),(R Z1901 u69 69),Z3052,Z3972⟩,⟨Z1039,(R (R Z2164 u105 105) u122 122),Z3378,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1099 70),Z2252,Z3437⟩,⟨(R u1 Z376 1),Z1428,(R (R Z2617 u49 49) u52 52),Z3739⟩,⟨Z622,Z1698,Z2819,Z3902⟩,⟨(R u90 Z876 90),(R u7 Z1965 7),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4007⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1148 71),(R (R Z2302 u47 47) u61 61),Z3510⟩,⟨(R u90 Z457 90),(R Z1478 u125 125),Z2691,Z3786⟩,⟨(R u70 Z668 70),(R u100 Z1778 100),Z2846,Z3930⟩,⟨Z947,(R u48 Z2013 48),(R (R Z3263 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R u70 Z272 70),(R u57 Z1234 57),(R Z2377 u112 112),Z3617⟩,⟨(R u91 Z519 91),(R u32 Z1537 32),Z2736,Z3828⟩,⟨(R u71 Z727 71),Z1860,Z2887,Z3952⟩,⟨Z1002,(R u57 Z2083 57),Z3333,Z4089⟩⟩,⟨⟨(R u71 Z311 71),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3689⟩,⟨Z574,(R u32 Z1608 32),(R u126 Z2787 126),Z3863⟩,⟨(R u1 Z800 1),(R u6 Z1915 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3978⟩,⟨(R Z1051 u69 69),(R Z2169 u122 122),Z3385,Z4136⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1105,Z2259,Z3446⟩,⟨(R u65 Z396 65),Z1434,(R u113 Z2624 113),Z3760⟩,⟨(R Z630 u69 69),(R u100 Z1721 100),Z2824,Z3906⟩,⟨Z902,(R u7 Z1977 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4013⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1155 71),(R (R Z2323 u105 105) u125 125),Z3531⟩,⟨Z469,(R u32 Z1483 32),Z2700,Z3803⟩,⟨(R u70 Z679 70),Z1798,Z2855,Z3934⟩,⟨(R Z973 u52 52),(R u100 Z2038 100),(R u126 Z3301 126),Z4042⟩⟩,⟨⟨(R u70 Z279 70),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2422,Z3632⟩,⟨Z532,(R Z1560 u27 27),(R Z2750 u125 125),Z3832⟩,⟨Z739,(R Z1875 u5 5),Z2902,Z3960⟩,⟨Z1008,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3341,Z4118⟩⟩,⟨⟨Z315,(R u32 Z1394 32),(R u121 (R u113 Z2529 113) 121),Z3708⟩,⟨Z579,(R (R u32 Z1612 32) u64 64),(R Z2802 u114 114),Z3875⟩,⟨(R u65 Z821 65),(R u70 Z1938 70),Z3097,Z3982⟩,⟨(R u6 Z1060 6),(R (R Z2194 u44 44) u59 59),Z3412,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4161,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),Z2214,Z3424⟩,⟨(R u71 (R u70 Z342 70) 71),(R u91 Z1409 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨Z599,(R u65 Z1670 65),Z2810,Z3884⟩,⟨(R u113 (R u65 Z837 65) 113),(R u70 Z1947 70),(R (R Z3102 u122 122) u123 123),Z3995⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1122 7),(R Z2272 u112 112),Z3488⟩,⟨Z425,(R Z1452 u61 61),Z2678,Z3775⟩,⟨(R u6 Z641 6),Z1758,Z2836,Z3919⟩,⟨(R u91 Z926 91),(R u71 Z1999 71),Z3245,Z4022⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1172 32),Z2360,Z3602⟩,⟨(R Z500 u27 27),(R u126 (R u90 Z1514 90) 126),(R Z2724 u61 61),Z3817⟩,⟨(R u7 Z697 7),(R u100 Z1846 100),Z2862,Z3941⟩,⟨Z980,(R u57 Z2070 57),Z3320,Z4079⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u91 Z1353 91),(R Z2430 u112 112),Z3645⟩,⟨(R Z553 u44 44),Z1576,(R u50 Z2760 50),Z3840⟩,⟨(R u48 (R u32 Z758 32) 48),Z1892,Z2911,Z3969⟩,⟨Z1032,Z2156,Z3373,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1093 70),(R Z2221 u123 123),Z3433⟩,⟨Z368,(R u90 Z1416 90),Z2594,Z3733⟩,⟨Z616,(R u113 (R u65 Z1682 65) 113),Z2814,Z3897⟩,⟨(R Z866 u26 26),Z1952,(R u126 Z3204 126),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1132,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3500⟩,⟨(R u90 Z450 90),Z1462,Z2682,Z3782⟩,⟨(R Z656 u46 46),(R Z1769 u36 36),Z2840,Z3927⟩,⟨(R u91 Z935 91),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),Z4028⟩⟩,⟨⟨(R u6 Z263 6),(R Z1210 u96 96),(R u126 Z2365 126),Z3614⟩,⟨(R u91 Z510 91),(R u126 (R u90 Z1526 90) 126),Z2729,Z3825⟩,⟨(R u71 Z721 71),(R u100 Z1850 100),(R Z2883 u64 64),Z3945⟩,⟨Z999,(R u57 Z2078 57),Z3327,Z4085⟩⟩,⟨⟨(R u71 Z308 71),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3665⟩,⟨Z561,(R u32 Z1590 32),(R u126 Z2781 126),Z3860⟩,⟨Z792,(R Z1903 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3973⟩,⟨Z1041,(R (R Z2166 u105 105) u122 122),Z3380,Z4131⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1100 70),Z2253,Z3441⟩,⟨(R u1 Z379 1),Z1430,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3756⟩,⟨Z625,(R u50 Z1701 50),Z2820,Z3903⟩,⟨(R u90 Z882 90),(R u7 Z1968 7),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4008⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1150 71),Z2304,Z3512⟩,⟨(R u90 Z459 90),(R (R Z1479 u89 89) u125 125),(R u100 Z2692 100),Z3787⟩,⟨(R u70 Z670 70),(R u100 Z1780 100),Z2847,Z3931⟩,⟨Z951,(R u48 Z2019 48),(R u126 Z3291 126),Z4037⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1235 57),Z2419,Z3618⟩,⟨Z522,(R u32 Z1538 32),(R u113 Z2738 113),Z3829⟩,⟨(R u71 Z729 71),Z1866,Z2890,Z3957⟩,⟨Z1003,Z2117,Z3335,Z4113⟩⟩,⟨⟨(R u71 Z312 71),Z1375,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3690⟩,⟨Z575,(R (R u32 Z1609 32) u64 64),(R u126 Z2788 126),Z3864⟩,⟨(R u1 Z804 1),(R u6 Z1918 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3979⟩,⟨(R Z1053 u69 69),Z2170,Z3386,Z4137⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1110,(R u100 Z2263 100),Z3454⟩,⟨(R u65 Z399 65),Z1439,(R u113 Z2632 113),Z3761⟩,⟨(R Z631 u69 69),Z1724,Z2829,Z3911⟩,⟨Z905,(R u71 Z1988 71),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4014⟩⟩,⟨⟨(R u100 Z187 100),(R u71 Z1156 71),(R (R Z2325 u105 105) u125 125),Z3539⟩,⟨Z474,(R u32 Z1484 32),Z2703,Z3805⟩,⟨Z682,(R u100 Z1828 100),Z2856,Z3937⟩,⟨(R Z974 u52 52),(R u100 Z2043 100),(R (R Z3315 u96 96) u112 112),Z4043⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2424,Z3639⟩,⟨Z533,(R u91 Z1571 91),Z2753,Z3833⟩,⟨(R u48 Z746 48),Z1880,Z2906,Z3961⟩,⟨Z1013,(R (R Z2141 u44 44) u58 58),Z3351,Z4119⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1395,(R u121 (R u113 Z2531 113) 121),Z3710⟩,⟨Z580,(R (R u32 Z1613 32) u64 64),Z2806,Z3880⟩,⟨(R u65 Z824 65),(R u70 Z1940 70),Z3098,Z3987⟩,⟨(R u6 Z1069 6),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3413,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4162,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1079,(R (R Z2217 u105 105) u123 123),Z3427⟩,⟨(R u71 (R u70 Z343 70) 71),(R u91 Z1410 91),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3719⟩,⟨(R Z601 u5 5),(R u65 Z1673 65),Z2811,Z3885⟩,⟨Z845,(R u70 Z1949 70),(R u126 Z3198 126),Z3996⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1127 7),Z2276,Z3489⟩,⟨Z428,(R Z1454 u61 61),(R u100 Z2679 100),Z3776⟩,⟨(R u6 Z644 6),Z1760,Z2837,Z3920⟩,⟨(R u91 Z929 91),(R u71 Z2000 71),Z3246,Z4023⟩⟩,⟨⟨(R u6 Z259 6),(R u32 Z1174 32),(R u126 Z2361 126),Z3610⟩,⟨(R u91 Z503 91),(R u126 Z1516 126),(R (R Z2725 u49 49) u61 61),Z3821⟩,⟨(R u7 Z700 7),(R u100 Z1847 100),Z2869,Z3942⟩,⟨Z981,(R u57 Z2072 57),Z3321,Z4080⟩⟩,⟨⟨(R u71 Z301 71),(R u91 Z1354 91),(R Z2431 u112 112),Z3651⟩,⟨Z555,(R u91 Z1578 91),(R u50 Z2765 50),Z3854⟩,⟨(R (R Z789 u96 96) u112 112),Z1895,(R u57 Z2928 57),Z3970⟩,⟨Z1034,Z2158,Z3375,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1095 70),(R (R Z2222 u105 105) u123 123),Z3434⟩,⟨(R u1 Z370 1),(R u90 Z1417 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3735⟩,⟨Z618,(R u113 (R u65 Z1685 65) 113),Z2817,Z3900⟩,⟨Z872,Z1958,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4005⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1144 71),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3501⟩,⟨Z451,(R (R Z1476 u89 89) u125 125),(R u100 Z2683 100),Z3783⟩,⟨(R u70 Z664 70),(R u100 Z1774 100),Z2841,Z3928⟩,⟨(R u91 Z939 91),Z2005,(R (R Z3259 u123 123) u125 125),Z4029⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1213 u96 96),(R u126 Z2372 126),Z3615⟩,⟨(R u91 Z512 91),Z1534,(R u113 Z2732 113),Z3826⟩,⟨(R u71 Z723 71),(R u100 Z1851 100),(R (R Z2884 u52 52) u64 64),Z3946⟩,⟨Z1000,(R u57 Z2080 57),Z3328,Z4086⟩⟩,⟨⟨(R u71 Z309 71),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3666⟩,⟨Z567,(R u32 Z1593 32),Z2782,Z3861⟩,⟨(R u1 Z795 1),Z1905,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3974⟩,⟨Z1045,(R (R Z2167 u105 105) u122 122),Z3382,Z4134⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1102 70),(R u100 Z2257 100),Z3443⟩,⟨(R u1 Z382 1),Z1431,(R (R Z2620 u49 49) u59 59),Z3758⟩,⟨(R Z627 u69 69),(R u50 Z1710 50),Z2821,Z3904⟩,⟨(R Z894 u114 114),(R u7 Z1971 7),Z3211,Z4009⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1152 71),Z2306,Z3517⟩,⟨(R u90 Z463 90),(R (R Z1480 u89 89) u125 125),(R u100 Z2693 100),Z3789⟩,⟨(R u70 Z676 70),Z1786,Z2849,Z3932⟩,⟨Z952,(R u48 Z2025 48),(R u126 Z3292 126),Z4038⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1237 u26 26) u27 27),Z2420,Z3619⟩,⟨Z527,(R u32 Z1543 32),(R u113 Z2739 113),Z3830⟩,⟨(R u71 Z730 71),Z1869,Z2896,Z3958⟩,⟨Z1004,Z2126,Z3337,Z4114⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1392 32),(R u121 (R u113 Z2525 113) 121),Z3696⟩,⟨Z577,(R (R u32 Z1610 32) u64 64),(R u126 Z2793 126),Z3866⟩,⟨(R u1 Z806 1),(R u6 Z1921 6),Z3095,Z3980⟩,⟨(R Z1055 u69 69),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3388,Z4139⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1113 7),(R u100 Z2264 100),Z3456⟩,⟨(R u65 Z405 65),Z1440,(R u113 Z2636 113),Z3762⟩,⟨(R Z632 u69 69),(R u100 Z1730 100),Z2831,Z3912⟩,⟨Z911,(R u71 Z1991 71),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4015⟩⟩,⟨⟨Z188,Z1158,(R Z2326 u125 125),Z3557⟩,⟨Z478,(R (R Z1506 u26 26) u62 62),Z2710,Z3806⟩,⟨Z686,(R u100 Z1833 100),Z2857,Z3938⟩,⟨(R Z975 u52 52),(R u100 Z2049 100),Z3317,Z4044⟩⟩,⟨⟨(R u7 Z285 7),(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2425,Z3641⟩,⟨(R Z550 u44 44),(R u91 Z1572 91),(R u50 Z2754 50),Z3835⟩,⟨(R u48 (R u32 Z749 32) 48),Z1883,Z2908,Z3962⟩,⟨Z1019,(R (R Z2142 u46 46) u58 58),Z3352,Z4120⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u91 (R u90 Z1403 90) 91),(R u121 (R u113 Z2532 113) 121),Z3712⟩,⟨Z590,(R u1 Z1644 1),Z2807,Z3881⟩,⟨(R u113 (R u65 Z828 65) 113),(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123),Z3988⟩,⟨(R u6 Z1071 6),Z2201,Z3417,Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
