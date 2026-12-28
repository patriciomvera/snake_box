import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10200743953) (lf 286725) (lf 286725)) (lf 8560118009301034123400) (lf 16040730831) (lf 16712007864)) (node (node (lf 1187977) (lf 16107651130) (lf 1187977) (lf 1187977)) (lf 20670021652) (lf 1117012018962530456) (lf 3490073)) (node (lf 1261025489527685128) (lf 34638576148511) (lf 7181459491) (lf 3473749)) (node (lf 14966579351) (lf 44535120453701) (lf 1941613) (lf 3473791))) (node (node (node (lf 1105927) (lf 15436226662) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 1080978823360118928) (lf 140203773386943)) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (lf 855785096552530070) (lf 999920078253801626) (lf 3522857)) (node (lf 50031738724379) (lf 1144019320927797406) (lf 1612345298024710182) (lf 3318163)) (node (lf 6644129827) (lf 119311039013001) (lf 69826438324303) (lf 12483338298))) (node (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 990910679573217476) (lf 3482023)) (node (node (lf 954848892909928580) (lf 139653412798566) (lf 954848892909928580) (lf 954848892909928580)) (lf 105016045559979) (lf 14832853149) (lf 3522871)) (node (lf 6241361947) (lf 46734143692867) (lf 132506789404841) (lf 3359083)) (node (lf 56628540153895) (lf 119860593524939) (lf 131407411994799) (lf 16644087928))) (node (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 999917878962176198) (lf 3211535)) (node (lf 118207768879251) (lf 499757) (lf 6241787937) (lf 3162439)) (node (lf 1302559) (lf 56630151028807) (lf 13355938164705535475754) (lf 3539315)) (node (lf 26940786663461) (lf 14832771277) (lf 1085498367650955440) (lf 14227767303)))) (node (node (node (node (lf 1204357) (lf 12215001142) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 14966972615) (lf 15906611389)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 170428463505446) (lf 190221686366282) (lf 3244315)) (node (lf 119307817394327) (lf 96114251522628260181950494) (lf 7315677221) (lf 3408215)) (node (lf 2214846489) (lf 1477224663142154308) (lf 16175177963) (lf 1089543))) (node (node (node (lf 581639) (lf 1966225) (lf 581639) (lf 581639)) (lf 7315234853) (lf 14698602707) (lf 140203706269886)) (node (node (lf 1677893651) (lf 128657222615126) (lf 1677893651) (lf 1677893651)) (lf 101717107875993) (lf 6241869909) (lf 3260721)) (node (lf 10404368998033204142098) (lf 4094042145) (lf 128108608643239) (lf 3490145)) (node (lf 2751766563) (lf 8560262138234951729288) (lf 13503516619794991923246) (lf 14228168788))) (node (node (node (lf 9887797121271134814212) (lf 139648178307096) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 990910679573102740) (lf 3178761)) (node (node (lf 47830433718291) (lf 16644964472) (lf 47830433718291) (lf 47830433718291)) (lf 105015911211163) (lf 122610245099727) (lf 3522875)) (node (lf 6241361941) (lf 46734412161093) (lf 136905372803273) (lf 3178861)) (node (lf 88858040197222780681601030) (lf 7315497035) (lf 140203773452463) (lf 1105937))) (node (node (node (lf 1302663) (lf 119858981978166) (lf 1302663) (lf 1302663)) (lf 3288703017) (lf 119311441764553) (lf 3326223)) (node (lf 100615985488019) (lf 103916332482716) (lf 193520221159456) (lf 3375433)) (node (lf 2080595991) (lf 56630687948871) (lf 131407546245291) (lf 3424633)) (node (lf 1333088032240467976) (lf 15906611405) (lf 1859763) (lf 14630469639)))) (node (node (node (node (lf 73733) (lf 13422960712) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 1712209) (lf 15839494332)) (node (node (lf 1234000593027235859) (lf 16107765832) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015777091763) (lf 190221619118106) (lf 3211559)) (node (lf 119309428007061) (lf 140200551866543) (lf 195719646969892) (lf 3539287)) (node (lf 270365) (lf 119310502125765) (lf 15906726061) (lf 1187973))) (node (node (node (lf 1630343) (lf 17046839422) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 51132995510293) (lf 3219847)) (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (lf 101717040758936) (lf 51133398294557) (lf 3473717)) (node (lf 120407194820755) (lf 175926021586976) (lf 127008828350631) (lf 3424613)) (node (lf 335909) (lf 58829979623499) (lf 132507192090799) (lf 14630821978))) (node (node (node (lf 1286277) (lf 116559507521576) (lf 1286277) (lf 1286277)) (lf 11879702695) (lf 188022327394326) (lf 3326217)) (node (lf 47830836371475) (lf 846779546229620890) (lf 140202699612319) (lf 3408193)) (node (lf 12684861595) (lf 97926090784102505085681668) (lf 1117024664621465800) (lf 3309935)) (node (lf 100617059377319) (lf 6241755205) (lf 132507192107241) (lf 11274616839))) (node (node (node (lf 1695903) (lf 136351656640566) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 119311441666201) (lf 3227925)) (node (lf 7895918115861830975622) (lf 4228341791) (lf 843875) (lf 3342667)) (node (lf 10805829787) (lf 127007486189767) (lf 131407411962027) (lf 3539321)) (node (lf 101716168335497) (lf 5436465223) (lf 3080313) (lf 15704342535)))) (node (node (node (node (lf 1122437) (lf 14362484822) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 12396576851988690042896) (lf 25636626494)) (node (node (lf 14161191059) (lf 119860995244116) (lf 14161191059) (lf 14161191059)) (lf 101717107859607) (lf 122610245066907) (lf 3408169)) (node (lf 7969822186296669536392) (lf 860289795624386718) (lf 61029808365639) (lf 3490139)) (node (lf 88521156264080) (lf 119310502125705) (lf 1957999) (lf 11275378728))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 1531274456545656852) (lf 3326211)) (node (node (lf 117108257235091) (lf 139652607492186) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 121510733455565) (lf 3408183)) (node (lf 981871590655615122) (lf 6644359235) (lf 1071984270166769830) (lf 3359079)) (node (lf 30239321546787) (lf 12175328519692063703115) (lf 140203907735759) (lf 15704563818))) (node (node (node (lf 1679517) (lf 128654135607336) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 122610110881991) (lf 3260685)) (node (lf 84023517438318590189256710) (lf 4094124077) (lf 1004422578034032798) (lf 3522881)) (node (lf 14832378013) (lf 1630279) (lf 1117024664621220008) (lf 3391859)) (node (lf 819750800968704134) (lf 13758980293) (lf 1085498367919587536) (lf 12482723847))) (node (node (node (lf 139273) (lf 117660227125306) (lf 139273) (lf 139273)) (lf 12550824083) (lf 136903762026649) (lf 3277079)) (node (lf 18143619768341) (lf 8523341879) (lf 7181492323) (lf 3342673)) (node (lf 10671579287) (lf 1035941177416278150) (lf 1071986469458690218) (lf 3359103)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 3080313) (lf 16643981319))))) (node (node (node (node (node (lf 286739) (lf 10201735192) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 13893198023) (lf 16711876792)) (node (node (lf 1319057) (lf 136351925076026) (lf 1319057) (lf 1319057)) (lf 20669825044) (lf 1117012018962432152) (lf 3522841)) (node (lf 1261025489527668744) (lf 69823216705591) (lf 15772475619) (lf 3490133)) (node (lf 14966841503) (lf 40136939708425) (lf 7315742797) (lf 3506559))) (node (node (node (lf 73735) (lf 15704342545) (lf 73735) (lf 73735)) (lf 3288703013) (lf 14430150867) (lf 17114710238)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 990912328639266970) (lf 3260715)) (node (lf 50031738740763) (lf 4228358193) (lf 1612349146650951718) (lf 3375457)) (node (lf 10699552938607316860963) (lf 8560262142083443769540) (lf 69826438324271) (lf 13422362629))) (node (node (node (lf 368669) (lf 128653061865496) (lf 368669) (lf 368669)) (lf 3288719399) (lf 990910679573217428) (lf 3514795)) (node (node (lf 954848893111279748) (lf 16108044394) (lf 954848893111279748) (lf 954848893111279748)) (lf 105016045559963) (lf 14832804045) (lf 3359035)) (node (lf 2214830101) (lf 4899512387) (lf 136904835915977) (lf 3391851)) (node (lf 30239724199971) (lf 128656686547147) (lf 140203773485263) (lf 17046683653))) (node (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 999917878962176150) (lf 3244303)) (node (lf 100615985504407) (lf 499741) (lf 23623073872) (lf 3211591)) (node (lf 2214846491) (lf 56630687899719) (lf 13355938164155175485482) (lf 3252619)) (node (lf 22542605918217) (lf 15906513101) (lf 1085497268139327664) (lf 14228185172)))) (node (node (node (node (lf 1204359) (lf 12482723857) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 16040714439) (lf 1933532)) (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (lf 170428463505430) (lf 1558296054712582170) (lf 3277083)) (node (lf 101715094462601) (lf 105015911309487) (lf 6644342821) (lf 3424599)) (node (lf 2214846489) (lf 1477220814650114056) (lf 132507057873101) (lf 1106053))) (node (node (node (lf 1122439) (lf 16643981329) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 14430134419) (lf 3162371)) (node (node (lf 46730922074131) (lf 16107880534) (lf 46730922074131) (lf 46730922074131)) (lf 136901614297257) (lf 6241869901) (lf 3375413)) (node (lf 102814874558611) (lf 175926021685296) (lf 131407277777095) (lf 3514795)) (node (lf 303139) (lf 8560262142083443769480) (lf 132507192090855) (lf 14362001413))) (node (node (node (lf 1286289) (lf 100066832859176) (lf 1286289) (lf 1286289)) (lf 7449468967) (lf 1761367) (lf 3211529)) (node (node (lf 30238650343447) (lf 17047617662) (lf 30238650343447) (lf 30238650343447)) (lf 855787295844221098) (lf 140202699612375) (lf 3309887)) (node (lf 6241624093) (lf 5167980613) (lf 136905372803241) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 8855513644349823500462) (lf 1187975))) (node (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 11215841098488869093392) (lf 136903762043093) (lf 3490067)) (node (lf 118209782145171) (lf 1564735) (lf 23622975520) (lf 3424585)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 130307900334283) (lf 3449251)) (node (lf 1333091880732508168) (lf 8707854109071898132676) (lf 1728691) (lf 14630838362)))) (node (node (node (node (lf 172037) (lf 14227767313) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 5436465229) (lf 2089087)) (node (node (lf 10134659219) (lf 136352864600136) (lf 10134659219) (lf 10134659219)) (lf 101717107957927) (lf 122610379350227) (lf 3227943)) (node (lf 6789122479188201341064) (lf 140200551866527) (lf 1603340847549022244) (lf 3359067)) (node (lf 270361) (lf 119311039013063) (lf 16175177933) (lf 10200743941))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 186923151433796) (lf 3227907)) (node (node (lf 5704458261) (lf 128657491050586) (lf 5704458261) (lf 5704458261)) (lf 136351858475176) (lf 6241820749) (lf 3506485)) (node (lf 120409073901723) (lf 175925887369248) (lf 1071984270166999238) (lf 3457381)) (node (lf 368677) (lf 58829979639883) (lf 140203907735783) (lf 15435874309))) (node (node (node (lf 1417349) (lf 117659019165736) (lf 1417349) (lf 1417349)) (lf 12819243183) (lf 188022327394326) (lf 3178765)) (node (lf 47832446984211) (lf 855786745484361882) (lf 140202699579599) (lf 3440961)) (node (lf 14832345243) (lf 117111747322053) (lf 1117024664621465768) (lf 3342703)) (node (lf 127005338443943) (lf 7315497029) (lf 132507192107217) (lf 11275395112))) (node (node (node (lf 1695919) (lf 139650191573046) (lf 1695919) (lf 1695919)) (lf 1080961229026328720) (lf 136903762043033) (lf 3277077)) (node (lf 7896026205551489900678) (lf 8523341883) (lf 876643) (lf 3178833)) (node (lf 10805829783) (lf 127008023060679) (lf 131407411765419) (lf 3187075)) (node (lf 128105521160359) (lf 7449747535) (lf 3080313) (lf 15704580202)))) (node (node (node (node (lf 1220741) (lf 14630469649) (lf 1220741) (lf 1220741)) (lf 102266259734699) (lf 132505178595529) (lf 210015244632126)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 105015642841255) (lf 122610245001371) (lf 3424553)) (node (lf 7969822190145161576584) (lf 1144019321196298414) (lf 61029808136231) (lf 3539291)) (node (lf 2617548835) (lf 119311039013061) (lf 69826438324327) (lf 12214255621))) (node (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 121510330785941) (lf 3350935)) (node (node (lf 117108525670547) (lf 128658296356966) (lf 117108525670547) (lf 117108525670547)) (lf 1414164371881812010) (lf 14832853205) (lf 3424567)) (node (lf 1286173) (lf 6644392003) (lf 1071983720075411622) (lf 3408231)) (node (lf 56627600613411) (lf 120410416455883) (lf 140203907735727) (lf 1966085))) (node (node (node (lf 1679533) (lf 16107503656) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 122610110881943) (lf 3293453)) (node (lf 84023517546408279781031942) (lf 4094124061) (lf 1144036915530088606) (lf 3547567)) (node (lf 12684861589) (lf 47833655337027) (lf 1925227) (lf 3424627)) (node (lf 1035923583082487942) (lf 14832738507) (lf 1085498367919587504) (lf 12483354682))) (node (node (node (lf 270353) (lf 119859250413626) (lf 270353) (lf 270353)) (lf 102266796662930) (lf 136903761928345) (lf 3375385)) (node (lf 13745439023113) (lf 8523341871) (lf 6913024067) (lf 3375445)) (node (lf 12819095707) (lf 1035945575462789254) (lf 1071986469458493610) (lf 3383707)) (node (lf 8560118009301034123428) (lf 14027448523) (lf 3080313) (lf 16644104312))))) (node (node (node (node (node (lf 548883) (lf 11274616849) (lf 548883) (lf 548883)) (lf 1400875) (lf 14966972619) (lf 136904768684216)) (node (node (lf 1450129) (lf 139650460008506) (lf 1450129) (lf 1450129)) (lf 169328817504276) (lf 1117012018828214424) (lf 3162395)) (node (lf 101715094462613) (lf 69823216705583) (lf 15705358563) (lf 3539285)) (node (lf 8191210140627843104918) (lf 44535120453641) (lf 7315742765) (lf 3539327))) (node (node (node (lf 188423) (lf 15704662122) (lf 188423) (lf 188423)) (lf 7315267629) (lf 14698586323) (lf 17114710206)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552431766) (lf 999919527894007962) (lf 3309867)) (node (lf 50031738707987) (lf 4228358177) (lf 131407277777123) (lf 3408225)) (node (lf 1351717) (lf 7969930299079227113608) (lf 69826438291535) (lf 13422862408))) (node (node (node (lf 630813) (lf 16107372568) (lf 630813) (lf 630813)) (lf 4228259887) (lf 972894631594852500) (lf 3547567)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 103916399583387) (lf 14832803997) (lf 3391803)) (node (lf 6241394717) (lf 46734412128323) (lf 136904835915945) (lf 3441003)) (node (lf 56628540137507) (lf 1679437) (lf 140203773485231) (lf 17046741118))) (node (node (node (lf 1433745) (lf 116560447045686) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 972895731106496662) (lf 3260687)) (node (lf 118208171548823) (lf 12685107373) (lf 193520221159456) (lf 3227975)) (node (lf 2214846487) (lf 47834057990211) (lf 131407546245347) (lf 3375481)) (node (lf 26940786663433) (lf 14832738501) (lf 3031138) (lf 14362001415)))) (node (node (node (node (lf 9798992004) (lf 12483436602) (lf 9798992004) (lf 9798992004)) (lf 58827831861283) (lf 16040845519) (lf 1933500)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 170427993604118) (lf 190221686366234) (lf 3408159)) (node (lf 119307280507017) (lf 105015911309471) (lf 195720318304324) (lf 3473751)) (node (lf 270367) (lf 1477224663142154248) (lf 132507057873069) (lf 1187845))) (node (node (node (lf 1237127) (lf 16644186232) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 14698569875) (lf 3187075)) (node (node (lf 5704425491) (lf 136353804124246) (lf 5704425491) (lf 5704425491)) (lf 136901614297241) (lf 6241869853) (lf 3391797)) (node (lf 120409073885339) (lf 175926021685280) (lf 131407277777063) (lf 3375461)) (node (lf 3020234789) (lf 8560262142083443753096) (lf 140203907735787) (lf 14362386518))) (node (node (node (lf 1417361) (lf 102265856147496) (lf 1417361) (lf 1417361)) (lf 7449600047) (lf 22951944262) (lf 3227913)) (node (node (lf 47830836387863) (lf 139654620758136) (lf 47830836387863) (lf 47830836387863)) (lf 855787295844221082) (lf 122610245099679) (lf 3350935)) (node (lf 10805813403) (lf 5704851525) (lf 132506789159081) (lf 3342701)) (node (lf 88859811120685952419553286) (lf 6241787981) (lf 9372026984762365821102) (lf 10200743943))) (node (node (node (lf 1695879) (lf 128655075131446) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 119311441764505) (lf 3178773)) (node (lf 118209782210711) (lf 4228341815) (lf 193520221159456) (lf 3457353)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 130307900334251) (lf 3473785)) (node (lf 1333091880732491784) (lf 1695823) (lf 15168323762) (lf 15435874311)))) (node (node (node (node (lf 303109) (lf 14228267092) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 5436465225) (lf 25636626542)) (node (node (lf 10403094675) (lf 139651399532616) (lf 10403094675) (lf 10403094675)) (lf 105015777091751) (lf 122610379350219) (lf 3309863)) (node (lf 7969714099905612644488) (lf 140200551833775) (lf 195720318058532) (lf 3391835)) (node (lf 88521290514576) (lf 114912455614601) (lf 16175177901) (lf 10201636888))) (node (node (node (lf 79790579942186610048679940) (lf 100065759117336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 186923151433748) (lf 3252619)) (node (node (lf 5704491029) (lf 16107913306) (lf 5704491029) (lf 5704491029)) (lf 136351858475160) (lf 6241820701) (lf 3522869)) (node (lf 120409073868947) (lf 4765294659) (lf 1071984270166999206) (lf 3506533)) (node (lf 11544076420) (lf 58829979607107) (lf 132507192058063) (lf 15436128358))) (node (node (node (lf 1679493) (lf 119858042454056) (lf 1679493) (lf 1679493)) (lf 16040468655) (lf 122610110882003) (lf 3195149)) (node (lf 47832447049751) (lf 1548349) (lf 140202699579551) (lf 3473729)) (node (lf 10805813397) (lf 112163609419908) (lf 1080992019110232232) (lf 3482023)) (node (lf 127005875314855) (lf 7315628109) (lf 132507192107185) (lf 12214255623))) (node (node (node (lf 927837191354318982) (lf 109963645616186) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 136903762026697) (lf 3211543)) (node (lf 7896026205551422750854) (lf 4228309039) (lf 811075) (lf 3211601)) (node (lf 12819112095) (lf 127008023109831) (lf 129207851638955) (lf 3219847)) (node (lf 101716705222821) (lf 5302214727) (lf 3080313) (lf 1966087)))) (node (node (node (node (lf 1351813) (lf 14630920282) (lf 1351813) (lf 1351813)) (lf 128654538801323) (lf 132505178579145) (lf 210015244632126)) (node (node (lf 12013723795) (lf 128657088397396) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 999920078253867210) (lf 3457321)) (node (lf 7969822190145161560200) (lf 1144019321196298398) (lf 1612349146651181126) (lf 3178845)) (node (lf 2885984291) (lf 128107668906181) (lf 61030076833871) (lf 12214902838))) (node (node (node (lf 6198790635083801870468) (lf 117657945423896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 121510599237781) (lf 3416479)) (node (node (lf 117108525703317) (lf 16108011622) (lf 117108525703317) (lf 117108525703317)) (lf 1414164371881811994) (lf 121510733455517) (lf 3473719)) (node (lf 2214830107) (lf 11880144576919061954627) (lf 136905372803303) (lf 3424615)) (node (lf 30239724216359) (lf 129207314784459) (lf 140203773485287) (lf 1966213))) (node (node (node (lf 918828892453732484) (lf 136350717116456) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 122609976631447) (lf 3326221)) (node (lf 87421443301523) (lf 4094124077) (lf 1144036915530023070) (lf 3490115)) (node (lf 14832345237) (lf 56629748359235) (lf 61030211084363) (lf 3473779)) (node (lf 1035927981531652230) (lf 15906480331) (lf 8892402629997261095088) (lf 13422362631))) (node (node (node (lf 401425) (lf 126456320278586) (lf 401425) (lf 401425)) (lf 4093943829) (lf 1117012018962530504) (lf 3408153)) (node (lf 1261025489527685140) (lf 8523341855) (lf 6913024035) (lf 3391829)) (node (lf 14966579355) (lf 1035945575865442438) (lf 1062978719843958954) (lf 3408255)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 136904835801273) (lf 17046683655))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275477032) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 25841543503907) (lf 16040714443) (lf 136904768684216)) (node (node (lf 1712273) (lf 116561655005256) (lf 1712273) (lf 1712273)) (lf 1499191) (lf 1794139) (lf 3195163)) (node (lf 119307280507029) (lf 69823216705567) (lf 7315677253) (lf 3359063)) (node (lf 1318945) (lf 44535120437257) (lf 1639370194860736556) (lf 1105925))) (node (node (node (lf 319495) (lf 1966097) (lf 319495) (lf 319495)) (lf 4094009381) (lf 14295916691) (lf 17114579134)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 855784546461073558) (lf 1810525) (lf 3178801)) (node (lf 10404224882845128286226) (lf 4228259873) (lf 128108608643271) (lf 3440993)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 69826438291503) (lf 14227767301))) (node (node (node (lf 630829) (lf 136349643374616) (lf 630829) (lf 630829)) (lf 7449485359) (lf 990909030104334484) (lf 3383707)) (node (node (lf 30238247673875) (lf 139653681234026) (lf 30238247673875) (lf 30238247673875)) (lf 105015911276715) (lf 995415378645057692) (lf 3440955)) (node (lf 4093878293) (lf 5704818755) (lf 128108608430249) (lf 3457387)) (node (lf 56628540203047) (lf 5436448843) (lf 140203773452495) (lf 1187847))) (node (node (node (lf 1695889) (lf 117659958689846) (lf 1695889) (lf 1695889)) (lf 3288719401) (lf 999917328870719638) (lf 3293455)) (node (lf 118209782161559) (lf 12685107357) (lf 23623073824) (lf 3342663)) (node (lf 4228128799) (lf 56630687883331) (lf 131407546245323) (lf 3408249)) (node (lf 1333091880732508196) (lf 15906480325) (lf 1859795) (lf 14362402902)))) (node (node (node (node (lf 1089541) (lf 13422362641) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 8781650092566125297862) (lf 1802428)) (node (node (lf 1812127763) (lf 128656283091016) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 1558296054712582170) (lf 3391779)) (node (lf 119309428007063) (lf 140200551866551) (lf 195720318304292) (lf 3490135)) (node (lf 2214830105) (lf 1477224663142137864) (lf 15906726093) (lf 1089553))) (node (node (node (lf 1368199) (lf 17046683665) (lf 1368199) (lf 1368199)) (lf 15906218155) (lf 1744981) (lf 3195139)) (node (node (lf 1946361877) (lf 139652339056726) (lf 1946361877) (lf 1946361877)) (lf 136901614182553) (lf 51133398294605) (lf 3424565)) (node (lf 102815008776339) (lf 1441185969645944864) (lf 131407143526599) (lf 3391845)) (node (lf 3020234789) (lf 1663051) (lf 132507192090831) (lf 14630469637))) (node (node (node (lf 1679505) (lf 109962437656616) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 22951944214) (lf 3260681)) (node (lf 47832447000599) (lf 855787295844155546) (lf 140202699612367) (lf 3375425)) (node (lf 10537361557) (lf 5704884293) (lf 136904835670185) (lf 3285391)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 9372022478413690945710) (lf 10201653272))) (node (node (node (lf 1433759) (lf 16107618358) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 136903762043081) (lf 3195157)) (node (lf 6715326495144419672198) (lf 4228341807) (lf 1859683) (lf 3244363)) (node (lf 10551816850933027127318) (lf 118211393167559) (lf 131407411962059) (lf 3506553)) (node (lf 97318121824393) (lf 5436465227) (lf 2039929) (lf 15436144742)))) (node (node (node (node (lf 565253) (lf 14362001425) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 5436448841) (lf 210015244632126)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 105015777091735) (lf 122610379350171) (lf 3375401)) (node (lf 7969822190145161576596) (lf 140200551833759) (lf 1892455) (lf 3440987)) (node (lf 88521290481808) (lf 128107668906183) (lf 1080994218401956012) (lf 11274616837))) (node (node (node (lf 79791760533807327459983364) (lf 102264782405656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 186922681532436) (lf 3260675)) (node (node (lf 83418980732527781374738436) (lf 136354072559706) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136351858360472) (lf 12839352759550854397980) (lf 3359031)) (node (lf 837756402579759250) (lf 5033746499) (lf 1044962122311188646) (lf 3539301)) (node (lf 1368103) (lf 12175328513094859710530) (lf 132507192058031) (lf 15704342533))) (node (node (node (lf 1417373) (lf 126455112319016) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 119311441748119) (lf 3244301)) (node (lf 84022336846697872777953286) (lf 499771) (lf 1144036915530088654) (lf 3506497)) (node (lf 12684894365) (lf 116561924366468) (lf 1117020816129196200) (lf 3359091)) (node (lf 127005875364007) (lf 14027432139) (lf 132507057856721) (lf 12214919222))) (node (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 119311307448473) (lf 3227927)) (node (lf 1253401) (lf 4228309023) (lf 811043) (lf 3260753)) (node (lf 14966595743) (lf 963883583378350214) (lf 1071986469458690250) (lf 3416479)) (node (lf 101716705222793) (lf 7449731147) (lf 3080313) (lf 1966215)))) (node (node (node (node (lf 1613957) (lf 15435874321) (lf 1613957) (lf 1613957)) (lf 128655344107691) (lf 941365585509941392) (lf 210015244632126)) (node (node (lf 14161207443) (lf 16107864148) (lf 14161207443) (lf 14161207443)) (lf 855785096552530086) (lf 999920078253867162) (lf 3506473)) (node (lf 1269787) (lf 1144019321196232862) (lf 1612349146651181094) (lf 3277149)) (node (lf 6644097059) (lf 119310502109321) (lf 61030076833839) (lf 12482723845))) (node (node (node (lf 7379382255801213173892) (lf 119856968712216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 121510330671253) (lf 3449251)) (node (node (lf 702645114753925252) (lf 136354877866086) (lf 702645114753925252) (lf 702645114753925252)) (lf 105016045559987) (lf 14832853197) (lf 3506487)) (node (lf 1946378261) (lf 1613893) (lf 132506789404873) (lf 3457383)) (node (lf 56628003282983) (lf 129207314800843) (lf 131407411994831) (lf 16643981317))) (node (node (node (lf 647215) (lf 139649252048936) (lf 647215) (lf 647215)) (lf 16040452263) (lf 122609976533143) (lf 3162383)) (node (lf 100615582834835) (lf 4094124061) (lf 1144036915261587614) (lf 3178821)) (node (lf 14832607389) (lf 47834058006599) (lf 13355938164705535475786) (lf 3506547)) (node (lf 1384489) (lf 14027432133) (lf 1085498367919390896) (lf 13422878792))) (node (node (node (lf 663569) (lf 128655343566906) (lf 663569) (lf 663569)) (lf 20670021668) (lf 977398781112287384) (lf 3424537)) (node (lf 1261021641035644936) (lf 34638576148527) (lf 7181459523) (lf 3424597)) (node (lf 12819095703) (lf 1646665) (lf 1071985919098699946) (lf 3441023)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 16712007896) (lf 17046757502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233e09b800900b9 0x1192468c531054d 0x1dec3b248d381ce 0x23562f285f30eae) (w 0x198246bc66100c1 0x1c030862f0eea 0x236e0e281c711b3 0x17246ec37308c1)) (q (w 0x1bca2c7c5910b1e 0x1d942f848df8ee6 0x238e383864711c3 0x237c32f48e5889a) (w 0x239e3bd86b691bf 0x17dc14488e98eca 0x18ac3b9865291d7 0x23be00388ed8092))) (q (q (w 0x2b4478c62b000d 0x18c432a48f38c5a 0x23de33088f58092 0x163a47cc2790019) (w 0x12fc02e48fb85ce 0x1c0d988ec91fb 0x23fe32386fa91db 0xa02480c5030bd9)) (q (w 0x1d2481c63d0d5a 0x1c1a482c4d1099e 0x704144490791fe 0x242e067828a9213) (w 0x1434486c6410e65 0x244609a849e921f 0x18a2489c0a70505 0x1cfa48ac31309aa)))) (q (q (q (w 0x246635e89178eaa 0x246e06a80d311b5 0x1cbc48ec7770ecd 0x24862dc8622923f) (w 0x248e189831100e9 0x1d2492c3dd0c15 0x1dec3a0492784c2 0x249e20589268e83)) (q (w 0xa0419680f90515 0x18fc35586cf0d76 0x3e63bc877f0c8e 0x24a6211846b08c5) (w 0x18c431784f5000d 0x24961ed89248c63 0x1442495c4f10a1d 0x1dec39c492d869a))) (q (q (w 0xa0c29086ab125f 0x1d3c35149318382 0x1ab2499c68b0d47 0x24d62fb891d923a) (w 0x119249bc5b30bc1 0x113249cc42308d2 0x1d8c372493b86d2 0x24f63b5877e8dcb)) (q (w 0x113430f893f8e16 0x250e1b989389283 0x251600a80130505 0x251e29f85b30a71) (w 0x1a4a4a4c6470d85 0x9dc00646938ec6 0x253627885109297 0x17da4a7c4cb08cd))))) (q (q (q (q (w 0x24bc3b24951923e 0x1dec3bc49538a3a 0x185c4abc76512ab 0x243435849598bf6) (w 0x25763bb86fc92b7 0x1c0c4afc72b0d65 0x1c024b1c28312c3 0x10dc4b2c7330eaa)) (q (w 0x25a6321870292cf 0x25ae3bb86ad0505 0x17d24b6c5f70ece 0x1d9c2fa496f92ae) (w 0x1bf44b9c63d12e3 0x25de32286b492eb 0x119a4bcc93504fd 0x132c24f497b899a))) (q (q (w 0x25fe47386aa92fb 0x11ac4c0c42308c9 0x5c00984369307 0x261e2358604930b) (w 0x18924c4c9550d55 0x1de430a498b8b66 0xefc252498d8c8e 0x1dec3ab498f8992)) (q (w 0x264e2f289918d56 0x186234ec6410d39 0x18524cac6470ef2 0x18624cbc44d07f2) (w 0x266e2fa899992ae 0x1eea4cec9950d55 0x267e0e087b30a7a 0x19f431e86ad1289)))) (q (q (q (w 0x268e3ba86869343 0xa224d2c2f90c31 0x10a44be49a785f2 0x26a616a860e92fb) (w 0x60c19049ab894e 0x444d08102935b 0x17ca4d0c1930026 0x26be369863f0ed2)) (q (w 0x1da2342c7730d09 0x1dec36749b18c7e 0xd4c22049b38d6e 0x26de2a485fe936b) (w 0x1a024dcc93d0c2d 0x165402e49bb8e56 0x26fe3bb872e937b 0x1ab24e0c96f0c29))) (q (q (w 0x1dbc2fa49c38eee 0x18524e2c6810c86 0x271e27583f387e6 0x17fa4e4c9c30da1) (w 0x18fc39349cb8a7a 0x273e12e8074939b 0x1c8a4e8c9c30cf9 0x275630a89d392aa)) (q (w 0x188a4ebc3730a65 0x276e26989d98b8e 0xb324eec40b0bc1 0x1e9a4efc275061e) (w 0x13c429049e1930a 0x2796278851c93c7 0x25324dec5931379 0x24b24f3c017002a)))))) (q (q (q (q (q (w 0x1dac34d49e992ce 0x27ae2d286148d37 0x278a350c6450d41 0x27b647086470e72) (w 0x40a4f7c13505a5 0xb5416649f18326 0x1386270838e93e7 0x27d631e86fd086d)) (q (w 0x27de37e87770e49 0x15e24fcc9e70f65 0x18ec33449fb8bd2 0x4c4b6463b80c2) (w 0xd8c28e4669802a 0x185c320878092db 0x14f44fc49fd8e66 0x27fe497872c93f3))) (q (q (w 0x1c1a4cfc99f03d1 0x1dac3854a018ef6 0x281649f844c9407 0x1dec3964a078c32) (w 0x282e4fc87ba9413 0x267a4cac2f31329 0x188a4cfc0150022 0x11e44f04a0d8b5a)) (q (w 0x1c0c4cf85ff13c3 0x1acc31e86430d32 0x1e6c3cb82830d5a 0x5400982ad055e) (w 0x19043998a0a8f37 0x180430189e10e02 0x1efc4d087930f36 0x267e383844c8f37)))) (q (q (q (w 0x6dc15149e18c8e 0x190439985109417 0x6dc29a4a0f8e02 0xbe430b4a1189de) (w 0x285625384e69427 0x17d44c2895d0ecd 0x28661238330942f 0xa2250dc3030c31)) (q (w 0xd6429d4a1d836e 0x19a6334879a943f 0x1bb2510c5b50a65 0x166430a46ed8eaa) (w 0x289629f85349447 0x14ca4c0c46d1301 0x106c2f04a2786e2 0xfec2f04a298b72))) (q (q (w 0x130447e4a2b880e 0x26c260813691fb 0x10a4252849d08ce 0x28be0198102945b) (w 0xb401884670fcd 0x28ce2db85e09463 0x288251ac3e506ad 0x24941e04a2186ea)) (q (w 0x28e60ea8200946f 0x13cc45f85ab1189 0x13144de4a3b89e2 0x127a51ec60f0c1a) (w 0xbcc30d4a3f884a 0x29064ad850e8c37 0x4941da83b111dd 0x83424684890242))))) (q (q (q (q (w 0x1c843a8420d8412 0x1d4603085a90cce 0x10ca4c7c429131d 0x29162868a4392ca) (w 0x2cc1404a47869a 0x292e2f188289493 0x23c2526c3630899 0xcfc1d348f18c5a)) (q (w 0x293e226843706b2 0x1432528c2eb0595 0x2cc21a4a53869a 0x295e23d880314ab) (w 0x208252cca531021 0x13cc41485b30a3a 0x2976329804894b7 0x24de0438085126d))) (q (q (w 0x297e059819301f9 0x236a530c2d704fd 0x64c0804a638152 0x299e16b832c94cb) (w 0xc3c4068a698326 0x29b6059843694d7 0x1792537c0af0501 0x29c6412875909e6)) (q (w 0x20c4539c59b0c29 0xbdc06a828a94eb 0x29e625d84d894ef 0xcca53dc0cf0519) (w 0x1142113c2270446 0x88c1954a7d819e 0x23de47b806094ff 0x63c07e4a818322)))) (q (q (q (w 0x64c1994a83815e 0x18be3ba862e950b 0xa9a543c0070d22 0x26e435d4a8985d6) (w 0xd3440a4a8b8512 0x2a36237846b1022 0x1dc05580b111dd 0x292a055c7c70f1a)) (q (w 0x2c604380850b02 0x292e35b877b0cf5 0x201a547c53d0c01 0xd3c2864a918362) (w 0x1482549c4f30b06 0x129c3084a958382 0xbb41454a978b02 0x147a54dc0cf1533))) (q (q (w 0x25cc5384a9d8b36 0x204155820292e7 0x152c4144a9f810a 0x21404082031543) (w 0x10dc47f87569547 0x205447fc0b30bca 0x33c40c846b151a 0x202440181b7051a)) (q (w 0x201c15582af03fa 0x13cc04280810362 0x1ae441285fd034a 0x25cc4168a710c7a) (w 0x2a945518a90954b 0x25ce0d28973105a 0x2a8e16a80a70509 0xd8c552c59b0a39))))))) (q (q (q (q (q (q (w 0x19043588aa2954f 0x2094279850f0e66 0x173c2f04aa992e6 0x191c396850e9557) (w 0x191436c4aad8ef2 0x1b663c2832d0c8b 0x182c557c43d0185 0x12c3c88aa90b02)) (q (w 0x25442874aa981ee 0x2ace0c9832c9563 0x16043064ab585e6 0x2ae61798618956f) (w 0x143a55dc3c30949 0x2ab430a4abd89e6 0x27f64fe850e955b 0x2a9e29e8aa71041))) (q (q (w 0x12c3c88aaf0c1d 0x2ac2554caa901ee 0x2082557c82509e6 0x62c2754abf92da) (w 0x2b0616a86108317 0x1cbc2878581050a 0x17c43b3863d0d5a 0x13cc23c843d105a)) (q (w 0x1604305443d814e 0x143c562c4a71587 0x1bf43978435158f 0x13cc2f887670c7a) (w 0x200c21e80a7102a 0x2b2641289731552 0x20b2565c77b0d55 0x25444964ac99592)))) (q (q (q (w 0x20441a689e8959b 0x10f440a8ac908f6 0x13cc0538aa91006 0x2afa21ec973104a) (w 0x1de430a8831126e 0x166439686470e72 0x17f405885e10a1e 0x20942798087010a)) (q (w 0xd8c4cf49e992e6 0x1904386844c9553 0x177c2cc8a5b0e7e 0x191c396892b0b02) (w 0x14f441083631552 0x209404380850c02 0x177a52dc9e912e6 0x1604058853d0b9e))) (q (q (w 0x21c042806700ca 0x2afe17586189553 0x2b2632387570bc9 0x2b462878acf8e5a) (w 0x20942798a5b1552 0x20444148a5b92e6 0x18542cc85e09553 0x2b561ac83a695a7)) (q (w 0x18fc37d870b149d 0x2043bc877f0c8e 0x10b409b470b810e 0x21c0428ad2949f) (w 0x11d440a88310e16 0x1aaa385c8291552 0x166428e4ad79402 0x165c49b85e11042))))) (q (q (q (q (w 0xcfc1d383590c16 0x1c0421a8437094e 0x1ccc32386410e72 0x134058850f0e5a) (w 0x21c0428081009e 0x20544b9882509e6 0x19063858aa908ea 0x1904385c5491051)) (q (w 0x296c40846419552 0x9fa52dc8290a92 0x1de45694aa985aa 0x2c4287872d0c8e) (w 0x13cc04380851052 0x20c44128a5b12e6 0x2b661a6843295a7 0x11d456dc357074d))) (q (q (w 0x14741ac83631022 0x24dc2f088210b32 0x214040804f0f22 0x191c39c8ad3010e) (w 0x296c058850f0e5a 0x2b7641284f312e6 0x16b456fc5890bbd 0xa02570c087010a)) (q (w 0x1c1c2274ad795ae 0x1bec067864715c7 0x1e4404c80c095cb 0x27c07a40998096) (w 0x1f2c08a811d052e 0x2b9e041808100c6 0x2b8e32380c515c5 0x113a574c8e3089d)))) (q (q (q (w 0x25d421a4aeb819e 0x2bbe16b880c95db 0x1d92578c5810a1d 0x124c2634af39402) (w 0x872249c04f0096 0x203431282d30b7a 0xbe417688211062 0xa3414581c105d6)) (q (w 0x113a57ac065009a 0x2bd435f86430e1e 0x27408e82af100e 0x202407a80930136) (w 0x20c04080630f96 0x47204ec0c51032 0x27406f82ad0182 0x20c040804b0f22))) (q (q (w 0x2bd60628ae8813b 0x19f407e4af79032 0x10d437e81930c7a 0x20b404e88030166) (w 0x205425380c515ee 0x2bde0c984e6813b 0x10d437e863d0e4a 0x6c41414af98166)) (q (w 0x1c0c32186b315f7 0xabc0538807086a 0x20457c8803022a 0x139a57ec8150106) (w 0x113c38386470e46 0x2bf257fc0cf0326 0x253257ec09d094e 0x6c41424b018362)))))) (q (q (q (q (q (w 0x2bf657e86029607 0x17d427389cd0ed1 0x29c57649cd8326 0x2044e68803022a) (w 0x20b404e84a70106 0x3204ec81515fa 0x12257ec7cb0f22 0x29457e4b058b0a)) (q (w 0x113c21a80c5014e 0x191c31e87070dfa 0x20642f887650ece 0xdf456d4b07902a) (w 0x19c3e5804f0f22 0x10ca56dc0870102 0xd8c1a6844d120e 0x11ec57c88029613))) (q (q (w 0x205440c8b091022 0x7044034b0b9042 0x43c0598802961b 0x19040528a5b0c02) (w 0x2c2c4808afd087a 0x206440a8b07105a 0x1c243bb8758960f 0x44408780a49617)) (q (w 0x2742538b06961f 0x18c03384d9092e 0x1cac35f44938926 0x2b9452b4b078e1e) (w 0x2bba572c2771012 0x2bac140880904ea 0x191c32187070d66 0x295c05986fb0e06)))) (q (q (q (w 0x205440c880308fe 0x2bbe1ac89e094af 0x208421985370df6 0x20440ec8b09069a) (w 0x295c23d82ad055e 0x206403287cb0bfa 0x86a52bc5e9102a 0x134312857f058e)) (q (w 0x32163c5e900ca 0x204423d880315ca 0xb1c2de88211612 0x129c3e5879114b6) (w 0x129c52b86011032 0xb5c15e42c7902a 0x4a440482ed14af 0x1c31986350d12))) (q (q (w 0x22c06a8335016a 0x113c2268433086a 0x18f436187070dfa 0x1e343b287670c8e) (w 0x179231ac8090f8e 0x71428f45018a02 0x16f441086c389e2 0x1404412857f0b32)) (q (w 0x18d432387390eae 0x203410d85f50eca 0xa1c2538065009a 0x1f2c3c888f9105a) (w 0x252c40445018bd2 0xb1c3e587910a02 0x205440c809d0926 0x19c26c8495090e))))) (q (q (q (q (w 0x19c03184df00c6 0xb1e073811a813b 0x124e32387791349 0x16242e7450191c2) (w 0x1e0c4b484328b9f 0x9fc4ad892c8c6b 0x1dac39e48e18362 0x1aee3b586ba95cb)) (q (w 0x2c464d282890efe 0x13c4589c1c10a3d 0x2c5e0598282962b 0xeaa58ccaf71005) (w 0x2041b9854308de 0x124c3b24b1b810e 0x2c7e49786fa963b 0x2c8631e86fd15b1))) (q (q (w 0x1cf431f877f0c29 0x18f42ad8a709647 0x14f42f04a718efa 0x2c9e0438085164b) (w 0x2ca604380850bc1 0x10e411481430091 0x2a4c1a6892d14a6 0x2ca429f881109e6)) (q (w 0x18432f862d0ca6 0x1cbc39384e702ce 0x1da431e863f0dfa 0x2c9c41685f10ece) (w 0x9342d0859b1042 0x29c430a86190b32 0x129c3e3878d00ee 0x20b2538c8251062)))) (q (q (q (w 0x2142f14b2b9382 0x1442596c589010e 0xd345804b2f8362 0x15242a58811100e) (w 0x1cb43b285f1105a 0x17b42b882d29663 0xbe4406880904ea 0x1de430e82eb05e6)) (q (w 0x16645968b310c8e 0x16242ef85ab1042 0x20a45388085010e 0x20c42638429092e) (w 0x27440a804f0096 0x15c426584c68ae3 0x276027804b013a 0x11922b8ca090d6d))) (q (q (w 0x19c3e5829706f2 0x19c3e583789413 0x2cc60d8892a94e3 0x2cc2599c5050bd9) (w 0xa3c35b86470e5a 0x7045388465018a 0x16041758a091012 0x21c04285df0c4a)) (q (w 0x152c40385490c06 0xa3e2ff853d1042 0x1444551833f0889 0xb4a59ac6ab0e5a) (w 0x9d40758139043a 0x7041ac880908ca 0x191c39c851f0a3a 0xa3a59ac1b1166a)))))))) (q (q (q (q (q (q (q (w 0x108c23585ff0ba2 0x1534548428f813a 0x11942f685271412 0x29c214bc2970522) (w 0x200c08284650a82 0xa5c159854d139a 0x143c286833f088a 0x18943b3863d0e5e)) (q (w 0x160421185d10be6 0x3fc4014297905a 0x31408280a70706 0xeac23284451022) (w 0x14742868359067e 0x190c39c872f0d02 0x1d9c3b786470c7a 0x166441085f30eca))) (q (q (w 0x20414b8b29126e 0x27421184a7010e 0x2b8441284f30b02 0x2aba07fc28f105a) (w 0xc94273410592e6 0x1c9c1458281052f 0x18f431f86b70d5a 0x1d943b387690c8e)) (q (w 0x39c05388090bea 0x200c08d811d018a 0x20c04080ff139a 0xa3c4168105094e) (w 0x143207fcae10b02 0xe0420b8653160a 0x153432f88110c5a 0x7040e3880700c2)))) (q (q (q (w 0x63423280e71012 0x139c1ac83f10322 0x1c9c28f851d09c6 0x18f431f87390e5e) (w 0x1d943b387690c8e 0x1f1c3c680770be2 0x11b44e6880309f2 0xa3e21189cd1006)) (q (w 0x152c4038b3505d1 0x12c147882d08d6 0x108c0328063009a 0x2602147c82509f2) (w 0xa3c410462d81ce 0x177c2cc86210b66 0x2b8407f860d0bc6 0x2742538087010a))) (q (q (w 0x166431240ff8996 0xa24147c51f05d6 0x2ada31ec6b70e72 0x2734401463f85aa) (w 0x3fe07f88288c87 0x1372323c1b104fd 0x27403380630976 0x39c156811a8ca7)) (q (w 0x194a397c0830102 0x18c53c40ff81fe 0x27607f809d00ce 0x16b441084f91049) (w 0x280439140ff8b66 0x1ce605382808ca7 0xa2a2b9c5730785 0xe944084a09818a))))) (q (q (q (q (w 0x29e609a8aba94e3 0x190a548c42311b9 0x129c21d842315ce 0x190e39587288877) (w 0x139a394c59b1381 0x129c4e649d393a6 0x2bda573c803155f 0x2c16383877b0e46)) (q (w 0x11e440c8ae91059 0x1c9c57b4b3588da 0x147257bc7690ed6 0x1c3459bc7550e7e) (w 0x2cee1b18b39889a 0x16642d980ff1042 0x1d5439f89e4967b 0xd8c226870d167f))) (q (q (w 0x188c59e88289683 0x206423a8811167b 0x27a43004b4388d6 0x27a6593853d0b56) (w 0x2a9a511ca231061 0x177c2c4882509e2 0x1cfc3c18a231652 0x1c3438787550e56)) (q (w 0x2144108363089a 0x20a44f48831010e 0x11ac40888191686 0x274573882d08ea) (w 0x19e44d280d693d3 0x23c03086650e9e 0x1224246844d07ea 0x1ddc3bd87150e0e)))) (q (q (q (w 0x1dc2fc87670eca 0x5b430a824d0f8e 0x2cd4253896f0c32 0x20b4236881901ee) (w 0x2cf44184a2388f2 0x11dc40c88111446 0x13c26389e908da 0x27a640e809d0096)) (q (w 0x1824a9c9530be1 0x246c14446638cc6 0xb543064a238516 0x17c45908766954f) (w 0x2cd647386fa95cf 0x2bac17c8b070515 0x1b1415d4b43819e 0x27925a2c777040a))) (q (q (w 0x25d42194b4786c6 0x1c0c4af828092eb 0x2d26211846092bf 0x147a59ecb3d1031) (w 0x4544014b0d961a 0x185449e875a9697 0x166c412493d8bca 0x177c59385891042)) (q (w 0x2d3604380850b32 0x2c3258cc2ad1631 0x173c2f14b0d8a96 0x21403280671652) (w 0x2c6430145cf810e 0x1c8c2e78b0d1012 0x1de43b5877b0e7a 0x208427886150efe)))))) (q (q (q (q (q (w 0x129c4148b4d1396 0x18f23bcc61313d2 0x20240e0827f1596 0xb54174830f0362) (w 0x174441088070c1a 0x20a42d980ff0a96 0x20c431385ff0c46 0x274026804b0ef2)) (q (w 0x2824231477993d2 0x1d943bd8b3d0d6e 0x10ec2a685f31022 0x27431382eb0566) (w 0xa1c3bc882d13d2 0x1de441685011062 0x1744174860c8877 0x12c3138623061e))) (q (q (w 0x10ec404809d009a 0x177c2c488248877 0x185435bc5990b36 0x17cc3b4876b0efe) (w 0x21c042843b1062 0x1ada21dc779105a 0x270435bc087010a 0xe9421f811c9413)) (q (w 0xd8c57b88111006 0x14741ac8b491032 0x17c43b687550e7e 0x21c0418081094e) (w 0x20b427889e9013a 0x20c431185990ef2 0x208404e843b1412 0x254a21dc779105a)))) (q (q (q (w 0x274211846106b2 0x20b441084f113d2 0x10ec59485990ef2 0x19c1be83aa92a7) (w 0x282604380810f96 0x2042565c9170e19 0x254c40c8a091676 0x13c421d8b290b32)) (q (w 0x20c221dc9e91042 0x2ca449b85991382 0x254e3bc882d0876 0x49a57bc5b30c45) (w 0x1dd434381b114c2 0x4f412680610cc2 0x113c1fb808f02d2 0x122424684e70c32))) (q (q (w 0x1c54393877f0e0e 0x1ddc3b5877b0d5a 0x17c43b387690eca 0x254c2a088071382) (w 0x20743e38077094e 0x27421d8af71062 0x201a330c779105a 0x1ddc2a086ad15f6)) (q (w 0x17c42cc87671652 0xd5422280a71382 0x20642118b4906e6 0x10ec57b88310cc2) (w 0x27a404e8791009e 0x131c4148779105a 0x3f221dc04b009e 0x26c16646618166))))) (q (q (q (q (w 0x1de659f876c8d0f 0x15e24a9c34d0871 0x16f431149e98b32 0x1e443e5894a961b) (w 0x2c6615a82009297 0x18c02580a1026d 0x2cfe04e8626967b 0x20225a7c2f91061)) (q (w 0xbac59f4b5185f2 0x15d41694b3f969e 0x2d4e04d8aba969f 0x3bc2388ae71021) (w 0x28b25aac0630f96 0x2d4c5aa830f0786 0x14741ac846108ce 0x17c43b687550e7e))) (q (q (w 0x188c410859901fe 0x2b8457b88150c4e 0x19c02784a70976 0x10ec214809d00c6) (w 0x1a0433040ff9052 0x17d40c9876f0e56 0x206406280e71006 0x1a0621d84bb102a)) (q (w 0x166439f84ef0a39 0x252c59487550bda 0x12142fa83970eda 0x10ec25d85ef0852) (w 0x2d4e414882106b2 0x19c5a9847106f1 0x1de42f84b538f96 0x149c2978b288ef3)))) (q (q (q (w 0x2d4c4a585ed1653 0x274340846708c6 0x10ec40c88290852 0x16ac10d85788d03) (w 0x2cf425283c30b12 0x13c59485ed11f2 0x1343c887cb00ce 0x10ec214809d00ca)) (q (w 0x1b0636d86c091f3 0x266a594c77f0c31 0x20c43408b3d96a2 0x2a4207fc81901fe) (w 0x1dac375468188d2 0x19c38583788dd7 0x23e4414470b8f96 0x11842ff870b11f3))) (q (q (w 0x206421480ff105a 0x1e02385c09d0876 0x1dac33f4781966e 0x19c47c83788cff) (w 0x20b4385846f0f96 0x10e247cc81901fe 0x2cfc059828b166a 0x340758809151a)) (q (w 0x20543c887cb094e 0x1c2c23988030976 0x20b447c8467018a 0x10ec40c842901fe) (w 0x1e0c30a40ff813a 0x2b4a385c70f0e56 0x3fc52d8829126e 0x1cc63b587308f97))))))) (q (q (q (q (q (q (w 0x17fa47cc2750bd9 0x14f441447cb8f96 0x1bfa3e5c7cb14b7 0x2cb441446ff8ed6) (w 0x29c23e5c7cb14b6 0x21c040835906c6 0x1524584881094e3 0x208425385ff1523)) (q (w 0x12ec40a80ff0f96 0x2a442e74ad38876 0x3fc3e58821094e 0x173e21d84bb102a) (w 0x173c5708add15a5 0x267a2e7c82901fe 0x1d9419f877b14e2 0xa9a3e5c5f112ea))) (q (q (w 0x1f2c40a499f861e 0x283e50784328f97 0x6ec0d582070345 0x195400380610092) (w 0x1dcc3ba862b0cbe 0x106440386f30dea 0x1f1c03b878d0a9a 0x644414837f09e2)) (q (w 0x138c273808b031a 0x1a3c1b38369089e 0x1dac39387670eee 0x68e41685f10ed2) (w 0x10d2103c2eb0c51 0x1d9c3bb86fd0346 0x21c19f83a70be2 0xd644ba834f0102)))) (q (q (q (w 0x205441687cb08fa 0x173c21d84bb0896 0x20b447184a701fe 0x1d3c33c41a38b9e) (w 0x18ae03080d70cca 0x173c41681a311c9 0xb8413f41a381fe 0x1243e5c1ad0d1f)) (q (w 0x201c32ac7750caa 0xe9c1b685470dc6 0x139c1ac83f10286 0x1dc3c6844d09c6) (w 0x20843e380870102 0x1c9c38384351022 0x1dac3bd86fd0d5a 0xd3c1a683470eee))) (q (q (w 0x1d9c3b48765067e 0x20b425385f112ea 0x10ec25d88150b9e 0x111a0d1c1a301fe) (w 0x113221dc01b003e 0x26f2356c5e51616 0x143237ec01b02b6 0x9fa383c51d13fe)) (q (w 0x243c3ae476992b6 0x239619f88e38bca 0x23da32fc7730cbd 0x1604472490f8416) (w 0x82448748e58c16 0x157c2b0893b0762 0x1d543bb87470e12 0x243e2f2875d0eb2))))) (q (q (q (q (w 0x58409d82e71106 0x231445b8075137a 0x1f0441587f90f7e 0x324ffc5810ff6) (w 0x14741b18a918fbe 0x17943ae87550e7e 0x2cec3d24ad388ea 0x27fe4ff847515a6)) (q (w 0x2b4e2f28b0b15d5 0x2c2e3f787b50019 0x111c224842713fe 0x182c37e85bb11ca) (w 0x16642d985ad0b72 0x26f40a884a291cb 0x1094223801f0786 0x22ea4ffc6fd0b26))) (q (q (w 0x182a596c4f109e6 0x2cb42dc88e513fe 0x1282472c5b30b5a 0x241648289ff8786) (w 0x21dc482890f1131 0x26f409d82e702a2 0x182c0b085810b26 0x1f843d3889b00ea)) (q (w 0x22743f187a91026 0x16ec2dc859911ca 0x23962d985ad165a 0xa041a1836114c5) (w 0x1aac286851d0a3e 0x1d543bd87330e7e 0x119a39fc75d0eae 0x1cfc2f2475786f2)))) (q (q (q (w 0x219441d88870e7f 0x17fc18b847308de 0x13542c085d10c4e 0x226c03a860b02c2) (w 0x1f8c40987e10f4e 0x16e42cc88971142 0x16b459682d50b76 0x5fc233490f8b66)) (q (w 0x13541bc862714c7 0x1d259ac06908d2 0x2cd42214b378ff6 0x1fec45680750846) (w 0x6c43b48b30966b 0xaac39f8866967f 0xb542cc8b3f10a6 0x205c3008581165a))) (q (q (w 0x20f42d687ab0fca 0x58423a888908f2 0x17fc23587e700ea 0x182c37e8b350ba2) (w 0x16e42dd88e5121e 0x17fc23588a70b66 0x182c2e886fd166a 0x16e42d988e5121e)) (q (w 0x1c1421a48e58b76 0x1ad444586db0952 0x2cc0a88281120a 0x1e943ef8839137a) (w 0xb542dd85b90b5a 0x18f235ac60b0b26 0xaac0fe8835036e 0x1f3c3ca8833007e)))))) (q (q (q (q (q (w 0xa0413f80b3034a 0x1ccc3bd87550d62 0xd34470850d0e5a 0x16b459682d50d6a) (w 0x18042ea85810b66 0x189a31ec60b0ba2 0x243e18b890589aa 0x248e03a89231209)) (q (w 0x20842a58b3f100d 0x21c0428b270bc2 0x1cdc4bb8280966b 0x205440185130166) (w 0x11ac2398a8d12e6 0x13cc59a85d10bfe 0x182c2c08ae1104a 0x112c07f860f05aa))) (q (q (w 0x107c1f0860a81ff 0x238a2ebc5d7151b 0x11ac2214b35869a 0x2cd44284b518846) (w 0x22325a9cb2d109e 0x2cfc44d8b5591c2 0x2d445abcb2d16a6 0x160430485890dfa)) (q (w 0xb5418c82530bbe 0x23844c187e296b3 0x1f7c3e984f11307 0x1d401680310fde) (w 0x152c2eb8b59062a 0x135416a853d0a92 0x3fc312862309a6 0x40c4e882808baf)))) (q (q (q (w 0x1f3c01981930166 0x1d43ef87d30fc6 0x107a4e8c2b1062a 0x94c2ed85e10b26) (w 0x11bc4e882ab0632 0x18042ff846b08e6 0x189426984d50bae 0x175e16a80ff0c46)) (q (w 0xba24e8c5d31519 0x178c0af8a8d8466 0x257c2194b598c16 0x22c442084a90166) (w 0x16cc16a834d0c7a 0x26464c882808c7b 0x17bc472863d0d69 0xba40a8897d0c7b))) (q (q (w 0x27445ac823b0c12 0x18042ff82af08de 0x3fc2eb85b90a96 0x5ec0a888ce8d6b) (w 0x132c2148627093e 0x17442ff84730c7a 0x175c305823b0b26 0xd34507463d81fe)) (q (w 0xba24bec1b111cb 0x1f4a4e8c63d02be 0xb401887df1306 0x5fc49484c69307) (w 0x2d6603a84d50c4e 0x1fbc3f984f91305 0xb544e8805b16b2 0x16e42dd85ad0b66))))) (q (q (q (q (w 0x57c35a80ff0bae 0x5ec55d46b58c7a 0x12fc3138a3100ea 0x18f435a84cb0852) (w 0x16e42d680ff0896 0x26da31ec5d70b76 0x2b6443a46b588de 0x1c0416b87ef90ee)) (q (w 0x6c428787330eaa 0x1112399cb5316ae 0x28f44e8c01b003e 0x2cb43994b538846) (w 0x17fc2a58b530e67 0x183c25380ff1396 0x18f430685890b02 0x2cd43f14b578d6a))) (q (q (w 0xa540ec4b598fbe 0x180429c802f04ba 0x2bdc29e862508b2 0x183c25387330b66) (w 0x18f430685890b02 0x1cce5ab846b0d6a 0x2d6e13685bb0bc1 0x17925accb2d16b1)) (q (w 0x2d7605989919322 0xd3443a883905ae 0x1cfa522cb2d148a 0x226c432883b05ae) (w 0x221c40987e10f4e 0x188c2cc8a4510ee 0x2cb403a816109aa 0x134c490473f96b2)))) (q (q (q (w 0xaac5ad873e948b 0x129c1f48601083e 0x11cc307860d0a96 0x3fc5ab863d0e66) (w 0x248a399ca450d6a 0xc44312473f96b2 0x1cfc5adc5bb16b3 0x291435a80ff0e66)) (q (w 0x1794395875e8e67 0x1cfe21987038e06 0x1f7c3f18b5f869a 0x129c31e8b5b1246) (w 0x1ccc2c0860b0c1a 0x2cb452286b501fe 0x2d6c4c189228c7b 0x2d4c5ab854b05aa))) (q (q (w 0x2cb431e846b0bfe 0x18f652286b501fe 0x175c1608a370af5 0x16242d6860d0c4a) (w 0xbc4e745d7948a 0x135422c85390e67 0x2bdc4e5853d0c4a 0x1f7e52280ff0b66)) (q (w 0x175e3ef85d70c79 0x16ec03a817f0ead 0x10a431386231462 0x3fc22585d70996) (w 0x3fe3ef8a450d6a 0x138a2ebc2b10c01 0x1d642f2463d8702 0x1d6617682888eaf))))))))) (q (q (q (q (q (q (q (q (w 0x107a3efc4f1148d 0x16c17443e387c6 0xfc4226492380b2 0x130c02e498389d6) (w 0xc3449349cf898a 0xff420585dc9463 0x26e439e4a4786ee 0x17c457984528e7b)) (q (w 0xc74037831a9373 0x544492805c8637 0x28fc18ec49d0476 0x2d4e21284bb0c1e) (w 0x2d5e02c80570b2d 0xa7a5b0c3030579 0x1dcc3704b6383aa 0x18432f86a68dc3))) (q (q (w 0x28e0518b328ee7 0x18a2599c4f10a3d 0x9e43434b658996 0x237e46f80608d0f) (w 0x16f43144b678832 0x2dae067883a96d3 0x153c303c47b0c0d 0x2dbe16a873896db)) (q (w 0x2dc612282430511 0x1a4fdc9fb0595 0x2c1c229462f8c5e 0x196a5b9c0cf051a) (w 0x13b232dc0490e42 0x13cc2d44b75830e 0x2de620884ea96ef 0x1825bdc22f0439)))) (q (q (q (w 0x85c165465f8cbe 0x162c2c6805c96fb 0x2e060be82cc96ff 0x1d0a5c1c1530599) (w 0x1dac35747438eee 0x1d1e3aa87468d5f 0x15da3aac42908c1 0x2e161df85030b7e)) (q (w 0x2e1e2ed84010bc5 0x2e2620683ff0bc1 0x2d8a5c5c3bf0939 0xf641e14b8d84ea) (w 0x6d600e81b4971f 0xd5a1aac01f06a9 0xbc0ed4357803e 0x77601781dc83b7))) (q (q (w 0x9ca0cac0830329 0x6c0614273810a 0x3d601680f48187 0x3ca0ecc02f03b1) (w 0xb407840f3805a 0x3be01680ee81e3 0xfa493c031124d 0x20c0cc403f8056)) (q (w 0xf6015803c8333 0x9c20cbc083032d 0x6c0604271810a 0x2fe00d80be8183) (w 0x107a210c0870841 0xac020441f810e 0xde601883788083 0xdda1bdc03106f5))))) (q (q (q (q (w 0xc41be43778062 0x28d600f8a3486fb 0xf8a397c4730e5d 0x4401c43e3810e) (w 0x106603f84188073 0xda01ac0110069 0x5c1a840118022 0xde014836c802f)) (q (w 0x73a1a8c02906d5 0x9c0e641cf804e 0x72601381c8839b 0x35a0e5c0270395) (w 0x9406d40d7804a 0x2de00980b681b7 0x362135c07d04d5 0xc451840d9804a))) (q (q (w 0xdb61578b6c86d7 0x28a518c42d14f1 0xc452340a38142 0x236e01388da948f) (w 0x1c1a48dc0251235 0x13cc59a470789e2 0x18ce319800694f3 0x1a31bc637000d)) (q (w 0x196402440078c72 0x195e32b80488c73 0x182024c65d0091 0x199c03046598cca) (w 0x246335809080c3 0xcf20b7c68d02dd 0x1d742f2433d8dba 0x19963ad85e48cbb)))) (q (q (q (w 0x1792333c75f0bc9 0x1cac38745e58ec2 0x1a3639587188cd7 0xcf2048c72b0121) (w 0x1b6c341433d8e56 0x1b2636d86c88d07 0x1b1236dc77b0e25 0x1ddc38a46c58eee)) (q (w 0x1c3e3bb87568dbb 0x19ba332c76b0cc9 0x1d8c326466f8eea 0x19c63b186708c9b) (w 0x18ca33bc7630ced 0x1d3c32746338ec6 0x1aa63a786a88c9f 0x18da37bc74f0ded))) (q (q (w 0x1d3c31c46378e9e 0x19663a786588c73 0x1942030c72100c1 0x1b3400346518d9a) (w 0x1263668048800f 0x32016c02d0019 0x1e1c006406d80da 0x86010800c8d9b)) (q (w 0x32015c02b0019 0xc4006402f805e 0x1a6034800c8063 0x32035c06b0019) (w 0x1fac00647138f92 0x1c663ed800c8e2b 0x32390c7d30019 0x1fcc006472b8f9e)))))) (q (q (q (q (q (w 0x1d5e3ff800c8e9f 0x323adc7fb0019 0x1f8c006475d8fae 0x1d863f3800c8ebf) (w 0x1d2006c7f70019 0x1e2c03a400b8016 0xe6011803880eb 0x4201ac0230069)) (q (w 0x1e401c40118046 0xd603c80348073 0xfa008c0790021 0x6401e403f8032) (w 0x10600c8040807b 0x82366c00f0d99 0x6401540218f12 0x1c4e3c787128057))) (q (q (w 0x1c5203ac79100e9 0x1e8438c47158f62 0x1c863cc87208e33 0x2a42395c7950e55) (w 0x1ee43a747638f4a 0x1d5e3e287568e9f 0x1d723adc7c10eb5 0x1ea43af475d8f3a)) (q (w 0x1d863d687608ebf 0x182a006c7bd0019 0x6bc495476b8b9e 0x15dc117857e8eeb) (w 0x1dee2a186048eef 0x125425e877700b9 0xc4017853a8f0f 0x1ec607582a08f17)))) (q (q (q (w 0x27604e84b90f0d 0x1e1e222815d0881 0x1f2641f80cf10d1 0x1023e7c00904f5) (w 0x60407a40418102 0x1f5e0c080f08fa7 0x135e26d807109ad 0x143226dc06f09bd)) (q (w 0x1f8e3a787db89e6 0x4da3f3c9a510c1 0x2ae43f347eb82fa 0x1fce27c8a9c8fcf) (w 0x3ca3fbc40906f9 0xb423240f38302 0x1b426c47fb8062 0x14fc29947ff80d2))) (q (q (w 0x15fc3bb821a9523 0x15da54ec073080a 0x18c26e4b6d96fe 0x5f409c4b9180ce) (w 0xe6c1ce85dc9727 0xffc20483aa8737 0x85610a857a972b 0x1d925cbc2d70c8d)) (q (w 0x23da4cac5f5132a 0x2e6627389c70966 0x138c04683ef11b1 0x123424484f509ee) (w 0x1b743878643086a 0x12a43b3876f12ba 0x186418383050be2 0xc163e88797100a))))) (q (q (q (q (w 0x934183c9a311ad 0x2e6e0b4812707de 0x2676179899d172d 0x4fc5cec2dd11dd) (w 0x9fc24684f7011a 0x1c3c1a78347086a 0x25d44ae89c30dba 0x6c42f884a90ece)) (q (w 0x217c44288a31172 0x23343e187fd105e 0x2e6a5d0c995173f 0x186427180b5015a) (w 0x10d42468489089e 0x1b7450089550c86 0x1d9c3b2876f12ba 0x21e425485f11382))) (q (q (w 0x21dc3ec880b10f6 0x220a5cdcb9f1742 0x2e6c42e8ba1933a 0x16f44534b9b973e) (w 0x189c5cd4ba39152 0xa403f88ee9737 0x138c05a80ad05ba 0x10d413f84f7089a)) (q (w 0x270c3878a010c86 0x1dbc1a7834712ba 0x285c4ba87670eca 0x1c3a50bc1b10bea) (w 0x2e9e3b38ba589e2 0x226a377c6330ddd 0xd3c2194ba989e2 0x29745d6c4b31757)))) (q (q (q (w 0x2d405682dd11e2 0xa0c13f84f509ee 0x2ebe4ae89c30e1e 0x2ec645c899d10a9) (w 0x1f9440b87ab175d 0x2ed64ce88ae9767 0x1e01b80070dcd 0x2e5a5dbc02907ea)) (q (w 0x25dc5cb4bb99386 0x2b40034bbb8bca 0xa42198435069a 0x1e27b84f509e2) (w 0x48409283c71739 0x25dc246848904fe 0x1c37d87050db6 0x6c45dd84f509ee))) (q (q (w 0x1e6c03f83f10052 0x1c24392844d09c6 0x14525cec4a91772 0x2e745da4bbd958a) (w 0x1c3c3be4bb58bde 0x2ae25e0ca1b177f 0x142c5d74bc38efa 0x2f0c4ae870f0866)) (q (w 0x20143cb87d10952 0x142e5d88bb510be 0xedc1a583c90a29 0x21421dbc3f5176e) (w 0x2ed645183c9933a 0x13dc5db450b8a16 0xab43004bc589e2 0x23c09e8126978f))))))) (q (q (q (q (q (q (w 0xd3c20c4bc982ca 0x1bfc3f7843306fe 0x1a2c5e4848d0e2e 0x93431d86590df2) (w 0x186430a83f102ca 0x113422784e309ce 0x1f6438487250efa 0x21dc43d84a91016)) (q (w 0x2f2e319868882cb 0x11345e2cbc50e1d 0x2f3e1838126979b 0x139c0b383f7049a) (w 0x1e0c39186190c2a 0x2b45e6866b1402 0x12241bf8347016a 0x1fbc2198435091a))) (q (q (w 0x12a40b2895d0dba 0x1f64405887b10f2 0x142c43b88850f3e 0x1d0410685608a17) (w 0x189c28547418db6 0xfd4003450b9736 0x261422684a90912 0x1bfc50186650dba)) (q (w 0x217a5cdc77f0efa 0x17bc5cd8619173a 0x2ecc3be4bd19762 0x22bc42986190362) (w 0x2f325dacbb517a2 0x12241bf8347015a 0x280c3f78433086a 0x5943bf895d0dba)))) (q (q (q (w 0x21ec43c84a90c32 0x59643b88850f3e 0x22b25e8c5f3116d 0xd345e24bd38be6) (w 0x1224219808b066e 0x1b744c284a9086a 0x2f142f988a0978b 0x2f445e9844d089e)) (q (w 0x1df437f8a031362 0x2ed45cf86190efe 0x288c42b416582ca 0x17fc15685431096) (w 0x20cc427847b0c06 0x10cc059834d068e 0x1f443cb8805086a 0x215c2de8858973f))) (q (q (w 0x2e7a5dac4f109e6 0x1c944b484e307e2 0x1c3c33386ad0d72 0x17bc5ce8623176a) (w 0x22ca5cfc2eb0952 0x13c427988b10b7a 0x2f4e3558b96978b 0x21543118bc51775)) (q (w 0x24244534b9f973e 0xab42a18867178b 0x222423d86030bfe 0x10cc059834d107a) (w 0x13cc5d14bd5886a 0x2f5437d8ac909e2 0x6c42548bb30d72 0x2e7c42988a50c46))))) (q (q (q (q (w 0x16f444e4b9f85d6 0x2e8e27884f31136 0x2e7c42886231776 0x12a450b8b9c973f) (w 0x285c5da8622942f 0x285e50b885d11aa 0x6c42fa8baf0ecd 0x206c42a88b7173b)) (q (w 0x1fa650b87af0fd2 0x1eac40b87e51739 0x1fa63f488ad10a6 0x1d9c3878ba30c45) (w 0x2e7c3f488a10bea 0x207400587148fd3 0x21f42de887e9037 0x106240ec4f109e6))) (q (q (w 0xd3c5e4868b0dee 0x1fbc219848d06fe 0x2b2433386fb0d1a 0xfc443b887b0952) (w 0x113422784e309ce 0x21dc25487090e4a 0x188c40e887b10f2 0xab423d86028def)) (q (w 0x207438786f68fdf 0x2f3424446f78c46 0x10d4056881d8dba 0x5943f486f6942f) (w 0x232a0b2c50b05d6 0x142e463860b0b12 0x1bde25384f3133a 0x1fa603f807b09d5)))) (q (q (q (w 0x21ca5cfc5430bfd 0x23c2464baf85da 0x1aac46b86db0c5e 0x138c1f88b9705de) (w 0x1e6c0b687e90dee 0x1c94226844f0052 0x13dc27a85ef0e12 0x19c432b46f79772)) (q (w 0x2b1e0d88ac68ce3 0x183a37bc6f71775 0x18643bf86af1552 0x142e279850b0362) (w 0x1cb45634bb3894e 0xeda563cbb31592 0xa43cd81250dde 0x1b74226848d0912))) (q (q (w 0x1dfc3be87311406 0x13cc27b84f509e2 0x12241d7857c876f 0x1aac30686db045a) (w 0x231c4e78b970b1e 0x173c1db86190f8a 0x13bc279850b098a 0x2b1c5dd81b10bde)) (q (w 0x2dc14043b78dee 0x494478866d0a17 0x191415e8ab30242 0x1df43c286af0d8a) (w 0xbcc16b86190efe 0x1e5c21784f509ee 0x1c3c5e146ef8fa2 0xedc42f86ef0def)))))) (q (q (q (q (q (w 0x1bbe09288ee876f 0x11e4563c2ad0c05 0x2dc31b86729767 0xede1db8bb0976b) (w 0xedc457899d10a5 0x2ec64ca885c876f 0x24d45cb4bb9933a 0x23345eac85f179b)) (q (w 0x17a41504bb99772 0x235c2c188f497af 0xedc5dc4bd98a1e 0x59626b82b902ca) (w 0x2da1dbc40b06ed 0x166c49e4bb98cda 0x2cea5edc4f9127b 0x19143c24bdd89f2))) (q (q (w 0x2f8630c8ab317bf 0x2f8e05984a90869 0xaea5f2c15f098d 0x1b1c38b8be7841a) (w 0x17d4577876497d3 0x1b7e37086de95df 0x7b40f5819b039d 0xb740d6827e83d7)) (q (w 0x1b8607382a085bb 0x12ac5f5c41709c5 0x11025f7ca5d17db 0x10442ef4bf188da) (w 0x2fd620884e297e7 0x2fde0df81bb11b1 0x118a27fc4ff0e1d 0x108c2368bf981ce)))) (q (q (q (w 0x230429e88ca97f7 0x2ffe2788ac897fb 0x1aac46589cb1182 0x23342358c01972e) (w 0x2f560b2885f17aa 0x300e40f87ed11ed 0x2f52602c46b0bfd 0x255c50d4c07933a)) (q (w 0x13cc38749578be6 0x17c4604c7671437 0x215c4e5885a9817 0x302c42e846b17b6) (w 0x301e5ea8165180e 0x2dc10886a30ce5 0x212c1118b710356 0xab4195827f0502))) (q (q (w 0x1a8e41982d70c06 0x11b435185f510b9 0x2acc09081251066 0x1b1432282bd0576) (w 0x1e1435786bb1362 0xb5c30c877f0efa 0x10bc0b2885505e6 0x1d32351cc0717aa)) (q (w 0x1a8a3a6c5870092 0x212a351cbd5133a 0x180c06c82ad0516 0x20cc31784730cea) (w 0x49409181a10676 0xaf415d84891566 0x199436286dd0c8a 0x1dfc3be87850d76))))) (q (q (q (q (w 0x112c17982d70c32 0x214425487d10f2e 0x25bc1824bd590aa 0x214442a8bd510ba) (w 0x2f562548ad8860b 0x2e5a5f5c4b317d5 0x30363bf8c078d5e 0x303e059896314a9)) (q (w 0x23d2608c97f172d 0xc12609c4b50966 0xc163518165133a 0x303c42484731801) (w 0x228c254885f0362 0x30561e584ec9803 0x22e46008b9d1199 0x1ff4417885f1146))) (q (q (w 0x1a8c0b283050f86 0xc16364878482cb 0x2eaa351c5ab0a65 0xf9c1aa44af895e) (w 0x110c22384751757 0x1faa600c4250976 0x17449284a3012a 0x10ec5a98c0102b6)) (q (w 0x183c305823b084a 0x12c1744b538976 0x183c305823b0572 0x10145c74c018976) (w 0xae46008b52982f 0x30662c7860c9803 0x127a60dcabd1139 0xc76307860b063a)))) (q (q (q (w 0x228a600cc010791 0xae4600883116a6 0x1abc3234c0182ca 0x183c16a877f183b) (w 0x6c428a4c1f8976 0x25e60d889789843 0x2ec65d88c1f1571 0x2f6627985a317b1)) (q (w 0x25e21e4cbb10791 0x233425d860f05aa 0xf261e4885f1146 0xf225d8c00b005d) (w 0xc1a1e4c1651802 0xcac04681290482 0xb5c15e82bb0502 0x1b143bf86af05e6))) (q (q (w 0xc1e3c286450efa 0xb7c600c0b50501 0x12d40c884e6983f 0x1a2c354826a9847) (w 0xa0402f808d0252 0xb5c183832b057a 0x19143be86c505e6 0x1dfc3578c1f0f0a)) (q (w 0xb5c0c6832c80bf 0xc1c0d9805e860f 0x1f44402848704fe 0x1dfc35782d705e6) (w 0xbcc30c87850c8a 0x27264e4828080bf 0x2e7a612c0b31566 0x13cc4544c2788f6)))))))) (q (q (q (q (q (q (q (w 0x4a449982109853 0x24ce2378b9e8423 0x17a615c34d0a29 0x2b8c089405f933a) (w 0x200c397881895c7 0x2b421b472f9012 0xfcc2714c2d869a 0xd161a28432985f)) (q (w 0x18cc618c0ad15d9 0x235c52e8c13068a 0x1d9c4ae865f0cc6 0x92c0f34c338bea) (w 0x13cc4624247848e 0x1e403e81ec986b 0x30e61ba8bb0986f 0x30ee238837308c9))) (q (q (w 0x9dc3ab4c3d81ce 0x18e42598344987f 0x3106344868b0c66 0x20bc3fe87c31739) (w 0x310e2398ac6973b 0x28bc44a86b51195 0x64c14086b31376 0x21cc62188490166)) (q (w 0x2b62622c2d705da 0x24344b4834d177a 0xb5c13f86b10d66 0x311e4af8434977b) (w 0x11ec44a81b11779 0x21cc5dec2ad0c06 0x217c5ce88cd05da 0x312e1348a5c9893)))) (q (q (q (w 0x2a1425a84b30cbe 0x190c36884351306 0x1acc4e18a0112d2 0xbc40c982810d56) (w 0x212405982d705de 0x1f0c62288af1892 0x2e74466882f0ffa 0x7045fe4c4590be)) (q (w 0x2e5c35588e70512 0x11cc62185ff10e6 0x9a4620812897fb 0xcac06981b9027a) (w 0xa2415e8307065a 0x25244b486d10516 0x1aac35989c311ce 0x2ef44398b9705ae))) (q (q (w 0x1f0c2438bfd115e 0x2e74466882f0ffa 0x30925cecc4510be 0x2ff64248bbd85ae) (w 0x17e02f8c45173a 0x19340dd801103d1 0x297432b88f10377 0x5925cec0b5015a)) (q (w 0x186202fc3c900be 0x138451741658efa 0x2cc019834d15b2 0x26ec4b486b10dda) (w 0x304c52a43c98d66 0x18c627b863089c3 0x310652e83450c5d 0xe2a622c53f13ad))))) (q (q (q (q (w 0x310446b4c49869a 0x28144f54c418cbe 0x31361fc844c940b 0x10d2627c4f111c1) (w 0x2b40944c51815a 0x2fe2629cc1f0502 0x4a262ac42908e6 0x23c2274c578d16)) (q (w 0x69e0d388ee98b3 0x2d4262dc0e70231 0x10542754c5d814e 0x31862cd88be98bf) (w 0x2da631c08b089d 0x17d43fc46718ce2 0x5b40b3810098cb 0x10541af838c98cf))) (q (q (w 0x5a4047812898d3 0x23ae0e088ea8253 0x15e25b0c12916c1 0x270c57d4c6b840a) (w 0x31be2fa876718db 0x29ba638c2f31779 0xf5447742df85be 0x2f62537c4f709ea)) (q (w 0x1b143684c738362 0x31de1fc838898eb 0x31e60a78095017d 0x7a263dc3af0aed) (w 0x8c0138c7d8362 0x32060eb853a98ff 0x320e27583cd09cd 0x292639c5a118e5)))) (q (q (q (w 0x6dc50f4c8582fa 0x321e090848c943f 0x29a2644c40909b9 0x32363228c8b85e6) (w 0x12b46434c8f8f0a 0x10b413b85ec990f 0x324e05a84349923 0x323c55c4c95896a)) (q (w 0x237623788dc991f 0x301e60386d31915 0x1dea64bc2d50579 0x314227477b88f6) (w 0x18cc3448c529933 0x199419c81690342 0xb5c2268c59089e 0x13a2629ca030d5e))) (q (q (w 0x27aa64dc07f00f6 0x1e062d283610f02 0x211445a8c551155 0x12ec2214c5590de) (w 0x11b42214c9d884a 0x244e0d28912993f 0x328621184690881 0x328e0c8814909cd)) (q (w 0x195a652c35b0899 0x31e4223464d8c9a 0xd52654c49f194f 0x32ae22083d987b2) (w 0x2b02656c1930661 0x23cc52e4caf894e 0x32c602486f891e7 0x1142659c4f90e1d)))))) (q (q (q (q (q (w 0x30da65ac029004a 0x258421b4c378362 0x32de27988e092c3 0xba265cc6311591) (w 0x1a0c3884cbb8476 0x24741404cbd8202 0x32fe059891d8bea 0x306a660c093017d)) (q (w 0xde260dc5810b12 0x33162328cc38812 0x331e00d801f0891 0x3282664c5ab0a69) (w 0x2a41404ccb86a6 0x75415581fe999b 0xa2c124828c999f 0x334e0bc80ee99a3))) (q (q (w 0x1a8a66ac4f70e1d 0x6ac47646a38a06 0x335e27b866491db 0x9fa66cc30f0595) (w 0xbdc32f4cdb8d5e 0x147a66ec28b19a2 0x8b41694cdf925e 0x240c35c4ce1859a)) (q (w 0x1c3c35c49038516 0xb9c1f3805c99c7 0x12ec307860b05ca 0xf9c3054ce596a6) (w 0xa2a1f3c9cf00ba 0x33a61768ce799c6 0xf9e17282e707cd 0x33ae1b3836911b1)))) (q (q (q (w 0x1482676c5490759 0x33be2288acb9596 0x44a55ec1b31579 0x98418c817f02ea) (w 0x44a678c6230c4e 0x5dc0ca4cf3832a 0x11cc3e9811319eb 0x6c00c800919e2)) (q (w 0x5d43134cf18c06 0x17ac23589d099ef 0x1986341866099f3 0xd3413f895b0a29) (w 0xabc3d287210362 0x2408a811308f6 0x1c424adc01b0032 0x33c0c98aeb0cc2))) (q (q (w 0x33d44ad872b0cc3 0x1f3c15f86270fa6 0x1ea402880090f3a 0x16043d685eb0876) (w 0x33ee30782d50c16 0x183c67d827505d1 0x128a67dc05300a2 0x2f743dc4cfd880a)) (q (w 0x33fe0c384e697bb 0x31462981130952 0x190c22782bb057a 0x1e0c3ca8a030d8a) (w 0x2ef4155877f0efa 0xb5c179805f0c32 0x6400782750f42 0x10ec3d487890036))))) (q (q (q (q (w 0x1eb467d87c50bd6 0x2e6e5cd89a498a7 0x113427183f1000d 0x1bfc50186650c86) (w 0x3c4d2877f0f06 0x5c467a849e800f 0x127a680c5eb032a 0x17ac3e980f502f2)) (q (w 0x160416a895a9a07 0x3404681860b0c1e 0x1440048b9b0e2a 0x314c3ce8b430f2a) (w 0x1eb42f5843b0f52 0x29524adccfb0f8a 0x23ba5cdcaeb120e 0x2d4629c34f068e))) (q (q (w 0x33ee62881b30356 0x2c2c3908c4f0f49 0x2429e854b0a92 0x34062a78604989f) (w 0x1e72681c3150f9d 0x101c2524d0596e6 0x1f3c18b8075119e 0x1e44029805100aa)) (q (w 0x188c31382610bd6 0x16e42e18596919f 0xc4c15f80750c1a 0x188c130805300aa) (w 0x2c145264d078c4e 0x11d423c87a50e56 0x2c2c46784c713a2 0x17ac02880550012)))) (q (q (q (w 0x1f3a467cd07094e 0x171c03a8b05862e 0x189c1308d07119e 0x150c1bb48cf8c46) (w 0x97429a853b1a0f 0x14ea684c5e900ea 0x102418c829b8536 0x60c2f48d0900e6)) (q (w 0x29345018be89a13 0x274423a87a505ae 0x2a7438a84c70f72 0x3c02a8009099e) (w 0x17a43c7878900a2 0xbac3d084a70bd6 0x340c03a4d0b8c42 0x60c6848b0b1a16))) (q (q (w 0x256c00488cf0c42 0x17f41524d098f5a 0x1d8c06283a7074a 0x1ab43848363089e) (w 0x1ee427c87cf0e1e 0x16ec2e2825f0842 0x7c00c805500ea 0x1fdc6848625081a)) (q (w 0x24585895b119e 0x2d043d247f78f5a 0x134426389d108ea 0x14402a8b0b0fee) (w 0x1eb44ad88cf0bd6 0x2468486250b32 0xa4c2fe85368fef 0x14b41524d0b8bd2))))))) (q (q (q (q (q (q (w 0xddc3e78d0b0c02 0x60426389d108ea 0x1fdc2e4807509a2 0x1546848625081a) (w 0x256c46785eb00a2 0x16f431247f78f5a 0x343629e800c9a13 0x1e52687c0090c02)) (q (w 0x131c5cd84d119e6 0x6c00c80550f52 0x9d43ce84a700a2 0x34462cc8b3899e7) (w 0xa2c175862509e2 0x293406787110d82 0x11e43d2872b06c6 0x343c5858cf308ea))) (q (q (w 0x2446787d30c06 0x1fdc13a879d12b6 0x2d045854cf38f5a 0x166420683770a6e) (w 0xa2c0db82eb0c4a 0x2bac38886c1051a 0x17f43d2872b019e 0x17a44e8847508f2)) (q (w 0x256c00488cf0bd6 0x1eb43fb82750f3a 0x2c243d24b4199e6 0x4542e4847b1616) (w 0x1d41888cf50c4a 0x2e6c26784d10f2a 0x1f4c5a087a9098e 0x233c3fb82750f3a)))) (q (q (q (w 0x14400d801900aa 0x1eb4004895b094e 0xab4003879c8fef 0x1ed2003c7a9094e) (w 0x2458488cf9a1a 0x9d45cd879c9683 0xaac0d8872099e7 0x1cac679827b181e)) (q (w 0x1ea42538009000e 0x33ce4fb84e6800f 0x1d743da83591a15 0x245758a4d089a) (w 0x6dc53d879c9a27 0x17f42f485371a16 0x6dc1498d0494f7 0xd641bb85bf0a6a))) (q (q (w 0x13cc3da874f14f6 0x1c4438786c109e2 0x1e943958d130e12 0x274423a84790bfa) (w 0x256c2f585e9000e 0x1eb43fb87c50012 0x29ee0048d0c800f 0x1d3c682c5890aed)) (q (w 0x18543de85990b36 0x12241d785e90012 0x1c2450186dd0efe 0x1e946878b0b149a) (w 0x129c25d84750e2a 0x1f143d6800912b6 0x1e923fbc0070fee 0x1ea430085491682))))) (q (q (q (q (w 0x256c25387f7001a 0x1fde00387ad0012 0x47408c81730329 0x1ea457c879502e7) (w 0x129c00387f7088a 0x7c00d801912b6 0x2baa003c5eb00a2 0x30823fbc0b315ae)) (q (w 0x13dc477495b921a 0x6462d48ef89ea 0x15240064ad78036 0x180a62dc0091683) (w 0x343e2398d0d855e 0x1cb42cd81c119bd 0x9d44a687b90f3a 0x1c6427881b10b12))) (q (q (w 0xb5c58587210c1a 0x14f42a587c505aa 0x243de80ff189e 0x1c67c87a9069a) (w 0x1c8262dcc5b0f4a 0x14f42a58b0b1602 0x25841414cdf8012 0x1e944b0c1b1069a)) (q (w 0x16042c487e29a27 0xbe461282d50c1a 0xaac3ce80ff0f8a 0xd344b38d130f32) (w 0x11cc39580b30f4a 0x1ea42ff846f0012 0x316c300800719f2 0x13aa003c009001a)))) (q (q (q (w 0xf2414147e38c86 0x13dc47843c98362 0x16dc0ec496789ea 0x1d262dc5330a6e) (w 0xcb267cc5bb0b72 0x344e0c989af935e 0x1eb268ac96f0fcd 0x61c0894d17889e)) (q (w 0xcb468dc0c51a33 0x1dc447386450516 0x6417c85f50eca 0x24003875b0036) (w 0x347e4cd875a9a3b 0x34861798009000e 0x34743ae82750f42 0x1c3ad8cbf0f2a))) (q (q (w 0x640b94d1d8012 0x189a691c0510036 0x61c19682eb19ea 0x326664c81129a4b) (w 0x1dc450086451a4a 0x6c00c85f50eca 0x24003875b00a2 0x39467c86229a4b)) (q (w 0x33dc0ca4d2788b6 0x349c0898cf799ea 0x646918d250ec2 0x34743e280510036) (w 0x32fc3954d1d8012 0x24003875b1a3a 0x2c161898b049a3b 0x340e03a8b5b1a05)))))) (q (q (w 0x1d9a692c1b11561 0x302c3dc4d278e1e 0x347416a860d0b12 0x347600480070eb6) (w 0x1c694c5f10eb5 0x13e446a4d2b8012 0x16b458587b91a5b 0x1d6c3128d2f8b66)) (w 0x698c009000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,16711573637),(5,927837191354343568),(6,1966226),(8,145140366901257),(11,11953868503918762827842),(16,1196039),(21,1196169),(22,10134634628),(23,11208376452),(24,13355860100),(26,145138219417609),(27,12027736546106405347394),(28,145140367032329),(30,92369178460297),(31,109961364504713),(32,13423149193),(36,15089778950057228369924),(47,17047027771),(48,14942214005766452543494),(52,10671505540),(53,11745247364),(54,13892731012),(58,113261375897733),(72,1932058535269662739),(76,116562393735313),(78,589330491430676115860351524996),(81,128658296758419),(85,359028303870629451561504546837),(88,15570444397),(91,10182981046451145187346),(95,85772108734610),(96,116558702747794),(97,116558702772373),(107,10256632915856673923090),(108,10256777031044749778962),(109,10256777044239291965458),(119,819742003801809042),(120,963857191877664914),(121,1004420376862851223),(122,963870386419851410),(124,1724912746170343449),(127,140204444623063),(130,1053961619548086380),(148,1270064574820999191),(178,27918327870),(183,15347970310097510547478),(185,7969822187946138304648),(197,193519415451673),(202,10805821596),(203,10805821592),(204,10805805208),(209,1810577),(211,12629004707941658114783833872163454980),(218,1409189),(221,983013855503596981728575774744),(228,10846928735012546469922),(229,10847144907794660253730),(230,10847144912193109426215),(231,10847144912193109418018),(236,100067236446375),(237,126455515512999),(238,126456052433063),(245,732949363068065809792615391240),(259,140203706269759),(262,7017978669840536462358482102829060),(264,17614096474918247351157474233877225490),(266,8781713157803979694253),(275,175924880646176),(291,1333126515751460900),(309,1369121227842879528),(312,97318457409704),(313,131953275027628),(327,13209017231312444448806),(331,193520221020221),(333,71939609680754869964038323),(355,65289927187904618030112904),(366,169328750469161),(367,169328750338073),(386,3137851),(387,175926021677087),(397,139650796044470),(398,8191345281055679709316),(414,15827747808692906000451),(418,1531274456545730627),(424,12027664488512367419458),(426,13691846853),(427,14228750533),(437,8818439988574923710608),(438,136902687924377),(443,117661570236615),(444,126457663258823),(445,126458200129735),(446,126458200178887),(461,72846562344929316084162736),(475,131406002454727),(484,382846103252574228),(492,13624737989),(497,130306155331784),(499,7859200288443260338308),(505,210015244394575),(524,1513254010252525640),(527,114912791199944),(528,131955422773452),(541,120960574963845),(542,128657424294033),(585,27717001271),(599,186923084324941),(619,139652943790294),(621,1144036915261587631),(624,118789505945937598170136580),(639,27985272899),(640,8523817015),(645,93097471091390490052067346),(696,2924855),(697,1076473574331080875),(711,1067482314773233796),(743,16711917713),(747,1121523862779265176),(754,3539042),(771,1121523864054464665),(781,210015244632123),(789,1582161660512826952449269436645382),(790,968391031162069145),(791,14499438098204019703812),(792,1769969080590188548),(793,14647012050793696116740),(794,210562651430980),(795,14794586003383372529668),(796,14794631044877875544068),(797,15089787958356128956422),(798,1585317651268821061),(799,892989),(800,9187532510326904512532),(801,3514721),(802,3547457),(803,20670021673),(806,9777116656828877504516),(807,3285257),(808,3350793),(809,2892119),(810,118788325313782835046383620),(811,14610163604140780027908),(812,14794640053176776130566),(813,14942204997467551956996),(814,3473506),(815,14351918195407746891782),(816,47834460512281),(817,14610172612439680614406),(818,3448930),(819,3506274),(820,5),(821,3514711),(823,3219733),(824,1703910586891928834940339568640004),(827,3252503),(831,3449113),(832,1040453574143418569),(833,3547417),(834,3186971),(835,855787295843999891),(838,3514715),(839,20669898788),(841,3252519),(845,3449129),(846,3481897),(848,3547433),(849,1085496718383702214),(852,3285297),(854,6577381446),(855,3449141),(858,136905372655817),(859,1085447233313038439),(861,3449143),(864,3547447),(865,1612349146650828835),(866,3416379),(868,3547451),(870,1196037),(876,210560637960224),(877,3383643),(878,3416411),(879,2679109),(880,7932955736791659724953),(882,3252551),(885,3449161),(886,3481929),(887,123875410563966681466545386598760192196612),(891,8523628603),(894,1085497815008977040),(895,3449173),(897,2793570),(899,495455339551440964),(901,23019380846),(903,3416162),(905,1196049),(906,14630928474),(908,12483444794),(912,11275485224),(916,69827109412967),(917,10201743384),(919,1121476027580071960),(920,3449189),(921,927846537807249552),(924,20670750780),(926,197370860912702),(927,53882244472900),(928,562164749229097570219611947317471586861060),(929,3416427),(931,3481963),(934,32947139636540034250833924),(935,15704670314),(936,274854729019061305799199555590),(938,999919528296767686),(939,17046847614),(940,170428262178854),(941,16644194424),(942,12215009334),(943,14228275284),(944,14362493014),(945,13422968904),(948,23958356004),(949,16712040593),(953,11252865191024542220294),(954,1603340847884378153),(955,1071985919098699949),(956,66527836299334),(957,1121523314298650777),(960,572013784102199369),(963,972894631594852509),(965,1071983720074985604),(973,983045),(984,7932955736791659724947),(996,8043600154838470156311),(997,20669898793),(999,102266796662917),(1001,1004420376862843026),(1003,1004420374849577106),(1005,195720318378052),(1007,486445390779555913),(1009,28790358048),(1011,210019204644991),(1012,2883601),(1013,1004404981955256466),(1015,136902688039065),(1017,1612358492768493606),(1019,391859900852396057),(1021,972895731106070660),(1023,1004422578033541252),(1037,981897980142665818),(1038,8458611583518269317304675373039620),(1127,1121524410118873190),(1128,69823841800875090709463190),(1129,7969961829224420925593),(1130,991330),(1131,14462598659850004201478),(1132,1582191371073917402547305542893572),(1133,2089281327771555914135819929124868),(1134,9187519002281500098761),(1135,12433456811741953523718),(1136,441399497625927721),(1137,7248560196),(1138,441403346722037796),(1139,3383607),(1140,3088695),(1141,544992183921860649),(1142,188186834612586615306801168388),(1143,245135098992517561557031370756),(1144,14351864145614343290884),(1145,14124589081765993300745836561944330244),(1146,14499483139698522718212),(1147,1582216129875072045039775274549252),(1148,124258908332215),(1149,8744815140767158894724),(1150,995415925716025476),(1151,53881774571545),(1152,129208120131762),(1153,279256165936971796),(1154,140202162503839),(1155,2810197),(1156,1396172513494884393),(1157,1396163717401862169),(1158,3481957),(1159,140202162446495),(1160,8191345281055680061587),(1161,20670881941),(1162,1148548761293119647),(1163,3481959),(1164,2941239),(1165,2089303614319446410256819423412228),(1166,8120664084),(1167,3088741),(1168,140203907596495),(1169,13758865594),(1170,1679563),(1171,1076469725167599760),(1172,1121518367436087446),(1173,195720318345252),(1174,1603335349118509092),(1175,3383655),(1176,31133455732197361558257684),(1177,136904701567177),(1178,2531449),(1179,1148550411701772433),(1180,968391031363518614),(1181,188023401275471),(1182,69826169856098),(1183,3137879),(1184,572017631654625342),(1185,1040449725718405270),(1186,2523141),(1187,9408924972109151125670),(1188,3383611),(1189,12282388625),(1190,195719982514212),(1191,9408825884121859932310),(1192,2924665),(1193,1531274456545697812),(1194,3383679),(1195,69827109019703),(1196,69827109437502),(1197,233653469216809),(1198,3416405),(1199,22884614164),(1200,46734143463444),(1201,22884417556),(1202,2924885),(1203,1751954682080706564),(1204,3514709),(1205,27984691220),(1206,13208364209366475923529),(1207,3137657),(1208,3407993),(1209,128657424261157),(1210,66526628192324),(1211,3547445),(1212,8120664105),(1213,8080642293666678038678),(1214,441403346722037801),(1215,2548021),(1216,968391031161823382),(1217,1585455091161882656),(1218,22817710085),(1219,1121523864994226360),(1220,3137845),(1221,140203907670206),(1222,27717001326),(1223,1058466323385409690),(1224,6577160212),(1225,2531426),(1226,8523817019),(1227,1720563082667417679),(1228,25301082174),(1229,8523817022),(1230,8523309097),(1231,9408681751339450286230),(1232,204805),(1233,3219739),(1234,25636626487),(1235,170432825581606),(1236,1802301),(1237,761917),(1238,1144036913717887150),(1239,66524614721568),(1240,3449209),(1241,2629943),(1242,8117540287063797637321),(1243,136905372664009),(1244,66526292525078),(1245,3514649),(1246,1085497812794343556),(1247,3416421),(1248,8523817070),(1249,3416373),(1250,2302073),(1251,1720568580225490976),(1252,21542436884),(1253,136905372786904),(1254,8120926233),(1255,995412627181142148),(1256,118761551708293),(1257,25703448608),(1258,23690469486),(1259,8781695141208057897161),(1260,140203236507855),(1261,140203236450511),(1262,8892375593004656287920),(1263,1148521271623344282),(1264,27716673606),(1265,196819494158374),(1266,196819964190790),(1267,23891599365),(1268,1062978719843696751),(1269,210015244574799),(1270,66527366266918),(1271,8080529691030267969683),(1272,153933305774088),(1273,855786745484230717),(1274,229253879201812),(1275,2892117),(1276,1603418372716699653),(1277,71939794188723605458084010),(1278,4685968450061441941540),(1279,70730351792736862132076698),(1280,3383639),(1281,3449175),(1282,572013783364001862),(1283,69824827408446),(1284,8560325196877145907345),(1285,828762948696719399),(1286,140203907703006),(1287,441403346721996836),(1288,1071984270165958695),(1289,210015244632119),(1290,23624130592),(1291,69292946706200224112004937696271679492),(1292,1441212907815034912),(1293,3416171),(1294,170435509993527),(1295,1071983720074371111),(1296,8892375605650315206863),(1297,51509674140279809521464314398301536260),(1298,8892402627248079315110),(1299,8781695141208057831625),(1300,9408924972659309617328),(1301,1085495067438309552),(1302,67103463630901187827941534),(1303,10330505466592283009044),(1304,70730351788226115544768659),(1305,8892375605649106927791),(1306,14832795845),(1307,14631420107),(1308,70126220762173494508462216),(1309,1117025214779031651),(1310,1085484620802293892),(1311,999920078253891738),(1312,169881795051556),(1313,196269000269892),(1314,140203907539151),(1315,72846488539936973401940144),(1316,169330495422489),(1317,2547993),(1318,188023401275465),(1319,8080624266071344644251),(1320,846779546229620799),(1321,1603340847549161545),(1322,186923151433753),(1323,172627486793754),(1324,13134982580128516423765),(1325,136904835915921),(1326,14315015698961427202052),(1327,153937332346902),(1328,20670013476),(1329,8191322758108935610527),(1330,153933305790472),(1331,175926021677088),(1332,175926021677081),(1333,96723474268936069720817689),(1334,186922681532441),(1335,2211027787034959327133981414047748),(1336,7969876225090996854855),(1337,210015244607591),(1338,1720514705363918951),(1339,170430141227039),(1340,59380809244745),(1341,136904835915909),(1342,1540278906014588953),(1343,1441185969645920293),(1344,1582216129875072058551673668288516),(1345,153933574250518),(1346,175925887369241),(1347,10883876259756947587076),(1348,824256599484973119),(1349,572017629976780838),(1350,103916332523676),(1351,136905372786872),(1352,8892402627248079315142),(1353,195720251088973),(1354,13208332681418425950249),(1355,12617359453),(1356,170428262178838),(1357,1396163717200535577),(1358,8781708649257959547066),(1359,9187523484437563342993),(1360,136904835408017),(1361,169337475473444),(1362,13208440772759500111942),(1363,1933373),(1364,20671078436),(1365,5152328797157180613623388487155886),(1366,572017633064140836),(1367,14832050201),(1368,66527702040612),(1369,175926021685273),(1370,1441221703773937689),(1371,1540205),(1372,25636626491),(1373,70730351788228314702381210),(1374,195720318378029),(1375,25637150847),(1376,15839494205),(1377,1802349),(1378,893021),(1379,136903694672025),(1380,3383394),(1381,1544791303614152742),(1382,544989436686442532),(1383,2924642),(1384,7248560164),(1385,53881908682777),(1386,8560226109437798056007),(1387,7969961814929762885765),(1388,186923151433801),(1389,8560325195777500061841),(1390,9187564044874977255511),(1391,1085498367852282032),(1392,140203907702929),(1393,124828379997689650355437655),(1394,3449191),(1395,66526628192329),(1396,8120885270),(1397,188022327271449),(1398,66526628192276),(1399,13355655255),(1400,195728975347748),(1401,3088727),(1402,10134429783),(1403,140203907670238),(1404,6174711833),(1405,20669866004),(1406,1196177),(1407,50583373799449),(1408,195719982514217),(1409,169328817545236),(1410,1148522920353718405),(1411,2810167),(1412,463921344993206345),(1413,15436234854),(1414,140203505017054),(1415,65591974179868388673921171),(1416,69823149563942),(1417,13208364209366475661353),(1418,1612349146650828841),(1419,169330495225881),(1420,614088383898493834126666432648),(1421,1121523315238314129),(1422,25301082167),(1423,2941269),(1424,229254349103177),(1425,24093122670),(1426,9187564047074940551344),(1427,1121528814340202641),(1428,28186763326),(1429,136349173669998),(1430,15705358435),(1431,195719646969897),(1432,195720318345257),(1433,196819964190758),(1434,59380205264969),(1435,9150512897751291920504),(1436,495452590436966470),(1437,495452590436966473),(1438,100065289953401),(1439,59380540604457),(1440,136904835670162),(1441,69824827285529),(1442,1878095057018912827),(1443,1612349146651091017),(1444,999917878962200774),(1445,65287897892914880188579864),(1446,1121528808098226287),(1447,71032767638504118662086810),(1448,1121517267924459668),(1449,1121516718034206864),(1450,69520613784891705132548137),(1451,131957302050973),(1452,140203705983151),(1453,140203907309743),(1454,53881774506009),(1455,53882244472905),(1456,6369374852115496924540640952549399),(1457,8523251547150365376681),(1458,1148548761561784510),(1459,200569863221943473470368251910),(1460,1148547113099706558),(1461,7822104082230603603991),(1462,596759038692808002157692452996),(1463,20671078549),(1464,170427993694255),(1465,391851654179504153),(1466,193524851769424),(1467,13503516617595767341102),(1468,23624032288),(1469,130307832791211),(1470,8670825501939333480621),(1471,8892398125842777112708),(1472,8228103644170304241823),(1473,8154316667875466035357),(1474,1062978720179642575),(1475,1085497268139319472),(1476,1085495068512084144),(1477,8670969634721743126735),(1478,8523251548799699968169),(1479,128656686538949),(1480,139652943790225),(1481,1004422574141300882),(1482,8560293671679284551816),(1483,20670013481),(1484,4259921471595192253195511474854563887703965700),(1485,414379000178597913),(1486,221502905505448445488626938846289769155478990721433604),(1487,136904701575369),(1488,1116994970693074985),(1489,1148549310846885972),(1490,3416167),(1491,3088487),(1492,126458065084500),(1493,15906439365),(1494,22817710157),(1495,1144014369366466619),(1496,7600842276523323031684),(1497,136903493345433),(1498,1703885825068828578298268649308164),(1499,252562438029986288850331385860),(1500,14315051718962084749330),(1501,6577152041),(1502,46733405413401),(1503,3137634),(1504,69825565515831),(1505,27918327867),(1506,93700237486225270851952681),(1507,136904768413849),(1508,1270046982970499095),(1509,10441154401987918348292),(1510,8120655913),(1511,1582171564033141253508066162376710),(1512,206724830806106),(1513,27649335337),(1514,186923084324937),(1515,1022421581367271574),(1516,3969705527226055608408041352943449498923876356),(1517,8523702375),(1518,8633675265726562885705),(1519,3137857),(1520,69823149604889),(1521,186923084324889),(1522,995415378645057725),(1523,471002970187859027444629239191988552646660),(1524,69786640224344146634757949970062557188),(1525,193519751372873),(1526,193520154026057),(1527,960747859315217389068165971972),(1528,8117535783464170193049),(1529,1085498367919128657),(1530,23624032348),(1531,17115392637100354808231985657279463428),(1532,8191327264458147291289),(1533,999917329071923353),(1534,9371630605862749847611),(1535,3383399),(1536,169330495422493),(1537,4665206772184756009858194104090628),(1538,136904768676053),(1539,69822948122649),(1540,3088491),(1541,991339),(1542,25703178281),(1543,50583239426073),(1544,20871340073),(1545,14499559723433250127876),(1546,1585317651537240096),(1547,128657827389637),(1548,1058449276995240068),(1549,13135167278297752698916),(1550,28253323305),(1551,169330495414301),(1552,195720318058537),(1553,23623016477),(1554,46733405421593),(1555,136904701452441),(1556,128657222557782),(1557,1603340846676647972),(1558,186922681573395),(1559,1720568580225597519),(1560,66526628192275),(1561,164710790219331283915305990481483841716228),(1562,136355146301539),(1563,19864559633),(1564,571993285255237832812925157508),(1565,8523364151435908554902),(1566,8523364151435908800665),(1567,139650259116158),(1568,31057935743269785079670584613980085083178251894788),(1569,136903627563161),(1570,8892402627248079429833),(1571,50583239622676),(1572,1477227411921223688),(1573,117268608628417157407047684),(1574,188023938146383),(1575,9187564044319583805500),(1576,186923151433747),(1577,1724175665335251888982071854546948),(1578,75264487708014647781539864),(1579,14757800599428658323474),(1580,188022327042067),(1581,72846340961487381033566376),(1582,1121517267924459541),(1583,193519348686880),(1584,9150620958301275152491),(1585,188022326992915),(1586,25234964487),(1587,1261042532360593416),(1588,1477228511835529224),(1589,1071986469458690091),(1590,27984732180),(1591,8120508436),(1592,69824693100569),(1593,484583194241461855984767061255241351610372),(1594,2629947),(1595,12101564055897871294532),(1596,10403119253),(1597,1071986469458690123),(1598,162730472685576),(1599,19864559623),(1600,8781690634857772146863),(1601,23622950944),(1602,67405362877754689415446675),(1603,190221618995229),(1604,1144036915529965726),(1605,175930383753241),(1606,238052790722585),(1607,8523309081),(1608,124259512279187),(1609,186923151433757),(1610,22817710109),(1611,1414234191004393498),(1612,103369946699529982504403031),(1613,23623073809),(1614,120411020501140),(1615,8117535783464169840788),(1616,990910129817329860),(1617,23622557717),(1618,188022327418947),(1619,8117526774614708150424),(1620,67103500542409781875867800),(1621,8117540287063797620936),(1622,175926021586969),(1623,15838453821),(1624,12433447803443052937220),(1625,27985272935),(1626,22951944199),(1627,481931894272262185),(1628,1860202701346881540),(1629,130304812990620),(1630,1544752266052026376),(1631,66526158225433),(1632,85772108750997),(1633,126458804109511),(1634,69521462848593783112138902),(1635,120960776315013),(1636,8892389116999288766630),(1637,990910129817362633),(1638,169328817414163),(1639,75264192600692997936677000),(1640,170427993677846),(1641,819740354534367378),(1642,3416099),(1643,3448867),(1644,9408686257138436554922),(1645,28253323300),(1646,117579473290159396143366150),(1647,13135203309295204606020),(1648,855786745484386458),(1649,2547810),(1650,9187464954136960827524),(1651,53880230961174),(1652,53880029634582),(1653,17115575191167699038926681480905146372),(1654,75264524574546076341141640),(1655,3800470679781103681558),(1656,631424682530832508682096550021),(1657,22884876320),(1658,14966595740),(1659,17114079388),(1660,1148550412170936453),(1661,6896247071901015938250420915322884),(1662,8228238769203099328666),(1663,23623639132),(1664,1121515067961442473),(1665,77077913258922676503953541),(1666,1085498367852429514),(1667,9187528014428490023111),(1668,140203505017022),(1669,75264155644162703145492659),(1670,136903694557337),(1671,136903627448473),(1672,1076416942367760454),(1673,66524614721561),(1674,102266796236921),(1675,188030850736150),(1676,6789090952341407989793),(1677,6789090951241090211863),(1678,1085468677279621205),(1679,136349240778814),(1680,98415217205307),(1681,118759605084293),(1682,66527702040617),(1683,3088482),(1684,25234964626),(1685,25234399365),(1686,8121049191),(1687,9408924976503506116729),(1688,1148550408882774149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27343b28ae30f29 0x134c67a87ad0bea 0x14400c85b90c46 0x111c25380070eb6) (w 0x17ac0048d1d0ebe 0x2c14681801f0036 0x26943ce4ae39a62 0x1c643b2827512aa)) (q (w 0x1c3ad8d210bea 0x2b8c3e28b058012 0x1c3c283843295c7 0x10c4141450792ba) (w 0x1c697875a9a07 0x284c3ce4d1d8012 0x255430d871904ea 0x34743e285990eca))) (q (q (w 0x1c3ad85f30012 0x71467540078012 0xd6429d8b0b038e 0x1eb406980d5089a) (w 0x17a43c78789001e 0x6dc1458a010012 0x1e7417588e70512 0x2c143e286250522)) (q (w 0x1f3a68ecae3000e 0x3474269807516b6 0x189414886230306 0x2b8c0038b050f8a) (w 0x15e2003cd2b0eca 0x6cc34742918432 0x1f3e2e480748d1f 0x1e00480070019)))) (q (q (q (w 0x13c43a785bd0f69 0xcb2571c00909e6 0x34760c88b0585c6 0x10d2690c47108c5) (w 0x10d2695c14b028e 0x34ac19681450286 0xf2c1e68432828b 0x3140738d16879b)) (q (w 0xc1e17883069a2f 0x17b2695c7710be9 0x11a41bc4d2f89de 0x239c1464d3188ce) (w 0x113a699c5f70eca 0x29345854d3581aa 0x34e629c87b49a6f 0x33ac69dc4fd0e1d))) (q (q (w 0xd8c27886ac9a7b 0x274621189d09a7f 0x1234175811f0599 0x10942234d418c32) (w 0x6c6a2c4bb1a87 0xe1c20c4d47803e 0x168432f4d498206 0x35360ec853a9a97)) (q (w 0x2dce0e0836316e5 0x14321e4c0b30791 0x257c52a4d4f9586 0x19843ce495f8166) (w 0x354650a860a8cc3 0xb4c037821d0ad2 0x1c642068b9309b2 0xbac17686270c4a))))) (q (q (q (q (w 0x280c36087270516 0x2d0c22787c50e22 0x33c330875f1a8e 0x14c02880090896) (w 0x354e0c9879d000e 0xb4a6aac46b13a1 0x13545c9807504b6 0x189431384cb09a6)) (q (w 0xbb417c87190f8a 0x1c028800905d6 0x152c0064d578f3a 0x180c2ff82b11ab3) (w 0x254a6adc00901ee 0x10a42f684ef0e06 0xb5430784a7098e 0x1c0288055184a))) (q (q (w 0x355c6aa87a90166 0x1d846ad846f0f4a 0x1eb26a9c0091aa6 0x355e21d842315d6) (w 0x127431483ed0ae5 0x132c165842911ae 0xb54170871511ea 0x12a425984b50ec2)) (q (w 0x355c3d48661197e 0x1e240078055094e 0x1d9450080070f1e 0xbac6a9875b0bea) (w 0xbe43e282f705ea 0x243ce82ed0e32 0x246a9875b139a 0x1d7c5578d568ae7)))) (q (q (q (w 0x1c840f281030166 0xcc40db826503f2 0x26ec32285730512 0x1dbc3b888e71402) (w 0x740c985f50eca 0x1e7407b82b50032 0x7960048d530eb6 0x2c2a2b9c5450c09)) (q (w 0x29bc288466189e2 0x1e2400784330a2a 0xb3438c4a6f8f1e 0xa2c0bf82ed155f) (w 0x2406280f502f2 0x354e3ce844b000e 0x96c03a85c30439 0x299e1768a669aaf))) (q (q (w 0x11326adc1870229 0xb8c6004d5d86be 0x357e0d681a69803 0x35863c78789001e) (w 0x189a6b1c21d05a1 0x359607a87d302fe 0x2e9435c4d67822a 0x86418882d29ad3)) (q (w 0x35b613083209ad7 0x1c641658d570c51 0x14c00482eb05da 0x1f3a6abc79d000e) (w 0x23d433a47cf8b8e 0x1e9457387a89adf 0x11cc238846d0eb6 0x6400480c5022a)))))) (q (q (q (q (q (w 0x2b9e0f287950036 0x34a400480ff0019 0x35c600486c10ee2 0x634609867501b1) (w 0xcac57382230116 0x191413f8281065a 0x17d43b387711386 0x11cc236875b0f52)) (q (w 0x35c414580c5022a 0x6c00c800f0012 0x7943ca879d0f1e 0xbac3134d718896) (w 0x35ce02881951ae2 0x19d46bacbeb11e9 0x30b43c7800f01b2 0x63408a84710f4a))) (q (q (w 0x19141458331018a 0x1dc44ae88e70c86 0x17d43b387650ede 0x1e543ce801b0032) (w 0x2742616c44b03ca 0x12a42734d7788da 0x17d43b786431af3 0x105c32680349af7)) (q (w 0xd641a683890716 0x35ec38a842908ce 0x11c415987a503be 0xa2c06281150226) (w 0x1db43b286ed11ce 0x17bc61685f50652 0x6c00c800f0012 0x35dc3d4879d0f1e)))) (q (q (q (w 0xb8c17081e50f2a 0x249c3aa84c68653 0x11cc31186270c1e 0xb546ab83290f82) (w 0x6543c880551ae6 0x7943ca8d7700a2 0x115422e81148653 0xb4a22ac01b0032)) (q (w 0x1d9c694445d8432 0x95c29c870f14f6 0x35ac169850504b6 0x1c67487190622) (w 0x1d40288b930f3a 0xca426584ef09a6 0x454062845f0012 0x11542f6801b0032))) (q (q (w 0x1e5402881950652 0x1d6a326c00703ca 0x13bc326847311aa 0x115400480070bda) (w 0x1e5402881950652 0x11cc68f432983ca 0x2ca222ac7950012 0x454062828b0d76)) (q (w 0x7943ca801b0032 0x1f1417c8051032a 0x79422a879d0652 0x1e7419487c505f2) (w 0xbe40f284548653 0x33d423144558f3a 0x642368423022a 0x49a326c0510036))))) (q (q (q (q (w 0x299c19d808f1796 0xa240cf8489091a 0x1b743228c010516 0x1e1435786bb0cca) (w 0xbe44d2877f0efa 0x5843ce8789001e 0x10a438a84a9030e 0x6c08a8cf508c6)) (q (w 0x1ea400480510032 0x1e5419480e50c9a 0xb54557419f83ca 0x1c004832d14ce) (w 0x189c3e2433b8f3a 0x45467a8175033e 0x394028801b0032 0x67e0f287950652))) (q (q (w 0x88c5738c130ce9 0xa2c195818701b2 0x112c3c7800f0676 0x19143b288e702c2) (w 0xa04056827f0ee2 0x1d6c2fa87671386 0x1e74004819f08e6 0xca4072864d0f52)) (q (w 0x1f123aac1e50f2a 0xb543aa82f9120a 0xca43ce8007059a 0xc4c22a87c48eab) (w 0x1156194819f0eaa 0x11540998bd50e29 0x1d9c4ae84710f4a 0x39432687a90bea)))) (q (q (q (w 0x67c239875b0652 0xca600481e50f2a 0x299c3e281871ae1 0x1e8417682d712ae) (w 0x17d43b886450652 0x240cf84730eb6 0x67e0f287950f3a 0x11342a383691615)) (q (w 0x784619879903fa 0xcac132822316e2 0x2400e875b08fa 0x1e3c3c48019001e) (w 0x1dc43228a01085e 0x66c0db8a771802 0xbb43b288e70512 0x270c13f819f0f5a))) (q (q (w 0x88e3ce82d70ece 0x6f40f18c691881 0x183c39084a705ba 0x3c0048cf1055e) (w 0x7943ca878f0f12 0x14c02882b905d2 0x2b4600819f0f5a 0xb5c13f819b0502)) (q (w 0x88c23d87a50f3a 0x1bb44738a770512 0x1db43b2895d1386 0x1eb40f287950ece) (w 0x88e3ce82ed033e 0x238457184ef0a69 0xabc39081c10f6a 0xa240db8cf10bfa))))))) (q (q (q (q (q (q (w 0xbb415c80510012 0x11ec3d282d70f3a 0x1e5411185f50f82 0xd046b042dd83ca) (w 0x1c8425384330692 0x2b467882af0c1e 0x270c600827f0502 0x1e9416e86b912ba)) (q (w 0x88c2fa87c108f6 0xb5c0f287950012 0x14c02882b905d2 0x239c6a981148447) (w 0x17d44d78765030e 0x7943ca801b0032 0x1e74176819f0f5a 0x14415c82e905ae))) (q (q (w 0x313c00642dd80a6 0xb743e082d70bfe 0x359a111c0090446 0x6c00c800919ee) (w 0x67c0f2879500a2 0xca601a8c6885bb 0x19b4339865f0c9e 0x7841a0cb71016e)) (q (w 0xa24145832b0116 0x239c322827f0502 0x6440c689c30dda 0x1d9c3b687650ee2) (w 0x1d6c3d285f5135e 0x1d7c16e847908ee 0x2417682d70446 0x7943ca878f0f12)))) (q (q (q (w 0x88e3ce819f0f5a 0x1e2414083410655 0x1d9c4e181e50f1e 0x1dc4322876d0dda) (w 0x239c14580d314ee 0x1eb43ce85f50eca 0x70c3194341833e 0x195c1af835b11ae)) (q (w 0x1c545f6844d11ea 0x241a082e11a8e 0x28043c78789001e 0x10bc53b876f0c86) (w 0x239c14580d30512 0x1eb43ce85f50eca 0x6444d741c3833e 0x5c419d434185c6))) (q (q (w 0xd260c3819502ea 0x70c0ef82b30226 0x6414580c50682 0x7943ca80510036) (w 0x1dc4322876511ce 0x1e74004875b0bea 0x5c44f982808387 0x34c08980b7032a)) (q (w 0x14400d8019018a 0x1c640f28795000e 0x1d9c4e180090446 0x1e740cf87ad0bea) (w 0x1eb4574875a8683 0xa0222ac009033e 0x11541a082e31946 0x190c3b389c30cde))))) (q (q (q (q (w 0x10bc3ad85f50ede 0xacc00481c305d6 0x346c229434183be 0xd0446b835f18be) (w 0x6c00c81df0566 0x7943ca878f0f12 0x29dc3b786431402 0x1d6c2fa876511ce)) (q (w 0x70c17a819f0f5a 0xcca1a0c79d0012 0x10e02182e304d6 0xb8447a841709d5) (w 0x3c02180b70502 0x10e337842f0f1e 0xc960c883250a15 0xc9462f87730085))) (q (q (w 0x10bc3c787890cde 0x192c19488d68087 0x270c3c787890086 0x190c3b686ed0ece) (w 0x17d43b886450ede 0x10c069844e8087 0x1e940e182f50682 0x28040f2879508ee)) (q (w 0x17d43b288e714ee 0x67c3d680090eb6 0x89c13f40438f3a 0x67c57487ac864b) (w 0x2bdc2e384208653 0x74c29c43418c52 0x133c3e7807506bf 0x12a438a834109a2)))) (q (q (q (w 0x151c1d3841109c6 0x7c00c80550012 0xd0469e8b0a8683 0xca4069844d06b2) (w 0x1e3c3c4800f05d6 0x29dc3b786431402 0x1d9c3d4876511ce 0x1eb4004875b0bea)) (q (w 0x67c021847d0f3a 0xb8453f827e8653 0xd9454381ca88a7 0x3c619844d19d6) (w 0x1d94500878f0f12 0xc4c3e744558bea 0x11341ac83410a72 0x7141a0c7b50a8e))) (q (q (w 0x34c0db845308aa 0x1c64194828b0512 0x1dbc3218a010446 0x239c53b87710c8a) (w 0x1ea4600847d0eca 0x17d43b389c30086 0x67c3d680090eb6 0xd020e2c7990f3a)) (q (w 0xbd414481b7038e 0x88c38c8799038a 0x190c3b28a0111ce 0x243ad85f50ede) (w 0x11f43d4879d0f5a 0x113a0e2c19f0086 0x6c00c89831a36 0x23d41e684e28653)))))) (q (q (q (q (q (w 0x3c46b83419826 0x190c4ae878f0f12 0x1d944738a770ede 0x1d9c4e187cb1802) (w 0x1e740cf87ad0bea 0xbd40de8288879b 0x77c1598329079a 0x1e5402187a9038a)) (q (w 0x1d9450088e703ca 0x1d6c2fa876f0c86 0x1e740cf87ad0012 0xcc40628d5a8087) (w 0x6417a8b7119a2 0x1e740f287950036 0x3141a48114838b 0x14400d80190516))) (q (q (w 0xca63ce81e50f2a 0x235c16a83251825 0x5c44c184e7059a 0x31408a8187032a) (w 0x14400d8019001e 0x1e54003878f0f12 0x28043b389c303ca 0x71453b876f0c86)) (q (w 0x1914021832905d6 0x17d43b288e70ee2 0x88c38c875b0f3a 0x113c0cf87ad0012) (w 0x1eb42fa87651402 0x716004875b033e 0xca417587d30c4d 0x1d9447387710c8a)))) (q (q (q (w 0x243ad819f0bea 0x33fc08a43258086 0x1d7c66384a7064a 0x1dbc3218043038a) (w 0x6c00c875b0bea 0x10e00481e50f2a 0x35920e2c05119ed 0x872192c009033e)) (q (w 0x131c169860b0ad2 0x15403784d102fa 0xd26003805300a2 0x1d458585c517b9) (w 0x166420683490f9e 0xf3600486250c4e 0xfb446b863111c1 0xa2403a80d3037a))) (q (q (w 0xbac18883130516 0x1e2400782d5079a 0x67c3d68a770f1e 0x1e9423c87a90f3a) (w 0x45423d82af0e42 0x1e5400c83250226 0x10c0e2801b03ca 0x115600482230e32)) (q (w 0x70431185c70f69 0x131c1448075099e 0x183c17583110626 0x11540288055079a) (w 0x11ec15787a50e42 0xc9408a811308f2 0x1e543ce801b0032 0x7140cf87ad03ca))))) (q (q (q (q (w 0x2411187190086 0x18943e78d36864b 0x3d408a847b0f4a 0x7943ca801b0032) (w 0x10c0e2819f0f5a 0xc9435f866b0012 0x18941a48626879b 0xf3400482230e32)) (q (w 0x1e5423c82dc8693 0x3216ec04303ca 0x34e21e6c00919f2 0xf343118409149a) (w 0xabc2fe87a503b2 0x3d408a811308f6 0xd24188831300ea 0xc9435f866b05ba))) (q (q (w 0x88c38c8043038a 0x1e5400d80190012 0x10e0cf87ad03ca 0xacc2fe85e10019) (w 0x11f20e2c00903be 0x1e6415781c38386 0x1541bf841f038a 0xbe40cf81e50f2a)) (q (w 0x7163ce80430f8a 0xa24111c51b0899 0x239c5008b0b0c3a 0x7f43b2854712aa) (w 0x11ec3ad82b30bea 0x1e5400c8009003a 0x1f143ce82f903ca 0xb760cf87ad0086)))) (q (q (q (w 0x1f1417c819f0385 0x70e3d2879d0086 0x71616e81c50f49 0x44c039825304ba) (w 0x3d41908d6d022a 0x6c00c8009032a 0x10c0f2879500a2 0x6f447b4325833e)) (q (w 0x30041448d5d17d6 0x1aec50186430f96 0x18743bf87830d5e 0x1ea439081c50b32) (w 0x1e940e18479055e 0x1e24007800905ba 0x10c3e282f90f1e 0x1c40cf87ad0f3a))) (q (q (w 0x5fc08a811302c2 0x7943ca80190036 0x1d6a0e1c32502ea 0x9c415781c58a02) (w 0x1f1402980090386 0x44c037879d0086 0x1e5400c801b02fe 0x70e192817503ca)) (q (w 0xabc3608d2b0eb5 0x70c0db81d90512 0x1bc0bf81750226 0x6c00c8009064a) (w 0x1f1417c81e50f2a 0x26920e1c79d0086 0x2c4216ec6bb0efe 0x1f143ce82f9036e)))))))) (q (q (q (q (q (q (q (w 0x166429c43258086 0x113430e87b506b2 0x1aec335877f149a 0x13bc35643498d7e) (w 0xf3629c853506b2 0x19140a287cb14dd 0x1e1439886ff0d5e 0xf342cc861d0efe)) (q (w 0x7043da834d0362 0xd24145828901a6 0x17f43d487a50e42 0x2423c847b055e) (w 0x1e7417c81e50f2a 0x67c3d680430f8a 0x1e7400481c5064a 0x1f120e2c0430f8a))) (q (q (w 0xc963ce8043163a 0x1e7402189a50f89 0x1e14322833a8693 0x61c0ca81710692) (w 0x6414580c50226 0x70c17c80510036 0x1e540e280430f8a 0x28620b8c79d03ca)) (q (w 0x23d408988d7030e 0x114c30e80c501aa 0x5142278d5d17d6 0x19ac32186d30efe) (w 0x1afc35d895d1386 0x1ea43d281710d72 0x17d43e0847908f6 0x6400781c5064a)))) (q (q (q (w 0x1e543c787890036 0x1f143ce82f903ca 0x5c60cf87ad0086 0x10c3e282dd0f39) (w 0x1e143228328833f 0xbe40b8819f0692 0x10e3ce80430f8a 0xcaa0b8c3630831)) (q (w 0x66c13f419f8486 0x67e124819e8387 0xb540e2c2eb1565 0xb760db82a683cb) (w 0x14400484991725 0x11d452f87a8864b 0x2453280330ec6 0xcee12e81da8653))) (q (q (w 0x18621a4c30f0c51 0x3464197416782ce 0x6c00c82eb053a 0x1514667432f8086) (w 0x10c00c801d079b 0xefc2d7857688ab 0x1eb41b18cee8933 0xa7c06280e7036e)) (q (w 0x13c402180070542 0x10c2398ad68a17 0x6423c81728ad3 0xa820b9c0510036) (w 0x144084819502ea 0x3264084c043000e 0x1eb42fa87651402 0x6c00c8d2308da))))) (q (q (q (q (w 0x190c50a843a8c9f 0x1cac0c985fb0ede 0x2bd43b0843b8846 0x26ba336c0090c9e) (w 0x129c15082eb1352 0x1c0c9866d139a 0x1d6c327872b0086 0xbf447b464f8012)) (q (w 0x280c52688ce8cdb 0x174431246738012 0x182c30787bd03ca 0x1b4c39384e7094e) (w 0x180423a87a50ce6 0x35543d681930c06 0x2432781730e56 0x166c2c4874e83cb))) (q (q (w 0x242538b390c16 0x19cc393475589e2 0x2c2c1b1875509ce 0x1eb40c980090a7a) (w 0x11d43d2800d1aaa 0x5cc39586030c02 0x193c0f287c50012 0x26fc66f800c82e7)) (q (w 0xd34062844f0e12 0x4243d687a50226 0x6c00c856908f6 0x180430181730f52) (w 0x129c6a741e58012 0xd344a984ef0ad3 0x11bc22b87a50bda 0x2574500844f0ec2)))) (q (q (q (w 0x3f433e867b137e 0x2cc0038009018a 0x26ac55944578326 0x19fc4ae86d312a6) (w 0x1e62327c0b30cfa 0x2cc3278a2f1ab2 0xcea327c0090326 0x193c3b1854f0a86)) (q (w 0x115c15082a305d6 0x180c30081e50e56 0x10c0b987a9000e 0x1f2c47941e58012) (w 0x13d41ea84371802 0x24b456c8c2109ee 0x1e3c3c4800f069a 0x2cc5ce44578362))) (q (q (w 0x1e2400782830f96 0x193e1a381b10f1e 0x14fc585894d069e 0x240d884570ec6) (w 0xd41ae838a8ce7 0x23d452e864b11e2 0x19ee3c78789001e 0xe3c47886490069)) (q (w 0x19ec1e783d5068a 0x27d405680b3016a 0x143449682290356 0x1e94585834d09e2) (w 0x19cc3cc854d0a82 0x1ea43c4800f0f7a 0x270c4ae89bf02e6 0x1db4376869d0ece)))))) (q (q (q (q (q (w 0x240f2875b0bf6 0xd160718074806b 0x3140738a5f0e55 0x282a1c7c0430012) (w 0x1c22889ed018a 0x345c08946738086 0x641d484810212 0x112c021801f0036)) (q (w 0xdc418680748213 0x1ed415082a303ae 0xd642288673018a 0xd402180070212) (w 0x1d6c2fa87651402 0x4260b9800903ca 0x75458583630ce5 0x1e9422b879903fe))) (q (q (w 0x25744e18a010212 0x17d43b38765137e 0x5cc3d480430032 0x7401a81e50eb6) (w 0xcbc28541098012 0x27d4059827d0f2a 0x2c2c13284f1125a 0x1e640ff81d50406)) (q (w 0x25744e1864508ae 0x17ec3b38771137e 0x10c00c801d069a 0x7943ad81730f52) (w 0x1d213ec0350012 0xcbe021830d0616 0xa843b789bb071d 0x1ea402180070bf6)))) (q (q (q (w 0x240f2875b02e6 0x106c1b783a6871f 0x9f43b1838f065e 0x6400481090ec2) (w 0x19ca084c035003e 0x1eb458585f515e6 0xe9c1ac836f06e2 0x1d6c00f80190836)) (q (w 0xe3e01a800903ca 0x191410182650655 0x17d44bc87710f32 0x1d6c00c801d05d6) (w 0x2416b803503ca 0xd143ca40358f42 0xa043cc80b303a2 0xa7c3b389c3172e))) (q (q (w 0xe3c01a85fb0542 0x10c003827d0ec6 0x7943ad81730f52 0x4243d0800905ae) (w 0x144201ac009001a 0x1772084c34309ea 0x79c0b9c41104ca 0x14d41ac81b70712)) (q (w 0x1ed43a785ab0d46 0x25342c084ef09e6 0x6c40048c210a22 0x9f62d6862483cb) (w 0x2cfa1a2c46913a1 0xf4c327438985ae 0x1ea44a68457071f 0x26fc4ae89c30d3a))))) (q (q (q (q (w 0x1d9c3b680e70c9a 0x17bc2f88d25056e 0x6c427880350086 0x33b222bc0090e42) (w 0x28bc3b1846f16f2 0x2cc636867d0e4a 0x355439587a90326 0x1ef422b87c1055a)) (q (w 0x1c8401a801f0032 0x79a22bc0430012 0xe3a0d7c269035e 0x1d9c4a6892d1386) (w 0x1d6c2f88d250362 0x13c401a8043055a 0xe9a1c7c0090e42 0xd6420883a50bfa))) (q (q (w 0x7c00c844d09d6 0x1c945178763006a 0x64c636867d0e12 0x2de41d2450b8166) (w 0xe3c39584810326 0x26fc00f8019085e 0x190c3b6869d0ece 0x1d8c22683590ede)) (q (w 0x280422b87ad149a 0x243ad85f10eca 0x193607b82b6871f 0x454253841116e9) (w 0x1e5423b8cc7074a 0x3141c7875f0c9a 0x293422783590ec6 0x7c00d8019089a)))) (q (q (q (w 0x28043b78643006a 0x1eb43ad85f10eca 0x1c8200dc00908ae 0x1cac22b87ad0a16) (w 0x10c01a801b055a 0x2b14273438f8012 0x280c4df87271662 0x1cac0c987210e12)) (q (w 0x10c01a801b055a 0x2d041d4450b8012 0x29341ac876308ea 0x7c00c850b089a) (w 0x1d7c00d84570f5a 0x119a00dc009071e 0x1334231438f86f2 0xe9c2a6800c88af))) (q (q (w 0x113427583590822 0x1d94500801f0032 0x1d6c2f8876f0c86 0xaa439581930556) (w 0x2401a80430036 0x142c1a287608a17 0xaa421d43458012 0xd400d82ab0eb6)) (q (w 0x1eb221dc0090086 0xd143d2843b149a 0x1d6c2f887651402 0x10c01a801b0556) (w 0x6cc14243458012 0xe44f8443b85c2 0xd3447a864b0a17 0x1e3c007864d869e))))))) (q (q (q (q (q (q (w 0x2cc21d8c0113ea 0x1d9c3b789bb1386 0xd143d481df0be2 0xaac3ad82a90e56) (w 0x2402180350036 0x300432689f48037 0x2cc3c7800f1386 0xd41558d28868b)) (q (w 0xd12326c0090086 0x19343b3876f1376 0x11bc1d443458f32 0x150c00f801906e6) (w 0x182c27b8af0803f 0x64c07e80c911e2 0x295425384b514ba 0x1ac4486801f0f5a))) (q (q (w 0xd341a387630506 0x1e240078009069e 0xadc00d87b50f1e 0x19f401a80f703be) (w 0x2cc1a281b112d6 0x6c44b180b3086e 0x2a1200fc0b3068a 0x19341a2c72104d2)) (q (w 0x10ec4e186d10ece 0x2cc004801f05c2 0x7f41328a84803f 0x7415b81d50a82) (w 0x6c3da80350032 0x6636980f70086 0x29744dd8c670cbd 0x317c28784ad0e6a)))) (q (q (q (w 0x9145f684e70066 0x64c5598a850f4a 0x272c39084750362 0x1e24007801908aa) (w 0x1c5400d87b50f1e 0x2400f875f1a8e 0x2400687270da6 0x183a00cc7b909e6)) (q (w 0xb540c984e7094e 0x663938019003b 0x72326c17901e1 0x16ac2bb401d8e4e) (w 0x1c41e087bd0b12 0x351c02a80f10c9f 0x3dc28185ed0846 0x1d7c003801b0f6a))) (q (q (w 0x176a339c009003e 0x1ef42c485ab0a7a 0x7540eb82b704e2 0x1ed401a804300a6) (w 0xa9a029c0f70036 0x743398053038a 0x763698043000e 0x642c081931aa1)) (q (w 0x23da00cc727003a 0x7b4057834b0486 0x28bc0f28c6903d2 0xca43d280cd0066) (w 0x3c29e89cb08ea 0x35543d6878f0f12 0x2422a87210362 0x243af800d0326))))) (q (q (q (q (w 0x1a6c37589b11a52 0x1ed400c87310cfe 0x66004801f0036 0x9a422780fb03d9) (w 0x11546aa87210f5a 0x1ed421d85f50f82 0x2400f875f0036 0x1abc34d80190366)) (q (w 0xd1200fc9b11406 0x1d6a029c00908aa 0x13cc2c280531562 0x1b4c170801d0f72) (w 0x2400c81b3003e 0x1ef200cc01b0f6a 0x6c3da830f1316 0x1d9c4e18a610e32))) (q (q (w 0x6c4156875b0bf6 0x643ca82a90e42 0x760048043006a 0x1c16683250bd9) (w 0x6c3da8aa90a06 0x1d9c4e18a610e32 0xaa439081b10bf6 0x643ca82ad0eb6)) (q (w 0x7e0048043006a 0x1c82029c9c304fd 0xab43ad82a912f2 0x10c01a80190f2a) (w 0x4e20e2c2d50012 0x1540e282cd0c9e 0x1ed4281800700a2 0x270c53087190036)))) (q (q (q (w 0xab43ad85fb0ece 0x1e5415487210362 0x2402180350032 0xb8c1a788f280a3) (w 0x1f2c13f82830f52 0x145427b84f51a8e 0x1e3c3c4800f0a1e 0x2d45cc40558362)) (q (w 0x6bc0f3828504ce 0x6140db82d5030e 0x38c09982a7059a 0x1e3c3c4800f02c2) (w 0x25543b6869d000e 0x1c643b786430eca 0x743e281b114c2 0x1c842fd87671386))) (q (q (w 0xd4156875b0552 0x10c00c87950012 0x140c2e08290800f 0x1c6a3875e801f) (w 0x16045c2800f00ea 0x1ed400f805100aa 0x298438c89bf0036 0x1d6c2fd87671386)) (q (w 0xaa439081b1055a 0x10c01a80190f2a 0x34142ac40078012 0x14ec29a83710806) (w 0x1c14a832f0b7e 0x1c6400d87b50a06 0x17ec3b389c314c2 0x1c840d882ad0eb6)))))) (q (q (q (q (q (w 0xd400c87950552 0x1ee2003c0090086 0x17ec3b380071436 0x643ca82ad0eb6) (w 0x1e0218009006a 0xa0a004c0cf01f9 0x33422740198356 0x6fc123851e8037)) (q (w 0x79c11288f4803b 0x69a00fcbf711ae 0x7a01ac92b0eea 0x13c46af8035003a) (w 0xd9c1dc833c803f 0x2dbc22340359276 0x10e25d84250c22 0x1461a7834711d9))) (q (q (w 0x15628185bd0a75 0x28f203ac5990a75 0x19920d3c00715fa 0xbac5858be909f2) (w 0x1b343ff862715ee 0x1c38a80210e26 0x1d6c4e6872a838b 0xc40e280ff1302)) (q (w 0x1c6416a84a7005a 0x8b42be874f05ca 0xf042f48afd139e 0x1c03684c30976) (w 0x1b1436e8be6838b 0x1d5c17986190efa 0x1c642be874f038a 0x1b3416a82e5045a)))) (q (q (q (w 0x129c2f480210e26 0xf0438a8afd139e 0x1c03684c30976 0x54409b41a7834e) (w 0x69e0d3860a838b 0x9ca0f2c46b0ff5 0x69c00641e98466 0x1c2f581e4834f)) (q (w 0x90e23b811483cb 0x2bf43048a3d0019 0x2fa148c007034e 0x14dc330432588ee) (w 0xc419f839d0a1a 0xca600385e9005e 0xa44221815b0c1d 0x26f4006432f8bd6))) (q (q (w 0x1c0d38afd065e 0xcf61aa8446865f 0xd162f585930dfa 0x111c1dcc15b017d) (w 0x2bf41a2800c88ab 0xd16148860f034e 0xca422386fd0c1d 0x342f88767137e)) (q (w 0xcbc1a284750eb6 0x2bf40d385810522 0x33ec21a41a78bd6 0x57c0a982ce8523) (w 0x138432580388653 0x2cc0c9843b0206 0xd1603b878d065f 0x163a270c00711f5))))) (q (q (q (q (w 0x1c02e4515800e 0x156600388fc80bb 0x28f22c7c0071379 0x1c5bf45bf800e) (w 0x192e00389ce8c13 0x1e2a327c0070ff5 0x1c0184661800e 0xbe003802e8063)) (q (w 0xb2036c00700d9 0x1c034402d800e 0x276003809c80d3 0x1aa339c00716d9) (w 0x1c5d8406b800e 0x19f60038c388cf7 0x306218ec0070639 0x1c1f34755800e))) (q (q (w 0x1e0038ce487cf 0x2040fe85fd03f1 0x2c3954773810a 0x27dc21a47899006) (w 0x28fa3c5c0b51846 0x9fa3c7c42519fa 0x2c3ae45098a12 0x2a3c43547919012)) (q (w 0x1e660e985348f2b 0xb9c2c7479d8a82 0x2f3a3d0c60f0c16 0x1244244816b0282) (w 0x5ac1268b668283 0x123430c8c2f09c6 0x2554321834f069a 0x1dbc4e089750dba)))) (q (q (q (w 0x1e962f887670eca 0x93446b86310e1d 0x18641fb816b011a 0x5ae36e8489091a) (w 0x250c29c80e1005d 0x57c02e47a986e6 0x9e43ae47ad87d2 0x11341fc80368f6b)) (q (w 0xcec15043f98c2a 0xaac300433b8546 0x2e5a3dec54b0f73 0x2bf23e0c1b11482) (w 0xd5c53847c5884e 0x17c23e7c04f089a 0x106427547d3974e 0x20457783aa8ff7))) (q (q (w 0x14fc41447ff810e 0x1f4c41087ff119f 0x46c04980f48fff 0x2cc5a5411d823a) (w 0x20c0408437014e 0x20543b3834d12ba 0x68c1aa84410be2 0x1ffc408804f0bce)) (q (w 0x32e2476cae9018a 0x23ce3e3878d01a6 0x18cc0d8808b0505 0x14ec0ea8cd5100e) (w 0xd641ad88f31012 0x357422688d70cc6 0x270c3e380770f1a 0x1854126859902da))))))))) (q (q (q (q (q (q (q (q (w 0x20445748a010c32 0x25543ff876711da 0x1f4c41085f10eca 0x27e04f80f48fff) (w 0x206207acbbf0c31 0x2932476c0ff15ba 0x23ee39688f39402 0x3fc2c088190a1a)) (q (w 0x110440a834d0c16 0x1524410881106aa 0x13bc02788291396 0x23f62ff85cf0bce) (w 0x1604286898d0e59 0x173c277860b169a 0x20541a688fd1062 0x152440883550882))) (q (q (w 0x17fc2e785e7009e 0x4d425148fd9052 0x1b6636c861c920b 0x274a4abcb31100d) (w 0x11d406149638326 0x11d419e496b88f6 0x2a8454f433d8bce 0x2cc4403877303ba)) (q (w 0x6d447e80650b02 0x2ab23b9c821009a 0x2c9c05888310b32 0x140c29e8973126e) (w 0x2c641488fd09de 0x19403380ff1555 0x2c44148087010a 0x2142b285e292f3)))) (q (q (q (w 0x17722b2c829010e 0x25e42b289838b12 0x15964148087010a 0x25e604380851305) (w 0x206456e83631a22 0x20a447e84ef0aca 0x182a2b2c0b11042 0x15942e789838ba2)) (q (w 0x21c0428adf1052 0x3fc53a45659052 0x209405888211052 0x24b440c872d12aa) (w 0x13bc2b2897315ba 0x2b6a2b2c82911fa 0x1594408846f0a92 0x2c441488fd102a))) (q (q (w 0x147459188308acb 0x2142ee85990b5a 0x2784396498d810e 0x11ac40c83630ee6) (w 0x2c441084751022 0x20223b9c56511fa 0x201c19d81b11262 0x1dcc4c685fd0a96)) (q (w 0x10f41b18afd0126 0xcf440c8811014e 0x20842b2846b08ea 0x13bc02788290162) (w 0x2c647e85cf0bd2 0x106219ec6f50831 0x1dce0a185659962 0x185247ec0b90905))))) (q (q (q (q (w 0x201a498c4890aba 0x204400d854d17ee 0x20641b1893b06ce 0x147428f835908ce) (w 0x13bc3e380770f1a 0x179c698498d8bce 0x4d416849ab8a06 0x128c2b58042937b)) (q (w 0x17c43b389c3012a 0x10f457e80b1105a 0x68c2f384470882 0x2b8465085508087) (w 0x18c0338b9109b2 0x110421e85030162 0x10c0d185e7088e 0x154c0ef850a939f))) (q (q (w 0x20b42f8876f1376 0x169c418450b8162 0x19242858ae1131a 0x1134675836711e2) (w 0x2064241801b06fe 0x1dc3c689cf1356 0x245c04980890f8e 0x643b28a010eda)) (q (w 0x20842f887671386 0x2c441680a70a06 0x10f457e80b91006 0x68c2f384470882) (w 0x2b84414450b80ce 0x24c24189ab1722 0x2bf405c80b100ce 0x179c2238441087a)))) (q (q (q (w 0xdf2021c0430346 0x10c1d3837d9942 0x110421e85030a16 0x21c0408067088e) (w 0x2082021c1a30bce 0x2c441685030fa6 0x17c448f85108a17 0x13bc28589730aa7)) (q (w 0x10c19f80b1105a 0xa9c0f982a08a17 0x184416a8280923f 0x26fc4e1850d0b02) (w 0x110c05385f30ece 0x13bc021833f0a16 0x2c441681a30bce 0x10c40a582808087))) (q (q (w 0x2bf4044829100a2 0x1dc3c6850d1256 0x25744df84ef0f8e 0x20542f887671386) (w 0x142e058882d0086 0x294a4c6c2250655 0x2b0c28549ab9586 0x233c1d3450b8346)) (q (w 0x3dc240848506e6 0xd5c05880870102 0x142c410804f0086 0x3845748818939f) (w 0x2bf4058882d018a 0x14fc56a844c93a3 0x21c040881908fa 0x2804027804306ae)))))) (q (q (q (q (q (w 0x208441485f50eca 0x27ce058882d0a16 0x27cc61d892d1021 0x13bc2fa8767137e) (w 0x2054058882d0bce 0x140c4e889730086 0x273c401850b1042 0xeb429383a4939f)) (q (w 0x10c1ab80870102 0x273c2858821009e 0x1d9c4df8d4e8a17 0x20b40d184ef0bf6) (w 0x142c408834d0162 0x185a021c043102a 0x235a058c2fb0b4e 0x1f1c03b82fb05fa))) (q (q (w 0x244621689108a17 0x265e5008955132d 0x21c04285b31649 0x5b60b6844e939f) (w 0x10c47c49d18c32 0x15140ee81f893e7 0x27de509880893eb 0x6941578b171005)) (q (w 0xa240db81fd0402 0x1aec35780850102 0x200c15782009417 0x204144890b036e) (w 0x244c5a84a13810a 0x6dc40a881903fa 0x2041448a0b1426 0x1aec35785cf010a)))) (q (q (q (w 0x152c40482f90efe 0x162430549139052 0xbe448986169417 0x25bc4fb49139012) (w 0x244e48989f7905a 0x86a509c42b0bd9 0x1940268afd026a 0x28f64d288089433)) (q (w 0x2cf4416854b0bc1 0x21441489130b32 0x2c9c4144913810e 0x17cc416859914df) (w 0x28f651e877f1362 0x208235bc6b71051 0x27f251ec6b7147a 0x25cc412858109e6))) (q (q (w 0x14f44e585ab0bc6 0x20a40438085164e 0x28f440482f913fb 0x70439e851e94e3) (w 0x27da39ec2f909e2 0x28f439e882114e2 0x244e4048913100e 0x27de13a805f1019)) (q (w 0x26c42f989fd1059 0x20524d8c6170efe 0x10a4211881b1af2 0x27f6032806300ce) (w 0x27f44f98c8b1019 0x1e0c3c286430c8a 0x112c39781930c2e 0x25644168913050e))))) (q (q (q (q (w 0x12cc00f8344947b 0x200c57c801b0192 0x113c61187cf08f6 0x1f1c03b878d085e) (w 0x2cbc403401f9022 0x28241d2854f067e 0x20400f881508ea 0x206441084f1010e)) (q (w 0xd641b483671022 0x2b943218a4d0a3a 0x19fc34d86af1406 0x1dfc3c187310dfe) (w 0x20b451e88190c3a 0x26c441084f112b2 0x10c3e285ec803f 0x1f3e4898275068b))) (q (q (w 0x27f24acc42313e5 0x1cbe40c872f0326 0x200c40380b315f5 0x31415082ad0556) (w 0x280c321872f089e 0x18543bf87830d5e 0x10c3e788150bda 0x244c13a82eb050e)) (q (w 0x2cac00f82f3101a 0x25e42c08104803f 0x20b404380850bba 0x27dc1a2847c820b) (w 0x184c08285410a7e 0x112c489801f0b32 0x416414882d0ffe 0x91a1a2c2fd0c31)))) (q (q (q (w 0x91e2a088070362 0x2bf450c80eb0149 0x29c40d85790852 0x141c21b88250952) (w 0x24b461584f30b02 0x1940318067069a 0x9d44ae89bf0086 0x1cbe62288288a0f)) (q (w 0x141e02185071022 0x7c2cc80430e5d 0x1f3e20a8c768e5f 0x29741148b7714a5) (w 0x1f3c31d865f0ea6 0x1cbc408834d17d6 0x1dc3c68c230a0e 0x1d9c4df85170f8e))) (q (q (w 0x1dbc321876d0dda 0x7c48985990be2 0x141e179880d05fa 0x203428389591029) (w 0x2064416891305e6 0x1d944aa8619020a 0x25e2082c82d0be2 0x168c4148825048e)) (q (w 0x17c43b6869d020a 0x416416801f0b32 0xa141e982e30e99 0x201c0d88d25129a) (w 0x46c05382a90876 0x20403b878d022a 0x270c4df84f10106 0x35d2123c5f10ece))))))) (q (q (q (q (q (q (w 0x266c114850b1846 0x204440a8acd14a6 0x1dc3c6847108da 0x26fc00f85a509e2) (w 0x17c43b786430ece 0x91c41681051042 0x166c416891301ce 0x91e00f81051042)) (q (w 0x13b61ea83cf09d9 0x896112822b0665 0x1d24283c3450cbd 0x1dc27682250b0e) (w 0x169c2d2859b0f8e 0x19143b28955003e 0x91c40181930ee2 0x20842f8876f0c86))) (q (q (w 0xd12276c82d020a 0x20b42f8876512aa 0x13ac6518d488a17 0x1dc28588df0326) (w 0x7c2d385a50f8e 0x200c3b786431376 0x26fc276850d048e 0x13c441685f10ece)) (q (w 0x2972285c1051042 0x1dc3c6850b0a0e 0x7c2d385a50f8e 0x24ac113876512aa) (w 0x64c3b389bf09da 0x1dc432282471006 0x20b408288210be2 0x89c1e88c14844f)))) (q (q (q (w 0x200c0c984ed0a1a 0x1d9c4df84f1048e 0x20842f8876f0c86 0x25d2113c82d020a) (w 0x11dc40a84b3069e 0x200c22683631022 0x1d945008c830326 0x91e2f8876f0c86)) (q (w 0x20442a681af100d 0x2974226851b06c6 0x1e340c8818d0cbe 0x1132276c7c700ee) (w 0x1dc31d86f902e2 0x13ac4aa83450f8e 0x28043ff824709da 0x25e43b6869d0eca))) (q (q (w 0x20a42cc859b104a 0x190c00f85a50b4e 0x41441085f10ede 0x4161138819105a) (w 0x73a0b8c6b7003d 0x29bc41041cf8d22 0x7c2cc810502e2 0x13c44df850c803f)) (q (w 0x5c621e8446820b 0x31406789431031 0x91e2d98a24844f 0x1c22276c475173d) (w 0x91c41445078e1e 0x20c402181b70a17 0x142c418451b803e 0x29aa285c043003e))))) (q (q (q (q (w 0x10a44f946b785d6 0xb34343813901e2 0x29a4196880d05aa 0x64c07b80630096) (w 0x1a1e00f88310d6e 0xe1c32b81b30a21 0x1dc3c684eb1906 0x73434886930c62)) (q (w 0x2a0c05486870492 0xa9c06280fd0202 0x26ec32186450d6e 0x1d9c3b78771137e) (w 0x1f1c3c681930bf6 0x204414381b70a2e 0x252c00f88310a36 0x9d45cb880c839b))) (q (q (w 0xbac4d4832c8493 0x4040628249054e 0x1dc44e189bb0c8a 0x64c2fd87670ede) (w 0x73401981b70346 0x14d20e6c51b1022 0x20b40db804314b6 0x16cc41441cd839a)) (q (w 0x7c41881cd0493 0x7c1248830839b 0x108c22688188493 0x32c06388d88d0f) (w 0x29943e380770f1a 0xe341c584150686 0x1db43b786ed1376 0x6e40de80330bee)))) (q (q (q (w 0x150429e8807105a 0x14ec29a83591052 0x20440db80430492 0x31e0e688090a36) (w 0x31f20dcc90112e5 0x31c2fb876d0d3a 0x6e422041bd8066 0x136431141b98346)) (q (w 0x6e42118425039b 0x7c418806300ce 0x15040de88068373 0x16cc04380850bc2) (w 0x7c41889cf105a 0x17ec3f1876e837b 0x6f60de88288493 0x20420b8c1710881))) (q (q (w 0x34ca1c5c1bd09da 0x252c113c809044e 0x146c3e289008a37 0x20b40de8811018e) (w 0x31c113451b8716 0xe2c41681bd1022 0x16cc29f85dc818f 0x21428788290b02)) (q (w 0x13cc00f8831010e 0x201c113c9510362 0x2094063850b03aa 0x20441c5882d0a36) (w 0x89c40840c7837a 0xd5c1d64227837a 0x150c40c86410717 0x21c040804f1636)))))) (q (q (q (q (q (w 0x151c49b88288a17 0x142c4168227100e 0x204400f8831104a 0x31c40a80b3037a) (w 0x275c240838a844f 0x10c0438081009e 0x204407b85ef119e 0x89c2de80c7037a)) (q (w 0x20a2063c01f1062 0x20c4063882d139e 0x2a8430040c7803e 0x17fc2a48a58837b) (w 0x2b843b588ed0b02 0x26aa113c01f1062 0x2054063882109e2 0x78c05589f08717))) (q (q (w 0x201c29087750352 0xeb41d2854d06b2 0x14344b9833f068e 0xe2c4088ac31256) (w 0x209454980870102 0x26ec3b6891715c2 0x89c41685f70ede 0x20c4063882109e2)) (q (w 0x68c40a8829003e 0xcfc1be83a48157 0x19c495850d12e6 0x208427880870102) (w 0x20c4570860b0b02 0x2cea0d4c1a3003e 0x206426c86230b32 0xcfc0b88423084a)))) (q (q (q (w 0x16040d488110a1a 0x19c0d18ae10c16 0x13c400f883100c6 0x2ac41480c71042) (w 0xccc122826a8157 0x33ac53e41a9865a 0x2cc40a8b511032 0x202417b8281014e)) (q (w 0x1e340d581bd0556 0x31c41087c700ee 0x25dc666872d1402 0x6c440380ab0e6e) (w 0xccc122897704fe 0x68c30782d5065a 0x20b439b86450326 0x2ac486876d0be2))) (q (q (w 0x108c1b1881880ef 0xcfc40a81710d0e 0x182c2c0850d14a6 0x26fc41284f30346) (w 0x17c43b28a010ece 0x2ae00f883115c2 0x25cc1d6854d12ad 0x1604286850f067e)) (q (w 0x26fc05588110c16 0x21c04085f10ece 0x2b8441284f30346 0x6e2055c01f1062) (w 0x20544b984410bd6 0x1434529850f067e 0x68c2f98767137e 0x1604570882509e6))))) (q (q (q (q (w 0x21404385b30bbe 0x20c449b853f1022 0x20a40558821003e 0x10a44a74087905a) (w 0x31e23b84428157 0x19415789f50405 0x1dc40180850102 0x34242cb4065810e)) (q (w 0x201c59f8821139e 0xba415f81b500ca 0x252c026804b009e 0x183c16a860b0b02) (w 0x21c2e7801f1062 0x6c43b48c208097 0x10942e881cc809b 0x19c21e80990bfe))) (q (q (w 0x12c02185ed00c6 0x3fc57085cf0c16 0x21c00f88311052 0x2b1c04f8114809f) (w 0x204031804f15ba 0x17b403b88030106 0x2064570804b0086 0x7c418882901fe)) (q (w 0xc3c14f401f810e 0xcc0f6404384ea 0x13e0c68a808097 0x1cca031c0a7145d) (w 0x2c3304065803e 0x26c3264067803e 0x206513806680ef 0x20e00f800b1615)))) (q (q (q (w 0xde2042c09b19a5 0x95c10d40878806 0x27e13a8cd88133 0x2a920b8c5b70f39) (w 0x103454e41a389f2 0x6f619b8bb68373 0x2fda0e6c7b31805 0x184c02f41e3804e)) (q (w 0xafe0148cea844f 0x172028c01500a1 0x1ec217bc01f029e 0x161455e437d84ee) (w 0xe9600f867a8717 0x5fc49343ad84be 0xeac1ef8356887b 0x246c22744818752))) (q (q (w 0x146e58f84328a17 0x64c4858a4b01f9 0x172a07ec0cf0166 0x171431245cf84c2) (w 0x134c2e186228bd7 0x17ae18a85ea8c83 0xda41b386c11445 0x462326c6ad0bca)) (q (w 0x6540cb81550076 0x19ee278850c832f 0x1a1e00f800b0059 0x7c313843d0c45) (w 0x1cbe04d81368d6f 0x129424e8153026d 0x1dae0bf83188e67 0xf0a3bac1b11099)))))))) (q (q (q (q (q (w 0xd8c383478d87b6 0xfdc3a84707869a 0x186430a8489049a 0x1cf21fbc9550db6) (w 0x1df430f47518b36 0x374034479d8e1e 0x7c0fb803c81bb 0x1ec60bd849e83ef)) (q (w 0x1ec23e2c2651959 0x5e439747b18306 0x1e9625487a48e5f 0xa9a3e3c5c90c51) (w 0x100c1e047cf81d6 0x179c0c08c848783 0x96410d47e38bd2 0x19be33786748437))) (q (q (w 0x15ea3ffc2ed1445 0x2c38c48038436 0x12e42514807803e 0x97e12f81d89013) (w 0xa240f3832304fd 0x1cdc47386a112ee 0x13c40d885110e5a 0x60c5c043238382)) (q (w 0x203604980ee8d43 0x1274397c1530e5d 0x101c21484a50156 0x14dc21e85349023) (w 0x3ba21ec01f0546 0x2056230846708e2 0x206600f85150af1 0xe9c1d1847b0079)))) (q (q (q (w 0x15921d1c01f0a86 0x232a2b2c4e31946 0xeb4153482185f2 0x134459b48258c4a) (w 0x1b82414c01f099e 0x8dc0da482d8552 0x108c23684449063 0x12f425c805c919f)) (q (w 0x16242bd48df803e 0xb1e15482c691db 0x91c299837100c9 0xc429c42478b66) (w 0x244e00f83a50016 0x16d41b8c3710a71 0x8ac13f49378a7e 0x13824a5c1b31256))) (q (q (w 0x7c28a44e1803e 0x17600f805c8a2b 0xfa493c01f124d 0x7c01e403f803e) (w 0x156600f8558807b 0x16fa2c7c01f0b1d 0x7c37e45bf803e 0x182600f86088dfb)) (q (w 0x192a1b5c01f06d5 0x7c005464b803e 0x19ce00f86728017 0x2d4a33ec01f0cf9) (w 0x7c18e494f803e 0x1d5600f8754863b 0x1a1f3c01f07cd 0x7c3d04007803e))))) (q (q (w 0x7e00f87ac8f43 0x26323d6c0b9018d 0xd8c35649578456 0x108c213876092b3) (w 0x25e6172864a92e7 0x23da4c6c7a10b7e 0xb9402e43b18762 0x172431248f785ce)) (w 0x24d649a8a609353 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,136903896244421),(4,10330568524683647590420),(5,113261375897747),(6,1966226),(7,1062978720179380399),(8,145140366901257),(11,11953868503918762827842),(12,20669816852),(13,188022327074841),(14,108209781791925588034134052),(15,130306960498860),(16,1196039),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(26,583981372826607852083553026912561415094339),(27,12027736546106405347394),(28,145140367032329),(30,11275534473),(31,13423018121),(32,13423149193),(33,1148520721666203814),(36,15089778950057228369924),(37,10920801280799883427865),(38,59378191794217),(39,193141617416390632146481496068),(40,25692219484141622464217094),(41,27984887844),(42,1148547113099509926),(46,13691617436),(47,17047027771),(48,14942214005766452543494),(49,10330847757756753248281),(50,113262516822174),(51,8781690634858308944030),(52,1302674),(53,1433746),(54,1695890),(58,1040455772025438319),(59,117658147291287),(64,71939646596776409353797790),(65,1035941175671111782),(66,100065961246871),(67,126457461932231),(72,1932058535269662739),(76,102266125508775),(78,71939757254721205549359317),(79,1148521271623344298),(81,128658296758419),(85,1148538315932745878),(88,210015244574767),(91,10182981046451145187346),(95,85772108734610),(96,116558702747794),(97,116558702772373),(99,8117526774615043678356),(107,10256632915856673923090),(108,10256777031044749778962),(109,10256777044239291965458),(110,10671562903),(119,819742003801809042),(120,963857191877664914),(121,1004420376862851223),(122,8523628606),(124,1724912746170343449),(126,391859900986613785),(127,140204444623063),(130,229255422992452),(132,195717969240100),(142,534854781291855223646099546248),(148,1270064574820999191),(160,57490956710112557385831415436753895430),(162,1531399800871174173),(178,27918327870),(179,210015244001311),(181,69293757475227655877804535325673963524),(182,188022327336991),(183,15347970310097510547478),(184,1085494518957334697),(185,8892402629997260054577),(197,193519415451673),(202,10805821596),(203,65289410679062857648423062),(204,10805805208),(207,175925887361063),(209,1612358492768493638),(211,14295654546),(212,11807285334449135616032),(215,162730741145638),(218,1409189),(220,1058470172212977850),(221,983013855503596981728575774744),(222,30830375736082308503060484),(225,169328817528867),(226,851282594758877330),(228,10846928735012546469922),(229,10847144907794660253730),(230,569483248557709473859642834972),(231,14462706750640181534754),(236,100067236446375),(237,126455515512999),(238,126456052433063),(241,2089281327771039405301756061679620),(242,1121514519010893970),(244,131954080358574),(245,732949363068065809792615391240),(251,101716705083529),(259,140203706269759),(262,7017978669840536462358482102829060),(264,17614096474918247351157474233877225490),(266,8781713157803979694253),(269,105015844110507),(273,1540292102368976935),(274,175929175679008),(275,11275329595),(289,64382716206256697879199880),(291,631422266376505427579788320926),(292,8120827936),(303,131403854708903),(309,1369121227842879528),(312,97318457409704),(313,131953275027628),(318,140203907702974),(327,13209017231312444448806),(328,841827035144166984649373958148),(331,193520221020221),(333,71939609680754869964038323),(351,2089303612203088261587729672962052),(355,65289927183393321821347976),(366,855784546460942375),(367,169328750338073),(379,112161730027669),(386,3137851),(387,21475319839),(397,139650796044470),(398,122060556427474),(401,56629412683817),(402,8006846305221964112018),(404,995399983804268701),(407,6896781920933711382189141232058372),(413,8486331036855090610326),(414,1765455589385273416),(416,973127268894603783720042364932),(418,25636626463),(420,1148548761762881719),(424,12027664488512367419458),(426,13691846853),(427,14228750533),(431,8781695141206178521257),(437,1076469725167837367),(438,136902687924377),(440,8781695141206782714022),(443,117661570236615),(444,126457663258823),(445,126458200129735),(446,968378385838825619),(452,59380540596265),(453,23891632173),(455,69521425950599287018160278),(461,72846562344929316084162736),(465,75264155603631956639121576),(466,113261375971486),(470,131405465313438),(472,145655974592827369775372087065332959723524),(475,131406002454727),(476,103914050592914),(480,119860459299015),(484,46734143463449),(486,9187518980837935972488),(492,13624737989),(497,130306155331784),(499,117111210352827),(505,210015244394575),(507,8376949635118416141639944547467270),(508,945889565199456730109604069442),(524,1513254010252525640),(527,114912791199944),(528,131955422773452),(541,20669898772),(542,574474002033287802400930152614),(553,175942530482221),(554,66498779337643691449974930),(555,8080646800015889784982),(558,8670825501388973662362),(576,8560262144282467025032),(585,27717001271),(588,8892393622247847977167),(599,186923084324941),(619,139652943790294),(621,1144036915261587631),(624,130307900022971),(630,136904701550793),(639,27985272899),(640,8523817015),(643,2809954),(644,169332106354748),(645,6936839126393978639288086992912388),(650,15906726044),(653,197368511897668),(681,66527030706212),(684,14832853164),(690,7139635985029474211067850486054916),(692,195719647174724),(696,2924855),(697,1121523315305283753),(711,16175177884),(735,16174981308),(743,8855513644349823500479),(747,1121523862779265176),(754,3539042),(757,140203504623791),(771,1121523864054464665),(772,132507057873052),(781,210015244632123),(789,1582161660512826952449269436645382),(790,968391031162069145),(791,14499438098204019703812),(792,1769969080590188548),(793,14647012050793696116740),(794,210562651430980),(795,14794586003383372529668),(796,14794631044877875544068),(797,15089787958356128956422),(798,1585317651268821061),(799,892989),(800,140203504885967),(801,3514721),(802,3547457),(803,20670021673),(805,14832804012),(806,255045269985381617284002398212),(807,118761685926034),(808,3350793),(809,2892119),(810,118788325313782835046383620),(811,14610163604140780027908),(812,14794640053176776130566),(813,14942204997467551956996),(814,3473506),(815,14351918195407746891782),(816,130857387704466),(817,14610172612439680614406),(818,3448930),(819,3506274),(820,5),(821,3514711),(822,21103076649220552562976365720838914052),(823,2285845),(824,1703910586891928834940339568640004),(825,8892402629447102578844),(827,3252503),(829,195720318345284),(830,8523364145386782777502),(831,3449113),(832,1040453574143418569),(833,3547417),(834,3186971),(835,113261375897751),(838,3514715),(839,2523181),(841,3252519),(845,3449129),(846,3481897),(848,1004406083547447455),(849,1085496718383702214),(852,3285297),(854,6577381446),(855,3449141),(858,136905372655817),(859,140202632339607),(861,3449143),(864,3547447),(865,1612349146650828835),(866,3416379),(868,3547451),(870,1196037),(876,572017629976821792),(877,3383643),(878,3416411),(879,2679109),(880,7932955736791659724953),(882,3252551),(885,3449161),(886,3481929),(887,123875410563966681466545386598760192196612),(891,8523628603),(894,132507057496213),(895,3449173),(897,2793570),(899,4058770141606545367113),(901,23019380846),(903,3416162),(905,1196049),(906,14630928474),(908,12483444794),(912,11275485224),(916,69827109412967),(917,10201743384),(919,121508518387863),(920,3449189),(921,67103463608383188885553298),(924,20670750780),(926,572017632728244265),(927,53882244472900),(928,562164749229097570219611947317471586861060),(929,3416427),(931,3481963),(934,32947139636540034250833924),(935,15704670314),(936,572015983460802601),(938,15772123292),(939,17046847614),(940,170428262178854),(941,16644194424),(942,12215009334),(943,14228275284),(944,14362493014),(945,13422968904),(948,23958356004),(949,860289795624386711),(953,1643068319514160925663707067973636),(954,102265856147493),(955,1071985919098699949),(956,66527836299334),(957,1121523314298650777),(960,572013784102199369),(963,972894631594852509),(964,927837191354384408),(965,6174711837),(966,128657693196491),(967,990912328840634522),(968,927841590474686518),(970,9187564017384837398582),(972,8781695141208057569449),(973,983045),(974,69826371141694),(976,16175038651),(978,4686017980310621388806),(980,71939646596770362845372569),(982,8117526774615043678355),(984,990912328639176863),(986,102816552476726),(988,136904768413865),(990,136905372393641),(992,59380205051945),(994,175933739221017),(995,1148544913472209071),(996,8043600154838470156311),(997,20669898793),(999,7932955736241568268435),(1001,991335),(1003,1004420374849577106),(1005,195720318378052),(1007,486445390779555913),(1009,1022439721631121555),(1011,210019204644991),(1012,2883601),(1013,1004404981955256466),(1015,136902688039065),(1017,1612358492768493606),(1019,391859900852396057),(1021,12988021080252375171104),(1023,51509674140279809521450803599419424772),(1025,71939794188730202729169068),(1027,927843789497942074),(1028,8080633286467893411994),(1030,819742003801809045),(1032,631421661544606689548570247354),(1034,549710364954050971720331018386),(1036,1071985919098437788),(1037,981897980142665818),(1038,8458611583518269317304675373039620),(1040,139654083371063),(1042,77076621914775524683792534),(1044,9408956492909703970936),(1046,7932955736241568293017),(1048,1548453),(1127,968391031027605652),(1128,69823841800875090709463190),(1129,7969961829224420925593),(1130,991330),(1131,14462598659850004201478),(1132,1582191371073917402547305542893572),(1133,2089281327771555914135819929124868),(1134,9187519002281500098761),(1135,121510733455532),(1136,441399497625927721),(1137,7248560196),(1138,441403346722037796),(1139,3383607),(1140,3088695),(1141,544992183921860649),(1142,1085498367852232874),(1143,245135098992517561557031370756),(1144,14351864145614343290884),(1145,227056064061513),(1146,14499483139698522718212),(1147,13691756731),(1148,124258908332215),(1149,196269738483785),(1150,74961407666922430445822099),(1151,53881774571545),(1152,129208120131762),(1153,279256165936971796),(1154,8117553796212875288723),(1155,2810197),(1156,1396172513494884393),(1157,1396163717401862169),(1158,3481957),(1159,140202162446495),(1160,999920078253678739),(1161,8781695141206715383966),(1162,1148548761293119647),(1163,3481959),(1164,2941239),(1165,2089303614319446410256819423412228),(1166,8120664084),(1167,8597038522895112151190),(1168,140203907596495),(1169,13758865594),(1170,1679563),(1171,131404995747998),(1172,1121518367436087446),(1173,195720318345252),(1174,1603335349118509092),(1175,3383655),(1176,115465181492113176435327067),(1177,136904701567177),(1178,8120655908),(1179,1085494517682479270),(1180,968391031363518614),(1181,188023401275471),(1182,69826169856098),(1183,3137879),(1184,572017631654625342),(1185,1040449725718405270),(1186,2523141),(1187,9408924972109151125670),(1188,3383611),(1189,195733740118061),(1190,195719982514212),(1191,136903896244410),(1192,2924665),(1193,1531274456545697812),(1194,3383679),(1195,175929175818285),(1196,56631426211913),(1197,233653469216809),(1198,3416405),(1199,50583239622681),(1200,46734143463444),(1201,25703448601),(1202,2924885),(1203,1751954682080706564),(1204,3514709),(1205,1121515617717026965),(1206,13208364209366475923529),(1207,3137657),(1208,3407993),(1209,14295916630),(1210,66526628192324),(1211,3547445),(1212,121510330605755),(1213,8080642293666678038678),(1214,441403346722037801),(1215,2548021),(1216,968391031161823382),(1217,132507192074460),(1218,22817710085),(1219,1121523864994226360),(1220,3137845),(1221,140203907670206),(1222,16174981307),(1223,1058466323385409690),(1224,6577160212),(1225,2531426),(1226,8523817019),(1227,227057674674255),(1228,25301082174),(1229,8523817022),(1230,8523309097),(1231,9408681751339450286230),(1232,204805),(1233,3219739),(1234,25636626487),(1235,170432825581606),(1236,140203236245679),(1238,1144036913717887150),(1239,66524614721568),(1241,2629943),(1242,8117540287063797637321),(1243,136905372664009),(1244,66526292525078),(1245,3514649),(1246,8080520683831013228691),(1247,3416421),(1248,8523817070),(1249,3416373),(1250,2302073),(1251,1720568580225490976),(1252,21542436884),(1253,136905372786904),(1254,8120926233),(1256,1720563082667417631),(1257,25703448608),(1258,23690469486),(1259,8781695141208057897161),(1260,140203236507855),(1261,140203236450511),(1262,8892375593004656287920),(1263,1148521271623344282),(1264,27716673606),(1265,196819494158374),(1266,196819964190790),(1267,23891599365),(1268,1062978719843696751),(1269,210015244574799),(1270,66527366266918),(1271,8080529691030267969683),(1276,1603418372716699653),(1277,71939794188723605458084010),(1279,70730351792736862132076698),(1280,3383639),(1281,3449175),(1282,572013783364001862),(1283,69824827408446),(1285,16175161564),(1286,140203907703006),(1287,441403346721996836),(1288,1071984270165958695),(1289,124259243802771),(1290,23624130592),(1291,69292946706200224112004937696271679492),(1293,3416171),(1294,170435509993527),(1295,1071983720074371111),(1296,8892375605650315206863),(1297,51509674140279809521464314398301536260),(1300,9408924972659309617328),(1301,1085495067438309552),(1302,67103463630901187827941534),(1304,70730351788226115544768659),(1305,8892375605649106927791),(1306,14832795845),(1307,14631420107),(1308,70126220762173494508462216),(1309,1117025214779031651),(1311,999920078253891738),(1312,169881795051556),(1313,196269000269892),(1314,140203907539151),(1315,72846488539936973401940144),(1316,169330495422489),(1318,188023401275465),(1319,8080624266071344644251),(1320,846779546229620799),(1321,1603340847549161545),(1322,186923151433753),(1323,172627486793754),(1326,14315015698961427202052),(1327,153937332346902),(1328,20670013476),(1329,8191322758108935610527),(1331,175925820317728),(1332,175926021677081),(1334,186922681532441),(1337,210015244607591),(1339,170430141227039),(1340,59380809244745),(1342,1540278906014588953),(1345,153933574250518),(1346,175925887369241),(1348,824256599484973119),(1349,572017629976780838),(1350,103916332523676),(1351,136905372786872),(1352,8892402627248079315142),(1353,195720251088973),(1354,13208332681418425950249),(1355,12617359453),(1356,170428262178838),(1357,1396163717200535577),(1361,169337475473444),(1363,1933373),(1364,20671078436),(1368,66527702040612),(1369,175926021685273),(1370,1441221703773937689),(1371,1540205),(1372,25636626491),(1373,70730351788228314702381210),(1375,25637150847),(1376,15839494205),(1377,1802349),(1379,136903694672025),(1380,3383394),(1381,1544791303614152742),(1382,544989436686442532),(1383,2924642),(1384,7248560164),(1385,53881908682777),(1388,186923151433801),(1394,3449191),(1396,8120885270),(1397,188022327271449),(1398,66526628192276),(1399,13355655255),(1401,3088727),(1403,140203907670238),(1404,6174711833),(1405,20669866004),(1407,50583373799449),(1408,195719982514217),(1409,169328817545236),(1410,175926021455901),(1411,2810167),(1412,463921344993206345),(1413,15436234854),(1414,140203505017054),(1415,65591974179868388673921171),(1417,13208364209366475661353),(1418,1612349146650828841),(1420,614088383898493834126666432648),(1424,229254349103177),(1425,24093122670),(1430,15705358435),(1432,195720318345257),(1433,196819964190758),(1434,59380205264969),(1436,495452590436966470),(1437,495452590436966473),(1439,59380540604457),(1441,69824827285529),(1442,1878095057018912827),(1443,1612349146651091017),(1444,999917878962200774),(1447,71032767638504118662086810),(1448,1121517267924459668),(1450,69520613784891705132548137),(1451,131957302050973),(1452,140203705983151),(1453,140203907309743),(1454,53881774506009),(1455,53882244472905),(1456,6369374852115496924540640952549399),(1457,8523251547150365376681),(1458,1148548761561784510),(1460,1148547113099706558),(1461,7822104082230603603991),(1464,170427993694255),(1465,3800421132487614603289),(1469,130307832791211),(1470,8670825501939333480621),(1473,8154316667875466035357),(1474,1062978720179642575),(1475,1085497268139319472),(1476,1085495068512084144),(1477,8670969634721743126735),(1478,8523251548799699968169),(1479,128656686538949),(1482,8560293671679284551816),(1483,20670013481),(1485,414379000178597913),(1487,136904701575369),(1488,1116994970693074985),(1489,1148549310846885972),(1490,3416167),(1491,3088487),(1492,126458065084500),(1493,15906439365),(1494,22817710157),(1495,1144014369366466619),(1497,136903493345433),(1498,1703885825068828578298268649308164),(1500,14315051718962084749330),(1501,6577152041),(1502,46733405413401),(1503,3137634),(1504,69825565515831),(1505,27918327867),(1506,93700237486225270851952681),(1507,136904768413849),(1508,1270046982970499095),(1509,10441154401987918348292),(1510,8120655913),(1512,206724830806106),(1513,27649335337),(1514,186923084324937),(1515,1022421581367271574),(1516,3969705527226055608408041352943449498923876356),(1517,8523702375),(1519,3137857),(1520,69823149604889),(1521,186923084324889),(1522,995415378645057725),(1524,69786640224344146634757949970062557188),(1525,193519751372873),(1526,193520154026057),(1527,960747859315217389068165971972),(1528,8117535783464170193049),(1529,1085498367919128657),(1530,23624032348),(1532,8191327264458147291289),(1533,999917329071923353),(1534,9371630605862749847611),(1535,3383399),(1536,20670226461),(1538,136904768676053),(1539,69822948122649),(1540,3088491),(1541,991339),(1542,25703178281),(1543,50583239426073),(1544,20871340073),(1545,14499559723433250127876),(1547,128657827389637),(1549,13135167278297752698916),(1550,28253323305),(1551,169330495414301),(1552,195720318058537),(1553,23623016477),(1554,46733405421593),(1555,136904701452441),(1556,128657222557782),(1557,1603340846676647972),(1559,1720568580225597519),(1560,66526628192275),(1561,164710790219331283915305990481483841716228),(1562,136355146301539),(1563,19864559633),(1565,8523364151435908554902),(1566,8523364151435908800665),(1567,139650259116158),(1569,136903627563161),(1571,50583239622676),(1572,1477227411921223688),(1573,117268608628417157407047684),(1574,188023938146383),(1576,186923151433747),(1577,1724175665335251888982071854546948),(1578,75264487708014647781539864),(1579,14757800599428658323474),(1580,188022327042067),(1581,72846340961487381033566376),(1582,1121517267924459541),(1583,193519348686880),(1584,9150620958301275152491),(1585,188022326992915),(1586,25234964487),(1588,1477228511835529224),(1589,1071986469458690091),(1591,8120508436),(1592,69824693100569),(1593,484583194241461855984767061255241351610372),(1594,2629947),(1596,10403119253),(1597,1071986469458690123),(1598,162730472685576),(1599,19864559623),(1600,8781690634857772146863),(1601,23622950944),(1603,190221618995229),(1604,1144036915529965726),(1605,175930383753241),(1606,238052790722585),(1607,8523309081),(1608,124259512279187),(1609,186923151433757),(1610,22817710109),(1611,1414234191004393498),(1613,23623073809),(1614,120411020501140),(1615,8117535783464169840788),(1616,990910129817329860),(1617,23622557717),(1618,188022327418947),(1619,8117526774614708150424),(1620,67103500542409781875867800),(1621,8117540287063797620936),(1623,15838453821),(1625,27985272935),(1626,22951944199),(1627,481931894272262185),(1629,130304812990620),(1630,1544752266052026376),(1631,66526158225433),(1632,85772108750997),(1633,126458804109511),(1634,69521462848593783112138902),(1636,8892389116999288766630),(1637,990910129817362633),(1638,169328817414163),(1640,170427993677846),(1642,3416099),(1643,3448867),(1645,28253323300),(1646,117579473290159396143366150),(1648,855786745484386458),(1649,2547810),(1651,53880230961174),(1652,53880029634582),(1657,22884876320),(1658,14966595740),(1664,1121515067961442473),(1665,1387159818225623076),(1667,9187528014428490023111),(1668,140203505017022),(1669,75264155644162703145492659),(1670,136903694557337),(1671,136903627448473),(1673,66524614721561),(1674,102266796236921),(1678,21475344413),(1680,8191322758109136625814),(1682,66527702040617),(1683,3088482),(1686,8121049191),(1687,14094319715),(1690,188022327271455),(1693,27985240099),(1695,6912925769),(1696,945890769034245238156711133275),(1697,990912328840544404),(1698,120410819035284),(1701,963155738054457713162245505030),(1702,71939609680754869359984808),(1710,188022327468105),(1713,70729097265498520043225242),(1716,2547815),(1717,9408897926320587399322),(1719,10293625490892744949764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xede29a83b70a6d 0x26924d5c4f11325 0x18624d8cab517be 0x2c8c3f949cf93a6) (w 0x11d44db47f38b36 0x11d41558604936f 0xb945be49f18a9e 0x27d62358b4893e7)) (q (w 0x27de15682ab0079 0x1724fec42d1615 0x282624e812d077a 0x127a50cc425147e) (w 0x12a45764a099412 0x289e0ea82a2944b 0x2d6c31285b90d0d 0x28f62d18d4a945f))) (q (q (w 0xa7a525c0cf14bd 0xdda52cc1d7062a 0x8c413943fd87fa 0x119a139c20103fe) (w 0x119a52dc1d70cfa 0x244c03385270bce 0x1d86005876094cb 0x29ae1ba800b0061)) (q (w 0x17842ec823504e1 0x16d42db8686846b 0x3ac215846694df 0x29d6005875694e3) (w 0x177a1d7c3af0911 0x3ac0164a7b84a6 0x14da540c94314ff 0x10408a4a87875a)))) (q (q (q (w 0x1f3c0164a9d8552 0x38c1524a9f854e 0x171c1b840e3862e 0xc5c07482a686e3) (w 0x2a962548af89543 0x38a1b8c54706e1 0x41c22040e38552 0x7441524107888e)) (q (w 0x11143c380be9557 0x1e1e0e882a6817f 0x32556c5bb0c49 0x2ad618b8aaf8016) (w 0x16cc4ed8627062a 0x75c3e74abd8c46 0x2a7a562c2770016 0xc429d4a9f83ae))) (q (q (w 0x2b140eb8a9f0bd2 0x87256ac4d509a6 0x9d416986a1045a 0x37c15b46a182fa) (w 0x1ea629f87a895af 0x1bba56dc25d03b1 0x1b2c18446ef8242 0xdd407286868613)) (q (w 0x2472365c46108c6 0x2b7e2238add814e 0x10943c78b8f0945 0x6fc2cf851e95c3) (w 0xbfc18088d695c7 0xc0646d828885ff 0x22b246dc2e700b9 0x17c443888471216))))) (q (q (q (q (w 0x1842573c6b90ece 0x13cc2a94aed8586 0x22f41b188908aa7 0x2bd663088c495e3) (w 0x2bf644e84f91135 0x2c464408bbd1089 0x2c5e43e8a691081 0x110a58dc4f90a3d)) (q (w 0x53c09b4b1d873a 0x60c0bd84a0829f 0x23344758872963f 0x15e2591c85f1182) (w 0x220a592c26104b2 0x1aa593c05f0be6 0x2540a74b29885a 0x2cae02f8876829f))) (q (q (w 0x3532597c42d00d9 0x26c0784b378a8a 0x2d064918354967b 0xc625a4c06d171d) (w 0x2bac41b4b4b80e6 0x26843c94b4d90f2 0x2d4e15e88828f27 0x2d9e4338bc510a5)) (q (w 0x2125b6c5cd00cd 0x2dbe233846108e6 0x1014482c42d1209 0x2d2424e4b758016) (w 0x8544014b499222 0x53c58e4b7784c2 0x109424e849f07b2 0x1a4216849e963b)))) (q (q (q (w 0x2e2c0054b7982f6 0xb242514b7d885a 0x2dfe2bb857b0bce 0x2e060a9817b026d) (w 0x2cb25c5ca350c15 0x1f6a5c8c4ef0a76 0x454158495192a2 0x182c25d8b8a822b)) (q (w 0x29ee1308a7a9717 0x2925c9c2d71a25 0x5fc0bd806904ee 0x2c8c4cc8b269733) (w 0x10cc27c87029647 0x2c9e45088c5117e 0x228c5cecaf91091 0x2ede02f88849763))) (q (q (w 0x2f1624a86210aed 0x20da0fcc02b03f1 0x21d443e887916e6 0x1a1a5b9c861109a) (w 0xb242524bcf82fe 0x2f764ba875e8593 0x2f7e2f682790c9d 0x23225f3c2170af9)) (q (w 0x358a5fbc89f12ea 0x230a601c30b04ea 0x154a60ac8bd0b36 0x2e3a60cc74f0362) (w 0x30b624e8b1d00e2 0x21fa61cc00b026d 0xf9424e4c4185e6 0xa9a622c3d906aa)))))) (q (q (q (q (q (w 0x313e005802d074a 0xd54630c9230c21 0x31b61b3844c98cf 0x186263bc17d029d) (w 0x31dc2514c859882 0x29fc2324c99893a 0xa7c56b802c995b 0x4c40344ad7854e)) (q (w 0xc1618282ba9963 0x2c8c65cc2f910c1 0x101c5c74b2380be 0x2b8463b8442998f) (w 0x331c24e4c2d985a 0xaa459e4ccf8c52 0x313c0e8829f054e 0x2cf613b8068853f))) (q (q (w 0xb2627c1950485 0x2d344304cd38126 0x33661768864969b 0x221a66fc2ed10dd) (w 0x339644d8897149a 0x33ae4318a4d10d5 0x21e443382ed16cd 0x315e31c8c5699db)) (q (w 0x33be4548aeb1085 0x127c25184cf171d 0x201c55c8a7499e3 0x33e60bc846699ef) (w 0x25ea67dc2f310f9 0x2ebc442497b8852 0x33f604d802c975f 0x220267fc22710fd)))) (q (q (q (w 0x166c67d4d05844e 0xe9434382a49a23 0x18646888c409a2f 0x346617988749a23) (w 0x283a68dc1c10eb1 0xbb44354d1f8362 0x34a65cb88569a47 0x2e3c695c071029d)) (q (w 0x34c62128c9915c2 0xcea699caf11155 0x1cc26d433b99a6 0x2dce02f8b7289b7) (w 0x213443e832310c1 0x34e617c88709a6f 0x214444e875110c9 0x33ac4334d3d9136))) (q (q (w 0x351e17c886a99d7 0x2db26a4c82110dd 0x2db6035806d00d2 0x30663ad8c190e41) (w 0x21ca6a5c3230f21 0x14ea6a6c85f0646 0x17b26a7c409081a 0xb943084d5184f2)) (q (w 0x355617c886c9aa7 0x9e409a8d6b16e9 0x126c5a74d5789a2 0x2694436449b8bd2) (w 0xffc20685de969f 0x353e0ec8d4e9ab3 0x18626adc1d104c5 0x6c44284d5f9a92))))) (q (q (q (q (w 0x95c12d853a9ac3 0x344668886149ac7 0x166c5a74d6592de 0xf244214d678c2a) (w 0x35b64478859113a 0x35c63ed8c2110b1 0x22ac43787f71089 0x10342e647f7913e)) (q (w 0x35d610b85589ae7 0x22fc42e832310e1 0x223468d88629aef 0x2eda6bcc875109e) (w 0x347c44f4d7b9a0a 0x7044324d1f90b6 0x2f743ad4d7d90a2 0x35fe03585ca97bb))) (q (q (w 0x22a443381c11635 0x2eba6c0c853114e 0x2c0442e4d8385e6 0x68c4624d85917e) (w 0x23ac39041a3917e 0x361e3ae8b0b0eb6 0x2a6c4c59b1671 0x1a1c1c74d8b8616)) (q (w 0x36360438466871f 0x1d6a3dac2750f69 0x9e44de4d8f8016 0x36462678920937b) (w 0x28fa5bacb751221 0x34e44664d9391be 0x365660a86169a73 0xaec30b820513d1)))) (q (q (q (w 0x329a30bc6c70efe 0x118a4f4cd9311be 0x14721cbc467072e 0x37c0164ca789f6) (w 0x21f42cd887e9b2f 0x350c23b8c789b33 0x2d417182849b37 0x168430c82fd17b2)) (q (w 0x1ecc3f6881f1382 0x25543b389c3137e 0x18426cec5f30eca 0x2a8e25d8d431546) (w 0x226c42b81b11b39 0x2e2c3b389c31546 0x6c42c085850be6 0x2cb439488571a4a))) (q (q (w 0x196c0b38b048e53 0x161c3a4874b0cbe 0x252c2c3495792ae 0x255a3a4c65f0e92) (w 0x27042d2874905fa 0x19143b289551386 0x245c34e801d0ee2 0x144469283d30eda)) (q (w 0x6c42f98767137e 0x1edc45d8859003b 0x2cb439488230fe2 0x10640b384ea87a7) (w 0x12447a86f911ae 0x1d262ac8a088e53 0x1fc601480270a41 0x14324abc21700b9))))))) (q (q (q (q (q (q (w 0x26f458543d587aa 0x28263a4821705ca 0xb34165812d12ad 0x2c16379841892af) (w 0x236e4ab89f311b5 0x76278855b0039 0x10641a783cf0a19 0x138c0b3865f0de6)) (q (w 0x12fc1f5495789ce 0x27ce2c483bd083a 0x279c3f887e90039 0x1dbc4df89170c86) (w 0x13c42f987670eda 0x138c1108772803b 0x129c2ac843509ce 0x17417386108ee7))) (q (q (w 0x1ca402f8221109a 0x255c25384b3096a 0x13c430a89eb0b4e 0x1ca640287d10f2e) (w 0x1ca23cbc00b0e41 0x1dbc4df89550c86 0x21442f887670eca 0x2e2c4f9837f003a)) (q (w 0x761e985570b12 0x21f446d82751a8d 0x255430c82eb00be 0x2e2c4f985f10eca) (w 0xf4c2ab801d0b12 0x1ec03e8330803b 0xd4c25c83ea80fb 0xfae2c583bd083a)))) (q (q (q (w 0x1ec40ed82a51645 0x24c26f84db05ca 0xee424f878f00ba 0x11dc63c815b056e) (w 0x18442208ca11a86 0x109425d85891716 0x155c1e9801d07d6 0x76e46f8a18803b)) (q (w 0x235c20c818d09d1 0xc341858d8e854b 0x235c20c818a8773 0x16941b4851c8317) (w 0x23d437c818a87a7 0xb242bd418b8092 0xc2c6c783bf0b5e 0x33846c942c9861a))) (q (q (w 0x10c42b243eb8266 0x270c32182830f96 0xd3c2d286b90d7e 0x35dc0e0873d0512) (w 0x20ac3df88711a72 0x21740d888a1117e 0x179c24c8d8e89d3 0x236c164830b061a)) (q (w 0x27cc1bf84e904ea 0xb2600e85571716 0x16bc4768d7516fd 0x60c1858d8f077e) (w 0xb24274827511b6 0x745c589f306fe 0x7442e8ba10aae 0x17417288828593))))) (q (q (q (q (w 0x18446a1815b133a 0x155c4f982c90976 0xb265c5801d10ba 0xfc4152c6f50549) (w 0x308c24cc4e311ea 0x36140d8838b1a06 0x20ac3fc87bf06fe 0x68c4508a9310ba)) (q (w 0x1cc43578ae50c86 0x18540df877f0f06 0x166c42e85570fe6 0x7445f82c9118a) (w 0x18544c48aa28347 0x2e2c42e81a30362 0x22fc16488c50b36 0x303430d41a3803a))) (q (q (w 0x217445f88c50b36 0x162400e87a11106 0x760d185950ab2 0x1d6a0d1c06d0785) (w 0x18620dfc217137a 0x2ae444142c999f6 0x1596212844089d3 0x1e440b83630719)) (q (w 0xb940a7407980fe 0x350c1de82f71962 0x12ec51f849d0c22 0xbde2c48b8b084a) (w 0x6fa2c5c2d70655 0x308c33641bf85ca 0x2ae43f4887717d6 0x18644f585a71a32)))) (q (q (q (w 0x16962ac82210c2a 0x255416489fd1411 0x169e3e985f10eca 0x85c5f385e905a1) (w 0x1fc42d2461b85ca 0x1ddc67d84ef13ce 0x186c30a86190b32 0x26fc48b89550c86)) (q (w 0x1d9c3b687650ede 0x12ec24a84970be2 0x153450585890ab2 0x125424b861a8b4b) (w 0x16942d344978ab2 0x24443ad45a5803a 0x2ae20dfc1bf0ab2 0x169e1a684a70c6a))) (q (q (w 0x127c08f82f314ad 0x1b1452688ad0852 0x13a43bf877d1406 0x22840df88830b4e) (w 0x169444988bf05ee 0x182a0dfc01d0a9a 0x2efc2748589092e 0x169445f84f1037e)) (q (w 0x1d2c25a865a837f 0x8a45f585871642 0xbf40e6422994a6 0x168c2d08b21096a) (w 0x294c30a86190b0a 0x29cc44741cd9526 0x8a456642f7911a 0x29cc4f38823113a)))))) (q (q (q (q (q (w 0x1dbc3218767137e 0x8a63b2895505ee 0x8a445d81cd1135 0x1d944df895505ee) (w 0x73659685f10ece 0x15340e684bb0f41 0x760df801d1aca 0x231445f8b2d1279)) (q (w 0x354200ec1bf003a 0x16c410a41bf8a0a 0x2b846a141cd8c12 0x182c2c786fd02a2) (w 0x85625d85bf1416 0x1282109c2130595 0xb32114c49d149e 0x1da428842f784b2))) (q (q (w 0x17cc5d388c0892f 0x7600e88cd09d3 0x27022d2c77703b5 0xb5c30b45a7982a) (w 0x13043aa460985e6 0x186e4ca88808c2f 0x742ac861705ca 0x186a336c60f0c2f)) (q (w 0x185c00e860b09c2 0x109406346178cda 0x7430b88c8818f 0x11022d3c01d0b4e) (w 0x169c464461788ee 0x23dc30645a7803a 0x31e4570461b897e 0x1afe63c84428cdb)))) (q (q (q (w 0x19b6221866d0ac9 0x1ca649580510a19 0x13043b4c4e10c1d 0x13c439447f18a2a) (w 0x1fce05680508e53 0x762d3801d1195 0x31a01ac03511e1 0x38401645a7817a)) (q (w 0x208e005875e902f 0x189a46dc4cb0c45 0x2c6c3493d8936 0xbac188830f0626) (w 0x15e42bd83bf127a 0x24f600e85ad042e 0x2c4038b970e41 0x1254305495796ee))) (q (q (w 0x188c31284d112ae 0x742d6893d1b22 0x24f42ac860a927b 0x24f62fa87671386) (w 0x12fc137841f0bbd 0x16b46c8860b0ab2 0x24f649e854d003a 0x24f24abc14f1a85)) (q (w 0xe5c6c6493d8b12 0x260c980089383 0x5fc0bd89c10949 0xc5431249c18996) (w 0xe3a4f9c5bb13cf 0x364431385bb1382 0x27f621484cb11b6 0x2aea4c1c9830c45))))) (q (q (q (q (w 0x2d1c3b14a099872 0x16ec041800b0ec2 0x293443a4a198b32 0x2352527c87d10f2) (w 0x24f649e8a53965a 0x364431385bb179d 0xe5e21488db072e 0x27f2551cb2d1a4d)) (q (w 0x20921cbc4cb072e 0x203a4fec30f145e 0x27f203cc81f00f2 0x36446c749fd84ea) (w 0x21c255dc317062a 0x12545054b0b9a36 0x21c2590c25911da 0x1efc1758abb0c9a))) (q (q (w 0x22fc278882b0ff2 0x24f400e8397115a 0x189c55688289647 0x24f649e801d1646) (w 0x28fa2d2c3bf0b49 0x5ec0a7495792ae 0x21920a7ca3f1a86 0x129251fcd7d0512)) (q (w 0x246454a4b2387b6 0x22fa5bbc3631a36 0x2aec3124b0b9616 0x2c7658e89569577) (w 0x2dfe0ba817f0235 0x1dda5d0c2d71239 0x102c4084777877e 0x1c403785ca9023)))) (q (q (q (w 0x1b34148875e974f 0x29845ee87130042 0x2f3e2c087288523 0x21f25eec6230039) (w 0xbb43c84be78fa6 0xbb43e9886a981b 0xf441ea4d0397ce 0x219452a883487ab)) (q (w 0x2c14888069a4b 0x270c4ae8627062e 0x842148c5f10ece 0xcac196824102c6) (w 0x24740ce808d027e 0x340c15e82bb04fe 0x1b14322829117ce 0xb543b387711386))) (q (q (w 0x156c24387550be2 0x745ee85c50b86 0x88426084bb094e 0x366c2b2401d8ab2) (w 0x2f9c68182bc82c7 0x2cf42f987670d8a 0x184405082d5038a 0x47c2b785670bda)) (q (w 0x2f7400e849f093a 0x12840a8860e803b 0x84630585150ace 0x74216893d0019) (w 0x90618a8628803b 0x2d2a148cb2d0e1d 0x2d5c308456f80e2 0x227c52f88449697)))))))) (q (q (q (q (q (q (q (w 0x7600e8a5297bb 0x2cbe2168b2f1afd 0x210a681c4bb12ad 0x216a693c8a91216) (w 0xf0a6b2c86f1a36 0x297c41b4d75880e 0x13e45644d7790ee 0x240a6bfc85710b2)) (q (w 0x1fca481c0d3015a 0x24f44644d85816a 0x32c424f401d803a 0x127439784a49963) (w 0x361e40885ce8e5f 0x189a6cdc9211b1d 0xc726c3c6231b0e 0x21426cec4250976))) (q (q (w 0x2dde443886516ee 0x245c360896d1af1 0x228a4b6c65d0bca 0x22526cfc89d0b36) (w 0x1cba2cdc88f0b36 0x2382043c461010e 0x21c231472f85ae 0x238442940878852)) (q (w 0x368e2e188069b43 0x3696451834d1129 0x27043208261071d 0x27063138d870c46) (w 0x189c311856f0b9d 0x227c4af88449b4f 0x228c4af88489b53 0x227c3ef88909b57)))) (q (q (q (w 0x22045dd885a9b5b 0x10a44e04daf89e2 0x17ac18b8da29383 0x2d9a6d1c6270c46) (w 0x8a26d8cd811232 0x2c2443a4229963e 0x2c7e02f887910ee 0x36ce44a897d10bd)) (q (w 0x282c1b18d991671 0x17c253887910ea 0x2c7e2788bb7163e 0x15526ccc389109d) (w 0x13c45dd4b1f963e 0x2c7c2a48dae9777 0x1dd44724daf803a 0x13c402f887710ea))) (q (q (w 0x36d6214831d094e 0x36bc6da85491af5 0x16243044db5803a 0x1abc47084ef165a) (w 0x15244468d2905ae 0x22f444d88c110ae 0x182600e8db510fa 0x36d64558af10d59)) (q (w 0x129c4a98c8d0e09 0x10a462a80b3063a 0xa1c2438db50896 0x22044658891003a) (w 0x152c44f88bd09e2 0x254e00e86090a9e 0x20e262ac05f10f9 0x323643a8d19177a))))) (q (q (q (q (w 0x22f258fcb1f18a9 0x7458f85491b5e 0x22f42788db4963f 0x2c7c2a7854b18ab) (w 0xf244244b1f803a 0x2c426d7c89510be 0x21c239889f1a92 0x2c7c304854f0a96)) (q (w 0x8a2304c953003a 0x8a6313860b16ae 0x1d7c3b188e10e41 0x254e59683170016) (w 0x2c7e2168d750949 0x3526301811308fd 0x3046a485fd0229 0x1dac0ba817b163e))) (q (q (w 0x130416a89530632 0x1044c1860d097e 0x3fc50685d11242 0x188c31382610a92) (w 0x1d7a060c01d0c12 0x170c0058789177a 0xc5c13082eb1b46 0x2c4444f41158c4e)) (q (w 0x17460518b1e82eb 0x1fbc2fec2eb02e9 0x7431380c10aaa 0xb5c6d4476b8c12) (w 0x30446b249539102 0x260e42d8881117a 0x1282060c0c10ed6 0x1dae311860b0ace)))) (q (q (q (w 0x2c0f4823703f1 0x9842e18755074a 0x12920f4c5590982 0x17442038b81165e) (w 0x188c25f81e90b9e 0xaac31383170a96 0x8442cb41e9803a 0x182c30789230476)) (q (w 0x742a5862303d2 0xd3428d8b4683d3 0x7e64558891113e 0x22f2108c64514d1) (w 0x5ec3b584a703f2 0x27040f48da70632 0x1664060854f0a96 0x1824311862704c2))) (q (q (w 0x7600e894f003a 0x21dc44b84f116ed 0x218c58488668183 0x7e62788b5e83d3) (w 0x17c43b8af9106d 0x11cc15786048a37 0x5fc6c684a48ba3 0x10a4237838f02f6)) (q (w 0x18266718d1a871f 0x1dae446847b1081 0x215c42083c91119 0x2c7e17688349383) (w 0x188a597c56f0c51 0xabc3004115822a 0x2d7e33c80d6968f 0xe3a5bbcbdb10fd)))))) (q (q (q (q (q (w 0x188c3138d910b76 0x19042e2838e9703 0xe3e3118d870c4e 0x295a5b5cb6b112d) (w 0x2eb40a2845318ae 0x1bec36786ab0d8e 0x20044818ac90cca 0x2dac16b8bbd107a)) (q (w 0x21945de8834828b 0x339c3cd814498af 0x3f4430414598ae 0x51443b8879106e) (w 0x30444d4ce7965a 0x2d9c4b68d288183 0x2b242f286ab0d82 0xd3443a496d965a))) (q (q (w 0x21f4430884d0646 0x11ec060896d16cf 0xc640b08ce7055e 0xbac2cc85ef090e) (w 0x1804311862704c2 0x283407f801d0bfe 0xb5c27c89908183 0x20c3af80b30e9e)) (q (w 0xc5c3c4800b100e 0x28346c880c1178e 0x188c3138261003a 0x29a44d9890a8183) (w 0x25b643288971076 0xbac0ba82af1305 0x7406086010c4e 0x101c51a82289367)))) (q (q (q (w 0x11fc20083a70c46 0x17fc060838f0b9e 0x7430089f7178e 0x188c4d98317124e) (w 0x26cc5e381150c4e 0x2d0c43040c1803a 0x45643c8885106e 0xb542cc879d1b55)) (q (w 0x163c137860d0bb6 0x2cb425384c10ab2 0xfec0fb83a68453 0x27fc23f8a2b0806) (w 0x18042ff83570942 0x183c2c7859302a2 0x8a402f41f78c16 0x7408a8d8303ee))) (q (q (w 0x2e1c20f41158182 0x9bc2c782298bc6 0xac425f84c10ab2 0x10a435a8601063a) (w 0x17a08ac01d022a 0x8cc114438f86da 0x13042ac858f0c1a 0xfec11a4401897e)) (q (w 0x27fc1578d7500e6 0x164c0a886010942 0x1286305860f0b1e 0x221443082f90c99) (w 0x202c43e87d910f2 0xe3e596838f0f3e 0x45425084010d6a 0x20da08ac0c1003a))))) (q (q (q (q (w 0xb5402f887712be 0x129c260858f0c1a 0x4545e387bd03ee 0xc7208ac0c1003a) (w 0x45421486b50802 0x7740fe4115803a 0x18042ff82b10742 0x176c2d885e3046e)) (q (w 0x18342ac84010466 0x17fa0fbca0b0b12 0x10040fb831d88f6 0x2f1c28d41f79416) (w 0x282c25381f70f7a 0x456060801d022a 0x211444883c910b5 0x12861a68d788743))) (q (q (w 0x165a28dc2f302e9 0x544174459787ba 0x21f22cbc5970c22 0x2b4c43949b396ee) (w 0x21924fbc8af1092 0x27fe44b883b1536 0x232a303c2af0c0d 0x2202515c0c1022a)) (q (w 0x28ac08a851b8a36 0x2ddc3038d7a96ef 0x31540608115003a 0x11bc2ff40c1822a) (w 0x2dde64588388c0f 0x28aa4c4c9891491 0x181c04384730a36 0x21e00e81150182)))) (q (q (q (w 0x3064a5874d0e51 0x2bf446a4115975a 0x28ae04388a10c0f 0x2bf641587f900a1) (w 0x6ac52e8c6d11e1 0x2b4600827f0366 0x2c9c25982d70502 0x9fc60080ad15fa)) (q (w 0x20ac3fc87bf0502 0x1c2456486ab05ae 0x231427c88ad0e1e 0x12ce5298087117e) (w 0x28aa57ec3171411 0xc5c40344b38966 0x248431186270b76 0x167c0e38b1a9457))) (q (q (w 0x252c49d8a5d0cbe 0x300453b8b1b975a 0x29cc4428a2b10c2 0x245c4aa88e71402) (w 0x1d944df895d1386 0x21fc2fa87670eda 0x220c43b87d910f2 0x12cc3cf880b10fa)) (q (w 0x31645e544b3810e 0x13f45a98c230252 0x1b14321844f09f6 0x1df43c18a030cca) (w 0xb5c1798ab90efe 0x22fc45088ad119a 0x228a27dc7bf0ff2 0x20bc08a4a2b932a))))))) (q (q (q (q (q (q (w 0x2b455c88c10ffa 0x25544a28281183e 0x1d944df895d1386 0x156c16b85f50ece) (w 0x283424384fb1456 0x30ca417c0870966 0x4544a5800301a2 0x1f64405879f0ab6)) (q (w 0x113461183690162 0x25545008643089e 0x1dbc4df895d1386 0x22142fa87670eca) (w 0x21f4441887710f2 0x21c2598a0d105e 0x297437880348163 0x252c0d587f30092))) (q (q (w 0x232201ac0ad175a 0x6342734049810e 0x126058804881a3 0x2c6178818d135d) (w 0x159200fc23b003d 0xae46c141158976 0x15960eb867c8967 0x1eb233ec4251011)) (q (w 0x355c48846f1884e 0x73602b81cc8f5b 0x1f9a25ec4bd0b4d 0x14fc12345a78572) (w 0x1fce25484e2848f 0x2b8a404ca9d022d 0x60c5bc482f89f2 0x10fe21f8d309297)))) (q (q (q (w 0x1e2a4d7c4c10f41 0x1bc35044b5896a 0x28ae3438a648d43 0x58a532c5c915a9) (w 0xda450241638976 0x2a763098d5e940b 0x2f6256acc2d0881 0x1fa40c54ae38b42)) (q (w 0x5ae009816a8317 0xa2c06a80d30601 0x2c941ee83c08603 0x14ec03382590afe) (w 0x276c31184d500ca 0x16f446d85031a12 0x1f3e13b87ce91b7 0x1a82550c2771541))) (q (q (w 0xc5453246a18306 0x2c9e01d8c4e94cb 0x295a56ac42515a9 0x31443944b7985e2) (w 0x25b666c896c97b3 0x182c50ac6431429 0x2cfc5cb85810d66 0x64c4b687bd10a2)) (q (w 0xc724b6c2d71076 0x152c5a3431d8a92 0x2e5c4f086aa968f 0x221c1b18b4710a2) (w 0x25b644b896d063a 0x5125f9c26517e5 0x1aac1838a49163e 0x1ef416b8ac90d9e))))) (q (q (q (q (w 0x2e5c4194145890e 0x35fa367c2d71492 0x182c50585810712 0x307c5d68772983f) (w 0x190c22687e906d2 0x1aac3598a0112d2 0xdfc0a287738d9e 0xbac61241458f36)) (q (w 0x30963b0883d155a 0x1b3c3b988f30d55 0x11fc2ff854b0f36 0x133c16b8c25028a) (w 0xd346b8414589a2 0x307c2c0872d1b32 0x28623b9c60b1416 0x8cc35885df122e))) (q (q (w 0x163c427860d172e 0x13042ac8b09083e 0x13443b984a7097e 0x36823b9c96d099e) (w 0x1dcc50cc88905ae 0x25b40a2831d168e 0x2efc3f341458092 0x2d1c02f87bd13ee)) (q (w 0xe3a0a2c14500be 0xe3e2a487ef03ee 0x20dc18e8b4716cd 0xbac18a886101fa) (w 0x133c2688807155a 0x129c50589b28ee7 0x25b643b888515f2 0x2c242b4c9bf0ad1)))) (q (q (q (w 0x293c43a8709069a 0x1dcc4b68837071e 0x1240a2887910ee 0xe3e2a787b8828b) (w 0xaac1c7847f0c05 0xa040d58bb48ee7 0xb5c3fb47b984fe 0x1dcc4c986ce92db)) (q (w 0x1dce0a2889f12da 0x129c4df8bcf0c15 0x22445268b090e12 0x260c48184b506da) (w 0x1fd4437882719be 0x15a4384490385ae 0x22441a68a4d1612 0x1d8e00587628ad3))) (q (q (w 0x22ac48187ef0ad1 0x1dce0a2889f0ee6 0x240e5cb897f1a35 0x5160a287731101) (w 0x1dce4248aeb10e5 0x215a4b6ca551091 0x21045a3831d16aa 0xbac18a886b01fa)) (q (w 0xb5c45e889b155a 0x1344267808310fa 0x1bdc46040fd914e 0x1240a2887d01fa) (w 0x16245e2862481fb 0x13bc59685ad1416 0x17841f185da828b 0x25fe583890a87c7)))))) (q (q (q (q (q (w 0x2f2a0a2c1451179 0xce462c81290342 0x113c22682bd0576 0x1dfc3be8a030d8a) (w 0x230467d8ab9096a 0x229c43e82d7028a 0x13c43f6889b0f66 0x3f6024848701fa)) (q (w 0x2ab2094ca491091 0xbb432641459642 0x1efc2dd8abb10e2 0x232441487f91056) (w 0x12445f848709f6 0x12607e88ad1106 0x1220d0c2a91555 0x12607e88bf09e2))) (q (q (w 0x3f65758b071535 0x297434482d916c1 0xce627b89670c66 0x80c0ff825103b9) (w 0x19366c2827e89f7 0x130447b858f0c19 0x124344c7a1097e 0x4d46b549b38bde)) (q (w 0x182a4fbc06b04f2 0xdb4422461b8c36 0x2aae52a8dad149f 0xd346668a4f1121) (w 0x209c3fa850d0e52 0x183c16a8b3110b6 0x2cc442d8aab094e 0x32543578731117a)))) (q (q (q (w 0x292a527cb2d0dfe 0x1c1443788450d06 0x36b4555838f06da 0x20bc32a82a49497) (w 0x1eec68f834f1276 0x325442d88270fea 0x24bc500896912ee 0x2cc439687350e6e)) (q (w 0xa963ef8a4b10b6 0x1cb61c7836d0fed 0x15a43968b3f10b5 0xa94253860f05aa) (w 0x1c9c59688bd1186 0xa96455889f149e 0xa922b4c5051921 0x186c3f885811366))) (q (q (w 0x2012152c5ef0092 0xb5454b472d986e 0x1bfc66d8ad91856 0x139a402c1b10e62) (w 0x35f44d3418f831e 0xc4c31349b390ca 0xd9c6534a4b89a2 0x2a5e670821c949f)) (q (w 0x1a1c3c887b5133d 0x1c0c52a499f874a 0xb401782a28e07 0xa8e03282a29557) (w 0x17fa3f8c7f10c35 0x2c1e2378abb8a9e 0x3552590c2550401 0x36546a38d9514e6))))) (q (q (q (q (w 0x2d5652f8834967f 0x1ecc40f832f1081 0x10a428288f896c3 0x1df25b3c7f1054a) (w 0x232c5b38b3f0522 0x1e3424f42918fe2 0x190c359478d894a 0x146e28d88ca967f)) (q (w 0x9ca5b3cdaf1145 0x13c45df4273874a 0x232c45e88811572 0x2ff445142918522) (w 0x17425dac885175e 0x1cf44304bc58a9e 0xf7c210473d909a 0x18621d4c3ab0752))) (q (q (w 0x12921d5cd671a8e 0x1192210c42916de 0x1a241484b6f81c2 0x176412a82709797) (w 0xbdc1684bcf8bc6 0x2ff62f482a685ef 0x15f418f83a50d0e 0x156424a822d039a)) (q (w 0xa442c48a0b0c1a 0x2f2c04384cd0992 0x20144264c1f854a 0x17c3bf887710ea) (w 0x1ad46218b671a22 0x2f2c14882a50f7a 0x17c4034805983e 0x152c2ac8495039a)))) (q (q (q (w 0x132414881f71416 0xa945e58087099a 0xf0c25141cd900a 0x248c2c7815103ef) (w 0x1256214860f0c16 0x2edc02f873d10f9 0x183411985df0b32 0x100420f858f0a96)) (q (w 0x125425f84c10ab2 0xa4440281cd0d6a 0xa945e580870992 0x9b40e88200839b) (w 0xa4618f8d168403 0x39c15682a30dc1 0x10062378d008547 0x1256018802d08cd))) (q (q (w 0x173c49384070841 0x1fc43138a4b061e 0x132c04384cb0c46 0x17fa043c2a5039a) (w 0x132c04383971702 0x9fa043c2a5039a 0x15542ff42a58d56 0x8e40da43979a1a)) (q (w 0x108613c89ee880f 0x22322e7c22f1379 0x102c29b459b8b36 0xeb4299440b8a6a) (w 0x12fc48846b58a6e 0x1b86281800d1462 0x36ca39ec2ab1719 0x2444006480589e6))))))))) (q (q (q (q (q (q (q (q (w 0x2a1e543866093df 0x14da5c0c91100d9 0x21925c6c02f0062 0x10b46a84bcb934a) (w 0x307c3f88b6c983f 0x173613085cc96db 0x1b845b6cb6d010d 0x249c29a46e1810e)) (q (w 0x2e3260fc6b500ca 0x2c8c5184b8d885a 0x2c8e0d8885a9463 0x1c044868891125a) (w 0xe8c053889f086a 0x14e414e81d5014a 0x26f45bd861a984b 0x140c03988f70c37))) (q (q (w 0x4d4252891107b6 0x2db42f3808700da 0x28c448846e18dc2 0x1a243704a31826a) (w 0x85c2c685788dc3 0x25b64b688a28b1b 0x20164518805118d 0x95612a82510a69)) (q (w 0x22aa54bca9705a5 0x10342994b7b889a 0x1a245b64c2b8812 0x1a413c8a9696db) (w 0x10840354c2d80de 0x1082619cd7304b6 0x244c29c806b04ae 0x173429c42579866)))) (q (q (q (w 0xc8212bc25700ca 0x2a5c2538a35184a 0x1034036813516ea 0x1b8412b807307fe) (w 0x140c2f485e709de 0xa0212bc08716da 0x2a7446545cd8d5e 0x30c15185cd0efe)) (q (w 0x29416a80a702b6 0x137c09a845f05ee 0x14bc20480311226 0x17a42f386e104ae) (w 0x2a5a12bc08716da 0x1aec14543218642 0x2494482452f8efe 0x3447b82e50ab2))) (q (q (w 0x140c2f4832105ee 0x21c5b6800d026a 0x1564172861a85ef 0x140c00686e109b6) (w 0x136c5ba8b6d010e 0x1f3a190c00d0dc2 0xbdc19084c91b16 0x1b8412b8529001a)) (q (w 0xf212bc08716da 0x120423286050216 0x42e2f3837308de 0x30b212bc68904ad) (w 0x140c12b81330306 0x4ce04386e116da 0x2a12bc3110f8d 0x21c099825713b2))))) (q (q (q (q (w 0xc444d442f7801a 0x21c190c00d0016 0xbde09982f7099e 0x3644294c5b31225) (w 0x21c17b853d16b6 0xbde0998a4b0266 0x21fa30dc28910dd 0x1a2643b887514f2)) (q (w 0x754155843d16c5 0x17062e08798887b 0x2762294c53d0a51 0x33c46a146e1899e) (w 0x11d455d4799884a 0x1086210894e8f9f 0x12ec307800708a9 0x9842108455884a))) (q (q (w 0x1c08a426184b6 0x986130800788f2 0x9843128311129d 0x10865d58b8a84c3) (w 0x1e3255dcd2910f9 0xc643108b6d82f6 0x1c00584548c43 0x8542e5862309a2)) (q (w 0x11e4686426184c2 0x9842678d9c88ab 0x2dd648b89e284c3 0x30961ec8bab0af5) (w 0x98613087f1129d 0x1112329c65309d5 0xeb45904c338172 0x237c35f427384e6)))) (q (q (q (w 0x201a35fc4251b26 0x10944f44b21981a 0x303627987c093d3 0xa8452c8077152d) (w 0x1cca03bc30f04ea 0xc544d44a598346 0x2ecc03b894e986f 0x30dc4cf407784c2)) (q (w 0xa1c13086e11496 0x16c02b8afc989f 0x1b8421289e90c4e 0x3257ec261186e) (w 0x13440058c558a52 0x313c3708c3715fa 0x267a57ec2ad04c2 0x133c268890500d6))) (q (q (w 0xa1c1aa8c450972 0x30e225cc3d9084a 0xd5402c867d186e 0x12e462284cf09a2) (w 0x9842128afd07b2 0x3244330407780ee 0x98403b85030b7a 0x1b84518800c80ef)) (q (w 0x98457b8261084a 0x133c19082608973 0x14a2190c4b909a2 0x133c268832116b6) (w 0xc864a782610972 0x18a225cc5c7165d 0x2d64489467d96da 0x140c13c86608dc3)))))) (q (q (q (q (q (w 0x253e21289010b7a 0x25c0354afd84c2 0x134404e8067088e 0x24042de8503099e) (w 0x2761908261084a 0x154299825d166d 0x140c5b484b906ee 0x2eac2bc4b2f8b7a)) (q (w 0x27403383771ac6 0x2bf459784cf09a2 0x1dc19085030b7a 0x1adc4fa407784c2) (w 0x1de03b84cb1252 0x1dc23a8b9f04c1 0x276170863880ef 0x109422380b90019))) (q (q (w 0x45403b84830976 0x9842d986e084c3 0x27ba130c4cf09a2 0x267a190c2610976) (w 0xc3c13a85c707d6 0xfae12b82870692 0x9bc2ee823b0b9d 0xfec201853903b2)) (q (w 0x237c0368135094a 0x244c5c08913084a 0xc842d986290626 0x8ee130825707d6) (w 0x8ec5d584bb0c15 0x1e6447e84408477 0x109425d806b026a 0x13442678aaf00ee)))) (q (q (q (w 0xf7457642618842 0x17b429281a30c52 0x127424f8911034e 0x98411d84250347) (w 0x253c25d87a10976 0x1ac47e8d428477 0x8ec03b842115aa 0x12ec26784d1155e)) (q (w 0xc8666f861a84c3 0x22042fd876511ce 0x14e40db81d71192 0x133c1bb82610b92) (w 0x2aba130c0770476 0x98613084d1099e 0x17240e983770a71 0x98610a826087d7))) (q (q (w 0x165c038805b0785 0x10860a7862887f7 0x127c57b83fb1a05 0x8ec212849d07b2) (w 0x1c433e426184c2 0x98625d826087f7 0xddc02a80651a11 0x149613084cf09a2)) (q (w 0x31145b484bb029d 0x8ec2128525029f 0x132c0d1423b84c2 0x132c21041a3884a) (w 0x14ac67c8b1c84c3 0x127c1ec81a304c2 0x8ec2658425093a 0x12ec5c041a38976))))) (q (q (q (q (w 0x132c12b89151226 0x171c518849484c3 0x68c265842504c2 0x311468141a38476) (w 0x132c21283fb04c3 0x27a21fdc1a30476 0x118c2368d7500b6 0x127c1ec895702f2)) (q (w 0x8ec2658425093a 0x5e625d83fb0346 0x2962098c1310f19 0x132c1ba84b914e2) (w 0x169448a8a2a8347 0x16f428184cb04ae 0xfec212814e87f7 0x53e0bc823b0996))) (q (q (w 0x10942f681bf034d 0xf9c3074179829e 0x53c2828178837f 0x220416b8ade82f3) (w 0x1dc212823b9192 0x2d2c3f543e782f2 0xfee05181c5838a 0x182c3078b571975)) (q (w 0xf9c1fd8ae08843 0x12ec0bc84d1029e 0x80c11c85dc82f3 0x8540bc43e784de) (w 0xfee699851c82f3 0x8ea292c17913dd 0x5e424e852507b2 0x5e610a8077084a)))) (q (q (q (w 0x5e2089c0410225 0x31d455941798976 0x23cc3b2423b96a6 0x224445e88ab0be2) (w 0x1dc464814f0996 0x1094130414f842a 0x12ec2c88d5284c3 0x5e40a781db0a4b)) (q (w 0x12ec658826082f3 0x53e0bc814f084a 0x128a0bcc4251951 0x10941a983dd02c6) (w 0xf0c482806a82c7 0x58e267814f02c6 0x35120edc54703f5 0xb5447b835315ba))) (q (q (w 0x58e0b1814f0c22 0x109422083251a85 0x133c0b18aae84c3 0x56c5a5416389a2) (w 0x56e0a78d4304c2 0x13440ad81c515c1 0xf74630415b82c6 0x10946a18c990786)) (q (w 0x34bc28641c5899e 0x17cc3b389bf1586 0xcfc57080a1084a 0x56e0b1815b038a) (w 0x58e1e883cb09c5 0x56a0e2c4f31591 0x56e03b88c90976 0x127c0968b4904c1))))))) (q (q (q (q (q (q (w 0x56c212814f1222 0xc4410942618976 0x109430b81788427 0x1e320bcc14f02b6) (w 0x12ec0bc43258806 0x160464b861082f3 0x1d9c4df86c51ae2 0xbac0ea85f51102)) (q (w 0xcfc29c8ccf0972 0xe741c8849f023e 0x53c130843f193a 0x12ec24e8b8f198e) (w 0x28c0bc842502b6 0x165c0388057026e 0x12ec24f849d171e 0x5e4130815b084a))) (q (q (w 0xb5c103823a8147 0x31c08f8cc7108e 0x109425d849f093a 0x5e421f815b029e) (w 0x1dc13080a31106 0x31e04b81a68147 0x31c2f6856b0c15 0x12ec6a287f11932)) (q (w 0x7ea063c0a3084a 0x16f4330415b856a 0x14545c541798a06 0x8ee0a780a3097a) (w 0x1e24590890b0f21 0x1d94473806b0ec2 0x41457342618be2 0x986130875a820b)))) (q (q (q (w 0xa9c16b82eb1a25 0xbc3ad872b034e 0x1f5c130802f8e32 0x134426787f10476) (w 0x1dc26580a3018e 0x5e60bc80a28477 0x4de02e8525026d 0x21044358a9b10f9)) (q (w 0x26fc473867b114e 0x9862f887670eca 0x98445f82070209 0x159c23480f1005e) (w 0x54435f86110b02 0x4dc02b812d097a 0xd4c19f80a300ee 0x127c0638179029e))) (q (q (w 0x109411d84bb093a 0x212c54d8832805f 0x239c13f8ced0362 0x17c43b387651386) (w 0xbe034802e80af 0x32741c8839d0a65 0x10942818901012e 0x15c69b4097829e)) (q (w 0x184416a883109f6 0x21c202bc2610b02 0x220c456884701fa 0x15e15a805701e3) (w 0x1dc43228a851089 0x184413282d50be2 0x128c2ba856b04c6 0x9dc212829f03a2))))) (q (q (q (q (w 0x12ec3788c91062a 0x134400585c50996 0x53c051802f099e 0x26fc5918510820b) (w 0xcfc08285f10ece 0xbc64884ef018e 0x2e2a082c0771192 0x3c419f82610b02)) (q (w 0x12ec3788097020a 0x132c063814f00ee 0x134400585c513ee 0x25e05184cf005e) (w 0x11a41cf824100ad 0x2df44808c9d0b8a 0x1bc458e80a1012a 0x12ec24f8cb10f5a))) (q (q (w 0xcfc0518077084a 0x25c017814f018e 0x15e1368d5a805f 0x24f2017c215005d) (w 0xec0fe40778a7e 0x1292050c1d3012f 0x4c450440a3864a 0x3c601d8242818f)) (q (w 0x17c43b28a0116f5 0x4c622788aa820b 0x22f43b6891707f5 0x17244648b2d0be2) (w 0x4de2658b590b32 0x10820a7c22f043d 0x18f45bd4137826e 0x1dbc50086431122)))) (q (q (q (w 0x23242f88bf70eca 0xbc2658137094e 0x5e65298048826f 0x154a0e8c54706bd) (w 0x81e0d88afb0862 0x126410381d110b5 0x2eb464a838b06b2 0x1fd43dd88c316f6)) (q (w 0x280432187e9113e 0x1dbc4df895d1386 0x8fc2f887670eca 0x172409b837f0996) (w 0x21ba09bc8c9005e 0x197c42d81a114ee 0x31452e8207108a 0x24ec1c584990316))) (q (q (w 0x2dec64a8bad089e 0x1eec45588c3117a 0x8fc188889f0fea 0x1d9c4e1895d137e) (w 0x1fa43b28a0111ce 0x62e2f8876f0c86 0x294a01ac0351239 0x113209bc8c9026e)) (q (w 0x17c43b28a0115e2 0x81e2a283ea8343 0xd643608a1d0a71 0x87e17686ad0bca) (w 0xa2422684ef143d 0x8ee35d8a030cca 0x2244103872f10b5 0x87c61b886e840f)))))) (q (q (q (q (q (w 0x230c27988ab0b92 0x220427982070a86 0x133c265889f1186 0x4dc01782f7010e) (w 0x20cc07e884a826f 0x90e2a083ea840f 0x228443b8bcd10a1 0x1dd42798acc84c3)) (q (w 0x220c131c87f10ea 0x1640ac81f6853f 0x133c08e8195029a 0x132c017847d09a2) (w 0x2b4c42340598082 0x286446a887111aa 0xacc02c8d6d09e6 0xbc130829f0996))) (q (q (w 0x2ca41218b5b13e6 0x1662658137099e 0x16ec0da82390bb5 0x15c0a785dc823b) (w 0x76c15a8395062a 0x74408e80a103fa 0x15e2dd826d03a6 0x2864418c0b10fd)) (q (w 0x87c387897110e1 0x22b45e68852823b 0x476279811c829b 0x4744628bcd10b1) (w 0x2862dd80a1029a 0x75c18a827715ad 0x1ac5ad80570142 0x4dc265805900ee)))) (q (q (q (w 0x1665ad813680af 0x1242fa80571545 0x15c265802f00b2 0xf8c1c98a3280af) (w 0x97412989cb0a72 0x15c0438aad0a7a 0x133c01781370b76 0x166017889e80af)) (q (w 0x15464081b70641 0x28044408b7b06b2 0x17144fb876511ce 0x17c402b85030996) (w 0x17140a240779192 0x1de02b80770143 0x35415f84fd11a9 0x2184226844f01a6))) (q (q (w 0x4763cf887d10f2 0x15c4fb81050091 0xc0209bc02f0996 0x21bc66f836906ce) (w 0x239c3dd88ab117a 0x1dbc32187e9023a 0x1242f887651402 0x132c11f805713ee)) (q (w 0x220208ec137005e 0x1aa09bc05713ee 0x32fc31541458112 0xda40a282d7060e) (w 0x280411f844f117a 0x1fa43b886450eca 0xa1c2f8876f0c86 0x12408288ab0052))))) (q (q (q (q (w 0x47401789f70996 0x16403b813700ae 0x15203bc0570142 0x132c12e8c1f1a0e) (w 0x21c28184d1099e 0x15142e040a1805e 0x28468441058a06 0x15c03b802f010e)) (q (w 0x1de012862a80af 0x244c1a685411831 0x208c4a385b30ec6 0x2c0188055005e) (w 0x133c005800d074a 0x302050c05709a2 0x34c06a8bad1636 0x245c5008c95089e))) (q (q (w 0x1d944df895d1386 0x1e442fa87670eda 0x2c38986cd0042 0x134441184cb0ec2) (w 0xd02060c02f099e 0x35c177867508a6 0x113405683690c56 0x190c3228281089e)) (q (w 0x32fc4ae89c31402 0x1d943b787710162 0x12d42fa82d70ece 0x304143899f100e) (w 0x132c3b0802f1046 0x2c38986cd0042 0x134405080831052 0x21a010c057099e)))) (q (q (q (w 0x133c005802f18aa 0x86010805709a2 0xd6402a8b910e1d 0x1d9c3b28a01089a) (w 0x1ab202bc5c90bea 0x15c46440a189e6 0x843e3825d15ee 0x30616c88f480af)) (q (w 0x3561b383690a15 0x840178a0d0c0d 0x15c01788a1113e 0x239c52787fe823b) (w 0x17ec3b68765122e 0x5162dd8622826f 0x112c0d0837f0315 0x53e0108628829b))) (q (q (w 0x27dc02b802f0299 0x15c0bc814d9192 0x11320bcc02f0896 0x2204437875901aa) (w 0x17141208827117a 0x239c500898502f2 0x17c43b3876512ba 0xbc0a680490042)) (q (w 0x51408e80570896 0x51445e40578042 0x22aa06ac02104ae 0x4760108057028a) (w 0x43c589827310b5 0x3bc4378551021a 0xd640558461102a 0x95c0378b2d0a3a)))))))) (q (q (q (q (q (q (q (w 0x844fb84291462 0xc445b2859900e6 0x17d43b68917023a 0x35606a8021028a) (w 0x26ec45580e717b9 0xa9c06285f50ede 0x3541a48275075a 0x1bc039802f028a)) (q (w 0x356188802100ae 0x230a077c6c514ad 0x295c440410d9816 0x17c408f87670d8a) (w 0x13044558429093e 0x140c17582591032 0x171406a80570f8e 0x15e0108145021a))) (q (q (w 0xde423883991631 0xa2c06280ab08c6 0x23ac3b2885111ce 0x7444d88650bf2) (w 0x2c42087c429005e 0x2ac231837908e2 0x1d94473828b018a 0x94c087886f0be2)) (q (w 0x10a45b282eb04ba 0x17141208057023a 0x1cc0108145021a 0x514464405781aa) (w 0x211a02bc0570042 0x172431140d5977a 0xbc02b8087021f 0xd3444940578042)))) (q (q (q (w 0x2bdc08688c8823b 0x26e43f2414d8042 0x21b20bcc029004a 0x1f920c5c87f05da) (w 0x686014802508a2 0x366a0e9c14d14a5 0x1240fbc8c91496 0x15c010802f03a6)) (q (w 0x2c3a74049829a 0x87e0108626829b 0x2f9a11cc7f10091 0x88c09b424185da) (w 0x261447382410512 0x280449d876712ba 0x162111c5f10eca 0x1660108049141a))) (q (q (w 0x239c5778a1d00a9 0x21ba121c5f50eca 0x90c0248021141a 0x90e024814f05d6) (w 0x2204111c2231179 0x19140bc82eb00fa 0x8450685f10ee2 0x283443782390092)) (q (w 0x16412180210092 0xda409b4059829e 0x219444d8ba30a3a 0x1e9c40987e110ee) (w 0x1db448b85bd0b32 0x288a09bc02f0be2 0x21f449d8a4f0482 0x239c3b689171016))))) (q (q (q (q (w 0x53e2f887651402 0x1914176807d0445 0x25744c2814f0ee2 0x166443785f10ece) (w 0x16f411c813702f2 0x1240108a0d00b2 0x140c18b806680b3 0x18a2033cb690b7a)) (q (w 0x8402b8a0d156a 0x19c50688bc80fb 0x2aba033c02100ae 0x2a84034413780ae) (w 0x4dc2cc8b33036e 0x1db448b807d00ce 0x8450680590be2 0x24d443b40598092))) (q (q (w 0x12450688aa80cf 0x20ea02cc0590042 0x86c2bf407d94d2 0xefc31485030eee) (w 0x1642e180210472 0x11f4404414f8092 0x29c0c3829d0076 0xcb413281fb0406)) (q (w 0x162c0d282a90502 0x984033807d05ae 0x19143b389c305d6 0x19e43b85f10ee2) (w 0x13c464a803514c1 0x121c45e882705ae 0x1dbc0108a0d0ab6 0x1d9450089c3137e)))) (q (q (q (w 0x17c43b3895d130a 0x5e40108a0d1102 0x53c00e80671156 0x18a42b78a0d005e) (w 0x12411c80590b86 0x1934219401d8042 0x232201ac95d1386 0x8400e8059941a)) (q (w 0x26f424a401d8092 0x10a43a4821705ca 0x19e00584948093 0x5fc0bd80a30155) (w 0x10a4033821f0852 0x28e010801d00ae 0x226a0a7c01d11b6 0x53c1bc417b93ca))) (q (q (w 0x7ee3bc887c830f 0x7ec3bc8d23162d 0x80e0728d2083f7 0x17cc3b8864503f5) (w 0x19c1ac81870406 0x166402b80490852 0x28c010801d16ca 0x336403e4187829e)) (q (w 0x1f454c8b5480fb 0x239c4dd86451aee 0x17cc3b2876f0ee2 0x61c4bd80c501ca) (w 0x10a402b804900ce 0x28c010802f003a 0x3b41bc80aa80fb 0x53c214806700fa)))))) (q (q (q (q (q (w 0x61e0108057003a 0x6dc0ef852316c1 0x2cf415082a7056e 0x5ec0c3837f0406) (w 0x25744e189171376 0x17c43b3876d0ede 0x1f407680ab06b2 0x15c2148067005e)) (q (w 0x2d942cc8021029e 0x28342fe407d803a 0x2ac1bc8203005e 0x5fc0518049029e) (w 0x10a402b806700fa 0x2242024c01d0042 0x15a4399406795b2 0x7432081d280fb))) (q (q (w 0x15bc5b240498092 0xeec516414f9022 0x1c421483750346 0x1f6201807c82f7) (w 0x12402b802103ed 0x1c4214807c830f 0x35203ec17b029e 0x53c03e80ab01ce)) (q (w 0x28c4088b6505d6 0xbc450801d0042 0x16402481871106 0x114200ec0490042) (w 0x2bdc09b40498cd6 0x74043802113b2 0x15c3104059805e 0x188c2de89d905ee)))) (q (q (q (w 0x16418b802f010e 0x76010801d0c4e 0x16400e842d00d1 0x861c98538803b) (w 0xbe3878a110511 0x20da02bc30f0c4d 0x140443740599492 0x28e08e88a080fb)) (q (w 0x1132055c1b70a71 0x1a54317806106ca 0x232a06ac1cb0d22 0x2ec208ec087151e) (w 0x2ed209bc8a30952 0x4dc45c414f8266 0xabc0a74137855e 0x23ba09bc2ab026e))) (q (q (w 0x283c4b080ad016a 0x109c3ab414f8362 0x61e054828282f7 0x137a0d1c3e9098d) (w 0x231a0e5c4d9003a 0x1401b41d38142 0x1b9c227844d0c56 0x2f5444f41f78c76)) (q (w 0x7ee23d84791122 0x80e28185450879 0x63a10dc5450c01 0xd8446c418f895a) (w 0x9e40d3421f86ba 0x11e42138c328447 0x90666289288473 0x108c22280bf0126))))) (q (q (q (q (w 0x110c26183548127 0xde44fa40bf901a 0x108c05f80710302 0xaac049824108d6) (w 0x301430184550a8a 0x2fe23584230f9e 0x11ac120c4230c9d 0x20d464588608487)) (q (w 0x23dc11182cc84af 0xb5c4e48a668447 0x269417c852e84b3 0x98617c886884bb) (w 0x9ce42480fd1109 0x32e214ec7c91149 0x349a14fcbaf0966 0x30a459a42b389e6))) (q (q (w 0x16ac42142b59112 0x3d43bf84f30476 0x20d4424883d134a 0x12a44e9423b853e) (w 0x3f443988690b4e 0x1aec01742bf8326 0x30a43bf877d0b56 0x22bc4338bc1134a)) (q (w 0x3f415f8864805f 0x12a457f402f805e 0x21dc430887b057f 0x8ec14f802f10f2) (w 0x228c4d88876805f 0x244a11dc8651076 0xb66034806b00da 0xaea060c2db0181)))) (q (q (q (w 0x16c13842db8416 0x16742af4301883e 0x9cc45743218766 0x29c5cc427390e6) (w 0x270c16b83258502 0xd2612f85368683 0x68a0b5c16b0c29 0x2a94445435d96ae)) (q (w 0x20e4646813306bf 0x1ad21b0c895085e 0x22421b2c45f0302 0x741af43699396) (w 0xda4239883906c2 0xf8c180823486bf 0x31a465288d88603 0xa421b4c6eb1406))) (q (q (w 0xa460058aab04ea 0x1d841c8c4a91611 0x2ecc62187630ebe 0x14a418e881b0106) (w 0x2c1568291003a 0x13e4505814c8523 0x1aac4af8ac9094e 0x20c38c82d71492)) (q (w 0x1e24005852913fa 0x12a43af43998522 0x2be4043881b0016 0x1e821cec00b0ebe) (w 0xa9c18f8af9094e 0xe7429e8a870bd2 0x1e2434383a50062 0x2c3af83990522))))))) (q (q (q (q (q (w 0x1e8450a87828733 0xa9c175831f0c32 0x1a1c1d28a75034e 0x1e240c9800b0732) (w 0x13e44ac41a78522 0x26dc0a680830ec6 0x72c0d38a0d0a52 0x2c1cc82430ec2)) (q (w 0xa462378480834f 0x29d42948b150105 0x1bec4aa892f134a 0xc0425485990866) (w 0xd341bf81a70f22 0xc7e00587970ebe 0x316c38c84ef0e5d 0x1c5400e80870266))) (q (q (w 0x69c0188797063e 0x187a18fc00b0ebe 0xb5c15787891312 0x1c6459085990c02) (w 0x21c0998a750a72 0x69c01883a5003a 0x29b21ccc00b0ebe 0xabc56487890df6)) (q (w 0xe9429b84ef0c02 0x1cfa1cec00b0062 0xe7404184f10952 0x206c005875f069a) (w 0x269218fc31f0732 0x69c6a543998c6a 0x152c3cb875f069a 0x2c18f853d0106)))) (q (q (q (w 0x2a54387873a863f 0x1d841b181a70f22 0x20c005831f0486 0x141c53e439d8a52) (w 0xe7439084550f12 0xd8c0d3879109e2 0x2c18f82430ec2 0xa221cec5290106)) (q (w 0x1e5c0e08a951232 0xe7453a82f908aa 0x20c1b181a70f22 0x11e412087611396) (w 0x20c278800b063e 0x90618f84791396 0x29d40d38b430f21 0x1d841208789073a))) (q (q (w 0x906005831f0486 0xc7e12089b70ec5 0x29d400e82bf1035 0xac14842bf9686) (w 0x1d8c2a4800b0062 0x152424042918482 0xc401582410ec6 0xafc3c4402b8016)) (q (w 0x1d8c3af802b08f6 0x1e443b0800b0482 0xa42015c31f034e 0x34005802b0486) (w 0x1c2c227400d8016 0x333404886b28057 0x24609280c90152 0xbc406680ef02dd))))) (w 0x363a077c1230312 0xb7c00d0be2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,136903896244377),(4,1261055728110739476),(5,113261375897747),(6,136903023509662),(7,1062978720179380399),(8,145140366901257),(11,11953868503918762827842),(12,20669816852),(13,188022327074841),(14,2089179),(15,15906611389),(16,71939646596771462088564902),(21,69826371051542),(22,1237138),(23,42207877501359560755511540857831866520),(24,1630354),(26,126033911278573609105358854),(27,12027736546106405347394),(28,145140367032329),(30,11275534473),(31,13423018121),(32,13423149193),(33,1148520721666203814),(36,235851083202582),(37,10920801280799883427865),(38,59378191794217),(39,193141617416390632146481496068),(40,25692219484141622464217094),(41,27984887844),(42,1148547113099509926),(43,140202632241335),(44,11364032102504363163706),(46,13691617436),(47,17047027771),(48,14942214005766452543494),(49,10330847757756753248281),(50,113262516822174),(51,1531355828123828309),(52,1302674),(53,1433746),(54,1695890),(58,1040455772025438319),(59,193134968324319696343904960528),(60,1477307135977652241),(62,131953610186873),(64,71939646596776409353797790),(65,1035941175671111782),(66,100065961246871),(67,136904634491092),(72,3357699267572028088339),(73,616563660768709048951132160152),(75,70125113921492577663877273),(76,102266125508775),(78,14794631054223724380164),(79,1148521271623344298),(80,7181361222),(81,1117009269243183173),(85,1071984270166769703),(88,66524480495647),(91,10182981046451145187346),(95,136903627808937),(96,14499483149046451929092),(97,116558702772373),(99,38884422113922013366774196199052509331),(104,23623073823),(106,3813566278610727844145420400216484857193218052),(107,10256632915856673923090),(108,10256777031044749778962),(109,10256777044239291965458),(110,10671562903),(113,9408663729243554046105),(119,409875398806200345),(120,64382716246792943017574548),(121,1004420376862851223),(122,8523628606),(124,1724912746170343449),(126,47832715681817),(127,140204444623063),(130,1121525515335098537),(131,8117526774614708134039),(132,195717969240100),(133,616564265785075222772851482792),(134,16108044409),(135,140203236507823),(137,60453080139243292447654036),(138,120411020501188),(142,9372067506162419302526),(148,11364338347281776025660),(152,188032596230166),(153,1144051209248342203),(155,9372067502312316543102),(160,57490956710112557385831415436753895430),(162,140203907596463),(166,1053955574180593770),(167,15287846144531794306920960425854025732),(173,614088383898493834126666530968),(177,23622950981),(178,27918327870),(179,210015244001311),(181,1032557449865667722269186719750),(182,188022327336991),(183,206722011873438),(184,1085494518957334697),(185,8892402629997260054577),(186,1080980471284957246),(188,14362288135),(189,139652272644222),(195,169327206801427),(197,1053944579600760895),(199,193520153632793),(202,10805821596),(203,65289410679062857648423062),(204,10805805208),(207,175925887361063),(208,22952984583),(209,1067474622353146012),(212,11807285334449135616032),(215,162730741145638),(218,1409189),(220,1058470172212977850),(221,983013855503596981728575774744),(222,30830375736082308503060484),(223,120960574857403),(225,169328817528867),(226,3383403),(228,10846928735012546469922),(229,122609909481630),(230,1144051209986597076),(231,14462706750640181534754),(232,8781690621113876734121),(233,1144042956668985414),(236,100067236446375),(237,69822882502621565881204900),(238,126456052433063),(241,2089281327771039405301756061679620),(242,1121514519010893970),(244,64684910866723907872399414),(245,732949363068065809792615391240),(251,465523227369552851621757041318335533416454),(252,56631023542345),(253,12544907498385669562459),(256,72846340749794557503545480),(257,9187537021625664159913),(259,6715371531136397697064),(262,7017978669840536462358482102829060),(264,238048428646425),(265,9408686257138100986029),(266,16175030485),(269,136904701313193),(271,17115291237433247915540746219387142148),(273,959378883568165018),(274,175929175679008),(275,11275329595),(276,8892393620597103984816),(282,8892402627796626948264),(284,1121513418358202515),(285,76774611802785801894002748),(291,77077913371531910118367390),(292,8120827936),(298,1044962122311016623),(299,11806753976770563661878),(300,32439284269076),(302,8523276310),(303,131403854708903),(304,981884782848458815),(305,70729539982847188329472058),(309,1369121227842879528),(312,97318457409704),(313,9371909862031505948798),(318,140203907702974),(327,13209017231312444448806),(331,193520221020221),(333,71939609680754869964038323),(334,8043744286523381202967),(335,139650460467263),(337,75263565298804501731590297),(338,27649343524),(345,93700385060214146895167543),(346,8634040106774738681941),(355,65289927183393321821347976),(356,1720501513976012902),(364,130857454854290),(365,11585037197538614534191),(366,855784546460942375),(367,169328750338073),(379,136903896236219),(383,118477608298068373619736582),(384,72846562326908870193430696),(386,1724912746170376234),(387,21475319839),(388,122106156644342787438133278),(397,139650796044470),(398,136905372541081),(400,109411771653785653128945743),(401,56629412683817),(402,11364140210342474276924),(404,995399983804268701),(407,6896781920933711382189141232058372),(412,234974297003670316004045373371446145005264809475751940),(413,8486331036855090610325),(414,1765455589385273416),(416,15385530418411156529211),(418,25636626463),(420,72241878051680066446213288),(424,12027664488512367419458),(426,13691846853),(427,14228750533),(430,8855504637149964878036),(431,9187518998432201744456),(432,9372067495713031495752),(434,70126220951346671708127383),(436,573049962730044335259603216192678760857604),(437,1076469725167837367),(438,136902687924377),(440,9408879922918737649830),(443,117661570236615),(444,126457663258823),(445,126458200129735),(446,968378385838825619),(452,59380540596265),(453,23891632173),(455,136902688039081),(456,463920795237392457),(459,9187559539076259971225),(460,572007735915741239),(461,72846562344929316084162736),(464,1080973873007231061),(465,75264155603631956639121576),(466,113261375971486),(468,72544109439018734414512264),(469,1720503715952509055),(471,190229135458395),(472,145655974592827369775372087065332959723524),(475,8560329705974331408550),(476,9150512907099087233144),(480,119860459299015),(484,46734143463449),(486,9187518980837935972488),(489,13208440770560141221967),(490,195719647174733),(492,13624737989),(497,8892402627796492943536),(499,596759038582046463027678879880),(505,210015244394575),(507,8376949635118416141639944547467270),(508,945889565199456730109604069442),(510,117661771563207),(512,1121514518205628585),(515,1941669),(517,1044962122311262374),(524,1513254010252525640),(527,114912791199944),(528,131957100609722),(541,20669898772),(543,8634062631925674623125),(553,175942530482221),(555,8080646800015889784982),(558,8670825501388973662362),(585,27717001271),(587,53880633655332),(589,71032767728592055201939643),(592,767592344971099010696347295813),(599,186923084324941),(602,696349),(619,139652943790294),(621,139652943757487),(624,130307900022971),(628,139653412798585),(630,136904701550793),(639,27985272899),(640,8523817015),(643,2809954),(644,169332106354748),(650,15906726044),(653,1144046260976042136),(681,66527634685988),(684,14832853164),(690,8523364145387386757278),(695,113812272791734),(696,2924855),(697,1121523315305283753),(710,8892402629447102455981),(711,16175177884),(717,9371999958214516793416),(735,16174981308),(742,28253323284),(744,1121523864993865881),(747,1121523862779265176),(754,3539042),(757,140203504623791),(772,463924641648795689),(789,1582161660512826952449269436645382),(790,968391031162069145),(791,14499438098204019703812),(792,1769969080590188548),(793,14647012050793696116740),(795,14794586003383372529668),(796,14794631044877875544068),(797,15089787958356128956422),(799,892989),(800,140203504885967),(801,3514721),(802,3547457),(803,20670021673),(805,14832804012),(808,3350793),(809,23018995744),(810,118788325313782835046383620),(811,14610163604140780027908),(812,14794640053176776130566),(813,14942204997467551956996),(814,3473506),(815,14351918195407746891782),(817,14610172612439680614406),(818,3448930),(819,3506274),(820,5),(821,3514711),(822,70730278001255318868869272),(823,2285845),(824,1703910586891928834940339568640004),(825,8892402629447102578844),(827,3252503),(831,3449113),(832,1040453574143418569),(833,3547417),(834,3186971),(835,113261375897751),(836,8634031099580718612538),(838,3514715),(839,2523181),(841,3252519),(845,3449129),(846,3481897),(848,1053964920902049951),(849,1085496718383702214),(852,3285297),(855,3449141),(861,3449143),(864,3547447),(865,1612349146650828835),(866,3416379),(868,3547451),(869,69823657410009292986499225),(871,1387201054408089659),(876,572017629976821792),(877,3383643),(878,3416411),(879,2679109),(882,3252551),(886,3481929),(887,15121510078609214046209153087049875460),(891,8523628603),(894,132507057496213),(895,3449173),(897,53882244472857),(899,4058770141606545367113),(903,3416162),(916,881445952768732451262758518790),(918,19865600017),(919,441399497625919529),(920,3449189),(924,20670750780),(926,9187518984687434784937),(927,53882244472900),(928,562164749229097570219611947317471586861060),(929,3416427),(931,3481963),(934,32947139636540034250833924),(936,572015983460802601),(938,15772123292),(940,170428262178854),(942,12215009334),(948,130307900276923),(949,9187514495925509226520),(953,12618716960788445118551),(954,102265856147493),(957,1121523314298650777),(960,572013784102199369),(963,7010587004609718722710),(965,6174711837),(967,990912328840634522),(969,1245189),(970,9187564017384837398582),(973,983045),(974,69826371141694),(976,16175038651),(978,4686017980310621388806),(980,72846562322410219241021593),(984,990912328639176863),(986,12550823990),(988,6247190151800804193506147891724292),(990,136905372393641),(992,59380205051945),(994,175933739221017),(997,20669898793),(999,136903493492905),(1001,991335),(1005,195720318378052),(1007,486445390779555913),(1009,1022439721631121555),(1011,210019204644991),(1012,2883601),(1015,136902688039065),(1017,193520154091600),(1019,8855401042261289664572),(1021,12988021080252375171104),(1025,71939794188730202729169068),(1026,76775423576628532104642652),(1035,14429659287),(1038,8458611583518269317304675373039620),(1040,139654083371063),(1042,77076621914775524683792534),(1046,7932955736241568293017),(1047,1612347497383321641),(1127,968391031027605652),(1128,69823841800875090709463190),(1129,7969961829224420925593),(1130,991330),(1131,14462598659850004201478),(1132,1582191371073917402547305542893572),(1133,140203505017047),(1134,9187519002281500098761),(1136,441399497625927721),(1137,7248560196),(1138,441403346722037796),(1139,3383607),(1140,3088695),(1142,1085498367852232874),(1144,14351864145614343290884),(1146,14499483139698522718212),(1147,13691756731),(1148,124258908332215),(1149,196269738483785),(1151,53881774571545),(1152,129208120131762),(1153,56628808704041),(1155,2810197),(1156,1396172513494884393),(1158,3481957),(1159,140202162446495),(1160,999920078253678739),(1163,3481959),(1165,2089303614319446410256819423412228),(1166,8120664084),(1167,8597038522895112151190),(1168,140203907596495),(1169,13758865594),(1170,1679563),(1171,131404995747998),(1172,1121518367436087446),(1173,195720318345252),(1174,1603335349118509092),(1176,115465181492113176435327067),(1177,136904701567177),(1179,1085494517682479270),(1180,968391031363518614),(1181,188023401275471),(1183,3137879),(1184,572017631654625342),(1185,1040449725718405270),(1186,2523141),(1188,3383611),(1189,120960977461407),(1190,195719982514212),(1192,66527702114372),(1193,1080980471284957276),(1194,3383679),(1196,56631426211913),(1197,233653469216809),(1198,3416405),(1199,50583239622681),(1200,46734143463444),(1201,25703448601),(1202,2924885),(1203,1751954682080706564),(1204,3514709),(1205,1121515617717026965),(1206,12544930000986281328732),(1207,3137657),(1208,3407993),(1209,14295916630),(1210,66526628192324),(1211,3547445),(1212,121510330605755),(1214,441403346722037801),(1215,1544782505105088537),(1216,968391031161823382),(1217,1080990366889853096),(1218,22817710085),(1219,1121523864994226360),(1221,140203907670206),(1222,16174981307),(1223,1058466323385409690),(1224,6577160212),(1225,2531426),(1226,8523817019),(1227,227057674674255),(1228,25301082174),(1229,8523817022),(1230,8523309097),(1232,204805),(1233,3219739),(1234,25636626487),(1235,170432825581606),(1236,140203236245679),(1237,2531431),(1238,1144036913717887150),(1239,132505849520285),(1241,93699573259368513571446868),(1242,8117540287063797637321),(1243,136905372639433),(1244,66526292525078),(1245,3514649),(1247,3416421),(1248,8486403086201045958741),(1249,3416373),(1250,2302073),(1251,1720568580225490976),(1253,136905372786904),(1254,8120926233),(1255,69825162887200),(1256,1720563082667417631),(1258,23690469486),(1259,8781695141208057897161),(1260,140203236507855),(1261,140203236450511),(1262,8892375593004656287920),(1263,1148521271623344282),(1264,27716673606),(1265,196819494158374),(1266,196819964190790),(1267,140203705950383),(1269,210015244574799),(1270,66527366266918),(1272,1121513418693992617),(1273,140203907276975),(1274,1121518367436087494),(1276,1603418372716699653),(1277,71939794188723605458084010),(1279,93699647181460495489728571),(1280,3383639),(1281,3449175),(1282,69825901289551),(1283,69824827408446),(1285,16175161564),(1287,441403346721996836),(1289,124259243802771),(1291,69292946706200224112004937696271679492),(1292,64684910803670763907489851),(1293,3416171),(1296,8892375605650315206863),(1298,66526561083412),(1299,8523224525002509721750),(1300,9408924972659309617328),(1303,9408924949568222904471),(1305,8892375605649106927791),(1306,14832795845),(1307,14631420107),(1308,70126220762173494508462216),(1309,1117025214779031651),(1310,117572721930475793989894150),(1311,93699573259368511960678462),(1312,169881795051556),(1313,196269000269892),(1314,140203907539151),(1315,72846488539936973401940144),(1316,169330495422489),(1318,188023401275465),(1320,846779546229620799),(1321,15705358457),(1322,186923151433753),(1323,172627486793754),(1325,571995401465880107155968999574),(1326,14315015698961427202052),(1327,153937332346902),(1328,20670013476),(1329,8191322758108935610527),(1330,9408879931715770310831),(1332,175926021677081),(1333,1040449724778659998),(1335,1085498917339250839),(1337,210015244607591),(1338,1144027566728003710),(1339,170430141227039),(1340,59380809244745),(1341,1085497266528575663),(1343,14429905047),(1344,1040449725718405303),(1345,153933574250518),(1346,175925887369241),(1348,824256599484973119),(1349,572017629976780838),(1350,103916332523676),(1351,136905372786872),(1352,8892402627248079315142),(1353,195720251088973),(1354,13208332681418425950249),(1355,8633932013241554550938),(1356,170428262178838),(1358,210022828523647),(1359,8523364140439584522415),(1361,25301958886),(1362,6107602969),(1363,1933373),(1364,20671078436),(1366,140203907334319),(1368,66527702040612),(1369,175926021685273),(1371,1540205),(1372,25636626491),(1373,1387235141550932070),(1374,1148544913472413879),(1375,25637150847),(1376,15839494205),(1378,69823399110542519071654035),(1379,136903694672025),(1380,3383394),(1381,1544791303614152742),(1383,2924642),(1384,7248560164),(1385,53881908682777),(1388,186923151433801),(1389,105015575642279),(1393,484583194241461855984582593814504256094212),(1394,3449191),(1396,8120885270),(1397,188022327271449),(1400,1080990367828598855),(1401,3088727),(1402,9150639029325103300719),(1403,140203907670238),(1404,6174711833),(1407,50583373799449),(1408,195719982514217),(1409,169328817545236),(1410,1747441190875791432),(1411,136903627710633),(1412,463921344993206345),(1413,93700901641122298884218921),(1414,140203505017054),(1415,65591974179868388673921171),(1423,819738699293483032),(1426,1062978719843868847),(1427,527423211493718783650184741012),(1429,1144030866068275284),(1430,15705358435),(1432,195720318345257),(1433,196819964190758),(1434,59380205264969),(1436,495452590436966470),(1437,495452590436966473),(1439,2892085),(1440,109964384772282),(1441,69824827285529),(1442,1878095057018912827),(1443,136905372278937),(1446,12618536819004387033146),(1447,1720503712730833002),(1448,1121517267924459668),(1449,94909827262544455701856282),(1451,131957302050973),(1453,140203907309743),(1454,53881774506009),(1455,14757638469841804517394),(1457,8523251547150365376681),(1459,9371900862527893078142),(1461,7896161310237211942935),(1463,7969961829224420679827),(1464,170427993694255),(1465,628943061087708306566259474584),(1466,233653133688870),(1467,11806817010670994260027),(1468,172627285237786),(1471,7969853728537095381128),(1473,8154316667875466035357),(1474,1062978720179642575),(1475,1085497268139319472),(1476,1085495068512084144),(1478,1044962122311360723),(1479,128656686538949),(1481,66524614713369),(1482,8560293671679284551816),(1483,20670013481),(1484,945860937390481556),(1485,414379000178597913),(1486,1143997876692287573),(1488,8120655892),(1490,3416167),(1491,1080995317913796767),(1492,126458065084500),(1493,15906439365),(1494,22817710157),(1496,1144030863786229852),(1497,136903493345433),(1499,139650460352638),(1500,14315051718962084749330),(1501,6912696361),(1503,3137634),(1504,69825565515831),(1505,27918327867),(1506,1121514518205505689),(1507,136904768413849),(1508,1270046982970499095),(1509,1720491618102927444),(1511,8892393620597372190888),(1512,206724830806106),(1513,27649335337),(1514,186923084324937),(1515,1022421581367271574),(1516,7221379650771506302764221588439046),(1517,8523702375),(1519,1017932277471658171),(1520,69823149604889),(1521,186923084324889),(1522,995415378645057725),(1523,126456320434234),(1524,69786640224344146634757949970062557188),(1525,193519751372873),(1526,193520154026057),(1527,960747859315217389068165971972),(1528,8117535783464170193049),(1529,1085498367918350385),(1530,23624032348),(1532,8191327264458147291289),(1533,999917329071923353),(1534,1022421581300023446),(1535,3383399),(1536,20670226461),(1537,70729207950471510334210202),(1538,136904768676053),(1539,69822948122649),(1540,3088491),(1541,991339),(1542,59380809031721),(1543,50583239426073),(1544,20871340073),(1545,14499559723433250127876),(1546,1080992568865448047),(1547,128657827389637),(1549,13135167278297752698916),(1550,28253323305),(1551,8560329705973794463902),(1552,195720318058537),(1553,23623016477),(1554,1071985917353828522),(1555,136904701452441),(1556,128657222557782),(1557,1044962122311393487),(1558,1053946778959995034),(1559,1720568580225597519),(1560,66526628192275),(1562,136355146301539),(1565,8523364151435908554902),(1566,8523364151435908800665),(1567,139650259116158),(1568,1053944575909773375),(1569,136903627563161),(1571,50583239622676),(1572,1477227411921223688),(1573,117268608628417157407047684),(1574,188023938146383),(1576,186923151433747),(1577,1724175665335251888982071854546948),(1579,7822239225952076259382),(1580,188022327042067),(1582,1121517267924459541),(1583,193519348686880),(1585,188022326992915),(1586,25234964487),(1587,1062970471761879226),(1589,1071986469458690091),(1591,8120508436),(1592,69824693100569),(1593,484583194241461855984767061255241351610372),(1595,122608030015637),(1596,10403119253),(1597,1071986469458690123),(1598,162730472685576),(1599,19864559623),(1600,8781690634857772146863),(1601,23622950944),(1602,1720503712999268458),(1603,190221618995229),(1604,1144036915529965726),(1605,175930383753241),(1606,7379535382585918791752),(1607,8523309081),(1608,124259512279187),(1609,186923151433757),(1610,22817710109),(1612,8117553796212875280533),(1613,23623073809),(1614,120411020501140),(1615,8117535783464169840788),(1616,990910129817329860),(1617,23622557717),(1618,188022327418947),(1621,8117540287063797620936),(1622,972895731106496695),(1623,15838453821),(1625,27985272935),(1626,22951944199),(1627,481931894272262185),(1630,1544752266052026376),(1632,85772108750997),(1633,126458804109511),(1635,131407344656581),(1636,8892389116999288766630),(1637,990910129817362633),(1638,169328817414163),(1640,170427993677846),(1641,1237141),(1642,3416099),(1643,3448867),(1645,28253323300),(1646,117579473290159396143366150),(1647,131953609662523),(1649,2547810),(1650,12618608891993601409108),(1652,53880029634582),(1653,12618608891992795955254),(1655,12618626906388083589175),(1657,22884876320),(1658,14966595740),(1659,14094456499881630875806),(1661,1035930177400258623),(1662,1269911),(1663,1053944578661408874),(1666,131953878958207),(1668,140203505017022),(1669,75264155644162703145492659),(1670,136903694557337),(1671,136903627448473),(1672,1720503715952541823),(1674,102266796236921),(1676,900822188578897983),(1677,1396172513293557801),(1678,21475344413),(1681,1035927976698961979),(1682,12544740833309257072694),(1684,1387235140342431803),(1685,113811936993429),(1686,8121049191),(1687,14094319715),(1690,188022327271455),(1691,8486340043503917629498),(1692,1144050657008746559),(1693,27985240099),(1694,70730646904592900950057044),(1695,6912925769),(1696,945890769034245238156711133275),(1698,120410819035284),(1699,1035927978377003071),(1702,9371765736944066945092),(1703,69823805015482680128946344),(1708,1085497267535339696),(1710,188022327468105),(1712,116559507521573),(1716,2547815),(1719,10293625490892744949764),(1720,1603410121479520324),(1723,10331131546663133855766),(1724,93700237423229859704143944),(1728,886435798775245876927977603158),(1730,3136257261247286870022),(1732,4685954936513780965446),(1735,1117005968963780728),(1739,12282175639),(1743,9371999948312939389012),(1746,1144030867007455301),(1752,579425459516212020876564676670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9402a84f30299 0x303a0a6c00b0062 0x2a243ae41898952 0x33dc4d286190f6a) (w 0x184c0058687074a 0x2e0b7876512aa 0x1c3c0a684f10105 0x346c785f10ece)) (q (w 0x363a005c00b14ea 0x3502041c00d0fa6 0xea20a6c9550db6 0xdcc2a18681172a) (w 0x2d0c435416f88d6 0x69e42088c1114e 0x12a427381931089 0x210c57f886c8483))) (q (q (w 0x189420686268487 0x2e5c42a42918ade 0x9fc3678d60857f 0x2b2435582f185ae) (w 0xe7618b800a863f 0x2244422836d10b5 0x89e2a28226873f 0xe9630a824d0c31)) (q (w 0x94013828d0fa9 0x13542698082851b 0xb1c0bb81968107 0xee01d8bf901ce) (w 0x6413f81470ce1 0x24c2001c1ab0006 0x1d944aa87670dba 0x14dc0db8a8a82ef)))) (q (q (q (w 0x25c0ad41978b32 0xdcc0e8800a812f 0x19ca0adc4d309aa 0xf2444b41d18a06) (w 0xb1e41e88531112 0x13c40d38227005d 0x1dfc5018665169a 0x3322017c6130fce)) (q (w 0x14545c241a78a06 0x1324214849d02a6 0x2a113c98f077e 0x1dca1d4c5b70b6a) (w 0xeb6457896d120e 0xeee0ea8541034d 0x14cc04c89af0781 0x15dc1eb805d034e))) (q (q (w 0x9bc2ec85030af2 0x16242d585410bb6 0x111c21184828133 0x1ac00541a78892) (w 0x298a036c06900da 0xdcc24243c18306 0x1b21e5c46708c6 0xf0403243d7885a)) (q (w 0x2a032c0310a76 0xd9423043c19a9e 0x24ac44d436588ca 0x217c68d888487d3) (w 0x1b21f5c8c110e6 0x2ec03643fb9222 0x100e26a800a8177 0x10b64ed86271352))))) (q (q (q (q (w 0x10b418983110015 0x2be441f442d93b6 0x1bfc52a88448863 0x2ec417c86190efe) (w 0xabc44f84a7085a 0x190c120443d8436 0x2ec421889a50f06 0x60c040424185ee)) (q (w 0x2c3408285031a12 0xe9a040c5450b7a 0x10241ff81f1146a 0xc44005837113b2) (w 0x5f461641f18626 0x189431385c70396 0x11fc120808103e2 0x86c2ff82af087a))) (q (q (w 0x20644f84a70a8a 0x7c64df895d17b1 0x9062c08aa70069 0x227c2538af91089) (w 0x22ac52688bc86e3 0xd3421986fb1402 0x7c412084348863 0x10c444841f192ba)) (q (w 0x2041b8836d1a1e 0x22aa040c89f094e 0x227c25388911612 0x2be441a4241917a) (w 0x10f61b6838f0863 0x86c2ff82af08fd 0x129c21e82410a8a 0x10e2040c081113e)))) (q (q (q (w 0x2114059819319e6 0xdc2120c361069a 0x362040c0811a1e 0xa2c62884531ade) (w 0x1fa42738193031a 0x19143c98c2317d6 0x1bfc35786bb0c86 0x26943bf87830f0a)) (q (w 0x10c41b08bb105f2 0x343c583844b0f7a 0x258c4d2437181fe 0xdc4432883b1146) (w 0xdc63de8d0f01fe 0x197c09383ef0915 0x2a401c86490d0a 0x29dc66884e506fe))) (q (q (w 0x11fc00481011506 0x1b7434186c10e4e 0x1c243888a030bfe 0x20ec5b58aeb0326) (w 0x2d1c44b88130fc2 0x77c15c889910ca 0x2041b8854b0f7a 0x202004c2f7094e)) (q (w 0xd3440e4039968e 0x1df41a380d31406 0x26941cc825d0efe 0x176420e88f68153) (w 0xfbe2c485ad0c1a 0x49c13f809d0d15 0x10d464a848d1b0a 0x25a4346834f0d56)))))) (q (q (q (q (q (w 0x13cc333873f1592 0x25a43358c511a6a 0xfbc42184f30cce 0x2a41d685ff08fe) (w 0x1e6c41f88010f9a 0x129c15c85ef1736 0x2be441e409d85ee 0x10c4253809d075b)) (q (w 0xdc42a587bd0072 0x2600484a70102 0xe6539893f1499 0x1eec45a80a91195) (w 0x27613c8a128103 0x22e2054c2eb139d 0x1dec5d884a9023a 0x12a45ce411d885e))) (q (q (w 0x474043836d1172 0x4762178137085e 0x47608e87cf1145 0x1e8209bc4a91171) (w 0x11721f7c8f70986 0x10ac036441d8616 0x10c65df89a48857 0x242221ccce30511)) (q (w 0x25a21ecb310ae2 0x6ec62940978a9a 0x21c09b41bb8cae 0x10bc50785f7119a) (w 0x4de288890d0eda 0x11262d785b10015 0x76c1ca84070bb9 0x24dc005826d0402)))) (q (q (q (w 0x76e0ea85410a72 0xfc1f381b503fd 0x3ac06f81db07fa 0x5fc537802d0a72) (w 0x7542a08b63144e 0x17741ba841e81bf 0x101c0fa805b148e 0x7f20bfc541036a)) (q (w 0xea429c817f0f8a 0xfc17581d50a82 0x23342fb87710c8a 0x37c15488490556) (w 0xd04442417f987e 0x17dc3b3817f061a 0x30fc06f82ab119a 0xb5c4c8417f8bce))) (q (q (w 0x2e6418680a7110a 0xc2c5c9888483b7 0x5fc49b81db0016 0x231c27981d50bce) (w 0x233415488490776 0xbac61f80df0556 0x4a40bd88a282ff 0x4a616b8ac90d56)) (q (w 0xb5c56486ab0649 0x307c1b588850252 0x5fc29b85350816 0x231c27981d50a82) (w 0x30fc06f82a90776 0x12602486668253 0x3ac45780c51371 0x29bc29c8359119a))))) (q (q (q (q (w 0x37c155802d01d2 0x150461f8129054e 0x60400540df83aa 0xff44ee40eb8812) (w 0x9e4036412986ee 0x5fe2a285d082f7 0x18320edc40d0395 0x72a0fac60b17ca)) (q (w 0x243c00541ff8306 0x1832100c6410bd6 0x14ca0d1c60f0346 0xe9431543258692) (w 0x237420683648683 0xd26237854306e6 0xf845e7800905d1 0xd960af805b0986))) (q (q (w 0x16dc03487e3018d 0x740e686a30752 0x11d44b5839303ea 0x178c2ed8b870452) (w 0xd9402e88f70466 0x18340af85e70bfe 0xa2412b40698c16 0x1dfc3c286bb0c8a)) (q (w 0x76414f811d0c3e 0x31e0db801d1922 0x17b20ecc29304f5 0x14dc06381d9171a) (w 0x7d400e81cd0b6e 0x8a423d84750726 0x8cc2f185db0b32 0x17fc1b2805d11ee)))) (q (q (q (w 0x182c306815f0c02 0x191c425406980d2 0x44e089847e818f 0x4a41db825f0a65) (w 0x2c3c03641cd8bd2 0x4a609483250bce 0x7663ce89411851 0x11cc61381cd0251)) (q (w 0x20e2094c5ff0c02 0x6c4607884314f2 0x20cc2798702839b 0xac20e6c1cd10b2) (w 0x1a42c781530252 0x2b6443b41298c02 0x1cdc4b4897705e2 0x8a60d8850f0e6a))) (q (q (w 0x73627981cd1139 0x214212bc35f110d 0x97e426883318e2 0x2d9c12f81cd0451) (w 0xb320e6c46f04ae 0x732114c2751806 0x1624253858101fe 0x17820e6c5950c96)) (q (w 0x74c45740218042 0xd5c1d141d383b2 0x174c0e9835903b3 0xbac14a80210b32) (w 0x74e2e981d88043 0x179c16c82990149 0x342c0e98a910a72 0x614074802c83a7))))))) (q (q (q (q (q (q (w 0x74c1c985e10752 0x8623f84d70042 0x28a400581830c49 0xb64f985b315ee) (w 0x164c0e6847f0042 0x5740ac864b0ab2 0x4a41148bc70bfe 0x7c2c781530c02)) (q (w 0x8603485890b2a 0x2cc2074caf91081 0x3a444d4129959e 0x20cc57c885081d3) (w 0x16045e380e90252 0x2cb42ca864b094e 0xac2074c0690b12 0x4a62ff860108f6))) (q (q (w 0x1e7439f834d0b35 0x7a44354159965a 0x73417c8158839b 0x175c23988051a7a) (w 0x192c25380e90252 0x162401085ff0b2a 0x874194412980d2 0x2ab4176868902b3)) (q (w 0x2aea0e6c64b05d6 0x25dc15a8d79149a 0x1c3c2f286b90e12 0x2e2449041d3965a) (w 0x60c0ac81d283b3 0x1cfc35c84a082b3 0x56431383130e1e 0x21420accb2d094e)))) (q (q (q (w 0x7340ac889b087a 0x218a0acc0ff0c96 0x56443588650fbe 0xab41f185bb0016) (w 0x129c2c7858108fe 0x1a42ca864b0b12 0x3fc01085ff0c02 0x1aaa0acc12903b2)) (q (w 0x22ec43e8abb0e82 0x1ecc40f87ed1162 0x25945f141cd965a 0x213443d88371662) (w 0xc7c43b81d3863e 0xc5c3128599039a 0x129c2c082b113be 0x163c0a98559003e))) (q (q (w 0x16543258589165a 0x2c0e58144839b 0x56418e81cd028b 0x8409480ff03b2) (w 0x188a010c60100d2 0x832094c6250306 0x1584012829d1936 0x34945a68cef1532)) (q (w 0x1d1c38b89690f26 0x199c35c87090e4a 0x566387865d0cca 0x4a42cc85b3165a) (w 0x160407f81d9028a 0x18041558b47094e 0x156432580210012 0x73603485890b2a))))) (q (q (q (q (w 0xdc4017c02f04e5 0x2d1c00482ab039a 0x156425386010042 0x8603485950c96) (w 0x94c0748ac500d5 0x9c4158807300de 0x180401080690b2a 0x129c1b885ff08e6)) (q (w 0x1ae03485950c96 0x225c41e8c290e05 0x29458780c50092 0x179c2f482d906b2) (w 0x94412a853909de 0x129c54789cb04e2 0x17542c7815d02a6 0x1654035864b0042))) (q (q (w 0x213a024c0690b12 0x1daa074c83308f6 0x1cfc1a680e91662 0x25a432e890d14aa) (w 0x35841f440e98cce 0x2cb432e890d01d2 0x160402484a70bfe 0x1a42c485950c96)) (q (w 0x1ef45a3802e8093 0x156403580490012 0xbe03485950c96 0x9c400487bd0521) (w 0x188c09482530396 0x175401780ff0c4a 0x1a42ca864b0042 0xbe02c88768043)))) (q (q (q (w 0x12a4434829d0515 0x1262f286c102b2 0x27fc0248a49163d 0x17944bb86c1005e) (w 0x4a42cc85b3165a 0x3fc00e8291028a 0x7f40d2827e8093 0x179421c8977036e)) (q (w 0x1ae5d5844680b3 0x21ac433895910c5 0x21f469f887481d3 0xbb402c415390f2) (w 0xfc59680e902a6 0x4a44db85d50b66 0x3fc14881450092 0x183c16a85890b02))) (q (q (w 0x843d087bd00d2 0x109c0364049968e 0x183c37e806b00b3 0xcba035c0690042) (w 0x8ec59a8839101e 0x1a0c4bb89690f26 0x21820acc5e50cce 0x292444e415d98ae)) (q (w 0x14da0e6c4f31086 0x3140db818508b2 0x1aac473828b0512 0x28840b8800b039a) (w 0x5740ac84ef165a 0xb542c0806b08fe 0x2d1c0ef815702a2 0xa7c18d85890bfe)))))) (q (q (q (q (q (w 0x183c3d087bd0092 0x1ae034858f0042 0x56647382b31591 0x1aac01781cd1781) (w 0x11d408e815d02b2 0x17fc16a806b08de 0x12414f8589168e 0x8430787a10f7a)) (q (w 0x10141e1402f80d2 0x1b2024c4a3093e 0xd0c377406b814a 0x2ddc15f87d10696) (w 0x6cc0d88d71057a 0x1cc466d87750356 0x1e4c34d872d0d5e 0x1df43c286c50c8a))) (q (q (w 0xc02052c6190efe 0x27cc2d98af71856 0x13bc59684f3118e 0x6c4520827e823b) (w 0x215a0acc60f05aa 0xc042cc85b31676 0x214c4f9827103b2 0x4740ac885f109e)) (q (w 0x11ac2ca85890b02 0x17fc23c82b108ea 0xbc010860100d2 0x566179887a823b) (w 0x2a145f68a3d1895 0x1b4c393877f0c2a 0x1e7c4268837183a 0xbcc17e880b0fb2)))) (q (q (q (w 0x2940ac8c411a32 0x85423a8479023a 0x1e8409d85890b02 0x163c010860f05aa) (w 0x2962ff802f00d2 0xbcc43b8aa5106d 0x5642148048823b 0xa7c5e3847f023a)) (q (w 0x5443d085930b12 0x1a42c780210c1e 0x12630980a50bfe 0x476052847f0bfd) (w 0x1c3c3be8b351795 0x5762798cfe82b3 0x2b2443a8bd3109d 0x474156815d02b2))) (q (q (w 0x162405287a10b02 0x1804010802f00d2 0x5666468886823b 0x191455986cf106d) (w 0xd346b8873712ee 0x2274606887682e3 0x11cc0ac825f02e2 0x16242c08049023a)) (q (w 0x8430782d50f42 0x2942ff802f00d2 0x11fc07f8b668093 0x35e43838a3e823b) (w 0x1ae41768abb1b02 0x3a434486ab122e 0x2cb4564865d0e1e 0x51409485990b66))))) (q (q (q (q (w 0x303442f40e98522 0xab407488c7110a 0x1604024811d08e6 0x1a401087a10b12) (w 0x2942ff8601005e 0x2214279831e8093 0x62444d40e9918e 0xe240d888b11082)) (q (w 0x21545f18850823b 0x1acc4b4811d1066 0x74c43e411d85e2 0xb4596811d10ee) (w 0x3a400e89f304e2 0x1e842ca85890b02 0x12423d82b1014a 0x8430080690bfe))) (q (q (w 0x264c142402d805e 0x21dc3ba88370166 0xb40ae861300be 0x17fc052804908f6) (w 0x1e8430782d5005e 0x8603485890042 0x21ca016c4a90731 0x2102017c84b133a)) (q (w 0x36c410380fd1776 0x218a024c15305da 0x1243ca88671676 0x16642d68b2d0562) (w 0x2dcc14881450252 0x152429e854b131a 0x842a4847f0042 0x842a582b10c06)))) (q (q (q (w 0x14f410a80868093 0x2eec44d40698042 0x2232052c87710a2 0x3a643a884f1776) (w 0x21e44298bbb114d 0x217c5dd88c0823b 0xb44584159910a 0x47469b802f1a7e)) (q (w 0x3a40ac80a5069a 0x152c29e80690a92 0x16b463541718042 0x13bc59685810576) (w 0x1aac470804d1292 0x215c55d8d2305ae 0x34fc50c404d869a 0x294074804d09e2))) (q (q (w 0x15242a5817102a6 0x7d2026c0210a7a 0x1f2c2c0814f078a 0x14f42a588571842) (w 0x844fc834d00d2 0x29341918852829f 0x6846758079029e 0x280448686ed12ee)) (q (w 0x10cc37d87010e0a 0x152429e854b069a 0x1343d084a70042 0x2b434c81ba829f) (w 0x1f2c600828303e2 0x1d320a9c34f0362 0x264c0a94171992a 0x218c446832309e2)))))))) (q (q (q (q (q (q (q (w 0x1f743d1884f101e 0x3dc29e854b029e 0x129c01085490092 0x1c32024c04d0f42) (w 0x33940e0836316ea 0x221c428889b10ca 0x15242a58049112e 0xeba024c0210a7a)) (q (w 0x282c2c4857d094e 0xaec2778b2d040a 0x1aac4a486db1592 0x22c455d8d2305ae) (w 0x1a42a58d3f10fa 0x1244c680210a7a 0x214c48188a6809b 0x152c026887910ce))) (q (q (w 0x1244c680210a7a 0x22346b48d78809b 0x152c024898d009a 0x12601085490a7a) (w 0x16044e18aa90c19 0xbe44d3843d0d72 0x223444a81b10382 0x2532026c84f10c6)) (q (w 0x2a540d88c7d0706 0x1ae44df84f10382 0x53e35e89170d3a 0x152c0a789a510bd) (w 0x1aec3bf80ff0042 0x31c31f8b30829f 0x3fc026814f1096 0x152c29e85490092)))) (q (q (q (w 0x1ae44e189bf0042 0x53e1a6802c818f 0xfac4c68da51a99 0x12407f85490862) (w 0x6ee010854b0a7a 0x263425388e51365 0x212c0d884f10f42 0x21820e6c0210a96)) (q (w 0x6ec43981cd005e 0x152c29e8549009a 0x3fc06384f10042 0x53c44d402f8092) (w 0x14f403488b1131a 0x267443e40c78042 0x215c46080c7029f 0x3fc026802f10d6))) (q (q (w 0x152c29e85490092 0x293442b402f8042 0x78a024c84f10a6 0x16fa063c101019a) (w 0x2bc3a641bb9682 0x40c3e58a730696 0x1abc4aa8b310a22 0x1c9c39187310cfe)) (q (w 0x2cac3d084a709ce 0x1e9c0d880330326 0x34fc4e041cd9026 0x34fc0a7885683a7) (w 0x8429e854b023a 0x31640b48340829f 0x28044aa8d5d089e 0x10cc37d86db091a))))) (q (q (q (q (w 0x2c0445341d9869a 0x76407b89c083d3 0x12403c81e91612 0x280448686ed0342) (w 0xd3421986fb0e02 0x152c0a787a1094e 0x14f401782870a92 0x23ec4a640498042)) (q (w 0x2154458834d0362 0x13c409b4079914a 0x217c4608da50362 0x14f42a580790092) (w 0x10bc03480210a92 0x25a42538ad88093 0x253441b87350f42 0xd341e481b11776))) (q (q (w 0x1e601780491886 0x13c403c88ff1065 0xbc0248c43069a 0x210203cc0210a96) (w 0x152c03c88570792 0x12462180210a7a 0x270c32a4049805e 0x9a400881ed0d32)) (q (w 0x1bd437c88f50ca2 0x1bfc5018a168023 0x10643f987270e4a 0x12d41a3834f0022) (w 0x6c44448a0f140a 0x1e8c254804d1886 0x13c4407854b109e 0x222c44a853d111a)))) (q (q (q (w 0x842a480690092 0x1524024836101ee 0x152c07440118042 0x126010853d0a92) (w 0x213c41c81b10311 0x1524034888b0a96 0x604517404d8042 0xab413a830f0542)) (q (w 0x3a403cc02f00ae 0x152429e854b009a 0x21f2026c0110042 0x4de69f88570e5e) (w 0x16b42bb83db03e9 0x13bc5968a0b0b12 0x53e03480210a7a 0x7d209bc1370239))) (q (q (w 0x4da0c0c60d1246 0x8429e854b029e 0x13400880ff085e 0xb1a03cc01100f2) (w 0x152429e854b03a6 0x13407f842f0042 0x2932008c01100f2 0x2ce2026c3631596)) (q (w 0x4a42cc85ad165a 0x34fc08e407986c6 0x842a5853d0092 0x18c413381ce826f) (w 0x24463e804b09ee 0x25dc16b869d0bca 0x34a401981b10d62 0x1ecc3f688571082)))))) (q (q (q (q (q (w 0x14f42a5811d026e 0xbc5d982870042 0x2eec45840918092 0x14f42a5809110aa) (w 0x152c05280690042 0x24600880210a7a 0x16240258bf30719 0x21fc2cc86970dd2)) (q (w 0xd8c6c48b3b13c2 0x3334063404b8066 0x26fc4e186830212 0x293402687090e22) (w 0x51416a83ed0326 0x12c0ac80790b7e 0x2ecc41b80330eea 0x21f443b887909e2))) (q (q (w 0x244405879f109a 0x8429e854b0092 0x367a024c02f0022 0x9c412789f30af6) (w 0x16c49283e10bbe 0x16644df8c1b03ea 0x13c41b18b390e12 0x226c44b8a4d0362)) (q (w 0x1e844c6888710a2 0x152429e854b0092 0xbc00880690042 0x20ec27881cc8093) (w 0x2634428889b1146 0x44010853d0a96 0xbc0248c4301fe 0x11ac0dd80928097)))) (q (q (q (w 0x152429e854b014a 0x12462180110042 0x3a2017c04b005e 0x152c0178887131a) (w 0x4401085490a7a 0x60c0dc81ca8023 0x862818d09161a 0x602017c3b30761)) (q (w 0x902024c42106ba 0xa3c484404b8952 0x13e435c873b1196 0x230c65981c10ea2) (w 0x4e2026c01110b6 0x27c16982e70136 0x2e9c2e5882504b6 0xc3c02b8625081a))) (q (q (w 0xc4c005405b84ea 0x189c4ec810f00d3 0x246157821a80f3 0x136c26f87b1152d) (w 0x4d413c89110f1e 0x24e25d8425003a 0x26e25d84250cd9 0x1b204fc0b900d9)) (q (w 0x1c04d846b0126 0x11d45d58c66800f 0x12ec003843f193a 0x26e3c783c28127) (w 0x109464c8c791246 0x11e40038d450976 0x26a052c093022a 0xf7408a847918f2))))) (q (q (q (q (w 0x351464c80a50c22 0x12ec21280070126 0x24e1558572800f 0x26e465825d10dd) (w 0x220455c84f3177d 0x7409988c31196 0x6d2003c011000e 0x2961e68a390462)) (q (w 0x15141558401007e 0x31e1a489d68173 0x10a423980e508ad 0x11e4157857281cb) (w 0x151415580a481d3 0x3fe1d48538814b 0x22aa084c19109d5 0x456465810f9686))) (q (q (w 0x146c17b8aa51169 0x21bc08a80bf113e 0x45615782ab108a 0xbdc45a84010095) (w 0x12e08a889f0a36 0x1c11381050015 0x22f2072c08701ca 0x19c37d817f17fe)) (q (w 0x227c07288b50952 0x31a025c04b178a 0x2532033c10b0856 0x60c60f40c7867e) (w 0x249c13b806481cb 0xdd45fc81830546 0xc2032c47311a6 0x17a4151410586fa)))) (q (q (q (w 0xdd4082818300ca 0xab42398bf911a6 0xb445a40658856 0xb6211889f0852) (w 0x150c1b9819713ad 0x22441a6802c820b 0x179c4658821020a 0x230a016c423113e)) (q (w 0x12a446d8a0f09e6 0xb44998891069a 0x10a445a886f0362 0x5fc42d8423113e) (w 0x129c62e402d80ca 0x1194062809a820b 0x232c5ef8d048137 0x4561578473005a))) (q (q (w 0x1bc0be8183152d 0xdd40038d0509ba 0x1b4070846308ca 0xabc08a85e90a06) (w 0x386465802d08e6 0x456036852716dd 0x45404e80310135 0x1940bf86051a0a)) (q (w 0x38423988cb005a 0x26e40b8c3a8063 0x79204ec4730bfd 0x238419f889f0472) (w 0xb5c0d884f3092e 0x236c2f688811186 0x26c0188891085a 0x216c239802d022a))))))) (q (q (q (q (q (q (w 0xf02016c09d0a8a 0x2c3401081290622 0xc628185bd1a12 0x13cc070c1b115a1) (w 0x216c01888c3022b 0x1c0208ec02d0122 0x227c0fd834d12b6 0x22d408e8bb3158e)) (q (w 0x244448885b003a 0x14b4312411d984e 0x7d44918043061e 0x741568bb3178e) (w 0x2b2415240438c1a 0xc446184f30362 0x160430682d50086 0xb4048885b023a))) (q (q (w 0x5a419c8b5e8063 0x1b142278637057a 0xd6c5018cd70cca 0x281c3bf877d1122) (w 0xb5c1798ab906da 0x22d409988811a0a 0x5240568bad0952 0x1fd43dd8433086e)) (q (w 0xc446580f7104e 0x10e01688ab085e 0x4cc45a84a90101 0xdb41568d0510de) (w 0x232c01688ab0ef6 0x2244040c42f0062 0x1aaa021c043069a 0x6c413f811d8926)))) (q (q (q (w 0x23c45dc8282826f 0x13d427b80d30d5e 0x269407a825d0efe 0x1eec410813705c6) (w 0x232c45580f70fea 0x227c074885b0362 0x65209bc02d0062 0x46c08c8b7f017a)) (q (w 0x1dec0208d970542 0x4dc43782ad04ea 0x11e40748d050083 0xc44658043113e) (w 0x34462c862a8087 0x12a44d2848d074a 0x35744408133116a 0x113c04088911572))) (q (q (w 0x3dc41387f5113e 0x28044aa88cb1156 0x257439286fb0db6 0xb601680310086) (w 0x232c55c80411101 0xc402186fb12aa 0xb40748479085e 0x183c2628754805b)) (q (w 0x1384325860a8063 0x134018c03105ca 0x22f4437836d1306 0x5c2020cbb3005a) (w 0x1a744b48b31035e 0x54c35886b3121a 0x156c19184a9069e 0x1fbc43781c1009a))))) (q (q (q (q (w 0x21c45a836d073e 0x1fd43dd8041113e 0xb445e80f7104e 0x13c407a404186fe) (w 0x10401685548087 0x17fa026c4791a1a 0xe5a026c04d08f2 0x22aa040c02d0082)) (q (w 0x22d404084730722 0x2244026889f010e 0xb601688bd0082 0x2ae44404041908a) (w 0x20625480d0809b 0x1b2044c08900d9 0x254036411984ee 0x46e09a806c812b))) (q (q (w 0x1b2097c12f00d9 0x9d420e406d8256 0x4ce2d581d08257 0xc8209ac12f1859) (w 0x7402d413789f2 0x4e600888ca80b7 0x72a0a2c0590bd9 0xbfc16d414f88d6)) (q (w 0x54e319862f0cc6 0xea0acc0111101 0x142201dc2a908e2 0x14442a9874d0456) (w 0x59c27341699842 0x117c03a861482cf 0x5c608c82a680eb 0xa440ff418183aa)))) (q (q (q (w 0x65e08c82028313 0x14420d7c565054d 0x236c01041b58eea 0x6e6156877a8043) (w 0x138c27383cf009d 0x14fc20d85d8809f 0x10ac40b84648377 0x73602f81588383)) (q (w 0x73e0eb8bfd1901 0x14e20e8c5e90535 0x100a0e9c54103aa 0x92c28e41d989a6) (w 0xf941aa41e58a42 0x1a6034862683d3 0x7b6281805911f1 0x11120f8cbbb1179))) (q (q (w 0x2f8c02041f586aa 0xc440ec41fb916a 0x138a0fec6230c4a 0x18520ffc4ab0826) (w 0x1f6a101c345147a 0x252c24d4207869a 0x4ac251878f0016 0x109447c83fb0236)) (q (w 0x8560038048841b 0xb5c5cb86af17d1 0x1fd43dd8827116a 0x108425388c310b6) (w 0xc3c0ac82eb000e 0x1c4210dc5990c4a 0x282108ca4d0422 0x76446188ab15e2)))))) (q (q (q (q (q (w 0x15142cc862313ce 0x286465821b071e 0x22ac437897f15d5 0x876175821b8082) (w 0x166446582278c4a 0x53c30142298142 0xb41d082b1113e 0x150c2a280a10252)) (q (w 0x232c311822909a6 0x2fc10a414f8b32 0x232c0fe814f0aaa 0xac4301414f8b32) (w 0x2840a7854f08de 0x284113414f805a 0x2864658599029e 0x53e44f802d0741))) (q (q (w 0x28460a85450a86 0x80c0c78bee842b 0x149c656422784d2 0x11ac2118d0511f2) (w 0x28460a8545042a 0x8ae65e844e8453 0x89e393877f044d 0x89c118ccd706d1)) (q (w 0xa1c3dd851703d6 0x33403086950192 0x224401981930456 0x30542a2885b0a86) (w 0x209c0208007116a 0x230c2d187f50b42 0xb8452e42398142 0x89c0c78bed150a)))) (q (q (q (w 0x1a7434d86430daa 0x33432f82390d3e 0x168c11488ab0456 0x209c3dd87f50b42) (w 0x22d42a2885b0066 0x30542a18891000e 0x28446180410326 0x40c08284e6844f)) (q (w 0x2d0c33f86431156 0x2a74437877f0f06 0xcc10a8193044e 0x216c02085431122) (w 0xce0508c150a8a 0x22d444f8aa50081 0x8c2082c0070143 0x113400d80c9070a))) (q (q (w 0x13ac45581311122 0x1eec3fa846b08ea 0x64c46185a3104e 0x1dfc50181050082) (w 0x297210ac7830c86 0x1fd400d865f0716 0x168c02088270f76 0x224200dc8c30b42)) (q (w 0x22ac0b78b5100c6 0x129c02081930036 0x1c45a84ab095a 0x280c33f8731020a) (w 0x216c016803d0efe 0x6e60a82150126 0x22ac22780fb03d5 0x280c14280a716a2))))) (q (q (q (q (w 0x2a14369869b0d5e 0x1cf442d8269035a 0x18417582e10d2a 0x80c1a2861914ba) (w 0x129c25684ab0036 0x209c3dd87f50a2e 0xa1c46185a10b46 0x30540828c8f1102)) (q (w 0x6e0208007116a 0xd6408f81cf152d 0x4c422680c5091a 0x119201ec2751156) (w 0x108c53f8135035e 0xf2031c27508d6 0x1c9c3928a030dba 0x64c2cc806309ce))) (q (q (w 0x30540828c8f1102 0x6c0208007116a 0x1040c9801b0152 0x261c05f82b08037) (w 0xf6019801b005a 0x42c4eb4063829e 0x3054019859900c6 0x184c01e804b007a)) (q (w 0x10400d886f021e 0x7f460281748037 0xf631282eb005a 0x12e44f84a912a5) (w 0x12c23a82111121 0xa540ac8539117a 0x72c10d8409061e 0x104016803d1156)))) (q (q (q (w 0x1804094801d116a 0x17fc31282eb0c46 0xcc00d88cb0b32 0x2d440f484448037) (w 0x188a019c42308d6 0x394312403d8812 0x32446c40638c46 0x6f424440c9819a)) (q (w 0xc34185800a819b 0x8b42bd40e58596 0x41604f844281f7 0x1112085c17b0bd9) (w 0x1da4305410f813e 0xd441fa84888263 0xdc36f8016829f 0xde0bd82d0802f))) (q (q (w 0x110a0b7c42b1879 0x13d438741758e72 0x1ec03f8248835b 0x1fe4e2810080f7) (w 0x1ec4158011104d 0x4060ec86ca80f7 0x16f4299803d00c5 0x18e2a2803d8a06)) (q (w 0x6be45a8011116d 0x14fc51982531315 0x17dc5798cb4837b 0x9c01489ec83d3) (w 0x443fa40278ff2 0x1fa013c02703d7 0x9601180250326 0x70203fc9f303b1))))))))) (q (q (q (q (q (q (q (q (w 0xa320e0c37308e2 0x3122108c5f711d2 0x31fa011c0230052 0x1fe42f9876d0d3a) (w 0x7ac632402983d6 0x70401187dc842b 0x1d943768a010342 0x1f8401387ed0eda)) (q (w 0x943e64023842a 0x7ac3fc80230343 0x1fe407381788047 0x7ac3fc81a103d6) (w 0x7ac01287f882f3 0x9d455c87d8804b 0x943e682a9144e 0x5e42f9876512aa))) (q (q (w 0x7ac3fc80270fda 0x9401487d0804b 0x2fec5328100804b 0x9c3f6802308da) (w 0x1ff40f587f90342 0x7a43fc4025804a 0x9601287e503d6 0x7ac3fc81e912e5)) (q (w 0x1fe41088023004a 0x11bc2aa402383d6 0x21ba012c6010c06 0x1ec48d40278022) (w 0x40603d81e28053 0x23d20bcc07b14b9 0x1ec32d41a180f6 0x78e03d86388383)))) (q (q (q (w 0x186011807b00c1 0x7a6011807b0cb1 0x7ae011807b0c75 0x84603d80230cbd) (w 0x856011807b0cc5 0x89e011807b11ad 0x2fa2114c02311e1 0x18ba115c07b0046)) (q (w 0x8c31b42318046 0x1ec0118c728473 0x90601186308477 0x92603d802315c5) (w 0x3372125c07b1825 0x142127c07b0046 0x502028c02300f6 0x1e920a0c02300f6))) (q (q (w 0xfda128c07b0046 0x28f2129c02300f6 0x259a12ac02300f6 0x1ec37742578046) (w 0x8c394425b8046 0x8c6c2425f80f6 0x1ec3a6426780f6 0x9c601187b884d3)) (q (w 0xd203bc07b00ed 0x35201ac07b0046 0x7da06ac02300f6 0x5aa0fbc02300f6) (w 0x87a0b5c02300f6 0xa10fc02300f6 0x1ec060400380f6 0x5a603d81688183))))) (q (q (q (q (w 0xbe03d8023005d 0x54e011807b02a5 0x80e011807b0405 0x13e011807b009d) (w 0x8e011807b0191 0x5e203dc21102f1 0x8e434540c98452 0x8e6526888a8453)) (q (w 0x9d4005830d152d 0x9de00d88c884e7 0x9e642f8ab91099 0x86a13dc3150739) (w 0x27c401f421b99be 0x30415e403f814a 0x3062118c9e814b 0x200a142c2ef005d))) (q (q (w 0x1b9410a40fb81f6 0x82c104802e851b 0x85434981c8805f 0x1cc03781ca8393) (w 0x82e3298a4c8413 0x68a0d7c5ef035d 0x2f42147c60d16ae 0x6f411a4291835e)) (q (w 0x163a11ac53f0b66 0x2d40644293898a 0xc4c54b40c9815a 0x14ac4fa429580de) (w 0xa662e48c0503b2 0xa6e1f982111609 0x1da14ec25502f1 0xe94227848d011e)))) (q (q (q (w 0x255450086db068a 0x89a047c4330df6 0x10d2151c345074a 0x280c4ae877f02d6) (w 0x5540cc416b8e12 0x1554010842082ab 0x227c4d58a488043 0x12a40fc419985ae)) (q (w 0x664152c8391076 0xaae4d288628333 0x236046813f024d 0x76205cc0650171) (w 0x764034412794ca 0xa2a034cb5b148a 0x168445d428b8116 0x25540b342af93d6))) (q (q (w 0x59e3b786430eca 0x76201dc42b0075 0x4445e42b38b8a 0xa2215dc8bf056b) (w 0x9ea0e3c1c705ea 0x16cc4c581d30812 0xb0430642bd95ee 0x162449084050af6)) (q (w 0xc4c188800b0b72 0x30d430488be857f 0x107c2a6853f10ba 0x21c42dd8a7b0bb6) (w 0xb1e332822a8583 0x220c00e88b70f7e 0x60c57b88bf09f2 0x220c2b782c10016)))))) (q (q (q (q (q (w 0x23141758293094e 0xb2e6ac89208583 0x28dc07d42d384f6 0xb4c2b782c10b5a) (w 0xfbc49182d5003a 0x3ee32582330526 0x25a160cc111615 0x776160885d03ba)) (q (w 0x2cec45680830c4d 0x16642dd81dd1126 0x20e4c588bf0c4a 0x8ac64382850911) (w 0x1efc33386650d1a 0x20c4f9800b02c2 0x9f446284f90596 0x8dc07d898b117e))) (q (q (w 0xa4c32582210466 0x7445b82d5094e 0x722041c3ef1106 0x3ee27889e303ca) (w 0xc220e4c9171a76 0x2ec02e41dd80c2 0x164220844306a6 0x8ae35081da83cb)) (q (w 0x8de313892104f5 0xb2c2c481c51165 0x1dc4322832b04ca 0x21ec16b85f50eca) (w 0x9ec17581af116e 0x16b469688b284fb 0x9f44c586251162 0x8e213ec1af116e)))) (q (q (q (w 0x99442a80d5012e 0x6dc0cd81e1033e 0x1d6419581a518c6 0x28043228a610502) (w 0x1d943b889c311ce 0x22942fa80b10ece 0xb5c43482ed0f5e 0x19e204bc1af116e)) (q (w 0x22c06c826b0d52 0xcac53481e1033e 0xbb43ac8a9908a6 0xc1c45c827d10d2) (w 0x191453082811572 0x1dc44e1895511ce 0x21ec16b87670eca 0x6bc45b844b0be6))) (q (q (w 0x2ae413e88b88163 0x25c2fa876512aa 0x21ec0d788b70162 0x84204bc8b50572) (w 0x27c15b40b18196 0xf44600817881ab 0x66e21a843b086e 0xa420cfc17d0529)) (q (w 0x95430a41e19332 0xdd407f42399166 0x16b415f862481ff 0x27ec10b864a84cb) (w 0x235445b426b8c22 0x8ac312427d835e 0x22ca142c30f00ae 0x22d4132827d09e6))))) (q (q (q (q (w 0x9f645c809710f6 0x296c15341e183c2 0x9d4480813514fe 0x36c1708ccc8527) (w 0x36a125ca5f0496 0xa561718a83199a 0x1c744e68c83096d 0x85433b82950422)) (q (w 0xbec3218193138e 0xd140f082f90896 0x26ec13e876512aa 0xa443b389c30ede) (w 0x36a15fc1af116e 0xafc52f824b1862 0x271c11382150cee 0x1d9c4e187af0326))) (q (q (w 0xd143b786431376 0x22dc148876512aa 0x78417c82fb035e 0x5a206dc44b04fa) (w 0x6c46118beb069a 0x260429888f882d3 0x10ac44581691132 0x20b4153885502de)) (q (w 0x1ebc06d883f01ce 0x270c4df81af116e 0xa443b786430ece 0x25c43d827505d6) (w 0x36e13e81e104c2 0x640d58ca30491 0x5a665282310716 0x10642718109096d)))) (q (q (q (w 0x215467e81808493 0xf14022823b0446 0x89c0b48249008e 0x2242d086f30e3a) (w 0x16448088b30472 0x270c4df87af1132 0x1dbc3218a010ece 0x9d417d82eb068a)) (q (w 0x25c43d81e104c2 0x255406d8615114a 0x25e13e82910eca 0x19dc05680b301ad) (w 0x265c10882150336 0x25743d7809715d2 0x25541a287671386 0x6bc45b82910eca))) (q (q (w 0x22940f082f905f6 0x22c204bc27d01b6 0xa443b2809717fe 0x11341f8804e812f) (w 0x68419e40b389c6 0xf140c8817881b7 0x5a616a88f70666 0x138c08483d502f1)) (q (w 0x52417182808213 0x52664184e702f2 0xbf417d8c5f00c1 0x161c68e81910e96) (w 0x9bc11e406184d2 0x66e32581e48303 0x60617282170301 0x37c30c8a1b1881))))))) (q (q (q (q (q (q (w 0x1d944aa87670776 0x13c416488c081bf 0x6be3b289551592 0x13fc0a981ff04b5) (w 0x295c4638307024a 0x221404c887305ae 0x6bc06f829f0c32 0x6cc0d581b104f2)) (q (w 0x25543b386c5002a 0x19143b786430eca 0x233200ac5f50ee2 0x56444140df8272) (w 0x516282814482a7 0xcb202dc01100b5 0x19a0d5c18d05fa 0xa8a033c5430172))) (q (q (w 0x4444f41af93d6 0x16e098805a8363 0x1b62b6806d05a1 0x1dfc37f81fb113d) (w 0x68e5c181a283c3 0x28617b80110141 0x1be038806f04e5 0x2a038c2751201)) (q (w 0x9d40a241e5881e 0x7ee05080310142 0x2f241e3868502f1 0x1e4c27384e3027a) (w 0x122424686430056 0xae30a87830d1a 0x24a423286a11911 0x7b402c846b14fe)))) (q (q (q (w 0xaa09ec0a103f6 0x129c09c80970572 0x4f4455864b0442 0x2840fd81ed0036) (w 0x11e408b402b8022 0xac1568d97013e 0x123408f806f032a 0x4e430a877d0dba)) (q (w 0x7ec0f6801b012e 0x28426284a70022 0xfe074803e8057 0x1be02c84790209) (w 0x28402c81bf088d 0xb54581885a81d3 0x29c30a877f0d5e 0x7b400d813901d2))) (q (q (w 0x7ec01f802b0022 0x8bc601401b8142 0x6c30882d1059a 0xac03780e918f2) (w 0x28413a81fb03da 0xc414c822a8037 0x284312805700b6 0x32015c01b061e)) (q (w 0x10340cf82e50426 0x189402b864b0062 0xc3c05082750056 0xae003801b8036) (w 0x6c01584bb0419 0xc44006401b8142 0x141c227400d8626 0x4e40f08a9c8057))))) (q (q (q (q (w 0x15e00882f70036 0x3202dc5e900d9 0x6c10e400d8b86 0x5ec0d185ed0856) (w 0x138428a805b05ee 0x16e01881310022 0xb54008802d0fed 0xc402d801b0c1a)) (q (w 0x34159862680b7 0xc402d805703fa 0x16e33780d8801b 0x180430185430225) (w 0x33d415880f30186 0x6c14782e7005a 0x10b4006801105ee 0x143a036c05700f2))) (q (q (w 0x197439f890d04ce 0x12a412184f3188e 0x25c25483ad012e 0x160417b800d0036) (w 0x244307860b05aa 0x15c216806d0012 0x5ec69740578362 0x4402080cf0056)) (q (w 0x15c00d802700b2 0x4402b80bf1156 0x230c08a885a8057 0xae008802b001a) (w 0x15c47b84c30c15 0xaa02bc02b0b02 0xa92015c057156e 0x183c16a809716ba)))) (q (q (q (w 0x345968b071a1e 0xad400482f70056 0x2605f81b10056 0x6c01682b10049) (w 0x2600880090056 0x9c4558ad30081 0xac596801b0012 0x734004c011001a)) (q (w 0x1584017855e801b 0xae00e80968037 0x64c5cb8b3f09cd 0x564008804110b6) (w 0x1084017c4a70012 0xf60088009007a 0x44004802f0041 0x8600684ed007a))) (q (q (w 0x4400481f102b1 0x86008885b0042 0xbe010803f0569 0x72201ec2f317c1) (w 0x82c384870d082a 0x7404b80ef149a 0x2bc40c9803d01be 0x10416b88911156)) (q (w 0x4400481590bde 0xfc4f881df050e 0x12a010c02f0042 0x84017c0090022) (w 0x65c006403d8372 0xf404b801d000e 0x740258096800f 0x24c0088009001a)))))) (q (q (q (q (q (w 0x1e003802108fe 0x1e00380110059 0x1c043802f012d 0x1e008802d0042) (w 0x145c10081190289 0x1c05f800d000e 0x49c55e40218362 0x4e2017c007005b)) (q (w 0xfc42d802f180e 0x56445e8041113e 0x8601080110012 0xbe02082d712bd) (w 0x2e421780670741 0x44010800700ca 0x240178158800f 0x21c04b84a90022))) (q (q (w 0x1e010842f000e 0x1c00480111305 0x962010cb071266 0x1040198193014e) (w 0x9c008800902b2 0x122013c021000e 0x7401380110012 0x146a019c063005f)) (q (w 0x9c019817f0022 0x236c01740338012 0x4445e8033001a 0x840088198801b) (w 0x3428b8087012e 0x343c0048159004e 0x155404e82b0804f 0x1c0088027004a)))) (q (q (q (w 0x3600685170042 0x240ac80070435 0x3532003c011001a 0x250c09788c1164e) (w 0x108c40b835500d6 0xcfc26284c3050e 0x5ec42480c1119e 0x362f980de8013)) (q (w 0x604008ca1b118d 0x69416a86110c96 0xa0c140858f10be 0x2405380bd18de) (w 0x37c00687671386 0x1372004c8cb1092 0x27c0358c9d025e 0x2fec31680e70812))) (q (q (w 0x11b4004887304ea 0x1d4a004c4231092 0x28dc476402183d6 0xba4119822d0596) (w 0x9942d6801d02be 0x16243068a0b0b12 0x111c2348baa803b 0x1a3424640258886)) (q (w 0x1da013cc590cce 0xe94108402f874a 0x140c1bc4033868a 0xfe0038556807b) (w 0x2282020c007108d 0x1c4564049800e 0x15e00384828097 0x2322031c0071125))))) (q (q (q (q (w 0x1c4384065800e 0x1b600388c480cf 0xada037c00710b9 0x1c51d4079800e) (w 0x2460038b52810f 0xee2049c0071a71 0x1c051409d800e 0x28e0038c348143)) (q (w 0x69a05cc0070795 0x1c04140bf800e 0x30e00380d48107 0x2bd2067c0070581) (w 0xb5c1824007800e 0x13ac0b9833281ab 0x17a454f40d98326 0x3be08c8a2681d3))) (q (q (w 0x3ba079c49d012d 0x130c66540ef81ce 0x3be15480ee8227 0x39208ac5b50375) (w 0x268401140e584ea 0x43e02c810e8047 0x32200bc335002d 0xd462340138026)) (q (w 0x60008002806b 0x25a001c425012d 0xf5c04b40c98852 0x49e1de8096822f) (w 0x25a09cc4c9012d 0x133404b413d877e 0x56625f8096828b 0x25a0afc4bb012d)))) (q (q (q (w 0x130404b412d825a 0x46e08d809682e7 0x25a0bfc49f012d 0x121c26b40978946) (w 0x65624384dc8303 0x3fe2a081d501fd 0x8da06ec0dd0015 0x1644135407f80fe)) (q (w 0x150403741978336 0xffc03185d912fa 0x8240c1800b022a 0x12a457b898b0b66) (w 0x1e6c05941158056 0x161441787250e12 0x2ce01584a90e76 0x19c0718af90081))) (q (q (w 0x1e6c28f81b70052 0x2c2cc84a909e6 0x24ec39d85bb0b72 0x1c242268367089e) (w 0x1b42d982bb0056 0x40428f402980ca 0x9c49d806f06ce 0x1c2439d8029089a)) (q (w 0xaec00581610e1e 0x16642dd85b30b72 0x1b403284f30f36 0x2ca014c02b0952) (w 0x18c2a6806f0e1e 0x176408a82bb1612 0x4a4104800b07fe 0x13cc2c0844b0c46)))))))) (q (q (q (q (q (q (w 0x2fd2059c02b0952 0xc643878a7b0e4a 0x1fc0fe86250252 0x13cc2c080b30096) (w 0x1b8a059c02b0952 0x1b0c0a7825b014a 0xd1c364871713ca 0x179433281f90e76)) (q (w 0x54c175870f0e7e 0x1fc034862700ce 0xaec005804b09aa 0x16ec2d985b90052) (w 0x13cc3cd80b30b32 0x1b403285850b06 0x182a014c02b0952 0xa402485bf0106))) (q (q (w 0x321a014c0650b02 0x48403d40a58dba 0x168c2ae848f0246 0x48c24840b38b42) (w 0x2cc25681a1044e 0x1b742d085a30aba 0x160c279879b0f3a 0x37c179806d0b0a)) (q (w 0xa406f8bc30052 0x6ac65784888167 0x1e6c68e81a1044e 0x1df43c286dd0c8a) (w 0x38e06f85810c32 0x1abc3228b030351 0x4fc24487170e36 0x5e4256819105c6)))) (q (q (q (w 0x38c17e82550d4e 0x16842c285830f36 0x157401480df0b46 0x234447c40e380da) (w 0x39e21188d301ce 0x123c36e8725009d 0xbf412a8179095a 0x37c2d185a10f36)) (q (w 0x1b740b241018aba 0x89c32281aa822b 0x18440d0878505aa 0x123c25384ad0c32) (w 0x15740718101022a 0x1e6c2c085a10b46 0x37c03685850b06 0x63436c40e38052))) (q (q (w 0x68416a822705fa 0x1e6c25384ad0c22 0x39e13a80e68203 0x160408089d5009d) (w 0x1b42c285830f36 0x89a080c02901be 0x18440d082d50356 0x4563cd84a7095a)) (q (w 0x4860c8818d00f5 0x1222080c0e30201 0x18543be86dd0766 0x67413f413f80da) (w 0x70416a86a5041e 0x4fc25384ad0c22 0x1df435787430ac6 0x4041d986150efe))))) (q (q (q (q (w 0x160c279879b0b02 0xa406f806d0b0a 0x1992059c0e30166 0x18743bf806d09e6) (w 0x19a080c0df05f6 0x404059413f8862 0x37a059c02901c6 0x46c13940e397c2)) (q (w 0x23e414980e90272 0x27940e1821e8203 0x40415d80071666 0xc3cd811300c6) (w 0x2a5c104817e829f 0x53c0c1c11b02cb 0xc3578ae5199a 0x60a0a7c27502be))) (q (q (w 0x29cc15d418384ea 0xc03681830202 0x53c3bf418382be 0xbf417d80930306) (w 0x38e06f80e305d6 0x53e0af809f0181 0xaea0c1c4771369 0x25a01cc06d0072)) (q (w 0x111c1ec818d8236 0x38c0208183013e 0x184416a800311ee 0x54454640e382be) (w 0xf64663817f0736 0x1b140484151982e 0x54c17986190efa 0x57c0018097023e)))) (q (q (q (w 0xc223844302a2 0x37c0af861105aa 0x2e3c695817e82a3 0x31dc04b4191982e) (w 0x17343bf419981e6 0x54c17982d50c32 0x18440a880a701be 0x2cc071815182be)) (q (w 0x12401480650b02 0xae406a87e68167 0x18a06ac0670606 0x3bc037897d02de) (w 0x51409c800a82df 0x308c14e86148273 0x1994393877f068a 0x16142c184f30f36))) (q (q (w 0x2cc036802901be 0x12c017844e8053 0x2ce2118bf0805f 0x66e03189590095) (w 0xcea087c469021d 0x1ba061c1190186 0x5fa0cec063196e 0x3134146419f8236)) (q (w 0x18541d289d107f2 0x69609680968347 0x1720d3c12701e5 0x6a62bb858d024e) (w 0x6ae2f4811b05a1 0x6c627780870af1 0x1240508a43040d 0x286014806d00c6)))))) (q (q (q (q (w 0x6de25b81e30e3d 0x3862a080e100dd 0x6e630589790c19 0x18205bc28b016d) (w 0x12a030c88f0f6e 0x9207ec04101fa 0x13446540258846 0x1362fd876512aa)) (q (w 0xc0cc81910881 0x25c60b817e8323 0xc0c88442812f 0x6ee66f88808323) (w 0x70641b8ab91091 0x25a0e1c097088d 0x32ac07941c998f2 0x2e8443c41cd8006))) (q (q (w 0xe9400c802283c3 0x113c4cb8d19194a 0x1d9c4e181c10c32 0x17d43b28a0112aa) (w 0x54c05186f68047 0x2eac30541c181be 0xda0f1c0570882 0x6e411781f518f2)) (q (w 0x130c325805711ee 0x8c0f041eb83c6 0x7ac0fa80a700ca 0x232c02b81e30986) (w 0x2a745eb88f88047 0x41c465861905d6 0x111c01184410222 0x17d43b28955037e)))) (q (q (q (w 0x8bc13a8a508047 0x7c4aa807d0c32 0x17d401187650c96 0x7e46581b900ca) (w 0x7e00f804d00c9 0x111c22080bd00ad 0x1102011c12d012e 0x27c02b8c79012e)) (q (w 0x111c08d8096809b 0x13a026c04d00fb 0x16844a88179095a 0x10ec10182ab17da) (w 0x190c3b389c3169e 0x255430c8615049a 0x17d43b787930eca 0x1842ae8140809f))) (q (q (w 0xabc288850d0366 0x1cc1bb81cf165a 0xf146608a970112 0x9d416688f705ce) (w 0x31e4220833f009e 0x1b744df82b900ae 0x19143b786430ece 0x185412685990ee2)) (w 0x2554026861905d6 0x27c05385f50eca 0x9f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11363572693558177849368),(1,14295916634),(3,1053968765165699183),(4,9371914380474875625496),(5,13825851550),(6,25235013758),(7,1062978720179380399),(8,229265221959806),(9,3136288802389140717589),(10,9372031459217350811685),(11,30830707804499984368853061),(12,20669816852),(13,60149798141751235799932432834730622980),(14,17114734827),(15,9372026971017061220552),(16,201765618565150),(17,4746628605557167054748558992580698),(18,1067474072396013716),(19,12618014349764458110995),(20,15704457325),(21,2089050),(22,140203236450487),(23,63477573912690906438927187371503058962),(24,15772328123),(25,213880648228942),(26,229254349103164),(27,103366643761306),(28,8634112124237407510601),(29,968384433085554841),(30,1058470720827883719),(31,128108541313192),(32,10201530392),(33,8523669566),(36,14228062292),(37,14362280022),(38,579422437201802618987861205082),(39,38884381536724312512500195266684510329),(40,382843903960907794),(41,27984887844),(42,1148547113099509926),(43,119311374549144),(44,1745107),(45,10219883542897330675730),(46,13691617436),(47,17047027771),(49,13422755912),(50,1966200),(51,12214796342),(52,140203907539131),(53,945853788618670228),(54,15704457322),(55,11275272232),(56,1058472920119468215),(58,945856013819046017100032434303),(59,23576045938027306682605586),(60,12416516248),(61,23576857594774246886965252),(62,70730277974230420824424538),(63,140203907539127),(64,193520154091551),(65,9408924966612398219384),(66,100065961246871),(67,132507191148643),(68,19),(70,1270046982769172501),(71,2576093828137263166362375382548504),(72,11585393013795148234778),(73,139650191523903),(74,1269909),(75,8634067133876034289754),(76,132506923622569),(77,1040449725517078681),(78,927846539149631608),(79,14295441557),(80,1053958874459996252),(81,15704457315),(82,229254281781277),(84,105011884032032),(85,1071984270166769703),(88,14351918200356623032343),(89,990910129817288857),(91,767606243337821437649062395925),(92,69823657405504044091506838),(93,14295474325),(95,8117526769117149986964),(96,990910129816936596),(97,1035945024565870741),(99,195726291034148),(100,14430134362),(102,7017966290440143667117922638249988),(103,1035927977906888745),(104,23623073823),(106,819724959223341098),(107,10256632915856673923090),(108,871606510614879513860219830297),(109,24483625881584896529629188),(110,113261375856791),(111,17046683768),(112,8892380109242828161122),(113,76775497462691166845599834),(114,927844889882189994),(115,571993588077164199860722131097),(116,8523418197379478118575),(117,122608902586519),(119,1040449723704877209),(120,64382716246792943017574548),(121,999920077649821786),(122,8523628606),(124,1724912746170343449),(125,886396200846194710691126198302),(126,963853891194544183),(127,72846303995931193209331870),(128,579425761784686525570639913050),(130,990910679573217433),(132,117278940169720461420494852),(133,15168323771),(134,16108044409),(135,968391031363502233),(137,118211795853513),(138,53173906794536137894951630824257470508),(139,1728602),(140,1499315),(141,12550627418),(142,20737679415),(144,2878034374362090708996),(147,129206375243866),(148,17114710175),(149,1058448729051619482),(151,12550660251),(152,15772385467),(153,1085496718316355740),(154,128655612666015),(155,13355929156956256428111),(156,122609976328282),(158,129206509461594),(159,100064081936482),(160,856682013125904759553542963218),(162,122609976205402),(164,14316258837595190198276),(166,124828527693253172456554587),(167,118211795427418),(168,628946386445522123270715801690),(169,12483231802),(170,10805772437),(172,14832738394),(173,77077802691065819533222057),(174,1053944578661408867),(175,14832803930),(177,23622950981),(178,4746628605557056284204976758276186),(179,207266465415199),(180,117277611270109341191340036),(181,1544804497351204949),(182,188022327336991),(183,571993284664847421019494514773),(184,104465886920854),(185,14832345178),(186,11364185260084657012796),(187,13909417048660243087451),(188,1747438439814627332),(189,1532083),(191,999920077649428570),(192,139652943757403),(193,8117526774615312507033),(195,169327206801427),(196,9408843897969338433718),(197,1053944579600760895),(198,990907380299948122),(199,193520153632793),(200,8634067137175643177050),(202,1144036914724323419),(203,589330491061696187392824148155),(204,8117513259417108389978),(205,963880279473971298),(206,7379454300199097901116),(207,999920077649698906),(208,1769956437951479812),(209,115465033918156737125875778),(210,8117513259417175564378),(211,8670969634721139105882),(212,596759038729742035897977897050),(213,1022420482056863834),(214,3416131),(215,215529915670631),(216,8892393622244089069667),(218,13134919542377445621818),(219,28110846098317549125206020),(221,131953879072831),(222,9408924972109620912303),(224,139653681725560),(225,70730277974230418609832026),(226,3383403),(227,170431214968879),(228,70730277960712472767930458),(229,122609909481630),(230,8191345279406614052954),(231,71939609554649681814216854),(232,8781690619464139595955),(233,8892402627246200119465),(236,140202699579566),(237,131406606549150),(238,38084041293694983679098910),(242,71939277558298949392384158),(244,220457316237342),(251,6936836650513900095548585672949784),(257,213880648228971),(260,14967029935),(264,213860246470686),(266,217708537167902),(273,959378883568165018),(274,175929175679008),(275,215509513912350),(276,1274554980711415812),(280,1769950939722170372),(282,9408924972109620912296),(283,140203907596471),(285,7220852289221612453233704883683332),(288,216060678782980),(291,77077913371531910118367390),(292,871614976599831573951188402248),(295,1752070684584370198),(296,69827109281877),(297,124826276825642826283573278),(298,1751970081485447198),(299,213861655527428),(302,8523276310),(303,13134568225871510077458),(305,70729539982847188329472058),(307,46733874995221),(308,4021867631413578399748),(312,762596454077246605652605943812),(315,131957099790447),(317,140201558532279),(322,1148546562202755255),(329,69823657405502943237988535),(330,762655699263944317619381968921),(331,193520221020221),(333,115457101611025164501631006),(335,139650460467263),(337,215529915670606),(341,1720485021033160776),(349,15436021862),(350,1148550411634270377),(355,264948790484262708460728573956),(366,855784546460942375),(367,169328750338073),(387,21475319839),(418,25636626463),(426,13691846853),(445,126458200129735),(453,23891632173),(466,25636626479),(468,132507192058014),(469,1720503715952509055),(477,1085496718316200105),(489,13208440770560141221967),(492,13624737989),(497,8892402627796492943536),(508,945889565199456730109604069442),(536,8523628599),(548,132507192090782),(553,175942530482221),(599,186923084324941),(628,139653412798585),(640,8523817015),(681,66527634685988),(711,16175177884),(735,16174981308),(754,3539042),(801,3514721),(802,3547457),(805,14832804012),(814,3473506),(818,3448930),(820,5),(827,3252503),(831,3449113),(839,2523181),(846,3481897),(848,1053964920902049951),(855,3449141),(861,3449143),(866,3416379),(878,3416411),(882,3252551),(894,132507057496213),(895,3449173),(903,3416162),(920,3449189),(924,20670750780),(927,53882244472900),(929,3416427),(931,3481963),(938,15772123292),(953,12618716960788445118551),(954,102265856147493),(960,572013784102199369),(963,7010587004609718722710),(965,6174711837),(969,1245189),(973,983045),(980,72846562322410219241021593),(992,59380205051945),(1001,991335),(1005,195720318378052),(1007,486445390779555913),(1011,210019204644991),(1021,12988021080252375171104),(1127,968391031027605652),(1129,7969961829224420925593),(1130,991330),(1137,7248560196),(1139,3383607),(1147,13691756731),(1148,124258908332215),(1152,129208120131762),(1158,3481957),(1163,3481959),(1166,8120664084),(1167,8597038522895112151190),(1169,13758865594),(1174,1603335349118509092),(1179,1085494517682479270),(1180,968391031363518614),(1181,188023401275471),(1185,1040449725718405270),(1186,2523141),(1194,3383679),(1198,3416405),(1200,46734143463444),(1207,3137657),(1208,3407993),(1210,66526628192324),(1211,3547445),(1218,22817710085),(1221,140203907670206),(1222,16174981307),(1226,8523817019),(1227,227057674674255),(1229,8523817022),(1230,8523309097),(1233,3219739),(1234,25636626487),(1238,1144036913717887150),(1245,3514649),(1247,3416421),(1249,3416373),(1251,1720568580225490976),(1254,8120926233),(1256,1720563082667417631),(1261,140203236450511),(1269,210015244574799),(1280,3383639),(1281,3449175),(1293,3416171),(1298,66526561083412),(1318,188023401275465),(1321,15705358457),(1323,172627486793754),(1328,20670013476),(1333,1040449724778659998),(1337,210015244607591),(1343,14429905047),(1344,1040449725718405303),(1353,195720251088973),(1355,8633932013241554550938),(1358,210022828523647),(1361,25301958886),(1368,66527702040612),(1369,175926021685273),(1372,25636626491),(1375,25637150847),(1376,15839494205),(1380,3383394),(1389,105015575642279),(1394,3449191),(1397,188022327271449),(1403,140203907670238),(1404,6174711833),(1426,1062978719843868847),(1442,1878095057018912827),(1447,1720503712730833002),(1464,170427993694255),(1468,172627285237786),(1476,1085495068512084144),(1483,20670013481),(1490,3416167),(1492,126458065084500),(1493,15906439365),(1494,22817710157),(1499,139650460352638),(1503,3137634),(1509,1720491618102927444),(1514,186923084324937),(1515,1022421581367271574),(1517,8523702375),(1520,69823149604889),(1523,126456320434234),(1526,193520154026057),(1532,8191327264458147291289),(1533,999917329071923353),(1536,20670226461),(1540,3088491),(1541,991339),(1553,23623016477),(1554,1071985917353828522),(1559,1720568580225597519),(1566,8523364151435908800665),(1574,188023938146383),(1576,186923151433747),(1583,193519348686880),(1596,10403119253),(1597,1071986469458690123),(1601,23622950944),(1602,1720503712999268458),(1603,190221618995229),(1605,175930383753241),(1607,8523309081),(1609,186923151433757),(1616,990910129817329860),(1617,23622557717),(1622,972895731106496695),(1625,27985272935),(1632,85772108750997),(1633,126458804109511),(1641,1237141),(1642,3416099),(1643,3448867),(1652,53880029634582),(1661,1035930177400258623),(1672,1720503715952541823),(1674,102266796236921),(1676,900822188578897983),(1678,21475344413),(1687,14094319715),(1699,1035927978377003071),(1710,188022327468105),(1712,116559507521573),(1723,10331131546663133855766),(1739,12282175639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d944aa8c0b169d 0x14c40f240618bea 0x4d46cb82a703ae 0x294c083c27511f2) (w 0x2eac30888f707be 0x111c02b83d900c2 0x1664175804f0886 0x1340c086150c32)) (q (w 0x1362fa876512aa 0x134027cc0b118d 0x8c2c780e2809b 0x2a5a011c04d003e) (w 0x2f8417582a703ae 0x254020858f1582 0x9d404f8cd30176 0x4bc1d48106812b))) (q (q (w 0xf7c308806b0586 0xf641aa8bab1b2e 0x254221844700ae 0x604218806704ea) (w 0x12c05180390046 0x7c026806301be 0xe6093818c8047 0x4cc10c837b03c9)) (q (w 0x6141ec83df184a 0x55463c8cc10882 0x372026c09f00ae 0xb141bd806b081e) (w 0xf7c61281330432 0x110c223805707b2 0xbac2cc817b009a 0x1d944aa86190c2a)))) (q (q (q (w 0x27c223404d8bea 0x1c4099877307b2 0x22544578a4d1182 0x17d43b28a01009a) (w 0x19a026c0390302 0x66a038c281023a 0x240404ac2bb09e2 0x25205dc07104ea)) (q (w 0x29c22383d90266 0xb9c02680df0176 0x162430882d511ee 0x88a011c01f0046) (w 0xa5c48e404d98f2 0x18642fa876f0c86 0x50c0d0409592de 0x59c5f684e7044e))) (q (q (w 0xaac04a86690b42 0x17d43b78643169e 0x25bc30c8615049a 0xb3408f848c812b) (w 0x1b74175809504ea 0x17d44b787670c32 0x192c1728221094e 0x2a204ac02302be)) (q (w 0x27c020804d0326 0x3574068802e809b 0x1b7450187250efa 0x1ac08f848d0e2e) (w 0x111402b80f71b2e 0x9d41aa8089009a 0x12c051843100ce 0x57c253809500c6))))) (q (q (q (q (w 0x37a011c0230986 0xc4011802f809e 0x17c0ae81b48047 0x34443f3840903a6) (w 0x3cc0be81cb03b6 0x111c19f83d9012e 0x1d944df8955013e 0x15c00f85f50ece)) (q (w 0x136011815f0322 0x24405e811f0385 0x1df40a886c50b1e 0x54c16b82f31572) (w 0x7c0c88057009a 0x15a026c15f0046 0xd542238441013e 0x7c2c486111246))) (q (q (w 0xba027c15f0046 0x3212017c04f009a 0x17d43b289551816 0x1ea026c0230382) (w 0x192c61781670442 0xb540a38611094e 0x2fb400a827f0506 0x185430c8d19049a)) (q (w 0x270c4aa8643128a 0x17d43b387650ede 0x1342c4802f0046 0x2d140d8404f803e) (w 0xbcc55c80f50efa 0x1624027815305ae 0x136011801f009a 0xb5c3b3801500a5)))) (q (q (q (w 0x13406f88850bea 0x7e00f8023005e 0x11b463c83d9017d 0x8e0e6817f01e6) (w 0x12da017c0e911f1 0x19dc4e68417052a 0x85441a871d0212 0xe2c1a289a50066)) (q (w 0x1d9c4e189bf085e 0x1dbc4dd87930c86 0x255430a85a109e6 0x2d3c15585f50eca) (w 0x1362fa876512aa 0x9d408087870185 0x25c220845b009a 0x4e411f844b18f2))) (q (q (w 0x1d944aa861905d6 0x27c0af80230bea 0x1360af807d003e 0x13e2738c83036d) (w 0x1c175802f0125 0x1f6a017c6150c32 0x6cc2894053870e 0x328c223804f067e)) (q (w 0x13ac0298103014e 0x53c020842f0326 0x1e0c398867f0c86 0x1b4051802f0efe) (w 0x1343cd80630052 0x57c01181390062 0x52c48e402f803e 0x190c1c5804f1946)))))) (q (q (q (q (q (w 0x64c3b3876f137e 0x1f0c00485f5139a 0xc401788c701be 0x8c2017c01f085e) (w 0x29ac233404d876a 0xa4c185830d14fe 0xa8407f807880af 0x20d40c7817880f7)) (q (w 0x2fb41c589a50406 0x1d9c4df8b4f0556 0x1e4c3b289550c86 0x48203ec5f50ede) (w 0x129c32584e70442 0x23e41498504812b 0x255430c82eb00fa 0x7c01785f50eca))) (q (q (w 0x2a5c0398194812f 0x1e2039c2750d42 0x116c15082a703aa 0x186417584430a0a) (w 0x9d42fa876512aa 0x190c5f6809511f2 0x1e4c3b28955074a 0x1fea04ac5f50ede)) (q (w 0x27340c986f30956 0x25444788390406 0x31e40be819507da 0xbac03e809700e6) (w 0x1dbc4aa86430c32 0xbc00f85f50eca 0xcfc0bb850c80e7 0x27c06088cf094e)))) (q (q (q (w 0x13cc2f88767137e 0xbc00f8073169e 0x234c0738cc280fb 0x1864175807d17f6) (w 0x25bc00f807308da 0xbac03d827680e7 0x84203dc6190c2a 0x317c0a4833116e2)) (q (w 0x1abc35d86430c8a 0x1dfc3c1878505c2 0x269412e80cb01f2 0x64c3cd80670126) (w 0x1a8403d819480fb 0x29cc15d805714fe 0x45203dc27500da 0x2b040d98ab305f6))) (q (q (w 0x111c19f8bab0a26 0x129c0298103014e 0x2fb427384eb18be 0x1cc433f86430c8a) (w 0x1ec3bf87830f0a 0x7c020819300fa 0x28c036802900c6 0x4d2029c02f00e6)) (q (w 0x234c2048195013a 0x14c236813f17f6 0xbc00f80730146 0x6cc1128ab0805f) (w 0xcc15181790482 0x14e0c7819318be 0x37a017c031005d 0x42a039c02f1816))))) (q (q (q (q (w 0x2c4127407b8a06 0x1ec46081c70292 0x270c3e188730d1e 0x317c3b288e70ece) (w 0x64c2fa876f0c86 0x1f646380df112a 0x7cc0b0844901b1 0x2f5c15381dd00f2)) (q (w 0x2acc19982eb048a 0x2734253861105aa 0xa1c13a88f914fe 0x1cc463858900fa) (w 0x1dc4321864518be 0x3dc2fa81930ede 0x37c00488cb112a 0x2600f82b9005e))) (q (q (w 0xbe004829f1335 0x10435787390181 0xb5c55c80f90efe 0xa7c017815300ce) (w 0xbe00f815f0012 0x18541758599039d 0x1d944aa8d110c32 0x64422d84590bea)) (q (w 0xfa039c13902be 0xcb406c82eb123e 0x46453f82d51202 0x220422485890c22) (w 0x66201fc15f0326 0x57c06080b307b2 0x2ae401f883680fb 0xbc039814500fa)))) (q (q (q (w 0x1d944aa815f0046 0x1dc4322876f0c86 0x8e00f80090bea 0xb7c13f81b3009d) (w 0x1b4c36b86af0c86 0x54c0c982d71916 0x1f401180410f36 0x8e004801f085e)) (q (w 0x5e409084ad09cd 0x1854101838b0b42 0x54440402f874a 0x1d9c4e18053030e) (w 0x190c5f687710c8a 0x255455c879f0ede 0x17b201fc5f50eca 0x2fe4204803d0232))) (q (q (w 0xfc41b846d11a6 0x2fb43cf802f10fe 0x26fc4aa86431572 0x17d43b387650ede) (w 0x7c00480231a2a 0xbc4ca8874805f 0xc1c02d402f8012 0x294322808b016e)) (q (w 0x1df43c2825d0d76 0x19c0388c8f0efe 0x54c17982d70fce 0x1e0400080fa807b) (w 0x114c5f6830709e2 0x190c32283590576 0x234c07786af15ca 0x1dfc3c1878508da))))))) (q (q (q (q (q (q (w 0x323c55c805f0082 0xa1c179842f133a 0x10bc225803d02a6 0x7c011802f00c6) (w 0x2bc02740018012 0x10bc03e88490326 0x298434780150f86 0x1dbc48e89c30c86)) (q (w 0x232c16b800d0ece 0x2400080df110a 0x183a000c059003e 0x9241e2800991ee) (w 0x10bc01986f30e3a 0x18545a785a102be 0x1d944aa800106fe 0x7e2fa876f0c86))) (q (q (w 0x592011c15f0c1d 0xd4c0c1844718f2 0xc40af802311ee 0x260c180088047) (w 0x7c13a8abf0045 0xc42fa876512aa 0x724221401f8002 0x2400f84691942)) (q (w 0x26000815f0062 0x1600283370281 0x141fc85190e1d 0x5b44cb82150dca) (w 0x28044aa86dd089a 0x1340a0401f849a 0x224017c6dd19aa 0x22a41a285a1044e)))) (q (q (q (w 0x1d9c15c801f0f56 0x9342fa876512aa 0x255430c86150062 0x41bf85f50eca) (w 0x21411140098012 0xeac54e89430f52 0x2a04282401f8226 0x16640cb801f11f2)) (q (w 0x11a430c861505d6 0x4004811311ee 0x3dc03c400992de 0x31406b81d30542) (w 0x1c24226844f06b2 0x19dc0118089005e 0x1684113821504ea 0x24c2cc800704ee))) (q (q (w 0x18541a289a505d6 0x1e6c15c83a50c32 0x28c5df806d0096 0xaea00fc0090002) (w 0xc400f4023974a 0x19c54082ba803f 0x24e2017c9a514e6 0x814072836f14fe)) (q (w 0x4fc54080070ac2 0x28c017877d0e86 0x23dc004802900da 0xc4000801f0226) (w 0x286c01888c6800f 0x164003800d0ece 0x64c6418248800f 0xcc41b86f30e3a))))) (q (q (q (q (w 0x18542d080099572 0x10bc0c88c8508ee 0x240200fc15f06fe 0x11dc082402f8232) (w 0x2ae443c83d30012 0x33ec278837f085e 0x245c30c87e7005e 0x1dbc321801f0eda)) (q (w 0x1d944aa815f0002 0x68a004c5f5000e 0x11346268005174a 0x93436e8ab910f2) (w 0x280400486190c2a 0x17d43b3876512aa 0x16003800106fe 0x640ef835901f5))) (q (q (w 0x110c05380c3195a 0x1dd4063400988d2 0x273441b803b021e 0x270c48b8009094e) (w 0x17cc3b3876d137e 0xd14540887d13d6 0x143f38ab9134a 0x164b78001000e)) (q (w 0x54c16b815f02e9 0x13d4138400988ee 0x2407a80a5024a 0x10435786c50122) (w 0x2ae45f0877f0efa 0xbcc3cd8001085e 0x14003815305ae 0xb7c027400580b2)))) (q (q (q (w 0x110c23b88490326 0x543e1842f02be 0x29843b786431196 0xa0405380df0d1e) (w 0xb5c00687671386 0x540014009910a 0x1d9c4e18a610012 0x37c44288cb001a)) (q (w 0x60008007000a 0xe4c6807b0219 0xc002c7d31179 0x26340324003931a) (w 0x48427540038006 0xe02c8002800f 0x34c64382d704e1 0x113c43f886d15d6))) (q (q (w 0x22ac46a8c0b09ea 0x25143b28a010dba 0x262fa87671386 0x564c5818915ed) (w 0xc015842f0012 0x34bc46a40098002 0x16cc13d840903a2 0x408682371316)) (q (w 0x9c2004c0590012 0x34745598a57024a 0x13d443f818b05ae 0x1914362870f1816) (w 0x1d9c4e189450ee2 0x2acc13840198bea 0x22040dd82d71a3a 0x270c4a287710c8a)))))) (q (q (q (q (q (w 0x10bc00c401f8ece 0x4004802d0056 0x6b400f40098006 0x10bc04485f30ece) (w 0x240018001003a 0xd640ea80548033 0x22ac5cb844d10b6 0x270c500801d1102)) (q (w 0xb42fa87670eca 0x400480030032 0x294c00e80048013 0xf8a002c0090002) (w 0x276c0ec815b04da 0x2bdc2d980150a82 0x2e5c03780650013 0x1400181531386))) (q (q (w 0xaf403240198002 0x270c5cb806f0032 0x4002800302a6 0x7e00280648033) (w 0x5415e87c100dd 0x182c02086fd0182 0xa417580831566 0x7c00e898b0b7e)) (q (w 0x14001815305ae 0x5600c86d10002 0x54051801d00c9 0x33a200ac001000a) (w 0x3f40cd80f1018a 0x163c37e8157004a 0x54c2df80830c16 0x1bc032806709e2)))) (q (q (q (w 0x40018153019e 0x6600280150576 0x682012c12316f1 0x89c471838b02c6) (w 0x24ec012801b0b3e 0x1b1c3a2890d0276 0x19742c787090e4a 0x20c305870f0cca)) (q (w 0x16fc014806d0096 0x6400f801d00fe 0x54c00a82bb09e2 0xac00180050f36) (w 0x45c0cf40018002 0x1601085a88007 0x5e200ac4b11925 0x43403240198716))) (q (q (w 0x56447b8754803f 0x2ae4440813102e6 0x17cc3b2895504a2 0x232c000889f003e) (w 0x7dc1a6808e803f 0x12a40258af902d6 0x7c03240218092 0xb60ac81a6803f)) (q (w 0x35da00cca930031 0x98a017c0b9018a 0x15c01780ef187a 0x1141c08016805f) (w 0x21446b0823b0aa6 0x424226835903a6 0x13cc3d385170716 0x9542d0859910ca))))) (q (q (q (q (w 0x28043218615068a 0x1d943b789bf12aa 0x225c280801f0ece 0x40200bc5f10002) (w 0x186443b803185d6 0x25bc06480011572 0x22742808865002e 0x74c03c40178002)) (q (w 0x113406283590542 0x95400c403b889e 0x25544df8615068a 0x1dbc3218c230eca) (w 0x663b3895d130a 0xe941a289970009 0x6445489550c2a 0x5c200cc7650a2e))) (q (q (w 0x4e40eb80e900ea 0x430c82eb005e 0x26ec55c80190192 0x1843b2876f12aa) (w 0x17c455185f1002e 0x3024128889c802f 0x5e2f880170002 0x1b7421a808d0919)) (q (w 0x5c00887668033 0x24c07a40118be2 0x22c4b0401781be 0x1bc07b80d703ee) (w 0x74c13a803b0cf2 0x16840a982eb03d2 0x18641d283590b32 0x113c22686151572)))) (q (q (q (w 0x1c3c384877d13a2 0x7c02580170862 0x145c06f80010092 0x18640188152805f) (w 0x5c387877d1572 0x1b406f802f0192 0x1b2017c0110146 0xbc018c2bb17b6)) (q (w 0x82017c01101be 0xd1430a83a50b42 0x1b745ea80cc8043 0x1dfc3be86ff19ae) (w 0x5ac22680270042 0x2be4020816f0096 0x12a406f879b0a2e 0x40248017050e))) (q (q (w 0x37c03680a30062 0x62008c011005e 0x268c4b8801792ba 0x6625481af068a) (w 0xa010c6430101 0x23dc16689ad02e6 0x46c00781a902f6 0x16ac2818577024e)) (q (w 0xe008801f0b12 0x2554001829f0c31 0x351a017c5f50eca 0x25543b38619174a) (w 0xbe01785f50eca 0x7c04c8003176d 0xe01784e90022 0x5fc017c17300b9)))))))) (q (q (q (q (q (q (w 0x5cc0d2402d805a 0x85c005805d027a 0xb341688117061a 0xc6095827511ee) (w 0xe60ac81170071 0x17a018c11b0062 0x45c480403b8776 0x266c1798be70232)) (q (w 0xf600880030062 0x2b412f8bad04d1 0x1a3c60082d70502 0x1d9c4df895d1386) (w 0x221401d85f11182 0x401e87c31146 0x4400180310ab6 0x85c01b4003803e))) (q (q (w 0xb608d88f7005a 0xb3c10b802f0c21 0x6ac592402f91ee 0xb401789ad0432) (w 0x162408d88f7022e 0x4401c8011003e 0x8140d8870e805b 0x54c30c80d50efa)) (q (w 0x442c48093005a 0xb600180df003e 0xbe018803b02a5 0xbcc01780430575) (w 0xb4018815301be 0xe008801f0006 0x1d944aa82511795 0x95c558402d8bea)))) (q (q (q (w 0xb841a7826902f2 0x2b401a897500a2 0x28942548767016a 0xb43e188a3001a) (w 0x31ec244400d8ab6 0x10c436e84ef010e 0x19c4d284a90efa 0x400680df0092)) (q (w 0xc00f80110b12 0x255400c8252801b 0x66254876502ce 0xc9c07682dd03cd) (w 0x265c4e3800b112e 0x144288d6107da 0x156c28b83bb001e 0x1d944aa876d0d3a))) (q (q (w 0xbac2fa876f0c86 0x2ea446a400584ea 0x18541d28619000a 0x156c00c8877068a) (w 0x17d43b289551572 0xc00f80110b12 0x5a002c001001a 0x10cc1a38cd50452)) (q (w 0x99c530800b92ba 0x190c04087c31386 0x10cc51280ad0ede 0x1d9c4ae88a30952) (w 0xc00080050bea 0x13c40d9892c800b 0x139c5f682530242 0x1c941a283a5185e))))) (q (q (q (q (w 0x1c044ae8955121a 0x3e2548bd50df6 0x2e4ae8c510015 0x12bc37d81690299) (w 0xcc193829b008e 0x1c9461784e709c6 0xe9430c800b0da2 0x5e15c84a9068a)) (q (w 0x1df43c180210015 0x12a415c8275002e 0xeec011877c8017 0x2c0a9805f1572) (w 0x37c3cd855b001e 0xc00680050092 0xe000801f0022 0x1bec01280150035))) (q (q (w 0x199456486c70e8a 0x4c51240058f36 0x13dc27a84af0d1e 0x1d9c38789c312ba) (w 0x71444e400b8bea 0x1d94001889f003a 0xaa006c0010bea 0x2e00680030016)) (q (w 0x2e241d381ef15b5 0x3ac6cb83ff126e 0x26c03582090396 0x14fc12385e70bd2) (w 0x18c19f80a7023e 0x2f542198435091a 0xac254895d0dba 0xa2407080aa801b)))) (q (q (q (w 0x3e03381cb0812 0x240de82d70339 0x3c03481d902a6 0x40148af70092) (w 0xbac05185b30252 0x2c00e806d1316 0x8d405040098006 0x138c2088009057a)) (q (w 0x10400686b90e4a 0x16cc57b812915f2 0x12a4032801d1316 0xac00580010092) (w 0x2c03240098006 0x2465982ba801b 0xc006801d00da 0x36c003400f8016))) (q (q (w 0x25dc1a781370d1e 0x17943c5873f0e8e 0x1e6c03381c70cba 0xaec25487df09e2) (w 0x1412682c6800f 0x113c0a9807705ae 0xa1457c893b004e 0x1e6c143807f0096)) (q (w 0x2415d84f10952 0x3400e806d0052 0x3c39280810e12 0x402480030056) (w 0x1ae439280070016 0x74014806d001e 0xc0158009001a 0x580010092)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  intro h25 h26 h28 h32 h41 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h81 h90 h97 h114 h122 h123 h125 h126 h128
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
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
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3979,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1002,(R u71 Z1994 71),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4086 u56 56),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R Z2272 u112 112),Z3437⟩,⟨(R (R Z552 u28 28) u44 44),Z1546,(R u57 Z2506 57),Z3712⟩,⟨(R u71 Z730 71),Z1800,Z2753,Z3884⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z1057,(R Z2061 u112 112),Z3257⟩,⟨⟨(R u65 Z411 65),Z4120,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1371 u123 123),(R Z2326 u125 125),Z3515⟩,⟨Z590,(R Z1585 u96 96),(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨(R u1 Z811 1),Z1843,Z2820,Z3912⟩⟩,⟨⟨⟨Z190,Z4026,Z190,Z190⟩,(R u7 Z1113 7),(R Z2164 u122 122),Z3335⟩,⟨⟨(R Z472 u90 90),Z4157,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1456,(R u126 Z2365 126),Z3579⟩,⟨(R u6 Z642 6),Z1695,Z2680,Z3801⟩,⟨Z907,(R (R Z1900 u69 69) u97 97),Z2845,Z3934⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4063,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),(R Z2217 u123 123),Z3384⟩,⟨Z504,(R u32 (R u26 Z1492 26) 32),(R u48 Z2450 48),Z3642⟩,⟨Z686,Z1752,(R Z2722 u61 61),Z3841⟩,⟨Z952,(R u70 Z1946 70),(R Z2910 u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R u71 Z2002 71),(R u126 Z3204 126)⟩,⟨⟨Z368,Z4103,Z368,Z368⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3445⟩,⟨Z560,Z1560,(R u50 Z2548 50),Z3718⟩,⟨(R u32 Z745 32),(R (R Z1820 u44 44) u52 52),(R u126 Z2781 126),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4008 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1076 6),(R u121 Z2102 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u26 Z424 26),Z4127,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1409,(R u48 Z2330 48),Z3548⟩,⟨(R Z602 u5 5),(R u32 Z1601 32),Z2624,Z3762⟩,⟨(R u50 Z849 50),Z1849,(R Z2829 u56 56),Z3918⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4031,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),(R Z2169 u122 122),Z3351⟩,⟨⟨Z478,(R Z4162 u56 56),Z478,Z478⟩,Z1468,Z2419,Z3596⟩,⟨(R u6 Z651 6),Z1704,Z2690,Z3810⟩,⟨Z919,(R u6 Z1915 6),Z2850,Z3941⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4068,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1174 32),Z2251,Z3390⟩,⟨Z512,(R (R Z1528 u90 90) u96 96),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3652⟩,⟨(R u7 Z697 7),Z1763,Z2730,Z3860⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1951 70),(R u121 Z2943 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3992,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),Z2011,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4109 u56 56),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1349,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3500⟩,⟨Z569,Z1575,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3724⟩,⟨(R u48 (R u32 Z755 32) 48),Z1827,(R u126 Z2788 126),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4014,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1095 70),Z2135,Z3320⟩,⟨⟨Z434,Z4134,Z434,Z434⟩,(R (R Z1422 u90 90) u96 96),Z2336,Z3568⟩,⟨Z619,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2636,Z3778⟩,⟨(R u50 (R u26 Z860 26) 50),Z1860,Z2836,Z3922⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4037,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1142 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3359⟩,⟨Z487,(R Z1479 u125 125),Z2424,Z3615⟩,⟨(R u70 Z667 70),Z1715,(R Z2694 u114 114),Z3824⟩,⟨Z929,(R u6 Z1923 6),Z2886,Z3945⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4074,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),Z2258,Z3415⟩,⟨Z522,(R u32 Z1537 32),(R u57 (R u50 Z2490 50) 57),Z3670⟩,⟨(R u71 Z714 71),Z1778,Z2739,Z3864⟩,⟨Z985,(R u7 Z1965 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3996,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,(R Z2034 u56 56),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z403 65),Z4114,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1356,Z2315,Z3509⟩,⟨Z577,(R Z1581 u96 96),Z2606,Z3739⟩,⟨(R (R Z791 u96 96) u112 112),Z1834,Z2806,Z3906⟩⟩,⟨⟨⟨Z164,Z4020,Z164,Z164⟩,(R u70 Z1102 70),(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨⟨Z451,Z4139,Z451,Z451⟩,Z1428,Z2360,Z3574⟩,⟨(R Z628 u69 69),(R u1 Z1656 1),(R Z2645 u123 123),Z3784⟩,⟨Z900,(R Z1876 u5 5),Z2840,Z3930⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4043,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z2201,Z3376⟩,⟨Z496,(R u32 Z1483 32),(R Z2430 u112 112),Z3619⟩,⟨(R u70 Z674 70),Z1746,(R Z2699 u114 114),Z3835⟩,⟨(R Z945 u81 81),(R u70 Z1938 70),(R Z2906 u128 128),Z3951⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4080,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1261 121),Z2265,Z3427⟩,⟨Z528,(R u32 Z1541 32),(R u57 Z2499 57),Z3696⟩,⟨(R u71 Z723 71),(R Z1795 u97 97),(R Z2748 u125 125),Z3880⟩,⟨Z998,(R u7 Z1977 7),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,(R u71 Z1997 71),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4087,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R Z2274 u112 112),Z3439⟩,⟨(R (R Z553 u28 28) u44 44),Z1547,(R u121 Z2525 121),Z3713⟩,⟨(R u71 Z732 71),Z1803,(R u50 Z2759 50),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),(R u121 Z2093 121),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z412 65),Z4122,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1372 u123 123),(R Z2327 u125 125),Z3522⟩,⟨Z596,(R u32 Z1589 32),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨(R Z814 u25 25),Z1846,Z2821,Z3915⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4027,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R Z2166 u122 122),Z3337⟩,⟨⟨(R Z473 u90 90),(R Z4158 u56 56),(R Z473 u90 90),(R Z473 u90 90)⟩,Z1457,(R u126 Z2372 126),Z3589⟩,⟨(R u6 Z644 6),(R u50 Z1696 50),Z2681,Z3803⟩,⟨Z909,(R (R Z1901 u69 69) u97 97),Z2846,Z3937⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4065,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,(R Z2219 u123 123),Z3385⟩,⟨Z506,(R u32 (R u26 Z1493 26) 32),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3644⟩,⟨(R u7 Z688 7),Z1754,(R Z2726 u61 61),Z3854⟩,⟨Z954,(R u70 Z1947 70),(R Z2911 u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,(R u71 Z2003 71),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z370 1),Z4104,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R Z2298 u41 41) u47 47),Z3446⟩,⟨Z561,Z1571,(R u50 Z2551 50),Z3719⟩,⟨(R u48 Z746 48),(R (R Z1823 u44 44) u52 52),Z2782,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),(R u121 Z2106 121),Z3317⟩,⟨⟨Z425,(R Z4128 u56 56),Z425,Z425⟩,Z1410,(R u48 Z2331 48),Z3563⟩,⟨Z612,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2626,Z3763⟩,⟨(R u50 (R u26 Z854 26) 50),Z1850,Z2833,Z3919⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4033,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1129 7),Z2170,Z3352⟩,⟨⟨Z480,(R Z4164 u56 56),Z480,Z480⟩,(R Z1476 u125 125),Z2420,Z3611⟩,⟨(R u6 Z653 6),(R u50 Z1705 50),Z2691,Z3816⟩,⟨Z921,(R u6 Z1918 6),Z2855,Z3942⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4071,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1186 u56 56),Z2252,Z3408⟩,⟨Z516,Z1534,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3654⟩,⟨(R u7 Z700 7),Z1768,Z2732,Z3861⟩,⟨(R (R Z976 u28 28) u52 52),Z1952,(R u121 Z2944 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3993,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,(R u48 Z2013 48),Z3211⟩,⟨⟨(R u65 Z396 65),Z4110,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1350,Z2303,Z3501⟩,⟨Z574,Z1576,(R (R u50 Z2566 50) u58 58),Z3733⟩,⟨(R u48 (R u32 Z758 32) 48),Z1830,(R u126 Z2793 126),Z3903⟩⟩,⟨⟨⟨Z161,Z4015,Z161,Z161⟩,(R u70 Z1097 70),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3321⟩,⟨⟨(R u26 Z437 26),Z4135,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1423 u90 90) u96 96),(R u48 Z2340 48),Z3569⟩,⟨Z622,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2641 u123 123),Z3780⟩,⟨(R u50 (R u26 Z863 26) 50),Z1866,Z2837,Z3927⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4038,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1144 71),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3372⟩,⟨Z490,(R Z1480 u125 125),Z2425,Z3616⟩,⟨(R u70 Z668 70),Z1730,(R Z2695 u114 114),Z3825⟩,⟨Z931,(R u6 Z1924 6),Z2888,Z3946⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4076,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1213 u96 96),Z2259,Z3417⟩,⟨Z525,(R u32 Z1538 32),(R u57 (R u50 Z2493 50) 57),Z3689⟩,⟨(R u71 Z717 71),Z1780,Z2742,Z3866⟩,⟨Z986,(R u7 Z1968 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3997,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1051 u69 69) u81 81),Z2043,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4117,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1359,Z2317,Z3510⟩,⟨Z578,(R Z1582 u96 96),Z2613,Z3741⟩,⟨(R u1 Z795 1),Z1836,Z2817,Z3909⟩⟩,⟨⟨⟨Z187,Z4021,Z187,Z187⟩,(R u70 Z1103 70),Z2150,Z3328⟩,⟨⟨Z454,Z4153,Z454,Z454⟩,(R (R Z1450 u25 25) u61 61),(R u126 Z2361 126),Z3575⟩,⟨Z633,(R u1 Z1659 1),(R Z2646 u123 123),Z3786⟩,⟨Z902,Z1880,Z2841,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4044 u56 56),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2203,Z3378⟩,⟨Z500,(R u32 Z1484 32),(R Z2431 u112 112),Z3620⟩,⟨(R u70 Z676 70),Z1748,Z2700,Z3837⟩,⟨(R Z947 u81 81),(R u70 Z1940 70),(R Z2907 u128 128),Z3952⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4081,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1263 u81 81) u90 90),Z2269,Z3432⟩,⟨Z529,(R u32 Z1543 32),(R u57 Z2502 57),Z3707⟩,⟨(R u71 Z726 71),(R Z1796 u97 97),(R Z2750 u125 125),Z3881⟩,⟨Z999,(R u71 Z1988 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3981,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1004,(R u71 Z1999 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4089,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2275 u112 112),Z3441⟩,⟨Z556,Z1549,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3715⟩,⟨Z735,Z1806,(R u50 Z2760 50),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),(R u121 Z2096 121),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z417,Z4123,Z417,Z417⟩,(R Z1373 u123 123),(R Z2328 u125 125),Z3524⟩,⟨Z599,(R u32 Z1590 32),Z2621,Z3759⟩,⟨Z845,Z1847,Z2823,Z3916⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4028 u56 56),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R Z2167 u122 122),Z3339⟩,⟨⟨Z474,Z4159,Z474,Z474⟩,Z1462,(R u126 Z2374 126),Z3591⟩,⟨(R u6 Z648 6),Z1698,Z2682,Z3805⟩,⟨Z913,Z1905,Z2847,Z3938⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4066,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,(R Z2220 u123 123),Z3386⟩,⟨Z507,(R u126 Z1516 126),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3645⟩,⟨(R u7 Z691 7),Z1757,Z2727,Z3858⟩,⟨Z957,(R u70 Z1949 70),(R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3988,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1022,(R u71 Z2004 71),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z373 1),Z4107,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3462⟩,⟨Z562,Z1572,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3721⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1824 u44 44) u52 52),Z2783,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R u121 Z2109 121),Z3318⟩,⟨⟨(R u26 Z431 26),Z4129,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1411,(R u48 Z2333 48),Z3564⟩,⟨Z616,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2627,Z3775⟩,⟨(R u26 Z856 26),Z1851,Z2834,Z3920⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4034,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1130 7),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3353⟩,⟨⟨Z481,Z4166,Z481,Z481⟩,(R Z1477 u125 125),Z2421,Z3613⟩,⟨(R u70 Z661 70),(R u50 Z1707 50),Z2692,Z3817⟩,⟨Z923,(R u6 Z1920 6),Z2856,Z3943⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4072,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,Z2253,Z3412⟩,⟨Z519,(R u32 Z1535 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3656⟩,⟨(R u7 Z703 7),Z1769,Z2733,Z3862⟩,⟨(R (R Z977 u28 28) u52 52),Z1958,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3994,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R u48 Z2016 48),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4112,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1353,Z2304,Z3505⟩,⟨Z575,Z1578,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3735⟩,⟨(R (R Z789 u96 96) u112 112),Z1832,(R u126 Z2794 126),Z3904⟩⟩,⟨⟨⟨Z162,Z4017,Z162,Z162⟩,(R u70 Z1099 70),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3322⟩,⟨⟨(R u26 Z440 26),(R Z4136 u56 56),(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R Z1424 u90 90) u96 96),(R u48 Z2342 48),Z3570⟩,⟨Z625,(R u1 Z1644 1),(R Z2642 u123 123),Z3782⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),Z1869,Z2838,Z3928⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4039,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1146 71),Z2197,Z3373⟩,⟨Z493,Z1481,Z2427,Z3617⟩,⟨(R u70 Z670 70),(R (R Z1742 u97 97) u114 114),(R Z2696 u114 114),Z3830⟩,⟨Z933,(R u6 Z1925 6),Z2889,Z3949⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4078,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1255 121),Z2263,Z3424⟩,⟨Z526,(R u32 Z1539 32),(R u57 (R u50 Z2496 50) 57),Z3690⟩,⟨(R u71 Z720 71),Z1789,Z2745,Z3868⟩,⟨Z988,(R u7 Z1971 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3971 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3998,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1053 u69 69) u81 81),Z2049,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u65 Z408 65),Z4118,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1365,(R Z2323 u125 125),Z3512⟩,⟨Z579,(R Z1583 u96 96),(R (R Z2615 u52 52) u59 59),Z3742⟩,⟨(R u1 Z798 1),Z1839,Z2818,Z3910⟩⟩,⟨⟨⟨Z188,Z4022,Z188,Z188⟩,Z1105,Z2156,Z3331⟩,⟨⟨Z460,(R Z4154 u56 56),Z460,Z460⟩,(R (R Z1451 u25 25) u61 61),Z2362,Z3577⟩,⟨(R u6 Z635 6),(R Z1661 u41 41),Z2678,Z3787⟩,⟨Z903,Z1886,Z2843,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4045,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z2209,Z3380⟩,⟨Z501,(R u26 Z1486 26),(R Z2432 u112 112),Z3629⟩,⟨(R u70 Z677 70),Z1749,Z2703,Z3839⟩,⟨(R Z950 u81 81),(R u70 Z1941 70),Z2908,Z3955⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4084,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u26 Z1286 26),(R Z2270 u112 112),Z3433⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1544 32),(R u57 Z2503 57),Z3708⟩,⟨(R u71 Z727 71),(R Z1798 u97 97),(R Z2751 u125 125),Z3882⟩,⟨Z1000,(R u71 Z1991 71),Z3098,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1005,(R u71 Z2000 71),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4102,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1322,Z2276,Z3443⟩,⟨Z557,Z1550,(R u50 Z2547 50),Z3716⟩,⟨Z739,Z1812,(R (R Z2777 u56 56) u62 62),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4007 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),(R u121 Z2100 121),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z421,Z4126,Z421,Z421⟩,(R Z1374 u123 123),Z2329,Z3545⟩,⟨(R Z601 u5 5),(R u32 Z1595 32),Z2623,Z3760⟩,⟨(R u26 Z847 26),Z1848,Z2824,Z3917⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4029,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R Z2168 u122 122),Z3341⟩,⟨⟨Z477,Z4161,Z477,Z477⟩,Z1465,(R Z2377 u112 112),Z3593⟩,⟨(R u6 Z650 6),(R u50 Z1701 50),Z2683,Z3806⟩,⟨Z916,(R u6 Z1909 6),Z2849,Z3940⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4067,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1168 32),(R Z2222 u123 123),Z3388⟩,⟨Z510,(R u126 Z1517 126),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3651⟩,⟨(R u7 Z694 7),Z1760,Z2729,Z3859⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1950 70),(R u121 Z2942 121),Z3960⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,(R Z1025 u5 5),Z2005,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z379 1),Z4108,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2300 u47 47) u61 61),Z3479⟩,⟨Z563,Z1573,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3722⟩,⟨(R u48 Z752 48),(R (R Z1825 u44 44) u52 52),(R u126 Z2787 126),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4013,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1093 70),Z2117,Z3319⟩,⟨⟨(R u26 Z433 26),Z4131,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1421,Z2334,Z3566⟩,⟨Z618,(R (R u32 Z1611 32) u64 64),Z2632,Z3776⟩,⟨(R u50 Z858 50),Z1852,Z2835,Z3921⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4036,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3355⟩,⟨Z484,(R Z1478 u125 125),Z2422,Z3614⟩,⟨(R u70 Z664 70),(R u50 Z1710 50),Z2693,Z3823⟩,⟨Z924,(R u6 Z1921 6),Z2858,Z3944⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4073 u56 56),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z2257,Z3413⟩,⟨Z521,(R u32 Z1536 32),Z2488,Z3665⟩,⟨(R Z709 u47 47),Z1777,Z2738,Z3863⟩,⟨Z983,(R u7 Z1962 7),Z3052,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3995,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,(R u48 Z2022 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z402 65),Z4113,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1354,Z2306,Z3508⟩,⟨Z576,Z1579,Z2594,Z3737⟩,⟨(R (R Z790 u96 96) u112 112),Z1833,(R Z2802 u114 114),Z3905⟩⟩,⟨⟨⟨Z163,Z4018,Z163,Z163⟩,(R u70 Z1100 70),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3323⟩,⟨⟨Z443,Z4137,Z443,Z443⟩,(R (R Z1427 u90 90) u96 96),(R Z2354 u62 62),Z3572⟩,⟨(R Z627 u69 69),(R u1 Z1653 1),(R Z2644 u123 123),Z3783⟩,⟨Z898,(R Z1875 u5 5),Z2839,Z3929⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4042,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z2200,Z3375⟩,⟨Z495,(R u32 (R u26 Z1482 26) 32),(R Z2429 u112 112),Z3618⟩,⟨(R u70 Z673 70),(R (R Z1744 u97 97) u114 114),(R Z2697 u114 114),Z3833⟩,⟨Z942,(R u70 Z1935 70),Z2897,Z3950⟩⟩,⟨⟨⟨Z315,Z4079,Z315,Z315⟩,(R u121 Z1258 121),Z2264,Z3425⟩,⟨Z527,(R u32 Z1540 32),(R u57 (R u50 Z2497 50) 57),Z3692⟩,⟨(R u71 Z721 71),(R Z1794 u97 97),(R Z2747 u125 125),Z3875⟩,⟨Z994,(R u7 Z1974 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3972 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4003,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1055 u69 69) u81 81),(R Z2059 u112 112),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u65 Z409 65),(R Z4119 u56 56),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1370 u123 123),(R Z2325 u125 125),Z3514⟩,⟨Z580,(R Z1584 u96 96),(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨(R u1 Z808 1),Z1840,Z2819,Z3911⟩⟩,⟨⟨⟨Z189,Z4023,Z189,Z189⟩,Z1110,Z2161,Z3333⟩,⟨⟨(R Z468 u90 90),Z4155,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1455,(R u126 Z2363 126),Z3578⟩,⟨(R u6 Z638 6),Z1693,Z2679,Z3789⟩,⟨Z905,Z1892,Z2844,Z3933⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4047,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),Z2214,Z3382⟩,⟨Z503,(R u26 Z1487 26),(R Z2433 u112 112),Z3632⟩,⟨(R u70 Z679 70),Z1751,(R Z2721 u61 61),Z3840⟩,⟨Z951,(R u70 Z1944 70),(R Z2909 u128 128),Z3956⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4085,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R Z2271 u112 112),Z3434⟩,⟨(R (R Z551 u28 28) u44 44),Z1545,(R u57 Z2505 57),Z3710⟩,⟨(R u71 Z729 71),Z1799,(R Z2752 u125 125),Z3883⟩,⟨Z1001,(R u71 Z1993 71),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
