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
private def s2108305 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119860995244116) (lf 286725) (lf 286725)) (lf 3288703013) (lf 990910679573102740) (lf 3211535)) (node (lf 1319057) (lf 136901614297241) (lf 122610245099727) (lf 3162443)) (node (lf 7969822186296669536392) (lf 175925887369248) (lf 136905372803241) (lf 3441023)) (node (lf 2617548835) (lf 119860593524939) (lf 16175145169) (lf 11275477032))) (node (node (node (lf 1105927) (lf 139652607492186) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 119311441764505) (lf 3522841)) (node (lf 1677893651) (lf 105015911276715) (lf 23622975520) (lf 3359067)) (node (lf 120409073868947) (lf 1630279) (lf 131407411962059) (lf 12483338298)) (node (lf 30239724216359) (lf 15906480325) (lf 16711884985) (lf 16644186232))) (node (node (lf 7379454313395251101828) (lf 1450033) (lf 1558296054712582170) (lf 3375413)) (node (lf 47832447000599) (lf 103916332482716) (lf 7315431461) (lf 3457381)) (node (lf 12684861589) (lf 1035945575462789254) (lf 15906726093) (lf 17046683653)) (node (lf 1384489) (lf 16040714439) (lf 140203706269886) (lf 119858042454056))) (node (node (lf 1302673) (lf 20670021652) (lf 1810525) (lf 3350935)) (node (lf 6715326495144419672198) (lf 105015911309471) (lf 131407277777095) (lf 3506547)) (node (lf 12819095707) (lf 128107668906181) (lf 132507192090799) (lf 14228185172)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 3449251) (lf 109963645616186)))) (node (node (node (node (lf 1204357) (lf 136353669906516) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 188022327394326) (lf 3326223)) (node (lf 1543675923) (lf 136351858475160) (lf 140202699612319) (lf 3342673)) (node (lf 50031738724379) (lf 6644392003) (lf 1117024664621465768) (lf 1105925)) (node (lf 10699552938607316860963) (lf 5436448837) (lf 1859763) (lf 13422960712))) (node (node (node (lf 581639) (lf 139653412798566) (lf 581639) (lf 581639)) (lf 7449600047) (lf 136903762026697) (lf 3277083)) (node (lf 5704491029) (lf 855787295844221082) (lf 876643) (lf 3539291)) (node (lf 1946378261) (lf 56630151028807) (lf 1071986469458690250) (lf 14362001413)) (node (lf 56628540137507) (lf 5436465223) (lf 1941693) (lf 102264782405656))) (node (node (lf 9887797121271134814212) (lf 97318524526761) (lf 122610379350171) (lf 3506485)) (node (lf 84023517438318590189256710) (lf 4228341791) (lf 1603340847549022244) (lf 3457383)) (node (lf 1302559) (lf 44535120453641) (lf 1080994218401956012) (lf 1187975)) (node (lf 1333088032240467976) (lf 5436465229) (lf 2040049) (lf 136350717116456))) (node (node (lf 1433735) (lf 170428463505446) (lf 51133398294605) (lf 3473729)) (node (lf 18143619768341) (lf 140200551833775) (lf 1071984270166999238) (lf 3408249)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 140203773485287) (lf 15435874311)) (node (lf 1400875) (lf 51132995510293) (lf 3383707) (lf 126456320278586)))) (node (node (node (node (lf 73733) (lf 128657222615126) (lf 73733) (lf 73733)) (lf 15906218155) (lf 122609976533143) (lf 3277077)) (node (lf 10403094675) (lf 1414164371881812010) (lf 1004422578034032798) (lf 3473749)) (node (lf 10404368998033204142098) (lf 5704818755) (lf 1925227) (lf 1089553)) (node (lf 3020234789) (lf 7315497029) (lf 3080313) (lf 14630920282))) (node (node (node (lf 1630343) (lf 16644964472) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 1117012018962530504) (lf 3227943)) (node (lf 117108525703317) (lf 1548349) (lf 6913024067) (lf 3375457)) (node (lf 4093878293) (lf 56630687948871) (lf 1071985919098699946) (lf 15435874309)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 25636626542) (lf 126454038577176))) (node (node (lf 1286277) (lf 1080961229026328720) (lf 122610245066907) (lf 3424567)) (node (lf 118207768879251) (lf 8523341879) (lf 61029808136231) (lf 3342701)) (node (lf 4228112411) (lf 1477224663142154248) (lf 69826438324303) (lf 11275395112)) (node (lf 97318121824393) (lf 132505178595529) (lf 3195139) (lf 116560447045686))) (node (node (lf 1695919) (lf 105015642742935) (lf 121510733455565) (lf 3490115)) (node (lf 1261025489527668744) (lf 1144019320927797406) (lf 1071983720075411622) (lf 3506553)) (node (lf 2214846489) (lf 8560262142083443753096) (lf 140203773485231) (lf 1966087)) (node (lf 102816082665643) (lf 1531274456545656852) (lf 3260681) (lf 139650460008506)))) (node (node (node (node (lf 1122437) (lf 126458467762266) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 999917878962077846) (lf 3375385)) (node (lf 12013756563) (lf 105016045559963) (lf 6241787937) (lf 3424599)) (node (lf 120409073885339) (lf 117111747322053) (lf 13355938164155175485482) (lf 11274616837)) (node (lf 11275640964) (lf 14832738507) (lf 3080313) (lf 15704662122))) (node (node (lf 79791760605864921497911300) (lf 12819226791) (lf 1117012018828214424) (lf 3506473)) (node (lf 1237015) (lf 499757) (lf 15772475619) (lf 3514795)) (node (lf 12684861595) (lf 127008023060679) (lf 1639370194860736556) (lf 1966085)) (node (lf 127005875364007) (lf 13893198023) (lf 210015244632126) (lf 100066832859176))) (node (node (lf 1679517) (lf 12282388627) (lf 999920078253867162) (lf 3391803)) (node (lf 100615985488019) (lf 34638576148511) (lf 1612349146650951718) (lf 3482023)) (node (lf 10805829783) (lf 114912455614601) (lf 13503516619794991923246) (lf 12483354682)) (node (lf 128105521225897) (lf 1080978823360086160) (lf 3260675) (lf 128655075131446))) (node (node (lf 270353) (lf 855785096552431766) (lf 14832853149) (lf 3227975)) (node (lf 119309428007063) (lf 175926021685296) (lf 136904835915977) (lf 3416479)) (node (lf 270361) (lf 12175328519692063703115) (lf 9372026984762365821102) (lf 17046683655)) (node (lf 102266259734699) (lf 990910679573217476) (lf 3260685) (lf 16107765832))))) (node (node (node (node (node (lf 286739) (lf 126458065109076) (lf 286739) (lf 286739)) (lf 7315267629) (lf 1761367) (lf 3244303)) (node (lf 1450129) (lf 136901614182553) (lf 140202699612375) (lf 3342667)) (node (lf 7969822190145161576584) (lf 4765294659) (lf 132506789159081) (lf 3473791)) (node (lf 2885984291) (lf 128656686547147) (lf 8892402629997261095088) (lf 12215001142))) (node (node (node (lf 73735) (lf 128658296356966) (lf 73735) (lf 73735)) (lf 7449485359) (lf 136903762043081) (lf 3162395)) (node (lf 5704425491) (lf 105015911276699) (lf 193520221159456) (lf 3391835)) (node (lf 837756402579759250) (lf 47833655337027) (lf 131407411962027) (lf 13422862408)) (node (lf 56628003282983) (lf 15906611405) (lf 136904835801273) (lf 17046839422))) (node (node (lf 368669) (lf 3288719401) (lf 190221619118106) (lf 3391797)) (node (lf 47832446984211) (lf 1564735) (lf 195720318304324) (lf 3539301)) (node (lf 14832345237) (lf 1035945575865442438) (lf 15906726061) (lf 17046741118)) (node (lf 26940786663461) (lf 16040845519) (lf 2089209) (lf 126455112319016))) (node (node (lf 1433745) (lf 20669825044) (lf 6241869909) (lf 3375425)) (node (lf 7895918115861830975622) (lf 140200551866551) (lf 131407143526599) (lf 3539315)) (node (lf 14966579355) (lf 119310502109321) (lf 140203907735783) (lf 14362001415)) (node (lf 8560118005452542083208) (lf 14430134419) (lf 3482023) (lf 116560715481146)))) (node (node (node (node (lf 1204359) (lf 139652204838996) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 188022327394326) (lf 3178773)) (node (lf 1812111379) (lf 136351858360472) (lf 140202699579599) (lf 3375445)) (node (lf 50031738740763) (lf 11880144576919061954627) (lf 1080992019110232232) (lf 1089543)) (node (lf 1351717) (lf 6241787981) (lf 1728691) (lf 14227767313))) (node (node (node (lf 1122439) (lf 16108044394) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 119311307448473) (lf 3408159)) (node (lf 83418980732527781374738436) (lf 855787295844155546) (lf 811075) (lf 3178845)) (node (lf 6241361947) (lf 56630687899719) (lf 1071986469458690218) (lf 14362386518)) (node (lf 56628540203047) (lf 7449747535) (lf 1810621) (lf 109961363914776))) (node (node (lf 1286289) (lf 132503030849705) (lf 121510733439179) (lf 3522869)) (node (lf 84023517546408279781031942) (lf 8523341883) (lf 195720318058532) (lf 3391851)) (node (lf 2214846487) (lf 44535120437257) (lf 1957999) (lf 10200743943)) (node (lf 1333091880732508168) (lf 5436465225) (lf 17047683312) (lf 139649252048936))) (node (node (lf 1695879) (lf 170428463505430) (lf 6241820749) (lf 3506497)) (node (lf 13745439023113) (lf 140200551833759) (lf 1071984270166999206) (lf 3424633)) (node (lf 8191210140627843104918) (lf 8560226109437932765320) (lf 131407411994831) (lf 15436144742)) (node (lf 25841543503907) (lf 186923151433796) (lf 3178761) (lf 128655343566906)))) (node (node (node (node (lf 172037) (lf 16107880534) (lf 172037) (lf 172037)) (lf 11879686309) (lf 999917878962176198) (lf 3211543)) (node (lf 12013707411) (lf 1414164371881811994) (lf 1144036915530088606) (lf 3490133)) (node (lf 87421711769747) (lf 5704851525) (lf 61030211084363) (lf 1187973)) (node (lf 3020234789) (lf 7315628109) (lf 3080313) (lf 15435874321))) (node (node (node (lf 40134926082057) (lf 17047617662) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 977398781112287384) (lf 3309863)) (node (lf 702645114753925252) (lf 499771) (lf 6913024035) (lf 3408225)) (node (lf 6241361941) (lf 98531217785703672605851654) (lf 1941613) (lf 15436128358)) (node (lf 100617059377319) (lf 14027448523) (lf 210015244632126) (lf 16107372568))) (node (node (lf 1417349) (lf 1080961229026295952) (lf 122610245001371) (lf 3506487)) (node (lf 100615985504407) (lf 8523341871) (lf 1612349146651181126) (lf 3285391)) (node (lf 4228112407) (lf 1477224663142137864) (lf 69826438324271) (lf 12214255623)) (node (lf 101716168335497) (lf 132505178579145) (lf 3219847) (lf 117659958689846))) (node (node (lf 927837191354318982) (lf 855785096552530086) (lf 14832853205) (lf 3178821)) (node (lf 119307817394327) (lf 4228358193) (lf 136905372803303) (lf 3539321)) (node (lf 270367) (lf 1663051) (lf 140203773452495) (lf 1966215)) (node (lf 129204361732267) (lf 121510599237781) (lf 3178765) (lf 119860189937736)))) (node (node (node (node (lf 1220741) (lf 128657491050586) (lf 1220741) (lf 1220741)) (lf 8707709976289488486564) (lf 999917328870719638) (lf 3408153)) (node (lf 14161240211) (lf 103916399648939) (lf 23623073872) (lf 3473751)) (node (lf 102815008776339) (lf 112163609419908) (lf 131407546245323) (lf 11275378728)) (node (lf 11544076420) (lf 15906480331) (lf 3080313) (lf 1966097))) (node (node (lf 110512261243017) (lf 16040452263) (lf 1794139) (lf 3522857)) (node (lf 47830433718291) (lf 499741) (lf 15705358563) (lf 3375461)) (node (lf 14832345243) (lf 127008023109831) (lf 16175177963) (lf 1966213)) (node (lf 819750800968704134) (lf 14966972619) (lf 17114718431) (lf 102265856147496))) (node (node (lf 1679533) (lf 12550824083) (lf 999920078253801626) (lf 3440955)) (node (lf 118208171532435) (lf 69823216705591) (lf 131407277777123) (lf 3359091)) (node (lf 12819112095) (lf 128107668906183) (lf 132507192090855) (lf 13422362631)) (node (lf 128104984289417) (lf 14430150867) (lf 3326211) (lf 16107618358))) (node (node (lf 401425) (lf 855784546461073558) (lf 14832804045) (lf 3342663)) (node (lf 6789122479188201341064) (lf 175926021685280) (lf 136904835915945) (lf 3359103)) (node (lf 88521290514576) (lf 129206509478091) (lf 9372026984762097385646) (lf 17046757502)) (node (lf 128654538801323) (lf 990910679573217428) (lf 3293453) (lf 136352864600136))))) (node (node (node (node (node (lf 548883) (lf 128657088397396) (lf 548883) (lf 548883)) (lf 4094009381) (lf 22951944262) (lf 3260687)) (node (lf 1712273) (lf 101717040758936) (lf 122610245099679) (lf 3178833)) (node (lf 7969822190145161560200) (lf 5033746499) (lf 136904835670185) (lf 3506559)) (node (lf 6644097059) (lf 1679437) (lf 3031138) (lf 12482723857))) (node (node (node (lf 188423) (lf 16108011622) (lf 188423) (lf 188423)) (lf 4228243495) (lf 119311441666201) (lf 3195163)) (node (lf 1946361877) (lf 105015911211163) (lf 1859683) (lf 3440987)) (node (lf 981871590655615122) (lf 56629748359235) (lf 131407411765419) (lf 14227767301)) (node (lf 56628540153895) (lf 8707854109071898132676) (lf 136904768684216) (lf 92369177608216))) (node (node (lf 630813) (lf 3288703017) (lf 122610379350227) (lf 3424565)) (node (lf 47832447049751) (lf 4228341815) (lf 195720318304292) (lf 3359079)) (node (lf 14832607389) (lf 1646665) (lf 16175177933) (lf 1187847)) (node (lf 26940786663433) (lf 8781650092566125297862) (lf 2089201) (lf 128654135607336))) (node (node (lf 1695889) (lf 169328817504276) (lf 6241869901) (lf 3408193)) (node (lf 7896026205551422750854) (lf 140200551866543) (lf 127008828350631) (lf 3252619)) (node (lf 12819095703) (lf 128106595131529) (lf 132507192058063) (lf 14362402902)) (node (lf 8560118009301034123400) (lf 14698569875) (lf 3514795) (lf 117660227125306)))) (node (node (node (node (lf 9798992004) (lf 119861129461846) (lf 9798992004) (lf 9798992004)) (lf 11611234469) (lf 122610110881991) (lf 3195157)) (node (lf 1812127763) (lf 1531963) (lf 140202699579551) (lf 3391829)) (node (lf 50031738707987) (lf 1613893) (lf 1117020816129196200) (lf 1106053)) (node (lf 2751766563) (lf 7315529805) (lf 15168323762) (lf 14228267092))) (node (node (node (lf 1237127) (lf 136355146301546) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 136903762026649) (lf 3391779)) (node (lf 117108257235091) (lf 846779546229620890) (lf 811043) (lf 3277149)) (node (lf 2214830101) (lf 47834057990211) (lf 1071986469458493610) (lf 14630469637)) (node (lf 88858040197222780681601030) (lf 5302214727) (lf 15839494332) (lf 116558433779736))) (node (node (lf 1417361) (lf 132503030833321) (lf 121510733439131) (lf 3359031)) (node (lf 87421443301523) (lf 4228309039) (lf 1892455) (lf 3178861)) (node (lf 4228128799) (lf 1477224663142154308) (lf 69826438324327) (lf 10201653272)) (node (lf 1333091880732491784) (lf 5436448841) (lf 3162371) (lf 102266795671606))) (node (node (lf 1433759) (lf 170427993604118) (lf 6241820701) (lf 3522881)) (node (lf 1261025489527685140) (lf 860289795624386718) (lf 1044962122311188646) (lf 3449251)) (node (lf 1318945) (lf 8560262138234951729288) (lf 131407411994799) (lf 15704342535)) (node (lf 58827831894059) (lf 186923151433748) (lf 3211529) (lf 16107651130)))) (node (node (node (node (lf 303109) (lf 136353804124246) (lf 303109) (lf 303109)) (lf 12685025453) (lf 999917878962176150) (lf 3227927)) (node (lf 10403111059) (lf 1414164371814563866) (lf 1144036915530023070) (lf 3359063)) (node (lf 102814874558611) (lf 5704884293) (lf 61030076801099) (lf 10200743941)) (node (lf 335909) (lf 14027432139) (lf 3080313) (lf 15436226662))) (node (node (node (lf 79790579942186610048679940) (lf 139654620758136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226795) (lf 1117012018962530456) (lf 3424553)) (node (lf 954848892909928580) (lf 4094124077) (lf 7181459523) (lf 3440993)) (node (lf 6241624093) (lf 118211393167559) (lf 7315742797) (lf 15704342533)) (node (lf 127005338443943) (lf 14027448519) (lf 25636626494) (lf 136349643374616))) (node (node (lf 1679493) (lf 1080961228892078224) (lf 120410684874907) (lf 3522871)) (node (lf 118208171548823) (lf 8523341855) (lf 1612349146651181094) (lf 3309935)) (node (lf 10551816850933027127318) (lf 119310502125765) (lf 69826438291535) (lf 12214919222)) (node (lf 128105521160359) (lf 941365585509941392) (lf 3227907) (lf 119858981978166))) (node (node (lf 1187857) (lf 855785096552530070) (lf 121510733455517) (lf 3162439)) (node (lf 101715094462601) (lf 4228358177) (lf 132506789404873) (lf 3187075)) (node (lf 2214830105) (lf 58829979639883) (lf 140203773452463) (lf 16643981319)) (node (lf 129205167038635) (lf 119311307415701) (lf 3195149) (lf 126457259802696)))) (node (node (node (node (lf 1351813) (lf 16107913306) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 119311441764553) (lf 3424537)) (node (lf 7748434236364146507923) (lf 103916399648923) (lf 23623073824) (lf 3490135)) (node (lf 120407194820755) (lf 116561655931012) (lf 130307900334283) (lf 12214902838)) (node (lf 1368103) (lf 14027432133) (lf 16712016089) (lf 1966225))) (node (node (lf 6198790635083801870468) (lf 16040583343) (lf 190221686366282) (lf 3309867)) (node (lf 30238650343447) (lf 12685107373) (lf 7315677253) (lf 3391845)) (node (lf 10805813397) (lf 963883583378350214) (lf 132507057873101) (lf 16643981317)) (node (lf 1035923583082487942) (lf 16040714443) (lf 17114718399) (lf 116559507521576))) (node (node (lf 918828892453732484) (lf 4093943829) (lf 990912328639266970) (lf 3522875)) (node (lf 118209782145171) (lf 96114251522628260181950494) (lf 128108608643271) (lf 3391859)) (node (lf 14966595743) (lf 119310502125705) (lf 140203907735787) (lf 13422878792)) (node (lf 6789194545579406164104) (lf 14698586323) (lf 3350935) (lf 136351656640566))) (node (node (lf 663569) (lf 101717107875993) (lf 14832803997) (lf 3424585)) (node (lf 7969714099905612644488) (lf 1441185969645944864) (lf 128108608430249) (lf 3383707)) (node (lf 88521290481808) (lf 129207314784459) (lf 16175194345) (lf 10201735192)) (node (lf 128655344107691) (lf 972894631594852500) (lf 3326221) (lf 139651399532616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107864148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 22951944214) (lf 3293455)) (node (lf 1204243) (lf 136351858475176) (lf 140202699612367) (lf 3211601)) (node (lf 1269787) (lf 6644359235) (lf 1117024664621465800) (lf 3539327)) (node (lf 6644129827) (lf 5436448843) (lf 1859795) (lf 12483436602))) (node (node (node (lf 319495) (lf 136354877866086) (lf 319495) (lf 319495)) (lf 7449468967) (lf 136903762043033) (lf 3244315)) (node (lf 5704458261) (lf 855787295844221098) (lf 843875) (lf 3490139)) (node (lf 2214830107) (lf 47834058006599) (lf 129207851638955) (lf 14228168788)) (node (lf 30239724199971) (lf 1695823) (lf 1941725) (lf 100065759117336))) (node (node (lf 630829) (lf 11215841098488869093392) (lf 122610379350219) (lf 3473717)) (node (lf 84022336846697872777953286) (lf 4228341807) (lf 195719646969892) (lf 3424615)) (node (lf 8117414157133615939732) (lf 44535120453701) (lf 16175177901) (lf 1105937)) (node (lf 1333091880732508196) (lf 1712209) (lf 17114800369) (lf 16107503656))) (node (node (lf 1302663) (lf 1499191) (lf 6241869853) (lf 3440961)) (node (lf 1253401) (lf 140200551866527) (lf 131407143297191) (lf 3375481)) (node (lf 14966579351) (lf 8560262142083443769540) (lf 132507192058031) (lf 14630838362)) (node (lf 8560118009301034107016) (lf 1744981) (lf 3547567) (lf 119859250413626)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 122610110881943) (lf 3227925)) (node (lf 10134659219) (lf 11584834534455803985946) (lf 1144036915530088654) (lf 3424597)) (node (lf 10404224882845128286226) (lf 46734412128323) (lf 1117024664621220008) (lf 1187845)) (node (lf 303139) (lf 6241755205) (lf 2039929) (lf 14362484822))) (node (node (node (lf 1368199) (lf 139653681234026) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 136903761928345) (lf 3211559)) (node (lf 117108525670547) (lf 855786745484361882) (lf 7181492323) (lf 3318163)) (node (lf 6241394717) (lf 56630687883331) (lf 1062978719843958954) (lf 14630821978)) (node (lf 88859811084653856798556166) (lf 7449731147) (lf 2089087) (lf 119856968712216))) (node (node (lf 1679505) (lf 797232803100295312) (lf 121510733373595) (lf 3408183)) (node (lf 100615582834835) (lf 4228309023) (lf 61029808365639) (lf 3309933)) (node (lf 2080595991) (lf 1477220814650114056) (lf 61030076833839) (lf 11274616839)) (node (lf 101716705222823) (lf 12396576851988690042896) (lf 3187075) (lf 109963377180726))) (node (node (lf 1695903) (lf 105015777091751) (lf 12839352759550854397980) (lf 3547567)) (node (lf 1261025489527685128) (lf 1144019321196232862) (lf 1071984270166769830) (lf 3473785)) (node (lf 2214846489) (lf 8560262142083443769480) (lf 140203773485263) (lf 15704580202)) (node (lf 10994520702001000833058) (lf 186922681532436) (lf 3227913) (lf 136351925076026)))) (node (node (node (node (lf 565253) (lf 139652339056726) (lf 565253) (lf 565253)) (lf 12684992677) (lf 972895731106496662) (lf 3277079)) (node (lf 12013723795) (lf 105016045559979) (lf 1144036915261587614) (lf 3408215)) (node (lf 120407060603027) (lf 97926090784102505085681668) (lf 13355938164705535475754) (lf 10201636888)) (node (lf 368677) (lf 13758980293) (lf 3080313) (lf 15704342545))) (node (node (lf 79791760533807327459983364) (lf 16040452267) (lf 1117012018962432152) (lf 3457321)) (node (lf 954848893111279748) (lf 4094124061) (lf 7181459491) (lf 3490145)) (node (lf 10537361557) (lf 127007486189767) (lf 7315742765) (lf 15704563818)) (node (lf 127005875314855) (lf 14966989007) (lf 210015244632126) (lf 139648178307096))) (node (node (lf 1417373) (lf 12550856883) (lf 999920078253867210) (lf 3359035)) (node (lf 118209782161559) (lf 34638576148527) (lf 1612345298024710182) (lf 3342703)) (node (lf 10805829787) (lf 128106595147973) (lf 69826438291503) (lf 12482723847)) (node (lf 101716705222821) (lf 1080978823360118928) (lf 3252619) (lf 126456051843126))) (node (node (lf 139273) (lf 828762948696850582) (lf 14832853197) (lf 3211591)) (node (lf 119307280507017) (lf 4228259873) (lf 132506789404841) (lf 3219847)) (node (lf 270365) (lf 58829979607107) (lf 8855513644349823500462) (lf 16644104312)) (node (lf 129205167055019) (lf 121510330671253) (lf 3244301) (lf 128656283091016)))) (node (node (node (node (lf 1613957) (lf 136354072559706) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 136903762043093) (lf 3490073)) (node (lf 1220629) (lf 103916399583387) (lf 193520221159456) (lf 3539287)) (node (lf 120409073901723) (lf 116561924366468) (lf 130307900334251) (lf 12482723845)) (node (lf 56627600613411) (lf 14832738501) (lf 16712016057) (lf 16643981329))) (node (node (lf 7379382255801213173892) (lf 8781505959783715651750) (lf 190221686366234) (lf 3178801)) (node (lf 47830836387863) (lf 12685107357) (lf 7315677221) (lf 3424613)) (node (lf 12684894365) (lf 1035941177416278150) (lf 132507057873069) (lf 16644087928)) (node (lf 1035927981531652230) (lf 14966972615) (lf 17114587327) (lf 117659019165736))) (node (node (lf 9961593105864873607174) (lf 20670021668) (lf 999919527894007962) (lf 3309887)) (node (lf 118209782210711) (lf 105015911309487) (lf 128108608643239) (lf 3424627)) (node (lf 10671579287) (lf 119311039013061) (lf 132507192090831) (lf 14227767303)) (node (lf 8560118009301034123428) (lf 14295916691) (lf 3416479) (lf 139650191573046))) (node (node (lf 1187977) (lf 136901614297257) (lf 995415378645057692) (lf 3457353)) (node (lf 7969822190145161576596) (lf 175926021586976) (lf 136905372803273) (lf 3408255)) (node (lf 88521156264080) (lf 129207314800843) (lf 16175177961) (lf 11274616849)) (node (lf 1417261) (lf 990909030104334484) (lf 3162383) (lf 117661971955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a41bc4e504f5 0x1bf4373483981ae 0x20ee2c285930db6 0x180241ec60100bd) (w 0x1c02f85d10dee 0x21060d481ab107f 0x115a421c3390825 0x172422c37f090e)) (q (w 0x1a12423c5430a82 0x1b9c2c848498dea 0x1a54426c5e91097 0x17fa428c405109f) (w 0x1bf432648499092 0x9a442ac6e710a7 0x1bd42f948578b2e 0x1c42cc0490b9a))) (q (q (w 0x21762e6800690b7 0x17d242fc5cf0146 0x1804430c0490ba6 0x218e12d800c8c03) (w 0x172432c2bf108d 0x65c42c486788ee 0x17a43454859800e 0x21ae25c858c90d3)) (q (w 0x9a2436c8690d29 0x304135486f834a 0x21ce2f186c090e3 0x170243ac12108b1) (w 0x1b2243bc2e7091a 0x30c42048798db2 0x1be4374487b818a 0xaaa43fc6bd10fb)))) (q (q (q (w 0xa7422c488183e2 0x8f4039429d8b16 0x3a413548838782 0x198c328826105f6) (w 0x1c042f485e10c82 0x107c20a40e98df6 0x12ac003488587b6 0x13122e9c5d30ba2)) (q (w 0xc4c2634887894e 0x21f643e86429113 0x107420b488b8b2e 0xcc4202488d87b6) (w 0x19e63728678911f 0x1a64448c6ed0e01 0x225619c888c9127 0x225e00a801304c5))) (q (q (w 0x226627a856309dd 0x32318c6e50c61 0x129c263489b84b2 0x1ba42ef86bd113b) (w 0x2286241841a913f 0x1bea451c87f0b2d 0x229e37388a58dfa 0x1a32454c8730c8d)) (q (w 0x1ae432448ab8df2 0x1a42457c693115b 0x22c61f786c10db2 0x98a459c5e50d25) (w 0x165c37486f90c86 0x22de4538594916b 0x177c45cc6e90b29 0x192a45ec68d1177))))) (q (q (q (q (w 0x222c12f464b8bce 0x2136426864c917f 0x105a460c4850835 0x4c1f748c387b6) (w 0x107c2d248c5802e 0x23264528640918f 0x232e240837f08bd 0x233632086fd0db5)) (q (w 0x16d231bc5e30c6d 0x23462f488cf8df6 0x234e20283b10b61 0x165446ac8a70b69) (w 0x2366468864091af 0x186c2ef8643112d 0x189637b862491b7 0xbc246ec2d10b69))) (q (q (w 0x236c07848df82d2 0x236e0bc80130022 0x199c2f086eb0b25 0x188e37a862291c3) (w 0x198a471c5e10dd5 0xc641fc46638dfa 0x239e44885b291cb 0x172474c6b90c3d)) (q (w 0x1be435e45478a8e 0x23b645b85b091d7 0x1652477c6f90c85 0x179630f85e50de2) (w 0x12841d5c3ab0b61 0x23ce477866491e3 0x1ca47ac5e10d69 0x229435848f78472)))) (q (q (q (w 0x13a247dc5b111f3 0xb8c15448fd8672 0x129c26b48ff84ae 0x240e25384d29203) (w 0x22722a2c5450a8d 0x22222a3c017002a 0x1bb431a48b19162 0x24162aa85b08c6b)) (q (w 0x240231dc5e70c75 0x241e42585e90d8a 0x3c2484c121055d 0x13942c6490b82f2) (w 0x243e15882a8921b 0xfba24cc49906a5 0x1aca488c5df0d1a 0x1ce2489c68d0df2))) (q (q (w 0x162429549158b92 0x17c2ee8608922f 0x5400988b48bbb 0x22d637e86948c13) (w 0x1a6248cc86d0809 0x224c20246998dda 0x2476195891b8b6a 0x234248ac9150e79)) (q (w 0x1a5420248d18596 0x9da490c5e9123f 0x1b042634923833a 0x12722f1c6910bc6) (w 0x88c17f46c188c2 0x249e16d85b4924b 0x23b2494c19d04d1 0x182448a492b8a96)))))) (q (q (q (q (q (w 0x19fe36c867e8c13 0x230a496c54b0b61 0x11e443348c38842 0x24be01980f090cf) (w 0x792498c39f063d 0x156c4164933836e 0x24d625384a9104e 0xc7a49bc3dd08b1)) (q (w 0x1bd43404939872e 0x181c35786d48d03 0x232a49dc05f0ab2 0x29c13048cb87c2) (w 0x24fe1958404927b 0xa9a42ec5cf10b9 0xc4c26149418586 0x251605383ec9287))) (q (q (w 0x3b24a3c5f30091 0x1e724a4c0a702f2 0xacc12f494b8b8a 0x253e15982fa929b) (w 0x29c1f7495182f2 0x2556052826092a7 0x1e6436e84a90b09 0x25662a685b092af)) (q (w 0x256e16780c504d5 0xc024aec0c104d9 0xbe2102c2050402 0x1b042d6495f8402) (w 0x1806300805e92c3 0x5d4076496382ee 0x5e41804965814a 0x174637b85d092cf)))) (q (q (q (w 0x9ea317c0070c5e 0x239c32849698586 0xc4c3c6496b84d2 0x25b6211841f0f12) (w 0x186632686fd0c31 0x130a326c1950f01 0x25be2548535062a 0x3044b8c2c504d5)) (q (w 0x25d62a684d492e7 0x1e7245dc8bb12ad 0x20c03f81e70a02 0xfbc43486da92ef) (w 0x25b43c680a70b0a 0x9b4060878f083e 0x7843c1877d033a 0x6543c0827f0506))) (q (q (w 0x62c254808300fe 0x177c32787990b46 0x21a645d87a112ae 0x1e8443489770c99) (w 0x992326c18b1176 0x134a434c2b1013e 0x179c33648bb8a9a 0x19b638382fb0bcf)) (q (w 0x1e724b6c3f3016d 0x228c26249778b92 0x25ee445826492f3 0x1e84158809f0c9a) (w 0x5e417d497d92ee 0x260616585b492ff 0x25824c1c38308bd 0x165437585e10d6a))))) (q (q (q (q (w 0x1e742e487a102f2 0x13124b0c97d0a66 0x19343cc89858952 0x16b24b0c8a312c2) (w 0x1e842e4854912da 0x134025871312c2 0x25864be80e7009e 0x25b63cc84a912f1)) (q (w 0x16b20b8c1710941 0x14cc132897d8562 0x177c32186bd098a 0xfcc3d085910dd2) (w 0xfce04f84a9085a 0x10142a8854d0665 0x173c3d186750b62 0x1243ce85f30b8a))) (q (q (w 0x25bc23683110a6e 0x1af41f683ef098a 0x177c34a86fb0d1a 0x164437386e90bd2) (w 0x12a43a2870f00ea 0x1df41f9809f0f1a 0xd143cc864d12c2 0x1df41f984030862)) (q (w 0x1e843cc864d12c2 0x26264518888930f 0x261c3c784250f12 0x1df41f9878d0952) (w 0x1e843cc864d12c2 0x1e2418988b0930f 0xfcc3c68987085e 0x12a404f89610efa)))) (q (q (q (w 0x9da1f9c64d0f32 0xb0c2da48b184fe 0x17a436d858492c3 0x262e26286bb130f) (w 0x19024c6c32106d5 0xac412f498f916a 0x264e2a585829323 0x9824cac31307d5)) (q (w 0x213c203498f931e 0x26660608406932f 0x1b9a4cdc8bd07d9 0x111423f499d916a) (w 0x265a222c04f0096 0x170c3d0499f8172 0x1acc0bc849c9343 0x29c1f6868d0bbe))) (q (q (w 0x26960ca82629347 0x9924d3c1951139 0x24641f649a9832a 0x127447a86ea9233) (w 0x3247ac1790b2a 0x2744d5c7490e26 0x101c1f680b9013e 0x17a42ef86950d1a)) (q (w 0x1e3c2c886e70dd2 0x21b41f549ad8f1a 0x21b61958313080a 0x1b724d0c9ad1341) (w 0x26824d6c6970df2 0x194248844908c2 0x194a222c44500c2 0x24824d0c69d0d72))))))) (q (q (q (q (q (q (w 0xacc14949218642 0x4443c182c5135f 0x1c2ea85d70c4e 0x22406283030152) (w 0x101c20283eb07da 0x177c32b86950d1a 0x1c3c37386e90bd2 0x16122ebc7830e8a)) (q (w 0x6a426a44b7896e 0x152c2b48795094e 0x1b6c25b87990a62 0x1b9c2eb85e90d8a) (w 0x1343c381f90b2a 0x1e84133846100c6 0x16243a4871310c6 0x12dc44d8782896f))) (q (q (w 0x11142e187490e26 0x111c21d878d0f1e 0x125c03080650922 0x40a222c06500c2) (w 0x1bec46e44b781ae 0x195e42585d78bd2 0x1e62362c4b90a51 0x129428a854b0a52)) (q (w 0x10f42c285b106e6 0x145635086db0df6 0x1b6e38288b307d5 0x65412f88a91111) (w 0x212e37686c68df7 0x1c04328c6ed0ca1 0xb44431c8dd04d2 0x26c60d284d49153)))) (q (q (q (w 0x26524d9c5d70dcd 0x16c24dac5df0d1a 0x26de36385e10e02 0x1bfc2ef851112ad) (w 0x20c2d3858292af 0x4b402449b9810a 0x22244a183f1040e 0x1e24254896f0626)) (q (w 0x173c2f989b909ea 0x12740a6805f0bfe 0x178434686bd0d6a 0x164437486eb0bbe) (w 0x15343ca85c90f42 0x16d42a582290aa2 0x1c3c03a89570b62 0x1e643d184610e8a))) (q (q (w 0x177e47687a08b9f 0x17864dc854b0b92 0xaa42f482c3119d 0x16242c881f90dce) (w 0x172429685290f42 0x18c02685ab0afa 0x131a2f0c5e10a76 0x148c15745e9832a)) (q (w 0x17842e745f38b1a 0x11fc22384490f3a 0x1e34027804b0f46 0x173c241847e8b9f) (w 0x1116027804b088a 0xff223fc4bb0b19 0x19344b645cf861a 0x1af617a849c8bc3))))) (q (q (q (q (w 0x173a467c0d71185 0x65412f45cf813e 0x184239849492af 0x40a222c44500ca) (w 0x20403f80d70502 0x11164a5844492db 0x982358c8b50d61 0x14941c149bb813e)) (q (w 0x26f61b487888a4b 0x210a4c1c1211305 0x1ae435b49bf87b6 0x27062a688ec8d6f) (w 0x23d247cc8f90939 0x1b2426949c388c2 0x1b2448149c58db2 0x25dc3d049c78db2))) (q (q (w 0x272e4a587a29393 0x9a2301c60300bd 0x1ba24e6c26b10f6 0x9aa4e7c591136a) (w 0x3044cc82d11342 0x7a432c829093a3 0x22f41f549d38df2 0x1a4c4568260917b)) (q (w 0x22b61ed84128d27 0x164437386fd0a29 0x275607e877c8a2b 0x16142d888910dbd) (w 0x171428a87a29123 0x1e843c884610b4e 0x21e434d451592ee 0x145628a879c93af)))) (q (q (q (w 0xaa24ecc0a701d9 0x271c37749db812a 0x27762a5852a938f 0x226e38987491135) (w 0x48a4efc28903c9 0xb443c149e18132 0x279629382ae93c7 0x1bc435c861f13b1)) (q (w 0x35c3be859502f2 0x11cc3c6878f0172 0x1294269461f8a2a 0x1b642c6854b0d92) (w 0xd6c377889b1372 0x163c1f084390b2a 0x1e54190851508e6 0x109419f435b8f3a))) (q (q (w 0xd6e3a4806506b6 0x26e2364c9c70b21 0x226c2c684dd09c6 0x187c20d841506b6) (w 0x1e3c3ce83e1088a 0x19bc32a435b8a2a 0x187e38085b4888b 0xd6c32ac9e311ad)) (q (w 0x26fa1adc94b0f46 0x1bb433e46d9883a 0x1d26293845e8cfb 0x2722381c9c50e05) (w 0x1bb430e435b86b6 0x1ae438285b08c3b 0x1bb435f489b8d3a 0x26e612b858c8d7f)))))) (q (q (q (q (q (w 0x26f2347c6ed0d1d 0x21403f83210656 0x1b9c18686fd123e 0x9ea48fc591117a) (w 0x247c3c649bd85c6 0x178e2f183ea923f 0x67c0c781eb0311 0x17d4003805f0092)) (q (w 0x1bd437b85cd0bfe 0xf3c3c086850d0e 0x1d1403a870f0a06 0x5dc3ce8345094e) (w 0x126c24e808902e6 0x18b41978331080e 0x1bb435a86e90df2 0x6263d085910dd6))) (q (q (w 0xfb20f5c2c30b81 0x1ba437c868d0312 0x214186836b0b22 0xc8445e831500fe) (w 0x1e343d0891f0862 0x25dc28a84730806 0x1e84427846106b6 0x1b4c30b418992ee)) (q (w 0x173602f80c70c0a 0x25dc3d0818910a1 0xae412f418986b6 0x124427c1910c5b) (w 0x1e042fac6f70bea 0xdac19984fd0cee 0x127419083a9025a 0x1d438784050936)))) (q (q (q (w 0x1e543a2808500fe 0x1ad434a83ed0f12 0x1bb437e868d0c86 0xc5418983110df2) (w 0x1ba437586e7061a 0x1e842308591117a 0x1454239878d12ee 0xffa0c4c18906b6)) (q (w 0x10121adc01b003e 0x17fa28ac585135a 0x1d7400645ff8dea 0x1dac399800c8c87) (w 0x129c25488228cef 0x1bae0b2841a8d1b 0xfea3aec77700e5 0xb023b5c3db083e))) (q (q (w 0x23341304851842a 0x65418985e2919b 0x6c00f83fc8bc7 0x23364668584923f) (w 0x126a47bc02f11ed 0x1b742c249ad868e 0x26fe16282688dbb 0x271602c805b0581)) (q (w 0x271e25083a90809 0x1724f1c46311e9 0x220a4f3c47d08f6 0xf042c149e985c2) (w 0x1b1a4f5c33d076a 0x267420546c791ce 0x27b619588e78b22 0x266417d86630d29))))) (q (q (q (q (w 0x5a4442466382f2 0x15c2a4469582ca 0xb6c14949ef80b2 0x27ce0db827293e3) (w 0x18fa33ac6f50ce9 0x11fa37ac05f0bfe 0x129c26a409b8136 0x27d624185c088ff)) (q (w 0x17a4edc25b13b5 0x27de1e788499092 0x26ea4fcc5690b81 0x87c13449fb8562) (w 0x245c153421f8442 0x17462e88006922f 0x27f60ce80b904d9 0x30413689a10815))) (q (q (w 0x12435785fa93ff 0x28060b684a28bf7 0x1282501c4a90ab1 0x17fc02f4a05878e) (w 0x281e0fa82a68bff 0x282629e853f00b9 0x1b2a505c1630551 0x96c15446cb8df2)) (q (w 0x19163768644941b 0xdfc25c856b0a51 0x28461bf8456941f 0x942509c25713e5) (w 0x7c49c420b8416 0x28561cb83829273 0x66a0ccc01d0331 0x7c18d4a17803a)))) (q (q (q (w 0xc7e00f831e8637 0x6fa0dec02f0379 0x2040bd41bf805e 0x946041825082f7) (w 0x39205bc01b016d 0xbc0dd40e5805a 0x38e01680e28377 0x220a070c02d01c1)) (q (w 0xac01f48838062 0x5fe040817e807f 0x5f201ec02b0079 0x20c12a417d8102) (w 0x94e041825284ab 0x2d2127c083049d 0x6c05940b58036 0xf5e04283d68167))) (q (q (w 0x1021eac08507a9 0x7c18e40418056 0xcfe018833e863b 0xcf21a0c0310681) (w 0xc41a1433d8062 0xf6604283d88687 0x25b2498c01f1261 0x20c105496d884e)) (q (w 0x66e106819a8417 0xf3a01cc0110071 0x4401a420d80fa 0x460088036806b) (w 0xcca00bc017062d 0x9c0d840378052 0x6b601381ac8363 0x31a0d7c027035d)))))))) (q (q (q (q (q (q (q (w 0x9406540c7804a 0x2ae00980aa8197 0x322123c07b048d 0xc44f440c9804a) (w 0xcce1f28982862f 0x27aa04dc0990135 0x9c42043cf8062 0x21ee012887a9083)) (q (w 0x1a2eac5d5000d 0x176c00345d98bb2 0x176e2fc8048800f 0x1222fbc5f70091) (w 0x181402f40498bfa 0x17e303805e8bf3 0xc2a0aac62b02a9 0x1b7c2c2430b8ce2))) (q (q (w 0x181637085848bfb 0x1a722c2c6e30b09 0x1ae435346078d72 0xc2e35c830a8c57) (w 0x1972310c66f0c41 0x1bf4350465d8cde 0x196637c86588cdf 0x1b72338c6f90d45)) (q (w 0x1bb42fe469d8df2 0x183637b860c8bfb 0x183a2f7c6e50bdd 0x1b9430a460f8dca) (w 0x175637285d48c2b 0x17622f8c6d30be1 0x1b4c2ed45d98da6 0x17e636985f88bb7)))) (q (q (q (w 0x1a02fc6af00bd 0x198402440078cc2 0xb6016800c8093 0x32035c06b0019) (w 0x8400646618e12 0xae015800c8043 0x32017c02f0019 0x19c00640318062)) (q (w 0x1a6034800c80cf 0x32350c7470019 0x1d6400646a38ece 0x1abe3a8800c8d4f) (w 0x3235cc74d0019 0x1dec00646d38ede 0x1b7e3bb800c8dbb 0x32370c7550019))) (q (q (w 0x1d9400646e38ec2 0x363b9800c8dcb 0x1ca005c00b00e5 0x8c01c40738e1a) (w 0xd601180348073 0xe2008c0230021 0x1dc01a403980ee 0x4603b8010806b)) (q (w 0xf201fc019007d 0x64020403d8032 0x1de115820a8083 0x19820cdc01d0335) (w 0x1c2c010420b801e 0xae00c802a8043 0x1ca115c7110d41 0x1cbc35140738e26))))) (q (q (q (q (w 0x1a8639086a68cc3 0x1ae2351c71b0d5d 0x1c8c32146a78e2e 0x1abe39b86d28c87) (w 0x1b7a35cc7430db9 0x1c7437046d38e7e 0x1b7e39386e28dbb 0x32370c72b0dc9)) (q (w 0x64c443400d8e76 0x14a410885308dc7 0x1bb627c85a48dcb 0x1bde018802f09e1) (w 0x9d237cc0590245 0x50c1fc46fd81ba 0x1fc020414387fa 0x1c260b380e28083))) (q (q (w 0x1c362be857f0a51 0x1c4e0358067092d 0x123e249806f091d 0x15ec249c06d092d) (w 0x12a4261472f8786 0x1d3646e87cc8e8f 0x1d323a8c1630245 0x12bc4ba474d9302)) (q (w 0x1d661df83428eab 0x105a3b0c3b707b1 0x14a23b2c031005a 0x18424a47679412) (w 0x58c092476f80ca 0xd7c1b085828ee7 0xedc1df836e86bf 0x1dee0f9852c8eef)))) (q (q (q (w 0x1b9a4abc2b312ad 0x1802468c59511a2 0x25d624e88f108d6 0x255a4c1c6251079) (w 0x1fbc46cc2cb11b2 0x27ae253869c93d3 0x129c4014a098dd2 0x286e18a83ea9433)) (q (w 0x1c33d4a1d88d6 0x1e01483ad006e 0xeb62c2864b12ad 0x26022c2c69d0dfd) (w 0x12b40034a1f8dfe 0x49c0874a21894e 0x189a0a5c14b011a 0x288434e4a238baa))) (q (q (w 0x260c0874a21880a 0x28962c9881e9307 0x2012437c86f101d 0x129c25488030ad2) (w 0x1e440058660944f 0x19c4510843c8f23 0x1f403c84a09443 0x28ae16287de9453)) (q (w 0x982307c60f0bed 0x1a7450f4a2d8156 0x28c6086885a945f 0x28ce05585d90c21) (w 0x28d646c88d10f91 0x1f2c51bc88b12ad 0x9d251cca35106a 0x14d44304a3b8b12)))))) (q (q (q (q (q (w 0x2aa51ec4c5107a 0x15344484a3f8c16 0x1c1a520c4af1123 0x290e2da897f0bce) (w 0x24862ca89210dcd 0x6c2339c6750ce5 0x6c60e681cb0302 0x126a0e5c0d704e9)) (q (w 0x19d623281cd879a 0x10841fc4a45928e 0x29261598260948f 0x292e0d1819f107d) (w 0x105225ac4b50d39 0xf6c2108a4d81ae 0x131c2e78262949f 0x261a2e7c8eb11de))) (q (q (w 0x6542e74a51894e 0x1e4c3b4860094a7 0x164c453892694ab 0x295e254869c914f) (w 0x296e2c88a598dd2 0x1b4629c80490da1 0x73252ec4631329 0x11ac43041cd88d6)) (q (w 0xe242514a5f88da 0x197632e870694c3 0xc6a234c4691435 0xeec50a43a18742) (w 0x298e0ca84ca9437 0x28f2532c195117d 0xba51ec4a90aa6 0x2a41304a678016)))) (q (q (q (w 0x11b40bb849c94d3 0xacc0b982fa94d7 0x23ce479826094db 0x132a537c0a712fe) (w 0x25b43c74a718626 0x126a4b6c7830efa 0xc3c1f54a738756 0x29d6051899a861f)) (q (w 0x251c52f830f0baa 0x22ac2ff8603107a 0x71a53bc5950dd2 0x20b2111c223044e) (w 0xcec5334a798952 0x109419c841694f7 0x1ae253fc0d714fb 0x1a4c1f64a8184b2))) (q (q (w 0x29be1598a6e9507 0x17bc0cf80110391 0x28c4a385f710ba 0x1bfc2da419f8152) (w 0x265424c892e950b 0x19fc05380330626 0x192447488b30c8e 0x191e52f89448933)) (q (w 0x23f22e9c4ad0ba5 0xc4c1a7464989ea 0x2a1e1d884049167 0x101a544c0a307d9) (w 0x63442d4a8b811a 0x2a3604f876a831b 0x209a547c3cb0941 0x183c0554a918a9a))))) (q (q (q (q (w 0x2a4e2ca87748c1f 0xd461e5832706a1 0x4460a7808d0221 0x27c242bc1a510ad) (w 0x23bc4d249f18222 0x2a5e2ca86e9152b 0x216a15bc2b712a9 0x255625684ab0726)) (q (w 0x199254cc1951479 0xec41a64a9b8cb2 0x4dc04880b2953b 0xdce1b98528953f) (w 0x9c0e4c1950391 0x6e42784aa18046 0x12841c5849c9547 0x2a9e0b1845c954b))) (q (q (w 0x2a62554ca9f08b9 0x42421f4a998aa2 0x2ab60f482909557 0x2542557c3bf0929) (w 0x1c1c2f38ab18596 0x2aae2338aaa9567 0x2ad61f282590b19 0x2ade23680a907d9)) (q (w 0x24da553caa708ad 0xc6a55cc76b153e 0x2acc4c04abb86ae 0x210e21188429567) (w 0x1bb255ec2b10525 0x2e420346ed885e 0x28d42e487c6957f 0x1c0c4824a3591b2)))) (q (q (q (w 0x1172381c5550652 0x11cc1fd4ac1872e 0x10841fd4ac387ba 0xf6c20e83f8958b) (w 0x5dc099849c958f 0x2b2e19184049593 0x20ca566c5ef0bed 0x28d451c8acf8b92)) (q (w 0x2b4654f83fe9473 0xe5c18d4ad388b2 0xbfa56bc3f915ab 0x11844be4ad982f2) (w 0x217e42f894695b7 0x102256ec0490d11 0xfba56fc029004a 0x174c4c348af915e))) (q (q (w 0x3bc310869e95c3 0x165443e826095c7 0x2ca572c0a710fb 0xefc19f4ae7811e) (w 0x1002575c41715d3 0x13aa576c01b003e 0xc645634aef8ab6 0x2bce050826095e3)) (q (w 0x2bd60db827f03c5 0x896135822504d9 0x1a7257bc15f01c1 0x63c42c4af9895a) (w 0x2bee25685fc90b3 0x9ac11282cf0bfd 0xaa410782ae95fb 0xcbc198883e95ff))))))) (q (q (q (q (q (q (w 0x2c0e27f83709603 0x10244ebc9d709ad 0x26160cb8984960b 0x2762583c15d02f5) (w 0x5e44cc869f0c42 0xeec22e46218182 0x27660b6849c8d3f 0xc5442dc31110b5)) (q (w 0x2a240cb818f0152 0x2c2e28285a49613 0x32586c9130939 0x14ec2944b0f8b92) (w 0x4040ac817a9623 0x263c4cc4159820a 0x13fc006498f814e 0xc4c45782629627))) (q (q (w 0x1adc25048af832a 0x2c5e0048b0e962b 0x12660ca849904c5 0x2c6625584ad10b9) (w 0x5e4470c8e105f5 0x2c7645b874c9637 0x3ea58fc4070e55 0x2c8e05c8b2182da)) (q (w 0x2c5c592c8d70da5 0x562593c2cb0012 0x566028801b0032 0x25e255fcabf01f5) (w 0x1a743744b29832a 0x2cb62c886d29657 0x95c45288dd0e39 0x2c9c2ca86a10dce)))) (q (q (q (w 0x1d0c0048b170da6 0x1a7425e83ea964f 0x156c32444bd9156 0x2cc61f48262965f) (w 0x2c9a599c1f70a55 0x65c3164b278b8a 0x2cd62ba80728c5b 0x2c9e0048b270019)) (q (w 0x5dc59bc2bb05f5 0x2cee21284149673 0x2cf609a813107d9 0xbec097812d07d9) (w 0xe2c1f5412f967a 0x35c58f43898712 0xb24536438b8172 0x2c7e379859494db))) (q (q (w 0xcfa59ec4a50b19 0x1a7259fc41b083a 0x2d0e5808b418966 0xaa248fc3db123d) (w 0x16d421f82c3020e 0x2d1e1ee83fe968b 0x7c00d8b4988e6 0x3c41a5820c9697)) (q (w 0x2d3e2a885fe969b 0x27fe0d2832b13fd 0x251224cc0a70931 0x1c72349c0a70d26) (w 0x107c48f46218c42 0xf6c4cc872a96a3 0xe9c2924b5386b6 0xf8441e84570b82))))) (q (q (q (q (w 0x19844308483054e 0x11b437082b10572 0x1884572846308d6 0x1542308b530e4e) (w 0x2c9c388870b001e 0x1b4c2ca86e7116a 0xb3c16682c3162e 0xb1435082d10e86)) (q (w 0x1b4c47a80090e3a 0x2d4a167c009162e 0x3c405386df1386 0x9040ee86a3038a) (w 0xb3c13482ff033a 0x214c45a88e90bce 0x165437386f10de6 0xa2400c801d02f2))) (q (q (w 0x2c5c369871d01ce 0x13ec2d241c58012 0x132c4aa84c6859f 0x1c44385800f07d6) (w 0x188615486a08a4b 0x57c1358165058a 0x2c9c00480b901ca 0x253a4aac71d0806)) (q (w 0x5b407e494f858a 0x2d56193840496a7 0xab2534c2bb14d1 0xb941574b5783f6) (w 0x8f41784b5983ee 0x2cd62b98b3496b7 0x1b4c39189cf0e4d 0x3f421384250842)))) (q (q (q (w 0x6c00c80090172 0x324e7c1c50e2e 0x1bcc59680090b8e 0x3225aec009088a) (w 0x2240b98a5f0c26 0xbec17c89cf0402 0x23bc2f3825f04c2 0x1c9c2ca86e90de6)) (q (w 0x3f421384210da6 0x245ae826b0172 0x1c4400d8019001e 0x100c0e287170e3a) (w 0x242e2800c96bb 0x2d860e6886096bf 0xd25b1c4630939 0x170c39f4acd959a))) (q (q (w 0x2d9e0fb82ae96cb 0x1c5c00484271649 0x9ac328861e964b 0x6c00c80fd0172) (w 0x1440bd81c50e2e 0x1c745af874305a2 0x1d0c16881c5164a 0x2c9230fc71d16be)) (q (w 0x2c9638e82d1038a 0xf6c07e8b070829 0x14400d80190842 0x234511810e96d3) (w 0x10f421f894f0612 0x29a41358269030a 0x19442fe86710bce 0x1c0437f87070c8a)))))) (q (q (q (q (q (w 0x1c2c00782d111ba 0x118c0b681490e3a 0x2c1c20a83e10cc2 0x14400c801b01fa) (w 0x3545b487270012 0x2dae0e287170c3e 0xbec4a782b10c41 0x188638e8b270012)) (q (w 0x245b6c5c31659 0x199c4718b6c96df 0x2db65b587430012 0x15a443c89030ced) (w 0xabc5b781fb0dde 0x152c5b6894f0d42 0xc845b587430b82 0x2c1c0ad81570832))) (q (q (w 0x6400480fd02da 0x2c9c02980510036 0x187c06a806d0e3a 0x184a20cc1c50e2e) (w 0x32410089cf14be 0x188413582f902da 0x5242018711001e 0x1bcc2f386e710a6)) (q (w 0x23bc13080a304be 0x109c36985950dd2 0x1c9c38e80090832 0x1c5c30f80d516d2) (w 0x2d7c3a149cf838a 0xaa415889cf05a2 0x1d0a4e7c71d164e 0x10644e782e7164a)))) (q (q (q (w 0x297433049cf8c3e 0x109439189cf023e 0x1c9c2ca86e91156 0x1b4c30f80d516d2) (w 0x71438b8419084e 0x5b45ae461f8012 0xacc453894f0e86 0x179c30f8721058a)) (q (w 0x109c36985950de6 0x1c5c38e80090832 0xcc433b4419838a 0x1c6c0f0840509fa) (w 0x80410f81c314ee 0x1b4c21882f90482 0x640078009003a 0x22d41f387110e16))) (q (q (w 0x256c53486f30bce 0x214c1348181033a 0x106439582c50dce 0xacc37488ef04be) (w 0x8065b785c30e3a 0x5b4429895501f9 0x642ca88e10dce 0x1cac0e287170036)) (q (w 0xacc38e82c50832 0x14c028828d0582 0x806100861f96ca 0x17c4453c03506a1) (w 0x2ac30586110bfe 0x2240e185f1843e 0x984134826b05f2 0x19fc42985e704be))))) (q (q (q (q (w 0x1bcc0bb817311de 0x238437486ef0dce 0x10ac36987230b2a 0x80436f861f085a) (w 0x1c2c00482c50566 0x1cac0e287170e22 0xbe20e1c71d0832 0x1c4438582610be2)) (q (w 0x19fc37488ef038a 0x256c37985e70dde 0x1b9c429826b0186 0x1064395871d0b2a) (w 0x20f40d385d48403 0x21842fb83270646 0x2d2c3308675080a 0x3c00482010572))) (q (q (w 0x1adc45a87110e16 0x9a41f3895b0de2 0x1b9c429826b0186 0x1064395871d0b2a) (w 0xaec0bb88e0834f 0x56c0ab86208403 0x3ec2f8c16d02f6 0x8040d381c1050e)) (q (w 0x6c00c826b0172 0x214c0e2871700a2 0x165437985e70dce 0x69e38e80090da6) (w 0x5ec0ab890f04c1 0x2e406180fb0156 0x2c9c028801b0032 0x70c35081c50e2e)))) (q (q (q (w 0x165437488ef0012 0x182e38e84190e56 0x106439589970da5 0x2b2413046118012) (w 0x1834308860b0576 0x1bc435b86e911de 0xb0c1f386d30b2a 0x7041438009034e)) (q (w 0x2a3c591840a8c17 0xa1c305883d064e 0x1c2c00d80190382 0x22d40e287170e22) (w 0x214c4ad86f10d6e 0x1cac36985950dce 0x240d382cd0832 0x91c18043278e3a))) (q (q (w 0x1282021c0430576 0x98415c8861079a 0x1c4400780430156 0x28b2021c60d07ce) (w 0x10a17ac17705ea 0x183417a8a8f0dea 0x10e1f387110e16 0x10c2f688a71079)) (q (w 0x1ba447787110e16 0x1bc435b86ef0cfe 0x10e2ca86f30bce 0xc9c02180c3080d) (w 0x10ac39181a7059a 0x256c45a81c50e2e 0x1b4c2ca86e710a6 0x1c7420c872b0012))))))))) (q (q (q (q (q (q (q (q (w 0xbd6102825e8087 0xc9e20c89970e55 0x17042e2857307ad 0x182e0da84ee8817) (w 0x12242438b3500e6 0x126c23186610816 0x2427e836b078e 0x102e00f801900aa)) (q (w 0xc842058b430ced 0xb0c19380c3080a 0x22d4388870b001e 0x214c4ad86f10d6e) (w 0x165437487270dce 0x1c7439580090da6 0xc9e20c80430862 0x184615c895f04bd))) (q (q (w 0x2c04196862f035d 0x1c2c0078a77080a 0x165437388b50e22 0x13bc1738b34835f) (w 0x13f420283210816 0x6bc0d4832d8e66 0x9a4061819d0c22 0x70c350832704d6)) (q (w 0x179c37886b7116a 0x1b9c429895b0de6 0x10c3938a690862 0x1b4c2ca86e911de) (w 0x1c7420c872b0012 0x6ac19641a98e36 0x6a41668269033a 0x214c0e186a10e36)))) (q (q (q (w 0x1bc435b86e7116a 0x1cac00486d30b2a 0x10c21887270e3a 0x2c8c20341a98832) (w 0x6be00d8019138e 0x297c43083890935 0x1c2c007883d064f 0x1bc435b88ab0e22)) (q (w 0x29a4373885312b6 0x165437488ef109e 0xcb638e84190e56 0xcb416681a104d1) (w 0x6a40e08287035e 0x71438b80430e4e 0x1adc37388b510a6 0x2436985950de2))) (q (q (w 0x10e38e84190e56 0x89417f80b916a5 0x6c00c82cd043e 0x68638e81c50e2e) (w 0x9ac05c85f101f9 0x1c5c028801b0032 0x297a0d4c71d038a 0xaa441e82b105ea)) (q (w 0x5ec0ab89c7093a 0x3c05c80fd02da 0x1c2c028801b0032 0x71438b8b270e22) (w 0x1adc45a86e911de 0xb0c0d0895b0de2 0x1bcc2f380430352 0x1c742ca86e710a6))))) (q (q (q (q (w 0x240e186a10da6 0x22d420384190e56 0x106439585950dce 0x25520d0c0090da6) (w 0x165437388530b56 0x2bb436984190e56 0x10c00481a10dbe 0x6bc4ec80fc835f)) (q (w 0x68436f8aed08c2 0x165437886b70086 0x1c5c00d80190da6 0x10e2e18009038a) (w 0x10120d0c1a70861 0x16dc13481a789a2 0x229442988b50cee 0x16540f086e709fa))) (q (q (w 0x7421786d3050e 0x71438b80190012 0x10c3a1871d05a2 0x6820d7c4190e56) (w 0x10c3a182d10832 0x6bc2d087230e3a 0x3ec11782390343 0x5ec07282f101fa)) (q (w 0x14400d80190012 0x106402181c50e2e 0x3f40d080fa835f 0x1c5c00c801b02ca) (w 0x6860d7815b038a 0xa0c0e1c6570da5 0x14c00481a1049e 0x1b438e80430e86)))) (q (q (q (w 0x6400d816501f6 0x6bc0ad81c50e2e 0x111458f86d28343 0x6740dd82690506) (w 0x5940ad80fb0342 0x6400481af00da 0xb440e287170036 0x68638e80430e86)) (q (w 0x6be328870111b9 0x1c74168819d10c5 0x13ba112c0430e86 0x16dc39983210a96) (w 0x181c380893f080a 0x1452127c6530ca2 0x13bc2758321094a 0x4bc427852485eb))) (q (q (w 0x1afc34786450bce 0x152c2db87010e0e 0x1ccc189819505ea 0x9ac13480c3034a) (w 0x1c9c39186a3049e 0x10b421782830b46 0xb440e287170012 0x1cac02187430e3a)) (q (w 0x240e182250832 0x70e02187430e3a 0x1c7402189b30e85 0x10c46e8742844b) (w 0x179c310424f8e3a 0x5ec0ab824f0e0e 0x9ac05c80fb02da 0xb44028801b0032)))))) (q (q (q (q (q (w 0x70c02187430342 0x55e38e81c50e2e 0x3ec41e816d1249 0x16dc05c80c510c2) (w 0x101c5aa81cd0c22 0x1adc3338701025e 0x194445588ef0c0e 0x1c8c0ab864f0ca6)) (q (w 0x1cfc216842f0e4e 0x3c0e182250b2a 0x1c44385801b0032 0x1c7416881c50e2e) (w 0x106439580430e86 0x1d0c0d7871c825f 0x179c0d441578086 0x4bc0ab824f0e0e))) (q (q (w 0x1c74021874305a2 0x4be195820c8087 0x25fa0abc18104bd 0x67413d41818586) (w 0x2422887728343 0x8e40de41a980a2 0x70e17185c0835f 0x17020a6c14d0b69)) (q (w 0xbf20e2c56f090e 0x6416182711642 0x2bd2112c0430036 0x157c294424f89f6) (w 0xcac58242f586fe 0x2e406b819d0e56 0x10c593827504e6 0x56c13a42fd894e)))) (q (q (q (w 0x2c9c02880f302f6 0x22d455f80f38086 0x108439585950dce 0x56600d801902b2) (w 0x1bc435b86c106b5 0x1a9c196c1790b36 0x267c370835b87b6 0xcb21c4c00902b2)) (q (w 0x15fc2e5432d87b6 0xac435085ad05c6 0xdac16188e112a2 0xf1c576843704ea) (w 0x101425084610642 0x22d435b85e711ea 0x165437386f10de6 0x5e41c4832d0e56))) (q (q (w 0x10c593801f0032 0x2436981590d4e 0xcb616a860082b3 0x217a0accb1702b1) (w 0xe4c1f78a69109e 0x265453184ad0956 0x1c2c00783131112 0x67a1c4c1950e22)) (q (w 0x3c131884f014e 0xc440ca87110e16 0x19dc44e8315033f 0x6541c4864309ea) (w 0xc941a7440b8012 0x251c2f6885d006a 0x1c44385800f10c2 0x21742f580348833))))) (q (q (q (q (w 0xe341c9830f06a6 0x28c05380a90832 0x2224103818f1222 0x19dc18984a70986) (w 0x1c6c28184f70e46 0x1c2c007873b0816 0x22ac47581590e4e 0x19fc31b86e911de)) (q (w 0x2c5c369859b0dde 0x34c03940358012 0x35c4a486a6861f 0xd4e02180090172) (w 0x102448380b91245 0x3ea205c043164e 0xdb421a80f30716 0x10c00f801b0032))) (q (q (w 0xb8403940f38806 0x9d413b81b9066e 0x102420580b90e66 0x10c59380f30642) (w 0x165437388b5006a 0x5640048b170da6 0x19dc195840a81e7 0xe2438d81e3036e)) (q (w 0x23bc45a80f30e46 0x1ba437388eb1156 0x1c9c02180190b2a 0xd458b86d302b2) (w 0xbf2079c009003a 0x29c12e8717044a 0x90425388891222 0x78c0db81e70cee)))) (q (q (q (w 0x23bc2f383890e36 0x1ba437988eb1156 0x6400e83130b36 0x1b4c0ac87270086) (w 0x3ee01a8009162e 0x10c17082df00e5 0x1bc44748352844b 0x10c593859b04ea)) (q (w 0x2c5c36981590e4e 0xcd41b5425d8012 0x190c12e822507a2 0x2407986e101f6) (w 0x3ce01a801f0032 0x19dc2ca899d0815 0xc8419a83370e56 0x7c00c83d106d6))) (q (q (w 0xd40048b170da6 0x79c12082f884bb 0x2994379871b0bce 0x6400e82c30b2a) (w 0xacc01a8b170da6 0x1c5a01ac7210012 0x1c6c05381b3061e 0x1ba4477895704c2)) (q (w 0xd42cd827504e6 0x2c9c07d864304ba 0x1b4c0ac87270086 0x1c8400482b3162e) (w 0xd6004800d01e6 0x3ce1e382410b05 0x67a07dc41d123d 0x22741c481598722))))))) (q (q (q (q (q (q (w 0x22ac47786370e4e 0x1bbc06b8b6911d6 0x1644594828b0dd2 0x129c01a80430b1e) (w 0x67e00486a3032a 0x190c2118a051605 0x2a5430d86b3125e 0x1a9c3938179014e)) (q (w 0x67c39f828116a2 0xd400f80190e76 0x67e02180090d46 0x64e1228193038d) (w 0x227444488ef02b1 0x164459481950dd2 0xd402182810da6 0x56600486a3094e))) (q (q (w 0xf1c1b485a306d5 0x6420284a10642 0x24bc3218035003e 0x2a5430d86970d66) (w 0xda212ec0a702f2 0x1a9c21a8179140a 0x7c00c83e702b2 0x1bbc31b86e911d6)) (q (w 0x101419086f10d6e 0x67c395893f0c86 0x1b4c2c886e7116a 0x39c14541598012) (w 0x11841e38a0085fb 0x10ac576836901fa 0x56436f82fd0e2e 0x101c19086430172)))) (q (q (q (w 0x6c00c8405127e 0x1bc435b8035003e 0x1b4c2c886e7116a 0x6e004819f0e56) (w 0x67c395825d0d45 0xd400d82810d4e 0x2bb20acc0090086 0x97624e84610b42)) (q (w 0x1a9c0bc86990d6a 0x10c01a801b0502 0xbf600481590dbe 0x190c2148b1306d9) (w 0xbf4202893f0642 0x67c395801f0032 0x240ac86df0036 0x56624284148037))) (q (q (w 0xf1c1b585030019 0x6420284a10642 0x1adc37388b5003e 0x9fc36985910de2) (w 0x6c13e86a702f2 0x7e00480350086 0x2400f80fb0dc1 0x1b4c13e835a803f)) (q (w 0x10c01a801b04fe 0x24fc39540fb8012 0x22d400f872301f6 0x9fc36985910dce) (w 0x2402180350036 0xae40cb8264803f 0x67e01c890a81f7 0xc5418988610bda))))) (q (q (q (q (w 0x2444388800f05fb 0x23bc05380fb14d2 0x164437486f111d2 0x1a9c00f87270382) (w 0x6c13f86d304fa 0x6e0048043006a 0x23bc53482fd1221 0x7e0538711001e)) (q (w 0x10c01a827f1659 0x23a400f42fd8012 0x1c6c17e86e90de2 0xc3e58b828a803f) (w 0x7c01a80e70382 0x1a8c1228966803f 0x23bc33286e905fa 0x2400f82b901f6))) (q (q (w 0x9044b3401f814e 0xa2c0db84f703c2 0x1ccc01a8019003a 0x199c07380430036) (w 0xbfc0fd894085fb 0x13dc0f082410496 0x2c9c0298019003a 0x10c00d8733036e)) (q (w 0x9ec0af81248033 0x642e582e311fe 0x14414581b702f2 0x6c3998035164e) (w 0x1b7c3338b4b0086 0x6600480e7003e 0x1b7c01a817904b9 0x16d43a1401d8012)))) (q (q (q (w 0x14e02182c305c6 0xaa412ec15f01c5 0xa2c0db805304f6 0xac415986a1003a) (w 0xf6c38086b5006a 0x1ccc07384b90b1a 0x1b7c59380430036 0x14a200ec009003e)) (q (w 0xe0439d853b0ab6 0x154071805380de 0x12e42c683db1696 0x2c9c00d873301ce) (w 0x7e004801f0dbe 0xd402181b7061d 0xb8e073801b0e66 0x7c171818104f5))) (q (q (w 0x199c0218b27003a 0xacc00c86a0803b 0x7400482fd0562 0x2cb200cc73b0b92) (w 0x2400c88e3162e 0xaa40d4858c8033 0x1ccc4c884b9164e 0x23bc4a686a10036)) (q (w 0x1a8c0ca859b0dd2 0x1c5c14086d304fa 0x2402180350032 0x7e477825e803b) (w 0x9f40c0ca650d45 0x6438b82810da6 0xac40048043006a 0xaa402981248353)))))) (q (q (q (q (q (w 0x2c9c02880550352 0x1a8400d87330972 0x166c37488ef129a 0x1a8c0ca82810da6) (w 0xd400c871704fa 0x217a028c0090086 0x98c39382bb062a 0x12ac5a5884f04be)) (q (w 0x3c26284cb095a 0x14e0ca87110e16 0x99412180a912e9 0xac40b68193038e) (w 0x9ec154816b033a 0x3c0a480d3023e 0x18dc59387110e16 0x1adc37388a50dde))) (q (q (w 0x6544a686a10de2 0x1ba44778b5f0e86 0x1b4c13e86a30b36 0x1c5c00480350502) (w 0x2cca007c0430032 0x1b7a02ac4b90ada 0x154039800f1696 0x1440298533141e)) (q (w 0x23ac00d8733003a 0x1ba4477894d0d42 0x65414086d30b36 0x6438b827d0d46) (w 0x3e0048043006a 0xcdc1dc8b110a1d 0x8942b584f109d6 0x1ccc25c800f04de)))) (q (q (q (w 0x23bc4a686a10036 0xa04369859b0dd2 0x1c5c13e86a3032a 0x2402180350032) (w 0x3c52b8736801f 0xa04369859b0dd2 0x2401a80190e2e 0x30407640098086)) (q (w 0x660c78262801f 0x135200dc0bf080d 0x63200ec1a30446 0xc2a01ac8870dc6) (w 0x10e447832f06f2 0xf742d689fb07fd 0xc4442c405188e6 0x15a42784053862a))) (q (q (w 0x152c27840738972 0x129c2d8867701a7 0x1ba4373869d114a 0x172435c86d30b2a) (w 0x162401780310b8a 0x4e409141258012 0x6a610a8250831b 0x3f2092c1250019)) (q (w 0x10ac05942258856 0x9be0a080b28487 0xaaa171cb0907d9 0xe20a2c1450276) (w 0x3ec07886470bda 0x219217ec0a702f2 0x24423430b8012 0x176004805c861f))))) (q (q (q (q (w 0x15121a9c00910cd 0x244f3435b8012 0xe26004876486f3 0xc21c5c0090ded) (w 0x2401740318012 0x1ae004806a805f 0x19a016c0090059 0x243b340678012)) (q (w 0x102e004871287a3 0x299a034c00900d1 0x2453d44198012 0x1df400586a68013) (w 0x29ac48983ec888b 0x1a7c49b44518152 0x12fc12f44c587ba 0x22540b380e0897f))) (q (q (w 0x2c36e44cb8db2 0x6d427545258f06 0x260a2d1c4f70a8b 0x110c21e81510256) (w 0x54411489f68257 0x10fc2da8a730936 0x229435b83150626 0x1bc447688bd0ce2)) (q (w 0x17c62c886e90dce 0x8a441e85d30d39 0x16d41d781510116 0x546338843d087e) (w 0x225427780d1005d 0x107c1fc46018672 0x18ac382460787b6 0x187e12d86dc8c37)))) (q (q (q (w 0x16c420283b1006d 0x9dc0d782748763 0x1886281879c835f 0x1642317c3df1355) (w 0x83425046479412 0x1fc490836e8cc3 0x13d43ce469f810a 0x191c3ca869f0d83)) (q (w 0x1b8e29985828d3f 0x414081808f01c9 0x27c05389d481cb 0x22ac040807f07de) (w 0x16443c686e90626 0x161c0c4831b07f2 0x2e434f8789009e 0x30c57046f5932e))) (q (q (w 0x98a37bc7450e1e 0x1e042ea81950112 0x1e0c27881b715f2 0x180c19083230dee) (w 0x1c3c5aa8405107a 0x54c477874500ea 0x16d42d882290a96 0x1bd43c48997116a)) (q (w 0x1b9c452869f0dd2 0x1a7e32387950b22 0x27c0f089fd01f9 0x1fc45f82610316) (w 0x1ba447780830102 0x1bd62c986e710a6 0x1a5a37bc5850b69 0x22d449f470b91d6)))))))) (q (q (q (q (q (q (q (w 0x1c4e090845c8e23 0x160a336c66d0b6d 0x1c5e04280830a76 0x164437488eb0bd1) (w 0x1c6e343820c8bd3 0x10da38ecadd0419 0x144c2d84721815a 0x292c3c04723887a)) (q (w 0xcbc3c4801b0a06 0x106c3c7832b111e 0x1c3c26984d50642 0x161c252874500ea) (w 0x12e42c38b3e8e4f 0x1cce09082ac8e57 0x24422e851d00a1 0x1e842c886e911de))) (q (q (w 0xfe41f989ab12ee 0x1460c4858707fe 0x12442e28ac70a0d 0x25dc03080650ede) (w 0xffc1fc83f30972 0x1cde02881890b0e 0x23a428481c1033d 0x25dc3d085910de2)) (q (w 0x1c9c2ab87a2833f 0x21742f5819f0b8a 0xd142028b01065e 0x1cac3c784370036) (w 0x1d1403a870f0e6e 0x1bbc43c808f010e 0x23bc00c86e7116a 0x12e43ca85910dd2)))) (q (q (q (w 0x1df44bb87a1013e 0xfe41f989ab015a 0x1940c4858707fe 0x1cac4a5876e833f) (w 0x25dc032808f086e 0xfe41f989ab015a 0x1440c4858707fe 0xdac563834280a3)) (q (w 0xfcc25c819f00a2 0x1fc03283ff07f2 0x1460c48587010a 0x1e8425c86470f29) (w 0x21fc263419f92ee 0x67c32683f38b22 0xc344bb87a1094a 0x75413a419f80a2))) (q (q (w 0xac413045eb84f6 0x23bc26185330b5a 0x27c2c986e911d6 0x144186819f07f6) (w 0x1e840c48587094a 0x4d4130405192ee 0x21c171805307d2 0x1c3c26188871356)) (q (w 0x23ac252874500ea 0x164437488ef1156 0x25dc3d080510f1a 0x1a042318042833f) (w 0x28c2fb89470baa 0xfac1f783930152 0x1304103818f0a22 0x1d1403a870f0c9a))))) (q (q (q (q (w 0x1ba445586f1094a 0x1e342c886e7116a 0x13064bb87a100a2 0x22fa340c20305f1) (w 0xac44bb87a10982 0x67c0c485330b5a 0x21403f83690f1e 0xd0c028804f063e)) (q (w 0x1e220cfc065099a 0x1b9c45a819f127e 0x25dc3d0878f0b22 0x11644f18790833f) (w 0x18c0308065012a 0x1e84028878d0b0e 0x1df44d5818912ee 0x69431087808983))) (q (q (w 0xcfc1b88a4d0f06 0xc7c03f8065099a 0x1bbc43c84d7009e 0xc8402880850b22) (w 0x1e840cf85870826 0x105426084a512ee 0x1e72260c19f0b0e 0x188626684bb0a76)) (q (w 0x29ac043805307dd 0x3f404f8869016a 0x1fc03a804b0e1e 0x1443c687450102) (w 0xb0c13d82888097 0x25dc2c4817905f6 0x22fa393c77d0562 0x6943c081dd0316)))) (q (q (q (w 0x12c39382770f06 0x67431085ad0562 0xda4190841109ae 0x1294042808300fe) (w 0x13c18f81890b12 0x23bc45584c1033e 0x1adc37788790dd2 0x164437985e70de2)) (q (w 0x12e4bb87a100a2 0x1ba445589530ef9 0x1e84028878d0b22 0x17143d144c192ee) (w 0x9ac37a850705a2 0x35c3c181950f02 0x2e42d682b10982 0x250c18984170a66))) (q (q (w 0x12c3c4833f1112 0x1ba437388eb10a6 0x161c25280650b22 0x1334028878d0312) (w 0x12e0cf89770f42 0x193410385110da1 0x1c3c4448943039a 0x1ba447584a500ea)) (q (w 0x12c2c886f10d6e 0x25dc3d080510f1a 0xb5410189748983 0xac417d830105a6) (w 0x1d438785330b5a 0x5e437985e70e8a 0x13043c484250efa 0x229437886b714d6)))))) (q (q (q (q (q (w 0x1443c685910dce 0x1e84025819f0312 0xd401c418992ee 0x17dc4d585ef010e) (w 0xc441f4820501e2 0x11ac0c484c3110e 0x10943be817911ea 0x1c3c53584c10f12)) (q (w 0x67c252874500ea 0x1adc47486e911d6 0x164437985e70de2 0x1e84028878d0096) (w 0xdaa01ac9cb12ee 0x10d421c83390d82 0x25dc042807f01ce 0x1e540278051063e))) (q (q (w 0x265c3c74039806a 0x25dc3d080b901a2 0x2634202404b9356 0x1fc3c7843109ea) (w 0x13c028831f010a 0x1e742ca86e7116a 0x25dc3d080350f2a 0x29f444487888313)) (q (w 0x165437488eb0312 0x25dc3d08587094a 0x12c32680510f1a 0x1df401a87950972) (w 0x13741b440398072 0xc7c042807f06e2 0xd43ca804f00a2 0xb545a740398072)))) (q (q (q (w 0x16d42d8894705a6 0x14dc2e287a314d6 0x229435b896f0986 0x1ba437386f111d6) (w 0x1d4387879d0b36 0x12e43cc84a50e8a 0x25dc3d080350f2a 0x1e3401c87890626)) (q (w 0x155c2d9403580a2 0xb5441e403985a6 0x12e3a2807505a6 0x234a027c3e510e9) (w 0x101a028c8b5114a 0x6262da815382a6 0x16320cfc0351371 0x4840fc436987c6))) (q (q (w 0x136031804d1356 0x1e821b8ca1703cd 0x10d63ce86550b92 0x1c0447185931391) (w 0x69436384d48983 0x1e1a2f7c2d1094e 0x16ca2fbc2571472 0x2d8c3c644c18982)) (q (w 0x1941f083db0f22 0x1632310c06300c2 0x95c317c0350c5e 0xf6c0cf464d886a) (w 0x25b40bc8620833f 0x29c4d246218f1e 0xa0413f877d0f02 0x188420380b904ea))))) (q (q (q (q (w 0x1c1432286990d6e 0x1e342c685b10e02 0xb0c13380350c9a 0xb2c3c3843504ae) (w 0x1782260c5df0982 0x20c2c187170a66 0x10c2041c7a1010a 0x13dc27a85f70c5e)) (q (w 0x13042a585af0106 0x1e8434f8403086a 0xb542da40838f3a 0x1e040ca8222810b) (w 0x37404e422389ee 0x14ac1f089ab009a 0x1e64231809f0f22 0x12a429984bd07de))) (q (q (w 0x194189888914e2 0x23ac01a806300c2 0x1e72026c2571156 0x1343c480618c92) (w 0xd4030404d806a 0x2a7201ac4c10a96 0x280c4a140618796 0x17fc36b8947040e)) (q (w 0xc4c0e680610bba 0x29ac02680350f12 0x13343a280750e1e 0x1bbc33f86e911d6) (w 0x152c2c886f10d6e 0x1e1c16a84c1086a 0x67c3c640358596 0x10d41658787006a)))) (q (q (q (w 0x16d4041878f0f42 0x1e842c886e7114a 0x1e641118716806b 0x18dc01a85530f3a) (w 0x13042a585910dde 0xaec36840358f42 0x2ca444e82650722 0x9f407d8781032a)) (q (w 0x1c3c07e8103013e 0x129c040807f00ea 0x164437488ef11d6 0x12c5358b60809b) (w 0x26244a188d7040e 0x109421087890f1a 0x155425380750e1e 0x1adc37488eb0982))) (q (q (w 0xd43ca85910de2 0x10d406b804d0f42 0xd43ca854d0f42 0xe34251404b8982) (w 0x824180404d8726 0x2142ff40618406 0x18429c86cd00c7 0x15343a28075009a)) (q (w 0x229426085570aaa 0x5e437985e70dce 0x1bc435b804b0efa 0x1e8401a87950b22) (w 0x1b9c4528084809b 0x2d32032c7a10b22 0x21240bc84a11592 0x15543a2807500ca))))))) (q (q (q (q (q (w 0x1adc47484c10aae 0x130c025877d0de2 0x164437488eb009a 0xd43ca84a70f42) (w 0x194031894680cb 0x15543a280750e1e 0x1b9c45284c10aae 0x23ac0268887040a)) (q (w 0x12c3be81790dd2 0x1e542c886f30bce 0x2982031c7a1006a 0x1342618063071e) (w 0x129c025877d02f2 0x1bc435b86e911d6 0x1e8401a87950b22 0x11ac18a88bc8097))) (q (q (w 0xcac3c4842b0f1a 0x2a940bc877d080a 0x1bc435b86e7116a 0x64c3c0404d8b22) (w 0x134419587890a06 0x5cc2ff8947080a 0x1d1403a870f02ee 0x1a24097840480c7)) (q (w 0x2143a280750bba 0x13403184a1114a 0x18dc37388b50d3e 0x15343cc87170dde) (w 0x15542ab879d0a96 0x164437886b70982 0x1e3c3d080350f2a 0x130a01ac9770096)))) (q (q (q (w 0x1bc2025c4a711d6 0x91a026c59b162a 0x18e17d83010442 0xfea032c3e11141) (w 0xd44e540758856 0x1dac0478884806b 0x2060b9896280ff 0x23da041c09f125d)) (q (w 0x2c1c5412f806a 0x25412e4193806a 0xd40058676833f 0x81604a8af68407) (w 0x7e2111c3b9067d 0x159c2d142478466 0x10d625788ba84bb 0x2952003c305000d))) (q (q (w 0xa458044a38e62 0x14e00a8052897b 0x130601a813700b9 0x2612268c2590df9) (w 0xd420c45a38a6e 0x220a2efc23b0833 0xe7418f45e182ca 0x101a2fbc36d06de)) (q (w 0x7a4298462190f6 0x192613f81bc8c5f 0x5f409e803b0201 0x6cc139417d82f6) (w 0xecc1ca83d68c9b 0x195625384c28767 0x1a7e01a800b0059 0x1eea360c0950245))))) (q (q (q (q (w 0xe641c146c7832a 0x8a41d7893a8deb 0x19bc2da85b1087a 0x1bfc2dc46fd914a) (w 0x33403345b98d3a 0x1c3e0f4821a819b 0x104a38bc16108b1 0x90456c4727866a)) (q (w 0x1c5e0b487168e57 0x17c2360c15f0d81 0x15d42e045f188c6 0x1cee06e827a8e6f) (w 0x7e239fc3b90701 0x18343094743846a 0x1d1616289cc8c1b 0x1a823b2c7430a59))) (q (q (w 0x7e23b3c0350016 0x1dbe2978529046e 0x97a3b9c47108b9 0x192c13481c705e6) (w 0x1aec36188530c76 0x6942538195098e 0x18ee0b48a0a85e7 0x1b02325c08f01c1)) (q (w 0x178427546bb8276 0x178601a827709da 0x104c20d842501c1 0xd4187852a8d87) (w 0xd9c217803c8efb 0xd9e01a84f906d6 0x1c7624d8ac90e39 0x1d723c0c2d11065)))) (q (q (w 0x1d7601a84870912 0x285a3c1c27d0395 0x10841fe4787842e 0x11c402e478987b6) (w 0x14b23c6c03508ea 0x9f425b478f8a76 0x2c01884ee896f 0x13ba3c8c0350832)) (w 0xcde27a8565066e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,30830375736082308503060484),(4,69823399079008524513296528),(5,927837191354343568),(6,1966226),(7,10330568524683647590420),(8,145140366901257),(11,11953868503918762827842),(12,20669816852),(13,188022327074841),(14,108209781791925588034134052),(15,27984887844),(16,1196039),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(26,145),(27,12027736546106405347394),(28,210015244574767),(30,92369178460297),(31,109961364504713),(32,13423149193),(33,583981372826607852083553026912561415094339),(36,15089778950057228369924),(37,229255422992452),(38,8120827936),(39,999920078253678739),(40,227057674674255),(41,25692219484141622464217094),(42,1062978720179380399),(46,112161730035856),(47,14942214005766452543494),(48,175929175679008),(49,11807285334449135616032),(50,1148538315932745878),(51,1302674),(52,1433746),(53,1695890),(57,1148547113099509926),(58,8117526774615043678356),(59,16107577515),(63,9187478468785342161043),(64,193141617416390632146481496068),(65,10330847757756753248281),(66,25636626463),(77,128658296758419),(85,10182981046451145187346),(89,85772108734610),(90,116558702747794),(91,116558702772373),(99,10256632915856673923090),(100,10256777031044749778962),(101,10256777044239291965458),(102,10671562903),(105,1040455772025438319),(112,819742003801809042),(113,963857191877664914),(114,534854781291855223646099546248),(116,1724912746170343449),(121,8892402629997260054577),(125,20669898772),(136,1270064574820999191),(146,1466514),(149,57490956710112557385831415436753895430),(151,113262516822174),(161,972894631594852509),(162,995399983804268701),(165,1270046982970499095),(166,210015244001311),(168,69293757475227655877804535325673963524),(169,188022327336991),(170,15347970310097510547478),(171,169328817528867),(172,8080646800015889784982),(184,193519415451673),(189,10805821596),(190,65289410679062857648423062),(191,10805805208),(192,92368775618620),(196,1720563082667417631),(198,851282594758877330),(201,8781690634858308944030),(204,1376421),(205,1400997),(207,117658147291287),(208,855784546460942375),(211,1540292102368976935),(212,131954080358574),(214,10846928735012546469922),(215,8486331036855090610326),(216,732949363068065809792615391240),(221,100067236446375),(222,126455515512999),(223,126456052433063),(225,1148548761762881719),(226,1148547112294277310),(228,162730472685576),(229,7932955736791659724953),(230,193519751372873),(245,140203706269759),(256,8120680477),(257,1035941175671111782),(258,100065961246871),(261,1196037),(262,1513254010252525640),(271,170427993694255),(273,126457461932231),(274,64382716206256697879199880),(277,1196049),(289,8006846305221964112018),(291,102266125508775),(295,9187518980837935972488),(296,131953275027628),(297,131953275027624),(298,131953275011240),(302,1085494518957334697),(311,103914050592914),(334,8191345281054270775475),(347,169328750338073),(359,1121523315305283753),(369,841827035144166984649373958148),(377,56629412683817),(378,8892393622247847977167),(382,6896781920933711382189141232058372),(389,1067482316988178576),(391,130307899752592),(395,8818439988574923710608),(397,13691846853),(398,14228717765),(399,14228750533),(403,973127268894603783720042364932),(406,21103076649220552562976365720838914052),(409,70730351788226115544768659),(411,1085494517682479270),(414,117661570236615),(415,126457663258823),(416,126458200129735),(417,126458200178887),(424,1477228511835529224),(425,121510733119632),(429,132507057225872),(431,72846562344929316084162736),(435,75264155603631956639121576),(436,124259243802771),(440,8560118009301235474568),(441,1071986469458690123),(444,121510330466448),(452,118761685926034),(453,130857387704466),(464,15906439365),(469,210015244394575),(470,6577152041),(472,945889565199456730109604069442),(473,16107839691),(487,72846488539936973401940144),(488,72846562340430664325890192),(490,114912791199944),(491,131955422773452),(492,131955422773448),(505,66527030706212),(517,139652943757458),(524,113261375971486),(538,1612358492768493638),(546,927837191354384408),(552,6174711837),(564,186923084324941),(575,196819964190758),(583,139652943790294),(585,1144036915261587631),(588,46734143463449),(593,569483248557709473859642834972),(602,27985272899),(603,65289927183393321821347976),(606,2089303612203088261587729672962052),(607,169332106354748),(608,112161730027669),(610,990912328840634522),(613,69823399142073763710042258),(616,968378385838825619),(650,6577381446),(658,927841590474686518),(674,8781695141208057569449),(675,23891599365),(706,3137634),(721,23891632173),(732,69826371141694),(742,1582161660512826952449269436645382),(743,15385557452105360097316),(744,14499438098204019703812),(745,1769969080590188548),(746,14647012050793696116740),(747,27717001271),(748,14794586003383372529668),(749,14794631044877875544068),(750,15089787958356128956422),(751,131405465313438),(752,574474002033287802400930152614),(753,441403346722037801),(754,2302073),(755,3547457),(756,66527030706217),(757,8597038522895112151190),(759,572017632728244265),(760,4686017980310621388806),(761,72241988637549124581212314),(762,118788325313782835046383620),(763,8560262144282467025032),(764,14794640053176776130566),(765,14942204997467551956996),(766,3448930),(767,14351918195407746891782),(768,71939646596770362845372569),(769,14610172612439680614406),(770,3506274),(771,1121517267924459716),(772,5),(773,8781695141206178521257),(774,2285845),(775,1703910586891928834940339568640004),(776,175942530482221),(778,3252503),(780,2547993),(781,3137883),(782,3449113),(783,102816552476726),(784,6936839126393978639288086992912388),(785,3186971),(786,3219739),(789,3514715),(790,2523181),(791,1071985919098699819),(792,3252519),(794,3449129),(795,3481897),(797,1004406083547447455),(801,13422968904),(802,3449141),(803,991335),(804,9187514478338759835815),(805,819742003801809045),(806,7010591510958326538409),(808,3449143),(810,195720318345284),(811,8523817015),(812,3416379),(814,3137851),(816,12988021080252375171104),(817,391847256468676633),(822,572017629976821792),(823,3383643),(824,3416411),(825,2679109),(826,193520154026057),(827,15436234854),(828,3252551),(830,3449161),(831,3481929),(832,1441211808303513645),(838,15705358435),(839,3449173),(841,50583239622681),(842,1121514519010992287),(844,3449175),(846,3416162),(847,113261375897751),(848,12483444794),(849,11275485224),(851,10201743384),(855,15704670314),(856,2892119),(859,3514721),(860,17046847614),(861,121508518387863),(862,193520221020221),(863,3449189),(864,102265051635863),(865,549710364954050971720331018386),(866,1071986469458731210),(867,102265856147493),(868,66527836299334),(869,3416427),(872,32947139636540034250833924),(873,16644194424),(876,1040453574143418569),(877,210562651430980),(878,12215009334),(879,14228275284),(880,14362493014),(881,8892402627796626964589),(882,1071985919098699949),(885,8191322758108935610527),(886,1121523314298650777),(890,128657693196491),(891,8523628606),(892,923340188796805266),(893,441399497625927721),(894,8376949635118416141639944547467270),(897,572013784102199369),(900,1004420374849577106),(901,2924887),(902,1085496718450770122),(903,8707709976289488437291),(904,227056064061513),(905,8117553796212875288723),(907,990912328639176863),(909,1765455589385273416),(910,7139635985029474211067850486054916),(912,74961407666922430445822099),(913,115465181492113176435327067),(915,8191327264458147487945),(917,175933739221017),(919,9372026984762097524950),(921,8080520683831013228691),(923,1148544913472209071),(925,7932955736241568268435),(927,119860459299015),(929,105015844110507),(930,51509674140279809521450803599419424772),(931,195720318378052),(932,71032767724088456044175514),(934,210019204644991),(936,1004404981955256466),(938,1612358492768493606),(940,126458804224199),(942,9408956492909703970936),(944,131956362322120),(946,71939794188730202729169068),(947,927843789497942074),(949,1121517267924459668),(951,8707921672961711882412),(953,8080633286467893411994),(955,8560293671679284551816),(957,8781713157803979694253),(958,1071985919098437788),(960,139654083371063),(961,7932955736241568293017),(963,1548453),(964,968391031027605652),(966,121510733455532),(967,1085498367852232874),(968,8781695141206715383966),(1051,69823841800875090709463190),(1052,7969961829224420925593),(1053,991330),(1054,14462598659850004201478),(1055,1582191371073917402547305542893572),(1056,2089281327771555914135819929124868),(1057,9187519002281500098761),(1058,9408897944465281007823),(1061,3449191),(1062,2547833),(1063,20669898793),(1064,103916332523676),(1065,3383607),(1066,3088695),(1067,544992183921860649),(1069,14124589089193633536458116562071633924),(1070,14351864145614343290884),(1072,14499483139698522718212),(1076,169337475473444),(1077,129208120131762),(1078,463921344993206345),(1079,93700237486225270851952681),(1080,1396163717401862169),(1081,3481957),(1083,1148548761293119647),(1084,3481959),(1085,2089303614319446410256819423412228),(1086,8120664084),(1088,7010609527555657932954),(1089,1076469725167599760),(1090,1121518367436087446),(1091,195720318345252),(1092,1603335349118509092),(1093,2531449),(1094,968391031363518614),(1095,188023401275471),(1096,69826169856098),(1097,3137879),(1098,1040449725718405270),(1099,2523141),(1100,9408924972109151125670),(1101,23019380846),(1102,195719982514212),(1103,207264854605860),(1105,2924665),(1106,3383679),(1108,8523276326),(1109,3416405),(1110,999917878962200774),(1111,46734143463444),(1112,9187302805307043135638),(1113,1477227411921223688),(1114,3383639),(1115,3137657),(1116,3407993),(1118,66526628192324),(1120,8080642293666678038678),(1121,968391031161823382),(1122,22817710085),(1123,1121523864994226360),(1124,3137845),(1125,1058466323385409690),(1126,6577160212),(1127,968391031162069145),(1128,8523817019),(1130,25301082174),(1131,8523817022),(1132,8523309097),(1133,204805),(1134,25636626487),(1135,1144036913717887150),(1136,66524614721568),(1138,8117540287063797637321),(1139,66526292525078),(1140,3514649),(1141,3416421),(1142,8523817070),(1143,3416373),(1144,1720568580225490976),(1145,21542436884),(1146,8120926233),(1148,25703448608),(1149,23690469486),(1150,8781695141208057897161),(1152,196819494158374),(1153,196819964190790),(1154,210015244574799),(1155,66527366266918),(1156,8080529691030267969683),(1158,1040446975999623335),(1162,983045),(1163,71939794188723605458084010),(1164,414379000178720788),(1165,69824827408446),(1166,572013783363952702),(1168,13355655255),(1171,210015244214327),(1172,170435509993527),(1173,16040059001),(1174,25637544063),(1176,14832795845),(1177,70126220762173494508462216),(1178,1117025214779031651),(1179,999920078253891738),(1180,14228742341),(1182,169330495422489),(1183,188023401275465),(1185,1603340847549161545),(1186,186923151433753),(1187,14315015698961427202052),(1188,153937332346902),(1190,20670013476),(1191,175925820317728),(1192,175926021677081),(1193,186922681532441),(1195,20670013481),(1196,210015244607591),(1197,170430141227039),(1198,1396163716931960857),(1200,25637150847),(1202,153933574250518),(1203,175925887369241),(1204,824256599484973119),(1205,572017629976780838),(1207,195720251088973),(1208,170428262178838),(1209,1396163717200535577),(1212,66527702040612),(1213,66524480307220),(1214,15839494205),(1215,175926021685273),(1216,25636626491),(1219,3383394),(1220,544989436686442532),(1221,7248560164),(1223,391859900852396057),(1225,8892393620597372223599),(1226,186923151433801),(1227,8120885270),(1228,188022327271449),(1229,66526628192276),(1230,3088727),(1232,2810167),(1233,6174711833),(1234,20669866004),(1235,195719982514217),(1236,169328817545236),(1238,1585317651268821061),(1239,172627486793754),(1240,13208364209366475661353),(1242,229254349103177),(1243,24093122670),(1244,124258908332215),(1245,20670750780),(1246,9408681751339450286230),(1247,170428262178854),(1248,69827109412967),(1249,14832050201),(1250,13758865594),(1254,51509674140279809521464314398301536260),(1256,69824827285529),(1257,1878095057018912827),(1259,1544791303614152742),(1260,23623639132),(1261,855787295843999891),(1262,1062978719843696751),(1263,614088383898493834126666432648),(1264,837767947586076827),(1266,71032767638504118662086810),(1268,1116994970693074985),(1269,3416167),(1270,544992185599729686),(1271,131957302050973),(1272,6369374852115496924540640952549399),(1273,8523251547150365376681),(1274,1148548761561784510),(1276,1148547113099706558),(1279,3800421132487614603289),(1283,8670825501939333480621),(1284,3088487),(1286,855787295844024467),(1287,1062978720179642575),(1288,8670969634721743126735),(1289,8523251548799699968169),(1290,128656686538949),(1291,1409189),(1292,126458065084500),(1293,128657827389637),(1294,22817710157),(1295,27918327867),(1296,8458611583518269317304675373039620),(1297,10441154401987918348292),(1298,206724830806106),(1299,1148549310846885972),(1300,2883601),(1301,1144014369366466619),(1303,8523628603),(1304,123875410563966681466545386598760192196612),(1305,1703885825068828578298268649308164),(1306,11275329595),(1307,8120655913),(1308,17047027771),(1309,1022421581367271574),(1310,3969705527226055608408041352943449498923876356),(1311,14315051718962084749330),(1312,8523702375),(1313,69823149604889),(1314,960747859315217389068165971972),(1315,8117535783464170193049),(1316,20670013460),(1318,8191327264458147291289),(1319,999917329071923353),(1320,3383399),(1321,15385557452105360097321),(1323,3416171),(1324,3088491),(1325,991339),(1326,186923084324937),(1327,14499559723433250127876),(1329,195720318058537),(1330,8120664105),(1332,20670226461),(1333,23623016477),(1334,21475319839),(1335,46733405413401),(1337,1720568580225597519),(1338,66526628192275),(1340,136355146301539),(1343,8523364151435908800665),(1344,139650259116158),(1345,50583239622676),(1346,27918327870),(1347,188023938146383),(1348,186923151433747),(1349,188022327042067),(1350,1121517267924459541),(1351,193519348686880),(1352,9150620958301275152491),(1353,25234964487),(1355,8120508436),(1356,484583194241461855984767061255241351610372),(1357,2629947),(1359,10403119253),(1360,19864559623),(1361,8781690634857772146863),(1362,23622950944),(1363,990912328639266975),(1364,8117553796212875002005),(1365,190221618995229),(1366,1414224295399751739),(1367,1144036915529965726),(1368,175930383753241),(1369,8523309081),(1370,124259512279187),(1371,22817710109),(1372,75263823616291722141278360),(1373,128106796474565),(1374,1414234191004393498),(1376,8117553796213076697242),(1377,120411020501140),(1378,8117535783464169840788),(1379,990910129817329860),(1380,23622557717),(1381,188022327418947),(1382,188180185631259202587132502020),(1383,17047691390),(1384,8117526774614708150424),(1385,67103500542409781875867800),(1386,13624737989),(1387,8117540287063797620936),(1389,15838453821),(1391,22951944199),(1393,1544752266052026376),(1394,66526158225433),(1395,85772108750997),(1396,126458804109511),(1397,69521462848593783112138902),(1399,8892389116999288766630),(1400,990910129817362633),(1401,169328817414163),(1404,3416099),(1405,3448867),(1406,117579473290159396143366150),(1407,855786745484386458),(1411,14966595740),(1413,1121515067961442473),(1414,22884876320),(1415,2039954),(1420,1751954682080706564),(1421,66524614721561),(1422,102266796236921),(1428,66527702040617),(1429,3088482),(1431,8892389116449197318345),(1432,1387159818225623076),(1435,175926021455901),(1436,21475344413),(1437,8191322758109136625814),(1438,14094319715),(1440,27985240099),(1442,945890769034245238156711133275),(1443,990912328840544404),(1444,120410819035284),(1447,963155738054457713162245505030),(1450,188022327468105),(1451,70729097265498520043225242),(1452,9408897926320587399322),(1453,1144045709810909342),(1459,8670825501388973662362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108305,get4 s2108305 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108305 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c443820904bd 0xc2e01a830a8f2b 0x172187c035061d 0xd4441405d806a) (w 0xfe01a803e8f33 0xd4a01ec0350079 0xd41ad4353806a 0xc5e01a831686b7)) (q (w 0x2a1bcc03506f1 0xd41e8400b806a 0x2601a800887a3 0x1d0a01ac0ad00e9) (w 0x824340479d854a 0x1e8619585148d03 0x1e8e1ed83df0dc1 0x172423c2bd06f1))) (q (q (w 0x2532424c2bf057a 0x23e42da48599116 0x15344db875490bf 0x10a413f85a48eab) (w 0xaf450348638a0a 0x219e20f88ac90cb 0x17243ac3e50ced 0x21fe22b811906fa)) (q (w 0x1162441c3dd126e 0x118c4cd487f90fe 0x22860db82769117 0x14b2453c553169d) (w 0x15d434f48ad83f2 0xba413948bb8ae6 0xed419e48bf8372 0x234e27e84ee876b)))) (q (q (q (w 0x7940f1821304a1 0x6e4004841a91c7 0x13742c3841a91ef 0x1b8247cc7910326) (w 0x2c01846e18016 0xf8c03348ff8676 0x123406f84e70836 0x15942b3869e9217)) (q (w 0x15b42b5869e921f 0x24461f186b88ad7 0x244e06e83e30835 0xb248fc00b0d71) (w 0x249644a892381ba 0x24be13e804101f9 0x24ee13d873b0059 0x9ea45dc0df1175))) (q (q (w 0x268a4a0c2eb01b2 0x6cc13c494b88c6 0xff40a180b292ab 0x257e0d9827a8287) (w 0x32393c41d0e4d 0x25b617589638016 0x16f4035802d11f1 0x9ea4bac2e905d6)) (q (w 0xc420d858b005e 0x25d64ba85c11176 0x9642e084e70e75 0xbac47f44e79226) (w 0x25d448984e705d2 0x2c0dc873a89cf 0x6e449d491384b2 0x162401884f09277))))) (q (q (q (q (w 0x122c48981b91276 0x83c0fd4913891a 0x58c12b82af0c76 0x180627a860092eb) (w 0x28c2469c33911a5 0x197c16e49778212 0xcec06a869e85bb 0x21f232fc413082a)) (q (w 0x26161ff8983813e 0xf742628a1508b9 0xb5c16c883c931b 0xb6611c82f085af) (w 0x264602e837d07a1 0x172420c84104d1 0x21c440a499b857e 0x1ba42c887dd0f6a))) (q (q (w 0xa642d6499f8c9e 0x16b24d9c45b1357 0x12a41f949b79092 0x209419587f887e7) (w 0x20d42f487ca938f 0x272e548882c9393 0x273e40389530f65 0x27563f68a6f0f65)) (q (w 0x278e3f489510f61 0x2d2257c4af09a9 0x279e0808103027a 0x48a4fbc36107f5) (w 0x58422d49fb826e 0x16fc22d49fd82d2 0x20d442b87de9403 0x14aa501c7cb1052)))) (q (q (q (w 0x1fba502c23d046a 0x24da503ca390b26 0x204a505c16902c2 0x1fe43ed87b313fe) (w 0x26324ffc8250f8e 0xd5c18e4a2d9356 0x292e20b84969463 0x27ea52ac3e500d1)) (q (w 0x4e42d649fb8122 0x28c424b84170d82 0x16fc18e836100e2 0x24e452a845d08ae) (w 0x1be418f4a3180da 0xf9403546f98016 0x299e243845714c3 0x27f453386f91401))) (q (q (w 0x27f451882ef1272 0xe242054a019272 0x102a518c45d0242 0xd8451883e107ca) (w 0x26cc2df8939063a 0x38a4d9ca011272 0x271418d4a01812a 0x27ec538cac306c2)) (q (w 0x26cc50585ad131a 0x29ee0358a1494ef 0x28b64d98a2d14ed 0x1ea2176c07105d9) (w 0x1c5253bc7e51332 0xa4c3f7471591b6 0x1f4c43787be91b7 0x21be2bc81928f7f)))))) (q (q (q (q (q (w 0xeec389c3e50e25 0x29ec22b4a7d8016 0x1dec3b24a7b809e 0x16c3b74a91847a) (w 0x117418f85870edf 0x1d9254ac9390df2 0x115c1e1831f00b6 0x27f45488a9514c2)) (q (w 0x16fc24b47659272 0x27ec0478937111a 0x1a41b0835707f6 0xf740388a9115aa) (w 0x27f651687651416 0x116456a89fb13ed 0xbba4fbc3dd08ae 0x282c4fe89f70b7e))) (q (q (w 0x1162177ca2d0eca 0x1d960b0806707ca 0x27f61f28a110015 0x14b42c382a508b9) (w 0x2b0402e4a0b8a52 0x16b415e82bf0532 0xbbe17789b307ba 0x26c09149b39262)) (q (w 0x1294278868c9423 0x228e4518746945b 0xbbe17784731365 0x19a4d9c6c108bd) (w 0xacc58d4a91813a 0x19c12c809c953b 0x281a55fc16502c2 0x1f8a501ca0311aa)))) (q (q (q (w 0x28e43f84a07917a 0x2b66152845e9583 0x2a4256ec8bd0dbd 0x96c1c44a918b12) (w 0xc6a576c58d15c3 0x7d42974af58a06 0x201c45e883095ef 0xb7c12b8b569603)) (q (w 0x8d4117821a9607 0xe7c239831e960b 0x20942a6882a9613 0x2c4e0ca83f29623) (w 0x7f411f84df0b19 0x117402c8a10962b 0x2c4e58986ae9423 0x115c4fb806f1429))) (q (q (w 0x2c7e0058122962f 0x115a590c2cb0fd5 0x2c8e56a831b073e 0x9ea592c4d10711) (w 0x2c9e005802d0832 0x2cb622b8b171271 0xc6c599c9c50b59 0x27ea59fcb09166b)) (q (w 0x26345618b4382c6 0x12ec04c858c9697 0x117402c875109ea 0xd845a5831f1272) (w 0x2cfe5848b2d167e 0xc7a5a6cb210b69 0x2d3e1ee89311666 0x1b0413d4b3f967e))))) (q (q (q (q (w 0x2a54296845d0466 0x2440334b519272 0x1b125a9c45913ee 0x1b1656a850d0ab6) (w 0x2d5e22b8b4308b9 0x19a5aec923082d 0x23c1c4411d823a 0x19741484b5f882e)) (q (w 0x2540388a4a8cbb 0x117455388ad0ea2 0x24e402c805b08ae 0x1f32456cb09063e) (w 0x28e45018a4b85a2 0x6f413d89c91407 0x2d7c24b806d02ce 0x83c3be84a50b12))) (q (q (w 0x2d4c0a082c106fe 0x15f44568ac316ae 0x2c242e2830d0b5a 0x13d41ab836105de) (w 0x1c32456cb3f0d8a 0x1c362c383dd1272 0x1c344568b3315e9 0x2852456cb3f1612)) (q (w 0x2d0c1fd49c9877a 0x115a58bcb17131a 0x13c259fc5c11392 0x28025b0c575036a) (w 0x6cc139827b04fa 0x1dba593cb271403 0x1dbe25c831f1272 0x14ac27881f3048d)))) (q (q (q (w 0x2254242869f0ad6 0x15ae25c8a0f0826 0x1cc29582330325 0x12e450784890b76) (w 0x58c58f4b6393f2 0x14a43b980590ada 0x1dbc56a831b1646 0x1dce27e8a0f0972)) (q (w 0x15ea58fc25900cd 0x2d4c1fd4b6580da 0x8960bd822496d3 0x125c296807103f1) (w 0x2a9c36084170e5e 0x24e402c805b08ba 0x1fb20fcc931063e 0x14ba397c7db124e))) (q (q (w 0x2c52493c529046e 0x13f42ba89e104aa 0xc7437c805900b6 0x29c42d64255863e) (w 0x285422e8b5704aa 0x2cb445682ef090e 0x22b42e542559612 0x24e4508425584aa)) (q (w 0x141c1b08b4b063e 0x2c2459688ad04aa 0x15ac5b1849684ab 0x143c4fb836106ae) (w 0xbbc507876f0ee6 0x15ae12a8b09115a 0x1f6c53b82c5051d 0x1b9c45a86e90cb2))))))) (q (q (q (q (q (q (w 0xb1433146f98b22 0x1fbc40a87dd0f6a 0xac40bd80fd0df2 0x14b45a885ad03d2) (w 0x121c2418a950ae2 0x278436081f9020e 0x16422b845d16ae 0x3f6584831f1272)) (q (w 0x267a0fcc08f0059 0xd4162826111de 0x21f43f787dd0da6 0x1df42c481f90bd6) (w 0xb0424185bb041e 0xac404f81410b96 0x3f42d68ac313ee 0x14241b0836506ae))) (q (q (w 0x22b4177856b0a0e 0x1f3207ec2551612 0x7e42f5425594ee 0x2b0c2448b5286af) (w 0x2a9c49c8ad506c2 0x22b42e58b0901fa 0xb143e840fd969e 0x198e16287da8ad7)) (q (w 0x1f943e982c50f7d 0x11742438a148d83 0x260448f46f988b2 0x2c41fd476f8ece) (w 0x1efe0af845a8ee7 0x1efa456c15f0835 0xb2c3f447bf82ce 0x23061f088c093c3)))) (q (q (q (w 0xb2508ca2b0fe1 0x28d43f54095812a 0x28d651a87ec9457 0x16d4590854d13c1) (w 0x29de16587e094e3 0x1f0a54ac2c50fad 0x170c07e4b1592ae 0x2d2e03789fa965b)) (q (w 0xf745ab898d142a 0x2d464e38812969f 0x124a5a9c1f9035d 0x59c0d7449380e2) (w 0x2c965928497163e 0x1eec3f482f30f99 0xeec5928a3916c7 0x141427c8b5716d2))) (q (q (w 0xc7c18d83dd1586 0x16b42ce859f138a 0xc3407e8b2d1612 0x15744c840fd85de) (w 0x2cb616887dc964b 0x1f5a5b4c8ed0d71 0x1e043ed4b6b85a2 0x1ac033886e96db)) (q (w 0xf94006486f80d2 0x1b4c58986a296df 0x2dbc38685031627 0xf941ee830d063a) (w 0x2dbe27c831c8e1b 0x14925b8c5c30e19 0xbcc3ef4b7385e6 0x1a3c4e74b758f96))))) (q (q (q (q (w 0x2dd458885b10e02 0x38c13a89cf904a 0x2d605a817b020a 0x1efc13a89e7139d) (w 0xc345b8859f016a 0xf941f0858b05de 0xd8402c893916de 0xc7428284ff06ca)) (q (w 0x2d61ee831f0e1a 0x21d4351827b16e5 0xbc016806b00ce 0x24e428280b5124e) (w 0xf943868b6f063a 0xc342c3858b07ba 0x1c4c00640b585de 0xd9607e8939063f))) (q (q (w 0x1c361df83c309e1 0xd944c681210019 0xc34589436581fa 0x13d427b8ad50e26) (w 0x16321b2c0fd06ca 0x24e6006892784b6 0x24ae369892b0d71 0x21fc4e7c2bd0b59)) (q (w 0x3f25b7c0b501fa 0xd9425c80b51272 0x13d427b86c49273 0x1f621b2c3651272) (w 0x46402e44f585a2 0x1b1622b8459072e 0x171453d8a1b063d 0x1ae249cc0fd016a)))) (q (q (q (w 0x19dc35789391382 0x29ec50d87130da6 0x24e61b280b501fa 0x1a8c2ca8195113d) (w 0x24e244fc6d30cee 0x2d6453e4b6f96de 0x2dc6244825b0242 0x11745b9c29f0a5d)) (q (w 0x1c4c495852896ef 0xaa412d889e9257 0x24ae186892b08a6 0xc344958b71113d) (w 0x2dbc49c80fd05de 0x17a4369489f86ca 0x162415481210d46 0xbbc186889f094a))) (q (q (w 0x24b448f45e981fa 0x21ea351cb251322 0x2b2c483834d0796 0x120c370832b13da) (w 0x9ec36e88dd0d72 0x229445a86a30b12 0x164c37786e70cfe 0x1a433b864300d6)) (q (w 0xbc016820b0456 0xe5c3898aa70da6 0x2bd4281805900b6 0x3f4177830d0bd2) (w 0x2dbc49c8365016a 0x2ddc1cb8848869b 0x162422989e48bd3 0x1c4c0c086d28d47)))))) (q (q (q (q (q (w 0x2d415885e90d46 0xbbc07e893916de 0x15745b44181869a 0x1b4c14f852d0a96) (w 0x2bd41cb871308ba 0x24e405a834d0302 0x16ec2bd418181fa 0x1a4035829f0a5a)) (q (w 0x17a4351871308ba 0xbbc5b781810b5a 0x24e41b280b501fa 0x16741cb8a308303) (w 0xafc15e805d0b86 0x16b40c080b501fa 0x60415e86c48303 0x2d605a80fd0b5a))) (q (q (w 0x16d207ec8dd0fb1 0x2d84287418196da 0xd360ca87bc85df 0x3f21b2ca710b61) (w 0x1f122aec5b10a9a 0x15e22f4c74714c6 0x2c2405a46c58786 0x1f660fa8352816b)) (q (w 0x209c3e482f30fb9 0x21ee15e888085e7 0x1b4a440c20f047d 0x113457f489f95ba) (w 0xb2c508444d8b16 0x209c4d387c89257 0x209c21a882c925b 0x24e657f878c886b)))) (q (q (q (w 0x187a4c8c2df0015 0x2c369461f84ae 0x8ee11d857a934f 0x13a399c25b0e65) (w 0x1e3449b49e594fa 0x28c6596883493db 0x2772538cb110b65 0x1c0414885b303d2)) (q (w 0x1e3456845b38cb6 0x12c4269465b93da 0x29f6067802c93bb 0x2b465a3842b153d) (w 0x28f405482bb04c9 0x23b42a885b505aa 0x23ac39887690f26 0x1b9c45286e911de))) (q (q (w 0x21a42d64add8b26 0x2b72434c473168e 0x21a440187c3032a 0x164c05a86e911de) (w 0x2ca40ca85330a6e 0x270634689c10f86 0x17fc2fd814d166d 0x1a0429c86cd0d9e)) (q (w 0x1b343ca85388d03 0xb5434046cd8bfe 0x23bc47685550d9a 0x1bcc2f386e7114a) (w 0x1bbc43c8637003a 0x23ac2638b290722 0x760ca85930dd2 0x1db439a88230f8a))))) (q (q (q (q (w 0xe4634689c10f2e 0x20f4106814d0941 0x1a0602488610d12 0x21fa366c37d0749) (w 0x9c26b476d86a6 0x7d402e47c58052 0xe4e1c984c290ff 0x7d415e87330ced)) (q (w 0x46443f46778eda 0x83243fc2a9054e 0x21944cd49c18d0a 0x144400e499b90fe) (w 0xe34261401d894e 0x17fc342820d062a 0x2b7624e849b029a 0xdf41e984770749))) (q (q (w 0x28a400e4af58a76 0x21e435b85470f8a 0x1ba437786f111d6 0x16b200ec4a70b26) (w 0x7fc3dd805d057e 0x11ac23686811472 0x24142ab8add08c2 0x1d3c38c84a70b62)) (q (w 0x23ac45286b70efe 0x164437486e70de2 0x2bd41a2801d0f7a 0xe44286853b016a) (w 0x266c12b8b6a803b 0x16d41618a390fd2 0x2bd42c886e7114a 0x143400e853b016a)))) (q (q (q (w 0x1ec17f401d8722 0x11c41d2407b80f2 0x14f41be83d30632 0x6f413c8a0288d7) (w 0x125c24982bd0e2e 0x1164262805d011e 0x2a7c0a0828b04de 0xfe45638b470856)) (q (w 0x11cc29d80b50b5a 0xe4400e846b07ba 0x1e34441401d8a1a 0x8340b9849e837b) (w 0xb7c4d34279907a 0x8340b8439185c2 0xcc42694171907a 0x1a240b8446b8aaa))) (q (q (w 0x2a0b8c04910c2 0x14b2238c48503ee 0x269c1bf855f15b2 0x1c7224fc2e105be) (w 0x1adc131884f07d2 0x1554327865311de 0x6942f78269062a 0x1cf43ee8a3105e6)) (q (w 0x65440488270f3e 0xbd44d341a58f92 0x127c16f82e10b0e 0xd140d282571336) (w 0x7428680b515ea 0x1e3c3ec8a0a85e7 0xb7c4d3837f0abe 0x69412b899b02d2)))))))) (q (q (q (q (q (q (q (w 0x2d457a834505e6 0x1f244f4850d003a 0xaf43f741a5803a 0x2d1c0a088d900ba) (w 0x2bd40d284730b5a 0x2d400e87c90a1a 0xea43438278834b 0x29ac13cc49b10c2)) (q (w 0x24b40ca85a31662 0x1e7c3ba873d068a 0x10d4404896f0f92 0x1afc322884b0d6e) (w 0x16c40d187010e0a 0x15343e4850d0eaa 0x7441381a5105a 0x16c446488688347))) (q (q (w 0x2d43e481a3032a 0x209c0d2882d0a9a 0xe0a00ec57f003a 0x1ccc36941a380d6) (w 0x26043f141a583ea 0xbd64f085b485e7 0x10d62c886e7114a 0xfe224fc9810fdd)) (q (w 0x41c4d7454d87ba 0xaf44fd45ef88b2 0x2d1c1be84c1023a 0x11cc49b84570b5a) (w 0x130629d80b507ba 0x69217cc2b305f1 0x29ac19641a5857a 0xcb651487e3039a)))) (q (q (q (w 0x24142ab8a771302 0xd4c0ff85b10b6a 0x2624103832c8c9f 0x151c4c087e11286) (w 0x21e43e286e911d6 0x1bc435b84a70dde 0x16d42d88557120a 0xcb62c886e7114a)) (q (w 0x229417a88750ced 0x155e32385910dce 0x7d457b85890559 0x1f143274653857a) (w 0x1b944f084a50a8e 0x194c2d885b50a96 0x23ac43c88a50d6e 0x1ba437786e70de2))) (q (q (w 0x11cc22384490b22 0x16b2327c53b06a6 0xa6e2c4852b0536 0x19de1be85810749) (w 0x152c161829b1336 0x14ec05a85b10b6a 0xa6e2c886e7114a 0xcb417946818c9e)) (q (w 0x1a042c886e7114a 0xb0c1ab42f38a06 0x14ac2c485b50e9a 0x1b3402e82bd041e) (w 0x5042c886e7114a 0x16b45a385810afa 0x193c29d80b505e6 0xa6c21a42f38a06))))) (q (q (q (q (w 0xa6e281864f05e6 0xd4c22384490ca5 0x7414d855685e7 0xd4c02786d28537) (w 0x1b6c4c041a5834a 0x26ba196c31308c2 0xf8422c81070596 0x1a6432c893f102a)) (q (w 0xcb424f87010dfe 0x130440481a50fde 0x140c14d87fb104e 0xbcc4db41a5803a) (w 0x2d417986770a76 0x6942c2849f0a76 0x69614d8827094e 0x26d4367846d0bf5))) (q (q (w 0x250c10381cd0a72 0x11b416a84a28537 0x14dc2a98551136a 0x25bc4a185b10b6a) (w 0x1fd44ac87f685e7 0x201414d8988865b 0x23ac4ac85470f2e 0xcb437886b70dd2)) (q (w 0x200a14dc6e7114a 0xcb414d882305e6 0x1ba437388eb114a 0x261214dc68d0b22) (w 0x15fc05a85ad0562 0x140c14d83dd08e6 0x224200ec1a5003a 0x7441688270d1a)))) (q (q (q (w 0x12ec493401d834a 0x7c60f882a6834b 0x20a214dc2350551 0x20d4179c5931412) (w 0x1b940de401d803a 0xb2c15985b2865b 0x14bc1de857a86af 0x150c03b82490efa)) (q (w 0x7600e85ca886b 0xfe203ac3dd00e9 0x8cc0df44478856 0x128e0fa8732893f) (w 0xfea260ca9f1319 0x13042a64503953e 0x14c26144c187f6 0x14a2a3c4a7110e))) (q (q (w 0x10c42e45578146 0x15f605880748087 0x16062df879d08bd 0x1b7a2d9c0d10059) (w 0x171400e464f8016 0x4843a487328cef 0x27ec5a346818b0e 0x1a260bc800e8d0f)) (q (w 0x2caa38cc68d1075 0x112449c471d8d1a 0xcb61bf832c8e93 0x27ea343c687126d) (w 0x1d5649b8b4702c2 0x1a1a3bfc39908bd 0x594081479793ee 0xdfc372415b82b6)))))) (q (q (q (q (q (w 0x116408e87968f3b 0x1b7a3e2c3dd08e6 0x80442d42e385c6 0x281c50e8a8915f2) (w 0x1c7c3ab87850fc6 0x90438746df9156 0xacc17c818b0522 0x7fc36f870f929a)) (q (w 0x11841a985a70b56 0x1b7e161865911de 0x211408389af0ecd 0xba417586df08b2) (w 0x19643e285c10586 0x164437985e70dd2 0x191c3f446df803a 0x16ac161870e8f8b))) (q (q (w 0xb1429247d98b82 0xb1432387d6909f 0x150c3ec485b8f8a 0x1f1442d85ef06a6) (w 0x1ba432c88ef0dbe 0x742c886f30bce 0xd4c22586e48bdf 0x18bc147444b8b0e)) (q (w 0x27c0a3810708aa 0xacc17d887d02da 0x179c37486590b0e 0xe4a147c5910de6) (w 0xac45564393871e 0xa3a22ac5ad0a56 0x1f1422a830f0b52 0x1ba432c82c30b0e)))) (q (q (q (w 0x17bc2e0844b0b22 0x26cc2f5428f803a 0xb8a225c5890a42 0x22ac44f822b0042) (w 0x253400a85910dd2 0x164437488ef04b2 0x112c2c682590d42 0x16f423c847308c2)) (q (w 0x216c387401d803a 0x23bc32c85e70fda 0x742c986e90de6 0x150c14786770b56) (w 0x2b442a6401d86a6 0x1f1442d829285c7 0x2c7c2c986e90cb2 0x16b404c82b1031a))) (q (q (w 0x41c290851b0b1a 0xa3c00e845908ae 0xf9433b800c803b 0x7633b8509003a) (w 0x1a72147c2e90b81 0x1bc176444b8d1a 0x11564f785ac85db 0x1f343f286890f51)) (q (w 0x201c4a487b28b7b 0x7600e87188bdf 0xe0a317c4730d0d 0x25243d44689877a) (w 0x2a42ab46df8fc6 0x7433b88308dcb 0x47608e8458803b 0x88c22b86bb08bd))))) (q (q (q (q (w 0x88e1f084150826 0x19de40386930f65 0x1f1a35dc06f16c9 0xeb625387ed075a) (w 0x1f6600e85c90a15 0x743ec84ff0759 0x1a3429d8356875b 0xacc32286fb094a)) (q (w 0x1f0c27f87f5162a 0x1fa441288031052 0x14521abc01d075a 0x88a1d6c813138e) (w 0x129c00e83ad0b3a 0xd5c2828501104a 0x29bc3d54223803a 0x6ba1abc7e114ee))) (q (q (w 0x275440343ad81ba 0x19da280c2c309ff 0x88a28ac7ed0566 0x2d3a111c01d0b86) (w 0xfe409b80b5061e 0x11cc2ce83fb126e 0x7600e822307ba 0x109c09bc2830b49)) (q (w 0x19de21785a48447 0x31a37dc2ed0b81 0x12643e347c38c2e 0x13fa24cc7b30ff2) (w 0xe6c2a444ff8596 0x16b409c82c08a93 0x25cc3e845498a92 0x19da3ecc7ff0f5a)))) (q (q (q (w 0x13fc3f646778506 0x1e54368854689ff 0x153c0d584ae8feb 0x1e5444789470bfe) (w 0x2a2c51144af943a 0x12cc46d8a6b0222 0x196435b84070962 0x1bfc38286990bfa)) (q (w 0xacc16589810e02 0x209c4048815106a 0x10a258c73d0eea 0x155c02489470d06) (w 0x28c50e8795031e 0x1260b9849c8087 0x153e164817311c1 0x24aa2a6c4730a99))) (q (q (w 0x6e40044557851a 0x1a0e1ed87268013 0x13a01ac3df0069 0x11d42be472796e2) (w 0x15f649780fe88eb 0x1d9239ec5871521 0xfdc5a7476582d2 0x1146236845087ef)) (q (w 0x23e2236c06d12e9 0x15d448947958d3e 0x21a60368a0090b7 0xb8a441c58910dd) (w 0x9641d642e388e6 0x22462d78180875b 0x28f244fcb1707f1 0x28a40b848c98aa2))))))) (q (q (q (q (q (q (w 0x546009815082e3 0x9ac06280c31081 0x1cee12c873a9083 0x194a470c2591281) (w 0x5a423646538a86 0x216e174885a88db 0x892441c25b1105 0xf7444f42258076)) (q (w 0x9840c78a32913f 0x2c32148f984be 0x170c51788328c87 0x244e2e487ed0b92) (w 0x24ae3db89990fbd 0x263a2e3c5c71049 0x2684438492d8566 0x4440c38a22925f))) (q (q (w 0xa4c14883071516 0x1a6432c8407080a 0x260422887010dfe 0xacc2e3882913c2) (w 0x200c398880f0fd2 0x10ec48984a70ed2 0x61e49e87b68223 0x12c4183c5c51061)) (q (w 0x44608887ef0876 0x25ca258c27d12a9 0x27c22e3c9991342 0x17544a38627056a) (w 0x3a15ac4ad1632 0x3e0bc89730c32 0x79c0f1822d037d 0x8b6372825e837f)))) (q (q (q (w 0x186613a864904f5 0x4de2178505026d 0x1a412d812116b1 0x244e05387b28c93) (w 0x1a3c30e864505f9 0x24f616888409273 0x1eca4a0c5c9100d 0x1fe449c85050cee)) (q (w 0x1e6c39c8699127e 0x6cc4f246778382 0xd4c1be87bf01c6 0x266c13a8273085e) (w 0x95c13f85a510ca 0x1efe28282c316da 0x25fc55282b902e1 0x155409b87b302f2))) (q (q (w 0x4441a287bf0b6e 0xe43b887390b1e 0x17242e188251066 0xd3c1038acc8073) (w 0x19fc261888912a6 0x1a5c34d88eb1156 0x1fe42028313039a 0x25644158039138e)) (q (w 0x19dc33386b50e02 0x1e6c39c88330382 0x25042288825094e 0x72201cc5c90b86) (w 0x95c0088277033a 0x1ecc3ed85ed0502 0x29c05c893d0bea 0x2694203846b0622))))) (q (q (q (q (w 0x1a6442584c7143a 0x1a3c31a86450ca2 0x129c3cd87390d7e 0xdf418f4011832a) (w 0x95c432899b06a6 0x20ac2da82c316da 0x2094008870112b2 0x2222008c4511066)) (q (w 0x654008893f0e16 0x209425380390f8e 0x170c2e4858f0222 0x95c45840119282) (w 0x172400888128073 0x5d60ba849c8023 0x9ca0e4c32f13b9 0x2bfc0fd420784ae))) (q (q (w 0x14c4530858083f7 0x149430f89bc84e7 0xaaa18fc4190d3e 0x2b821a7caf7089e) (w 0x232c19f444f87c2 0xe240688121082e 0x109c1f085a50a0a 0xbc13b45558506)) (q (w 0x4bc13b4581805a 0x37417088cb0bdb 0x9fc2c084d10242 0x8ec0f2458184ae) (w 0x2bdc21a877d06fe 0x66c50b80570a86 0x1684211803f037e 0xf842c6844f0b3a)))) (q (q (q (w 0x1674471423b8b02 0x10d61c4802f00d2 0x16ac42485a90d99 0x121416c81dc8beb) (w 0x1a04154819b00ee 0x232c1ec85f50e66 0x16041f084350242 0x7dc34f40778b12)) (q (w 0x105c209873302ce 0x232c1ec833f0bea 0x1dc2d083890242 0x8ec1f0803f063a) (w 0xdf438940778022 0xbc216cc5ab1092 0x1a0415481f7090a 0xe2409082d90e66))) (q (q (w 0x8ec2c480770846 0x1554008858107c2 0x11c439940778022 0x48416c84151196) (w 0x109c1f0838901a2 0x11c4340423b8932 0x48416c88cb055a 0x113a18ec589001a)) (q (w 0xc742c6823b0846 0x1de008807707c2 0x201a118c23103c9 0x256427a407780ee) (w 0x8ee5388b6b14e2 0x212218ec9490f4d 0x19321ecc5ad074a 0x1ec221ac25705be)))))) (q (q (q (q (q (w 0xbf6398879305fa 0x441f084bb1371 0x112c37f401180ee 0x1dc41980110476) (w 0x117c37a84588023 0x8ee27f883280ef 0x238a225c27f1615 0xeb44f344718832)) (q (w 0x26042538584875b 0x4441988250fda 0x13d628282228023 0xf5a27fc2d104d5) (w 0xdb61b7836d073a 0xdbe2ae8b6b0b69 0x421ebc0d1082d 0xa6c15640118b92))) (q (q (w 0x15562c4827a8537 0x79612581b303c9 0x35c14085ed0395 0x16062118b0a8397) (w 0x17b6018802d0835 0x285a008c5c30021 0x96c48445f58432 0x10d613f84348c9b)) (q (w 0xf0627583c109d9 0x13a20ddc9b90375 0x13a233bc3bd0772 0x13a366c4ed0bbe) (w 0x12e4006833308ee 0x1c2e13f8a128deb 0x1db414e85430b59 0x2dcc22d429d8b1a)))) (q (q (q (w 0x266c2a0837d0b5a 0x13c437829d0b16 0x7d41a7429d8022 0x21241a98479061e) (w 0x1634441834f88ee 0x4414e8353089a 0x113624c8806853b 0xa7222dc04f0019)) (q (w 0x1aa398c0110dea 0x2bfc1a94793809e 0x16240358121009e 0x1b3214ec731053a) (w 0xc427647318062 0x23743e847bf805e 0xa762e4829c9107 0x2d6a458c3e5124d))) (q (q (w 0x21bc150877d00ce 0x26e4151845908f2 0x9da150c8b10b1a 0xbc03382f10b3e) (w 0xa842c58a55005a 0x15e2150c8b10f7e 0xa84008423d847a 0x4437a82a1853a)) (q (w 0x4bc3cc84ea8af3 0xf943df458b8d9a 0xcce3bf83328deb 0x22243bfc1950f8d) (w 0xfb434888730ff2 0xd9c04f87bf900e 0x13bc13881b7013a 0x1efc489880686cf))))) (q (q (q (q (w 0x9de2cf8277019e 0xd9c27d84f909be 0x1c4037829d05e2 0x24c42308589094a) (w 0xee41de83b3009e 0x44035812108be 0xa762bc82a10b0e 0xa860908333009d)) (q (w 0x14aa14ec5c90539 0x1eaa199c1f50a7e 0x6ea29fc313128a 0xf0c27484fb14c2) (w 0x44038870d077e 0x7ec15741bb853a 0x125c2ce844e83f7 0x1634458829d0e62))) (q (q (w 0x101440945798022 0x6ec03385788b3f 0xf8420541bb9162 0x6ee458829d0376) (w 0x1b4033825b03f5 0x8dc32680688817 0x8cc32642378d8a 0x8dc3c884ef00d2)) (q (w 0x4bc11e84ee846f 0xd9c1784237846e 0x27940fd84611262 0xedc1e1806b0242) (w 0x129414e823700e2 0x6ec25c85890b0e 0x191413042378022 0x1c044488832847b)))) (q (q (q (w 0x50405b81cb047a 0xa6c04e82b1013e 0x1e4424b81210822 0x8dc27183bf0062) (w 0x6ec2c48587053a 0xbc40fd40b78022 0x105c068844c846f 0x194413543678b3a)) (q (w 0x161c1b343b78e02 0x6ec00684dd09f6 0x8dc249801109f2 0x48425c8589053a) (w 0x4405b81bb001a 0x137c2528276846f 0x13e4006846109f6 0x27940dd85890022))) (q (q (w 0x3411b829d0926 0x264439d4277816e 0x3411b82770902 0x6ec14e80b709be) (w 0x3d401e40b78022 0x108c2fb84170b4a 0x2da07ac5870672 0x5a420540b78b92)) (q (w 0x6ec25c80b7023e 0x1cda05bc011053a 0x170c05b41bb85ca 0x9de2b18790846f) (w 0x27ca14ec2690fb5 0xd9e0db827f0bc2 0x151226fc33d0d99 0x13cc13b44e38ada))))))))) (q (q (q (q (q (q (q (q (w 0xf7437c8b4684ef 0x15161d080b489e7 0x14b22b6c16100ed 0x12822bccad50742) (w 0x2b41fe45e18d62 0x7cc124823e8bef 0x11c42ef823083e7 0x27b43c685028463)) (q (w 0x213c3b3447187ba 0x196e1ee865a8a07 0x321a1c34306d9 0x15cc37d427784ee) (w 0x15b62b685c08d63 0x137e243848909bd 0x15a425c825b0715 0x32362c3dd10d6))) (q (q (w 0x11cc1ee83ff015a 0x17142a685c3086e 0x1a42dd87908df3 0x122450d84730e26) (w 0x1be459186f9090e 0x1c841fc46f987ba 0x11cc034812109e6 0x121c4b185c307ba)) (q (w 0x13ce37c85450912 0x68c2e0839b1355 0x13c092858d09b6 0xf740d1c45708b2) (w 0x171423984f30df2 0x121c244819289b7 0x136e36284da89e7 0x227c0348721168d)))) (q (q (q (w 0x258c26d85c30a8a 0x151623984870912 0x214c14ec6630539 0x20c43f6859b0dce) (w 0x15d4277819d0372 0x136c243833d0a8a 0x121c4b145458b86 0x13ba2a2c5450912)) (q (w 0x1b162ba81b5067a 0xe0a2a2c5c50a89 0x1be62a4806f00b6 0x18ba37dc7550b81) (w 0x2b5422c85c50df2 0x151426d83dd08ae 0x15b6037856c8a8b 0x1b322a2c4730a89))) (q (q (w 0x13cc2e1833d05de 0x12242a284b90ad2 0x15fc29542ef890e 0x12e419e80730466) (w 0x13cc17784df0ad2 0x15142b484b9090e 0x27e4239875485df 0xf7417784df9646)) (q (w 0x68a177c54509b6 0x1bea0d1c3dd0906 0x22b43cb44db8906 0x2b540d184db09c2) (w 0x120c1ee845708b2 0x1e4a0d1c47305de 0x6ec43b879108e6 0xa842f644db8906))))) (q (q (q (q (w 0xf7426d857309c3 0x68e17781a30906 0x15b426dcb230c5d 0x68c177848307ba) (w 0x1a2402d865a89e7 0x1a1c0af84150842 0xf7422b845915aa 0x13cc0d182ef0906)) (q (w 0x21dc3ca415f88e6 0x12e424181bb065a 0xf7426f41a38ad2 0x57c17784830346) (w 0x16340d2812482bf 0x57c25d815f07ba 0xbbe15989848347 0xf74196c8310fda))) (q (q (w 0x1d4226fc1a30b86 0x26c0c6c18d08aa 0x12240af84df131a 0x160a0d1c4730346) (w 0x86612681e70432 0x134a0d1c5c50345 0x68c22d44df96a2 0x116c56a832c88b7)) (q (w 0x170c1ee81a308ae 0xf1c4c941a38b8a 0x68e23981a2865b 0x116e46d8a9b12fd) (w 0x14b422e829f0b59 0x16344cd86a30a82 0xf7432489e5024a 0x16ec2df84730912)))) (q (q (q (w 0x164438886e689e7 0x120c3fc88251026 0x17142e1883102be 0x136e1ee84da82bf) (w 0x15062398543139d 0x68e0d1815f037a 0xf74239811d09b5 0x2b4a0afc1a302be)) (q (w 0xb8c22e41a387ba 0xb8e1ee83190736 0xb8c1c1871300d1 0x77a171c48702be) (w 0x260c5a444db89fa 0x16b415888490632 0x2d1a171c2e302be 0x90e1ee83f90486))) (q (q (w 0x122424382e312c5 0x142401e836a85c7 0x90c0a084548a13 0x26322a2c15f168e) (w 0xb8c2448545031a 0xe0c1cd8b32831b 0x121c1ee8b4716ae 0x6744ae87a48a8b)) (q (w 0x16fc532823f03ce 0xac410a8217041e 0x83e29987db0b5a 0x204c1078b3d0985) (w 0x1ba437388eb10a6 0xa2a107c5930512 0x83c174827510d2 0x120c0cf85c307ba)))))) (q (q (q (q (q (w 0x45c1b0836300ba 0xfdc4c683fb0132 0xd42a2830d0632 0xb8c0af83dd031a) (w 0x11cc244848712c6 0x6362e188310b76 0x116408c8a7b0485 0x6341ee815f009e)) (q (w 0x111c0d1420f88e6 0x57c0c681a387ba 0x85e1dc8076842b 0x16b210ac4730429) (w 0x19642f48533157a 0x16543f686e911d6 0x2cfc35882c3036e 0x1164083830d09de))) (q (q (w 0xfdc561836106aa 0x28544e4815f041e 0xf740c6847308ae 0x15c091809b042a) (w 0x115c50a854900de 0x6341ee847308b2 0x116a04dc215041e 0x27243da82b303d6)) (q (w 0x116422b8075020e 0x6340af83dd08e6 0x26c3f7821507ee 0x49203ac5c3041e) (w 0x636435809b8126 0x1bc447482ef0b79 0x6cc0f9420f8b22 0x9bc16085bf0016)))) (q (q (q (w 0x148428e85ad0282 0x1ed204dc09b0b1a 0x1fbc3ee8815001e 0x27c284809b041e) (w 0x2d5c0c687590766 0x15345a4842b09e6 0x57c2e183dd08e6 0x1224243848300ea)) (q (w 0x3c0d1815e801f 0x15a41c5400f88e6 0xac1a1409b8972 0x10ac23a830f016a) (w 0x1d404d84870906 0x21c4292402b82be 0x1a437084450a06 0x6362c886e710a6))) (q (q (w 0x1b4a025c04b133d 0xb0c58d418d831a 0x1a9c092827b0566 0xbe350802f0da6) (w 0x13cc0158709031a 0x1d40078489090e 0x1d2015c5c30906 0x1504091409b8136)) (q (w 0x25cc3f4412380ba 0x195440787b10fae 0x1ba437388eb10a6 0x7ac025418d8b22) (w 0x38c017818d104e 0x16b4299851b083a 0x46423a813908e2 0x1d42e1812300ae))))) (q (q (q (q (w 0x26c0af8319061a 0x11cc22b8459001e 0x1e92015c3dd0056 0x1b040ca87b912e6) (w 0x1b9c477885304be 0xaa017c5910dd2 0xd84274402b80ce 0x21ac0498ac306aa)) (q (w 0x12e0af83dd0972 0x1e1c0df802f16c5 0x63429985ad0562 0x1ed42e387dc805f) (w 0xbc04dc7ef102a 0x259c3d9402f8512 0xac42c886f30bce 0x147411f85ad0482))) (q (q (w 0x2c9c0d9845d0a4e 0x2ad4174825907ba 0x15c42418473006a 0xac24384890016) (w 0x131a071c15f00ea 0x164437488eb0efe 0x1294007830d01c6 0x170c418802b156a)) (q (w 0x98404f8ac281c7 0x2d4158802f06c6 0x1ba429988ef0b5a 0x11cc1868593031a) (w 0xd402580e30136 0x3c0af85c308e6 0x2c2b886490906 0x1d4243802b0912)))) (q (q (q (w 0xd8c147802e8097 0x21ac5618571083a 0x1e5c04c809113fa 0x116408e8727006a) (w 0x1d42e183dd08e6 0xac0af800f061a 0x1702007c5c50096 0x85c22f402b85ce)) (q (w 0x1b9c45a859e805f 0x48450640358b22 0x12e17285a900d2 0x2e403ac4071025) (w 0x22d443e809f013a 0x20c412d85910dce 0x1a412d829b0562 0x2d44db83a508a6))) (q (q (w 0x1d842418a550096 0xcf411984ee8097 0x121c24180690c9a 0x21ea025c04b05ca) (w 0x1a204cc3530892 0x295404c804b034a 0x21e426f404b85ca 0x1a342c888250dde)) (q (w 0x12c2a585751062 0xcf4278404b8906 0xfa429f40998b12 0x1d1c15987d910fa) (w 0x214c45a82551056 0x1ba437388eb1156 0x24b43da409b8b22 0x1fbc40a88090fba))))))) (q (q (q (q (q (q (w 0x76c45f80e50136 0x26e287843103b2 0x26c11f821103f9 0x15d429989ef160e) (w 0x220204dc50f036a 0x117408b82c10492 0x1a42d689c50706 0x6d404c809b036a)) (q (w 0x15d4025800f0a1e 0x121c241848914aa 0x5ec09f84548133 0x26c072844c8137) (w 0xcf427781b9050e 0x15d400780410862 0x120c24386c50912 0x26c2df80988137))) (q (q (w 0x1fe44d6859e8133 0x1b9c37888b50d6e 0x118441885911602 0x26600784830132) (w 0x26404dc7190221 0x12e00784830096 0xfca04cc4fd0c15 0x2d60ca89a507d2)) (q (w 0x9e405a80990f8d 0x287455b85a30642 0x1dc439c882b0b3e 0x22d435b8a29100e) (w 0x1bc447588ab11de 0x8742c886e90dce 0x15d402583450906 0x1f6a025c831001e)))) (q (q (q (w 0x17fc3e384b112b6 0x2e44a380b50f66 0x223c2d1827902e2 0x167c55b8a1d080e) (w 0x1ce4409882b104a 0x87417288070ee2 0x1ba447788ab11d6 0x28a437388b510a6)) (q (w 0x2662c886f10d6e 0x1c62021c04310f9 0x1012025c8310096 0x164437388b5138e) (w 0x12e2e1804a816b 0x20243f18a370f79 0x1b1c254898881c7 0x12a072c7eb0fc2))) (q (q (w 0x3c403404b8b8a 0x2a8c0ce829c822f 0x1fb42cf832100e6 0x19243738853116a) (w 0x12c25c84830ae2 0x4762e288310b22 0x31425e84b31075 0x1f3420284070186)) (q (w 0x48e38f87e90fca 0x12c32480350221 0x210209fc00f0906 0x1f6c3318331065e) (w 0x214c39c8813104a 0x1bc435b8a290246 0x4442c886e7116a 0x120c10e804b0c92))))) (q (q (q (q (w 0x1fb2091c13f001e 0x1a209fc04b0c92 0x2b942e6415f810e 0xcc40af82b314da) (w 0x22d410e8407104a 0x28a437985e70dce 0x99c2c886f10d6e 0x44401a88130052)) (q (w 0x48c00786490906 0x45c08e813f0096 0x13ec27140358b8a 0x170c01a404b8972) (w 0x45e01285cc806b 0x1e4418984f71625 0x193c44c85630c86 0x2c0188073001e))) (q (q (w 0x121c005800d0832 0x1fd2006c0350912 0x30c0628a1d095e 0x21e445a8ab7080e) (w 0x1b9c47588ab11de 0x14942ca86e90dde 0x2c115820b0042 0x122432784830dc2)) (q (w 0xc9a062c00f090e 0x31c16386130c22 0x101405183310b9a 0x1adc2f38261080e) (w 0x2b9445588ef116a 0x1b9c37886f30a9e 0x11442ca82b30dd2 0x314133831f0ece)))) (q (q (q (w 0x120c370800f0c9e 0x2c115820b0042 0x122400682030eba 0x42006c035090e) (w 0x121c005800f04ee 0x3600680350912 0xc840398a2d0d39 0x1ba437388b5080a)) (q (w 0x171441885750b2a 0x8600687370472 0xd619783310c41 0x3c062c5c5100d) (w 0x214c0e48744823b 0x166c37786e710f2 0x2d41a280988247 0x342e040998806))) (q (q (w 0x840078098816b 0x26c04cc8310c92 0x26e00784030042 0x1f6c4df80350809) (w 0xa3c3cd88250fda 0x22d4462809b0ae2 0x1ba437388ab10a6 0x264088800d0b22)) (q (w 0x4740108403001e 0x171441240218b8a 0x26600681bb006b 0x8404dc5c51025) (w 0x26c411887c68223 0x1f6c28380f701f2 0x19420986c301c2 0x1b434684d30642)))))) (q (q (q (q (q (w 0x19241f082a10376 0x27d42a58071001a 0x1bbc43c811105ca 0x26604c85c50b2a) (w 0x23a440980d70bdd 0x9ec05c85950de2 0x2640e182570bbe 0x1b4038800f0b8a)) (q (w 0x266172800d0042 0x20aa07bc659135d 0x26bc3f640f994b6 0x164408386e90cb2) (w 0x11e440983e108b2 0x12e416182350efa 0x15c404c80210e6e 0x8600685c501f2))) (q (q (w 0xcfc212835d13bd 0x9ac05c8065082a 0x215c37387bd10a6 0x7440187d10b32) (w 0x275209fc3e1001e 0x19420a833f084a 0x1b9c429826b0172 0x8bc09f87db0b22)) (q (w 0xf844fa82c30472 0x15c414780210222 0x1c400685c501f2 0x862e183070132) (w 0x2662e280f91061 0xa401288e70ec5 0x9420487628223 0x2c357413f8052)))) (q (q (q (w 0xdfc3ce827282bf 0x15a425c82e70326 0x1a041a7417193f2 0x636033804f05b2) (w 0x1db42d381f50a59 0xdfc43a81a394ce 0xae01581710406 0x68e1bf8a610345)) (q (w 0x16443738a510055 0xae00680990042 0x19c3b682d90945 0x5c44f5820310ea) (w 0x1644374800d0042 0xae04c802b0ade 0x6320b8c56f0345 0xac0b889a705ce))) (q (q (w 0xae04c8021001a 0x48a0c6c2c50f89 0x214c0c68269034e 0x223c37488ab118a) (w 0x68e2c886e7116a 0x214c490892900e5 0x1f6a0d2c5950dce 0x2d416181a50b8a)) (q (w 0x68c41241a58132 0xb0c03d87ed0347 0x164437985e70222 0x17143ed802b0b8a) (w 0x2d605a811d034a 0x289c26983310245 0x1d7c3f187d11006 0x15a42a587250f16))))) (q (q (q (q (w 0x3c2c886ef10f2 0x7240c689cc823b 0x21e43c287e9111e 0x1b9c45a88530dde) (w 0x1ec0d141238b22 0x48c37985e7058a 0x164437488ab118a 0x474088854b0fb6)) (q (w 0x171405a85690056 0xbac0c9407b8132 0x2d64fc85690972 0x842e2896d0b81) (w 0x2d401a411d801a 0x258a01ac00d0042 0x238403340b58042 0x2d42a5847f033a))) (q (q (w 0x1bbc43c811d006a 0x2642e2807b0b22 0x1ee42c87e2806b 0x1eb201ac0350135) (w 0x1d0c298409b92a2 0xdfc2e084b90f3a 0xd42b7800d0056 0x10c42be40b58132)) (q (w 0x27c0b682710076 0xbec12081df03ce 0xbe40c5827d04c2 0x38c03d809b0566) (w 0x179c37488ef0586 0x1ee3f185910de6 0x129c55b80431299 0x10ec412879b0566)))) (q (q (q (w 0x23ac37885c50a22 0x231437388b511de 0x1fb42c886e91156 0x1ec40981110b8a) (w 0x171400780b5003a 0xd42b785c105da 0x7600680990056 0x22ac477822d07d5)) (q (w 0x7600e83068057 0x741f0800d09c1 0xaf439985ec806b 0x10e1f0876d03ea) (w 0x26ba03dc00b0bd9 0x1ba432c87ed0cc6 0xf8403b81070b2a 0x7400685c5006a))) (q (q (w 0x19439d8030806b 0x15dc01a88bb1216 0xf8403d89f50b8a 0xd60068021003a) (w 0x5940b0802f00c9 0xf8403d803507c2 0xbe006801d0042 0x19642f3870f0fd9)) (q (w 0x165437486f311de 0x1c5c1a985ab0b4e 0xf8403d89f90586 0x7401780430b8a) (w 0x200a01ac00d0042 0xd419f40b59206 0x47636487e881c7 0x1b24091ca9513c5)))))))) (q (q (q (q (q (q (q (w 0x35459d411d823a 0x1bcc2f3811c831b 0xc84071818d0b26 0x8402183e100f6) (w 0x3400e89f50a96 0x26a071c035005e 0x25c418e409b8ad6 0x23a42f386df0136)) (q (w 0x1b9c37886f310a6 0x230405c80d50b26 0x84021807b01c6 0x34007801d07c2) (w 0xcfc032409b805e 0xf8403d809b01be 0x34010801d006a 0x70426c82fc81c7))) (q (q (w 0x9d413d828b033a 0x38c1a2818d163e 0x23bc43c88e9016a 0x1ba437786f11156) (w 0x37c03283210b22 0xf8403d800f0136 0x152c00680350042 0x140204dc01d13ea)) (q (w 0xcfc0c6800f0b8a 0xbc021803500ca 0x8403d809b02ca 0x3e00e800d07c2) (w 0x1fb2010c9950ff1 0x16443748659052a 0x169c161852d03d2 0x21140e28171020e)))) (q (q (q (w 0x2642b7837f1196 0x7400685c507c2 0x47c03b400d801e 0x170c0068306801f) (w 0x7630e80ec801b 0x98a017c3df0d71 0x3424b40358142 0x152c37140438922)) (q (w 0xda032c47f110e 0x101c20285cd000a 0xd9a03bc5dd0cf6 0x1fe203dc4b909f6) (w 0x118c412886d026e 0x26e23381748133 0x2861928329107d 0x17da05ac25b0249))) (q (q (w 0x234a071c42d07be 0x12543bb83c303a6 0x1b6404780db1586 0x2212076c4cb112a) (w 0x50c047811d95d6 0xc6a047c3db07fa 0x192c092c3fb08f6 0x59c19f886682e3)) (q (w 0xf6c0b8817580de 0xf6c08e418d883e 0x11cc554411d883e 0x16418d41939586) (w 0x63409280dd0166 0x107c28284fb023a 0x141420f808f07b6 0xf6c1c4412589f6))))) (q (q (q (q (w 0x2dac13587d68347 0x1c04328884b09a6 0x107c0d141a58b62 0x16c55d80e3034f) (w 0x105c06881a281c7 0x38e20f83db01c6 0xde43b580ad0711 0x38e20f83db01c6)) (q (w 0x4920d1c0d70239 0x63408e40e381c6 0x1f32047c41f011e 0x179c27f87a71562) (w 0x1cbc38087070ca2 0x16ac17889db1066 0x38424a83fb00e2 0x107c1ed81670c96))) (q (q (w 0x692070c0b90b86 0x129425d877b0a96 0x2c2d3858d1066 0xf6c03f80db012e) (w 0xc8434180b90b86 0x1cfc02e81a710ce 0x23c18c80e110ce 0x11f40fc876a812f)) (q (w 0x169413f85c9012e 0x25e0718223083e 0x11cc55c81670c95 0x9fc11180971586) (w 0x25e20f80e30b4a 0x212443f829b05e1 0x191452440db889e 0x3863f6872f0e02)))) (q (q (q (w 0x286c06d81259066 0x64c242809f153e 0x170c20f83db1586 0x14a206dc08f0632) (w 0x6361fd873d0b4e 0x69642480b50551 0xf6c0c6809f024a 0x1a5418c873f083e)) (q (w 0x1254036857b02c6 0xcd42e1888501b6 0x48a092c08f111a 0x212c2f387ed09a6) (w 0x1d3458887010e0e 0x49434681a51066 0x36c24a869502c6 0x22344428321066a))) (q (q (w 0x170c2e48319012e 0x107c2d2827f011e 0x253a047c0e30446 0x1fc40bc82b311e6) (w 0x25e07087b70fbe 0x163439f84bb0ca6 0x27c54f809316be 0x15340a1847b06f2)) (q (w 0xf6c047860707fa 0x9fc11185c30b92 0x23e20f80e30b4a 0x285a06dc1750c95) (w 0x5c2070c31b00b6 0xf6c20b841302ce 0x94448681e08247 0x1fc049849500da)))))) (q (q (q (q (q (w 0xc6c02c805b0166 0x64c07081230676 0xf6c303876b15aa 0x23c076803f0b92) (w 0x170c20f85a504fe 0x50a03fc0e30446 0x163418d83fd0126 0x25a049c41f07b6)) (q (w 0x221419d84950c76 0xff404f81f916be 0x16ac04985890636 0x3b403f847b08e6) (w 0x1694111827f011e 0xf6c2e485c301c6 0xb441db407f883e 0xb443ea408f91ba))) (q (q (w 0x28442ab8a4a8127 0x2ce46e87d2812f 0xfea070c1ed0521 0x27c55f40e38f46) (w 0x23bc15980ed84c2 0x4960a885b08247 0xd5c05b894b0fe5 0x50e3fe83e70f56)) (q (w 0x54620881670d99 0x5c61fe839f0ed5 0x1a641a88acb107d 0x7d43be41758cfa) (w 0x118c436418d80ae 0x69e36d88dc8327 0x101a0d9c00b161d 0x3dc0aa41b59136)))) (q (q (q (w 0x42c0b782c9017e 0x6cc2c889a681ef 0x1cc254815e82ab 0x57e00580310832) (w 0x1b720b7c30f0b59 0x23742da861f12d2 0x2c34f84190ede 0x55437388a50b5e)) (q (w 0x57c25382028017 0x269c2c886e90d3a 0x2e005891f0366 0x556452866f1689) (w 0x13e436c877706d9 0x1eca0afc41f0672 0x6ee231849d02f2 0x16d20e1c07105e1))) (q (q (w 0x1d4a0e2c5b10452 0x726012802704da 0x35c25b815d02f9 0x183a01dc03b149a) (w 0xc00c825f0262 0x19c43914003831e 0x57637388a50dd2 0x152c276819d12d5)) (q (w 0x74e25c83d082fb 0x283a0ecc4b915dd 0xf8422b813b061e 0x4ee465837f0902) (w 0x76e2b385650015 0x77e0db84f703b1 0x14f42c183950a51 0xdaa0f3c55b0972))))) (q (q (q (q (w 0x1741cb83951242 0x205c29d8529106a 0x116412d863a83d7 0x91c37a847905b2) (w 0x16402b81130e7e 0x26fa02cc0310972 0x1740c687f1109a 0x6740ef87df106a)) (q (w 0x97433b800b00b2 0x14ac29481d909d2 0x13dc29d84b90ab6 0x24440f5833c8227) (w 0x91c0e8825b0b1a 0x164089805b03ce 0x13a433b80310016 0x14ac294825d03b2))) (q (q (w 0x13dc2ad84b90a76 0xffc1ed843680b3 0x1a400541138802 0x1baa033c06700d6) (w 0xce421c406982d2 0x19a035c41b082a 0x1a409741d187ca 0x104a034c03109e2)) (q (w 0x19a097c41702a2 0x13c033415189a2 0x2be057806683b3 0x6ea0f3c48d0015) (w 0xfc20ddc7050d6e 0x1ecc0538179161a 0x28820a1c1430626 0xc4406186990626)))) (q (q (q (w 0x69c04787010dfe 0x224c49f41eb91ba 0x7ac41941ed92b2 0x820f5c739103a) (w 0x5420f9c7010d1e 0x7cc2da81810586 0x96c1b441519066 0x7ce161885e8303)) (q (w 0x19a0fec2df16cd 0x161446e420387c6 0x14ac1de852e8417 0x1bc0e1420f8b0e) (w 0x157c2b0800a8387 0xd642fa8582842b 0x2c12581e509b6 0x6dc27b84ef066e))) (q (q (w 0x86450b81e283cb 0x33c0f283b5007e 0x243c01684ef01ba 0x13dc4f988a102ca) (w 0xcec1ea41e3836e 0x75c02d83cf0b06 0x16e27b8a170bea 0x13bc02d872b03c1)) (q (w 0xb0c0db84f703b6 0x165c37985e7007e 0x9f43db827f106a 0x1fc202dca8103c6) (w 0x1ba402d82e10246 0x78c13f88350b2e 0x233202dc5871502 0xb8404f87f10566))))))) (q (w 0x2a743f84123957e 0xcdc091800b05be 0x12a40db858700b6 0x9f43db81df105e) (w 0x2a040f1827f106a 0xbc405405b8586 0xacc4c38641030e 0x5f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,762596454446109433381049729028),(3,30830375736082308503060484),(4,8523364145387386757278),(5,13825851550),(6,2089179),(7,70730351788228314702241951),(8,136904634491092),(11,11953868503918762827842),(12,20669816852),(13,188022327074841),(14,1896033036986925076),(15,27984887844),(16,1531355828123828309),(21,126033911278573609105358854),(22,1237138),(23,9371896332537167626299),(24,1630354),(26,169327206801427),(27,12027736546106405347394),(28,9187320822454331687062),(29,534855084482626400725027332249),(30,11275534473),(31,13423018121),(32,13423149193),(33,122609909481630),(36,23623073823),(37,1121525515335098537),(38,8120827936),(39,999920078253678739),(40,227057674674255),(41,25692219484141622464217094),(42,1062978720179380399),(44,76775940216086230847529086),(45,628946386261023145241399861374),(46,13691617436),(47,14942214005766452543494),(48,175929175679008),(49,11807285334449135616032),(50,7261984124261610060405939573669924),(51,146),(52,589329282504820466385971306642),(53,614088083142954120394057121942),(57,1148547113099509926),(58,188032596230166),(59,465523227369552851621757041318335533416454),(61,9187537021625664159913),(63,136903627808937),(64,193141617416390632146481496068),(65,10330847757756753248281),(66,25636626463),(71,8523276310),(73,981884782848458815),(74,1269911),(75,139650460467263),(76,616566683599559721012412735573),(77,193520153632793),(80,17115291237433247915540746219387142148),(85,10182981046451145187346),(87,14295474325),(89,1720492717614555222),(90,1532083),(91,1144051209248342203),(98,17114497108),(99,10256632915856673923090),(100,10256777031044749778962),(101,10256777044239291965458),(102,10671562903),(105,1040455772025438319),(109,5050889508714959228571028810817685),(112,11585037197538614534191),(113,990910679572709462),(114,70729539982847188329472058),(116,1724912746170343449),(118,11364140210342474276924),(121,8892402629997260054577),(122,616564265785075222772851482792),(123,409875398806200345),(124,16108044409),(125,20669898772),(126,1720503712730833002),(136,14362288135),(137,74961518342876125981769876),(139,193134968324319696343904960528),(142,9187514494833447731350),(146,1032557449865667722269186719750),(149,57490956710112557385831415436753895430),(151,574474002033400409435856814278),(155,136902687924377),(157,1058472920723677391),(159,22952984583),(161,76775977105051531883544661),(162,995399983804268701),(165,1270046982970499095),(166,210015244001311),(168,76775644951068216574836821),(169,188022327336991),(170,124828527693253172456554587),(171,169328817528867),(172,8080646800015889784982),(173,7969853728537095381128),(174,13909417048660243087451),(175,75264487748615772428640392),(183,129207381754012),(184,75263602232841540619313300),(186,573049962730044335259603216192678760857604),(189,10805821596),(190,591805464999363104323687399479),(191,10805805208),(192,124259243876499),(196,1720563082667417631),(198,1071985919098577069),(201,463920795237392457),(204,1376421),(205,1400997),(207,117658147291287),(208,855784546460942375),(209,75264118741675603815489689),(210,112162938249370),(211,572007735915741239),(212,131954080358574),(214,10846928735012546469922),(215,8486331036855090610326),(216,732949363068065809792615391240),(217,136903023509662),(218,69826371051542),(221,1725010608879525973),(222,8670969634171584471212),(223,70126183868684796863742088),(225,139651869827254),(226,25636626479),(228,20805238791),(229,75263565298804501731590297),(230,193519751372873),(232,1794259),(233,8892402629447438123164),(236,122060556427451),(237,132507192058014),(239,1085496718316200105),(241,8892371076209278599337),(243,1148540514956066990),(245,76775644964519635319431223),(246,572015983461064777),(248,7010609527555859275949),(249,105011884032032),(252,1237141),(253,8633932013241554550938),(254,8670811988391068295322),(256,8120680477),(257,1761491),(258,100065961246871),(259,855786745887121574),(261,8523628599),(262,1513254010252525640),(263,1062978718837366954),(266,132507192090782),(271,170427993694255),(273,1121523864993865881),(274,527423211493718783650184741012),(283,136903896236219),(285,1144046260976042136),(286,28253323284),(295,9187518980837935972488),(297,131953275027624),(333,846779546229661850),(346,234974297003670316004045373371446145005264809475751940),(347,169328750338073),(359,1121523315305283753),(363,118477608298068373619736582),(366,122106156644342787438133278),(377,139653412798585),(378,1720501513976012902),(389,130307900022971),(391,15906726044),(395,1076469725167837367),(397,13691846853),(406,8892393620595224207441),(409,8892402629447102455981),(414,117661570236615),(415,126457663258823),(416,126458200129735),(422,116559507521573),(429,16175177884),(431,72846562344929316084162736),(434,1720503715952541823),(439,1720503715952509055),(440,8560118009301235474568),(441,1071986469458690123),(444,14832804012),(456,9150512907099087233144),(457,195719647174733),(464,15906439365),(469,210015244394575),(470,38219686411669016857175189368389943432),(472,945889565199456730109604069442),(480,1044962122311262374),(491,7969961829224420679827),(492,8707854109071696756923),(505,66527634685988),(507,8634062631925674623125),(517,1053946778959995034),(538,1121499123834806441),(549,1121515067961434281),(564,186923084324941),(565,13208440770560141221967),(566,1053964920902049951),(575,196819964190758),(583,139652943790294),(585,139652943757487),(588,1080973873007231061),(591,126456052408487),(602,27985272899),(607,169332106354748),(608,70730278001255318868869272),(610,990912328840634522),(616,968378385838825619),(627,1148544913472413879),(634,1121514518205505689),(650,1080980471284957276),(675,881445952768732451262758518790),(678,120411020501188),(682,1022421581300023446),(686,1720503712730832999),(700,1071985917353828522),(704,1121514518205628585),(706,3137634),(709,8560329705973794463902),(721,23891632173),(729,14429659287),(732,69826371141694),(742,1582161660512826952449269436645382),(743,15385557452105360097316),(744,14499438098204019703812),(745,1769969080590188548),(746,14647012050793696116740),(747,27717001271),(748,14794586003383372529668),(749,14794631044877875544068),(750,15089787958356128956422),(752,23018995744),(753,441403346722037801),(754,2302073),(755,3547457),(757,8597038522895112151190),(760,4686017980310621388806),(761,72241988637549124581212314),(764,14794640053176776130566),(765,14942204997467551956996),(766,3448930),(767,14351918195407746891782),(768,72846562322410219241021593),(769,14610172612439680614406),(770,3506274),(772,5),(774,2285845),(776,175942530482221),(778,3252503),(780,75264118629069118980341910),(781,3137883),(782,3449113),(785,3186971),(786,3219739),(789,3514715),(790,2523181),(792,3252519),(794,3449129),(795,3481897),(802,3449141),(803,991335),(808,3449143),(809,1058456975657246874),(811,8523817015),(812,3416379),(814,1724912746170376234),(815,69823657410009292986499225),(816,12988021080252375171104),(817,131953609662523),(822,572017629976821792),(823,3383643),(824,3416411),(825,2679109),(826,193520154026057),(828,3252551),(831,3481929),(838,15705358435),(839,3449173),(841,50583239622681),(844,3449175),(846,3416162),(849,71032767728592055201939643),(859,3514721),(861,1144046262788341919),(862,193520221020221),(863,3449189),(867,102265856147493),(869,3416427),(872,32947139636540034250833924),(879,10331131546663133855766),(882,3136257261247286870022),(886,1121523314298650777),(891,8523628606),(894,8376949635118416141639944547467270),(897,572013784102199369),(901,9187518984687434784937),(906,1245189),(907,990912328639176863),(908,15705358457),(909,1765455589385273416),(910,25301958886),(926,1022404536923504788),(931,195720318378052),(932,67405768890801585246396594),(934,210019204644991),(946,120960977461407),(949,1121517267924459668),(953,8117540287063797244057),(958,1071985919098437788),(960,139654083371063),(961,7932955736241568293017),(963,1548453),(964,968391031027605652),(966,121510733455532),(967,1085498367852232874),(972,131404995747998),(976,56631426211913),(977,14295916630),(993,14757638469841804517394),(994,126456320434234),(1051,69823841800875090709463190),(1052,7969961829224420925593),(1053,991330),(1054,14462598659850004201478),(1057,9187519002281500098761),(1059,121510330605755),(1060,13691756731),(1061,3449191),(1064,103916332523676),(1065,3383607),(1066,3088695),(1069,9408879931715770310831),(1070,14351864145614343290884),(1072,14499483139698522718212),(1073,1121513418693992617),(1074,1058450378587521197),(1077,129208120131762),(1081,3481957),(1084,3481959),(1086,8120664084),(1089,1720491618102927444),(1090,1121518367436087446),(1092,1603335349118509092),(1093,66526561083412),(1094,968391031363518614),(1096,210022828523647),(1098,1040449725718405270),(1099,2523141),(1102,195719982514212),(1104,8523224525002509721750),(1105,66527702114372),(1106,3383679),(1107,117572721930475793989894150),(1108,8523276326),(1109,3416405),(1111,46734143463444),(1113,1477227411921223688),(1114,3383639),(1115,3137657),(1116,3407993),(1118,66526628192324),(1121,968391031161823382),(1122,22817710085),(1123,1121523864994226360),(1124,484583194241461855984582593814504256094212),(1127,968391031162069145),(1128,8523817019),(1130,25301082174),(1131,8523817022),(1132,8523309097),(1133,94909827262544455701856282),(1134,25636626487),(1135,1144036913717887150),(1138,8117540287063797637321),(1139,66526292525078),(1140,3514649),(1141,3416421),(1142,8523817070),(1143,3416373),(1144,1720568580225490976),(1146,8120926233),(1147,571995401465880107155968999574),(1148,6247190151800804193506147891724292),(1149,23690469486),(1150,8781695141208057897161),(1151,1040449724778659998),(1152,196819494158374),(1153,196819964190790),(1154,210015244574799),(1155,66527366266918),(1159,1085498917339250839),(1162,983045),(1163,71939794188723605458084010),(1164,414379000178720788),(1165,69824827408446),(1166,572013783363952702),(1169,14429905047),(1170,1040449725718405303),(1173,12618716960788445118551),(1175,1544782505105088537),(1177,70126220762173494508462216),(1178,1117025214779031651),(1179,999920078253891738),(1181,8523364140439584522415),(1183,188023401275465),(1184,16711843924),(1187,14315015698961427202052),(1188,153937332346902),(1189,6107602969),(1190,20670013476),(1195,20670013481),(1196,210015244607591),(1199,7010587004609718722710),(1200,25637150847),(1202,153933574250518),(1203,175925887369241),(1207,195720251088973),(1211,15121510078609214046209153087049875460),(1212,66527702040612),(1213,66524480307220),(1214,15839494205),(1215,175926021685273),(1216,25636626491),(1219,3383394),(1221,7248560164),(1227,8120885270),(1228,188022327271449),(1230,3088727),(1233,6174711833),(1236,169328817545236),(1239,172627486793754),(1243,129757137699003),(1244,124258908332215),(1245,20670750780),(1248,1747441190875791432),(1249,14832050201),(1250,13758865594),(1251,1080990367828598855),(1252,131407344656581),(1253,9150639029325103300719),(1256,69824827285529),(1257,1878095057018912827),(1259,1544791303614152742),(1260,23623639132),(1264,1035930177400258623),(1269,3416167),(1279,72544035643031940511367320),(1282,1062978719843868847),(1290,128656686538949),(1291,1409189),(1292,126458065084500),(1293,128657827389637),(1294,22817710157),(1295,27918327867),(1298,206724830806106),(1301,1053944578661408874),(1303,8523628603),(1304,1144050657008746559),(1306,131953878958207),(1308,17047027771),(1309,1022421581367271574),(1311,14315051718962084749330),(1312,8523702375),(1313,69823149604889),(1314,960747859315217389068165971972),(1315,8117535783464170193049),(1318,8191327264458147291289),(1319,999917329071923353),(1320,3383399),(1321,15385557452105360097321),(1323,3416171),(1324,3088491),(1325,991339),(1326,186923084324937),(1327,14499559723433250127876),(1329,195720318058537),(1332,20670226461),(1333,23623016477),(1334,21475319839),(1337,1720568580225597519),(1338,66526628192275),(1339,900822188578897983),(1340,136355146301539),(1342,12282175639),(1343,8523364151435908800665),(1344,139650259116158),(1345,50583239622676),(1346,27918327870),(1347,188023938146383),(1348,186923151433747),(1349,188022327042067),(1350,1121517267924459541),(1351,193519348686880),(1353,25234964487),(1355,8120508436),(1356,484583194241461855984767061255241351610372),(1359,10403119253),(1360,19864559623),(1361,8781690634857772146863),(1362,23622950944),(1363,990912328639266975),(1365,190221618995229),(1367,1144036915529965726),(1368,175930383753241),(1369,8523309081),(1376,139650460352638),(1377,120411020501140),(1378,8117535783464169840788),(1379,990910129817329860),(1380,23622557717),(1381,188022327418947),(1383,17047691390),(1386,13624737989),(1387,8117540287063797620936),(1389,15838453821),(1391,22951944199),(1393,1544752266052026376),(1395,85772108750997),(1396,126458804109511),(1398,1017932277471658171),(1400,990910129817362633),(1401,169328817414163),(1404,3416099),(1405,3448867),(1406,117579473290159396143366150),(1407,855786745484386458),(1409,70729207950471510334210202),(1410,8707723493685574607012),(1416,1080992568865448047),(1420,1751954682080706564),(1422,102266796236921),(1424,1053944575909773375),(1429,3088482),(1431,8892389116449197318345),(1434,1062970471761879226),(1436,21475344413),(1440,27985240099),(1441,122608030015637),(1444,120410819035284),(1445,113811936993429),(1446,1720503712999268458),(1449,8486331036855090610325),(1450,188022327468105),(1451,8117553796212875280533),(1453,1144045709810909342),(1454,972895731106496695),(1461,1035927978377003071),(1462,139654084345919),(1466,9371765736944066945092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108305 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc4c3864101d9 0x162c18b87f1005e 0x16c27684eb0782 0x20bc25481b709ee) (w 0x2a040f1827d03be 0x205c05c88e6805f 0x13bc190883501ba 0x9fc01680d9121e)) (q (w 0x2a04017827b03c6 0x88a017c1b709ee 0xf0c021405b89f6 0x3b630d843e81bb) (w 0xce442183c3025d 0xb2091c42309f2 0xe841ff402d81b2 0x4be1ef806681b3))) (q (q (w 0x28aa04ec09d00cd 0x118c0d341878952 0x24fa0ebc313034f 0x2a0f0c32b13ae) (w 0x50a0f1c56f0ae2 0x1c5c0fd414388c6 0x13c2628493092e 0xf74006812104b6)) (q (w 0xf74260404f88e6 0x2b403341e588e6 0x85e2168ac3015b 0x79420f804f00cd) (w 0xe8459a404f842e 0x13c1fb8ac30852 0x13141c141e588e6 0x2d5c54f89c5042f)))) (q (q (q (w 0x13c5a4847307ba 0x8660f2854d085a 0x15342168a9f042d 0x2d5c10c85ad0736) (w 0xf7402781e51692 0x9fc167404f88e6 0x20cc04787da83cb 0x26042548584842f)) (q (w 0x2dc41588330fda 0x13e2e4804f001a 0x93c4998213142d 0x9fc2c0803f0427) (w 0x48c47e421989f6 0x109c06a81588247 0xa0c16740d587c2 0x9fc1094159885a))) (q (q (w 0x76c277421389f6 0x8ae0bb84a08447 0x20cc116c9d11025 0x8dc4a5881c845f) (w 0x8bc03f88070476 0xa0c13f87b30fb6 0x20742c08142845f 0x8bc403823b046e)) (q (w 0x4ec025800a8287 0x12e00880d5009e 0x1a2c02d8a511049 0x12c40e84630042) (w 0x860a184f5100e 0x12e07a82030245 0x1a206ac30d1139 0x5a40e5879904b2))))) (q (q (q (q (w 0x109c41c833b149a 0x48e268803080d3 0x5a403485890395 0x293441c833b0246) (w 0x1a61018281084e 0x201c1f081a71039 0x5f447e412387b6 0x48a09dc4f90672)) (q (w 0x1e0409d87f90626 0xf6c40385871066 0x48e03487db0b86 0x85a09dc4611519) (w 0x28d20a1c4170172 0x109c091883315da 0x5a40fd417d8506 0x28d424a806d02c6))) (q (q (w 0x105420b833b009e 0x162425c806701a2 0x48c213828302fa 0x13741eb40d19066) (w 0xc40a1417d80ce 0x169451a817d0302 0x20cc091806900b6 0xc62e180d1084e)) (q (w 0x34625481951315 0xa4c0a782b50f85 0x17f432c84070bb2 0x1fe4191869915f6) (w 0x4dc48d87010dfe 0x28d415982cb1302 0x118c40e80b70fda 0xfbc09980a3143a)))) (q (q (q (w 0x1e6c3b8873907d6 0xf9c2e1883301ce 0x7aa091c0311026 0x1f6c05b881d08c6) (w 0x1bb409b8281146a 0x170c41980311026 0xc4c3fc813787ce 0x175c32041238246)) (q (w 0x5f60ca825f0287 0x191442e8a3f04c5 0x1c0425584ad0186 0xaec46e86f7011e) (w 0x1dc439c878102fa 0x654419881301ce 0x170c40381590f8e 0x2c40bd40c38062))) (q (q (w 0x9d4081810102b6 0x95c376804114fa 0x30e06187db0502 0x201c2168159146a) (w 0x4062e188330246 0x7140248a8b0b99 0x207423188dd087e 0x26045aa87ed016e)) (q (w 0x201c20381370ff2 0x204c073879b0ee2 0x19bc45a88a51066 0x40445586b30d16) (w 0x1fb2018c0310b86 0x229441989810186 0xf9c2e181010d16 0xc60188159085a)))))) (q (q (q (q (q (w 0x170c4198b6d0ded 0x2de0188825094e 0x95c03380cf035d 0x112c2e18833146a) (w 0x10bc01880b70502 0x30e25386f6816f 0x1fb2067c42d0b49 0x28bc161819d040e)) (q (w 0x20cc412891d03c2 0x1fe441284a70b86 0x2dc0d188130502 0x30c41241018062) (w 0x40401887db05a2 0x40e2e188328203 0x1041d641018202 0x1fe2091c0d70502))) (q (q (w 0x207440380b703ae 0x20cc01881010022 0x276408241378b86 0x246434c809f0d6a) (w 0x48c409832b127e 0x2dc3fc88250082 0x4440e880708c6 0x1f6c14080310202)) (q (w 0x5444094041826e 0xa0423180410132 0x2dc2e181370fb6 0x404008881d100e) (w 0x64c40940418062 0x4440e8041084e 0x2dc3fc8101100e 0x1ecc018c031104a)))) (q (q (q (w 0x2664c087ec8083 0x19a05bc4630091 0x9640334087810e 0x24604880668203) (w 0x19a082c12100cd 0x454033411b8236 0x45612b81fc80cf 0x102a090c55b03a5)) (q (w 0x4bc2c641238236 0x180c16b80e0826f 0x1fb2070c5d50ba2 0x109401d41518b92) (w 0x82425f403b84fa 0x298c26383f30da2 0x5f60a6849c82b7 0x34e20880d30b61))) (q (q (w 0x6dc0c0c10104f5 0x1ee080807a8327 0x131a004c00904f5 0xa0437641a38d8e) (w 0x12741c68080834f 0x16cc20b40818936 0x28e40a841cb8406 0x6e42aa8aa283a7)) (q (w 0x13dc0db84ee83af 0x79e24581e683c3 0x7ae26b822709a5 0x7f625c812f1371) (w 0x81e23283c90935 0x82604288a70b61 0x131400587650d45 0x764082811508ba))))) (q (q (q (q (w 0x26620ecc3dd1372 0x10440987db125e 0x201c0188498842f 0x2c4427d84f9044f) (w 0x26c522422f8206 0x2d72118c2450412 0xf6c51a89b909ba 0x2c4427d822f083e)) (q (w 0x2b8c20342338206 0x1ad438082308473 0x5d657d81748463 0x1ce426681b10462) (w 0x17c31980bb04ce 0xcc0bc8239017e 0x13ec3e384f90ff2 0x104027881d1622))) (q (q (w 0x154c3b885510f36 0x251a11fc1031056 0x26c33a89670572 0x18d435b86690462) (w 0x17fc11f86390c6e 0x8cc4098239017e 0x1ce43b885510aa6 0x13ec3e380330f36)) (q (w 0x13e43fc804f103a 0x20ac02081791622 0x4ec24e40bf8206 0x187435b881301e2) (w 0x1f6c380870513a2 0x8bc0bc80bf1122 0x10427c87f90066 0x40c58884fb0f8e)))) (q (q (q (w 0x201c4a580408067 0x4ee02780bf903a 0x6c05d834902e9 0x204c03a87f9080a) (w 0x1dc420f84290942 0x20ac2a9879b0e72 0x1a6409d804102f2 0x2ee38286b70e02)) (q (w 0x6c2ff85a3128d 0x1043cd87390ee2 0x6e41585510aa6 0x57c3b580830ff1) (w 0x1040bc801b1026 0x2074232846708c2 0x187435f813b009e 0xc401e87010d32))) (q (q (w 0x2c4405d81e50f8e 0x101c07581b08037 0x99404f876b1026 0x199c31a86450d32) (w 0x1f1c122819112ce 0xb0c15c86330e16 0x2142da894700be 0x119c232801b0412)) (q (w 0x1ce43b884cd08c2 0x20ac2a885530f36 0x4ec55987ed04ce 0x104027881d1622) (w 0x41c0eb81fa8037 0x101405c843f0642 0xf612b881300ea 0x248c0918009082d))))))) (q (q (q (q (q (q (w 0x2612b841f07b6 0x1acc34c86710079 0x152c004849d0d6a 0x4ec55987ed02f2) (w 0x104027881d1622 0x5e400d81f30036 0x1fc14240098082 0xcc0048031118e)) (q (w 0x23f201ec2270037 0xcc2a5803d01ea 0x6c010801b1622 0x243ed822d0b5e) (w 0x118c28a40098082 0x24081401b900e 0x8614080ce8013 0x2a003c0070879))) (q (q (w 0xce15382e105be 0x163201ec0ad07f5 0x2441fe4075816a 0x7d401982ad041e) (w 0x20e1bc82bd04ae 0x27205dc0ad07f9 0x5a067c1d10282 0xab200bc0370ce6)) (q (w 0x80c53f4037816a 0x3d64dd83fa81d7 0x2cba081c4ab0d39 0x1f4026413b8972) (w 0x1794077404d80f2 0x1e7c2e4879a80f3 0x79c32f404d809a 0x20742e4881e80fb)))) (q (q (q (w 0x165c4ce8ade81df 0x9c014890682bf 0x17243b840278eea 0x1e2013c02702eb) (w 0x96011802502f2 0x1e619c84250395 0x6462cb88550391 0x8e01180291165)) (q (w 0x164c37786371541 0x2a4a014c1750eea 0x8c3ad41b182ea 0x19fc45a813f00f2) (w 0x9c3b486ef0dce 0x1d2a011c1b10ebe 0x1dd40118079804a 0x35c088402382ea))) (q (q (w 0x1dd403c81750eea 0x943ba411182ea 0x26043ab402582ea 0x1d2c13e88a104ae) (w 0x164c37388a5004a 0x1dd401387690222 0xa43a7402582ea 0x216c03e4025804a)) (q (w 0x1da40118421149e 0x5d43ba8079004e 0x1dd2012c0250ef2 0x943b1817502be) (w 0x1dd40af87a2804b 0x644011802502ea 0x1f6a011c1750eea 0x1344a340258b92))))) (q (q (q (q (w 0xa60268860804f 0x176a03cc04d0bf5 0x13402f407d809a 0x1342fc405f8046) (w 0x1342ee41118046 0x8c2ff413f8046 0x134301415f809a 0x13441e41758046)) (q (w 0x8c42e41918046 0x72601185d48363 0x17620e5c0230ba1 0x8c54c420f8046) (w 0x8c2e94227809a 0x13401188c8845b 0x8c60268a5e845f 0x8ce026802315f9))) (q (q (w 0x14e011804d00a5 0x4ae011804d0255 0x8e602680230be1 0x8fe011804d0df9) (w 0x90e011804d114d 0x25da122c0231631 0x151a123c023009a 0x1b92124c04d0046)) (q (w 0x1b42125c04d0046 0x8c47c424f809a 0x45e026811684a3 0xae02680230055) (w 0x1de011804d00ed 0x496011804d0249 0x286011804d0141 0x56a001c04d0005)))) (q (q (q (w 0x134070415b809a 0x13410440e18046 0x13404042098046 0x57c01340238046) (w 0x2060d88026809b 0x11720d8c20f0c51 0x172107c1d1020a 0xaa457f837d019e)) (q (w 0x5a409140cf823e 0x3e1ee806f001e 0x59c3a480cf154d 0x3c05a83dd02d2) (w 0x3c2398936801f 0xb840fd400f823e 0x20c2067c2570016 0x2c40a3411f8012))) (q (q (w 0x1f2c4c087ba828f 0x5a6331821682cf 0xfa0f8cb0503e1 0xc3a109c21310c6) (w 0x2b1212ac5a70ee6 0xb0c48e425987b6 0x97633c817484b7 0x6b206dc0db0239)) (q (w 0x10a08ec1750c62 0x24fa0d6c07100da 0x163c07742658bc2 0x36e06d876a81df) (w 0xfea136c0ef1449 0x11f41ad426f8b0e 0x28c054808084e3 0x9ce1c0852c8103)))))) (q (q (q (q (q (w 0x9de1d5815f1381 0x45a13cc243004d 0x714203843f011a 0x229445a866f010a) (w 0x64213fc3eb0d16 0xfb2141c085038a 0x1a644558701024a 0x4f40bf41258d2e)) (q (w 0xa1646e87ce827b 0x22e0458129021d 0x79a10cc0690431 0x22413541e790b6) (w 0x24142a8882284d7 0x1b9c452817c850f 0xea0bec6f10d6e 0x1724412403b8406))) (q (q (w 0x9a2147c8270513 0x4720d5c1ab059a 0x476253890103d6 0xb720f5c8791682) (w 0x2bc02e426980be 0x4bc1fc83fb0632 0x26042e288208523 0x207c2ca86e7114a)) (q (w 0x57a149c81d01de 0x2b41454295817a 0xe3c5348026853b 0xa861f680fb07de) (w 0x16c215ac8d504d9 0x88a160c81b0486 0x10ac14842238676 0xb1e0fa8378858b)))) (q (q (q (w 0xb362d682c9922e 0x2072164c5a70591 0xad4167c8210b8a 0x248c47b827a856b) (w 0xb5e12b886b0246 0x8c406582b915e5 0x2bcc06542319292 0x11ba16cc2bb12ca)) (q (w 0x57c35588f5154a 0x23c40ba861505b2 0x100c16986b702f2 0x229404282b505a2) (w 0x1bc447482cf0dce 0x207c13686e911de 0x29d406542dd81de 0x185416e89490462))) (q (q (w 0x5e4478819102ea 0x23a437488ef0e5a 0x229404286f10d6e 0x3bc40f826d0dce) (w 0xb3c15a82d105a6 0xc4c0ad42318806 0x56e0ca8a6b039a 0x200446184e51371)) (q (w 0x3ac10187f302b6 0x35c3c1827b0f82 0x207c39682310f5e 0x1ba447788eb01de) (w 0xb0c13686f10d6e 0x24c14987e704ae 0x8ba0adc2cf056a 0x168c00c818f1592))))) (q (q (q (q (w 0x11ba0e6cacb0396 0x80e106849b0456 0x6943e080950325 0x11c1c28045044e) (w 0x1aac0c881cd0406 0xb0404385510d0a 0x2004097886b1036 0x1ba447788eb0e5a)) (q (w 0x21437886b7116a 0x24c12b82d30586 0x203414987e7056a 0x1b9c452815b0b62) (w 0x31a049c2cf04da 0xa8430a80a3014e 0x265c028815f02ea 0x23bc455872d0126))) (q (q (w 0x1b9c45280850dd2 0xb4c077881f04da 0x56c40682b505a2 0x294440c4093859e) (w 0x24e13686e70126 0x9a04ac0290e35 0x2124180838502ee 0xe4c01340a78562)) (q (w 0x982077c49b0456 0x9c099815b8576 0x17a099caa5093a 0x1b3c16a82d3151e) (w 0x93c29c8b3902ee 0x736126821a8327 0xa42071c0ad01c5 0x7d40e6420d86f2)))) (q (q (q (w 0x295c590422b857a 0x1ba40ef802f0b6a 0x20a2017c6e7114a 0x22944c384a705ea) (w 0x81c123422f8dce 0x29b408684b501c2 0x1f7c15989af105e 0x25c2da87f100b2)) (q (w 0x6540b3822f005e 0x196400a8197031e 0x1adc37388a50dd2 0x165437985e70de2) (w 0xbe5678834802b 0x4da070c1510fdd 0xb4410b41678976 0x5cc16a82fa831f))) (q (q (w 0x13e410c804a832b 0x81e48282828097 0x85e15e81a906e1 0x2fe11b85c9017d) (w 0x1b6037806d019d 0x21aa037c1b51025 0xf14005422f84ae 0x86c0f882528463)) (q (w 0x7c615e854303ea 0x10a40cc820d0976 0x95c09b85c910c6 0x95c0b3421b817e) (w 0x290c3d24167817e 0x16d438086451352 0x5bc30c82b10586 0x2a7c05781f9022a)))))))) (q (q (q (q (q (q (q (w 0x7c41bc83fb013e 0x664285802102ce 0x4bc2e48acf04ae 0x1ec2010c21b017e) (w 0x152c42584d51486 0x6742da85790e02 0xe415882c3052e 0x2bc0fc816f0c32)) (q (w 0x129409783fb07f2 0x95c21a821b026e 0xc6c0414039817e 0xe2041c47b0b4e) (w 0x2b3c04183fb015a 0x2fc010821b025e 0x2fc12b81370976 0x172421a82168043))) (q (q (w 0xdec1ce83c48073 0x45400583ff0a96 0x67c01681f900de 0x212401c81af0172) (w 0x123c09785c9159e 0x16742d0842d007e 0x86c12b81670682 0x8605f8021083e)) (q (w 0x5bc2d680af01b1 0x59c10d812f0042 0x3b42da4021817e 0x219415682c3020e) (w 0x11842d5837903ea 0x2fc12b81670042 0x9a010c093159e 0x49c0a583870c46)))) (q (q (q (w 0x6d438a849d0936 0x18ac21e843f0d6e 0x2aba016c5b10e0a 0x248c442841708da) (w 0x840fe812f083e 0xa340164039817e 0x7fc2308acf0126 0x2401c881306f2)) (q (w 0x172405f802103fa 0x2b421680fe805b 0x5ec016828114fa 0x19c421f810700da) (w 0x24c56785b10dfe 0x172401081fd0012 0xb605f847d08c2 0xf2036c1590425))) (q (q (w 0x9d2037c12f085a 0xe842d085ad0532 0x9bc1ff809d0852 0x2fc12b8137025e) (w 0xac44d487c68107 0x27c2d887010c8a 0x204c0da80b90106 0x7f40048acf0072)) (q (w 0x84036802d0b92 0x84458140d9817e 0x3642d682ad0552 0x6d405c8083153e) (w 0xe4409802d00de 0x172401081fd0012 0x170c05f8257159e 0x762016c04f0043))))) (q (q (q (q (w 0x2fc010802d08e6 0xb60f18b5a8043 0x1aea01cc41f02e1 0x8401682e70b92) (w 0x20e09780750972 0x8d414d830b0a59 0x5bc14b852c81b3 0x59439e80af061e)) (q (w 0x194c1bc80d90016 0x1d405a80210386 0x20e2e18083025e 0xffc380809f0479) (w 0x16ac56783970b6a 0xac409785c31092 0x1d40418527055a 0x20e09782c3016a))) (q (q (w 0x3661ff84290af1 0x70c13940ed84de 0x3b42e1830f08f6 0x24409b8067005a) (w 0xa940b0812f020a 0xb601080830546 0xb402e858910c9 0x3641fd40838efa)) (q (w 0x51404140d9825e 0x14b2041c02d01b2 0x36404183a30732 0x2d404882ae8107) (w 0x83a041c02d0106 0x6f43c6800b0776 0x3e0fb81f5001e 0x20c14f851f0b59)))) (q (q (q (w 0x20c0fa8379026e 0x3b6163808281b3 0x66c2d081dd13fd 0x10a401f85c90352) (w 0x12e424f81f7083e 0xaa40418021026e 0xb4076806f01b2 0xf140b581b281ff)) (q (w 0x7dc2e1848f02fe 0xe7406c8527001e 0x7e405783f90636 0x36c1a0812f07f6) (w 0x20c0fa80ff0522 0x12e401080ed00de 0x3e05a802d026e 0xaf40fa80b5054d))) (q (q (w 0x2d42f94083805a 0x17401c809101b3 0xf6c007802d0106 0xe403380d88073) (w 0xe6007802d07b6 0x19e01680d9001d 0x27fa041c18f159d 0x1e1c2d0859d037e)) (q (w 0xa9c01084b9042a 0x46c01680b50a46 0x10a401f8039001e 0x19c048807504de) (w 0x148c153884700de 0x3c01680b500ea 0x43a007c0bf025e 0x724313808b02b6)))))) (q (q (q (q (q (w 0x10f4046814f0612 0x6143228671087e 0x22a438086ff122a 0x2b3c46e808f0416) (w 0x942e18082805b 0x183406440398042 0x2fc03f8038807f 0x3443e340678b92)) (q (w 0x1724033800f1056 0xf6c20f80f480cf 0x1c0432282b10072 0x2b3c2e480090b62) (w 0x2fc424847b0b86 0x170c0164009801e 0x13c2d6809308c2 0x84012828d0b1e))) (q (q (w 0x240338533001e 0x262007c1d30013 0x2b3c00488070376 0x24a010c0110126) (w 0x170c0074025801a 0xb40368288805b 0x19e1658a428073 0x1a5c34d83cb03d5)) (q (w 0x24c07b893f04ca 0x5e4033802f001a 0xacc3fc8813138e 0x240a8858f0082) (w 0x218c0e082670b92 0xe601c802d00da 0x19e00485c90035 0x3a036c1a70072)))) (q (q (q (w 0x24c006804f00f6 0x6c049404f80da 0x1724004800f001a 0x13c01c843303ca) (w 0x342e48030801b 0x440338092801b 0x17240188039001a 0x3e03f802c801b)) (q (w 0x139a00dc941001a 0xacc349403983ce 0x12c24c40418082 0x34034821907ce) (w 0x542006c5c90036 0x118c2e480090082 0xf9c00680110126 0x172411d400d8036))) (q (q (w 0x2400785c300b6 0x462e48825005a 0x13342e480310041 0x3e2e1800f0022) (w 0x240a8800d02d1 0x2dd2004c5c9001e 0x225408d8829044a 0xf6c2d9831b013a)) (q (w 0xc3423e847b04ce 0x2d43db82590f12 0x3e2c9802e801b 0x8ac008ca57105d) (w 0x62c15885ad06f2 0x98c130835b0f96 0x3404f80b1152e 0xbc00786e911de))))) (q (q (q (q (w 0x1252006c8330f6e 0x2b404e8ac30236 0x293c46780d7077e 0x108400687df04ae) (w 0x1b5a006c3db0f6e 0x18ac21f401b827e 0x45a010ca8b0c0a 0x7140af402d838a)) (q (w 0x12e419f4031810a 0x12e004850c8083 0x2022027c0090f69 0x2440a405b8012) (w 0x1a6004843680cf 0x20c2036c0090ff5 0x243ee406f8012 0x1fe004882c80f7))) (q (q (w 0x1f22041c0090b95 0x24145408d8012 0x2fe00489348133 0x28c2064c00911b5) (w 0x241c840d18012 0x166004805881b3 0x1aa06dc00914f1 0x24089406b8012)) (q (w 0x3de004829c81db 0x5207fc0091395 0xacc32e40098012 0x12840798300802b) (w 0x162449d40f382f2 0x45e08088a08227 0x45a093c4570125 0x171402c411781ae)))) (q (q (q (w 0x4de23d8af080b3 0xca08bc27d022d 0x4bc05d403384ae 0x5e18180168177) (w 0x2a0a009c0130101 0x4001402b8056 0xe1ee80928003 0x24a040c3e10125)) (q (w 0xdf4049413f83a2 0x52e2408092828b 0x24a0a7c37f0125 0x11dc0494151890a) (w 0x56e239809282b3 0x24a08cc1190125 0x414049416188f2 0x59622c8092820b))) (q (q (w 0x123a049c45d0125 0x10ec24a41678876 0x13dc0db822282d3 0x336066800a82e3) (w 0x5ee10685430599 0x2aaa0c2c5c500dd 0x424026418f8ce2 0x154c28984410216)) (q (w 0x42c22141098aa2 0x42423380290322 0x19c42a885530a26 0x14d425489150b72) (w 0xbc165807f0a6e 0x6140178a1f030a 0x65456d843c8213 0x245459c80290322))))))) (q (q (q (q (q (q (w 0x1bfc38386710bce 0x42e01785330b6a 0x19142f389a900c5 0x4a421e86a50d52) (w 0x9c23381770576 0x42c16a82430c7e 0x154429b8535122a 0x144c0c2802f0aa6)) (q (w 0x20dc4dc406380fe 0x35e1ed883901ae 0x110433886b30045 0xb54121802708ce) (w 0xbc2a98551122a 0x19c4542410b8a26 0x6442f381948253 0x16b401487070562))) (q (q (w 0x110423084670b6a 0x144c031810b0252 0x245429985510aa6 0xbc03f85370a6a) (w 0x5cc3364063830a 0xa4158819105aa 0x245423084670b5a 0x35e12b80d68217)) (q (w 0x14cc08588fb0045 0x1fc29b8535122a 0x642085c185005e 0x16b401482b1032a) (w 0x4a648a846108ce 0x5ce0bb81730099 0x10f2085c0630215 0x16c437f867106ea)))) (q (q (q (w 0x60c12f419580fe 0x1e4158863d03de 0x65423084670b5a 0x1bfc32286cb0a32) (w 0x42c1ba85b10e02 0x14d425489150a66 0x614017807f0a6e 0x17f203cc0630212)) (q (w 0x16dc380807f0952 0x1ea084c02f05a6 0x42403c410b8416 0xba031c18500c6) (w 0x41406740799486 0x26e416b81130296 0x240c0ab80a0819f 0x33c14780ff08fe))) (q (q (w 0xc48a813700da 0x7ec0d681648143 0x2840abc1050213 0xc322884b15e6) (w 0x55a050c25702b6 0x2564147415784ae 0xc03f8157019e 0x284380415782b6)) (q (w 0xb5416980d102ae 0x1e601780790586 0x2860ad80ad04b1 0xa3a0abc42b11c9) (w 0x24a0c1c07f03da 0xffc56a8195820a 0x1e40278157015a 0x16b415880031092))))) (q (q (q (q (w 0x4e4428407982b6 0x2b544e4816506be 0x196406441399436 0x38416585b50dfe) (w 0x56c0018093020e 0xc1ff83fb0272 0xbc0ad85ad0562 0x28545a581648273)) (q (w 0x2d0c04941999436 0x8f4380419b824e 0x38416582b10b6a 0x16b409c809f005e) (w 0x18c03c813982b6 0x16c0c2806f0a66 0xa3400a874c80c7 0x1b200ac07b05b6))) (q (q (w 0x45c04685e301d6 0x5440a5800a80df 0x29ac13c85b081d7 0x17f435a8701010a) (w 0x14dc29a84a9122a 0x18c03f8185005e 0x19c016840680c7 0x52e1ed8a46805b)) (q (w 0x67e4678ae9149d 0x69e03687a100cd 0x2d4a05dc41d0175 0x59207bc10101ee) (w 0x2a1c12e41a9820a 0x16c40e281890762 0x6be08c8092835b 0x51a0d9c145024d)))) (q (q (q (w 0xcb424d41478232 0x51402e41b58b62 0xab20ddc5290666 0x14aa0dec589020a) (w 0x1ab20dfc4a5017e 0x16b20e1c46f00fa 0x1741bc83fb0282 0x2ae13580aa8283)) (q (w 0x64e3fb87350325 0xfe20e4c2150f1d 0x666001819b0332 0x746041835b0b59) (w 0x24e0498a1b02c9 0x666001819907f5 0xffa0e9c6630fd9 0x2a7c04941d98126))) (q (q (w 0x5bc02b820c83bb 0x15c15e820c80af 0xc56b812680af 0x55c12a89b682df) (w 0x2c170816a83c7 0x2b9c08a83d906f6 0xafc4248a9f07ea 0x36c51741e58b5a)) (q (w 0x1a20f3c02f01c2 0x24c1ff83f90162 0x24c1fc41eb8232 0x7b60568069153e) (w 0x7be1ff81050125 0x119c01141ed83da 0x19d42a888a3004e 0x3f407d8209050a)))))) (q (q (q (q (q (w 0x8a435b86e911de 0x1b9c45285b50b62 0x8e2ca86f10e2a 0x65c0c985130255) (w 0x1a3414384c70986 0x21c038833d03ae 0xafc1c28ae703f6 0x8c12b82a91092)) (q (w 0x1a454f83f9061a 0x1ba433888eb051a 0x1bcc2f386f10d6e 0xb0c2d882290a96) (w 0x1b9c45281ed0b6a 0x8e056809f0b2a 0x1b9c4528a5b01f9 0x139411840fb8b2a))) (q (q (w 0x48c53e827b0372 0x1c640c9c2571372 0xe842d68849073a 0xffc0348ad501f6) (w 0x152c161802307f6 0x7b40b385b10b6a 0x8e2ca86e7114a 0x8c0f6ca5b105d)) (q (w 0x7ac1ad80788047 0x7ea03cc0230106 0x290c161827b0372 0x244027835b12fa) (w 0x95c05681f9015e 0x46c0ed81928123 0xe742d6809d0532 0x2b5418d83a114fa)))) (q (q (q (w 0x2441fd83ff00d2 0x59c105807b04ae 0x19c06d818300f2 0x20c011806d005e) (w 0x1e60a281948047 0x4840fb83410461 0x5ac56a839d0af2 0x4f454f8ae707f2)) (q (w 0x332048c0ad00d2 0xa7c1a0809d078a 0xe742bc812103ee 0xfec1ff806915aa) (w 0xb0c2a580b50122 0x1b9c45285b50b62 0x2b41ff40918b2a 0x8bc090892b15aa))) (q (q (w 0x1ff440b893f1052 0x165437388b50122 0x1ea048c07902ce 0x69a066c2610286) (w 0x21ac08dc28f094e 0x46a09ec0cd04ae 0x27c1ff8ad50242 0xafc048802f027a)) (q (w 0x14ec2d682b11092 0x692011c0830046 0x1af443e4091953e 0x16d42ca86f10d6e) (w 0x4b4014411b916e 0x5f433a849d0322 0xa1408d86090aa2 0x165437886b701fa))))) (q (q (q (q (w 0x22dc2da85b10452 0xaa4083843e8053 0x19c4161802904ae 0x165445b86e90b6a) (w 0xde415e81ff08c2 0x7ca014c02302b6 0x2b4027809102f2 0x2d54024802c8123)) (q (w 0x19c434c86b30dfe 0x274083843f0d4a 0xff403480e714fa 0x95c18d80870122) (w 0x19c06d820b00f6 0x56c230802900da 0xba014c02308f6 0xa6014802d83da))) (q (q (w 0x16d42a582c30591 0xde415e88b70b62 0x219412d828e8093 0x82c03d825710d6) (w 0x1240368067037e 0x2461bc81f504e2 0x20a42ad84b90665 0x165437388b5127e)) (q (w 0x24401787fd102e 0x20c01183790052 0x28e40c381a28047 0xd943a683bf03c2) (w 0x49c0b1804301ba 0xffc1868ad50126 0x1b9c47588a5015a 0x1a404185950dd2)))) (q (q (q (w 0xa6011815b0332 0x324058810703b1 0x1bfc09c865906b6 0x38415982cb1302) (w 0x20c0cc80690052 0x1a2014c15b0046 0xc6c1ff83f9015a 0x20c29d85ad138a)) (q (w 0xb2021c15b0046 0x2d32014c0430052 0x165437388a514b6 0x132016c02303ce) (w 0xde4539817d03fe 0xac409885ad08c2 0x19d4004825f04c6 0x16c42da8a770452))) (q (q (w 0x23bc45286b7112e 0x165437486e70de2 0xb429d80290046 0x274c0df40438106) (w 0xb2c4c086f70dfe 0x14ec02180e10566 0xb60118083005a 0xacc3748009003d)) (q (w 0xb401787f10b2a 0x7e04180230052 0x108454f8ad501d9 0x8e0b78165024e) (w 0x11ba014c1131371 0x185447a83cd05b2 0x5d43d386ab01de 0x168c04288dd0062))))))))) (q (q (q (q (q (q (q (q (w 0x1ba447788eb07ce 0x1bc447487150d6e 0x22942d885510952 0x3f414285950dce) (w 0xb62ca86e7114a 0x95c067895f01ed 0x24c1fc840f005a 0x3ac10e8403153e)) (q (w 0x1b9c45285b50586 0x2b40ad80230b2a 0xb60ad81ef003e 0x10e24e8aa50385) (w 0x72429d8145136d 0x1360ad81f70106 0x3fc161802901a1 0x1d1a014c5b10b6a))) (q (q (w 0x65c26440698696 0x2b241ff8043061a 0x128403480f1013e 0x28402783e702f2) (w 0x1c1435f861d0d6e 0x1fc06d80290e02 0xb448a806d00c6 0x8c0a880eb009a)) (q (w 0x21f2014c01f02b6 0x168c0218ac9026a 0x1ba437888eb0d6e 0x342ca88f502f2) (w 0xa4417802f0e82 0x8c0a880eb009a 0xa600f83e702b6 0x106a016c3770395)))) (q (q (q (w 0xb7c170892311fe 0x5c404c404d85ae 0x26c013409184ea 0x168c46e82090f4e) (w 0x23ac07e82850cea 0x1b9c45286b70dd2 0x24e2ca86f10e2a 0xde424e81ff02e5)) (q (w 0xb5c25d409d88c2 0x16d416180931372 0xa42ca86e7114a 0x1c40b440a1803e) (w 0x1c612b846d03f6 0x9d413d81b70131 0xb0c1fd84bb081e 0x165437388a50b6a))) (q (q (w 0x19d404e89b904ae 0x1b9c45281c50d6e 0x2762ca86f10e2a 0x5e434284650cc1) (w 0x1fdc3d5820911ea 0x58c0b483a7013a 0x24c0508071153e 0x229435b85b50586)) (q (w 0x7c2ca86e70de2 0x57426140718052 0x9643c48461061a 0x164437488eb015a) (w 0x7c03880fd0952 0x35c57440938052 0xb0c0498a4f1072 0x7c03884210b6a))))) (q (q (q (q (w 0x24408f4071916e 0x2462da85b10586 0x4cc17f821f02bd 0x194435b85e7151e) (w 0x1c1438382b90c8a 0x23c05e80e90e02 0x245403d80d111ba 0x2440b4409382f2)) (q (w 0xa3c026892308da 0x24612b807f12b2 0x65c4bf82d30251 0xc341d084c912fa) (w 0x1a4078809f07fe 0x12742508a8f08c2 0x187435b85e70cea 0x1c0438287070d7e))) (q (q (w 0x13c0bc80930122 0x1fc031806d003e 0x1a6014807101b6 0xefc0b480d90245) (w 0x10840858a4f1072 0x7c03880db00d2 0x1844bc40698052 0xa0c013822d032e)) (q (w 0x26c0bc8a8f0062 0x1adc37388a500c3 0x165437985e70de2 0x1c446e87a680e3) (w 0x1b9c4528715050a 0xebc22140718b2a 0x9c314815f021e 0x27c4bd819700fa)))) (q (q (q (w 0xe7425083ff029a 0x6d42c18467078e 0x9d404c81d5039e 0x21c038892304f6) (w 0x21242d58385016a 0xb0c2a582cd0562 0x1c540e285b50b62 0x1bc433888a50d6e)) (q (w 0x7c2ca86e90dce 0x20c29d8029051a 0x16ac164407180d2 0x22942da80e30586) (w 0x164c47686e70a96 0x7c20180710842 0x27c00e407180d2 0xe7425083ff0d6a))) (q (q (w 0x7540e78583078e 0x32c42485ab0132 0x1854166827b04ea 0x2140ba82c30a96) (w 0x14ec0e285b50b62 0x7612b826702f2 0x2640ea819700c9 0x9ec13a8129033a)) (q (w 0xc0416182d30482 0x11841e3897d12fe 0x179c33a849d0942 0x1c1c35f884b0d6e) (w 0x1c0c00e87010e0a 0x248c252828f010e 0x5e412b89b9045e 0x14ec201804f0126)))))) (q (q (q (q (q (w 0x91200ec06d0106 0x24540858027010e 0x2ce438086450c22 0x1ec46e87070bce) (w 0x2340c581cc80cb 0x6fc03eca530b9e 0xe14424814103ea 0x34446e86ff00ca)) (q (w 0x1084041853b00f6 0xa40348071003a 0x8bc0cf4065803e 0x1a4038801d00ca) (w 0xba00ec029003e 0x1d2014c01d14b6 0xa5411940658972 0x19441481ab0266))) (q (q (w 0x23bc3a087df0c5a 0x2a3c37388530dd2 0x5e42ca86f10d6e 0x1a6417802f0ffa) (w 0x7540a4821501e5 0x28ec13d82690132 0x25fc18082c30442 0x23d423085ad0562)) (q (w 0x99c12b89b91246 0xa4417853b00d2 0x1bcc35b85e7151e 0x39c2ca81790de2) (w 0xbc00688330ffa 0x7600f828d003a 0xa600e809711ad 0x13c32289bb04b1)))) (q (q (q (w 0xacc4c080e90e02 0x25c01480e100f6 0xa600f815b003a 0x16c4161854b03ad) (w 0x1b9c45283650b6a 0x664207840d0b2a 0x12a034c0eb02b6 0xbec07982c30bd6)) (q (w 0x40449182b110d6 0x1fb410a853b0b5a 0x66a025c15b02f2 0x56c12c814b15aa) (w 0x260402587a880e3 0xa4034815100e2 0x1b9c452815b0046 0x1bcc2f386f10d6e))) (q (q (w 0x8e00f801d0b2a 0xadc12f81970085 0x199c33586450d6e 0x3840bc82b31562) (w 0x1c4011804f122a 0x8e00e801f07ce 0x9c0b984670939 0x16c410485a30aa2)) (q (w 0x243f64029838a 0x1ba44778061006a 0x1adc33a86f30bce 0x22944c0871f0de2) (w 0x163201ac5950dce 0x29341df80410202 0xd43d484211072 0x19d438f80290fd6))))) (q (q (q (q (w 0x23ac45286b71302 0x165437486e70de2 0x7c00e8023163a 0xa446887e08053) (w 0x29b401f4029803a 0x63c2f380890156 0x1bfc383808f0ca2 0x1ec0668ab30e02)) (q (w 0x38416582b30e9a 0x1c0c000811c806b 0x184433a8a6d094e 0x1adc2f38321051e) (w 0x20e408b86451096 0x1c0438287070842 0x2acc4c08a39009e 0x99c16583e711b2))) (q (q (w 0xf9c201803501c2 0x7c011802900da 0x2940214001803a 0xf9c03887b702f2) (w 0x253431680090e82 0x1bc443e88ef0d6e 0x20cc159800f0dd2 0x74000802f0fe2)) (q (w 0x2122000c12f003e 0x20c29d85ad00f2 0x51c3d3401d82b6 0x21240b6817903a2) (w 0x1aac1018385154a 0xf9c46e80310d0a 0x16c407e855102b6 0x1b9c4528001068a)))) (q (q (q (w 0x7e2ca86f10d6e 0x56c0e881190551 0xffc54f81088047 0x8c424831902ae) (w 0x742011c01d02b6 0x55c1fd88490162 0xae402140298856 0x95c4b08022806b)) (q (w 0x165437388a5003e 0xfea00fc001003a 0x7c20e8ac703ba 0x40ad801d0052) (w 0x141bb812a803f 0xfe2ae80fd035a 0xfc28889eb0ab1 0x54c028805f0daa))) (q (q (w 0xa3400083450166 0x8a445a86e90ce2 0x1b9c45285b50b62 0xc14095403f8b2a) (w 0x133c34e4005800a 0x5d433c80050762 0x19c4202815300a2 0x10611488b5114a)) (q (w 0x19c457c802d0255 0x15440c88087005b 0x1043948811010a 0x1b9c45286e9051a) (w 0xffa020c2290b2a 0xc641e9817f03ca 0x16b442482bf0097 0x20c01480570a76))))))) (q (q (q (q (q (q (w 0x16c401f80410092 0x165437388a50b6a 0x7c000834502ce 0x180410281a4803f) (w 0x4dc1b78891112a 0x26e449284ba807f 0xb0c2a5817b007e 0x212420e85b50b62)) (q (w 0x22dc000801f026e 0x9d40738098803f 0xc8405c80c703c2 0xb434b8405080e) (w 0x95c30a8023010e 0x47c2a8819102ea 0xb0c068854b01fe 0x16d42d8808511ba))) (q (q (w 0x19c48a828d038a 0x406d858500fe 0x12c106402d803e 0x212415f85ab058a) (w 0x152c12b82cd10ca 0x16d42d882c301a2 0x83201fc0830a76 0x129405f842b031a)) (q (w 0x1064e8820b009e 0x8bc024c9eb051d 0xfc37f804100f6 0xb400e808302ce) (w 0x7600f800100ce 0x256403d8925051d 0x248c446402d91ba 0x145c0f48033066a)))) (q (q (q (w 0x1b2c085892501fe 0x1fc06d802d0dfe 0x4dc424801f00c6 0xb32016c001003a) (w 0x16d42d882c30a96 0x129c20e807c8067 0x5040fa80330dfe 0x20c09d853b051e)) (q (w 0x4dc20e8849005a 0x76000801f003a 0x30431689650085 0xd44bf401f82f2) (w 0x95c01182c30402 0x1edc0bc801f0fbe 0x1d041f3815b0052 0x10f200fc817005e))) (q (q (w 0x5dc1d48095070e 0x18b4230849d0936 0xd14495842b03c6 0x8e40b84050e82) (w 0x20a42538b2b001d 0x295c4178023045e 0x19c44778001003e 0x23a437388b50dd2)) (q (w 0x1bcc2f386f10d6e 0x74200fc01d001e 0x212420e83fb015e 0x270c00f8001026e) (w 0x74017801f001a 0x2a94101400d825e 0x1ea434286ab02f2 0x154400ec9810062))))) (q (q (q (q (w 0x6645a6842b0b62 0x7e0ad834507ce 0xf2011c10110d5 0x1f94235801d0856) (w 0x129c1a283e71302 0x16d43a6802313c2 0x1adc00f86ef10f2 0x22940ad80010de2)) (q (w 0x762ca800d0dce 0x2a1c00289eb0359 0x19c44c087e5080a 0x742da85b10452) (w 0x1ba437388a5116a 0x3400083450b2a 0x704190811c800b 0x27c07b8b5d0032))) (q (q (w 0x35200cc41d07f6 0x1ea401d80bb0d8e 0x21e400c846111ea 0x1ba437788eb11de) (w 0x24943f489050b26 0x1d344c088dd010a 0x22dc000800d000a 0xacc0ad80f4800b)) (q (w 0x94200cc42b01c2 0x1bdc0c7810d0956 0x191432c80c90032 0x290c38086ff009e) (w 0x245400083e71302 0x3407082b30596 0x10a002c12f000a 0x10ac3db8179056e)))) (q (q (q (w 0x1d041f3815b07f6 0x1bc435b88330012 0x27c017862d129a 0x3c37488ef04c2) (w 0xa00cc7f10566 0x23bc4a680190012 0x1fc4419800f0dd2 0x40068005005e)) (q (w 0x171403280f88003 0x1632388248007 0xe00085c50006 0x4bc00181850001) (w 0x42e280f88007 0x2ce44bf82508013 0x179c3f681d30566 0x1ba447788970de6))) (q (q (w 0x21c2c986e90206 0xc00085c507ce 0xc840db8072801b 0x204c4ab84050f8e) (w 0x23bc45a85c50fda 0xe42ca86e90dce 0x40048003001a 0x42e280048007)) (q (w 0x600081850006 0x1562001c13f0351 0x168c01340058036 0x1dc189827e8013) (w 0x118c03389a3024a 0x5640d9400d80b6 0x264b780088033 0x6e03580b90dbd)))))) (q (q (q (q (q (w 0x6c08b8a7f01c9 0xd1c00b401b809a 0xd3411383f3008a 0x101419081e10f7a) (w 0x1c9426685a301de 0x15442a587d10952 0x1adc2d880850486 0x1bc447588a5116a)) (q (w 0x195c04186e90dce 0x5e2c880010ffe 0x1f8c00ec2c3019d 0x20400089810b6a) (w 0x195c3e88017116e 0x26200bc001100a 0x2e4190827503c2 0x2200fc407080a))) (q (q (w 0x23ac2d880850486 0x1adc53586e7114a 0x1ba445588c50de2 0x21402880048013) (w 0x204445285b1038a 0x2637384cd0012 0x6e408980d30301 0x16d4161801b01d6)) (q (w 0x260400480810002 0x1b9c37888a511d2 0x1c742c8801701f6 0x8e440240098b22) (w 0x1644004800114b2 0xfb4045843e8013 0x4437440178ce2 0x1bda004c5910012)))) (q (q (q (w 0x22ba008c02f01a2 0x39c06380770112 0x95c00f8617011a 0x384161811103c2) (w 0x714190854b0aa2 0x10142d889810b6a 0x1a5c37f8189080e 0x19c008820b0d3a)) (q (w 0xbc000805b0106 0x74070401b899a 0x1a7437f89810b6a 0xbc00d80810022) (w 0x6e00480db00fe 0x761478a4100fd 0x6e004802f0036 0x16c40e285510019))) (q (q (w 0x2974003400d810a 0x1bfc3478afb0ce2 0x1014010800d0e02 0x13c0378067024a) (w 0xbc48a84cd1346 0x16c008826708c6 0x1fc06d801d0002 0x1e004801b005e)) (q (w 0x22e4004c8ab002d 0x118c10380850c4a 0x4635b80b6801b 0xaa446f81610005) (w 0x1540dd80b51092 0x12e42948145020a 0x1c041853b0ab6 0xc04b85b48007))))) (q (q (q (q (w 0x5e2ca86e7114a 0x1ba42da89eb16d5 0x5c2ca86e7114a 0x1640018ac0802f) (w 0x5c17980070106 0x5e0b0805c8007 0x6ba00cc01902ca 0x2c02e814f02c2)) (q (w 0xab409f82e103ea 0x45412b88490552 0x56409f80788037 0x6e082801b003b) (w 0x21aa00fc1df1471 0xb2c3e28101027e 0x1c001801b11ae 0x92450e824e8043))) (q (q (w 0x29a415982610146 0x23ac45588ef0c5a 0x7c2c888290dd2 0x843a0880b0fe2) (w 0xc00d85110002 0xda001c083000e 0x414424801903ea 0x7d400b85ac8033)) (q (w 0x281200bc8490556 0x5c46f81f7037a 0x414424813f0032 0x7400380830a76) (w 0x6fc34e4017800e 0x16d400a86ff03d2 0x14ec068801701c2 0xc0178083000e)))) (q (q (q (w 0x6c00f80e0802b 0x5c061828e802f 0x6c070802f0596 0x1c0418003002a) (w 0x229411c88828007 0x25e200ac5950dce 0xc541278027048a 0xac45e80530572)) (q (w 0x118c37480a90146 0x1d04405800f1116 0x10f2007c511002a 0x19c425280bf06e6) (w 0x237423186ff0416 0x3c017805b00f6 0x20c003853b0002 0x3411f400f8006))) (q (q (w 0x118c373817d114a 0x37c0d081c6801b 0x23c400587ff05ee 0x1ef41a683a700a2) (w 0x13340ef8055000a 0x229437786370a22 0x165437886b70dce 0x20ea002c2570586)) (q (w 0x7142da80051432 0x343f180850b62 0x1b9c45289810a22 0x20c003853b0b2a) (w 0x16000800f0006 0xc4457c81b10011 0x2534004c8ab07d6 0x2dc3a088ef0496)))))))) (q (q (q (w 0x222c05186f10d6e 0x22ac405846307d6 0x400285950dd2 0x65c44440058006) (w 0x19d411f8173094e 0x2140e28a73093a 0x22ac45288730d66 0x118c52e868b0d22)) (q (w 0x22ac54480088017 0x1a2c05381548013 0xbdc13b804708d2 0x29cc24e849b0062) (w 0x16d400486650d66 0xa342318085038a 0x1c140088008801b 0xa3412b800d0dfe))) (q (q (w 0x12437f400988c6 0x38451c898103be 0x2454288800b0012 0x3c002805b005e) (w 0x404180070006 0x18b4009888a8007 0x22ac25684ab08d2 0x1654374869d11de)) (w 0x40628002800b 0xc00280248003 0x181850002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2108305 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1069 6),(R Z2169 u122 122),Z3384⟩,⟨(R u71 (R u70 Z343 70) 71),Z1411,Z2419,Z3661⟩,⟨Z577,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2691,Z3883⟩,⟨(R u1 Z795 1),(R (R Z1900 u69 69) u97 97),(R u128 Z2902 128),Z3982⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R u7 Z1118 7),Z2253,Z3439⟩,⟨(R u26 Z424 26),Z1465,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3733⟩,⟨Z625,Z1746,Z2738,Z3912⟩,⟨Z903,(R u70 Z1950 70),(R u128 Z3097 128),Z4010⟩⟩,⟨⟨Z190,Z1163,(R (R Z2300 u47 47) u61 61),Z3563⟩,⟨Z484,(R (R Z1528 u90 90) u96 96),(R u50 Z2560 50),Z3780⟩,⟨(R u70 Z676 70),(R Z1796 u97 97),(R u126 Z2787 126),Z3937⟩,⟨Z951,(R u71 Z2003 71),(R (R Z3263 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u71 Z301 71),(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),Z2329,Z3613⟩,⟨Z521,Z1572,Z2626,Z3840⟩,⟨(R u71 Z726 71),Z1839,Z2836,Z3958⟩,⟨Z1000,(R u121 Z2102 121),Z3333,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1077 6),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3390⟩,⟨(R u1 Z370 1),(R (R Z1424 u90 90) u96 96),Z2424,Z3696⟩,⟨Z590,(R u1 Z1659 1),(R Z2695 u114 114),Z3896⟩,⟨(R Z814 u25 25),(R u6 Z1918 6),(R u121 Z2943 121),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),Z2263,Z3446⟩,⟨(R u26 Z440 26),(R Z1477 u125 125),(R u57 (R u50 Z2493 50) 57),Z3741⟩,⟨(R u6 Z638 6),Z1752,(R Z2747 u125 125),Z3919⟩,⟨Z913,(R u7 Z1965 7),(R u128 (R u126 Z3199 126) 128),Z4018⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1190,Z2306,Z3569⟩,⟨Z496,(R u32 Z1537 32),(R (R u50 Z2566 50) u58 58),Z3789⟩,⟨Z686,Z1806,(R Z2802 u114 114),Z3942⟩,⟨(R (R Z975 u28 28) u52 52),(R u48 Z2013 48),(R u128 (R u126 Z3301 126) 128),Z4045⟩⟩,⟨⟨(R u71 Z309 71),(R (R (R Z1344 u25 25) u28 28) u59 59),Z2334,Z3617⟩,⟨Z528,Z1578,(R Z2641 u123 123),Z3859⟩,⟨(R u71 Z732 71),Z1847,Z2843,Z3967⟩,⟨Z1004,Z2135,Z3341,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4127,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),Z2214,Z3417⟩,⟨(R u65 Z399 65),(R (R Z1450 u25 25) u61 61),(R Z2430 u112 112),Z3712⟩,⟨(R Z602 u5 5),(R u50 Z1701 50),Z2700,Z3901⟩,⟨(R u26 Z856 26),(R u6 Z1924 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4162 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1146 71),(R Z2270 u112 112),Z3501⟩,⟨Z460,Z1481,(R u57 Z2502 57),Z3758⟩,⟨(R u6 Z650 6),Z1763,(R Z2752 u125 125),Z3927⟩,⟨Z924,(R u7 Z1977 7),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u70 Z274 70),(R Z1213 u96 96),Z2315,Z3575⟩,⟨Z504,(R u32 Z1541 32),Z2613,Z3817⟩,⟨(R u7 Z700 7),(R (R Z1824 u44 44) u52 52),Z2820,Z3946⟩,⟨Z983,Z2043,Z3319,Z4066⟩⟩,⟨⟨(R u71 Z313 71),Z1365,Z2360,Z3629⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1585 u96 96),(R Z2646 u123 123),Z3863⟩,⟨(R u48 Z746 48),Z1851,Z2847,(R Z3971 u56 56)⟩,⟨Z1032,(R (R Z2143 u44 44) u58 58),Z3355,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4134,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R Z2221 u123 123),Z3432⟩,⟨(R u65 Z411 65),Z1457,(R u48 Z2450 48),Z3719⟩,⟨Z616,Z1730,(R Z2726 u61 61),Z3905⟩,⟨(R (R (R Z895 u81 81) u90 90) u114 114),(R u70 Z1940 70),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4006⟩⟩,⟨⟨Z164,(R u71 Z1153 71),(R Z2275 u112 112),Z3514⟩,⟨Z474,(R u32 (R u26 Z1492 26) 32),(R u121 Z2525 121),Z3763⟩,⟨(R u70 Z667 70),Z1780,(R (R Z2777 u56 56) u62 62),(R Z3931 u56 56)⟩,⟨Z942,(R u71 Z1997 71),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4033⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1258 121),(R Z2325 u125 125),Z3591⟩,⟨Z512,Z1546,(R (R Z2619 u52 52) u59 59),Z3830⟩,⟨(R u71 Z717 71),Z1832,(R Z2829 u56 56),Z3952⟩,⟨Z995,(R Z2062 u112 112),Z3323,Z4072⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1373 u123 123),(R u126 Z2365 126),Z3645⟩,⟨Z563,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2681,Z3875⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1876 u5 5),Z2856,Z3977⟩,⟨(R (R Z1051 u69 69) u81 81),(R Z2164 u122 122),Z3376,(R Z4109 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4117,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z2170,Z3385⟩,⟨(R u71 (R u70 Z344 70) 71),Z1421,Z2420,Z3670⟩,⟨Z578,(R u1 Z1644 1),Z2692,Z3884⟩,⟨(R u1 Z798 1),(R (R Z1901 u69 69) u97 97),Z2908,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),Z2257,Z3441⟩,⟨(R u26 Z431 26),Z1466,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3735⟩,⟨(R Z627 u69 69),Z1748,Z2739,Z3916⟩,⟨Z905,(R u70 Z1951 70),Z3098,Z4014⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1168 32),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3564⟩,⟨Z490,Z1534,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3783⟩,⟨(R u70 Z677 70),(R Z1798 u97 97),(R u126 Z2788 126),Z3938⟩,⟨Z952,(R u71 Z2004 71),(R u128 (R u126 Z3291 126) 128),Z4042⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R u48 Z2330 48),Z3614⟩,⟨Z522,Z1573,Z2632,Z3841⟩,⟨(R u71 Z727 71),Z1840,Z2837,Z3959⟩,⟨Z1001,(R u121 Z2106 121),Z3335,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1086 70),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3412⟩,⟨(R u1 Z373 1),(R (R Z1427 u90 90) u96 96),Z2425,Z3707⟩,⟨Z596,(R Z1661 u41 41),(R Z2696 u114 114),Z3897⟩,⟨Z845,(R u6 Z1920 6),(R u121 Z2944 121),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4158 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),Z2264,Z3462⟩,⟨Z443,(R Z1478 u125 125),(R u57 (R u50 Z2496 50) 57),Z3742⟩,⟨(R u6 Z642 6),Z1754,(R Z2748 u125 125),Z3920⟩,⟨Z916,(R u7 Z1968 7),(R u128 (R u126 Z3200 126) 128),Z4020⟩⟩,⟨⟨(R u70 Z271 70),Z1196,Z2307,Z3570⟩,⟨Z500,(R u32 Z1538 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3803⟩,⟨(R u7 Z691 7),Z1812,Z2806,Z3943⟩,⟨(R (R Z976 u28 28) u52 52),(R u48 Z2016 48),(R u128 (R (R Z3315 u96 96) u112 112) 128),Z4047⟩⟩,⟨⟨(R u71 Z310 71),(R (R (R Z1345 u25 25) u28 28) u59 59),(R u48 Z2340 48),Z3618⟩,⟨Z529,Z1579,(R Z2642 u123 123),Z3860⟩,⟨Z735,Z1848,Z2844,Z3968⟩,⟨Z1005,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3351,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4128 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R Z2217 u123 123),Z3424⟩,⟨(R u65 Z402 65),(R (R Z1451 u25 25) u61 61),(R Z2431 u112 112),Z3713⟩,⟨Z607,(R u50 Z1707 50),Z2703,Z3902⟩,⟨(R u50 Z858 50),(R u6 Z1925 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨Z161,(R Z4164 u56 56),Z161,Z161⟩,(R u71 Z1148 71),(R Z2271 u112 112),Z3505⟩,⟨(R Z468 u90 90),(R u32 (R u26 Z1482 26) 32),(R u57 Z2503 57),Z3759⟩,⟨(R u6 Z651 6),Z1769,Z2753,Z3928⟩,⟨Z929,(R u71 Z1988 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4028 u56 56)⟩⟩,⟨⟨(R u70 Z275 70),(R Z1214 u96 96),Z2317,Z3578⟩,⟨Z506,(R u32 Z1543 32),(R (R Z2615 u52 52) u59 59),Z3823⟩,⟨(R u7 Z703 7),(R (R Z1825 u44 44) u52 52),Z2821,Z3949⟩,⟨Z985,Z2049,Z3320,Z4067⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1370 u123 123),(R u126 Z2361 126),Z3632⟩,⟨Z560,(R u32 Z1589 32),Z2678,Z3864⟩,⟨(R u48 (R u32 Z749 32) 48),Z1852,Z2849,(R Z3972 u56 56)⟩,⟨Z1034,Z2156,Z3372,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4135,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1105,(R Z2222 u123 123),Z3433⟩,⟨(R u65 Z412 65),Z1459,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3721⟩,⟨Z618,(R (R Z1742 u97 97) u114 114),Z2729,Z3906⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),(R u70 Z1941 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4007 u56 56)⟩⟩,⟨⟨Z187,(R u71 Z1155 71),Z2276,Z3515⟩,⟨Z478,(R u32 (R u26 Z1493 26) 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3775⟩,⟨(R u70 Z668 70),Z1789,(R u126 Z2781 126),(R Z3932 u56 56)⟩,⟨(R Z945 u81 81),(R u71 Z1999 71),(R u128 Z3245 128),Z4034⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1261 121),(R Z2326 u125 125),Z3593⟩,⟨Z513,Z1547,Z2621,Z3833⟩,⟨(R u71 Z720 71),Z1833,Z2833,Z3955⟩,⟨Z996,(R u121 Z2093 121),Z3327,(R Z4073 u56 56)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1374 u123 123),(R u126 Z2372 126),Z3651⟩,⟨Z574,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2682,Z3880⟩,⟨(R (R Z789 u96 96) u112 112),Z1881,Z2857,Z3978⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z2166 u122 122),Z3378,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4118,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3386⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1422 u90 90) u96 96),Z2421,Z3689⟩,⟨Z579,(R u1 Z1653 1),Z2693,Z3885⟩,⟨(R u1 Z808 1),Z1905,(R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4154 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),Z2258,Z3443⟩,⟨(R u26 Z433 26),Z1468,Z2488,Z3737⟩,⟨(R Z628 u69 69),Z1749,Z2742,Z3917⟩,⟨Z907,Z1952,(R (R Z3102 u122 122) u123 123),Z4015⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1174 32),Z2303,Z3566⟩,⟨Z493,(R u32 Z1535 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3784⟩,⟨(R u70 Z679 70),Z1799,(R u126 Z2793 126),Z3940⟩,⟨Z957,Z2005,(R u128 (R u126 Z3292 126) 128),Z4043⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R u26 Z1295 26) u28 28) u58 58),(R u48 Z2331 48),Z3615⟩,⟨Z526,Z1575,Z2636,Z3854⟩,⟨(R u71 Z729 71),Z1841,Z2838,Z3960⟩,⟨Z1002,(R u121 Z2109 121),Z3337,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4123,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u70 Z1089 70),Z2201,Z3413⟩,⟨(R u1 Z379 1),Z1428,Z2427,Z3708⟩,⟨Z599,Z1693,(R Z2697 u114 114),Z3898⟩,⟨(R u26 Z847 26),(R u6 Z1921 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4159,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1142 71),Z2265,Z3479⟩,⟨Z451,(R Z1479 u125 125),(R u57 (R u50 Z2497 50) 57),Z3746⟩,⟨(R u6 Z644 6),Z1757,(R Z2750 u125 125),Z3921⟩,⟨Z919,(R u7 Z1971 7),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4021⟩⟩,⟨⟨(R u70 Z272 70),Z1202,Z2309,Z3572⟩,⟨Z501,(R u32 Z1539 32),Z2594,Z3810⟩,⟨(R u7 Z694 7),(R (R Z1820 u44 44) u52 52),Z2817,Z3944⟩,⟨(R (R Z977 u28 28) u52 52),(R u48 Z2022 48),Z3317,Z4063⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1346 u25 25) u28 28) u59 59),(R u48 Z2342 48),Z3619⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1581 u96 96),(R Z2644 u123 123),Z3861⟩,⟨Z739,Z1849,Z2845,Z3969⟩,⟨Z1019,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3352,(R Z4086 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4129,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R Z2219 u123 123),Z3425⟩,⟨(R u65 Z405 65),(R (R Z1454 u25 25) u61 61),(R Z2432 u112 112),Z3716⟩,⟨Z612,(R u50 Z1710 50),Z2712,Z3903⟩,⟨(R u50 (R u26 Z860 26) 50),(R u70 Z1935 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z162,Z4166,Z162,Z162⟩,(R u71 Z1150 71),(R Z2272 u112 112),Z3510⟩,⟨(R Z472 u90 90),(R u32 Z1483 32),(R u57 Z2505 57),Z3760⟩,⟨(R u6 Z653 6),Z1777,(R u50 Z2759 50),Z3929⟩,⟨Z931,(R u71 Z1991 71),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4029⟩⟩,⟨⟨(R u70 Z276 70),(R Z1215 u96 96),Z2320,Z3579⟩,⟨Z507,(R u32 Z1544 32),(R (R Z2616 u52 52) u59 59),Z3824⟩,⟨(R Z709 u47 47),Z1827,Z2823,Z3950⟩,⟨Z986,(R Z2059 u112 112),Z3321,Z4068⟩⟩,⟨⟨Z315,(R Z1371 u123 123),Z2362,Z3642⟩,⟨Z561,(R u32 Z1590 32),Z2679,Z3866⟩,⟨(R u48 Z752 48),Z1866,Z2850,Z3973⟩,⟨Z1039,Z2158,Z3373,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4136 u56 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,Z2251,Z3434⟩,⟨Z417,Z1460,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3722⟩,⟨Z619,(R (R Z1743 u97 97) u114 114),Z2732,Z3910⟩,⟨Z898,(R u70 Z1944 70),(R u128 Z3095 128),(R Z4008 u56 56)⟩⟩,⟨⟨Z188,(R u71 Z1156 71),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3524⟩,⟨Z480,(R u126 Z1516 126),(R u50 Z2547 50),Z3776⟩,⟨(R u70 Z670 70),(R Z1794 u97 97),Z2782,Z3933⟩,⟨(R Z947 u81 81),(R u71 Z2000 71),(R u128 Z3246 128),Z4037⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u26 Z1286 26),(R Z2327 u125 125),Z3596⟩,⟨Z516,Z1560,Z2623,Z3835⟩,⟨(R u71 Z721 71),Z1834,Z2834,Z3956⟩,⟨Z998,(R u121 Z2096 121),Z3328,Z4074⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1409,(R u126 Z2374 126),Z3654⟩,⟨Z575,(R (R u32 Z1611 32) u64 64),Z2683,Z3881⟩,⟨(R (R Z790 u96 96) u112 112),Z1886,(R u128 Z2890 128),Z3980⟩,⟨(R (R Z1055 u69 69) u81 81),(R Z2167 u122 122),Z3380,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4119 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1076 6),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3388⟩,⟨Z368,(R (R Z1423 u90 90) u96 96),Z2422,Z3690⟩,⟨Z580,(R u1 Z1656 1),(R Z2694 u114 114),Z3886⟩,⟨(R u1 Z811 1),(R u6 Z1909 6),(R u121 Z2942 121),Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4155,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),Z2259,Z3445⟩,⟨(R u26 Z437 26),(R Z1476 u125 125),(R u57 (R u50 Z2490 50) 57),Z3739⟩,⟨(R u6 Z635 6),Z1751,Z2745,Z3918⟩,⟨Z909,Z1958,(R u128 (R u126 Z3198 126) 128),Z4017⟩⟩,⟨⟨(R u6 Z263 6),(R Z1186 u56 56),Z2304,Z3568⟩,⟨Z495,(R u32 Z1536 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3787⟩,⟨Z682,Z1800,(R u126 Z2794 126),Z3941⟩,⟨(R (R Z973 u28 28) u52 52),Z2011,(R u128 Z3295 128),(R Z4044 u56 56)⟩⟩,⟨⟨(R u71 Z308 71),Z1322,(R u48 Z2333 48),Z3616⟩,⟨Z527,Z1576,Z2639,Z3858⟩,⟨(R u71 Z730 71),Z1846,Z2839,Z3962⟩,⟨Z1003,Z2117,Z3339,Z4081⟩⟩⟩,⟨⟨⟨⟨Z35,Z4126,Z35,Z35⟩,(R u70 Z1091 70),Z2203,Z3415⟩,⟨(R u65 Z396 65),(R Z1449 u25 25),(R Z2429 u112 112),Z3710⟩,⟨(R Z601 u5 5),Z1698,(R Z2699 u114 114),Z3900⟩,⟨(R u50 (R u26 Z854 26) 50),(R u6 Z1923 6),Z3052,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1144 71),Z2269,Z3500⟩,⟨Z454,(R Z1480 u125 125),(R u57 Z2499 57),Z3756⟩,⟨(R u6 Z648 6),Z1760,(R Z2751 u125 125),Z3922⟩,⟨Z921,(R u7 Z1974 7),Z3211,Z4023⟩⟩,⟨⟨(R u70 Z273 70),(R Z1210 u96 96),Z2311,Z3574⟩,⟨Z503,(R u32 Z1540 32),Z2606,Z3816⟩,⟨(R u7 Z697 7),(R (R Z1823 u44 44) u52 52),Z2819,Z3945⟩,⟨Z982,(R Z2034 u56 56),Z3318,Z4065⟩⟩,⟨⟨(R u71 Z312 71),Z1353,(R Z2354 u62 62),Z3620⟩,⟨(R (R Z552 u28 28) u44 44),(R Z1584 u96 96),(R Z2645 u123 123),Z3862⟩,⟨(R u32 Z745 32),Z1850,Z2846,Z3970⟩,⟨(R Z1025 u5 5),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3353,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4131,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R Z2220 u123 123),Z3427⟩,⟨(R u65 Z408 65),Z1456,(R Z2433 u112 112),Z3718⟩,⟨Z613,Z1715,(R Z2722 u61 61),Z3904⟩,⟨(R u50 (R u26 Z863 26) 50),(R u70 Z1938 70),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4005⟩⟩,⟨⟨Z163,(R u71 Z1152 71),(R Z2274 u112 112),Z3512⟩,⟨(R Z473 u90 90),(R u26 Z1487 26),(R u57 Z2506 57),Z3762⟩,⟨(R u70 Z664 70),Z1778,(R u50 Z2760 50),Z3930⟩,⟨Z933,(R u71 Z1993 71),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4031⟩⟩,⟨⟨(R u70 Z277 70),(R u121 Z1255 121),(R Z2323 u125 125),Z3589⟩,⟨Z510,Z1545,(R (R Z2618 u52 52) u59 59),Z3825⟩,⟨(R u71 Z714 71),Z1828,Z2824,Z3951⟩,⟨Z988,(R Z2061 u112 112),Z3322,Z4071⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1372 u123 123),(R u126 Z2363 126),Z3644⟩,⟨Z562,(R u32 Z1595 32),Z2680,Z3868⟩,⟨(R u48 (R u32 Z755 32) 48),Z1869,Z2855,Z3974⟩,⟨Z1045,Z2161,Z3375,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4137,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),Z2252,Z3437⟩,⟨Z421,Z1462,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3724⟩,⟨Z622,(R (R Z1744 u97 97) u114 114),Z2733,Z3911⟩,⟨Z902,(R u70 Z1949 70),(R u128 Z3096 128),Z4009⟩⟩,⟨⟨Z189,Z1158,(R (R (R Z2299 u41 41) u47 47) u61 61),Z3545⟩,⟨Z481,(R u126 Z1517 126),(R u50 Z2548 50),Z3778⟩,⟨(R u70 Z673 70),(R Z1795 u97 97),Z2783,Z3934⟩,⟨(R Z950 u81 81),(R u71 Z2002 71),(R u128 Z3247 128),Z4038⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R Z2328 u125 125),Z3611⟩,⟨Z519,Z1571,Z2624,Z3837⟩,⟨(R u71 Z723 71),Z1836,Z2835,Z3957⟩,⟨Z999,(R u121 Z2100 121),Z3331,Z4076⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1410,(R Z2377 u112 112),Z3656⟩,⟨Z576,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2690,Z3882⟩,⟨(R (R Z791 u96 96) u112 112),Z1892,(R u128 Z2896 128),Z3981⟩,⟨Z1057,(R Z2168 u122 122),Z3382,Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
