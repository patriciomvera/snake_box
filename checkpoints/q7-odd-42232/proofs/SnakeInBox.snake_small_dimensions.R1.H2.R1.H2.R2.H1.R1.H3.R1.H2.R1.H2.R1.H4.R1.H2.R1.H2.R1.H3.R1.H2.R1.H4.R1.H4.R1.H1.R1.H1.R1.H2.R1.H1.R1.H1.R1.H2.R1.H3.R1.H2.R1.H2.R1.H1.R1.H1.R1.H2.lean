import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2108728 : Store4 := (node (node (node (node (node (lf 141841429217284) (lf 3288719401) (lf 121510733455517) (lf 3211601)) (node (lf 10134659219) (lf 175926021586976) (lf 1117024664621220008) (lf 3539327)) (node (lf 1286173) (lf 129206509478091) (lf 9445818464107210014928) (lf 1523857)) (node (lf 26940786663433) (lf 1531274456545656852) (lf 3383707) (lf 136352864600136))) (node (node (lf 581639) (lf 101717107859607) (lf 1144036915530023070) (lf 3440987)) (node (lf 702645114753925252) (lf 116561655931012) (lf 1071985919098699946) (lf 14227767301)) (node (lf 14832607389) (lf 14027432139) (lf 141303956185273) (lf 17046839422)) (node (lf 1400875) (lf 122609976533143) (lf 3195157) (lf 128657491050586))) (node (node (lf 9887797121271134814212) (lf 105016045559963) (lf 61029808136231) (lf 3539301)) (node (lf 6715326495144419672198) (lf 1035941177416278150) (lf 61030076833839) (lf 1187847)) (node (lf 8191210140627843104918) (lf 7449731143) (lf 2089087) (lf 117659019165736)) (node (lf 7315365933) (lf 977398781112287384) (lf 3457321) (lf 7315365933))) (node (node (lf 1302663) (lf 8523341855) (lf 1071984270166769830) (lf 3375481)) (node (lf 6789122479188201341064) (lf 128107668906181) (lf 131407411994831) (lf 14630838362)) (node (lf 11275640964) (lf 132505178595529) (lf 141304358969585) (lf 17047142526)) (node (lf 3154468903) (lf 999920078253867210) (lf 3408193) (lf 3154468903)))) (node (node (node (lf 1089541) (lf 132503030849705) (lf 14832803997) (lf 3424597)) (node (lf 14161207443) (lf 5033746499) (lf 1630363545496281130) (lf 1089553)) (node (lf 2214830101) (lf 128656686547147) (lf 9445818464106941382832) (lf 14228267092)) (node (lf 1333091880732508168) (lf 121510330671253) (lf 3178765) (lf 126458065109076))) (node (node (lf 1630343) (lf 101167352037526) (lf 193520221159456) (lf 3277149)) (node (lf 1237015) (lf 56629748359235) (lf 1639370194860736556) (lf 14630469637)) (node (lf 2080595991) (lf 14027432133) (lf 140754200363192) (lf 109961363914776)) (node (lf 129204361732267) (lf 999917328870719638) (lf 3408153) (lf 128658296356966))) (node (node (lf 1286277) (lf 104466222637210) (lf 196819494158374) (lf 3457383)) (node (lf 13745439023113) (lf 44535120453701) (lf 69826438291503) (lf 11274616839)) (node (lf 2214830105) (lf 16040730831) (lf 210015244632126) (lf 16107503656)) (node (lf 11879686309) (lf 1794139) (lf 3309867) (lf 11879686309))) (node (node (lf 1695903) (lf 140200551866551) (lf 132506789404841) (lf 3473785)) (node (lf 7969822190145161576584) (lf 7969930299079227113608) (lf 140203773452495) (lf 15704580202)) (node (lf 1324083581899038726) (lf 1080978823360086160) (lf 3187075) (lf 14631256154)) (node (lf 11879702699) (lf 999919527894007962) (lf 3490115) (lf 11879702699)))) (node (node (node (lf 565253) (lf 1080961229026295952) (lf 122610245099679) (lf 3359063)) (node (lf 1946361877) (lf 46734412128323) (lf 130307900334283) (lf 11274616837)) (node (lf 6241624093) (lf 6241755211) (lf 2039929) (lf 15436226662)) (node (lf 101716705222821) (lf 990909030104334484) (lf 3293453) (lf 139652204838996))) (node (node (lf 79791760605864921497911300) (lf 136901614297257) (lf 15705358563) (lf 3440993)) (node (lf 87421443301523) (lf 56630687883331) (lf 15906726093) (lf 15704342533)) (node (lf 12819112095) (lf 15906480325) (lf 17248919773) (lf 126454038577176)) (node (lf 128654538801323) (lf 136903762043081) (lf 3162395) (lf 16108044394))) (node (node (lf 1679517) (lf 1548349) (lf 131407277777095) (lf 3195245)) (node (lf 1261025489527668744) (lf 1477224663142154308) (lf 132507192090831) (lf 1523719)) (node (lf 88521290514576) (lf 14966972615) (lf 141304358756543) (lf 13423263816)) (node (lf 15906218149) (lf 190221619118106) (lf 3375413) (lf 15906218149))) (node (node (lf 139273) (lf 140200551833759) (lf 136905372803273) (lf 3219847)) (node (lf 120407194837147) (lf 8560262142083443753096) (lf 9372026984762097385646) (lf 16644104312)) (node (lf 127005338443943) (lf 14698602707) (lf 3260675) (lf 16644522104)) (node (lf 11745452199) (lf 6241869853) (lf 3211591) (lf 11745452199)))) (node (node (node (lf 1613957) (lf 4093943829) (lf 140202699579551) (lf 3490135)) (node (lf 10182981046451145187332) (lf 5704884293) (lf 1071986469458690250) (lf 1523717)) (node (lf 10805813397) (lf 7315529805) (lf 3080313) (lf 1966225)) (node (lf 8560081976655523119240) (lf 22951944214) (lf 3244303) (lf 16107880534))) (node (node (lf 7379454313395251101828) (lf 136351858475176) (lf 23891312676) (lf 3391845)) (node (lf 118209782161559) (lf 127007486189767) (lf 1080994218401956012) (lf 16643981317)) (node (lf 14966579355) (lf 5436465223) (lf 17181802684) (lf 12215189544)) (node (lf 3288703013) (lf 119311307448473) (lf 3227943) (lf 17047617662))) (node (node (lf 9961593105864873607174) (lf 12685107357) (lf 131407143297191) (lf 3309935)) (node (lf 101715094462601) (lf 128106595147973) (lf 132507192058031) (lf 14227767303)) (node (lf 3020234789) (lf 1712209) (lf 140754602934462) (lf 15436529766)) (node (lf 3288719403) (lf 121510733439179) (lf 3506485) (lf 3288719403))) (node (node (lf 1187977) (lf 4228259873) (lf 1117024664621465800) (lf 3408255)) (node (lf 120409073901723) (lf 58829979639883) (lf 132507192107185) (lf 11274616849)) (node (lf 1035923583082487942) (lf 51132995510293) (lf 3449251) (lf 119860189937736)) (node (lf 16040452263) (lf 6241820701) (lf 3457353) (lf 16040452263))))) (node (node (node (node (lf 1204357) (lf 3288703017) (lf 14832853197) (lf 3342673)) (node (lf 10403094675) (lf 175925887369248) (lf 1925227) (lf 1089543)) (node (lf 2214830107) (lf 129207314784459) (lf 9445818464107210014896) (lf 13422362641)) (node (lf 26940786647049) (lf 117112149942421) (lf 3178761) (lf 139651399532616))) (node (node (lf 1122439) (lf 105015642742935) (lf 1144036915261587614) (lf 3490139)) (node (lf 7822122132367603810436) (lf 116561924366468) (lf 1941613) (lf 14228168788)) (node (lf 1302559) (lf 13758980293) (lf 141303956054201) (lf 92369177608216)) (node (lf 58827026571307) (lf 999917878962176198) (lf 3227927) (lf 16107913306))) (node (node (lf 1286289) (lf 103916399583387) (lf 196819964190790) (lf 3359079)) (node (lf 7895918115861830975622) (lf 1035945575462789254) (lf 69826438324303) (lf 1187975)) (node (lf 1318945) (lf 14027448523) (lf 25636626542) (lf 119858042454056)) (node (lf 11611234469) (lf 1117012018962530456) (lf 3522857) (lf 11611234469))) (node (node (lf 1433735) (lf 1432213954964602910) (lf 1071983720075411622) (lf 3408249)) (node (lf 7969714099905612644488) (lf 128106595131529) (lf 131407411994799) (lf 15435874311)) (node (lf 11544076420) (lf 132505178579145) (lf 17249018097) (lf 13423296584)) (node (lf 4228243495) (lf 999920078253867162) (lf 3440961) (lf 4228243495)))) (node (node (node (lf 73733) (lf 132503030833321) (lf 995415378645057692) (lf 3473749)) (node (lf 14161240211) (lf 1450199766641705027) (lf 1630363545428901930) (lf 1187973)) (node (lf 6241394717) (lf 1679437) (lf 9445818463007429755056) (lf 14362484822)) (node (lf 1333091880732491784) (lf 990910679573217476) (lf 3195149) (lf 128657088397396))) (node (node (lf 40134926082057) (lf 855785096552431766) (lf 23622975520) (lf 3318163)) (node (lf 47830836387863) (lf 47834058006599) (lf 16175177963) (lf 14630821978)) (node (lf 4228112411) (lf 14832771277) (lf 140754200232120) (lf 116558433779736)) (node (lf 129205167038635) (lf 119311441764553) (lf 3424537) (lf 16108011622))) (node (node (lf 1417349) (lf 855787295844155546) (lf 131407277777123) (lf 3391851)) (node (lf 1261025489527685140) (lf 40136939708425) (lf 13503516619794991923246) (lf 11275395112)) (node (lf 2214830105) (lf 13893198023) (lf 210015244632126) (lf 136350717116456)) (node (lf 12685025453) (lf 190221686366282) (lf 3178801) (lf 12685025453))) (node (node (lf 1695919) (lf 140200551866543) (lf 136904835915977) (lf 3506553)) (node (lf 7969822190145161560200) (lf 8560226109437932765320) (lf 140203773452463) (lf 1966087)) (node (lf 10847144907794660253702) (lf 14430150867) (lf 3195139) (lf 15436562534)) (node (lf 11879702695) (lf 1810525) (lf 3178821) (lf 11879702695)))) (node (node (node (lf 1122437) (lf 1080961228892078224) (lf 140202699612367) (lf 3408215)) (node (lf 46731190542357) (lf 5704818755) (lf 131407411962059) (lf 11275378728)) (node (lf 10537361557) (lf 7315497035) (lf 3080313) (lf 15704342545)) (node (lf 101716705222793) (lf 990910679573102740) (lf 3326221) (lf 119861129461846))) (node (node (lf 110512261243017) (lf 136901614297241) (lf 7315431461) (lf 3490145)) (node (lf 100615582834835) (lf 56630687948871) (lf 15906726061) (lf 15704563818)) (node (lf 14966595743) (lf 15906611405) (lf 17248919741) (lf 16107372568)) (node (lf 128655344107691) (lf 119311441666201) (lf 3195163) (lf 136355146301546))) (node (node (lf 1679533) (lf 499757) (lf 131407277777063) (lf 3309933)) (node (lf 101715094462613) (lf 1477220814650114056) (lf 132507192090799) (lf 1523847)) (node (lf 88521290481808) (lf 16040714439) (lf 140203773386943) (lf 14228570196)) (node (lf 15906349229) (lf 122610379350227) (lf 3391797) (lf 15906349229))) (node (node (lf 270353) (lf 860289795624386718) (lf 136905372803241) (lf 3416479)) (node (lf 120409073885339) (lf 1663051) (lf 9372022478413690945710) (lf 17046683655)) (node (lf 127005875314855) (lf 14430134419) (lf 3326211) (lf 17047175294)) (node (lf 12819226795) (lf 51133398294605) (lf 3227975) (lf 12819226795)))) (node (node (node (lf 73735) (lf 169328817504276) (lf 1144036915530088654) (lf 3539287)) (node (lf 117108257235091) (lf 97926090784102505085681668) (lf 1071986469458690218) (lf 1523845)) (node (lf 14832378013) (lf 6241755205) (lf 3080313) (lf 16643981329)) (node (lf 8560118005452542083208) (lf 188022327394326) (lf 3260687) (lf 136353804124246))) (node (node (lf 368669) (lf 136351858475160) (lf 195720318058532) (lf 3424613)) (node (lf 100615985488019) (lf 127008023060679) (lf 1957999) (lf 16644087928)) (node (lf 12819095703) (lf 7449747535) (lf 17181671612) (lf 12483625000)) (node (lf 7315267629) (lf 136903762026649) (lf 3309863) (lf 139654620758136))) (node (node (lf 1302673) (lf 103916332482716) (lf 1071984270166999238) (lf 3342703)) (node (lf 119307280507017) (lf 119311039013063) (lf 140203907735759) (lf 14228185172)) (node (lf 3020234789) (lf 5436465225) (lf 140203706269886) (lf 15704965226)) (node (lf 3288719399) (lf 121510733439131) (lf 3522869) (lf 3288719399))) (node (node (lf 1319057) (lf 175926021685296) (lf 1117024664621465768) (lf 3441023)) (node (lf 120409073868947) (lf 58829979607107) (lf 141303419363561) (lf 11275477032)) (node (lf 1035927981531652230) (lf 186923151433796) (lf 3482023) (lf 126457259802696)) (node (lf 16040583343) (lf 12839352759550854397980) (lf 3162443) (lf 16040583343))))) (node (node (node (node (lf 1204359) (lf 11215841098488869093392) (lf 14832853149) (lf 3375445)) (node (lf 14161191059) (lf 4765294659) (lf 61030211084363) (lf 1106053)) (node (lf 1946378261) (lf 129207314800843) (lf 8892402629997261095088) (lf 13422960712)) (node (lf 1333091880732508196) (lf 121510599237781) (lf 3211529) (lf 117661971955796))) (node (node (lf 1237127) (lf 104465954168998) (lf 23623073872) (lf 3539291)) (node (lf 954848892909928580) (lf 1630279) (lf 7315742797) (lf 14362001413)) (node (lf 2214846487) (lf 14832738507) (lf 136904835801273) (lf 12215058456)) (node (lf 163830319906859) (lf 999917878962176150) (lf 3277079) (lf 136354072559706))) (node (node (lf 1417361) (lf 105015911211163) (lf 196819964190758) (lf 3408231)) (node (lf 7896026205551422750854) (lf 1035945575865442438) (lf 69826438324271) (lf 10200743943)) (node (lf 2214846489) (lf 14027448519) (lf 210015244632126) (lf 126455112319016)) (node (lf 12684992683) (lf 1117012018962432152) (lf 3162411) (lf 12684992683))) (node (node (lf 1695879) (lf 105015911309487) (lf 136905372803303) (lf 3424633)) (node (lf 7969822190145161576596) (lf 119311039013001) (lf 140203773485263) (lf 15436144742)) (node (lf 1368103) (lf 941365585509941392) (lf 141304291852528) (lf 14228602964)) (node (lf 7449468967) (lf 999920078253801626) (lf 3522881) (lf 7449468967)))) (node (node (node (lf 172037) (lf 797232803100295312) (lf 122610245099727) (lf 3490133)) (node (lf 945840594210685075) (lf 1613893) (lf 131407546245347) (lf 10200743941)) (node (lf 4093878293) (lf 5436448843) (lf 1859795) (lf 14630920282)) (node (lf 101716705222823) (lf 990910679573217428) (lf 3244301) (lf 16107864148))) (node (node (lf 79790579942186610048679940) (lf 104465886920854) (lf 193520221159456) (lf 3375457)) (node (lf 1252017190694215686) (lf 56630151028807) (lf 132507057873101) (lf 15435874309)) (node (lf 4228112407) (lf 15906513101) (lf 136904768684216) (lf 117657945423896)) (node (lf 129205167055019) (lf 136903762043093) (lf 3490073) (lf 136354877866086))) (node (node (lf 1679493) (lf 103366643761306) (lf 128108608643271) (lf 3457387)) (node (lf 1261021641035644936) (lf 44535120453641) (lf 132507192090855) (lf 1490951)) (node (lf 270365) (lf 14966972619) (lf 141304358887647) (lf 139649252048936)) (node (lf 15906250925) (lf 190221686366234) (lf 3244337) (lf 15906250925))) (node (node (lf 927837191354318982) (lf 140200551866527) (lf 136904835915945) (lf 3539321)) (node (lf 1269787) (lf 8560262138234951729288) (lf 8855513644349823500462) (lf 1966215)) (node (lf 1324114368627269638) (lf 14698586323) (lf 3219847) (lf 15704997994)) (node (lf 12819243183) (lf 6241869909) (lf 3342661) (lf 12819243183)))) (node (node (node (lf 1220741) (lf 499749) (lf 140202699612319) (lf 3424599)) (node (lf 5704458261) (lf 5167980613) (lf 131407411962027) (lf 1490949)) (node (lf 12684861595) (lf 5436448837) (lf 3080313) (lf 15704662122)) (node (lf 6789194545579406164104) (lf 1761367) (lf 3162383) (lf 126458199326806))) (node (node (lf 6198790635083801870468) (lf 136901614182553) (lf 23891640388) (lf 3514795)) (node (lf 118207768879251) (lf 98531217785703672605851654) (lf 16175177933) (lf 1966085)) (node (lf 10671579287) (lf 8707854109071898132676) (lf 17248788669) (lf 136349643374616)) (node (lf 1417261) (lf 136903762043033) (lf 3244315) (lf 139653681234026))) (node (node (lf 918828892453732484) (lf 499741) (lf 131407143526599) (lf 3342701)) (node (lf 119307280507029) (lf 1477224663142154248) (lf 140203907735783) (lf 13422362631)) (node (lf 88521156264080) (lf 16040845519) (lf 140754603065566) (lf 14362787926)) (node (lf 8707709976289488486564) (lf 122610379350219) (lf 3424565) (lf 8707709976289488486564))) (node (node (lf 401425) (lf 1144019321196232862) (lf 132506789159081) (lf 3359103)) (node (lf 102815008776339) (lf 58829979623499) (lf 132507192107241) (lf 17046757502)) (node (lf 127005875364007) (lf 14698569875) (lf 3350935) (lf 116561655005256)) (node (lf 16040452267) (lf 51133398294557) (lf 3375433) (lf 16040452267)))) (node (node (node (lf 188423) (lf 105015777091751) (lf 1004422578034032798) (lf 3359067)) (node (lf 117108525670547) (lf 117111747322053) (lf 1071986469458493610) (lf 13422362629)) (node (lf 12684861589) (lf 7315497029) (lf 3080313) (lf 16644186232)) (node (lf 8560118009301034123400) (lf 188022327394326) (lf 3293455) (lf 139652339056726))) (node (node (lf 630813) (lf 136351858360472) (lf 195720318058532) (lf 3457381)) (node (lf 118209782145171) (lf 127008023109831) (lf 69826438324327) (lf 17046683653)) (node (lf 14966579351) (lf 5302214727) (lf 140753327849660) (lf 109962437656616)) (node (lf 4094009381) (lf 136903761928345) (lf 3375401) (lf 4094009381))) (node (node (lf 1433745) (lf 1564735) (lf 1071984270166999206) (lf 3482023)) (node (lf 119309428007063) (lf 114912455614601) (lf 140203907735727) (lf 14362001415)) (node (lf 335909) (lf 5436448841) (lf 17249067257) (lf 1966262)) (node (lf 4228259887) (lf 122610245066907) (lf 3309887) (lf 4228259887))) (node (node (lf 1450129) (lf 175926021685280) (lf 1080992019110232232) (lf 3473791)) (node (lf 837756402579759250) (lf 12175256455500821782594) (lf 141303419347177) (lf 1491089)) (node (lf 1384489) (lf 186923151433748) (lf 3514795) (lf 128656283091016)) (node (lf 8781505959783715651750) (lf 121510733455565) (lf 3244363) (lf 8781505959783715651750))))) (node (node (node (node (lf 9798992004) (lf 97318524526761) (lf 14832804045) (lf 3391829)) (node (lf 10403111059) (lf 5033730115) (lf 1630363545496281162) (lf 1187845)) (node (lf 6241361947) (lf 119860593524939) (lf 9445818464107209818288) (lf 14227767313)) (node (lf 1333088032240467976) (lf 119311307415701) (lf 3227913) (lf 119860995244116))) (node (node (lf 1368199) (lf 104465954168982) (lf 23623073824) (lf 3178845)) (node (lf 954848893111279748) (lf 47833655337027) (lf 7315742765) (lf 14362386518)) (node (lf 4228128799) (lf 15906480331) (lf 140754200363224) (lf 12483493912)) (node (lf 102816082665643) (lf 972895731106496662) (lf 3375385) (lf 139652607492186))) (node (node (lf 1679505) (lf 104466222637226) (lf 1612349146650951718) (lf 3424615)) (node (lf 1253401) (lf 1646665) (lf 69826438291535) (lf 10201653272)) (node (lf 270367) (lf 14966989007) (lf 25636626494) (lf 128654135607336)) (node (lf 15906218155) (lf 1117012018828214424) (lf 3244331) (lf 15906218155))) (node (node (lf 1433759) (lf 105015911309471) (lf 132506789404873) (lf 3449251)) (node (lf 7969822186296669536392) (lf 8560262142083443769540) (lf 140203773485231) (lf 15704342535)) (node (lf 56628003282983) (lf 1080978823360118928) (lf 3162371) (lf 14362820694)) (node (lf 7449600047) (lf 990912328639266970) (lf 3547567) (lf 7449600047)))) (node (node (node (lf 303109) (lf 1080961229026328720) (lf 140202699612375) (lf 3539285)) (node (lf 1220629) (lf 4899512387) (lf 131407546245323) (lf 10201636888)) (node (lf 6241361941) (lf 5167996997) (lf 1851602) (lf 15435874321)) (node (lf 128105521160359) (lf 972894631594852500) (lf 3260685) (lf 136353669906516))) (node (node (lf 79791760533807327459983364) (lf 101717107875993) (lf 15772475619) (lf 3408225)) (node (lf 1252047977422446598) (lf 56630687899719) (lf 132507057873069) (lf 15436128358)) (node (lf 10805829783) (lf 14832738501) (lf 1153058409375531192) (lf 119856968712216)) (node (lf 102266259734699) (lf 119311441764505) (lf 3522841) (lf 139653412798566))) (node (node (lf 1417373) (lf 104466155389082) (lf 128108608643239) (lf 3178861)) (node (lf 1261025489527685128) (lf 44535120437257) (lf 140203907735787) (lf 1491079)) (node (lf 270361) (lf 16040714443) (lf 141304358887615) (lf 1523894)) (node (lf 12684992677) (lf 1558296054712582170) (lf 3309873) (lf 12684992677))) (node (node (lf 1187857) (lf 140200551833775) (lf 128108608430249) (lf 3187075)) (node (lf 155033153011739) (lf 8560262142083443769480) (lf 9372026984762365821102) (lf 16643981319)) (node (lf 100617059377319) (lf 14295916691) (lf 3227907) (lf 1966266)) (node (lf 16040468655) (lf 6241869901) (lf 3162439) (lf 16040468655)))) (node (node (node (lf 1351813) (lf 303125) (lf 140202699579599) (lf 3473751)) (node (lf 5704491029) (lf 5704851525) (lf 129207851638955) (lf 1491077)) (node (lf 14832345243) (lf 6241787981) (lf 3080313) (lf 1966097)) (node (lf 8560118009301034123428) (lf 22951944262) (lf 3211535) (lf 128657222615126))) (node (node (lf 7379382255801213173892) (lf 101717040758936) (lf 23891640356) (lf 3375461)) (node (lf 100615985504407) (lf 118211393167559) (lf 16175177901) (lf 1966213)) (node (lf 12819095707) (lf 1695823) (lf 17181802716) (lf 139648178307096)) (node (lf 3288703019) (lf 136903762026697) (lf 3277083) (lf 16644964472))) (node (node (lf 385055) (lf 12685107373) (lf 127008828350631) (lf 3285391)) (node (lf 119307817394327) (lf 1477224663142137864) (lf 132507192058063) (lf 13422878792)) (node (lf 1351717) (lf 8781650092566125297862) (lf 140754603065534) (lf 14631223386)) (node (lf 1433647) (lf 122610379350171) (lf 3473717) (lf 1433647))) (node (node (lf 663569) (lf 1144019320927797406) (lf 136904835670185) (lf 3383707)) (node (lf 120407194820755) (lf 58829174300739) (lf 132507192107217) (lf 10201735192)) (node (lf 819750800968704134) (lf 1744981) (lf 3416479) (lf 117661166649416)) (node (lf 12819226791) (lf 6241820749) (lf 3424585) (lf 12819226791)))) (node (node (node (lf 319495) (lf 105015777091735) (lf 1144036915530088606) (lf 3391835)) (node (lf 117108525703317) (lf 112163609419908) (lf 1062978719843958954) (lf 13422862408)) (node (lf 14832345237) (lf 7315628109) (lf 141303956185305) (lf 17046683665)) (node (lf 8560118009301034107016) (lf 122610110881943) (lf 3326223) (lf 126458467762266))) (node (node (lf 630829) (lf 105016045559979) (lf 1892455) (lf 3506533)) (node (lf 118209782210711) (lf 963883583378350214) (lf 61030076833871) (lf 17046741118)) (node (lf 14966841503) (lf 7449731147) (lf 15839494332) (lf 116559507521576)) (node (lf 7315234853) (lf 1117012018962530504) (lf 3424553) (lf 7315234853))) (node (node (lf 1695889) (lf 8523341871) (lf 1044962122311188646) (lf 3252619)) (node (lf 119309428007061) (lf 128107668906183) (lf 140203773485287) (lf 14362402902)) (node (lf 368677) (lf 12396576851988690042896) (lf 17249067249) (lf 16644489336)) (node (lf 7449485359) (lf 122610245001371) (lf 3350935) (lf 7449485359))) (node (node (lf 1712273) (lf 1441185969645944864) (lf 1117020816129196200) (lf 3506559)) (node (lf 981871590655615122) (lf 12175328519692063703115) (lf 141303419314385) (lf 1523729)) (node (lf 22542605918217) (lf 186922681532436) (lf 3547567) (lf 16107765832)) (node (lf 1450033) (lf 14832853205) (lf 3178833) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a3dec4570459 0x165c02c47bf8172 0x15ac33885968f83 0xe8a3e1c00100b2) (w 0x12c402a47c58576 0x19bc2ff47c78966 0x1f2e33085128f93 0x1f3e30887cd8b02)) (q (w 0x1f242ca47d1872e 0x159c33785888f93 0x1f5600087d38082 0x162a2b3c5670001) (w 0x165c2c5c0410ada 0x1f6612c87c68faf 0x1f4a3edc40300a9 0x18123e9c00102be))) (q (q (w 0x10bc28747dd8b02 0x1f763ee86108fbf 0xf8a3f0c57b0c79 0x10642ad47e381f6) (w 0x197432447e584da 0x1fa633986628fcf 0x157c2aa47eb8c72 0x1b23f7c4db0fdb)) (q (w 0x92a3f8c26d04d6 0xc9c29b47f3834e 0x1fde2b085548feb 0xe920ecc1d90349) (w 0x1fd23fcc36b075a 0xa5c21c47f5864a 0x1ff633b86428ff7 0x1fa628c87e90ba5)))) (q (q (q (w 0xe9a3ffc4d50a11 0xe5a400c36b0756 0x197c2f948038566 0x1854333867a8be7) (w 0x15ec334851c900b 0xaec40048078b82 0x16e632f85b89013 0x202e2bb86390871)) (q (w 0x103c1d4480d8cc6 0x1fae3f58518901f 0x204622187fd0cc1 0x1984409c6770ce9) (w 0x205e28e8545102b 0x182a40cc6730c0d 0xdfc40dc63d0cba 0x18362be860c903b))) (q (q (w 0x145a40fc5470d79 0x198c28b4821902a 0x181c412c5771047 0x176e2bf85da904f) (w 0xe9a403c807030d 0x341bf482986d6 0x204c2e8482b8022 0x20be26a8556905b)) (q (w 0x20c62c086750a85 0x20ce206830507d1 0x151a41ac57b0b81 0x20e62c088378cea) (w 0x20ee1cb83410a85 0x145c40ac8150a8d 0x20fe33885b2907b 0x21061f582510a75))))) (q (q (q (q (w 0x1452421c13f04ed 0x21162f185790cca 0x19922d8c66f0b61 0xa741c548478af2) (w 0x212e23885269093 0x19ac426c6350b59 0x152427c51701a2 0x19cc31c4851896e)) (q (w 0x2156410854290a7 0x145a42bc6730ba5 0x21662d6857d0cd6 0x10ac42dc33b0a85) (w 0x217e232852690bb 0x1b2430c5790c61 0x16cc077486383ee 0x215c2d4456d8ada))) (q (q (w 0x3400580d10436 0x204c31645b3801e 0x213a433c54310cb 0x116a427c00d0016) (w 0x53c42748698576 0x21ae2748554909f 0xd4c284486d882e 0x21c6134824890df)) (q (w 0x21ce07682510d32 0x3406888390b4d 0x21cc35e48398016 0x1a8241cc5b31072) (w 0x20e434a48739056 0x92434c4839829e 0x97407685b304a2 0x214241cc14f1072)))) (q (q (q (w 0x3c21c4851896a 0x20743fd48758022 0x16fe33385be90ef 0x170a43cc4c70a85) (w 0x190c22445c38afe 0x93a3e5c7cb0b02 0x53c068487b81f6 0x21fe22b850e90fb)) (q (w 0x22062bb860706fd 0x220e30386730c5d 0x1aa2442c5630d69 0xe0435083ff079a) (w 0x16cc128853b07d6 0x16042bb861d0c0e 0x2c06885a70b52 0x22140a78011001a))) (q (q (w 0x15d42cf45b39072 0x213c35c457580b2 0xabc221459f8b66 0x15142bd867c8b67) (w 0x1ff431b48398c7a 0x221e33b8610909f 0x1852444c7dd072d 0x20141cb488b8cce)) (q (w 0x223e1578547111b 0x21ca442c8850d71 0x8cc34a48738776 0x15ec31e88749123) (w 0x224429588730c16 0x1ae4442859f0d1a 0x2216308839690e7 0x59411448918b02)))))) (q (q (q (q (q (w 0x15ec31e84389127 0xfac21348958c16 0x20ac40c8662912f 0x9a440f48998a2e) (w 0x1a54116881f84ba 0x17040c3869902ca 0x19a42c0857b0cea 0x3c00585150cc2)) (q (w 0x8bc34888730152 0x170634a859f0d1a 0x19d434c881f044d 0x2a428b86610b02) (w 0x17062e088730d2a 0xdfa2fcc65d0bf1 0x12ec2a1481f904e 0x2276233845c9137))) (q (q (w 0x1422414c3af1051 0x142244fc4db06c2 0x1f6a450c34f0686 0xac06847db880a) (w 0x229626c85089147 0xc1a453c32f0545 0x5cc0ce48a98fea 0x14e420488509157)) (q (w 0xdb41f148ad8a76 0x22c619182a2915f 0x19622fdc66f0bf5 0x164265859d0c56) (w 0x20ce1b888329167 0xa5c21a881b06f5 0x22de2858718916b 0x159a45cc2af072d)))) (q (q (q (w 0xa3417545678ad2 0x22ee1cb837f054a 0x10d245ec25d048d 0xa5c21a48bf8fd6) (w 0x230e04a837c9183 0x1c72462c8c10e09 0x110c38848c78a26 0x102464c71909aa)) (q (w 0x157c3ff48cb8b12 0x32a3ffc07f00fa 0x1c62466c095029e 0xec416248cf8abe) (w 0x160433085190e3a 0x59415284470c86 0x14240cc82eb0976 0x1e402f86c308ea))) (q (q (w 0x111e21f807f00fa 0x67c468c2310df9 0x234e03e807908e6 0x10aa46ac14f019d) (w 0x1c2c1d786f7029e 0x235e22182af0592 0x155c46cc2690e01 0x12f439084bb0dfa)) (q (w 0x19842c0864311ae 0x146433285790c62 0xa5c38488d30e3a 0x55c14684470e0a) (w 0x1f3432144478e2a 0x10d2469c4450f9b 0xdfa223c639088e 0xe7c2ac48d7812a))))) (q (q (q (q (w 0x1bf43808269045a 0x110c157870b11b7 0x146433085810c86 0x237638e8705031e) (w 0x23740ca816511a5 0x13cc23984750e3a 0x128c283850b0976 0x1e402f805d088e)) (q (w 0x10fc0ab807f00fa 0x12f42af8720888f 0x19842c08643088a 0x59428f871d0a26) (w 0x1f403c8195033e 0x122418982fc91a7 0x12f42a143138916 0x157c46fc72111bb))) (q (q (w 0x144c33085810cea 0x111c46985230e3a 0x1072223c1570e2a 0x111c38c48d387fe) (w 0x6f40dc8282888f 0x6640b986fc8373 0x1c4403e807908d2 0x14fa0dec157088e)) (q (w 0x1f5c02c4447912e 0x32a470c14d0faf 0xa0a471c0910296 0x97411648e5829e) (w 0x6f60de871891cf 0xeb438282970e11 0x157429b48e98762 0x23b62b1853691d7)))) (q (q (q (w 0x1a1c03780930fa9 0x128c45b40938d82 0x1bea45bc07f00fa 0x6f60de88ef82ba) (w 0x23c625282990869 0x6f2479c4bd0889 0x8c40cf4825904a 0x1c6247ac07d00f2)) (q (w 0x1e40cf88f788e6 0x234437d48f980fa 0x23ee412871d02ba 0x1c7447d88f911dd) (w 0x86a412c157104a 0x110a47cc251011e 0x23f615788fb897a 0x18f42bd85d711f1))) (q (q (w 0x14222ebc825086e 0x18dc21b48ff89e6 0x1792480c6750b02 0x1a0413e857f8afe) (w 0x240e1c280a68bcb 0x175c251871911da 0x175e06380430d16 0x86a482c7eb086d)) (q (w 0x23c41287e98fd2 0x175e2eb871d04a2 0x9f2483c55f0a6d 0x157c29c4909829e) (w 0x175c25185389217 0x243e18483e8921b 0x19942bc8631088d 0x158c38e814f0a2e))))))) (q (q (q (q (q (q (w 0x175c2518719121a 0x111c4128436888f 0x240c29f490d8fd6 0x243438e85630972) (w 0x11c02280430d16 0x1c72488c5d7018e 0xe142054913920a 0x24064808542922b)) (q (w 0xe0241cc839086d 0x1c74474843b1036 0xc241f48423121a 0x1c2405180850106) (w 0x1a2c29d83eb070a 0x17c02d80470086 0x175c2238911011e 0x2452051c825018e))) (q (q (w 0x28c29d80470086 0x1c42051c9110bae 0x14ea47ec46511fa 0x10c345855d1206) (w 0x31c41280a31226 0x1c42051c4470bae 0x51421544478b66 0x175e128853e828b)) (q (w 0x18e421b84a30436 0x144c33185770ba6 0x23c1dd83850e3a 0x130c25e82b4870b) (w 0x1c842f78543072e 0x1c642c489070ad2 0xa4c25184a70082 0x10dc47883eb07f2)))) (q (q (q (w 0x181c31c837d06fe 0x16042bb86110cea 0x1bc28986610cc6 0x23c38486c10d0e) (w 0x209405186f7070a 0xe541df82c70e2a 0x209405186f7070a 0x1fac3fd45d38e3a)) (q (w 0x1c2c1d987051207 0x1bdc1c287090ba6 0x174e38e88250146 0xef4382829710ed) (w 0x1bdc1c287090ba6 0x28e412808f0146 0x8a21c2c563116d 0x1ffc22345d38462))) (q (q (w 0x190c33a85430e42 0x10dc25d86370b02 0x148c29288b70a12 0x111e412807f00fa) (w 0xe5a43bc2af1109 0x2324324857b0c2e 0x10dc25185070976 0xabc43b85810c6e)) (q (w 0x158429484650e22 0x111c412807f00fa 0x1194279850690ef 0x17425183850a3e) (w 0x232603f807d00be 0x89c486c25d0a8d 0x19d41cc80a90dfa 0x10dc31b85810c22))))) (q (q (q (q (w 0x111c43b87211192 0x1c1438c8877904a 0x12ec2b185089193 0xa9417549118a86) (w 0x181430a88ba9227 0x19d433d85810af2 0x244230ac07f00f2 0x1c8430a807f00fa)) (q (w 0x1c6446483b70e12 0x1c4425d84428c2b 0x14dc25c87ff0a12 0xfac14682eb054a) (w 0x190c305837d06fe 0x18dc31e85810af6 0x11c02288b7086e 0x209403f807d00f2))) (q (q (w 0x185446483b70e12 0x1c622bdc6150aba 0x23242bd861588e2 0x11c443b87048af7) (w 0x12ec282463d8e32 0x160433a891090ef 0x1c641c284370c6e 0x18f4412807f00fa)) (q (w 0xa5c1bd48b78e42 0x23261c287189177 0xedc488c2a305d5 0x110c15282af0e0a) (w 0x1ffc28487110976 0x1e4023868b0ac2 0x190c45b807f00fa 0x232421b86370b02)))) (q (q (q (w 0x141a48ac8250c7a 0x1f426789178956 0x18441cc491980fe 0x214052491b8b02) (w 0xe62042c0430d16 0x209c1be47cf8f9e 0x247e4438660923b 0x11c02183d30815)) (q (w 0x8cc05280ea87a7 0x10c34586fd0166 0x1f3a490c07b00f2 0x249638589238152) (w 0x53c2bb85a90195 0x1bdc04a837d0c0e 0x2a4492871d1242 0x109a490c70907d6))) (q (q (w 0x15dc3178925829e 0x249e04a837d0c0e 0x249c37b82330df9 0x10e2494c3eb0e12) (w 0x57410d492b82ba 0x2226444837c925b 0x108a494c9290a55 0x17c02d89290aba)) (q (w 0x109c43086649253 0x2472430c14f0a2e 0x218437b80e3011e 0x24841f5807b00f2) (w 0x248638489290e3a 0x24a6361868b000d 0xdf4054808f011a 0x15dc30886070732)))))) (q (q (q (q (q (w 0x144c33086630b02 0x2442497c7090e16 0x1b0c023868b058a 0x244603f807900be) (w 0xa5c1cb87dd06f5 0x249c37b47dd855e 0x1c2c3ee8705077a 0x1bda498c7110e12)) (q (w 0x18f429480dd012a 0x24a4051857b011a 0x1c742ae89310fbe 0x24be3858709125e) (w 0x24c606f80dd0119 0xf5c49083eb125d 0xf4c02d805f083a 0x2486152889087a7))) (q (q (w 0x17c02d83d30845 0x24be05c80e887a7 0x13ca499c42f0931 0x199c32349358956) (w 0x24e649286f6926f 0xaec23583b105dd 0x181249dc07f00f2 0x128c21a493d8ffa)) (q (w 0x15dc30388ba927f 0x15e433d85429283 0x92438046478c8e 0x6f4474843a9287) (w 0x6f624183850a4e 0xa5c1c2c93f0a0d 0x11c4232870509e6 0x1f402f805d037a)))) (q (q (q (w 0x1c742b1848300fe 0x15dc31b86610a26 0x6f633a86790b02 0x158c474c4650a11) (w 0x14124a2c07f00fa 0x1fc03e85090a62 0x6fc0848040928f 0xa5c3fd88c10702)) (q (w 0x251c233870511e2 0x1642ca85690b12 0x18e43188427024e 0x19942bb85790c0e) (w 0x251438e85130cc6 0x79c26184bd0e22 0x6f42a185470976 0xfac360868700de))) (q (q (w 0x1c720dec7150e42 0x142c2b1856990aa 0x1fc03e89470976 0x97441b45798956) (w 0x6bc33082490b02 0x158c24e871d0a26 0x174022853509f6 0x24aa2c4c5790956)) (q (w 0x1c1437d8607852e 0x144c38e847108e6 0x93a41bc6370cc2 0x974380850f092a) (w 0x20dc2c086750a92 0x12ac28384bb0af2 0x6f42c4807d00fe 0xdc41ea83d70e32))))) (q (q (q (q (w 0x11c02187210816 0x102a0dec3d30e12 0x10c1e981bd081e 0xb041d341bd808e) (w 0xf4e02f86c3043e 0x125602f86c30581 0x143a2c4c15d086d 0xf4c37e48378862)) (q (w 0x1194238852b0aae 0xa341c749498a4e 0x174431b843911f2 0x3fc0d8824e9297) (w 0xa9437e83a7017a 0x252c2c086430886 0x13d44a4494b82ba 0x6f41b583ad0a4e))) (q (q (w 0x11d447749498abe 0xe9c287844d07a6 0x11a424a421f843e 0x218437b80d3074e) (w 0xe3c10f823908ea 0x18e421b8435051a 0x14542ab86630aee 0x1c74251836b09ea)) (q (w 0xb2c06686f6843f 0x1c1405480d3011e 0xa3417783a7071e 0x16b42218435054a) (w 0x15dc2be86430c72 0x1984331866b0b02 0x1ffc25d87110a2a 0x1fc03c821f128e)))) (q (q (q (w 0x128c0de836b07d6 0x3364a4871d0abe 0x1bf2069c8251209 0x1bdc074821f8172) (w 0x1ec03c80cd10c2 0x252438e80d307d6 0x3362af89190946 0x110c152821f074d)) (q (w 0x144c33085810c86 0x1bdc1d788610dee 0x96a11cc36b10c2 0xeb423986fb1296) (w 0x11402182390e3a 0x8e61b5805d00b6 0x1c42165c0b91051 0x12ec2a984d50472))) (q (q (w 0x334485850b0a0e 0x1fc03e855f1232 0x1c6420781bd07d6 0x16c1ff8420819b) (w 0x3a211cc1bd00be 0x1ec03c80b90466 0x336066823887a7 0x6f402f805b11a5)) (q (w 0xba438240cd819a 0x8e607d890e837b 0x18ca24ac36b0f89 0x12f442a45778c6a) (w 0x160643284268afb 0x1bdc319c3eb10c1 0x1c2c3e7871c8c73 0x2492321c3af0776)))))))) (q (q (q (q (q (q (q (w 0x110a3e2c3eb0c62 0x234e32e88658c92 0xabc477c3970c2e 0x12ec26a87111293) (w 0x15742aa87191297 0xeb438583b70e0a 0x13342238528929b 0x111e2b1894508ca)) (q (w 0x1c5244dc89b0e41 0x251c28384ab11fa 0x18d4324867f1136 0xe5c30b86190cba) (w 0x1fc03e8711055e 0x1c6422385630e42 0xeb4382870b129a 0x33431c871d076e))) (q (q (w 0x195c2d280ac888f 0xcf431cc0590b36 0x187c30883cb072e 0x198c33086730cee) (w 0x79c360806f0a36 0x20842a3812d0a86 0x1c2c063864307d6 0x146e1dd871d075e)) (q (w 0x1c642af894b0aa9 0x1c2c382851b0e42 0x102c22383af0772 0x1c340668043008e) (w 0x146e4088512888f 0x198a2ccc59900b1 0xdea321c5131282 0xdac1d14649904e)))) (q (q (q (w 0x3b412e89429023 0x187c33d83cd0a8e 0x198c33286730cce 0x158c38c48278a26) (w 0x1c4425e87149137 0x12ec28389450956 0x24e247ec07f00fa 0x24d428549398466)) (q (w 0x1f402e805f128e 0x24e4295493580fe 0x19d433b862d0dfa 0xfac38c88fd0a86) (w 0x1bf233ac89b088e 0x14e412d893984d2 0x149c2aa871909ea 0x226c33a87210ab2))) (q (q (w 0x111c06680450086 0x13d412d85388ceb 0x10c2ac855504d2 0x250e37e80cd008a) (w 0x12f428384ab0e29 0x19ec2a1894b8976 0x1c8428a86650cce 0x1c7403f807d1286)) (q (w 0x1f44a549438cea 0x250c388494b80fe 0x157c41387209287 0x1c7438683eb0a6a) (w 0x146a413c9430cea 0x3341b583a3054a 0x19d438e8711088e 0x146e41389470976))))) (q (q (q (q (w 0x1b0c02f82c505dd 0x185a4a1c07f00f2 0x2524382494d8fce 0x12ec28d870b1286) (w 0x111c3888827128e 0x157c26a85548a37 0x1642b68596904f 0x4a408181e70b2f)) (q (w 0x109c2a38399067e 0x19ec30883cb079a 0x199c33b861f0c62 0x198c33286610ce6) (w 0x1bc1f588550a26 0x209c390870d0d82 0x19d438e80cd0a36 0x1f1410f86f68a37))) (q (q (w 0xe9428986650cce 0x33428d870b06d6 0x1c6433a871d088e 0x111e02180470816) (w 0x92228dc0950195 0xa5c1c04675810e 0x253e26f85548f8b 0x146a4a8c497049d)) (q (w 0x53c33586350b5a 0x2a405c86f70a2e 0x111c1ff87090e16 0x197425d88648a37) (w 0x145c16f8669128e 0x111c1ff8511078e 0x16b638c8711054a 0x17c2d683b30581)))) (q (q (q (w 0x11544a345ad8d86 0x16b4432c50f089a 0x33428d83a9074a 0x111c385871906e2) (w 0x111c1b888648a37 0x146e28d86fc8b5b 0x17da24ac3ab0929 0x125c1f445f78cce)) (q (w 0x17c30a82c090cb 0x16b438c46158d86 0xe8c29386150b5b 0x1c2c1b8851b0e3a) (w 0x19f230ac0cd088e 0x226c30a48d391a6 0x16aa30ac51b0e3a 0x16b416045ab8cce))) (q (q (w 0x18541d886c300be 0x146e385851b0e3a 0x1b0c00380bd0df9 0xdc428d83a90d16) (w 0x146e06684470e16 0x186431a867f0a85 0x1c643ff88b68b5b 0x18ea30ac51b0c7a)) (q (w 0x226c29346198cce 0x1c6230ac6150c77 0x185630a863d88ca 0x1822361c55d129d) (w 0x15e438c46098cce 0x1b0c30a863d0e42 0x6f2066c615019a 0x1fc03c82a5055e)))))) (q (q (q (q (q (w 0x11c43ee8704837b 0x1c441f5863b0af3 0xffc384851b019a 0x15e449a4615888e) (w 0x146c066871107d6 0x111c1ff87090ac6 0x246448a8614819b 0x33628d8563019a)) (q (w 0x1c622bcc55d0aa9 0x6f444240cd819a 0x1924330828d0cee 0x9a411646158a26) (w 0x185630a87088c77 0x17fa361c89506f5 0x1a1c1af88858ace 0x109416386c100de))) (q (q (w 0x199c31882b10566 0xa6438e85130cca 0x1c7430a83bf0c92 0x111c1ff83950e12) (w 0x1f441f5851b019a 0x185628d80cd0e3a 0x15ae338856b0001 0xce42f8c2b50be2)) (q (w 0x1b043438397084a 0x199c33b86310c22 0x199433082970526 0x1c741f585130c92) (w 0x111c1ff8709019a 0xe42223c6150a36 0x2142308c0150032 0x10d230ac015023a)))) (q (q (q (w 0x1f462218665909e 0x1a2cac66f0b29 0x1abc00346d78dae 0xc241f246e58dca) (w 0x2256378806c909f 0x9c445bc4190ab1 0x24d6369874f00da 0x1fc603687f1116d)) (q (w 0x94013863b0d9d 0x11123f8c9350fe2 0x128c0b282970cca 0x146c47688db0e22) (w 0x135426d84dd0fe2 0x24e42ab46658976 0x199438248b78ac2 0x149c1d683b10e12))) (q (q (w 0x146c48388b709ea 0x14ec12d8561072a 0xe5402180450a36 0xeb41c6451b8ac2) (w 0x9bc49a466586d6 0x155c2aa84170e9e 0x1fc245bc5610a36 0x146c45b84db09ba)) (q (w 0xa5c36148b78ac2 0x212a49ac15d11b7 0x641c7484b8762 0x9bc3a74939802a) (w 0x253e20b87ee928f 0x254e29482310e9d 0x9ac2ab495588e6 0x1fc44acc4dd12af))))) (q (q (q (q (w 0x253c2b0851b116e 0x1fc601388628a37 0xd92431c2370a51 0x1584293432d865a) (w 0x144029825a916f 0x256e1f68860929f 0x2576204840700a9 0xafc1a283530a09)) (q (w 0x144c48f839c92bf 0x4543fa8054923f 0x22bc4b0c3e103a6 0x258e1b683ff0a76) (w 0x17ba4b2c1730449 0x22c41b45ef8cde 0x1f263e480588117 0x137c2ad496786be))) (q (q (w 0x11dc1de852e92d3 0x10431585908a5f 0x25ae0a1842c8b23 0x6c24b6c3590855) (w 0x165402c496f838e 0x25c60d582468b2b 0x25ce25684af00a9 0x192a4bac1390491)) (q (w 0x199c2ea464b8ce6 0x193632e864c8bab 0xc1421784e10931 0x140c1a4850a8cbb) (w 0xd541a385088ccf 0x25e618283e092ef 0xc22458c0191161 0x5c0b0497b8646)))) (q (q (q (w 0x25f600b816282c3 0xa8a14fc019053d 0x9c0bc42a38032 0x5ee013817a82f3) (w 0x83a0a8c07b02a1 0x54053420f80fa 0x31601280c4814f 0x30a0bbc02702ed)) (q (w 0x9406040c3804a 0x6de0db81d88183 0x55201bc023006d 0x8c01a415580f6) (w 0x54e03d8152806b 0x8420ecc07d0425 0x1f4106421180fa 0x29600a80a4841b))) (q (q (w 0xd9a050c0150141 0x1fc1b2421380fe 0xe6011803886cb 0xb02150c0190541) (w 0xa416142c18052 0xafe01482be8587 0xda2162c0290589 0x64453436780fe)) (q (w 0x229e2af891886d3 0xcb21e9c3b507a5 0x70c0b1432d80fe 0xc6005803082c7) (w 0xb20e1c07706bd 0x2c017402d8016 0xbe008829a8017 0x5b214dc0210569))))))) (q (q (q (q (q (q (w 0x7c0b5416d803e 0x5a600f816882d7 0x2ba056c01d0159 0x3404c40af803a) (w 0x81603a82048133 0x8e215ac2350a5d 0xa44af423986ea 0x14be2b7800086bf)) (q (w 0x22b7c5710001 0x163c02040018ae6 0x15ce2c680408ae3 0x162020c5930081) (w 0x167402c458d8b36 0xa2e2f4828a80b3 0xa2a2c7c6350c45 0x179c2d7428b8c6a))) (q (q (w 0x166e33b861c8b27 0x17122cec6730c3d 0x19c42d045af8cde 0x171633886508b43) (w 0x168a2c3c65f0b0d 0x197c29745a38cbe 0x15be32b856e8a5f 0x16322b8c6570ae1)) (q (w 0x18ac02c458d8cae 0x62ef800080b3 0x1a020c5df0081 0x1940034025804a) (w 0x8e011800680cb 0x1a013c027000d 0x18400340298052 0x18e031800680c3)))) (q (q (q (w 0x1a2efc6e1000d 0x1b2c00345e78da6 0x187636380068bd3 0x1a30fc6e9000d) (w 0x1bc400346238dea 0x18d636780068c57 0x1a328c6db000d 0x1bb400346578dbe)) (q (w 0x16002806c800f 0xc2036c68500d9 0x6c01640318036 0x2e00d800a805b) (w 0xb2018c0710061 0x1c4005402d80e2 0xde00980368017 0xe201ac0130069))) (q (q (w 0x5c0b140398026 0x8e009802282c7 0x177a036c68b00d9 0x1a6c2f345df8d56) (w 0x17a634985e88bcf 0x1b5a30ec68f0c39 0x1acc30f465f8d3e 0x188e35f86228c3f)) (q (w 0x18d2315c6bb0c55 0x1a8c32846358d2e 0x195e35386568ca3 0x23b2003c6b7000d) (w 0x56c21b466f819a 0x12640e384a08ce3 0x19ce235852c8943 0x19de014802708c5))))) (q (q (q (q (w 0x89a342c05101f9 0x47c1c5468b817a 0x1e401c46ab871e 0x13ec27e84988073) (w 0x19403084228d8f 0x107c034841a8d97 0x107e03384228837 0x3f2367c35509e2)) (q (w 0xd4416246d38272 0xd9e1a383668daf 0x1b6e0148025074d 0x126236fc46708b5) (w 0x16c21046e192e6 0x4e407f46e980be 0xd1c1a882ee8ddb 0x1bd60d4849c8de3))) (q (q (w 0x109c42e83f70fad 0x246614c837a91db 0xcf42f8495f87ee 0x128c29b433d8042) (w 0x25fe25386708be3 0x3ba4c0c2330a51 0x16d2092c1250206 0xe6409480ef0a5e)) (q (w 0x260e28a87a48b6b 0x1c3638680050bbd 0x261611983bd0a55 0x16d62ce85b50799) (w 0x261e03b80730855 0x14aa4c4c46b0a4d 0x26361dd898b8466 0x162a4c7c4650a51)))) (q (q (q (w 0x264621b87c1094a 0x1a024c9c12907a1 0x26562a389090afe 0x265e04a83ed06f9) (w 0x1982205c1210815 0x17aa490c5171242 0x5b40c445ef8bde 0x62605c822682db)) (q (w 0xfbc4ccc35d0849 0x26761d7838a9337 0x141a4cfc5950bd5 0x59c3e149a186b2) (w 0x269605c83a49347 0x23524d3c36b075e 0x1b8c3eb49a98056 0xeb429349ab8e1e))) (q (q (w 0x12a40208654935b 0x26be1f688ba8cab 0x162a4ccc3f71331 0x10b24d8c3f907ee) (w 0x133422d49b3862a 0x24661f98918936b 0xedc4dbc331053d 0xdb41ff838d0722)) (q (w 0xf9c04186d29373 0x26e408e80550fea 0x74c1b6861112c6 0x258e1ff853b0a6e) (w 0x14e24dcc34d12f5 0x25841f149bb8f8e 0x10f24b0c53b0a6e 0x13144c8443d82ba)))))) (q (q (q (q (q (w 0x26f600280269323 0x26fe1fc814d084d 0x1f124c4c3bd1311 0xf4c38549c1812a) (w 0x10921e9c6fd0dee 0xa441bd49c390b6 0x232c4d8852f0523 0x27162ca85990f82)) (q (w 0x232c4d882990701 0x27124e3c5950f82 0x271628b86631032 0x77e0ef81e50309) (w 0x1c603880750315 0xe9a03ac2bd1379 0x2e44e4c3b30576 0x27361da898a9397))) (q (q (w 0x1f524e7c2031195 0x19e42a349d1812e 0x26c64d888c293a7 0x21e24eac46710d1) (w 0xd041cb488d911a 0x276605c80e693af 0x1eb24edc35b0855 0x49c06749dd897a)) (q (w 0xaac16a49df825a 0x5744c849e186b6 0xb461a082d093c7 0x279608980830141) (w 0x7c4f3c15d030d 0xc5c21349e98036 0x4e41f343178856 0x278e26189e293d7)))) (q (q (q (w 0xf424f6c1390119 0x1082188c3cd0622 0xdd428749ef86a2 0x27ce04b837c93e3) (w 0x27ac1f049f587f2 0x19ce1de867293d7 0x21e24fbc0a90731 0x234e26382ad11a6)) (q (w 0xe324fcc32307cd 0xe324fdc36d07fe 0xeac1c549fd875e 0x43c21349ff86d6) (w 0xa9c1cb4a01829a 0x28162c385729407 0xf8c503c9e50721 0x282e191829e9413))) (q (q (w 0x53c1404a0d8716 0x28461f585d6941f 0xe6a509c28f0ad5 0x1c250ac021003a) (w 0x204050407182ba 0x28662518436942f 0xb0250dc28d0715 0x287e1d38a1d86a2)) (q (w 0x288600a80190725 0x27fa511c4cd08b9 0x8c40cd4a25853a 0x4d40604a2782e6) (w 0x26d621789b48183 0x91a187c30f005d 0x186421b4a2984d2 0x692516c15d1457))))) (q (q (q (q (w 0x71412741e183c2 0xcc402a4a2f8492 0x14ec29b825704b2 0x14da518c96307fe) (w 0x9644ae80550662 0xacc3e1433184ae 0x11c41784a338562 0x25364a68448946b)) (q (w 0x57c21b4a378736 0x28ee09981509473 0x109a51ec34d07cd 0xa4c3ea4a3f8286) (w 0x11dc2964a418532 0x291626f85569487 0x23ba523c465000d 0x291c3574a498976))) (q (q (w 0x292e4418426948f 0x1262526c563000d 0x4bc0a84a4f8956 0x10f2097c0eb01ce) (w 0x4c4ec443d8fc2 0x11c400349d9802a 0x294e11a852a94a3 0x24ac2f44a55876a)) (q (w 0x10aa52bc00308e6 0x211413e4a598aee 0x1a9a52dc14f108b 0x50c0704a5d8732) (w 0x54009812e94bf 0x27dc0704a618092 0x29960ae890494c7 0x126a533c5130c55)))) (q (q (q (w 0x95413e4a69835a 0xdf2536c14d14d7 0xdf2086c111021a 0x43413e810b0212) (w 0x2a405c8a5c8217 0xea41d582c08223 0x24e61b5893894bb 0x974537c0ed0491)) (q (w 0xe42538c547079a 0x29d61ff8a7386da 0x70a53bc019002a 0xba53cc0d1059e) (w 0x17ac2c1800b012a 0x29f6261859494f7 0x169a2f8c5f10869 0x53c04a80cb1236))) (q (q (w 0x29fe44b85369237 0x1a540c3ad1271 0xc5264a8388e6 0x2a16236852c949b) (w 0x1f52155c2ab072d 0x6c41264a8782b2 0x6b4135824e9513 0x2a364cc858a9517)) (q (w 0x109a547c3af1271 0x28140164a9187da 0x2a4e0d6824e940b 0xdac0718a3b0749) (w 0x12400a8013075e 0x9540a688449477 0x2a5e0b88460952b 0x70a54cc56310bd))))))))) (q (q (q (q (q (q (q (q (w 0x76c13d4a9b855e 0x2e411e4a9d83c6 0x2a8612e8908953f 0x5941164aa384a2) (w 0xc1ee86ec954b 0x233435143dd8092 0x2354015865f076e 0x7dc0bc46ed8006)) (q (w 0x2a9e134855a91ab 0x2aa62ad84fb0ab1 0x151a555c1ed041d 0x104c2ad4127824e) (w 0x297c13f4aad89ca 0x54009825d0446 0x11b4513427f8d2e 0x1a5c0098017144f))) (q (q (w 0x2abe1fc88ca94bf 0x2ac618284d10931 0x59435382af146d 0x89c11280a90172) (w 0xed44ec4a378d2e 0xeec09749d98d2e 0x4be02480150026 0x35c0a88131044d)) (q (w 0x298c06bc6970092 0x1a9c28b8661110e 0x540098a61075e 0x298e2af855894c3) (w 0x19ac2bb88970c21 0x1874308c14f0a3a 0x248c32b8ab386d6 0x1842491c00314c2)))) (q (q (q (w 0x13f42b2461186d6 0x179c29f853b04d2 0xbac12e884504a2 0xd6451083c5044e) (w 0xe5c21583eb054a 0x19ac443857710c2 0x184435385170cc2 0x64009814f1246)) (q (w 0x18ac530861d0d2e 0x9843eb46118006 0x222c45c8a46908b 0x13d42ab49238006) (w 0x14dc29d86b71546 0x178c318842707d6 0x14a41db869f1246 0x1a9c0a7855d0a56))) (q (q (w 0x1844097861d1502 0x12ac30f4a478006 0xfac4778537097a 0x248c3184a618006) (w 0x1b941578a61084e 0x1a9c0a7800308ca 0xedc34f80071502 0x4bc30e852b0a52)) (q (w 0x291c35f8a4d0006 0x295c003412f8c22 0x2a41cc861310a6 0x1a9c34f80e1052e) (w 0x4c4ec83bd01ae 0x14ac09786a3002a 0x18460018a4d0a52 0x1f142f8c3eb0be1))))) (q (q (q (q (w 0x195c1d8869f052e 0x214c40c88870732 0x2a406585a90b4e 0x169e0a780950006) (w 0x178c3e288411211 0x2542d485ab1032 0x228c54186928f8b 0xc0a780950f8a)) (q (w 0x11dc23588d48f8b 0x8a412e87c50cbe 0x184430e85a7044e 0x1a8c526852b0a52) (w 0x169e0018697025e 0x29ec4e881bb0315 0x57434486830012 0x15ca308c2930532))) (q (q (w 0x184410d825304aa 0xa6414985670a5e 0x57430385890872 0x1f1634486830012) (w 0x159c01682a905a5 0x162c46585851083 0x248e34486830012 0xb5c2b385830059)) (q (w 0x248c18c831f0522 0x6fc4408095012e 0x1b9414b84350ff6 0x1a4c23a84690d3e) (w 0x1a0c00486b70f8a 0x2064429812f0d46 0x17e441a866310ae 0x169c315851d0cd2)))) (q (q (q (w 0x233430e402d8006 0x1a5c00180a90172 0xb5e15287ca8523 0xe6c3e580a91125) (w 0x44407047c58d2e 0x4c17683c301ae 0xe5434b8019002a 0xae4133806c81af)) (q (w 0x1abc113822902ea 0xa941cd87c50152 0x221c016869701ae 0x169c31585170cc2) (w 0x1f1206bc12f0006 0x66c0b986e5055e 0x35c34f86070d26 0x198c3308853110e))) (q (q (w 0x1a8c34b80130a2e 0xb42d3862b025e 0x28da06bc003002e 0x25410c868f04fe) (w 0x1b940ff87fb1102 0x1a4c0cd8173033e 0x19b4429857f0c0e 0x5c14b851d0cc6)) (q (w 0x4bc35186970026 0xb400185a70c56 0x99c132806c8433 0x2134148427f8d2e) (w 0x1a5c28e82270cd6 0x169c315812f0d46 0xadc175412f8006 0x197c097827f06c2)))))) (q (q (q (q (q (w 0xc06b86570432 0x1a6c01680190026 0x159a016c003000e 0x10e206bc6830012) (w 0x7fc282412f851e 0x12f42a2421986b2 0xa461d58938851f 0xd8614980d71195)) (q (w 0xe6e3448009063a 0x10e410d81c104aa 0x57442988570b12 0xa4c06b86108b4f) (w 0x184621c86070b4e 0x28ec42988350d46 0x8f433186690172 0x1a5c288851314ca))) (q (q (w 0xc2f4815d005a 0xec44b68a348d37 0x16a431788a30cbe 0x1a8c0a780950b4e) (w 0x1aec1198a810c3a 0x6400986b70d36 0x1a5c00185e9005a 0x80c0ad81848d37)) (q (w 0x574308866282b7 0x8cc315851314ca 0xc2f4802d0d2e 0xba429282ea8c23) (w 0xe5c21582a506b2 0x197c01680190026 0x16a4309862f1146 0x169e04a814f0b4e)))) (q (q (q (w 0xf0c0a7896d05d1 0x4c1bb86110c3a 0x20d433188530032 0xa9433585770cd2) (w 0x1a9c45c865f072e 0x144c33088870d36 0x8f22d4c0030c56 0xd644b54611818e)) (q (w 0x288417480e307d6 0x1944308868f0772 0xa9432f80a90b52 0x4c1cb88b90732) (w 0x15dc0168019002a 0x144c33088870cd6 0xc34d86a70c56 0x1a9c2d385e8802b))) (q (q (w 0x54119861d0d36 0x169e0018697005a 0xfac51085230a6d 0x18c42c484270946) (w 0x17a4309888b10a6 0x54119861d029e 0x169c3288697005a 0x294417645a98006)) (q (w 0x22e4152865f076e 0x6400985a9072e 0x194400a869b0d4e 0xea200ac0030b4e) (w 0x11d400345a78582 0x10ac152835905d6 0x221c00c8013072e 0x144c33585770cc2))))) (q (q (q (q (w 0x18740a782310c56 0xb434b8015045e 0xa4432b40198006 0x2aca00cc0030032) (w 0x54118862b045e 0xa460018697005a 0x1a7c14888b90d4d 0x144c33088870032)) (q (w 0xb400a82310c56 0x86a00cc0030d2e 0x342148c25302be 0x160c46580310292) (w 0xa6414b829301ae 0x254344800906fe 0x1846018887c8b53 0x215c04a82910b51))) (q (q (w 0x198c40c866b109a 0x64351817d0a26 0x8c4315822f0c3a 0xc34b802d002a) (w 0x6640c85a8802b 0x1a5c016823114cd 0x213400c45a98006 0x1a4c2d486630cd6)) (q (w 0xd8614c83608033 0x215c10d825506fe 0x1a4e34480091032 0x2406b8aaf06f9) (w 0x25414c82930d12 0xa5c40e860681af 0x25406b837e8d37 0x9541b0843881af)))) (q (q (q (w 0x183c3f085db0436 0x640ae80d70c16 0x6604a86890012 0x35e2f4820311c9) (w 0x215c2f086630b52 0xc00c82530522 0x7fc4724019812a 0x8f40b984690332)) (q (w 0x1abc0168013002e 0x178c0638697002a 0x21344ef859486c3 0x10dc1f8863f1196) (w 0x266c213802b13b6 0x2424472869f03ba 0x17a41db815d029e 0x241b08a5f1532))) (q (q (w 0x5435786890d06 0x643288a770bbe 0x1c31885e30006 0x6c445e45a98006) (w 0x6640ff82090502 0x12c009801708d2 0x1a5c00a86af02e6 0x8b409a80fe8027)) (q (w 0x14e42b2826910e2 0x5cc0a780130972 0x12c024804d047a 0x1a5c00a86af005a) (w 0x6432885e314ee 0x14ea009c003018e 0x109c1f58a210a46 0x179c0098017829e))))))) (q (q (q (q (q (q (w 0x194401685a904a2 0xa0631880030032 0xc32880170059 0x9a42a386be802f) (w 0x30a2d4c69704ba 0x8b412487c5826a 0x5c11e81730b52 0x18c401682510bce)) (q (w 0x10bc287836b0cf6 0x1a5c00a86af018e 0x5e00180190ca2 0x1adc25584cd0931) (w 0x30c2d4c069060e 0x143c1b58a77009a 0x5435780c7085e 0x207600180190ca2))) (q (q (w 0x133423285630a05 0x8f410686b70956 0x1a5c025817302ea 0x31c00a86af005a) (w 0x12c550822c8097 0x178c34b8017103a 0x94400985e6802f 0x4e00b800306c2)) (q (w 0x4c2b1814f14fd 0x5c14084a30d6e 0x76c3eb40138c62 0x61c0c58091052a) (w 0xac451892b13c2 0xedc376869f0156 0x1a2434180091532 0x17a40ae8a810d4e)))) (q (q (q (w 0x1c0a7800314be 0x211c53380030ca2 0x18642d585bf0bee 0x6400a86af0026) (w 0x3240c540138006 0x17a435382030732 0x145c35d8a5f1502 0x194400a86af0522)) (q (w 0x4c0af80030032 0x211c44585d50b7e 0xc52f80d68033 0x12c482862a8097) (w 0x94c00b86b3094e 0x4c0af80190bc6 0x4e00a86af0006 0x20ba00bc55f0aad))) (q (q (w 0x1abc13486b70abe 0xc34b85e7002a 0x9241ee850e8033 0x5940ad404b885e) (w 0x44404b839b045a 0x29dc3518a650872 0x1abc02582510436 0x19a441a8853002a)) (q (w 0x215c2f38661110e 0x17a40ae851d0cc6 0x1a3c119862b045e 0xc34b802d0026) (w 0x12641a683068097 0x150c25d8a650946 0x1984409804d0096 0x1abc21780190d7e))))) (q (q (q (q (w 0x8cc315851d002a 0x4c347822f0bd2 0x12e0018697005a 0xf4419b810f0b2d) (w 0x126417983070796 0x150c130825f0976 0x1a24341804d0a8e 0x10bc33088130b3a)) (q (w 0x86c2ef80150d5e 0x198c42b8a650946 0x8bc2f4815d0a3a 0x8cc31580190d7e) (w 0x1a5c01680130d1e 0x3fa048c2510006 0x13404882490b52 0x54357842f0092))) (q (q (w 0x23b2024c0030bce 0x61410d8201012e 0x594128814302b6 0x3e411682490282) (w 0x1a0c0048123016e 0x204c33488350d12 0x179c33585770cc2 0x215c00c86bf02ba)) (q (w 0x8bc2f4851d0cc6 0xc01682330c56 0x13634b80130d1e 0x24621784e314d1) (w 0x1b40268a770ca1 0x1624251865d0122 0x54357804b0092 0x147433185e710a6)))) (q (q (q (w 0x8bc2f482330c56 0x1a5c01680130d1e 0x293c24040498006 0x118c22e82b90696) (w 0x12410e827f09c2 0x179c00a86af085e 0x4c347822f0466 0x560018697005a)) (q (w 0x10e434980970735 0x41c4f1404990a6 0x121409683d10796 0x1a9c42a83990a8e) (w 0x194453b8a8f0bbe 0x1acc53284a70092 0x221c00c86bf002a 0x1984429859d1026))) (q (q (w 0x17a40ae851d0cc6 0x1a3c119822f0c56 0x24001802d0026 0xe34b86890d06) (w 0x179a004c0950d35 0x9c01286350c76 0x7042b940138006 0x86c08684370a5e)) (q (w 0x561bf815d0526 0x111200cc0ab0731 0x162a016c16703be 0x268c3e081850376) (w 0x12e33887d48093 0x2a1c025802d0091 0xac417f828a8093 0xa4c3e9404d9006)))))) (q (q (q (q (q (w 0x137c231406d8532 0x72c10740d7885e 0x43e1dc80e2821b 0xe44088c3b90141) (w 0xa7c1c841438716 0x76e08e80a0830f 0x45c12542018722 0x1614018424b8242)) (q (w 0x53c14880d11362 0x1bc343827f812a 0xa2e00187d88503 0x15214ac0030f8d) (w 0xc3ed40558006 0xbfe001885085e7 0x25ca183c0031159 0xc4ae43618006))) (q (q (w 0xf7600186da8737 0xa22d4c0030ced 0xc01340298006 0x1960018064804f) (w 0x182012c0030049 0xc37040618006 0x19de00186ca8bbf 0x26f2031c00300c5)) (q (w 0xc03a46838006 0x1a26001896080eb 0xcc2347c0031375 0xc51843318006) (w 0x1a4e14283968007 0x1e40cc85250329 0x1430e469780fa 0x220c1be461d8dee)))) (q (q (q (w 0x22ba34dc097137e 0x18d234fc36d147a 0x10e2351c6fd000a 0x96417f46a78c32) (w 0x165a357c53b0a6e 0xf441e5812b020e 0x4ac0f38966820f 0xf342a389c3084a)) (q (w 0x204c2bb8299052e 0x19ac42a86490b3a 0x165e28986630cc2 0xcfc09581e70f85) (w 0x16741e583cd0a8e 0x118405a80268257 0x152359c2bb1012 0x19fa199c3330242))) (q (q (w 0xd0414d46b78b1e 0x89a1a0c543072e 0x14a235dc22911aa 0x1b2e23986bf8462) (w 0x24a236dc4750e31 0xa8c0de46e186de 0x28ca376c047072e 0x21541cb81e70156)) (q (w 0x1bc34385470732 0x198444388130d82 0x70c21547c78a26 0x250c23a85648fa7) (w 0x1bec44882af0e0a 0x10fc2a0839502ba 0x43a2a0ca1b0872 0x6f438280a90706))))) (q (q (q (q (w 0x1e41cb88b90732 0xe1438c410f80f6 0x21540de84bb051a 0x214c03f807d073a) (w 0x144c33088870cc6 0x1bec11786fc8707 0x6f4146843902ba 0xe0c05480e91122)) (q (w 0x1bdc376810f0a82 0x1ec03c85110f8e 0x1984443866310a6 0xbba087c4470a26) (w 0x6f603f80791242 0x6f41c1c4670e31 0x1412087c10f0e22 0xa9c29741bd8946))) (q (q (w 0xaac153c3970b32 0x4b4360806f0d0e 0x221c2a3854303ce 0x204c08787050f9e) (w 0x312087c5130cc2 0x214c30940898112 0x146c48a870a818b 0xe7644388b8870b)) (q (w 0x128c38584350c6e 0x1c2414b85370a36 0x1c44382829f0716 0x11c38c885f08e2) (w 0x150629380cd0a1a 0x128c21a88310c6d 0x1c84066853711fa 0xe2c38482970a82)))) (q (q (q (w 0x11c2388705053e 0x1c6429380cd0a1a 0x1f5e07d83e68a83 0x1bea3ecc5e50a91) (w 0x226c2a047db8b12 0xef41db80a68a83 0x14341db8186903b 0x5ec47b88f4830f)) (q (w 0x128c2c486fb0d2e 0x1144be854100ba 0x1c8425d89008d2f 0x20943ff89451192) (w 0x1c642a0842f08ca 0x158c28d88fe9063 0x1fc03e805d00be 0x142a428c8310e32))) (q (q (w 0x1fc03e848d0ac6 0x12ac282448d8e32 0x1f4428848d1103 0x2202246c71900fe) (w 0x2924428c07f00fa 0x12343858915055e 0x20c438887190a82 0x33427a8536891b)) (q (w 0x1c6424685410a3e 0x147c03f807d122e 0x123638c848d0a82 0x1c4438c851b11bd) (w 0x18dc40987151062 0x209448a87fb0e16 0x123638c8541091a 0x1c141d884711221)))))))) (q (q (q (q (q (q (q (w 0x1c642a08709091a 0x191c390448d9062 0x141425d84cf0886 0x18da440c07f00fa) (w 0x1c2c15786971122 0x1c441db8705075a 0x1a5e24685411062 0x149423986bb0df9)) (q (w 0x24a404086971102 0x1c2c38280a3055e 0x12341d683b7030e 0x11c38c88310e22) (w 0x24aa0c3c541019a 0x1236289866310a6 0xf122a0c6010385 0x12142a146978136))) (q (q (w 0x268c37d48318796 0xac4382801908ea 0xea438582af1006 0x1a1c2218445054a) (w 0x220628686c100de 0x220e217850d14b9 0x93a449c0fb0499 0x14fc12887011542)) (q (w 0x20c1f38491092e 0x1c74289866d0afe 0x24a404d86f7030e 0x14341c8838b0146) (w 0x27fc23c489b888e 0x17c374841d114e 0x28c217818700b6 0x111c28683910716)))) (q (q (q (w 0x5f430848ad9136 0x144c335884d08f6 0x1c82308c1870e3a 0x184445388810992) (w 0x28cc15885670b06 0xf1400c82c7072e 0x1a1c45688830e16 0x1f9c04086c100de)) (q (w 0x144c33088870cd2 0x1c74047842f0e22 0x24a404d86f7030e 0x14341c8838b0146) (w 0x1c622c1c05f088e 0x220c3748611914e 0x61c02f8081078a 0xe2c05189290136))) (q (q (w 0x226c223850d0722 0x22064ff82c48dd3 0x10bc2c186e905d6 0x17c1c8838b0146) (w 0x111c286807f00f2 0x18443e387208b07 0xee437b842f0e22 0x160c14f83ab0e16)) (q (w 0x18460c3871d008e 0x2094374c80d0a25 0xa340c3871d0c22 0x128c45f46118b06) (w 0x43c3908719120e 0xa340c3871d088e 0x24aa3e3c6110b06 0x1bec3f58583051a))))) (q (q (q (q (w 0x61c38e871908ea 0x20360238583053e 0x1c8425d855f0a11 0x1fc03e88fb0886) (w 0xaec38882a50f9a 0x184403f807905de 0x1c740238583053e 0x1c2c4068719030e)) (q (w 0x6623e3c7150f8e 0xa9416c87cb02ca 0x11c14f807d00f2 0x57437d804512fa) (w 0x145433188530872 0x1c742178711051a 0x1162c187c7030e 0x1f1e116818f044d))) (q (q (w 0x1c2c087872104d2 0x1bf402282ef1002 0x10e40ae86fb0e02 0x20428a866310a6) (w 0xa7c308838d1252 0x1e40238583051a 0x1c74223850d00fe 0x1b6c0bc4045830e)) (q (w 0x1b22c1c43f00ba 0x1b0403786870216 0x184612e80450e12 0x10dc308822d0df9) (w 0x198c40c8853086a 0x1c74289866d0afe 0xfb40264611830e 0x15cc465852f0bf6)))) (q (q (q (w 0xdec1bf831f012e 0x209421981bf0906 0x19ac360806f0d0e 0x198444386631032) (w 0x1c7402287090a26 0x6ec13d404d830e 0x8b42b9825d0867 0xa4c37e80970a5e)) (q (w 0x134374821b0532 0x215c360806f0d0e 0x144c336857f0cc6 0x61c38e80450e12) (w 0x111c251853f04a2 0x27dc38585830c22 0x1fc03c82eb05d2 0x198444380470546))) (q (q (w 0x1c74022870b0a26 0x17c21f82c5030e 0x13445c8704809b 0x1c2c2898661110e) (w 0x1c32026c1870e3a 0x17c04383e312b6 0x1c24286805d00b6 0x111c0c3871d008a)) (q (w 0x1bf2162c6f71252 0xb14026850d134a 0xb16026850d074a 0x10fc21884ab0e31) (w 0x26fc036837e8b07 0x1a1c071808f11f2 0x1b0403d807900de 0x8ea308c0450e12)))))) (q (q (q (q (q (w 0x53c13e825d045a 0x1b6e37b8251030e 0x184436d82290df9 0x11240b285830a7e) (w 0x1e417482a50742 0x11c151844700fe 0x215c40c82c5009a 0x15dc33487e70cc6)) (q (w 0x144c336857f0cd6 0xb160c3871d008a 0x198c40c88d70ded 0x1c7402287090a26) (w 0xa5c1d3821f030e 0x17c16287050582 0x10fc02287090a1a 0x120c32a421f809a))) (q (q (w 0x23044cc8825037e 0x214c03786870ff6 0x144c33585770cc6 0x1c740228709043e) (w 0x6ec47642c5830e 0x9f4141825f04c2 0x1a1c251853f04a2 0x19b42bf86c100de)) (q (w 0x1c141d986f7029e 0x19ac2bb89bf058a 0x1c2428986611026 0x87c0268447008a) (w 0xc22c1c1870e3a 0x3442b985870096 0xa4c018c3790372 0xfdc2c18435086e)))) (q (q (q (w 0xecc37b814f10c2 0x1a1c4df82c50e0a 0x214c02686c100de 0x19ac2bb884d0cc6) (w 0x87c289866d0afe 0x61c38e80450e12 0x53c01888608097 0x1c141d986f7137e)) (q (w 0x230421b82990526 0x1b040378687086a 0x21343318853009a 0x19b42bf866b0aee) (w 0x114384821f0a26 0x1c62018c1870e3a 0x1c8401884a3120e 0xbaa018c4470096))) (q (q (w 0xf0c1e382bb0706 0x61c03f8079018e 0x1c4402380450546 0x1f3c385404b8062) (w 0x61c38e80a9016a 0x244c1cb404d9252 0x1e438583bf08ce 0x11c02282a300fe)) (q (w 0x1c6428b8661110e 0x61c38e80310e22 0x27243fd8704843f 0x145c3318853043e) (w 0x1c240c3871d0a1a 0x10bc0268825008a 0x12c37b80310e22 0xbc422682e88097))))) (q (q (q (q (w 0x114151807f00f2 0x12c0188711008e 0x97c1308a7c8097 0x26fc2a385431196) (w 0x128c25389070e42 0x204c2bb88f1086a 0x198c330866b10a6 0x1bc34387190a3a)) (q (w 0x10bc38a84470d82 0x61c38e80310e22 0x1c240258705052e 0x13242a24031808a) (w 0x9843e0404584be 0x12e360806f04be 0x20ea026c3750fc5 0x23a20c3c8871026))) (q (q (w 0x87e03f807d09aa 0x151c162c12d0731 0x1846018850e8b07 0x67a36dc4ab0a6d) (w 0x251438c47cd92fa 0x1c642b1894a8fc7 0x20942518838901b 0x158c54c84cd0a16)) (q (w 0x1fc03e894508ca 0x211c28a871d0e32 0x1c2241cc5450cf6 0xdc41b5870d1522) (w 0x17602e805b00be 0x151433f85770c22 0x1c741ca83d3029e 0x1241404545902e)))) (q (q (q (w 0x1bdc493801907ee 0xddc4df86ed077a 0x1c14360806f0d0e 0xa3449586fa8503) (w 0xedc4a182e908ee 0x1fc03c82810e12 0xac4382870b0e22 0x22e422182a50566)) (q (w 0x175444589370aee 0x186430485ab0b7e 0x1c2c2a4867b0cfe 0x1c4440b871d0a8a) (w 0x1b8428742819072 0xdac30845458062 0xf4c0a7805c8ddb 0xfdc00a405d8e16))) (q (q (w 0x1bdc37d8927012a 0x2a411382330462 0x222c2bb805d0732 0x19fc30c86090baa) (w 0x1c2428785430cf6 0x1b0403786870a8a 0xa0437e825d0062 0x128c069405d8ad2)) (q (w 0x1fc03e850510a2 0x15141df40d38e3a 0x17425d80d308ce 0x1c6438e810f072a) (w 0xa06130854681a7 0x11a437d815d03bd 0xefe42987fa83bf 0x1c141e9c9d50e31))))))) (q (q (q (q (w 0xf4a1dfc031077e 0xf4e02e84bb0062 0x2302168c35b05a1 0xb442ca88cb037e) (w 0xf4c38282971332 0x1bc34389bf077e 0x17e433188530d82 0x144c33585770cd2)) (q (w 0xb46130805d0976 0x1c7416886ed0e11 0x204c2a380d30e16 0x34e38e85130cc2) (w 0x1c6438a81df10a1 0x19a441a80d3098a 0x1c7402e84bb0a26 0xc7412a865481a7))) (q (q (w 0x57453284390436 0x23c11782910df6 0x1bc34380e301d2 0x215c429807b00f2) (w 0x2a320efc5130cc6 0x20f40df804b137e 0x1c1438489031182 0x1bc34383b3075e)) (q (w 0x198c429805d098e 0x1c44289866b0aee 0x2e40ef871d01a6 0x1c4425e871d0dfa) (w 0x10b2025c05d01a6 0xa0a0efc31f0632 0x16520ddc1bb0382 0x12a432782d18502)))) (q (q (q (w 0x1b0403781df0376 0x17426484c7097a 0x19b42bf86611026 0x15dc02586f7029e) (w 0x34c38885130cd6 0x204c14043bf8e3a 0xf4e38e85130cc2 0x53c2158a0114f1)) (q (w 0x1b0403783d30f92 0x213402e84c9098e 0x12c37b866b0aee 0x198c42983bf086a) (w 0x34c388871d0a26 0xf4c16888ca87a7 0x131c360806f0d0e 0x1984409805d0992))) (q (q (w 0x214c1df84370372 0x12c37b814f0cc6 0x1c44289866d0afe 0x26ca0dcc71d01a6) (w 0xefc21a81b90636 0x214c02586f7029e 0x144c33585770cc6 0xa64324404b8e3a)) (w 0x1c141dc870907ee 0x53c37b8397055e 0x15dc3308887062e 0xdcc5130cd6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224854557114372),(1,9445854482457324724368),(2,927837191354343568),(3,1966226),(4,46734143463449),(5,145140366901257),(9,2089106),(10,59157542594290754589714374240499712004),(11,140203907727550),(12,188022327074841),(17,1196169),(18,1237138),(19,1368210),(20,1630354),(22,13209201878893743906852),(23,11953868503918762827842),(24,1859729),(26,92369178460297),(27,109961364504713),(28,13423149193),(32,15089778950057228369924),(34,210015244574767),(36,32705069070835729072779648941968998336743117733892),(37,136353871437951),(38,999920078253678739),(42,112161730035856),(44,14942214005766452543494),(46,9731825774),(48,1302674),(49,1433746),(50,1695890),(54,25692219484141622329917444),(56,19864559633),(58,69823399079008524513296528),(66,116562393735313),(68,963886330949124247),(69,128658296758419),(72,1062978720179380399),(73,43826697249832696723742741),(76,1243039678521868309),(80,85772108734610),(81,128657424294033),(82,116558702747794),(83,116558702772373),(86,152834129723415),(87,152837887868951),(96,819740354534367378),(97,963857191877664914),(98,2924887),(102,16711917713),(105,136354945179775),(107,1148547113099509926),(131,856682013125904759552737411078),(133,1531399800871174173),(134,131954080358574),(135,972857242628857943),(136,8006846305221964112018),(146,155033354330135),(147,210015244001311),(149,69293757475227655877804560064685588484),(151,195717969240100),(161,66498779337646440698839186),(162,193519415451673),(168,10805821596),(169,10805821592),(170,10805805208),(173,162730741145638),(176,1376421),(177,1400997),(180,161631296618535),(181,1324114368627277863),(182,89471357796391453502808072),(187,100067236446375),(188,126455515512999),(189,126456052433063),(195,227057674674255),(196,968378385838825625),(219,19998842923),(220,8006540016463280529485),(221,175929175679008),(222,8892402627796626964589),(225,1513254010252525640),(236,131953275011240),(237,103914050592914),(239,193521361985568),(240,163830185680935),(256,66498779337643691449974930),(258,1369121227842879528),(262,97318457409704),(263,131953275027628),(264,131953275027624),(265,131955422773452),(268,8892402629997260054577),(271,9445881520549642690705),(284,70730351788226115544768659),(293,995399983804268701),(319,6896781920933711382189141232058372),(320,25636626463),(325,1067482316988178576),(327,1720444883825385534),(328,20669898772),(330,130307899752592),(333,12027736546106405347394),(335,13691846853),(336,14228717765),(337,14228750533),(339,6936799509592453855459899495989252),(341,188022327468105),(346,1153058407294771353),(351,117661570236615),(352,126457663258823),(353,126458200129735),(354,188022327336991),(357,968391031162069145),(363,109409527980070),(377,121510733119632),(383,132507057225872),(387,1153054010053722256),(391,11953868503369007013954),(392,190221619142682),(393,896368328881499156793367478314),(395,23622950944),(406,130306155331784),(408,9445692340774500786320),(409,1067474620406661264),(414,3763473600595985186820),(416,945889565199456730109604069442),(431,72846488539936973401940144),(432,1085497818096042128),(434,114912791199944),(435,131956362322120),(436,14832795845),(449,128108608430225),(450,9408961006405942976657),(461,121510330466448),(462,227056064061513),(494,118761685926034),(517,995415378645057725),(525,139652943790294),(527,1144036915261587631),(537,1441211808303513645),(542,233653469216809),(547,1810577),(582,8120729641),(586,1040453574143418569),(592,1071985919098699949),(653,140204444623063),(663,218257487347716),(672,1765455589385273416),(691,213859440836612),(693,216058464092164),(694,216056048353307),(695,220456510603268),(696,14794631044877875544068),(697,14610163604140780027908),(698,15089787958356128956422),(699,3514721),(700,140204444598494),(701,9187532510326904512532),(702,69827109412967),(703,3547457),(704,25703448608),(705,1720563082667417631),(707,3252489),(708,23891640361),(709,14499483139698522718212),(710,14794640053176776130566),(711,3514715),(712,14942204997467551956996),(713,3547417),(714,14351918195407746891782),(715,38387859299211513209946118),(716,14610172612439680614406),(717,3383643),(718,3416411),(719,204805),(720,3219733),(721,3252503),(723,69521425950599287018160278),(724,130857387704466),(725,3449113),(726,23019380846),(727,3186987),(728,3186971),(729,1612349146651091017),(730,8458611583518269317301374287921156),(732,3252519),(735,3449129),(736,188421),(737,3547433),(738,3219821),(745,1121496923871953046),(746,3449141),(747,15839494205),(749,3547445),(751,72846562340430664325890192),(754,210560637960224),(755,1523858),(756,11275485224),(759,2679109),(760,195730250375236),(761,3252551),(763,3449161),(764,3481929),(765,3187019),(771,195718774595625),(772,3449173),(774,3514709),(776,1720465),(778,1085497815008977040),(780,3449189),(782,927837191354384408),(783,15704670314),(785,17046847614),(789,16644194424),(793,14832050201),(794,1491090),(796,23575750718061234689802246),(797,1148520721598955670),(798,136904835915921),(801,66526628192329),(803,24093122670),(805,3416427),(806,3481963),(808,14228275284),(810,32947139636540034250833924),(811,14362493014),(814,1062978720179642575),(815,13422968904),(818,1121517267924459668),(819,9445818463007429746864),(823,136905372827793),(824,195720317870121),(825,1121523314298650777),(826,855787295843999891),(827,139652943757458),(833,927837191958413456),(834,923340188796805266),(836,9445732885817544294544),(837,968378385838825619),(839,1153050709840855184),(841,188022327386179),(843,74961407666922430445822099),(845,6174711837),(847,990912328840634522),(849,113261912899742),(851,28253388836),(853,972894631594852509),(855,1153054010523476112),(857,71939646596770362845372569),(859,3137883),(861,1035929081647267990),(863,1153058409375260841),(865,50583239688228),(867,9482711950605160300746),(869,1153058409979240617),(871,9372026984762097524950),(873,1004404981955256466),(875,126458804224199),(877,140753663516892),(879,8892402627248079315142),(880,14295916689),(882,15436234854),(884,8120729636),(888,8560293671679284551816),(890,8781713157803979694253),(990,8523418188583385096342),(991,7969961829224420925593),(992,14462598659850004201478),(993,23576488659885075174834180),(994,963855542610223250),(995,1049443179064270998),(997,66527366266918),(998,8560118009301235474568),(999,8120885270),(1000,495455339551440964),(1001,12988021080252375171104),(1002,22972025741069461821112324),(1003,8117553796212875288723),(1004,572017629976821792),(1005,195724345221228),(1006,463921344993206345),(1007,15772475602),(1008,3481957),(1009,136905171460241),(1010,1148548761293119647),(1011,3481959),(1012,66524480307220),(1013,2924665),(1014,140203907727582),(1015,140203907596495),(1016,927846537807249552),(1017,7010609527555657932954),(1018,17181548747),(1019,1148554810352320734),(1020,1121518367436087446),(1021,195718774595620),(1022,3383655),(1023,1148550411701772433),(1024,968391031363518614),(1025,188023401275471),(1026,3137879),(1027,544958097450631176),(1028,1040449725718405270),(1029,27984953380),(1030,1121476030332002407),(1031,9408825884121859932310),(1032,999917878962200774),(1033,3383679),(1034,25301082174),(1036,3416405),(1037,2924885),(1038,1121515617717026965),(1039,66526158290964),(1040,3137657),(1041,3407993),(1042,128657424261157),(1043,140203907670238),(1044,968391031161823382),(1045,22817710085),(1046,3137845),(1047,1153061708514517182),(1048,115465181492113176435327067),(1049,1058466323385409690),(1050,3481897),(1051,15705358546),(1054,8523817022),(1055,3219739),(1056,64640364579055005343913436380638789636),(1057,1144036913717887150),(1058,21103076649220552562976365720838914052),(1060,8117540287063797637321),(1061,1153058409979502793),(1062,3514649),(1063,70730351792736862132076698),(1064,1085498367852478609),(1065,3416421),(1066,8523817070),(1067,3416373),(1068,2302073),(1069,210015244394575),(1070,1720568580225490976),(1071,1153058409979633880),(1072,8120926233),(1073,9445854489602069692568),(1074,71032767724088456044175514),(1075,23690469486),(1076,8781695141208057897161),(1077,1153061707843354831),(1078,1153061707843297487),(1079,77380144830929271837483184),(1080,1148521271623344282),(1081,983045),(1082,2916357),(1083,8892393620597372223599),(1084,210015244574799),(1085,986392784549527699),(1086,153933305774088),(1087,127007687499943),(1088,69521352154613593566404804),(1090,185272138514436),(1091,3383639),(1092,414379000178720788),(1093,3449175),(1094,572013783364001862),(1095,572013783363952702),(1096,27716673606),(1097,986391685037899923),(1098,9150512897751291920504),(1099,23624130592),(1100,8120868869),(1102,8892402627248079315110),(1103,77380661380308926490812592),(1104,9445818460806728736944),(1105,10330505466592283009044),(1106,77380144830941916288123055),(1107,140203907702929),(1108,140752119775435),(1109,70126220762173494508462216),(1111,999920078253891738),(1112,14228742341),(1113,274854729019061305799199555590),(1114,59379802611785),(1115,1148554810352271576),(1116,188023401275465),(1117,186923151433801),(1118,103366643761215),(1119,8121057348),(1120,195720318197833),(1121,186923151433753),(1122,1603391428238344277),(1123,25234964625),(1125,14315015698961427202052),(1126,153937332346902),(1127,17249067153),(1128,136901614182545),(1129,69825901224009),(1131,186922681532441),(1132,140200551833745),(1133,50583239729188),(1134,210015244607591),(1136,1582216129875072058551673668288516),(1137,153933574250518),(1138,175925887369241),(1139,100616455241791),(1141,140204444582108),(1143,60480052453446),(1144,195720251088973),(1145,1612358492768493606),(1147,136904835408017),(1148,169337475473444),(1149,1612358492768493638),(1153,66526158331940),(1154,8121057316),(1155,140203907711196),(1156,175926021685273),(1157,140203907711164),(1158,25637150847),(1159,70730351788228314702381210),(1162,9187564044874977255511),(1164,186923084324941),(1165,47834460266518),(1166,66526628192276),(1167,66526292525078),(1170,23623073817),(1171,6174711833),(1173,23891312681),(1174,169328817545236),(1175,65289927187904618030112904),(1176,8006832785626854793363),(1177,1071986469458731210),(1178,50583239729193),(1179,3449191),(1181,1121523315238314129),(1182,2941269),(1183,23892697156),(1184,229254349103177),(1187,140200551858351),(1188,60480052453449),(1190,188573156950054),(1191,13758865594),(1192,8670992143372084797594),(1193,1153058409375285417),(1194,1153058409979265193),(1195,1153061708312830127),(1196,1153061708514156719),(1199,22817710157),(1201,9445854482457324634256),(1202,1040435979876753577),(1204,1148547113099706558),(1207,130307832791211),(1208,1058450378654703789),(1210,1004407183126257823),(1211,9445818460807802511536),(1212,8670969634721743126735),(1213,128656686538949),(1214,1409189),(1215,195720250761257),(1216,1153058409375260825),(1217,206724830806106),(1218,1153058407294886041),(1219,2883601),(1220,1153058409308299417),(1221,1153058408301519001),(1222,1153058408100192409),(1223,1153058409979633848),(1224,3969705527226055608408041352943449498923876356),(1225,1558295503815565335),(1226,69823149604889),(1227,186923084324889),(1228,193519751372873),(1229,193520154026057),(1230,8117535783464170193049),(1231,11990734953972924284934),(1232,9445818464107209556049),(1233,2089281327771039405301755927379972),(1234,8191327264458147291289),(1235,999917329071923353),(1236,1261048030589820950),(1237,4665206772184756009858194104090628),(1238,1153058409375523029),(1239,186923084324937),(1242,1085496718383702214),(1243,15906439365),(1244,128657827389637),(1247,23623016477),(1248,1531274456545697817),(1249,1720568580225597519),(1250,20106297634195713368549610292370259972),(1251,462798143642073377909074563627525817286660),(1252,8523364151435908554902),(1253,8523364151435908800665),(1254,1153058408234410137),(1255,117268608628417157407047684),(1257,27918327870),(1259,188023938146383),(1261,193519348686880),(1262,9150620958301275152491),(1264,1477228511835529224),(1265,484583194241461855984767061255241351610372),(1266,10403119253),(1267,162730472685576),(1268,19864559623),(1269,990912328639266975),(1270,8228193700217449775251),(1271,1144036915529965726),(1272,15168397459),(1273,186923151433757),(1274,22817710109),(1276,8117553796213076697242),(1277,120411020501140),(1278,8117535783464169840788),(1279,990910129817329860),(1280,23622557717),(1281,188022327418947),(1282,188180185631259202587132502020),(1283,8117526774614708150424),(1284,67103500542409781875867800),(1285,13624737989),(1286,8117540287063797620936),(1287,175926021586969),(1288,15838453821),(1289,1769954790361579524),(1290,22951944199),(1291,85772108750997),(1292,23892697124),(1294,126458804109511),(1295,69521462848593783112138902),(1297,8892389116999288766630),(1298,990910129817362633),(1299,9187518980837935972488),(1300,1148521271623344298),(1301,28253716516),(1302,28253716521),(1303,104466155413658),(1305,255041944849009795357133029380),(1308,23891640365),(1311,23623639132),(1312,25692219515666819721510916),(1313,1121515067961442473),(1314,1153061708111863998),(1316,131398552444998),(1317,22884876320),(1321,1153058408301404313),(1322,1153058408234295449),(1324,28790358048),(1325,66524614721561),(1329,140203907596478),(1330,8121057321),(1333,175926021455901),(1334,21475344413),(1335,104466222637083),(1336,115465181766875636000587867),(1337,990912328840544404),(1338,120410819035284),(1342,963155738054457713162245505030),(1346,1121523315305283753),(1348,8633923006042031358106),(1349,1148547110146531482),(1353,1058450378587496602),(1354,8120680477),(1355,8781695141206178521257),(1356,136905372786904),(1357,101553569268765737880223815),(1358,175925887361063),(1359,9150553436196930125975),(1362,104465886789671),(1363,1148548761762881719),(1364,1148550411768807614),(1365,131954214576300),(1366,1148547112294277310),(1368,8892393622247847977167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108728,get4 s2108728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1423a815b0df5 0x232c1cb8441055e 0x1a1c0a681470b2a 0xe5a0adc6c100de) (w 0x1bc2ba86031536 0x10ac40982810d82 0x221c08781b902b6 0x214433488350cc2)) (q (w 0x1c6425d84bd0e2a 0x15dc02e84c70992 0x34c38885130cd6 0x12e025870b0e3a) (w 0x34e025880d00b9 0x12c06987e30e21 0xe42025c05d0976 0x135444e405d8146))) (q (q (w 0x11ac2ae852681a7 0x43e0258721076e 0x594069c0d30e31 0x56e02587210062) (w 0xc402580d30e41 0x30c1b8861081a7 0x944124867501fe 0x16c021827d0e02)) (q (w 0x1c8446c814f018e 0x57c21c40438096 0x10ac18b82cf0ae6 0x5ac2dc806f0d0e) (w 0x33c471804303c6 0x15fc46c822d0152 0x19b4429884d0aee 0x53c28e86630cd6)))) (q (q (q (w 0x56c3828165087e 0x14ea021c04b0e42 0x9f412887190abe 0x33c054822d04ba) (w 0x19ac336884d0afe 0x594223814f0a3a 0x10c015804b0e42 0x1172021c15b0e0a)) (q (w 0x1c740b280310c7a 0x135438c40438086 0x10e02587210086 0x1be1b583970e15) (w 0x87a021c0430df9 0x1f7c412415b8ac2 0x19a441a89e682d7 0x10e01580430a32))) (q (q (w 0x5ae223816b0715 0xdb40dcc41d0aa9 0x16c02f816b06d6 0x1bea0b5c04b0e42) (w 0x1f428484690086 0x56c38e84d500fe 0x1c842af804b0e42 0x296433540438096)) (q (w 0x10c38c41e38a3a 0x17602e838a8087 0x43e021810f0e09 0x128c26a84670a09) (w 0x1fc03e84370e32 0x1fac0ae804b0e42 0x34c0b986fb043f 0x1c14087871d0dfa))))) (q (q (q (q (w 0x87c38240d38086 0xa8c178410f8086 0x11ac385857b043f 0x1fc03c80471276) (w 0x11bc3ff871885a3 0xb4438e810f0df6 0x10c382804b0e42 0x43e0698709012a)) (q (w 0x11c43483c3043d 0xe0c018807f00f2 0x10c38280c70a22 0x1c8408784df01a6) (w 0x56c38c40438096 0x12c39080430e3a 0x11e47b85288087 0x128c45b84711189))) (q (q (w 0x1c84453866f070a 0x128c48340d38096 0x12c39088c1021f 0x1c820adc7090e32) (w 0x21f2087c04b021e 0x1124338817f0126 0xba423a82a50df6 0x2094146829305e2)) (q (w 0x1c140878437086a 0x23c403f807902b6 0x19a43f388a70e2a 0x1c7428c866b109a) (w 0x1c84021871101a6 0x111c38487190096 0xa3444082e88127 0x17c21b8435104a)))) (q (q (q (w 0x14dc251807f00f2 0x12c39088a70abe 0x12ec4a440d3888e 0xdb4385841d0aaa) (w 0x10d4146805d06d6 0x14dc25180d30e0a 0x17c22388a70abe 0x1c44025872100b6)) (q (w 0x10e04987190086 0x9f414181dd0409 0x1c842ae88c68127 0x10c3f086690096) (w 0x34c468804681a7 0x143c3708708808f 0x43e018821b012a 0x43c0ae80470df5))) (q (q (w 0x111c29d82510bb6 0x19a4289871d0c82 0x10e06980430fc2 0x1bc1b582af0e15) (w 0x2304146870900ba 0x111c29b84a3086a 0x1984443866310a6 0x12c39088a70a26)) (q (w 0xbc423a87da808f 0x10d421b828d104a 0x11c38285370946 0x1e4289866310a6) (w 0x1c84453844700fe 0x5ac38440478096 0x10d44608437051a 0x128c28a866310a6)))))) (q (q (q (q (q (w 0x1f403f84d50a0e 0x1c843ff84670e0a 0x1c6402387110096 0xdc440740478e3a) (w 0x1be1dc838c80bb 0x12c39088cf008d 0xdb427a81b8808f 0x17c05180850a4e)) (q (w 0x14dc018850f00b6 0x1c6428d88a7019a 0x17e023804b0e42 0x24544c5808901c5) (w 0x1ec03c805b00be 0xc428780430dee 0x1c6428d870b114e 0x1574023804b0e42))) (q (q (w 0xc60258721008e 0x62a021c2690449 0x51c47040478056 0x16e2e287c08097) (w 0x1fc202fc08f1145 0x142d440798062 0x21c3e2407b8062 0xc400286e480fb)) (q (w 0x21604380c080ff 0x6ba044c34b0581 0xa1c18740a383e2 0x336144833c8183) (w 0x268a069c6ad1355 0x84519410f803e 0x1b6007806c82b7 0x5ae018811300a9)))) (q (q (q (w 0x8b20c5c4a71471 0x143518027004a 0x1a0a0dcc0310832 0x87e0fc82058062) (w 0x13b2143c93d06f5 0x13942aa42c183f6 0x8c40bc42d1882e 0x46401980e685d3)) (q (w 0x8920a9c15102a6 0xc8410942f182de 0x14012430f8686 0x21c07e43218062) (w 0xe0e09d8272867b 0xc221c2c15d0e75 0xcfc45943bf864a 0x151c2a183cb03ce))) (q (q (w 0x1f421e1c8130b36 0x2c403043d3852e 0xc40c980348163 0x111e26d85548327) (w 0xe8a28ec13707c5 0x7fc5074545856e 0x147609f851c8ad3 0x165a19ec1350679)) (q (w 0x13ac2ad457b87da 0x16a605e822c8b2f 0x1716286813d13d9 0x184624e81f3035d) (w 0x18f601880050bcd 0x127c24c81f5035d 0x19be1fe83e68c93 0x25d233ac1f902ed))))) (q (q (q (q (w 0x45c19e4683827e 0xfa402e83e10d0f 0xd2360c34f06e2 0x11ac17582e7077a) (w 0x87c11642e78062 0x105444a46e18aae 0x622376c0310826 0xebc1c746f7845e)) (q (w 0xff402a46fb86d6 0x1272200c0310802 0x8bc49746fd8956 0x1401484608e03) (w 0x1182382c031040a 0xae623384d70572 0xa52145c0310515 0xc402a42958062))) (q (q (w 0xde018803680ab 0xbca01ac0310069 0xc417f42f38062 0xc1e018830685ff) (w 0xd8230ac0310c29 0xc41cd43618062 0x1601880048737 0x1d22efc0310bbd)) (q (w 0xc44b140758062 0x1a2601886888e13 0xcc2347c0310d1d 0xc400143318062) (w 0x1abe01886ae8007 0x1ba018c0310665 0x704219406f8136 0xdac1b786568383)))) (q (q (q (w 0x10ce2af86ae8667 0xc1c385c2570735 0x152386c55f0866 0x155a388c25904ae) (w 0x16042a3471589d6 0x12f432388f28b03 0xedc118852c8c8f 0x95c4b8471988ee)) (q (w 0x1c861d688108e3b 0x1523e2c3750dc9 0x1f261f080f30606 0xf8a3e8c36d115e) (w 0x5cc11447c98f92 0x155c26d83208fb7 0x131453e47e392b2 0x1fc60d7849c8fd7))) (q (q (w 0x1ffe27484eb0641 0x201a1a2c345057d 0x72410748078056 0xea2107c19d0336) (w 0xea2406c17500ea 0x1c1403d844d0a1a 0x203e0028656889b 0x204615e80050051)) (q (w 0x142428081cd0419 0x135c26c8320839b 0x138c2708320902f 0x2f41b983a889c3) (w 0x20e60028622904b 0x202441dc0bd0049 0x8b42d48024908f 0x209420b800490a3))))))) (q (q (q (q (q (q (w 0x1ffe05f87fe90d3 0x2de13880b70455 0x21a243ec3ed124d 0x2da434c8250832) (w 0x3541c540b7845e 0x5bc11540d58722 0xe3c35580a09103 0x1aae0b7822c8143)) (q (w 0x5a2a2c3ab0a89 0x14003488389ba 0x9bc44dc271112b 0x1132436c86d0ab2) (w 0x9c42a78065004a 0x9c116489d84de 0x1ffe44e855b0ffe 0x20942ad84590b51))) (q (q (w 0x9bc138881088b3 0x21b222cc82508b2 0x11643ff855509aa 0x1ffe26a800688b3) (w 0x155c134826f0c79 0x116420b84190ffe 0x1413786e08fff 0x105c20c87ff017a)) (q (w 0x5d42d447ff88b2 0x5d44284825800a 0x1ffc2a881b910a3 0x6c20dcc459082e) (w 0x4e41278683038a 0x1a0e059823c88b3 0x1aca3ffc02500b9 0x105c19046b388ce)))) (q (q (q (w 0x21b624a88090832 0x98a44ec48108c1 0x25ec1f342638bba 0x11122eec36d0d3e) (w 0x228e0b384c18982 0x14fa453c25900a9 0x22ce1f288ad8482 0x14da462c7110a7d)) (q (w 0x29943db48c78aca 0xabc3bf48c98e92 0x12343a648cf8f56 0x27743d948d18f76) (w 0x1e3446b873291ab 0x3a408c80a491b3 0xb841c648df81ce 0x23a608980fc91c3))) (q (q (w 0x23b609f813707c9 0xf94479c5510a6d 0x4fc09b88ae91eb 0x23f645685dc91ef) (w 0x108a47fc2d90541 0xdd40314901874e 0x23a604188e89223 0xe9c19e81150a7d)) (q (w 0xb8403588ff0846 0xf9c1f088f30542 0x23fe03388b11222 0x1a1600286850545) (w 0xf84489c37500c9 0x1a1447a49158826 0x9d445888ed122a 0x23d645888ed11fe))))) (q (q (q (q (w 0xf9c07d83dd0ced 0xdc41ba867691ff 0x22c415082e111fe 0x22c445985370aa2) (w 0x21c06148b391ea 0x245e4a7829e91eb 0x23a4490c9fb05c2 0x22cc47b853f0bba)) (q (w 0x24a6032897a9247 0x23f645988fd1245 0x1a32491c06b04e5 0x13bc03d468d8b3e) (w 0x1f5e1ba87d6925f 0xf8249cc005069a 0x1842494c04d1252 0x192249dc1fb0dea))) (q (q (w 0xa8c286864980a6 0x24f6458868507ce 0xd5415180530c21 0x24ec49e891307c2) (w 0x108a308c8b111da 0x204457880111e6 0xb8416c838d11d2 0x1ac49d8a0b00c6)) (q (w 0x23f430888f706da 0x282c47488e091db 0x23861b683e107c6 0x14dc470855104e9) (w 0x23f430888f711da 0x1841ba83e28c23 0x25e400248ed826e 0x9141f348f386ea)))) (q (q (q (w 0x23de24c849d0a1a 0x96412089f900a9 0x22cc1b6853f04ae 0x4dc07e46118c22) (w 0xda430848b3822e 0x250e04580fc91fb 0x23f2071c0e3046d 0x1cda308c61107fe)) (q (w 0x65247ec791124e 0x4ec19040238046 0x91612283e8832b 0x127a4a2c475053d) (w 0x994544494b8356 0x7cc0f681d492b7 0xcbc1ff82a292bb 0x1eac25e87b092c3))) (q (q (w 0x7f4227850e92c7 0x1444a149678366 0x1a44bd494387ce 0x3f24b5c3e111c2) (w 0xcbc1f0496d800a 0x10e2197ca0b053e 0x1a2c1ee4971870a 0x94102822c92e7)) (q (w 0x25ac4584975800a 0x253c29f496b87c2 0x25844d1c29f12f3 0x26c609c88e89357) (w 0x20da4d9c5dd13f6 0xa8a4d5c9ab08ce 0x26ee1b6836912f2 0xcf411649ab9356)))))) (q (q (q (q (q (w 0x24f424e83e703e2 0x20c03049bd9162 0x24ca4e8c3e311c2 0x24ce505847f099a) (w 0x27561f089b107cd 0x924ecc83b074d 0x1a0e11682250d06 0xf724eec0f700c1)) (q (w 0x5a1eec3a70102 0x1ac4804017899e 0x27ac3f886d3010e 0x14402983e107ce) (w 0x1b4e4b082a31162 0x4f40bc822d0e9d 0xc141ee842300ce 0x1b4c4fd89d513a2))) (q (q (w 0x258400b86db09f6 0x119c16c82e10c22 0x1b1a00bc9ab1266 0x14341b686db1162) (w 0x5c4bc894487bb 0x5e4d5896107ba 0x894116822f11e9 0x19221eec97502de)) (q (w 0x13ee21782a31162 0x126c23181a90145 0x2024208832109c2 0x28e217865d0746) (w 0x35c24d81f100f5 0x197452284150a9a 0x25b203dc969085e 0x19bc02884e30272)))) (q (q (q (w 0x282c14f832f0932 0x11bc32e842f09f6 0x118e4e8838c81af 0x108c24e806b035d) (w 0x27ac19e83a70d9e 0x22c4028805307ce 0x127a0d7c3690546 0x259a19ec49903ea)) (q (w 0x14c23784eb03b2 0x76615182a10d0a 0x27540ec89210a7d 0x1844209897b07ce) (w 0x7664b0896b002e 0x7644b08017118d 0xa8c458894283b3 0x76423c82e11366))) (q (q (w 0x7664b0896b002e 0xb64051807b0845 0x35c24088e105c2 0x5c308865d09f6) (w 0x1d7203dc1d912c2 0x104c49e84e7137a 0x22c402883e1035e 0x92051c9610546)) (q (w 0x1f1c3a740d78102 0xb6405189fb01ae 0x1ec23c847b05c2 0x1ee0ec80170c22) (w 0x2742051c0d70f8d 0x282c17089fb082a 0x258403d89eb1162 0x258400b85370aca))))) (q (q (q (q (w 0x22e43ba40179376 0x1daa03dc7890f0a 0x104c4bd41af9172 0xf920ecc3e307ce) (w 0x4d41d442d9826a 0xb6609e82d88903 0x1daa270c0870049 0x1b0a271c76d097a)) (q (w 0xda429b44fb82ba 0x192600b855d0e12 0x25ec32ec06911d1 0x19be1b689d50bba) (w 0x1aea342c8cf0f31 0x1ac20f46c781ae 0x108c09e86ba883f 0x118c1a6874f12e6))) (q (q (w 0x27ec23b846b13aa 0x253c151829f06da 0x14dc29f851f0a42 0x184400b864912c2) (w 0x118e44c86a0802f 0x18c0328061125d 0x1b3e1ba80068c93 0x1236315848d0bd1)) (q (w 0xa3415086cf08ea 0xa822f4c37506da 0x23ac2f446cf88d6 0x19ec30488d88da7) (w 0x1fc63b089630a86 0x54407580c3044e 0x237c3f84899814a 0x148444c82d9044e)))) (q (q (q (w 0x184414686d30a6e 0x22c4367837506e2 0x11c417182e100a2 0xdb415185e90542) (w 0x18411686a280a3 0xcf4013802500ca 0xdb41ba88b100a2 0x1a028c6110a1a)) (q (w 0x5c45882a18fae 0x177407d800685c3 0x1232170c01705c2 0x11a450587d7051a) (w 0xb8600b82e108ce 0x1f24171c2570a7d 0x143a19ec051002e 0xb86170842f00a2))) (q (q (w 0xf8c19180f300a9 0x26e415045e987c2 0x5c02889071252 0x1b3c2be86228d9f) (w 0x1f5c31586e50c3e 0x14400b89291372 0x258c2a1461f85c2 0x172c0a680928c47)) (q (w 0x1b8c130859501a6 0x12a4130805a8d9f 0x79c36784bd0dce 0xcf619e861e80b7) (w 0x105407d8a8b1271 0x1fc6121849e8da7 0x3ec246489987ce 0x5c308828d0492)))))))) (q (q (q (q (q (q (q (w 0x941168634891b 0xc8c458c7d7004e 0x5c308848d128a 0x22641918710891b) (w 0x23661ef89509133 0xcf402888991162 0x123430880170c3e 0x22c62a68536891b)) (q (w 0x194121849d09e2 0x23643eb83e700c6 0xcf4246853f1132 0xb8402880170c22) (w 0xc8c47f42e18c3e 0x14dc02a855d0a3e 0x14400b825904ae 0x2562170c53f05c2))) (q (q (w 0x95c2f443238ac2 0x14400b853f05c2 0xd1c1aa8506802f 0xb860b781fc80a3) (w 0x150a19ec15d0e7d 0x13c6410848d89c6 0x17a62a184bd0eb5 0x5a308c35509dd)) (q (w 0x6ac179401792c2 0x1fce12b87f28c3f 0x13ee3a484fb0f19 0x28ba44cc06309d9) (w 0x24ac3a543db87b6 0x1eb447d87b291d7 0x23ee25e88ee91eb 0x169a47fc2650009)))) (q (q (q (w 0x2241d445a78642 0x2486002862a9203 0x50e1b684010285 0x132497c413088d) (w 0x100445749339272 0x24f42008a06927b 0xea416f83a49287 0x2516059802485bf)) (q (w 0xba326c64d0cf9 0x10434985ed8bda 0x29cc1dc89e48cfb 0x25c12a821a92a3) (w 0x130c2a382611322 0x1ab4371870f10aa 0x204c331885710a6 0x14fa387c5150cc2))) (q (q (w 0x23e61ff8a7311f2 0x1e243a2815d0e1d 0x5c331885711f2 0x57425184a70a2a) (w 0x1c3e2be874514ca 0x16542c8812714d5 0x704254864f0ca6 0x12a401d804892c3)) (q (w 0x258201dc5950c9e 0x2154263803b04c2 0x19b42bf86611026 0x19a43f38835005a) (w 0x10e41498a65063a 0x57428a866310a6 0x12a42b3864e8077 0x23e401d878a8093))))) (q (q (q (q (w 0x145400b866310ae 0x1d1c532815d0946 0x1c4c37386b10f52 0x704338464f8e1e) (w 0xa3449f80168383 0x70c093842a8ce3 0x1042c586030f82 0x24fe18183348e1f)) (q (w 0x11223e4c2f30f91 0x1524b0c021003e 0xc7c21a49678356 0x198c42981c0863f) (w 0x11120e0c66d0afe 0x59e0b3896b8992 0x77c21683150869 0x15dc3318853029e))) (q (q (w 0x1c743e441df8cd6 0x1b92216c25d0eca 0x1f240d582571126 0x91c07989668dcb) (w 0x17fc0e149678492 0x259c38e88a692e7 0xee241803a914f 0x70c14c83190869)) (q (w 0x109409385950bfe 0x100c19a4967884e 0x25e6255830306c6 0x21d44b089870075) (w 0x19ac42987e70aee 0xee28a86630cd2 0x204c2a3825d114d 0xec28a86610eca)))) (q (q (q (w 0xee255801712f2 0x1cec02a82590a7d 0xfdc1fc870f036a 0x21e4264896707d6) (w 0x1be436486910a86 0x19ac42988130aee 0x1cfc28986630cc2 0x5c4bc82c70076)) (q (w 0xee327847f0956 0x151c12e88a70ed5 0x25e428986611026 0x11fc01d84ab002e) (w 0xff419a403b8c9e 0x12b41818363053a 0x266472809887ef 0x1d3a1feca650e75))) (q (q (w 0x95c28e81790456 0x1540408423083e 0x8f40ed83e30d3e 0x29cc1dc89e5023a) (w 0x5c29f838b13fe 0xfdc1b683ff0956 0xee23f864f0076 0x10a20bcc4010fa1)) (q (w 0x8ae3e081c3028e 0xfde13382651241 0x512214c1c30849 0x110a0a2c7c10386) (w 0x512256c4c70566 0x516020858b0c06 0x193e20881ad0009 0xc1426882450939)))))) (q (q (q (q (q (w 0x91613382651242 0x1a4607c8a2f1279 0x99c2868ab11241 0x1d7c453824504ca) (w 0xec23f801712f2 0x1bf430f88f6848b 0x994490830509a2 0x9143af88a7027e)) (q (w 0x11fc01d801712f2 0x8aa122c03b0ee2 0x162c19c822b8c02 0x187e4df8339884a) (w 0x62c14989bf0fa9 0x1c6c37786b911d6 0x18642bb878f11e2 0x12f42a1867b0cfe))) (q (q (w 0xec3d682450f66 0x150c41688f88e1f 0x5c3a5870f02ba 0x1eb412287b3097a) (w 0x1abc3b842458076 0x12dc17984fd0076 0x240c32f403b848a 0x55e0ea889302ae)) (q (w 0x91628683d91295 0x18aa1ecc0650611 0xdfa387c1ab1126 0xdb41c547d1842e) (w 0x55c44986508fab 0x1f2412b820b0356 0x12ac12281578956 0x95c474424585e6)))) (q (q (q (w 0x29cc181816b13ba 0xffc45783e10a7e 0x5ae255801706da 0x2112328c2570e1d) (w 0x261c3b28999137e 0x21e426487630e1f 0xbcc0da85430a8e 0x21d44b08245105b)) (q (w 0x19a43f3866310a6 0x19ac2bb86611026 0x190c3c442458a26 0x9161f582450ef6) (w 0x195c321c8b90cbd 0x55e0ab804d06e2 0x230448181bf0e1d 0x198c42988750ec6))) (q (q (w 0x15dc33487e712c2 0x150c26488790cd6 0x144c33088130a8e 0x151c0ab842d0993) (w 0x144c33088871026 0x240c10b881e885b 0x1ec3b18657852e 0x9140ab842d06e2)) (q (w 0x5ac2898661110e 0x1f14372407b88ea 0x1ee01d807b0ed6 0x55e12b81ab0499) (w 0x1dac43a89611059 0x1f9c409857702ae 0x19a4330866b10a6 0xffc1eb85130cc6))))) (q (q (q (q (w 0x13fc29b416b85e6 0x229c122c303066a 0x12ac00b854704ba 0x10b628986611026) (w 0x13243b246e582d6 0x28a264c4750dca 0x95c2a3874f04ba 0x1984409893f00aa)) (q (w 0x29cc27f811d0a26 0x5c264853f0a6e 0x28e23a816b0956 0x5ac051842d0ed5) (w 0xf5c0ab40a388ea 0x28c03d415785e6 0x134315407b8076 0x1ec3b8865105e6))) (q (q (w 0x12ac0ab88c48147 0x12ac00b8157048a 0x1ee03d80a30ee2 0x1642051c1e10625) (w 0x12a44a0865307f2 0x55e46081bf1332 0x25041fc826101a5 0x151c25384c50986)) (q (w 0x34e47888c10a86 0x5ae3bd88dd0ef9 0x1c4c3c581571205 0x198c42988dd10ea) (w 0x204c0b5866b0aee 0x34c3c441578cc2 0x204c0b581570f52 0x144c331866110a6)))) (q (q (q (w 0x1f04509843481a7 0x21e4130825f00b6 0x258414885470a86 0x198c42b885310ea) (w 0x198440986690fce 0x15dc4c3866d0afe 0x1b3a02dc5130cd6 0x151c2a1825f0986)) (q (w 0x261c02d87a90316 0x204c2bb857f02d6 0x1984335866d10a6 0x23c18585130cc6) (w 0x14fc53982510e22 0xffc35784fd002e 0x13c423a817d01a6 0x28a02dc07b0076))) (q (q (w 0xfe446585af0bf6 0xaa438d86b906f6 0x23c421a88f5094e 0x186430489370c96) (w 0x191c469867b0cf2 0xf243c7829711ba 0x12f401d84750f02 0x1ec02d87b30f5a)) (q (w 0x16e1b688368077 0x1bd201dc07b0076 0x29ca03dc36109a6 0xbfc30a81150bba) (w 0xc1c051c6db0a6e 0x69c12340d387fe 0x5ae40d858882af 0x110a0d3c1f30491))))))) (q (q (q (q (q (q (w 0x8aa0f0c4bf0c3e 0xa4c29742458b16 0xc4e37986bd11a2 0xd8629d84fd0a7d) (w 0x15ca216c979114d 0x1c7c3da818b0626 0x145433188530d7a 0x1d3453288d1063a)) (q (w 0x9740e043138f76 0xc4c241842d0092 0x2344532831d0526 0x214c33886f30d7a) (w 0x15dc3c889bf0cc6 0x11fc3a685150cd6 0xec3b9803b0f76 0xcec4cf802e8093))) (q (q (w 0x60421c84450d26 0x32c09681dd0306 0x239418b842b01a2 0xee439b814f14b6) (w 0xe2c04782510f3a 0xffc1c8836113fe 0x19c4024837706da 0x221c42685770afe)) (q (w 0x19ac33688530fce 0x145433186690cc2 0x1d343d786f30e3e 0xec3dd847f058e) (w 0x207c04a88408093 0x6fc46585730b0e 0x15dc46089bf1332 0x19a433588530bf2)))) (q (q (q (w 0xa5c48185130cc6 0x1bcc35e871f0f22 0x1e0c0be87af0f76 0x12601d804908ea) (w 0x16a051c3ff0145 0x5c3b98711127e 0xd8405184fd09fe 0xee01d804907fe)) (q (w 0x2152024c4a102f1 0x159429d40a392c6 0x1594202868e8303 0x95c3b741838076) (w 0x60e01d82f30306 0x6060c1803b0301 0x159429b828b0edd 0x28c0c081830076))) (q (q (w 0xee41c540a38076 0xec05187b68303 0x100c38885388147 0x7060d588928307) (w 0xe343ea89e50bb9 0x10dc03684348627 0xd86145853a8677 0xa3a216c295080a)) (q (w 0xec3dc428f8bca 0x2d4012403b8146 0x128620785548147 0x14407864300fd) (w 0x132613684a1125e 0x1a8a27ec8d91551 0x161e13484ff84da 0xc1427e85af84d6))))) (q (q (q (q (w 0x133c0d5849b093a 0x24ec31e44fd8076 0x17741ea89068bbb 0x24bc2aa8557082a) (w 0xec26784fd0abe 0x13f4179890689fb 0x219444944fd8076 0xea2eec50d01f6)) (q (w 0x133c2aa45e58abe 0x18564748a728bf7 0x240227ec4ab09f9 0x4ec09b83e905be) (w 0x9bc2ab462b881e 0x18ac2d3464389ba 0x12844978aa909ba 0x241a323c371081e))) (q (q (w 0x243a27ac55509ea 0x16cc32f465192da 0x137403f8005101e 0x22e43b1465f8976) (w 0x221c338c76b0ece 0x179432385130cc2 0x13740ca46938076 0x128416f892f1552)) (q (w 0x228c4e2419586e2 0x1cec08581231006 0x1db43b3863d0eca 0x1a64368876b0dfe) (w 0x19a43f386631032 0x19b42bf8661110e 0x2aa426e825d0a26 0x6d423a80d30aaa)))) (q (q (q (w 0x65427e84f505e6 0xec2f287ef0d26 0x541bc82448217 0x23c440184a71146) (w 0xff439d8971137e 0x1dac3b687670eca 0x206442986990da2 0x19a43f3866310ae)) (q (w 0x15dc4c38661110e 0x103c06985130cd6 0x1a4c16384750216 0x42e01d85e509fa) (w 0x191a16fc5e501a5 0x1a8a0cac40f032a 0x9ac134826d125e 0x42c2f2803b1552))) (q (q (w 0x2564264855687fb 0x104c0ca810b0cbe 0x221c33487e7082a 0x17941fe85130cc2) (w 0xde411544a18076 0x257c14980150ad6 0x57421c802d1006 0x1ac43c587470f2e)) (q (w 0x206442987a90dce 0x1f9c41a866310ae 0x261c33088870cd2 0xb6289866b0aee) (w 0x228c4bf81e10489 0x1b743a088f1137e 0x7863ca87850d4a 0x10e40a683150cf9)))))) (q (q (q (q (q (w 0xcf421384250316 0x18040c5858a848b 0x109c21281090386 0x914478837d1006) (w 0x221c331881910a6 0x19ac2bb89870cc2 0xe5a084c4630a26 0x62c47881d70c3e)) (q (w 0x424371878900fe 0x198c42981e108c6 0x198444386690fce 0x144c3358577130e) (w 0x256449c80128213 0x1054209810907d6 0x12841638475005a 0x42c27e82df07fa))) (q (q (w 0xb601d85e5032a 0x9bc084c92f1241 0x13742ab410b84e2 0x9162af85fa83c3) (w 0x7cc37e83d50db5 0xb7e016877083e7 0x422024c3050091 0x157c2ac826b04da)) (q (w 0xff613588828213 0xb416f81090dda 0x1854457402d8076 0x29cc09b88e88077) (w 0xc941f44109915e 0x118e470803a85bf 0x3a223ac4ed0ab5 0x1b02250c1310276)))) (q (q (q (w 0x19c27644c986a6 0xc6c18f44fd80d2 0x1796138863c863f 0x1f1a2fdc9510fa9) (w 0x185629b854f004a 0x4541ee854f0a75 0xa5424783e501e2 0x156a078c4e50c2a)) (q (w 0x1a4491454f84de 0x1e3446687328c2b 0x191e016876e8c3f 0x197e1ba89131131) (w 0xc2233ec3ff0075 0x23343934693869e 0x27741f146c18eca 0xf8434383e88d9f))) (q (q (w 0x156426482c08d0f 0xffc34444c98aaa 0x12f43c846e586da 0x22434346e78f16) (w 0x2261b883a50746 0x18ac16881fb0b4d 0x147c2ac84c90aaa 0x185416040898112)) (q (w 0x1dfa168c5590aaa 0x191a1d1c78d116a 0x1d8a044c3710112 0x13263b387650fba) (w 0x1b6c15784e311dd 0x13241f587670ec6 0x191c23e85630ee6 0x18ae238876e8993))))) (q (q (q (q (w 0x236a264c6470992 0xfac3b28763070a 0xdc423e85630d12 0x191c264862b0c8e) (w 0x11cc3b744c98ed6 0x1aea264c6470992 0x1a4c1f4462b817a 0x3841e0468786ea)) (q (w 0x149407140e18a56 0x4dc34380a501c2 0x179413983830262 0xe427a8403080a) (w 0x11c428d82450fde 0x15e42ae855903f6 0x1a1a052c6470992 0x2943b7408b8116))) (q (q (w 0x14dc24783e4814b 0x8a070c55d0af2 0x814002810d039e 0x10140fd84e50d1e) (w 0x197c1f4402385e6 0xb04045834f1166 0x11cc2bc84030046 0x8c42ae855904e2)) (q (w 0x3c425c40238c8e 0x14ec1ba894f03a6 0x15e401186890a6e 0x11cc23b80890aba) (w 0xa1c2d940238c8e 0x1e643bf878d052e 0x4dc07083eb0f56 0x22401182d104e6)))) (q (q (q (w 0x12ec052847708e6 0x15e42ae855903f6 0x19ba011c6470992 0xe2c0898017052a) (w 0xffc28f838d115e 0x191c011836d0e12 0x1d443ee87548047 0x1d9449387268113)) (q (w 0x38611a852c814b 0xef429640e3876a 0x44e138880e81e3 0x4dc09d890107d1) (w 0x4c61b883b10b4e 0x1d1439880090ef5 0xb0611a8528850f 0x156449784dd0261))) (q (q (w 0x17943a741318aaa 0x15742ac81fb125e 0xbaa168c76f0af2 0x22841a583430326) (w 0xa8c1f2884f0782 0x12d408a85290a4e 0x158c29b853b05fe 0x142c33383648327)) (q (w 0xbfc29c81cb0707 0x123e201840505e6 0x7ec0fc80c30459 0x199c279808b00ce) (w 0xbfc29c81cb0a06 0x64c201840505e6 0x158c011874f1302 0x123c344408b85a2))))))))) (q (q (q (q (q (q (q (q (w 0x8c04583711096 0x5ec0cc408b8ac6 0x14a4293823705ca 0x140c269850b039e) (w 0x14e4179848f0396 0x5ee2b186db0956 0x123c0bd83bd0a4d 0x2920bdc5630db6)) (q (w 0x1b6c1f5817b1302 0x1dbc01185630116 0x22e11a80f08047 0x2962af810b14c5) (w 0x155453184dd0bc9 0x1dcc3a7855f0fde 0x145c330881311ba 0x8c3b587710eda))) (q (q (w 0x151c130815a81e3 0x204c4438397008a 0x1d9c3b985170cc2 0x1a6437f876b0ee2) (w 0x3c601180f1048a 0x109a085c0230f6d 0x3c4085417b828e 0xc60e9803081e3)) (q (w 0x1d2085c3ff0fa9 0xdac2a2407582ea 0x1be1b7806e8327 0x1ea0e7c6d30099) (w 0xfb4212407b809e 0xb4609f88ec83f3 0x1a6a172c3890cdd 0x19c22c438987f2)))) (q (q (q (w 0x1136190844c88b3 0x2232247c3ff0bf5 0x261c0a244c98566 0x564158014828b) (w 0x1162095c00d0255 0x15dc44b4459827e 0x11c41de88b689e7 0x158c23982c089eb)) (q (w 0x14960ff89a08583 0x220a2a2c9850e9d 0x104c20a863d128e 0x1cec4bf89c68b4f) (w 0x98412f86190c12 0x1324147867b0d96 0x1db412885430e9e 0xfac36d853b09c6))) (q (q (w 0x1b4404a8927029e 0xe242b186ff0d32 0xa3e3b287670ee6 0x1f74271c8530be1) (w 0x19c43b18613052e 0x169c14787270a8a 0x3c43b387650ac6 0xa3e23b86be81e3)) (q (w 0x22e43ee84e30c25 0x1dba271c77f052e 0x15840f040f181e2 0x1516461873683c3) (w 0x140a078c0f10ed5 0x220a196c509065a 0x3c43b841f383e6 0x169e117888081e3))))) (q (q (q (q (w 0x8b22f8c26f03c1 0x14e2174c22705d2 0x100c202871105fe 0x3c42fdc5630d5e) (w 0x11dc07046478a22 0x3ec54540e1877a 0x60c29b465f80c6 0x1c5c375833a8307)) (q (w 0xcee30489f50c32 0xe8c337c28f0eb9 0x228c2b5822a8747 0x13ec14c82931006) (w 0x1d2438b86eb0d6a 0x162431b87fd110e 0x8ae45a83a30e92 0x1cca1d1c55d09c5))) (q (q (w 0x86c4c284e3812a 0x162432085db0eba 0xe8c337874902ba 0x8ac1f5853b04a2) (w 0x18c42ae87ab0f62 0x9fa115c78d0676 0xcee30485ab0baa 0x128c323822b0f31)) (q (w 0x3c42ae8183085a 0x191c3c6422b8a22 0x11dc04587328747 0x222c45c877f0676) (w 0x22e0be87170d6a 0xb64061816f1265 0x8941de82f30606 0x14b438e88a7044e)))) (q (q (q (w 0x11dc12e875d0462 0xc5c12981448187 0x384399814f1212 0xb1c0618549098e) (w 0x1bac35a851101e2 0x8ac3d587b9008a 0x6fc50240c38c8e 0x10d43fd88d705a6)) (q (w 0x185c42988190bf2 0xe5c14b89990c26 0x1ec406188cf0efe 0x178c318867b11ba) (w 0x1ad43dc817d0116 0xe8c1c487ab0e2e 0x279a045c6470456 0x8cc005822902ca))) (q (q (w 0x15ac399875d0b0a 0xe6414980950152 0x222c21c895f002a 0x186430485bf0baa) (w 0x57438b86eb0d6a 0xbcc18182a08017 0x151c12e871d114e 0x2c33d88dd0f62)) (q (w 0x1fea005c7b90f56 0x57400588b9018a 0x3c43d5808b0e92 0xe8c11586470a22) (w 0x1c603886f88017 0x1a9a045c1470855 0x1e62061c29702ba 0x109a005c6470016)))))) (q (q (q (q (q (w 0x9b42ac40c58296 0x28bc0d8414b882a 0xc8431d86a28363 0x9c114422b840a) (w 0x1e411442a1804a 0x1c4418187d685b3 0x10b40c1433b8a6a 0x93432785dc8747)) (q (w 0x1c07d833b1066 0x2c1b8850f0746 0x131e4668724885b 0x13ee29f83350e21) (w 0x20da178c26505e1 0x10b4005858586e2 0xfa41df83e2885b 0x10b6216876e877f))) (q (q (w 0x237a2eec2311485 0x11dc071462b8c56 0xbb4194821281c7 0x17a43ac421385de) (w 0x11de2b186ca85db 0x83231dc5fb0859 0x1406285850103de 0x25d20d3c1a70499)) (q (w 0xbcc1ea807b04ea 0x103421685630db6 0x2c31d80230822 0x1d8c061873a8047) (w 0x1dcc246867b0eca 0x2c2b184771096 0x1d3c011863b085a 0x5bc0ce40238c76)))) (q (q (q (w 0xb640c4407b8412 0xea2061c0b90466 0x149a0c4c029004a 0x10b42b081950262) (w 0x2e0058023081e 0x149a098c949050d 0x25f20caca5308fa 0x71c44942d983a2)) (q (w 0x10b611882f087ab 0x1c11c84030099 0x8c44b2463b885e 0x14fc3f883e48c8f) (w 0x192445384b10606 0x143a327c00b009a 0xf6e32782f307b6 0xf6a327c04d000d))) (q (q (w 0x1921edc00b0c76 0x2439b466f809a 0x19c63c887830e9a 0x3ec0268a2f05e5) (w 0x117a1edc3db00ca 0xf6a343c0270052 0x148411443db8bf6 0x9c03083a304ee)) (q (w 0x143c48880250c92 0x13ba013c9f10d0e 0x9c00544ef83f6 0x2c31d802787b6) (w 0x19261ba86868c77 0x1d2211cc2df0471 0x1dfc3fd82df82ba 0x1e341be860b0fc2))))) (q (q (q (q (w 0x234173808f0d0f 0x88e230822302e6 0x2cc34384e30f19 0x113c271c5210452) (w 0x9dc111846d08d6 0x1c44449896f0306 0x10bc035806907b6 0x1341b4832507d6)) (q (w 0xfa41a5834f061e 0x1434005806501f6 0x132013c63b004e 0x9a11cc0fb0472) (w 0x12bc24d40278bf6 0x15143c843258356 0x7bc0f5845c87b7 0x6c60d8824e83df))) (q (q (w 0x19da22ec3970f31 0x27c4013850f06e2 0x148603381b0895f 0x18440fa887b00c5) (w 0x18c0f8887a8a8b 0x15162a2870508c2 0x151403c84ef08c1 0xda4111827689df)) (q (w 0x3ec49981b107d6 0x1ac1a3835500ca 0x10bc286802709de 0x1d72111c00b095e) (w 0x23408e80a70186 0x108c07d83a1034e 0x11541a880290e0a 0x12bc28680270446)))) (q (q (q (w 0x138c0c140a78016 0xbcc12b889312de 0x107c1f5846d089e 0x10bc2358007004e) (w 0x107c49984af0016 0x29c003875d004e 0x103447f85a88307 0x113c003875d0306)) (q (w 0x2c2578027014e 0x4fc29040a78bf6 0x12bc21780a701f2 0x15e2013c00b004e) (w 0x9ac2cb40a789d2 0x60c05380048307 0x29e003800b004e 0x14135855d0e29))) (q (q (w 0x104c00581a7800e 0x1c12053c027014e 0xc8c497822389aa 0x2c05384650ac2) (w 0x15740a540a7804e 0x88a053c027014e 0x104c435422388ca 0xdb40ec8a7284ef)) (q (w 0xda643d870883b3 0xffc29d80030401 0x7ec1b4820186da 0xc08541fb83ea) (w 0x7ee0fd80038776 0x7ec2ab826b0e11 0xda64db801683f7 0x154c1d0c137077d))))))) (q (q (q (q (q (q (w 0x14100427384e6 0x13b42aa84150006 0x1b92001c1fb01a6 0x1272001c0030826) (w 0x1c220fdca0b136e 0x7f2001c0030746 0x250a0d4c1a9040e 0x1574001420186da)) (q (w 0x9dc11c80068007 0x81e2ae800306da 0xc10384d50fed 0x9de2ae8556840f) (w 0x105420981a70005 0xc8c11141a7840e 0x81c2098415034e 0x157438441a78006))) (q (q (w 0xe842ad41a7834e 0x88e4ab8704840f 0xc191c36d0fbd 0x26c0034003834e) (w 0xf141ff836d0722 0x88a0d3c10b0006 0x10540d384d50abe 0xffc32741a78826)) (q (w 0x1a441154223834e 0x60c553826909d2 0x14140e983d48743 0xd2c23081770416) (w 0x19407d83e90686 0x19bc382836d0802 0x13542ad826d0e0a 0x69c0c183a10446)))) (q (q (q (w 0x18c458870482ef 0x26e44db83ff0fae 0xcbc0bb8413082a 0xe2a0bbc36d02ee) (w 0x18c07d81d90d2e 0x2254001836d07fe 0x5dc1b484150826 0x156c19388ac834f)) (q (w 0x134287844b07b2 0xdb40e9c3e107c6 0x10cc1ff81a702ee 0x5de3b7832307fe) (w 0x13ac0b882bf08c1 0x7662af80d2834f 0x4242ad417782ee 0x81e03482068447))) (q (q (w 0xcbc4b483ff0211 0xdb420781d28213 0x88e207822283a7 0x88c228848108c5) (w 0xf841f18a0b03a6 0xffc0bb840f06da 0x1c141ff866e83a7 0x88e20781830fca)) (q (w 0x13a411cc2390311 0x74c207836d0446 0xcbc33e41d382ee 0x103c1b682070447) (w 0x802103c1d302ee 0xe941d7869300a6 0xf8c505803b026a 0x5dc207836d07c2))))) (q (q (q (q (w 0xee1ff820703a6 0x113207bc0f7077d 0x103c0c180490fca 0x422024c4df085e) (w 0x5dc207804906da 0xcc429d403b8076 0x16e01d805a8093 0x82c0cf81d10a09)) (q (w 0x4d634284428213 0x14fa0bbc35910ed 0x12c424e83e70486 0xdb428788a711b2) (w 0x67e2a6855107fe 0x1e64289839d0cc1 0x103c0e9c77f0f56 0x76400187b70076))) (q (q (w 0x8061b682228077 0x81e1ff84b305c5 0x16e02d803b02f2 0xdb41ff86cf0401) (w 0x282201dc05b0076 0x123c1f3405b86da 0x5e61b6829d064e 0x5e418487d700c5)) (q (w 0x65a0bcc4130076 0x8b43ae419788de 0x29d443d80d703e2 0x95c12c829d0286) (w 0x9ac01d853f0e22 0x444539414382f2 0x2252088c36d0716 0x50e20a84130286)))) (q (q (q (w 0x5e623d803505d5 0x10920a1c1430edd 0x50a100c31b062a 0x24a4088414387fe) (w 0xec02683e301e6 0x4461ff814306da 0x16a0a1c26b02ad 0xefa02dc36d0302)) (q (w 0x4443b741818696 0x67e0cf83a28223 0x1544002816f0351 0x14dc08e81db04b6) (w 0x143c24984910a7e 0x1b5c18781790e9e 0xee40cf89d50fbe 0xdb41ff810b14ea))) (q (q (w 0x103c088803b0006 0x1aaa0bcc4150826 0x16c01d41a984de 0x179a02dc3ff02f2) (w 0x3f20bcc111033e 0x179a07ec055040e 0xa7408880fd01e6 0xffc1f1805b0076)) (q (w 0x3f6030836d02f2 0x19b42bf88e50e65 0x14fc0ff82510a26 0xf9c24b849103fa) (w 0x9bc1b683dd02de 0x103c1ff806f13e2 0x104c20a800509ce 0xee01d811101fa)))))) (q (q (q (q (q (w 0x198c42982df0871 0x16c146803b0a26 0x197c3a780030f6e 0x104c07e8415000a) (w 0x153c3a740038222 0x1b3c0e788f309ce 0x3f4088836d07fe 0x82417040038006)) (q (w 0xe0ec80028077 0x66202dc4670059 0x156a037c1710066 0x6041f440fd84da) (w 0x3de07b86508223 0x14cc03180fb0491 0x1e620b7c26b0aae 0x2a430f41798732))) (q (q (w 0x1d74178822d045e 0x1edc289866b109a 0x93c0f88479113a 0x231419a83df057e) (w 0x103c209816f002e 0x5e13583670006 0x21ec15f81f108c1 0x9ac209840f00c6)) (q (w 0x23043bf4017802e 0xbcc1eb87f282df 0x60400b88368303 0x4d200bc26b1222) (w 0x144c3d586690fce 0x5c25d84eb0f6e 0x71c0d94017881e 0x5e00b876e826b)))) (q (q (q (w 0x1ba20c0c46f152d 0x560ae801506f2 0xce400a81810e91 0x257c4fa818b054a) (w 0x1bac35a87b108ba 0x221c2bb89870f1a 0x19ac429881910ae 0x75c28986630cc2)) (q (w 0x13ac00b82c7081e 0x1d720cfc7b70006 0x5439987490b4e 0x62c19c81450152) (w 0x27d44af83991006 0x1e643d887ab08ba 0x9ac3c686eb0d6a 0x215c40c885303ae))) (q (q (w 0x261c33088870cc6 0x56289866b0aee 0x5c16380030ede 0x5e3db840f033e) (w 0x198444388cf072d 0x29c3b741458a26 0x5e00b8003033f 0x240a0d3c469034d)) (q (w 0x1dc40d9c763070a 0x69c1fe80030eca 0x69e20780170826 0x7f40e885510a05) (w 0x58e26e816312fa 0x9bc01d81350a09 0x6640cb823b05ba 0x5c40c0816300de))))) (q (q (q (q (w 0x1a0a01dc4dd0412 0xec3a7817504de 0x5c0d3805b07fa 0x16e1fe80168077) (w 0x157c19681ed1105 0xec01684dd0826 0x70c045402d802e 0x1042c586030f82)) (q (w 0x75c4df88f10316 0x285440c882b10a6 0x1dac44383970566 0x19843358577130e) (w 0x1d9401682c70cc6 0x1db4001803b00b6 0xc02d80f10a2e 0x16c3b3803b081e))) (q (q (w 0xb6c452402d881e 0x7b442f8461065a 0x7842b0846503ee 0x5c26e802d0016) (w 0x1dba00bc4130006 0x7ca016c0170cbe 0x5c01684e70abe 0xb600e8638802f)) (q (w 0x105401dc22b0c79 0x1dba00bc0170826 0x10600b88270306 0x5202dc4dd0fd9) (w 0xc1ca8145058e 0x1dbc3db865f0082 0x1d7200ac01700b6 0x187a020c01700b6)))) (q (q (q (w 0x19ac42687990172 0x87c11680a90a2e 0xc02d8041154e 0x5c00a806700d6) (w 0x5c02d876f04d6 0x5c02d87b6802b 0x13ac2bc4015802a 0x5c00180150016)) (q (w 0x10614b8780802b 0x16e00b88270eb9 0x13a411580f90361 0x5402d8aa704d2) (w 0x247c36e405b802e 0x1dba037c021003a 0x16e00b882700b6 0x157c0a587ef00fd))) (q (q (w 0x1fbc351407f8f56 0x5c3ae855f0296 0x1daa045c74f002a 0x1fe00a801700fe) (w 0x2a9c1348a6309d9 0x4d644d847481e3 0x3c409a85e514c5 0xbba078c017002a)) (q (w 0x8bc06c80dd08f6 0x10c11680a90c3e 0x16cc222877f02ca 0x1f9c42682690006) (w 0xd2428b86690cd6 0x1fc55384bb06a6 0x5c02d80f10fde 0x3c43f7876f0116)))))))) (q (q (q (q (q (q (q (w 0x16e02d808b002e 0x1e6453187ef0225 0x22c00a801700b6 0x5c05287b680b7) (w 0x16e02d807f8116 0x1f2429881ab0939 0x54351408b922a 0xc14489808a814b)) (q (w 0x16c2aa80a50117 0x702052c01701fa 0x1841ba87c90676 0x5c00a85590d46) (w 0x294272801509fe 0x3e41f240a580b6 0x229c11582f30606 0x3661348aad0e3a))) (q (q (w 0x22e272808b0aa9 0x5400b80d90149 0x5444a40a580b6 0x376122876e81b3) (w 0x16e02d80a5002e 0x16c1b880170471 0x95c4498188814b 0x3c61b887c90356)) (q (w 0x1dba07cc0050311 0x29600b8a63014a 0x4ec09b811100b9 0xdc407c80a506e2) (w 0x29600b805b002a 0x16c05280f101b9 0x2d403240a5802e 0x1d4a05ac2bd00ba)))) (q (q (q (w 0x1454335884d098e 0x1740548003016a 0x17602d80a5057a 0xaf402e88690ffd) (w 0x176052805b002a 0x16a05ac8bb0efd 0x1dba02dc05d0b0a 0x5c3f7805b0116)) (q (w 0x36202dc07f014a 0x5c2ae886b104e 0x176001805b0016 0x21ac053801504e5) (w 0xc005857909be 0x15742ac805d04e2 0x182001c01700b6 0xe02e800306ea))) (q (q (w 0x156200ac2db08c1 0x1043c7401784d2 0x16e2d580ca8083 0x8340f481ed048d) (w 0x1074001842280bb 0x10dc25d81bc80ff 0x18e41cc408b888a 0x1dfc4d7878c814b)) (q (w 0x83a065c3bd0776 0x5cc3ed846d01b6 0x3843bf40d9950a 0x36e1f687ab0fba) (w 0x232a06ec46d0a51 0x215c10d856704aa 0x3161f880c481c3 0x3c615482ad0f85))))) (q (q (q (q (w 0x20407cca1f0ff1 0x2061b5838f0142 0x2e41d6836b01f1 0x3e638882488143) (w 0x1c1207ec9250e59 0x446030806300ca 0x44e1b280530419 0x4d617c84bf090d)) (q (w 0x117a09bc3330719 0x4ac2a141458cea 0x52e43e87788257 0xddc3948763004e) (w 0x5c642f877e82c7 0x1ca40b180030295 0x7320a5c171076a 0xa9a089c32d0226))) (q (q (w 0x5c62fb888b13c2 0x1f720c0c0050541 0x8cc0c0418987da 0x1abc279867e8303) (w 0x8b412e82750a8e 0xc8410288390ac6 0x4c0c0861d029e 0x1400386a3000a)) (q (w 0x4e2d68398800f 0x60600385131241 0x18d20d3c2950a7d 0xc84102854711ce) (w 0x6043308813000a 0x5260a48092800b 0x16002803b1071 0x14bc087896b0b31)))) (q (q (q (w 0x16744098a708077 0x29c20c0c62f0c5a 0x84a0dec8130b36 0xaec23584950de2) (w 0xd542ac41c1875a 0x120e7c6150aae 0x79c2a341d184e2 0x4cc0a941d98a86)) (q (w 0xcc4d280b90e02 0x15ac142837e8267 0x198c2ce883082a7 0x177a0edc6611026) (w 0x243c241e1885e 0x7c639687410eee 0x120f9c42f1445 0x7ca0fbc4d909ae))) (q (q (w 0xf120f9c17308d2 0x7f61c9839106d6 0x18403280630009 0xe9415d83c680cb) (w 0xdd403242058752 0x82e3458064840f 0x192107c04d00c9 0x1064002409d813a)) (q (w 0x87e49387328427 0x1e62111c78d07d6 0x1e341f5877f0fba 0x249c392422b8f56) (w 0x8ee15a828f0473 0x37429382350781 0xfac11d822b08da 0x292c1c0422b8f1a)))))) (q (q (q (q (q (w 0x88a11dc095029e 0x8e2111c22b14aa 0x11dc3a98a5508ee 0x88c23b87528457) (w 0x8e41608222848b 0x9141f5822308ee 0x88c2b1875c8447 0x36611a80d88473)) (q (w 0x158c3d180db0f31 0x1e3406c80a70446 0x88c2b18239085a 0x237440288b881b3) (w 0x53c0c084268473 0x23f410f87870e56 0x15742b183eb01b2 0x36605382230a6a))) (q (q (w 0x60611185630f19 0x2d633d86090169 0x151c3ae825d0415 0x38c05ac7b9016a) (w 0x15742b183eb046a 0x87c0c080d90446 0x604111856307d6 0x38e12e858081b3)) (q (w 0x1c442b184070d5d 0x82e1328a928303 0x127a10fc37300c9 0x88e286849b069e) (w 0xa4418e829301c1 0x214c42b85890872 0x95452040e182ba 0x12122c2910436)))) (q (q (q (w 0x1412138c4d109a6 0x1ec0cb82dd05b2 0x118415c80050412 0x66a03dc17308d2) (w 0xd1401b810912fa 0x118405e80b300f6 0x1f6c09d8817004a 0x1ee0b9846912ca)) (q (w 0xd7c28282bd06c9 0x25f416c819100a6 0x15a40cc410988d2 0x11a40fb84610212) (w 0x15fc01b825d02e6 0x8c43dd85190cda 0x42603d822f0e6e 0x42409dc2670ee5))) (q (q (w 0x1413287728213 0x5cc08482b90276 0x1e74054891e8213 0x118415287bb017a) (w 0x8c401280bb102e 0x11a4084822d00f6 0xd1443740bd82e6 0xd5403f4109857e)) (q (w 0x14dc20585388277 0x65e35b83cc8323 0x96a0a2c14508b5 0x101c195850101b2) (w 0x6662b1812100a6 0x136403085c501ed 0xc01189b503ee 0xedc40e82db0322))))) (q (q (q (q (w 0x142c28186670706 0x66402a87110396 0x14e4090850d0a4e 0x143a030c5630a6e) (w 0x64400180230c92 0x1540e58383076e 0x14e409085270332 0x8e03085630a6e)) (q (w 0x12f42a5864d0911 0x1434498806480c3 0xed44c48109028a 0x45c11b85270a52) (w 0x158c294802305fe 0x4260a5877481ef 0x14220a2c95b0491 0xa8c1734015802a))) (q (q (w 0x52a0ccc2a50297 0x884046414b89ee 0x1b7c230850d0222 0x2ec012414b8296) (w 0x14240fb8141004b 0x155a05dc14b05b6 0x209c44f8005027e 0xe5a0a5c64309aa)) (q (w 0x222c2bb80fd0332 0x13dc2a5867b0cfe 0x97410e80150976 0x106c3b980bb0782) (w 0xfac25a83c10296 0x149c08f811b0736 0x14a407b81451302 0xc417f81170ac6)))) (q (q (q (w 0x8c25584b705e6 0x1d940048726802b 0x541d881090e76 0xc407b8981028a) (w 0x45c25b839b0956 0x158c293802305fe 0x1d8c45a8764802b 0x3de49387308177)) (q (w 0x1e2a084c8b502c5 0x684084878900c2 0x2ec124824d04ba 0x5ac1ed40618ce2) (w 0xf3439740bb8e9a 0xe640ad80190252 0x1a3407e8071072e 0x166c2bb85c302ce))) (q (q (w 0x18fc32087fd110e 0x1e22038c5890c6e 0x249c39f40f781ee 0x2ec07b80710e46) (w 0x128c4c080610762 0x45c179803107d6 0x149c25b839b05fe 0x18601184ab0ac6)) (q (w 0x149c29483bd046d 0x2243ac40718ac6 0x1c443183b50ea6 0x12dc1cd83eb00c2) (w 0x8c00a85630a4e 0x1c64bb87ee802b 0x8cc3a988b50ea1 0xe6c1f584a30782))))))) (q (q (q (q (w 0x149c2948023096e 0x2262b180150a36 0x1c9c2c4881b132d 0x2ee3b2873b0ed2) (w 0xc4251823710e2 0xe6c17f811705e6 0x13743fb40f7896e 0x3da07ec00500fe)) (q (w 0x8c00a808909ea 0x155200ac5630a52 0x254a044c557027e 0xe6c00a80d90ac6) (w 0x18a00ac023096e 0x19c0f68061104a 0x12dc106823700d6 0xed429480150046))) (q (q (w 0xfac11585630a4e 0x158c01184b70736 0x186c2c986c080c7 0x24c40548767072e) (w 0x143408882a5011a 0x7a40f784610496 0x2a6410681ed03d6 0x47c08b8563131e)) (q (w 0xe6c00a84f905fe 0x18401184b700c6 0x18402e874e80c3 0x8c25b80150062) (w 0x17406c895480bb 0x8c25b839b0ac6 0x36436581ce80bb 0x2240f6807f041a)))) (w 0x17428d85570aaa 0x158c1cd801509f2 0xac023096e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224854557114372),(1,2089179),(2,13825851550),(3,136903023509662),(4,46734143463449),(5,136904634491092),(9,69826371051542),(10,136905372795101),(11,1153061707239088311),(12,188022327074841),(17,136905372827880),(18,12282224791),(19,1144051209248342203),(20,1630354),(22,2877899257575834312720),(23,11953868503918762827842),(24,15906611389),(26,11275534473),(27,13423018121),(28,13423149193),(29,59485528932433873656014910954716315652),(32,1117009269243183173),(33,1148520721666203814),(34,210015244574767),(35,10920801280799883427865),(36,1153042465181704379),(37,193141617416390632146481496068),(38,999920078253678739),(40,9445818463006825767088),(42,13691617436),(44,14942214005766452543494),(45,1896033036986925076),(47,10330847757756753248281),(50,146),(54,3136257261247756632070),(55,14362288135),(56,9445881516150992003248),(58,8523364145387386757278),(60,113262516822174),(61,1085494516138827945),(62,117658147291287),(63,122609909481630),(64,616563660768709048951132160152),(66,100065961246871),(68,140754603065503),(69,7261984124261610060405939573669924),(72,1062978720179380399),(73,11807285334449135616032),(76,96724248550234378918395925),(78,14295474325),(80,75264118741675603815489689),(81,14429659287),(82,846777283885675983791385083910),(83,136903896236219),(86,152834129723415),(87,152837887868951),(88,10671562903),(90,76775644951068216574836821),(91,9408663729243554046105),(93,8043735281524223967340),(94,9372031483960523825278),(96,1459212463790161989),(97,9187446935889221238937),(98,193520153632793),(101,12544907498385669562459),(102,459408398510252036),(105,140753663385813),(106,8117526774614708134039),(107,1237141),(109,616566683599559721012412735573),(110,1153058409308160169),(112,126033652825976202999152644),(113,105011884032032),(120,255037713608641144155021557764),(124,112162938249370),(126,9408961006404600709278),(131,856682013125904759552737411078),(133,120411020501188),(134,131954080358574),(135,255039224581425708654999502852),(137,633898146676441609618545033384),(146,155033354330135),(147,210015244001311),(149,8458710629299549980853916955443206),(151,195717969240100),(152,569512870561046274301080805449),(153,534855084482626400725027332249),(154,13355929156956256428111),(155,990910679572709462),(157,131406606549150),(161,1148521271623278765),(164,96725281459807318966509593),(168,10805821596),(169,118789505945952441241485316),(170,10805805208),(171,855787295844196525),(173,31133049908326391034806276),(176,1376421),(177,9372067495713031495752),(180,161631296618535),(182,89471357796391453502808072),(183,1603413422161887317),(184,8539109866768782348188174407221252),(187,8892393620595224207441),(188,188032596230166),(189,23623073823),(192,1121528812662137019),(193,1148544913472184495),(195,227057674674255),(196,463920795237392457),(197,23891632173),(200,1153051261610393804),(201,999917329072120009),(202,77380440014875343441166489),(203,210562651480090),(207,136905305579732),(211,129207381754012),(212,1148518522038853782),(215,1540357528880865353),(216,1053946778960117914),(217,900822191330762837),(219,19998842923),(220,140203236450487),(221,175929175679008),(222,15237857384426896064603),(224,75264487748615772428640392),(225,1513254010252525640),(230,77380144857964063808143528),(232,1148531167496429742),(233,1080990368769048697),(236,25636626479),(237,13909417048660243087451),(239,207264116482073),(240,8892402629447438123164),(241,8120827936),(248,7896161336631128948822),(249,1085496718316200105),(251,132507192058014),(252,193520154091600),(253,1071985917353828522),(254,74961518342876125981769876),(256,23622950981),(258,614088083142954120394057121942),(259,1794259),(261,1058448729051619482),(262,97318457409704),(263,122060556427451),(264,131953275027624),(265,1148540514956066990),(268,8892402629997260054577),(271,1761491),(273,1062978718837366954),(284,572015983461064777),(285,50583239688217),(290,762596756419273882962516557828),(305,1819523522918465566),(312,132507192090782),(315,140204444598462),(319,6896781920933711382189141232058372),(320,25636626463),(323,8486403086201045958741),(325,130307900022971),(328,20669898772),(333,12027736546106405347394),(335,13691846853),(341,188022327468105),(353,126458200129735),(354,188022327336991),(357,968391031162069145),(360,120960977461407),(363,109409527980070),(370,8634062631925674623125),(372,9187514481087538905238),(374,1720503715952509055),(383,16175177884),(387,140753663336636),(392,190221619142682),(393,70730278001255318868869272),(395,23622950944),(399,23891517517),(402,8892402629447102455981),(414,116559507521573),(416,945889565199456730109604069442),(432,1153051812507123899),(450,12483624997),(452,696349),(461,14832804012),(481,8376949635118416141639944547467270),(489,4058770141606411051078),(507,9150512907099087233144),(525,139652943790294),(527,139652943757487),(532,12988021087949090816072),(534,1121499123834806441),(537,140203907580091),(542,233653469216809),(547,1153061708514443471),(556,128657827258527),(570,631421964218832994419017760942),(582,1720503715952541823),(592,7969853728537095381128),(598,1612358492499927119),(608,1612347497383321638),(612,69825901289551),(624,1269911),(632,1053968769125179513),(637,8707854109071696756923),(638,1080995317913796767),(653,140204444623063),(654,990912328639176863),(656,1053946778959995034),(658,9445818464107208777777),(663,218257487347716),(672,1765455589385273416),(691,213859440836612),(693,216058464092164),(694,216056048353307),(695,220456510603268),(696,14794631044877875544068),(697,14610163604140780027908),(698,15089787958356128956422),(699,3514721),(701,4686017980310621388806),(702,69827109412967),(703,3547457),(705,1720563082667417631),(707,1148531167496462510),(708,23891640361),(709,14499483139698522718212),(710,14794640053176776130566),(711,3514715),(712,14942204997467551956996),(713,3547417),(714,14351918195407746891782),(716,14610172612439680614406),(717,3383643),(718,3416411),(719,204805),(720,3219733),(721,3252503),(725,3449113),(727,140201558532283),(728,3186971),(730,8458611583518269317301374287921156),(732,3252519),(735,3449129),(736,188421),(745,1121496923871953046),(746,3449141),(747,15839494205),(749,3547445),(750,1121515067961434281),(756,1720503712730832999),(758,15052921508301967499330),(759,2679109),(760,1148554810351870127),(761,3252551),(764,3481929),(771,195718774595625),(772,3449173),(774,3514709),(780,3449189),(785,1720507014756221055),(789,38219686411669016857175189368389943432),(793,14832050201),(796,23575750718061234689802246),(801,1153061708514123951),(803,1121523313560445097),(805,3416427),(810,32947139636540034250833924),(811,8120868937),(814,113811936993429),(818,1121517267924459668),(825,1121523314298650777),(837,968378385838825619),(838,1245189),(839,140753260478620),(847,990912328840634522),(851,28253388836),(853,855784546259771542),(855,140753663393979),(857,72846562322410219241021593),(861,1035929081647267990),(864,1261124456379777046),(865,50583239688228),(867,1035929081647267989),(877,140753663516892),(880,77380661222659848177696918),(883,9371999948312939389012),(884,8120729636),(891,968378385771602073),(893,968391031027605652),(894,1085498367852232874),(901,121510330605755),(902,140203907522747),(904,13691756731),(908,1121513418693992617),(910,129205368479917),(912,1121518367436087494),(990,8523418188583385096342),(991,7969961829224420925593),(992,14462598659850004201478),(993,23576488659885075174834180),(995,1049443179064270998),(997,66527366266918),(998,8560118009301235474568),(999,8120885270),(1000,186922681532453),(1001,12988021080252375171104),(1004,572017629976821792),(1005,1040432681274646678),(1007,15772475602),(1008,3481957),(1009,77380661380285835404099735),(1011,3481959),(1012,66524480307220),(1013,117572721930475793989894150),(1015,140203907596495),(1018,17181548747),(1020,1121518367436087446),(1021,195718774595620),(1024,968391031363518614),(1025,188023401275471),(1027,4464440851153048338457),(1028,1040449725718405270),(1029,27984953380),(1030,571995401465880107155968999574),(1032,1040449724778659998),(1033,3383679),(1034,25301082174),(1036,3416405),(1040,3137657),(1041,3407993),(1043,140203907670238),(1044,968391031161823382),(1045,22817710085),(1047,1153061708514517182),(1050,3481897),(1053,14429905047),(1054,8523817022),(1055,3219739),(1057,1144036913717887150),(1059,1040449725718405303),(1060,8117540287063797637321),(1062,3514649),(1064,1040449724174753967),(1065,3416421),(1066,8523817070),(1067,3416373),(1068,2302073),(1069,210015244394575),(1070,1720568580225490976),(1072,8120926233),(1075,23690469486),(1078,9408879927317589729454),(1081,983045),(1084,210015244574799),(1086,6107602969),(1087,127007687499943),(1090,185272138514436),(1091,3383639),(1092,414379000178720788),(1093,3449175),(1095,572013783363952702),(1096,27716673606),(1106,77380144830941916288123055),(1108,140752119775435),(1109,70126220762173494508462216),(1114,59379802611785),(1116,188023401275465),(1117,186923151433801),(1118,103366643761215),(1119,8121057348),(1120,195720318197833),(1122,129757137699003),(1123,1144050660902011100),(1124,136355549347948),(1125,14315015698961427202052),(1126,153937332346902),(1129,69825901224009),(1130,9150639029325103300719),(1131,186922681532441),(1132,71032767728592055201939643),(1133,50583239729188),(1134,210015244607591),(1137,153933574250518),(1138,175925887369241),(1143,60480052453446),(1144,195720251088973),(1149,572015983461064774),(1154,8121057316),(1156,175926021685273),(1157,140203907711164),(1158,25637150847),(1163,109964384772282),(1164,186923084324941),(1165,47834460266518),(1166,66526628192276),(1171,6174711833),(1173,23891312681),(1174,169328817545236),(1178,50583239729193),(1179,3449191),(1186,12282175639),(1188,60480052453449),(1190,188573156950054),(1191,13758865594),(1194,1153058409979265193),(1196,1153061708514156719),(1197,70729207950471510334210202),(1198,8707723493685574607012),(1199,22817710157),(1201,1080992568865448047),(1202,1040435979876753577),(1208,195725553369156),(1209,1747441190875791432),(1213,128656686538949),(1214,1409189),(1216,1153058409375260825),(1217,206724830806106),(1220,1153058409308299417),(1221,1153058408301519001),(1222,1153058408100192409),(1225,1558295503815565335),(1226,69823149604889),(1227,186923084324889),(1229,193520154026057),(1230,8117535783464170193049),(1233,1062970471761879226),(1234,8191327264458147291289),(1235,999917329071923353),(1236,1261048030589820950),(1238,1153058409375523029),(1239,186923084324937),(1240,122608030015637),(1243,15906439365),(1244,128657827389637),(1247,23623016477),(1248,1531274456545697817),(1249,1720568580225597519),(1250,20106297634195713368549610292370259972),(1252,8523364151435908554902),(1253,8523364151435908800665),(1254,1153058408234410137),(1255,117268608628417157407047684),(1257,27918327870),(1258,8117553796212875280533),(1259,188023938146383),(1260,972895731106496695),(1261,193519348686880),(1265,484583194241461855984767061255241351610372),(1266,10403119253),(1268,19864559623),(1271,1144036915529965726),(1273,186923151433757),(1274,22817710109),(1277,120411020501140),(1278,8117535783464169840788),(1279,990910129817329860),(1280,23622557717),(1281,188022327418947),(1285,13624737989),(1286,8117540287063797620936),(1288,15838453821),(1291,85772108750997),(1292,23892697124),(1294,126458804109511),(1298,990910129817362633),(1299,9187518980837935972488),(1300,1148521271623344298),(1301,28253716516),(1302,28253716521),(1311,23623639132),(1312,25692219515666819721510916),(1316,131398552444998),(1329,140203907596478),(1330,8121057321),(1334,21475344413),(1335,104466222637083),(1338,120410819035284),(1346,1121523315305283753),(1354,8120680477),(1358,175925887361063),(1359,9150553436196930125975),(1362,104465886789671),(1365,131954214576300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255202ec9b70721 0x1862b180150d5e 0xc22031c36f00c9 0x3661f383e3069a) (w 0x28aa046c08d00c9 0x3de2a3867b070a 0x44c45c84d50ed5 0x83431b8071110e)) (q (w 0x1d9c3b18643086e 0x426357815d0ee6 0x12ec26a89490e89 0x190c10680710226) (w 0x4243a6873d0e82 0xedc1d684b70946 0x8c29383bb046e 0x1842b180150a52))) (q (q (w 0x266c3f589ce80e3 0x18c433d854311ca 0x1cec3938a2d0bc6 0x98437f86d10d32) (w 0x3dc3b4876d0ec6 0x34c1db83bb00e2 0x1abc08084ab0946 0xbfc00a853b04a2)) (q (w 0x158c29380610046 0x1d9443e872680e3 0x1da41b880d881ef 0x1d3c4c083c101ee) (w 0x45435784b50956 0x8c17f80150a76 0x36603885630a4e 0x128c3b980030175)))) (q (q (q (w 0x3641de80710d5e 0x158c00a80230a4e 0x54c3e0402380c2 0x61c30681d9072e) (w 0x17442ec8813110e 0x246c04a80ab0436 0x1bfc36886990e4e 0x8c3b38765070a)) (q (w 0x1c406c83b1077a 0x14ec12880610a4e 0x562b180150d5e 0x8e2b18181060d) (w 0x11942b180d30015 0x236c3a94061802a 0x158c357802307d6 0x54239873902ba))) (q (q (w 0x5423887510e9e 0x1d0445c874480e3 0x2ac08740bb8e7a 0x245c18340d3819e) (w 0x1fec0bf873a81b3 0xabc14b844905a6 0x1f9c2fc861310a6 0xa1c07bc8b90c2e)) (q (w 0x1d9c07b876a8203 0x3de00a846508e6 0x221c3f0892b0175 0xa5c1bd86050c16) (w 0x158c07b86af07d6 0x54232847108e6 0x18341f588ba8177 0x10e4393863f0d5e))))) (q (q (q (q (w 0x273414b800902ba 0x262b180710176 0x1cec35783eb0475 0x273414b80090e46) (w 0x11cc2b180710176 0x222c2da4009802a 0x70c0fc86310c5e 0xe241498299110a)) (q (w 0x5743bb86c30992 0x158c1f68751139a 0x11cc39e869d0daa 0x1de43c184650ef6) (w 0x5423880610012 0x54238800902c6 0x5423887628013 0x183c2ed82448177))) (q (q (w 0x5744cb80950d86 0x1ca405d86af07d6 0x1cf434e86d50ac6 0x1843bc870308e6) (w 0x1f8a084c01508e2 0x8cc1348227027a 0x158c088c071002e 0x5423881090ec6)) (q (w 0x146c07b41098012 0x158c08881090012 0x12ec09840f78012 0x14ac11b82690aae) (w 0x11cc2b183c103e2 0xddc00a847108ca 0x3dc08480090a36 0x11cc08081f08223)))) (q (q (q (w 0xddc00a847108ca 0x44407b81090a36 0x253445c40098012 0x292404440f7855e) (w 0x149416a4089855e 0x16f42fa84ab008e 0x2524448876d0976 0x11e01582af11f6)) (q (w 0x214c2c9812f01a5 0x22e407b86130c36 0x22407e8337029e 0xac1c280470ee6) (w 0x1d943b3898d0e4e 0x1bfc34c873b0ed6 0x119423985630176 0x11e0388009002a))) (q (q (w 0x7a42f8849d0dcd 0x1fd41958507041a 0x214c50c819100a6 0xabc47786130976) (w 0x1e243c288b902ba 0x1abc01187750e7e 0x11942398563008e 0x24030801508e2)) (q (w 0x4a401d404780e2 0x167409780cf079a 0x18bc30c85ab126e 0x53c46984270c62) (w 0x1e44395833d0056 0x1b643c3873f0f12 0x8c1f586a10e0e 0x5423284730d5e)))))) (q (q (q (q (q (w 0x273428d800900c2 0xae2b18071008e 0x1d941d680d90101 0x2400a847108ca) (w 0x158c0388047139a 0x8c3b1402b8056 0x54238802b0eea 0x105c22340098012)) (q (w 0x96404380fe802b 0x1b840fa8a29049e 0x155c1aa84fd09da 0x372011c269002e) (w 0x14740d8402b846a 0x13434f841f0846 0xffc1b6800301f6 0xffc1b683128077))) (q (q (w 0x13604d8064808f 0x192029c3bb13f6 0x14c02383ad0076 0xedc4db89a28077) (w 0xffc01d82e513f6 0x14e34f8308808f 0xdb44ea89e5129e 0xeec01d8a7507fe)) (q (w 0x14a030c0470216 0xc9c08583bb13ca 0x29d44ea80610a7e 0xffc1b6803b008e) (w 0x11e1188a848077 0x67a029c0270edd 0x25f201dc0090076 0x18651388ab0392)))) (q (q (q (w 0x1c61dd82351509 0x186236823100c1 0x10aa040c1f708c1 0xa3421c4087829a) (w 0x269409f80c28113 0x26e1da87bf057a 0x1efc04d868b0051 0x1d7410f8233076a)) (q (w 0x26e05189c88053 0x32c14b843d0c15 0x1d744c6898b0f1a 0x1dfc3a480030f46) (w 0xae2ae89890056 0x10c13484530aad 0x26344c08191129e 0x157429c80030466))) (q (q (w 0xae01584a30eba 0xdec1f680530f45 0x1d72021c3770056 0x1dfc029c6730466) (w 0x542021c043052e 0x3a407384a1013e 0x19cc01c8945044e 0xeec038875d0466)) (q (w 0x10e021878d0177 0xfb40ec817b0c71 0xaac3b780270f46 0x1e341cc80530efe) (w 0x1e6406387170dd6 0x181444388130f72 0xac02188190c5e 0x1a3a013c0bb0052))))) (q (q (q (q (w 0x14da014c53b0812 0xa412b828b0736 0x19405986ba8053 0x9c3ae82330bba) (w 0xeec296402b877a 0x9740b282248087 0x1ee43d5888f01ee 0x8cc4c6877f0aba)) (q (w 0x9c01580a10f32 0xe431540538eba 0x652050c0b90466 0x2ce013802b0aba) (w 0x23c3188a3f01d5 0xabc45c88891116 0x1eac01c80a10f32 0x1e341f6802b0efe))) (q (q (w 0x9c029800b0f46 0x1e6201cc75d0466 0xfb401c80db016a 0xac059875d0466) (w 0x14c00587a30f1a 0x6243cc4039804e 0x2c3d18039076a 0xac3bf80530f1a)) (q (w 0x1ccc005c0270f56 0xae1f6817a804f 0x19201cc08300c9 0x3d4032405381f6) (w 0x20e26681e080cb 0x8a050c0650a41 0x243dc40238006 0x2d6031850e8167)))) (q (q (q (w 0x4ca05dc0090edd 0x109a061c22f0766 0x5cc11640cb824e 0x1d603a822c81a7) (w 0x109421383190095 0x87c05183a68097 0x3660ba822c8147 0x36e234817308c1)) (q (w 0x110a06ec4170425 0x1562073c44903ca 0x10bc05a40e98b0e 0x3d614f838e81d7) (w 0x3ee14087eb0a85 0x10e207ec46f1155 0xb4446c40ff8526 0x82c1f3869f000a))) (q (q (w 0xdb4287820f00a6 0x9dc13480ba8203 0x4263ae87b90976 0x1e8c3c6887d004d) (w 0x5c2088c03b0217 0x1dfc1cb8019059a 0xeb41db842b0f32 0x131438b86b50dd6)) (q (w 0x444013814f0f62 0x19fc2bb867b1116 0x16540c588ca8227 0x1c5c35a86eb0032) (w 0x1ec426184c5004e 0x199402f877e822b 0x53c08a87990382 0xfbc1f883eb004e))))))) (q (q (q (q (q (q (w 0x1864088803b0f46 0xd433d888b0b56 0x44c02387490016 0x3240b6400b92c6) (w 0x23c33287990732 0x16fc2ea888b0436 0x80c0ac88e50bc6 0x94c2dd86470e92)) (q (w 0x151c465805904ba 0xfbc00580fb0502 0x1bac21f83eb07e2 0x130c26287170d6a) (w 0x1e8c4b181110f62 0x6c2005c0270076 0xf34076803581b2 0xe9a023c1790152))) (q (q (w 0xdac41d80a100ea 0x1674023405f875a 0x109c318862f1116 0x4443b7814f00be) (w 0x9c01d87a312c6 0x53c00580e30016 0x2e084875d004e 0x60a013c2330085)) (q (w 0x10e035806700fe 0xf2a023c0ab0f85 0x994002405f819a 0xe3203ac24704ce) (w 0xe41c740ab809a 0x6ac03a824d0446 0xe3a064c39b04ae 0xd8429b4109809a)))) (q (q (q (w 0xa6c2f7802e8223 0x45610f89ca8227 0x45e37786b90f85 0x78a08dc0f10891) (w 0x33a039c07300ee 0x2438b407790b2 0x1e92039c0730e36 0x20ba067c7a30012)) (q (w 0x47e23388a503da 0x1bbc00f80210f95 0x8600486ea803f 0x53c03b401f803e) (w 0x37200dc01b003a 0xecc051401d8c86 0x20d44f440778576 0x8437785150cd2))) (q (q (w 0x4be00d86c48147 0x8437780b900dd 0x1be01086ef025e 0x6e010801b0ddd) (w 0x6c362822f0fb5 0x6e00f86e300de 0x1b3400d80a30d91 0x7e004875c8037)) (q (w 0x16d2010c073021d 0x1cc465406f8036 0x43e039858a8147 0x1642097c0730ae5) (w 0x1cc2b8413180e6 0x6c03980588267 0x6c039858c80b3 0x6c0398574827b))))) (q (q (q (q (w 0x1cc00d8594828b 0x6c03985988297 0x6c03987c082a7 0x58e00d856682b3) (w 0x15aa0b3c01b0a5d 0x6c2b7416b8036 0x600d800082db 0x5c6039801b13c5)) (q (w 0x5e600d80731389 0x1b20adc07302b5 0x41a036c01b00e6 0x15ea083c01b00e6) (w 0xf0a0bfc0730036 0x1faa0c0c01b00e6 0x9fa0c1c01b00e6 0x1cc32a418980e6))) (q (q (w 0xb6039802c8323 0x65600d80731481 0x29600d80730149 0x4ae00d80730255) (w 0x666039801b0489 0x3c600d807301e1 0x38600d807301c1 0x3ee00d807301f5)) (q (w 0x12e00d80730095 0x11e00d8073008d 0x46a08bc073022d 0x28a00dc01b00e6) (w 0x58c05140738296 0x5b60b685b68237 0x1ac20cfc2670361 0x70635e86ad097a)))) (q (q (q (w 0x1eda0cfc19f0009 0x9bc0e841cf8016 0x55e4ae815683a3 0x1860308719006d) (w 0x64a0f0c36b13f9 0x9744474193882e 0x7962f9815283c7 0x5a60a985b902d1)) (q (w 0x7a6035806700fd 0x260c067c511019d 0x135408f81cc83d7 0x7240ce411f88ce) (w 0x14341c6419b8336 0x10e400085ec833b 0x19c13681b08003 0x37422887208393))) (q (q (w 0x1e20e6c4eb135a 0x52c4b94079827e 0x764052413f90b6 0xa040ec815883db) (w 0xdf408283cc83df 0x167433d860907ea 0xa4c09541f18cf2 0x206433d837b06fa)) (q (w 0x552095c6131116 0x41407741198232 0x5406e80e883eb 0x15b41e6401592b2) (w 0x166c0c381ef01d3 0x59c2fe41f99026 0x21e426187a88413 0x198440980ca841b)))))) (q (q (q (q (q (w 0x30a065c66b0aee 0xfcc1e540c3843e 0x243d5420f85ea 0xd440e842138f5a) (w 0x209c26a882f01b6 0x127411f8538843b 0x136c25587ef069a 0x886136826b000a)) (q (w 0x1fba111c70b0865 0x88c3b8405180a2 0x8ae0b288068447 0x39e22480e702d1) (w 0x15211ac05904c5 0xe2c1c6829d013a 0xdfc3c3423780c6 0x91622c813a8477))) (q (q (w 0x92e53187ef03a1 0x59a127c04d0479 0x722131c37f0526 0x20540f5426b8272) (w 0x1e840c1854284db 0x20615e808084df 0x155a139c3b9046d 0x886267855f0442)) (q (w 0x1e843b487a70f46 0x91c0d5839a84eb 0x155a13fc53f048f 0x298c00a8287848a) (w 0x1d5c3d182690abe 0x5a00ac4830ed2 0xbf2143c269050e 0x5413a42098412)))) (q (q (q (w 0x80401740158f4e 0x8061368014805f 0x28441d880d0459 0x2bc466426d8fbe) (w 0xa2e05788e284eb 0x189c430831707f5 0x54c2d1828b0296 0x97c2bb814f10ba)) (q (w 0x204c1408201072a 0x19ac42680150cc2 0x9d406787a503d6 0x53c42e81530b46) (w 0xa043358577109a 0x97c0f586611026 0xa3e1ca80150402 0x181c3c3887f1051))) (q (q (w 0x1d0c08a821f0ef2 0x1cbc05c86f7045a 0x7ac3318853051e 0x87e100875704ba) (w 0xfea147ca0302d5 0xa560e18425010e 0x3e43a184e101a5 0xfc185803d02e2)) (q (w 0x189c0ac828f052a 0x1e8413784c30bfe 0x1aa43c380630fbe 0x15dc443866310a6) (w 0x97c12e82810cd6 0x1e4c3b482010eae 0x1984409821f0a86 0x2b2069c01503d6))))) (q (q (q (q (w 0x54c13185a3012a 0x1aa406987cf030e 0x204c14086631032 0x33c3d281eb0cc2) (w 0x87c3c9820104be 0x5f454f40d3802a 0x1d5c0b4822d044a 0x11443c828104ba)) (q (w 0x33c00a80d30f3e 0x5940f586611026 0x8041cb87928403 0x221c2a385430882) (w 0x540f586611026 0x8ea100c0d30f3e 0x20ec21c8801042e 0x5ac00d82850ef2))) (q (q (w 0x19a43f3881910a6 0x1e4c152887902b2 0x1e7c02287cb02b6 0x198c409828101a6) (w 0x198410087570d52 0x5406787a503d6 0x6e0878540802b 0xa0c185814d0145)) (q (w 0x28a067c2510e22 0x21e2128087063e 0x98412f89db00b1 0x12a4536814d0ca6) (w 0x13409b40d38322 0x6461cd8236826f 0x7ae17d82f50235 0x1dc2100c0b30f75)))) (q (q (q (w 0x10c405a421f8176 0x242ae8022844b 0x34007821a8047 0x51c130827c801b) (w 0x86e43c81ee801f 0x8e2ae81110045 0x43612b810d0f99 0x29e05380090215)) (q (w 0x67a00bc55d002d 0x1e62033c06900ce 0xd5c00240698026 0x7540ab82108217) (w 0x55e12b84b30356 0xedc0b081910862 0x29c05a80090e32 0x84611280a683ab))) (q (q (w 0x175449689950e45 0x94412e85470cf6 0x35c10581a705d2 0xe3404789e5013a) (w 0x9c10881570736 0x24059816108fa 0x9e0ea80a700c6 0x24dc22289950e61)) (q (w 0x151c0fd867b0976 0x94412e823f02ca 0x35c0d382e90ba6 0x18c1c6838b013a) (w 0x55e053842d03aa 0x101c298829f0191 0xe3402681568193 0x75403180b30192)))))))) (q (q (q (q (q (q (q (w 0x29c01382310a56 0x9e05380b50862 0x326004842d0219 0x12ec180832906ad) (w 0x1a410580050722 0x2a403e802501ae 0x2cc38880c90d76 0xdc20d80630012)) (q (w 0xa428f85230776 0xeb40ea82110586 0x172012c0a7004e 0x940d3853f013a) (w 0x29c10881d500c6 0x3b40cb8546804b 0x6ac38e824d04ba 0x941f585350736))) (q (q (w 0x2cc05382110052 0x16c40514025802a 0x40c092830d004f 0x4c3468427084a) (w 0x163c1e583cd0aee 0x27ba01bc5430cfe 0x20ec3fc83a708b2 0x940758063075a)) (q (w 0xdc00a405d814e 0xe6c0da83eb0166 0x3ac005805d0f32 0xde00480a7004a) (w 0x251402683bb01c9 0x19c0a880370466 0x19e42ce83cd01da 0x2c00a80b30a86)))) (q (q (q (w 0xfac004802501d6 0x18201bc0a70812 0xeec055406180e2 0x904113406780c6) (w 0x1244db85230a7e 0x6741c8808d076e 0x1a605380b500c6 0x1754128892d0e91)) (q (w 0x1a404785430cf6 0x1743cc80130152 0x24075800b0166 0x29c0128061006e) (w 0x9240e3895a80c3 0x2794030853f049a 0x19c00980a900d2 0x2c02e8799006e))) (q (q (w 0x2cc004802501d6 0x7341224009814e 0x9dc00b80230052 0x2413480a70aba) (w 0x95c0a180068017 0xe6c014835504d6 0x2c2ae8277002e 0x1e0048269014e)) (q (w 0xffc08040098076 0x7c05380070012 0xc00a40078176 0x2e28a82008013) (w 0x2344fd80650841 0xb2c05c8351009a 0x1cdc1d78761134e 0x51432d401386d6))))) (q (q (q (q (w 0x14445486fc802f 0x48412d81cb038a 0x12ac11084cf0006 0x12ac485855f0db6) (w 0x7e01380ee8007 0x8e14081d90295 0x1cd2012c00708fd 0x1c3c74027800e)) (q (w 0xee003879a806f 0x1e02028c0070789 0x1c3db405d800e 0x19e003875e80c3) (w 0x1592034c0070f65 0x1c3a54071800e 0x29e003823c80fb 0xfda059c007118d))) (q (q (w 0x1c46440b5800e 0x10600380408177 0x812064c007022d 0x1c0fe40e5800e) (w 0x406003822281d7 0x2352086c007049d 0x8641414007800e 0x8a208bc14f0856)) (q (w 0x2592090c0b9045e 0x5cc07e819b1556 0x4961f0801481fb 0x1e637b80790241) (w 0xce019846f01f9 0x289207ec0b90fb5 0x8bc07e4121880e 0x516008819481fb)))) (q (q (q (w 0x422023c59f008d 0xa14089410980c6 0x4600881988227 0x520a8c36d0029) (w 0x81c00a415786e2 0x656181801482c3 0x520cbc40d0029 0x104400a4199860a)) (q (w 0x67620180148337 0x520e2c3ff0029 0x101400a40f381e6 0x14e02980148397) (w 0x520e6c3e30029 0xf2420d401587ce 0x7f61e4842083ab 0x202102c55f0439))) (q (q (w 0x12040c46902e6 0x2a7426040b18162 0x157c00e824a840f 0x644259827e803b) (w 0xeac2d787110423 0x9a10cc1930242 0x59403380b7124e 0x1425d83ed088a)) (q (w 0x2432284dd09b6 0x2de03084d50426 0xf3410f80ed0391 0x11120e4c0090b3a) (w 0x200c03e82b10042 0x184c32280b7072e 0x84c00281230392 0x12ec26e84d509b6)))))) (q (q (q (q (q (w 0x241f6806110e6 0x19c134821e8043 0x19a05bc55f0aae 0x2dc010803b003a) (w 0x404183402180c2 0x862af8021006e 0x28441e540b780c2 0x29b40878159001e)) (q (w 0x1a042ce857f10e6 0x80425185470cf2 0x15fc49680928203 0xf2c31086250baa) (w 0xfc40a68255020a 0x9840c185cb0146 0x129c25288730202 0x2dc10084c50986))) (q (q (w 0x143a080c069090a 0xdac3df80b90f7a 0x1674317804a820b 0x60c05183f1079e) (w 0x1314261887304c2 0x274a0e4c4850402 0x15fc007421d8b3a 0x43c340825102b2)) (q (w 0xfac1f885470a7e 0x4040e4821d079e 0x128c26184c5090a 0x1a425384a510e6) (w 0x1f62080c0b70402 0x9440ac8261028e 0xfac1f8853f021e 0x219c02541c990e6)))) (q (q (q (w 0x129443984a30392 0x2dc1008069094e 0x94400781588393 0xfac1f8853f021e) (w 0x51c039400f90e6 0x4040e44073829a 0x167417c83ca828f 0x72603485430cf2)) (q (w 0xfc409885c90349 0x19e4325848b0392 0x21cc0a382f90a86 0x80403484a7094a) (w 0xf420a3c101016e 0x16dc0f5805701de 0x1a44398a6d0266 0x19e42ce86810afe))) (q (q (w 0x51c100825f0a92 0x2dc25384a50202 0x2654100405780d2 0x65c029819e8203) (w 0x110a0a3c26d10a2 0x51c109800701e2 0x544439812100ba 0x6c40f481cc81e3)) (q (w 0x3c40e4c053033f 0x3c60e28151126e 0x7240a388dd0425 0x7260e2815100d2) (w 0x19c0e480f10cf5 0x40412e826104be 0x1340f040f18402 0xee44244101838a))))) (q (q (q (q (w 0x1a411c82128393 0x876029801483d3 0x72402683911416 0x54438880f1004e) (w 0x3c60e2853f04a2 0x26e44bd865d0399 0x4944d880148443 0x15c078821e8447)) (q (w 0x15e01b80b70946 0x1f449a811500b9 0x65c002422581fa 0x25401342318336) (w 0xbdc2454233822a 0x28c2e48163034a 0x182432589f50262 0x130c2a1867b0cf2))) (q (q (w 0x52c1c480a2834b 0x21cc130825f034a 0xdfa0d2c20100d2 0x8de1be83f9028a) (w 0x85c04b81450d4d 0x151c33d8609046e 0x80425384a5034a 0x15e02b8069016e)) (q (w 0x8a05bc1ed0075 0xa1a0d2c813030e 0xdac4ce41ed8abe 0xb2c50e89a6846f) (w 0x6a406e83a88473 0xeac08441a99076 0x43608686c68477 0x73211ec0ed0499)))) (q (q (q (w 0x275c0f2423f80a6 0x150c0ec85830682 0x916079801483cb 0x5de2a181770849) (w 0x1264192819500a9 0xfec0998628849f 0xe3408e853e84b7 0x12e408ec0550736)) (q (w 0x173c10a809284c7 0x1c2c29c426b8262 0x1ac4069426f8a6e 0x1c429d40d38efa) (w 0xa1613886fc84ef 0x16bc06e886d08e9 0x109a06ec1930286 0xe2a0a1c99b00e6))) (q (q (w 0x64e0a882230442 0x88613b82ff0a7d 0x5600a89b90399 0x64e0a881930719) (w 0x64213bc9e50029 0x642027c1a7009e 0x492027c04f04ae 0x5020a8c151141a)) (q (w 0x13ec180800504ce 0x27941c38a170416 0x69e29f82590e22 0x11a019c22f0065) (w 0x61c3b18a0303b2 0x221c40987270732 0x14da023c5170cc2 0x144038838b136e))))))) (q (q (q (q (q (q (w 0x3d44f2824c850f 0x1c4388826f038e 0xa1c203839b00a2 0x11e023876681eb) (w 0x3d63dc80f500c2 0x151c12e82270eb9 0xe2c06f80d50f72 0x1c4024839101ea)) (q (w 0x12628b86611026 0x204c2a381c71179 0x124330839b0062 0x1ee413780610a2e) (w 0x142018c76f00e2 0x541c8838b013e 0x541c5404981e6 0x29206ac05113ca))) (q (q (w 0x764261875504c2 0x204c3ad883d10aa 0x37e28b8661110e 0x29206ac04d01a9) (w 0x34c46e87950b06 0x10e40ec8435037e 0x221c409866310a6 0x15fc33585770cc2)) (q (w 0x5207ac5170cda 0x3540dfc39100a6 0x28c1f8804a81ab 0x1d444cd84c3117e) (w 0x215c3ad829101f6 0x150c0f385770cc6 0x1a3433088130a8e 0x41a025c5170cd6)))) (q (q (q (w 0x10d40af80d3090a 0x6c406c820d0872 0x1c4412c830b142e 0xe2c146804b0492) (w 0x1674429805113ca 0x15fc33585770cc6 0x9742a181e70cda 0x198440980d50a8e)) (q (w 0x12e026808f0a2e 0x8b40ba84570215 0x34e28780a1128a 0xca4069820d01e9) (w 0x26dc29f87110616 0xa3450580c701be 0x12c1c6839100a2 0x150c2a384bb04ba))) (q (q (w 0x198440980d503aa 0x22e43d7404b8a2e 0x24b43a68761017a 0x280c500811a81ab) (w 0x944388830b01aa 0x215c01880490442 0x19ac2bb8661110e 0x1e0c0c5879d0d7a)) (q (w 0x1ed428b866310a6 0x280406a40df8096 0x280c0b3812f04aa 0x1e740c580df1336) (w 0x12c35e87b50f06 0x214c42b88870aee 0x145c33186610cd6 0xbfc078404b8062))))) (q (q (q (q (w 0x12602580310092 0x175c4ca825d0069 0x27401c802705fe 0x34a01ac04d01ae) (w 0x234120806503ee 0x26dc4a283290a7e 0xe440288a0b053e 0x7540338035071a)) (q (w 0x80401d81e90092 0x126018804b00ba 0x42a025c1950439 0x7ec04181ad0586) (w 0xe2c0a08a0b0652 0x14408c89e5142e 0xd5c0584065809a 0x6b412182c3011a))) (q (q (w 0x282c19481fb0106 0x1941c6839100a2 0x151c2a1825d0976 0x19628b86611026) (w 0x1e7445c87df0f5d 0x198444380650f06 0x19602581d50a2e 0x97c0b488571259)) (q (w 0x132407b861304c2 0x1f7c10988b9111e 0x202a058c03b00ba 0x84c45c8613042e) (w 0xe441468a0b0106 0x80401d80b1011e 0x1c4412c806500ba 0x124255853f04a2)))) (q (q (q (w 0x279407c40498062 0x167453783cc80cb 0x151c12e85170cc6 0xe6c12b83eb1042) (w 0x38a041c049038a 0x1340138065029e 0xaac0bd80b680cb 0x1674445862f0cf2)) (q (w 0x23407683cd0c42 0xe3c02880c7128a 0xec033829f00ca 0x7141f5808300ba) (w 0x7aa032c049080e 0xf341e584270206 0x198c335859d0aee 0x80435e87b50a2e))) (q (q (w 0x6d40e283eb00ca 0x91a032c0490736 0x95c410854704ba 0x78c10940838736) (w 0x17401d87df0e3a 0xc92058c39b0106 0x22e43d784cd085e 0x1e7428b8661110e)) (q (w 0x19405882010f06 0x12601880490736 0x1d3c1a880db12e1 0x4e403f813b091a) (w 0xa345058015024a 0x214c409804d0722 0xc428b86630cc2 0x1240e2819300a2)))))) (q (q (q (q (q (w 0x142032c049043e 0xa7c1c8838b009a 0xc4255853f129e 0x1dca03fc1c50092) (w 0x196024807f00ca 0x12410f804d008d 0x1cec117807a808f 0x144146843902ba)) (q (w 0xc4023838d0722 0x198c429874f09e2 0xc6024821f0a2e 0x62c01883eb0285) (w 0x1db40ec84c30ec6 0x204c2bb86990a86 0x198c330866b10a6 0x194024821f0a2e))) (q (q (w 0x1d9c3ef81ae8063 0x145c33088870ec6 0x12410f80310092 0x3aa018c0490ee6) (w 0x4941d789e51416 0xfea023c151039a 0x168c430835d0516 0x54c3928627010e)) (q (w 0xddc0c582810046 0x1a342bb866310a6 0x150c261866b109a 0x1d4428b86611026) (w 0x1aac08640498eb6 0xe2c1cf8049028e 0x75c1ca89e5002a 0x204c2a3825d0462)))) (q (q (q (w 0x71402385170cc2 0x7140df8031009a 0x109c18b825a802b 0x12ac0ca88c48093) (w 0xa40d68071050a 0x21440334051838a 0x150c2a3800704ba 0x1ee167843480cb)) (q (w 0x124146815f0875 0x3440478a010722 0xddc0a7842b00f6 0x16ac2bb8101004e) (w 0x19433d867f0c32 0x54439805d00ae 0x11c0cd823100a2 0x8d200ac031038a))) (q (q (w 0xd6c4718a6d025a 0x15fc0c5842b0092 0x19b4429884d0aee 0x145c0a786630cd6) (w 0x80435e80130f06 0x75c02880150f6a 0x714023819b0462 0x5aa00ac03106ee)) (q (w 0x20441d4405185f6 0x9b413282671076 0x89c04080a680cb 0x1c9406280a280ff) (w 0x1d444cd818b01f6 0x15dc33188530eb6 0x19ac34686611026 0x6d403940818a2e))))) (q (q (q (q (w 0x2c61f5839b084e 0x204287826d0861 0x1984409854704ba 0x2de01880150a2e) (w 0x11640d8806b03f9 0x8b40b980a680d7 0xe34218839f044e 0x1984409854704ba)) (q (w 0x266c058850f0a2e 0x198440981d90aee 0x2c628b866b0d1a 0x53c2ff83ef0fa5) (w 0x1df439480fb10c2 0x4e40fe83370162 0x20405b806b13ca 0x204c2bb854704ba))) (q (q (w 0xc428b86610cd6 0x76c21a406b802a 0x78437d83eb051a 0x144c3318853009a) (w 0x54018806b0eb6 0x1efc0828a1c809b 0x151c12e804d134e 0x2084018806b075e)) (q (w 0x97403f81ce809b 0x11640fe85470a86 0x237410980651076 0x97c007406b80d2) (w 0x10ec2eb815f1212 0x23c1c8828d136e 0x276c1f5807b01a2 0x15fc4cd84270856)))) (q (q (q (w 0x1a0430c85ab0aee 0x19c035867b0cfe 0x1740188027029e 0x1ae00a804d00ae) (w 0xd440fe80b50141 0xebc03389a70f7e 0x54018804d00d6 0x57c0dd8904809b)) (q (w 0x53c4ed80230146 0x1984409806b818a 0x19b42bf866b0aee 0x1a343a887250a2e) (w 0x3bc19f83d080f7 0x4cc05185b70296 0x49c04787e902be 0xd64194842b0722))) (q (q (w 0x6340bb850507e2 0x8b411380a7031e 0x14d4185807b1076 0x12ec13f82510e22) (w 0x7642a3854304ba 0x167440985770d1a 0x145c33186610cd6 0x1c425580150062)) (q (w 0x91a03dc04d0052 0x151c09b825d0a6a 0xa428a86611026 0xc41ca807b075e) (w 0x23c02d407b809a 0xca421583910c62 0x63c0c6850506b2 0x2bc3888535014e))))))))) (q (q (q (q (q (q (q (w 0x168c13f822d044e 0xa040a9825d0976 0xa40ec85470a86 0x22a02dc14f0956) (w 0x594053818f02be 0x7fc1168227001e 0x2424141825d04be 0x10ac1f583590bae)) (q (w 0x15dc2bf899b084e 0x19fc3408619126e 0x84c469805b0cf6 0x19c0a787df1076) (w 0x1c42558395004e 0x19a007c05d0052 0x1f7c11c405b80f6 0x1ec007805b00ff))) (q (q (w 0x3e00a8031009a 0x8aa026c3ef03bd 0x1d3441d822902ba 0x31c10080bd014e) (w 0x2994135890480b7 0x56409689a880f7 0x94448482070126 0x1ebc03d84a30a7e)) (q (w 0x4c408785cf00b6 0x2184062899b07d6 0x1ee435e818b0ec2 0x19a43f3866310a6) (w 0x276c336857f109a 0x53c28b866b0aee 0xc400980150f06 0x45a00ac00f0402)))) (q (q (q (w 0x29c0c7812304e2 0x774113822d046a 0x944484828304ba 0x20ec43083eb0a7e) (w 0x543da84ab0ec2 0x19b42bb857f13b6 0x31c28b814f0cd6 0x80400987b90f06)) (q (w 0x1d3c007c031001e 0x151c12e80d8802b 0x145c3308813091a 0x8c40e28193073e) (w 0x9743e3802480b7 0x9443ef827d022e 0x9c4255853f1076 0x960e2814f0ede))) (q (q (w 0x78411b8a0b0445 0x94393407b838a 0x5402d819b00f6 0x19ac2bb81c5008e) (w 0x3c28b866d0afe 0x56007821f0062 0x1cc012c3f1084d 0x3ec0c584c30146)) (q (w 0x1aa023c1d90a86 0x15dc4cd866d0afe 0x198440986990cd6 0x1fc393405b8a2e) (w 0x1a64023876d00b6 0x214c40985771336 0x145c33186610cd6 0xc400780150e9e))))) (q (q (q (q (w 0x3c10f800f0ec6 0x3e031800f0ee6 0x12ac29f804b0e21 0x560e2802900e2) (w 0x71411080f30491 0xe444f2819e8063 0xc4388829d0392 0x882018c015038a)) (q (w 0x7241c68711013e 0x94c024405b8772 0x204c48680308093 0x1ae00785170cc2) (w 0xeac4ff82770719 0x71400a805b00d6 0xbec083406b801e 0x1ee2f4875b03ca))) (q (q (w 0x1ec241815b0995 0xb140c380590cb2 0xb1c34a8755072e 0x221c331859d001e) (w 0x204c2a3854303ce 0x41a02cc5170cc2 0x7040ad407b8512 0x17cc03d8341087e)) (q (w 0xe5c162818702a6 0x79c44388130b3a 0x1674028810680ff 0xa04261815900a3) (w 0x198c03f86a50f2e 0x79c28b86611026 0x5540d3839080ff 0x964040c29d06c6)))) (q (q (q (w 0x13c255853f0e22 0xa4041807100b6 0x151c2a1805900fe 0x75428b86611026) (w 0x13e035800f058e 0x2024359808501f1 0x16609082ed0eba 0x16428788470861)) (q (w 0x150c12e84bb0422 0x48438883ab0a8e 0x13e410800f009e 0x36c11380c7014d) (w 0xe6415280a9015a 0x1443098059872e 0x5640a985a30062 0x12ec00381cf0986))) (q (q (w 0x150c140825d00ce 0xec43981d90a8e 0x29b4024405180d2 0x53c018825d1212) (w 0xddc0e2805b004e 0x15fc33f857710e6 0xd4046406b8d02 0xf441f580ed00c2)) (q (w 0xe6406680a90796 0xb1c21f8873072e 0x1ac33c859d1116 0xd6028867b0076) (w 0x30421d821504f5 0x58c2e385eb036e 0x122424382fb02ce 0xb1c1bb8035000e)))))) (q (q (q (q (q (w 0x192c30c805710e6 0x19c340857f0cf2 0x14433d806900d6 0x41c2618486806b) (w 0xbec17c80c880ff 0xd412f826100fe 0x19e42ce864b00d6 0x3c02b806900a2)) (q (w 0x2040c84035809e 0x1c4412c853504e6 0x974033827f0e3a 0xa403884ab0a8e) (w 0xf340d5823c80a3 0xa41f5839b0a6a 0xe5c12f815a80d7 0x175c01380191212))) (q (q (w 0x1f7c109806b00b6 0x1a04445859d0afe 0x12ac028867b0cf2 0xa400a807103aa) (w 0x21cc007803b006a 0x211c1094015809e 0x200200cc8dd00ce 0xd603a82b71076)) (q (w 0x211c00384890342 0x6433c864b00ce 0x1c44027805700d2 0x6600780150242) (w 0x4740d5803500cd 0x6401480710956 0x5409083ab0e22 0x242200ac00f009e)))) (q (q (q (w 0xc412e8a950092 0x71402d8737029e 0x6610086bd06ee 0xfbc1f88129003d) (w 0x3341e583d10316 0x22fa00fc6bd087e 0x21c01781c3094a 0x5ac0b186010bd6)) (q (w 0x1ebc40182b10316 0x167442986bd003e 0x7e1008399072e 0x18040a7804d0fa5) (w 0x1ac02d816b0e6e 0x198c2ce86bd058e 0xac4005866b0aee 0x1ed43ef87af1006))) (q (q (w 0x1e7400c8397003e 0x198c00782c706ee 0x19ac2bb8661110e 0x54005866d0afe) (w 0xe3404e82208017 0x3c09087110756 0x2c00986330016 0x2e03180150402)) (q (w 0x189c0a783170529 0x4e01187270bfe 0x1db41dc85430986 0x71416383770326) (w 0x4c1dc80aa802b 0xb1c1bb8767095a 0x19a43f387df0ed6 0x3c3358577002a))))) (q (q (q (q (w 0x2c3308813038a 0x56c0f240138a2e 0x1d9c1cb89d700f6 0x1a640f3859d0502) (w 0x221c00985470a86 0x145c33186611026 0x4e005800f058e 0x27640be82a501cd)) (q (w 0x561d5838d021a 0x30c11d83850111 0x541f588610e4e 0x198c33488530fce) (w 0x211c3b588790a2a 0x2c009874f0502 0x2c10f8821001e 0x2e005877300c6))) (q (q (w 0x1d72007c14d0049 0x1ba2009c00b0e1a 0x58c14680a302be 0x17041f582890722) (w 0x3c1e6831107a2 0xe43cc83970732 0x1f7c13481b101da 0x167400480430026)) (q (w 0x1984443866b0aee 0x2c38685150cc6 0x184005870d03a6 0x6c200ac00b0e1a) (w 0x33413483d101da 0x10fc35a80090eba 0x167416380430fbe 0x57c00040198e1a)))) (q (q (q (w 0x1bc0b183ef0146 0xddc00c87ab0562 0x241cb8853058e 0x198c007870d0d6a) (w 0x2400a866b0aee 0x145c33088870016 0x6005870d0f32 0x56005870d00c1)) (q (w 0x6e400940018002 0x6a200cc00b0002 0x8b4053816505ae 0x1c343d5883b044e) (w 0x4c13480010032 0xa7c08440138016 0xebc1ca8137080e 0x98a009c0010026))) (q (q (w 0x1c441d5870d01ba 0x400982190242 0x603180150016 0x43b740138e9e) (w 0x266c0c5811a802b 0x1d8c3b6800f1406 0x15dc330888710a6 0x145c33186990cd6)) (q (w 0x7441a3811f0ece 0x157c1258205105e 0x40058009002a 0x6e43a740158026) (w 0x56000800b002a 0x400cc0030edd 0x56a00ac00b002a 0x3c10381eb1326))))))) (q (q (q (q (q (q (w 0x1d9c12883970732 0x1dbc2af801d060e 0x19a43f3859d0012 0x19ac2bb8661110e) (w 0x214c0c5866d0afe 0x1dac3b685150cc6 0x5400980190d32 0x410f800b0002)) (q (w 0x2e0b0823e8003 0x3e3c686570efd 0x522009c0170995 0x59c10a806d0b9a) (w 0x25414980110522 0x215c2bf873311ae 0x198c33680331032 0x2ec0be85170eba))) (q (q (w 0x4200ac6b50f1a 0x57421c8145012e 0x214c3d88749094e 0xfd44f9401190ae) (w 0x660c580a2802f 0x1674073807b02cd 0x1f4421d401f82a6 0x1e32012c8531032)) (q (w 0x5400740298002 0x560c48732801f 0xbe00084a3001d 0xc625381a50145) (w 0x3c3cc89f50f62 0x198c42b800d1032 0xc2c28b86610f72 0xbc29e82510e22)))) (q (q (q (w 0x3601480710002 0x674388802f0a71 0x1e62007c071001a 0x151c04b826103f2) (w 0x145c410891d0cc2 0x3c3dc800d07d6 0x1dc00a400d8052 0x5f435a816f1182)) (q (w 0x198c42b881910a6 0x1e3428b866b109a 0x4251800f8176 0x62200ac0b3001a) (w 0x1d7407e87331382 0x206435a801102fa 0x19ac426866310ae 0x3c00a83eb0a2e))) (q (q (w 0x1dbc00680010f1a 0x19844098622801b 0x18428987b9001a 0x674388868e801b) (w 0x5fc3b781110396 0x43c6800d00e2 0x4ac052400d8f72 0xdc1f6803b124e)) (q (w 0x360068060801f 0x1b02008c8f10031 0x6ca00ac0e50152 0x19400a80fd1396) (w 0xf41648112802b 0x1cfc19e81710dd2 0x21c1cb82a501b6 0x1d4c350843f0316))))) (q (q (q (q (w 0xa040c184c30976 0x204c44385770a86 0x198c330866b10a6 0x144c0008785001a) (w 0xbe12e81468033 0x55c00085470eca 0x1e2c3a980191042 0x4fc21540198002)) (q (w 0xc401688c1029e 0x1d54261839912be 0x214c2a181d90502 0x20ac33088871026) (w 0x15dc4df86631032 0xb6289875b0cd6 0xc6335884d04e9 0x1c9404d86570ea1))) (q (q (w 0x130c09e85a50062 0xe542a181d90502 0x1984409802d02ae 0x29a016c5130eb6) (w 0x2a4152822701b6 0x42018c399072e 0x150c14080118306 0x26fc330881310a6)) (q (w 0x2064415866b0aee 0x61c00940338cc6 0x204c2a181d90502 0x198421f80330f2e) (w 0x5442882308067 0x55c000854704ba 0x19ac409884d0066 0x144c00c802d0cc2)))) (q (q (q (w 0x1e2c2be8788802b 0xa0435680108033 0x198c42988dd0a86 0x15dc4df86611026) (w 0xa4c37440118cd6 0xb60bc815f02ce 0x26fc140887902a6 0x114358866b0aee)) (q (w 0x400c80110f52 0x144c3308813002a 0x1d4c02c87848023 0x214c18b8046802b) (w 0x204c33585770cc6 0x266c02340198cc2 0x53c39581150eea 0x1e243a980150032))) (q (q (w 0x214c00680010d42 0x19ac2bb88870cc6 0x23742a3825d0976 0x150c261813d0b4a) (w 0x1984409828103b2 0xfb44d78428802b 0x19ac2bb86631032 0x130c2ff8015041e)) (q (w 0x150c331859d01f6 0x1e2a00ac6611026 0x44000801502fe 0x7d41e640118a26) (w 0x1ba200ac59d06fa 0x660a2837f042e 0x1e443da89f50316 0x198c40c88530002)))))) (q (q (q (q (q (w 0x206400c40118022 0x144a00cc8530316 0x1b421b40118022 0xce1c48853004a) (w 0xc42d280c70159 0x12ec261825d027a 0xe642a1854703b2 0xcc30986790b06)) (q (w 0xdc006803b00ce 0xa42018c2010002 0x27d402081450466 0xdc40c8857004a) (w 0x151c017821e8067 0x55c03380330cf2 0x402b82010062 0x822017c01100d2))) (q (q (w 0x257c1cb84870562 0x19e4304888b0c96 0xec46e84c90cf6 0xa5c0c4403190e6) (w 0x16ac2ea802501c2 0x237433d86790c12 0x172012c873012a 0xea41d982a507a6)) (q (w 0x1f2019c0b9134a 0x19ec30c80790b12 0x9c019819711ba 0xc40ab8067004a) (w 0x1a40008057006e 0x80401780070426 0x130c00740258022 0x3e140854303b2)))) (q (q (q (w 0x18242ce89af00bd 0xe5c007867b0cf2 0x9c112803b0256 0x804439843f124e) (w 0x401b806707da 0x6c0d180c8801f 0x122401584250526 0x15dc4af837b026a)) (q (w 0x19fc0f886090c96 0x237445a867b0cf2 0x1a44398213000e 0x1a402b800f07da) (w 0x401b80250402 0x206400a40078022 0xa0441f8823001f 0xaa008c3ed0436))) (q (q (w 0x72c00540158aee 0x93c38882491086 0x12640ca80530122 0x3425584cd085e) (w 0xb2005c74f000e 0x97c43c815313ea 0xa043a985470eb2 0x204c33188190d2a)) (q (w 0x2c00085170cc2 0x72c122400b8ec2 0x6ac00280550332 0x924126816104ce) (w 0x12a00dc20b0e22 0x14c00d819d02c2 0x960b087de8037 0x5e40b3815f01fd))))) (q (q (q (q (w 0x198c429887902a6 0x27d428b86611026 0x94331876b1032 0x98434c87650a2e) (w 0x6c000883d04be 0x6c3b980070016 0x19c005c0070016 0x9400d821e804b)) (q (w 0x1d4a005c0070016 0x4033876102fe 0x440c0401b8016 0xfb433080cb1026) (w 0x2fc55281848023 0x2174002878504f2 0x1cfc19e8337030e 0x10fc0f980910026))) (q (q (w 0x204c33488350906 0x145c33585770cc2 0x80c04c400584ba 0x43c1488253003e) (w 0x1e2443c821b0b42 0x1f9c3318857000a 0x151c336857f0cd2 0x1a84140854303b2)) (q (w 0x204c24180110eca 0xfbc1f885170cc2 0x7bc0a680e8800b 0xa0400289c3084e) (w 0x19ac2bb86630b3a 0x12ac28b86611026 0x6c005800d000e 0x5b400740058002)))) (q (q (q (w 0x1e40c837b0526 0x19ac2bb802b0d7a 0x145c331879107da 0x160058001000a) (w 0x266c039815f0ff5 0x18bc0ec89c3084e 0x182c40c88130fc2 0x361f689af0c0a)) (q (w 0x246430280cf0379 0x8c13c813f007e 0x18bc4e18427084a 0x7642a380070bc2) (w 0x1a007c3ed0502 0x3c33c867f002a 0x21cc006821f07da 0x2c00280370402))) (q (q (w 0x43a940058002 0x198c00c875a8017 0x198c40c80170a2e 0x14004800b0a2e) (w 0x2c001875c8017 0x7b43b2400b800a 0x140148003003a 0x1a000c0010016)) (q (w 0xac40c83ed1056 0x145c331866b0aee 0x600080050012 0xc010400780c2) (w 0x8005000e 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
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
  intro h25 h26 h28 h32 h41 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h81 h90 h97 h114 h122 h123 h125 h126
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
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
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
  have good : Claims4 f s2108728 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R u32 Z1168 32),Z2362,Z3690⟩,⟨(R u65 Z396 65),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2699 u114 114),Z3886⟩,⟨Z633,Z1881,Z2906,(R Z3988 u29 29)⟩,⟨Z957,(R (R Z2143 u44 44) u58 58),Z3341,Z4110⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1356,(R Z2432 u112 112),Z3737⟩,⟨(R Z468 u90 90),(R (R Z1743 u97 97) u114 114),(R Z2752 u125 125),Z3917⟩,⟨(R u70 Z679 70),(R u70 Z1935 70),Z3096,Z4014⟩,⟨Z1004,Z2214,Z3413,Z4135⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1457,Z2613,Z3783⟩,⟨Z521,(R Z1795 u97 97),Z2819,Z3940⟩,⟨Z735,(R u7 Z1977 7),Z3211,Z4038⟩,⟨(R u6 Z1077 6),(R Z2271 u112 112),Z3512,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1544 32),(R Z2645 u123 123),Z3858⟩,⟨Z574,Z1839,Z2844,Z3962⟩,⟨(R (R (R Z895 u81 81) u90 90) u114 114),Z2043,Z3295,(R Z4076 u27 27)⟩,⟨(R u7 Z1122 7),(R Z2323 u125 125),Z3615,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨Z35,Z1196,(R u126 Z2374 126),Z3710⟩,⟨(R u65 Z409 65),(R u1 Z1653 1),(R (R Z2722 u49 49) u61 61),Z3901⟩,⟨(R u6 Z644 6),(R (R Z1901 u69 69) u97 97),Z2910,Z3994⟩,⟨(R (R Z976 u28 28) u52 52),Z2161,Z3372,Z4117⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1372 u89 89) u123 123),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3746⟩,⟨Z474,Z1749,(R (R Z2777 u56 56) u62 62),Z3921⟩,⟨(R u7 Z697 7),(R u70 Z1944 70),(R (R Z3100 u122 122) u123 123),Z4020⟩,⟨Z1034,(R Z2222 u123 123),Z3433,Z4153⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1477 u89 89) u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3789⟩,⟨Z529,Z1800,Z2824,Z3945⟩,⟨(R u32 Z751 32),(R u71 Z1994 71),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4044 u56 56)⟩,⟨(R u70 Z1095 70),Z2276,Z3524,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1573,Z2680,Z3862⟩,⟨Z578,Z1847,Z2849,Z3970⟩,⟨(R (R Z919 u17 17) u27 27),(R Z2062 u112 112),Z3318,(R Z4081 u29 29)⟩,⟨(R u71 Z1139 71),(R Z2328 u125 125),Z3629,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1214 u96 96),Z2421,Z3716⟩,⟨(R u26 Z433 26),Z1698,Z2732,Z3905⟩,⟨(R u6 Z653 6),(R u6 Z1914 6),Z3052,Z4004⟩,⟨Z988,(R Z2168 u122 122),Z3378,Z4122⟩⟩,⟨⟨Z164,Z1410,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩,⟨Z501,Z1760,(R u126 Z2787 126),Z3929⟩,⟨(R u71 Z720 71),(R u70 Z1950 70),(R u126 Z3198 126),Z4026⟩,⟨(R (R Z1053 u69 69) u81 81),Z2257,Z3441,(R Z4158 u56 56)⟩⟩,⟨⟨(R u70 Z278 70),Z1481,Z2626,Z3811⟩,⟨(R (R Z553 u28 28) u44 44),(R (R Z1820 u44 44) u52 52),Z2835,(R Z3951 u29 29)⟩,⟨(R (R Z789 u96 96) u112 112),(R u71 Z2002 71),Z3247,(R Z4065 u27 27)⟩,⟨(R u70 Z1102 70),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3563,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1579,Z2690,Z3868⟩,⟨Z610,Z1851,Z2857,Z3974⟩,⟨Z931,(R u121 Z2102 121),Z3323,(R Z4087 u29 29)⟩,⟨(R u71 Z1148 71),(R u48 Z2333 48),Z3644,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u26 Z1286 26),Z2427,Z3722⟩,⟨(R Z443 u9 9),(R u50 Z1710 50),(R Z2747 u125 125),(R Z3911 u29 29)⟩,⟨(R u70 Z670 70),(R u6 Z1921 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4008 u56 56)⟩,⟨Z1000,(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3385,(R Z4128 u56 56)⟩⟩,⟨⟨Z190,(R (R Z1423 u90 90) u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3776⟩,⟨Z510,Z1778,(R Z2802 u114 114),Z3933⟩,⟨(R u71 Z727 71),(R u7 Z1965 7),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z4033 u27 27)⟩,⟨(R u6 Z1069 6),Z2264,Z3501,(R Z4164 u56 56)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u126 Z1517 126),Z2639,Z3824⟩,⟨Z561,Z1828,Z2839,Z3957⟩,⟨(R u26 Z856 26),Z2011,(R (R Z3260 u123 123) u125 125),(R Z4071 u27 27)⟩,⟨(R u7 Z1113 7),Z2307,Z3569,(R u7 Z1113 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1595 32),(R Z2694 u114 114),Z3882⟩,⟨Z622,Z1866,Z2889,Z3981⟩,⟨(R Z947 u81 81),Z2135,Z3333,Z4104⟩,⟨(R u71 Z1155 71),(R u48 Z2342 48),Z3656,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1174 32),(R u126 Z2363 126),Z3696⟩,⟨(R u65 Z399 65),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2700,Z3897⟩,⟨(R u6 Z635 6),Z1886,Z2907,Z3991⟩,⟨Z963,Z2152,Z3351,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1365,(R Z2433 u112 112),Z3739⟩,⟨Z469,(R (R Z1744 u97 97) u114 114),Z2753,Z3918⟩,⟨Z686,(R u70 Z1938 70),Z3097,Z4015⟩,⟨Z1008,(R Z2217 u123 123),Z3425,(R Z4136 u56 56)⟩⟩,⟨⟨(R u70 Z271 70),Z1462,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3784⟩,⟨Z522,(R Z1796 u97 97),Z2820,Z3942⟩,⟨Z739,(R u71 Z1988 71),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4039⟩,⟨(R u70 Z1089 70),(R Z2272 u112 112),Z3515,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1560 u27 27) u29 29),(R Z2646 u123 123),Z3859⟩,⟨Z575,Z1841,Z2845,Z3967⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),Z2049,(R u126 Z3301 126),(R Z4078 u29 29)⟩,⟨(R u7 Z1127 7),(R Z2325 u125 125),Z3616,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1202,(R Z2377 u112 112),Z3712⟩,⟨(R u65 Z412 65),(R (R Z1661 u41 41) u49 49),(R (R Z2726 u49 49) u61 61),Z3902⟩,⟨(R u6 Z648 6),Z1905,Z2911,Z3996⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2164 u122 122),Z3373,Z4118⟩⟩,⟨⟨Z161,(R Z1373 u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3756⟩,⟨Z481,Z1751,(R u126 Z2781 126),Z3922⟩,⟨(R u7 Z700 7),(R u70 Z1946 70),(R (R Z3101 u122 122) u123 123),Z4021⟩,⟨Z1039,Z2251,Z3434,(R Z4154 u56 56)⟩⟩,⟨⟨(R u70 Z275 70),(R Z1478 u125 125),Z2621,Z3803⟩,⟨(R (R Z550 u28 28) u44 44),Z1803,(R Z2829 u56 56),Z3946⟩,⟨(R u48 Z752 48),(R u71 Z1997 71),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4045⟩,⟨(R u70 Z1097 70),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3545,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1575,Z2681,Z3863⟩,⟨Z579,Z1848,Z2850,(R Z3971 u56 56)⟩,⟨(R Z923 u27 27),(R u121 Z2093 121),Z3319,(R Z4084 u29 29)⟩,⟨(R u71 Z1142 71),Z2329,Z3632,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1215 u96 96),Z2422,Z3718⟩,⟨Z434,(R u50 Z1701 50),Z2738,Z3906⟩,⟨(R u70 Z664 70),(R u6 Z1915 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4005⟩,⟨Z994,(R Z2169 u122 122),Z3380,Z4123⟩⟩,⟨⟨Z187,Z1411,(R u50 Z2560 50),Z3762⟩,⟨Z503,Z1763,(R u126 Z2788 126),Z3930⟩,⟨(R u71 Z721 71),(R u70 Z1951 70),(R u126 Z3199 126),(R Z4028 u56 56)⟩,⟨(R (R Z1055 u69 69) u81 81),Z2258,Z3443,Z4159⟩⟩,⟨⟨(R u70 Z279 70),(R u32 (R u26 Z1492 26) 32),Z2627,Z3816⟩,⟨Z556,(R (R Z1823 u44 44) u52 52),Z2836,(R Z3952 u29 29)⟩,⟨(R (R Z790 u96 96) u112 112),(R u71 Z2003 71),Z3257,(R Z4066 u27 27)⟩,⟨(R u70 Z1103 70),Z2303,Z3564,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1581 u96 96),Z2691,Z3875⟩,⟨Z616,Z1852,Z2858,Z3977⟩,⟨Z933,(R u121 Z2106 121),Z3327,(R Z4089 u29 29)⟩,⟨(R u71 Z1150 71),Z2334,Z3645,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2429 u112 112),Z3724⟩,⟨Z451,Z1715,(R Z2748 u125 125),(R Z3912 u29 29)⟩,⟨(R u70 Z674 70),(R u6 Z1923 6),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4009⟩,⟨Z1001,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3386,Z4129⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1424 u90 90) u96 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3778⟩,⟨Z512,Z1780,Z2806,Z3934⟩,⟨(R u71 Z729 71),(R u7 Z1968 7),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z4034 u29 29)⟩,⟨(R u6 Z1073 6),Z2265,Z3505,Z4166⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1528 u90 90) u96 96),(R Z2641 u123 123),Z3825⟩,⟨Z562,Z1830,Z2840,Z3958⟩,⟨(R u50 Z858 50),(R u48 Z2016 48),(R (R Z3263 u123 123) u125 125),(R Z4072 u27 27)⟩,⟨(R u7 Z1116 7),Z2309,Z3570,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2695 u114 114),Z3883⟩,⟨Z625,Z1869,Z2890,Z3982⟩,⟨(R Z950 u81 81),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3335,Z4107⟩,⟨(R u71 Z1156 71),(R Z2354 u62 62),Z3661,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1186 u56 56),(R u126 Z2365 126),Z3707⟩,⟨(R u65 Z403 65),(R u1 Z1644 1),Z2703,Z3898⟩,⟨(R u6 Z638 6),Z1892,Z2908,Z3992⟩,⟨(R (R Z973 u28 28) u52 52),Z2156,Z3352,Z4113⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1370 u89 89) u123 123),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3741⟩,⟨(R Z472 u90 90),Z1746,(R u50 Z2759 50),Z3919⟩,⟨(R u7 Z691 7),(R u70 Z1940 70),Z3098,(R Z4017 u27 27)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),(R Z2219 u123 123),Z3427,Z4137⟩⟩,⟨⟨(R u70 Z272 70),Z1468,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3786⟩,⟨Z526,(R Z1798 u97 97),Z2821,Z3943⟩,⟨(R u48 Z746 48),(R u71 Z1991 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4042⟩,⟨(R u70 Z1091 70),(R Z2274 u112 112),Z3517,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z310 71),Z1571,Z2678,Z3860⟩,⟨Z576,Z1843,Z2846,Z3968⟩,⟨Z898,(R Z2059 u112 112),(R (R Z3315 u96 96) u112 112),(R Z4079 u29 29)⟩,⟨(R u7 Z1129 7),(R Z2326 u125 125),Z3619,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1210 u96 96),Z2419,Z3713⟩,⟨(R Z417 u89 89),Z1693,Z2727,Z3903⟩,⟨(R u6 Z650 6),(R u6 Z1909 6),(R u121 Z2942 121),Z3998⟩,⟨Z982,(R Z2166 u122 122),Z3375,(R Z4119 u56 56)⟩⟩,⟨⟨Z162,(R (R Z1374 u89 89) u123 123),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3758⟩,⟨(R (R Z495 u9 9) u27 27),Z1752,Z2782,Z3927⟩,⟨(R u7 Z703 7),(R u70 Z1947 70),(R (R Z3102 u122 122) u123 123),Z4022⟩,⟨Z1045,Z2252,Z3437,Z4155⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1479 u89 89) u125 125),Z2623,Z3806⟩,⟨(R (R Z551 u28 28) u44 44),Z1806,Z2833,(R Z3949 u27 27)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u71 Z1999 71),Z3245,Z4047⟩,⟨(R u70 Z1099 70),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3547,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1576,Z2682,Z3864⟩,⟨Z580,Z1849,Z2855,(R Z3972 u56 56)⟩,⟨(R (R Z924 u17 17) u27 27),(R u121 Z2096 121),Z3320,(R Z4085 u29 29)⟩,⟨(R u71 Z1144 71),(R u48 Z2330 48),Z3641,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u26 (R u25 Z1274 25) 26),Z2424,Z3719⟩,⟨(R u26 Z437 26),(R u50 Z1705 50),Z2739,(R Z3909 u27 27)⟩,⟨(R u70 Z667 70),(R u6 Z1918 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4006⟩,⟨Z998,Z2170,Z3382,Z4126⟩⟩,⟨⟨Z188,Z1421,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3763⟩,⟨Z504,Z1769,(R u126 Z2793 126),(R Z3931 u56 56)⟩,⟨(R u71 Z723 71),Z1952,(R u126 Z3200 126),Z4029⟩,⟨Z1057,Z2259,Z3445,Z4161⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 (R u26 Z1493 26) 32),Z2632,Z3817⟩,⟨Z557,(R (R Z1824 u44 44) u52 52),Z2837,Z3955⟩,⟨(R (R Z791 u96 96) u112 112),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),(R Z4067 u27 27)⟩,⟨Z1105,Z2304,Z3566,Z1105⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1584 u96 96),Z2692,Z3880⟩,⟨Z618,Z1860,Z2886,Z3978⟩,⟨Z942,(R u121 Z2109 121),Z3328,Z4102⟩,⟨(R u71 Z1152 71),Z2336,Z3652,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1353,(R Z2430 u112 112),Z3733⟩,⟨Z454,Z1730,(R Z2750 u125 125),Z3915⟩,⟨(R u70 Z676 70),(R u6 Z1924 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4010⟩,⟨Z1002,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3388,Z4131⟩⟩,⟨⟨(R u6 Z262 6),(R (R Z1427 u90 90) u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3780⟩,⟨Z516,Z1789,Z2817,Z3937⟩,⟨(R u71 Z730 71),(R u7 Z1971 7),(R u126 (R Z3208 u125 125) 126),Z4036⟩,⟨(R u6 Z1074 6),Z2269,Z3508,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z302 71),Z1534,(R Z2642 u123 123),Z3830⟩,⟨Z563,Z1832,Z2841,Z3959⟩,⟨(R u50 (R u26 Z860 26) 50),(R u48 Z2022 48),(R u126 Z3291 126),(R (R Z4073 u27 27) u56 56)⟩,⟨(R u7 Z1118 7),Z2315,Z3611,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2696 u114 114),Z3884⟩,⟨(R Z627 u69 69),(R Z1874 u5 5),Z2896,(R Z3986 u27 27)⟩,⟨Z951,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3337,Z4108⟩,⟨Z1158,Z2360,Z3665,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1190,(R u126 Z2372 126),Z3708⟩,⟨(R u65 Z405 65),(R u1 Z1647 1),(R (R Z2721 u49 49) u61 61),Z3900⟩,⟨(R u6 Z642 6),(R (R Z1900 u69 69) u97 97),Z2909,Z3993⟩,⟨(R (R Z975 u28 28) u52 52),Z2158,Z3353,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1371 u89 89) u123 123),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3742⟩,⟨(R Z473 u90 90),Z1748,(R u50 Z2760 50),Z3920⟩,⟨(R u7 Z694 7),(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123),(R Z4018 u29 29)⟩,⟨Z1032,(R Z2220 u123 123),Z3432,Z4139⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1476 u89 89) u125 125),(R (R Z2617 u49 49) u52 52),Z3787⟩,⟨Z527,Z1799,Z2823,Z3944⟩,⟨(R u48 (R u32 Z749 32) 48),(R u71 Z1993 71),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4043⟩,⟨(R u70 Z1093 70),(R Z2275 u112 112),Z3521,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1572,Z2679,Z3861⟩,⟨Z577,Z1846,Z2847,Z3969⟩,⟨Z905,(R Z2061 u112 112),Z3317,(R Z4080 u29 29)⟩,⟨(R u7 Z1130 7),(R Z2327 u125 125),Z3620,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1213 u96 96),Z2420,Z3715⟩,⟨Z421,(R u50 Z1696 50),Z2729,Z3904⟩,⟨(R u6 Z651 6),(R u6 Z1912 6),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4003⟩,⟨Z986,(R Z2167 u122 122),Z3376,Z4120⟩⟩,⟨⟨Z163,Z1409,(R u121 Z2525 121),Z3759⟩,⟨(R (R Z500 u9 9) u27 27),Z1754,Z2783,Z3928⟩,⟨(R u71 Z717 71),(R u70 Z1949 70),(R Z3103 u123 123),Z4023⟩,⟨(R (R Z1051 u69 69) u81 81),Z2253,Z3439,Z4157⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1480 u89 89) u125 125),Z2624,Z3810⟩,⟨(R (R Z552 u28 28) u44 44),Z1812,Z2834,(R Z3950 u27 27)⟩,⟨(R u48 (R u32 Z758 32) 48),(R u71 Z2000 71),Z3246,(R (R Z4063 u27 27) u29 29)⟩,⟨(R u70 Z1100 70),(R (R Z2300 u47 47) u61 61),Z3550,(R u70 Z1100 70)⟩⟩,⟨⟨Z315,Z1578,Z2683,Z3866⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1850,Z2856,Z3973⟩,⟨Z929,(R u121 Z2100 121),Z3321,(R (R Z4086 u29 29) u56 56)⟩,⟨(R u71 Z1146 71),(R u48 Z2331 48),Z3642,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u26 (R u25 Z1277 25) 26),Z2425,Z3721⟩,⟨(R u26 Z440 26),(R u50 Z1707 50),Z2745,(R Z3910 u27 27)⟩,⟨(R u70 Z668 70),(R u6 Z1920 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4007 u56 56)⟩,⟨Z999,(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3384,Z4127⟩⟩,⟨⟨Z189,(R (R Z1422 u90 90) u96 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3775⟩,⟨Z506,Z1777,(R u126 Z2794 126),(R Z3932 u56 56)⟩,⟨(R u71 Z726 71),Z1958,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4031⟩,⟨(R u6 Z1060 6),Z2263,Z3446,(R Z4162 u56 56)⟩⟩,⟨⟨(R u7 Z295 7),(R u126 Z1516 126),Z2636,Z3823⟩,⟨Z560,(R (R Z1825 u44 44) u52 52),Z2838,Z3956⟩,⟨Z845,Z2005,(R (R Z3259 u123 123) u125 125),(R Z4068 u27 27)⟩,⟨Z1110,Z2306,Z3568,Z1110⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1585 u96 96),Z2693,Z3881⟩,⟨Z619,Z1864,Z2888,Z3980⟩,⟨(R Z945 u81 81),Z2117,Z3331,Z4103⟩,⟨(R u71 Z1153 71),(R u48 Z2340 48),Z3654,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1354,(R Z2431 u112 112),Z3735⟩,⟨Z460,(R (R Z1742 u97 97) u114 114),(R Z2751 u125 125),Z3916⟩,⟨(R u70 Z677 70),(R u6 Z1925 6),Z3095,Z4013⟩,⟨Z1003,Z2203,Z3390,Z4134⟩⟩,⟨⟨(R u6 Z263 6),Z1456,Z2594,Z3782⟩,⟨Z519,(R Z1794 u97 97),Z2818,Z3938⟩,⟨(R u71 Z732 71),(R u7 Z1974 7),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4037⟩,⟨(R u6 Z1076 6),(R Z2270 u112 112),Z3510,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1543 32),(R Z2644 u123 123),Z3854⟩,⟨Z569,Z1833,Z2843,Z3960⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z2034 u56 56),(R u126 Z3292 126),(R Z4074 u27 27)⟩,⟨(R u7 Z1120 7),Z2317,Z3613,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R u32 Z1611 32) u64 64),(R Z2697 u114 114),Z3885⟩,⟨(R Z628 u69 69),(R Z1876 u5 5),Z2902,(R Z3987 u29 29)⟩,⟨Z954,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3339,(R Z4109 u56 56)⟩,⟨Z1163,(R u126 Z2361 126),Z3689,Z1163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
