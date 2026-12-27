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
private def s2108305 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139649252048936) (lf 286725) (lf 286725)) (lf 128655344107691) (lf 1080978823360086160) (lf 17249067249)) (node (lf 1450129) (lf 1396149973036613654) (lf 6241869901) (lf 3391797)) (node (lf 7969714099905612644488) (lf 69823216672815) (lf 136905372803241) (lf 3342701)) (node (lf 1306066984232058915) (lf 128107668906181) (lf 140203773452495) (lf 13422362631))) (node (node (node (lf 73735) (lf 128655343566906) (lf 73735) (lf 73735)) (lf 15906218149) (lf 121510599237781) (lf 3178761)) (node (lf 46730922074131) (lf 136351858475160) (lf 140202699612367) (lf 3375425)) (node (lf 120407194820755) (lf 1441185969645944864) (lf 131407546245347) (lf 3383707)) (node (lf 56628003282983) (lf 129207314800843) (lf 9445818464107210014896) (lf 17046683655))) (node (node (node (lf 630813) (lf 16107864148) (lf 630813) (lf 630813)) (lf 16040468655) (lf 999917878962077846) (lf 3227925)) (node (lf 47830836387863) (lf 105015911276699) (lf 7315431461) (lf 3375445)) (node (lf 12684861589) (lf 1630279) (lf 1639370194860736556) (lf 12214255621)) (node (lf 26940786663433) (lf 14027432133) (lf 141303956054201) (lf 15435874321))) (node (node (node (lf 1433745) (lf 136354877866086) (lf 1433745) (lf 1433745)) (lf 1080961229026295952) (lf 1794139) (lf 3211559)) (node (lf 118209782210711) (lf 12685107357) (lf 131407277777095) (lf 3490145)) (node (lf 12819095703) (lf 1646665) (lf 69826438291503) (lf 1966213)) (node (lf 8560118009301034123400) (lf 13893198023) (lf 25636626542) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 696339) (lf 3162371)) (node (lf 1812111379) (lf 105015642742935) (lf 12839352759550854397980) (lf 3522869)) (node (lf 1269787) (lf 140200551866551) (lf 1117024664621465768) (lf 3252619)) (node (lf 3020202019) (lf 7969930299079227113608) (lf 9372026984762097385646) (lf 14362001415))) (node (node (node (lf 1122439) (lf 116561655005256) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 120960776315028) (lf 3195149)) (node (lf 5704458261) (lf 11584834534455803985946) (lf 1144036915530088654) (lf 3522881)) (node (lf 981871590655615122) (lf 581699) (lf 131407411962059) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 7315497035) (lf 9445818463007429755056) (lf 11274616849))) (node (node (node (lf 1679505) (lf 126458199326806) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 119311441764505) (lf 3277079)) (node (lf 84022336846697872777953286) (lf 855787295844155546) (lf 195720318058532) (lf 3490133)) (node (lf 1302559) (lf 56630687899719) (lf 15906726093) (lf 13422862408)) (node (lf 1333091880732491784) (lf 15906480325) (lf 140754200232120) (lf 1966097))) (node (node (node (lf 1695879) (lf 139653681234026) (lf 1695879) (lf 1695879)) (lf 12550824083) (lf 1558296054712582170) (lf 3457321)) (node (lf 18143619768341) (lf 4228341807) (lf 1071984270166999238) (lf 3424613)) (node (lf 1318945) (lf 1477224663142154308) (lf 132507192090831) (lf 17046741118)) (node (lf 58827026554915) (lf 16040714439) (lf 210015244632126) (lf 136349643374616)))) (node (node (node (node (lf 172037) (lf 16107618358) (lf 172037) (lf 172037)) (lf 11879686315) (lf 745539) (lf 3227907)) (node (lf 10403094675) (lf 855785096552431766) (lf 14832853197) (lf 3473719)) (node (lf 50031738707987) (lf 140200551833759) (lf 1925227) (lf 3449251)) (node (lf 335909) (lf 8560262142083443753096) (lf 132507192107185) (lf 15435874311))) (node (node (node (lf 40134926082057) (lf 128656283091016) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 1761367) (lf 3326221)) (node (lf 117108525670547) (lf 1414163272302936090) (lf 1144036915261587614) (lf 3162439)) (node (lf 2214830101) (lf 5167980613) (lf 1071986469458690250) (lf 1106053)) (node (lf 127005875314855) (lf 6241755205) (lf 3080313) (lf 13422362641))) (node (node (node (lf 1417373) (lf 139652339056726) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 136903762026697) (lf 3490073)) (node (lf 100615582834835) (lf 499771) (lf 196819964190790) (lf 3359067)) (node (lf 2080595991) (lf 118211393167559) (lf 1080994218401956012) (lf 14362386518)) (node (lf 101716705222821) (lf 5436465223) (lf 17248919741) (lf 17046683665))) (node (node (lf 927837191354318982) (lf 20670021652) (lf 122610245001371) (lf 3260715)) (node (lf 1261025489527668744) (lf 4228309023) (lf 1071983720075411622) (lf 3359079)) (node (lf 270365) (lf 119310502125765) (lf 132507192058031) (lf 10200743943)) (node (lf 10994736874783114616866) (lf 5436465229) (lf 141304358756543) (lf 109962437656616)))) (node (node (node (node (lf 1220741) (lf 116560715481146) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 5704818709) (lf 3482023)) (node (lf 12013756563) (lf 136901614297241) (lf 995415378645057692) (lf 3391803)) (node (lf 102814874558611) (lf 4228358193) (lf 1630363545496281162) (lf 3187075)) (node (lf 1368103) (lf 12175256455500821782594) (lf 141303419347153) (lf 1966087))) (node (node (node (lf 110512261243017) (lf 117661971955796) (lf 110512261243017) (lf 110512261243017)) (lf 91277957943850287122169894) (lf 122609976533143) (lf 3260687)) (node (lf 954848893111279748) (lf 103916399648939) (lf 23622975520) (lf 3457357)) (node (lf 10537361557) (lf 117111747322053) (lf 1071985919098699946) (lf 10200743941)) (node (lf 1035927981531652230) (lf 14027432139) (lf 3080313) (lf 14362001425))) (node (node (node (lf 647199) (lf 136354072559706) (lf 647199) (lf 647199)) (lf 132503030849705) (lf 977398781112287384) (lf 3277083)) (node (lf 118209782161559) (lf 4094124061) (lf 1612349146650951718) (lf 3318163)) (node (lf 14966595743) (lf 963883583378350214) (lf 61030076833839) (lf 15436128358)) (node (lf 6789194545579406164104) (lf 14027448523) (lf 17181802684) (lf 102264782405656))) (node (node (lf 401425) (lf 1499191) (lf 120960977551514) (lf 3244337)) (node (lf 119307280507017) (lf 34638576148527) (lf 136904835915977) (lf 3391851)) (node (lf 88521156264080) (lf 128107668906183) (lf 131407411994831) (lf 12214255623)) (node (lf 129205167038635) (lf 132505178595529) (lf 140754602934462) (lf 126455112319016))))) (node (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (lf 1417261) (lf 712789) (lf 141304358969585)) (node (lf 1712273) (lf 105015777091763) (lf 6241869853) (lf 3424565)) (node (lf 7969822186296669536392) (lf 96114251522628260181950494) (lf 132506789159081) (lf 3244399)) (node (lf 1351717) (lf 119310502109321) (lf 140203773452463) (lf 13422878792))) (node (node (node (lf 188423) (lf 16107651130) (lf 188423) (lf 188423)) (lf 15906349229) (lf 119311307415701) (lf 3211529)) (node (lf 5704425491) (lf 136351858360472) (lf 140202699612319) (lf 3408193)) (node (lf 120409073901723) (lf 175926021586976) (lf 131407546245323) (lf 3408255)) (node (lf 56628540153895) (lf 119860593524939) (lf 8892402629997261095088) (lf 17046757502))) (node (node (node (lf 9887797121271134814212) (lf 136353669906516) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 122060220711062) (lf 3277077)) (node (lf 47832447000599) (lf 105015911211163) (lf 23891640388) (lf 3391829)) (node (lf 14832345237) (lf 56629748359235) (lf 16175177963) (lf 12214902838)) (node (lf 26940786647049) (lf 14832771277) (lf 136904835801273) (lf 15436226662))) (node (node (node (lf 1695889) (lf 139653412798566) (lf 1695889) (lf 1695889)) (lf 1080961228892078224) (lf 6241869899) (lf 3227943)) (node (lf 6715326495144419672198) (lf 103916332482716) (lf 131407143526599) (lf 3514795)) (node (lf 14966579351) (lf 44535120453701) (lf 13503584176538181550126) (lf 16643981317)) (node (lf 8560118009301034107016) (lf 14966972619) (lf 210015244632126) (lf 126454038577176)))) (node (node (node (node (lf 9798992004) (lf 119858981978166) (lf 9798992004) (lf 9798992004)) (lf 4094009381) (lf 745559) (lf 3187075)) (node (lf 172051) (lf 855785096552530086) (lf 121510733455565) (lf 3359031)) (node (lf 32437673631771) (lf 140200551866543) (lf 1080992019110232232) (lf 3375481)) (node (lf 303139) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 14362402902))) (node (node (node (lf 1237127) (lf 117661166649416) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 118761551593620) (lf 3244301)) (node (lf 5704491029) (lf 1414164371881812010) (lf 1004422578034032798) (lf 3547567)) (node (lf 1286173) (lf 1613893) (lf 131407411962027) (lf 3539327)) (node (lf 88859811120685952419553286) (lf 5436448837) (lf 1859763) (lf 11275477032))) (node (node (node (lf 1286277) (lf 128657222615126) (lf 1286277) (lf 1286277)) (lf 16040452263) (lf 136903762043081) (lf 3375385)) (node (lf 84023517438318590189256710) (lf 846779546229620890) (lf 195720318058532) (lf 3539285)) (node (lf 2214846491) (lf 56630687883331) (lf 15906726061) (lf 14227767301)) (node (lf 101716705222823) (lf 15906611405) (lf 136904768684216) (lf 1966225))) (node (node (node (lf 1433759) (lf 16644964472) (lf 1433759) (lf 1433759)) (lf 102266796662930) (lf 122610379350219) (lf 3522857)) (node (lf 1261025489527685140) (lf 4228341791) (lf 1071984270166999206) (lf 3457381)) (node (lf 2214846489) (lf 1477220814650114056) (lf 132507192090799) (lf 1187847)) (node (lf 58827831894059) (lf 16040845519) (lf 210015244632126) (lf 139648178307096)))) (node (node (node (node (lf 303109) (lf 136351656640566) (lf 303109) (lf 303109)) (lf 11611234469) (lf 745491) (lf 3260675)) (node (lf 12013707411) (lf 855784546461073558) (lf 14832853149) (lf 3506487)) (node (lf 10404224882845128286226) (lf 860289795624386718) (lf 61030211084363) (lf 3473785)) (node (lf 368677) (lf 58829979623499) (lf 141303419363561) (lf 15436144742))) (node (node (node (lf 79790579942186610048679940) (lf 16107765832) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 188022327394326) (lf 3162383)) (node (lf 117108525703317) (lf 1414164371814563866) (lf 23623073872) (lf 3424585)) (node (lf 4093878293) (lf 5704851525) (lf 1071986469458690218) (lf 1187845)) (node (lf 127005875364007) (lf 7315497029) (lf 3080313) (lf 13422960712))) (node (node (node (lf 1679517) (lf 126458467762266) (lf 1679517) (lf 1679517)) (lf 3288703017) (lf 119311307448473) (lf 3162395)) (node (lf 118207768879251) (lf 4094124077) (lf 196819964190758) (lf 3391835)) (node (lf 4228112407) (lf 127007486189767) (lf 1957999) (lf 14630469637)) (node (lf 101716168319113) (lf 7449747535) (lf 17248788669) (lf 17046839422))) (node (node (lf 1187857) (lf 20669825044) (lf 122060556427466) (lf 3309867)) (node (lf 101715094462613) (lf 8523341879) (lf 136905372803303) (lf 3408231)) (node (lf 270361) (lf 128106595147973) (lf 140203907735759) (lf 10201653272)) (node (lf 10994736881380318609451) (lf 5436465225) (lf 140203773386943) (lf 116559507521576)))) (node (node (node (node (lf 1351813) (lf 117660227125306) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 51132995510293) (lf 3514795)) (node (lf 801725406134829203) (lf 136901614182553) (lf 122610245099727) (lf 3522875)) (node (lf 120407060603027) (lf 4228358177) (lf 1630363545496281130) (lf 3219847)) (node (lf 30239321546787) (lf 120410416455883) (lf 141303419347121) (lf 1966215))) (node (node (node (lf 6198790635083801870468) (lf 119860995244116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 122060287959238) (lf 3293455)) (node (lf 1237015) (lf 103916399648923) (lf 193520221159456) (lf 3178833)) (node (lf 12684861595) (lf 112163609419908) (lf 1941613) (lf 10201636888)) (node (lf 1384489) (lf 13758980293) (lf 3080313) (lf 14362484822))) (node (node (node (lf 647215) (lf 139652607492186) (lf 647215) (lf 647215)) (lf 132503030833321) (lf 1117012018962530456) (lf 3359011)) (node (lf 100615985488019) (lf 499757) (lf 131407277777123) (lf 3375457)) (node (lf 10671579287) (lf 1035941177416278150) (lf 69826438324303) (lf 15704342533)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 17181671612) (lf 109961363914776))) (node (node (lf 663569) (lf 170428463505446) (lf 122060489179290) (lf 3260721)) (node (lf 119309428007063) (lf 34638576148511) (lf 136904835915945) (lf 3457387)) (node (lf 2617548835) (lf 119310502125705) (lf 131407411994799) (lf 12214919222)) (node (lf 129205167055019) (lf 132505178579145) (lf 1153061708313116862) (lf 128654135607336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109963377180726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703019) (lf 745557) (lf 17249018097)) (node (lf 1204243) (lf 101717107957927) (lf 6241820749) (lf 3473717)) (node (lf 7969822190145161576584) (lf 105015911309487) (lf 136904835670185) (lf 3285391)) (node (lf 2751766563) (lf 128107668971721) (lf 8855513644349823500462) (lf 14227767303))) (node (node (node (lf 319495) (lf 136351925076026) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 121510330671253) (lf 3227913)) (node (lf 1946361877) (lf 1531963) (lf 140202699579599) (lf 3440961)) (node (lf 120409073868947) (lf 175925887369248) (lf 130307900334283) (lf 3441023)) (node (lf 56628540137507) (lf 128656686547147) (lf 9445818464107209818288) (lf 10200743953))) (node (node (node (lf 1286289) (lf 139652204838996) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 119311441764553) (lf 3211543)) (node (lf 47832446984211) (lf 855787295844221098) (lf 23891640356) (lf 3424597)) (node (lf 14832607389) (lf 47834058006599) (lf 132507057873101) (lf 12482723845)) (node (lf 1333091880732508196) (lf 15906513101) (lf 140754200363224) (lf 15704342545))) (node (node (node (lf 1302663) (lf 16108044394) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 6241869851) (lf 3408169)) (node (lf 7895918115861830975622) (lf 1564735) (lf 127008828350631) (lf 3375461)) (node (lf 14966841503) (lf 40136939708425) (lf 132507192090855) (lf 16644087928)) (node (lf 1400875) (lf 16040714443) (lf 25636626494) (lf 128653061865496)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 712771) (lf 3195139)) (node (lf 188435) (lf 855785096552530070) (lf 14832853205) (lf 3408183)) (node (lf 50031738724379) (lf 140200551866527) (lf 1117020816129196200) (lf 3408249)) (node (lf 3020234789) (lf 8560262138234951729288) (lf 132507192107241) (lf 14630469639))) (node (node (node (lf 1368199) (lf 119860189937736) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 120960574849172) (lf 3260685)) (node (lf 83418980732527781374738436) (lf 1414164371881811994) (lf 1144036915530088606) (lf 3178821)) (node (lf 2214830107) (lf 4899512387) (lf 131407411765419) (lf 1105925)) (node (lf 100617059377319) (lf 6241787981) (lf 1851570) (lf 12215001142))) (node (node (node (lf 1417349) (lf 16107880534) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 119311441666201) (lf 3408153)) (node (lf 84023517546408279781031942) (lf 855786745484361882) (lf 1892455) (lf 3359063)) (node (lf 2214846487) (lf 56630687948871) (lf 16175177933) (lf 14228168788)) (node (lf 101716168335497) (lf 8707854109071898132676) (lf 1153058409375531192) (lf 16643981329))) (node (node (node (lf 1695903) (lf 17047617662) (lf 1695903) (lf 1695903)) (lf 4093943829) (lf 122610379350171) (lf 3195179)) (node (lf 1261021641035644936) (lf 8523341883) (lf 1044962122311188646) (lf 3506533)) (node (lf 270367) (lf 1477224663142154248) (lf 140203907735783) (lf 1105937)) (node (lf 58827831861283) (lf 8781650092566125297862) (lf 141304358887647) (lf 100066832859176)))) (node (node (node (node (lf 565253) (lf 139650191573046) (lf 565253) (lf 565253)) (lf 12684992683) (lf 1744981) (lf 3416479)) (node (lf 10403111059) (lf 101717107875993) (lf 14832804045) (lf 3522871)) (node (lf 10404368998033204142098) (lf 1144019321196232862) (lf 61030211084331) (lf 3506553)) (node (lf 11275640964) (lf 58829979639883) (lf 141303419347177) (lf 15704342535))) (node (node (node (lf 79791760533807327459983364) (lf 136352864600136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 122610110881991) (lf 3211535)) (node (lf 702645114753925252) (lf 105016045559979) (lf 23623073824) (lf 3457353)) (node (lf 6241361941) (lf 5704884293) (lf 1071986469458493610) (lf 1089553)) (node (lf 819750800968704134) (lf 7315628109) (lf 3080313) (lf 14227767313))) (node (node (node (lf 1679533) (lf 128657491050586) (lf 1679533) (lf 1679533)) (lf 11215841098488869093392) (lf 136903762026649) (lf 3195163)) (node (lf 100615985504407) (lf 4094124061) (lf 1612349146650951718) (lf 3178845)) (node (lf 10805829783) (lf 127008023060679) (lf 69826438324327) (lf 14630821978)) (node (lf 128105521160357) (lf 5302214727) (lf 15906611389) (lf 92369177608216))) (node (node (lf 139273) (lf 169328817504276) (lf 122060556427418) (lf 3359023)) (node (lf 119307280507029) (lf 8523341871) (lf 132506789404873) (lf 3424615)) (node (lf 88521290514576) (lf 119311039013063) (lf 140203907735727) (lf 11274616839)) (node (lf 102816082665643) (lf 5436448841) (lf 140754603065566) (lf 117659019165736)))) (node (node (node (node (lf 1613957) (lf 119859250413626) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 1531274456545656852) (lf 3547567)) (node (lf 1220629) (lf 101717040758936) (lf 140202699612375) (lf 3309887)) (node (lf 120409073885339) (lf 175926021685296) (lf 1630362445917274154) (lf 3416479)) (node (lf 56627600613411) (lf 129206509478091) (lf 141303419314385) (lf 16643981319))) (node (node (node (lf 7379382255801213173892) (lf 126458065109076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 122060287959190) (lf 3178773)) (node (lf 30238247673875) (lf 103916399583387) (lf 15772475619) (lf 3211601)) (node (lf 14832345243) (lf 116561655931012) (lf 7315742797) (lf 11274616837)) (node (lf 26940786663461) (lf 14832738507) (lf 141303956185305) (lf 14630469649))) (node (node (node (lf 9961593105864873607174) (lf 128658296356966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 797232803100295312) (lf 1117012018962432152) (lf 3391779)) (node (lf 118208171532435) (lf 499741) (lf 128108608643271) (lf 3408225)) (node (lf 12819095707) (lf 1035945575462789254) (lf 69826438324271) (lf 15704563818)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 15839494332) (lf 116558433779736))) (node (node (lf 1187977) (lf 170428463505430) (lf 1810525) (lf 3309873)) (node (lf 119309428007061) (lf 69823216705591) (lf 128108608430249) (lf 3178861)) (node (lf 2885984291) (lf 128106595147913) (lf 140203773485263) (lf 12482723847)) (node (lf 102266259734699) (lf 941365585509941392) (lf 140203706269886) (lf 16107503656))))) (node (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 696387) (lf 141304291852528)) (node (lf 1543675923) (lf 105015777091735) (lf 6241820701) (lf 3506485)) (node (lf 7969822190145161560200) (lf 105015911309471) (lf 1117024664621465800) (lf 3482023)) (node (lf 2751766563) (lf 119311039013001) (lf 9372026984762365821102) (lf 14228185172))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 1433647) (lf 120960776315076) (lf 3178765)) (node (lf 46731190542357) (lf 33539064422427) (lf 140202699579551) (lf 3506497)) (node (lf 837756402579759250) (lf 4765294659) (lf 130307900334251) (lf 3473791)) (node (lf 56628540203047) (lf 1679437) (lf 9445818464106941382832) (lf 10201735192))) (node (node (node (lf 1417361) (lf 119861129461846) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 136903762043093) (lf 3227927)) (node (lf 47832447049751) (lf 855787295844221082) (lf 23891312676) (lf 3473749)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 132507057873069) (lf 12483338298)) (node (lf 1333088032240467976) (lf 14832738501) (lf 140754200363192) (lf 15704662122))) (node (node (node (lf 1433735) (lf 136355146301546) (lf 1433735) (lf 1433735)) (lf 12282388627) (lf 6107521051) (lf 3424553)) (node (lf 1253401) (lf 4228341815) (lf 131407143297191) (lf 3391845)) (node (lf 8191210140627843104918) (lf 44535120437257) (lf 140203907735787) (lf 17046683653)) (node (lf 58827831877675) (lf 14966972615) (lf 210015244632126) (lf 16107372568)))) (node (node (node (node (lf 73733) (lf 128655075131446) (lf 73733) (lf 73733)) (lf 7315365933) (lf 712723) (lf 3219847)) (node (lf 10134659219) (lf 828762948696850582) (lf 121510733455517) (lf 3424567)) (node (lf 50031738740763) (lf 140200551833775) (lf 1117024664621220008) (lf 3424633)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 132507192107217) (lf 14630838362))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 990910679573102740) (lf 3293453)) (node (lf 117108257235091) (lf 11584834534455803985946) (lf 1144036915530023070) (lf 3342661)) (node (lf 1946378261) (lf 5704818755) (lf 129207851638955) (lf 1089543)) (node (lf 127005338443943) (lf 7315529805) (lf 2039929) (lf 12483436602))) (node (node (node (lf 1679493) (lf 136353804124246) (lf 1679493) (lf 1679493)) (lf 8781505959783715651750) (lf 136903762043033) (lf 3424537)) (node (lf 87421443301523) (lf 1548349) (lf 61029808136231) (lf 3490135)) (node (lf 4228128799) (lf 98531217785703672605851654) (lf 16175177901) (lf 14362001413)) (node (lf 128105521160359) (lf 1695823) (lf 17248919773) (lf 16644186232))) (node (node (node (lf 1695919) (lf 139654620758136) (lf 1695919) (lf 1695919)) (lf 20670021668) (lf 121510733373595) (lf 3244331)) (node (lf 1261025489527685128) (lf 4228309039) (lf 1071984270166769830) (lf 3539301)) (node (lf 2214830105) (lf 1477224663142137864) (lf 132507192058063) (lf 1187975)) (node (lf 10994520702001000833058) (lf 1712209) (lf 141304358887615) (lf 102265856147496)))) (node (node (node (node (lf 1122437) (lf 109963645616186) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 6241820693) (lf 3449251)) (node (lf 12013723795) (lf 136901614297257) (lf 14832803997) (lf 3359035)) (node (lf 87421711769747) (lf 1144019320927797406) (lf 59930564976683) (lf 3539321)) (node (lf 11544076420) (lf 58829979607107) (lf 132507057856721) (lf 15704580202))) (node (node (node (lf 79791760605864921497911300) (lf 139651399532616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 122610110881943) (lf 3244303)) (node (lf 7822122132367603810436) (lf 105016045559963) (lf 193520221159456) (lf 3244363)) (node (lf 6241624093) (lf 97926090784102505085681668) (lf 1062978719843958954) (lf 1187973)) (node (lf 1035923583082487942) (lf 100344827939109294114947140) (lf 3080313) (lf 14228267092))) (node (node (node (lf 918828892453732484) (lf 16107913306) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318524526761) (lf 136903761928345) (lf 3244315)) (node (lf 118208171548823) (lf 4094124077) (lf 196819494158374) (lf 3277149)) (node (lf 12819112095) (lf 127008023109831) (lf 61030076833871) (lf 15435874309)) (node (lf 101716705222793) (lf 7449731147) (lf 17181802716) (lf 100065759117336))) (node (node (lf 270353) (lf 169328817504276) (lf 999920078253801626) (lf 3178801)) (node (lf 101715094462601) (lf 8523341855) (lf 132506789404841) (lf 3457383)) (node (lf 88521290481808) (lf 114912455614601) (lf 140203773485287) (lf 11275395112)) (node (lf 129204361732267) (lf 12396576851988690042896) (lf 140754603065534) (lf 119858042454056)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 121510599237829) (lf 3383707)) (node (lf 1677893651) (lf 136351858475176) (lf 122610245099679) (lf 3350935)) (node (lf 102815008776339) (lf 175926021685280) (lf 1630363545428901930) (lf 3359103)) (node (lf 30239724216359) (lf 129207314784459) (lf 9445818464107210014928) (lf 16644104312))) (node (node (node (lf 7379454313395251101828) (lf 128657088397396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 118761685827734) (lf 3195157)) (node (lf 30238650343447) (lf 105015911276715) (lf 15705358563) (lf 3342673)) (node (lf 10805813397) (lf 116561924366468) (lf 7315742765) (lf 11275378728)) (node (lf 22542605918217) (lf 15906480331) (lf 141303956185273) (lf 14630920282))) (node (node (node (lf 1302673) (lf 16108011622) (lf 1302673) (lf 1302673)) (lf 1080961229026328720) (lf 1117012018828214424) (lf 3522851)) (node (lf 118209782145171) (lf 12685107373) (lf 128108608643239) (lf 3440993)) (node (lf 14966579355) (lf 1035945575865442438) (lf 69826438291535) (lf 1966085)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 2089087) (lf 117657945423896))) (node (node (lf 1319057) (lf 170427993604118) (lf 6241869909) (lf 3375413)) (node (lf 6789122479188201341064) (lf 69823216705567) (lf 136905372803273) (lf 3309933)) (node (lf 2886000675) (lf 119311039013061) (lf 140203773485231) (lf 12483354682)) (node (lf 128654538801323) (lf 1080978823360118928) (lf 17249067257) (lf 136350717116456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c6093800700ad 0x10fa439c4e50525 0x18d402e487581b2 0x183438d863490ef) (w 0x69c43cc00500ba 0xd5421d487b834a 0x21fe250847290fb 0x152402b48818742)) (q (w 0x1c2c2d848838a96 0x1a2a443c61f110b 0x222e38588898e42 0x189a446c5b704f6) (w 0x223e02186090e32 0x224e0558891800a 0x18a244ac6090009 0x18d4314c0430c1e))) (q (q (w 0x225e134800a8c6b 0x15a44cc2e11105 0x64c447489b8922 0x12f42d6488f800a) (w 0x128c2508070913b 0x22860d1827a913f 0x1baa451c0c304f9 0x49423a48a58c32)) (q (w 0x22a604e8272914f 0x22ae18684a70bf9 0x1a44456c7070ded 0x31c062887a915f) (w 0x22ce38e870c9163 0x18042fa48b58dce 0x1c245cc573116f 0x11d245dc30d0616)))) (q (q (q (w 0xefc2eb42bb8576 0x22fe30185f4917b 0x23061f4824d00e1 0x9c418f80e904f9) (w 0x185c33f86a10d1e 0x3a638f87250c3e 0x22f2461c4470879 0xccc26348bd877a)) (q (w 0x231e39086f0918b 0x68c13984d70cfe 0x19c638286709193 0x112c21f48cb8cb2) (w 0x22cc34048cd86aa 0x169a467c5b71167 0x111421f48d18ada 0x2356388872491a7))) (q (q (w 0x19a430c87130b75 0x23661aa88d291af 0x236e009801104e5 0x198a46ec61f0d2d) (w 0x99c00546638e12 0x185437384c691bf 0x127422148e18e1a 0x22d645a85b691c7)) (q (w 0x239626888c70e15 0x1c2c473c7210e3d 0x23ae2dd85e311d3 0x1b0a476c8a50d09) (w 0x1c1c36348ef8e3a 0x186c36448f18dd6 0x1c7434082728d93 0x23d62db870d11e7))))) (q (q (q (q (w 0x187c34b82d10555 0x23a42da46978cfe 0x185438685b491ef 0x1a2630e868891f3) (w 0x1a2a47dc8cf04dd 0x127c22148fd910e 0x235e46b81c691ff 0x19fa480c49d08e9)) (q (w 0x111c21f49039112 0x241e22385c8920b 0x19fa484c4470b95 0x15b42fb490b91ce) (w 0x187c38f85e0921b 0x126c1d0847a921f 0x19a630c86689223 0x1792489c2650519))) (q (q (w 0x245e30f89158e3e 0x16d448cc8e90bc9 0x247648b867e9237 0x68c3ab84f30ebd) (w 0x185434088da923f 0x1c6c32a49218c9a 0x248e17985e48cab 0x176a492c2f304f5)) (q (w 0xc5a493c47d059e 0x2484078492982ca 0x24860b98011001e 0x1a9430b870f0b65) (w 0x194e38c86529257 0x1a82496c6170e1d 0x109a350c68b0e42 0x13fc2e2492f8672)))) (q (q (q (w 0x235646a85e29263 0x15a499c6e30ca1 0x1c7437349358a9e 0x24e647b85e0926f) (w 0x16d249dc71d0d01 0x24f6328861b0e2a 0x12e449fc3d30bc1 0x250e49d86a29283)) (q (w 0x1b7a4a2c4f30b89 0x1b1425d89478c2e 0x252612480708977 0x1b6a4a5c93b0c99) (w 0x253e2f0894d91ce 0x17d24a8c35509d1 0x255625289538b02 0x255e1328309058d))) (q (q (w 0x1d2a4acc1b109d5 0x153449a495b8806 0x5400984c6926b 0x199e388866692bb) (w 0x19aa4afc55f0bc1 0x1bc426b466b8c3a 0xb324b0c8850c3e 0x5cc0784963824a)) (q (w 0x259e27285ac92cb 0x10724b4c2cf058d 0x18143af44bb8976 0x25b62d5853292d7) (w 0x23d6009801111e9 0x1c9a4b7c34909a1 0x25c637585e30c32 0x71a4b9c8c70dc9)))))) (q (q (q (q (q (w 0x1c84366491f923e 0x25d639086e48d9b 0x245a4b5c96b0ec5 0x3c48f497785da) (w 0x19942e2891f8026 0x1cf413986810c2a 0x4414c829b0e82 0x248439c844f0026)) (q (w 0x248439c844f0b92 0x25ee22a895a92f3 0x1854332891f0b8a 0x1d0439e82730d02) (w 0x4c00882990536 0x247c4bd85c8923f 0x248439c89790e9e 0x172a48fc76312d6))) (q (q (w 0x100c3a7496b889e 0x25ee17985e292f3 0x17924bec47d0969 0x154c49c497f85fa) (w 0x23d647a891e9303 0x178235ac7070d69 0x13d427549838aa6 0x261e224843e930b)) (q (w 0x26261f283d90b4d 0x49a44dc4931135 0x11cc22180950926 0xc4078498b88f6) (w 0xbc221878a931b 0x15c42d3498f8056 0x264e1e3833e9323 0x7824cac8bd0745)))) (q (q (q (w 0x125c49a49978362 0xcfa4ccc5db0bb2 0xbb42f3499b8776 0x267605482708bcf) (w 0x22524cfc5a90f95 0xb9416248958c16 0x268e19984c29343 0x16c43e749a58f66)) (q (w 0x26a63138042934f 0x26ae24e84050f7d 0x23424d6c3490f76 0x234604180810c02) (w 0x26be054817301d5 0x17dc4d8c6010f95 0xb4413749b38aa6 0x1f3c225835e936b))) (q (q (w 0x1bc430f870b0b6e 0x154c0cc834109aa 0x140c2d381dd0716 0x20403e80630ede) (w 0x9fa4dbc4cd0106 0x1bdc06186190d22 0x66414b84d50f5a 0x7740f183490aa6)) (q (w 0x14043dd87a70b4e 0x20403e844708aa 0x5cc07744d58106 0x1e9c0b984b89373) (w 0xd241b187bb0892 0x9c24dec4d11377 0xb4415680050112 0xc2430787af0c1a))))) (q (q (q (q (w 0x6a42fb866105ca 0x1a043b5873304f2 0x1eea307c1bb0d32 0xa8413e84491162) (w 0x1eb43b5873300e6 0x26cc3e949bf85ca 0x5ec30789bf0aaa 0x1f4c2ab85590aa6)) (q (w 0xb4418f460f8aaa 0x1ebc4dfc1731367 0x9ec3d689c18612 0x11243d385f705ca) (w 0x183c26b83490f76 0x26f42a985550fa6 0x187c378868b065a 0x185c36f86a50e16))) (q (q (w 0x13543e785b70e1e 0x26dc3d983330f6e 0x183e3e381830656 0x7640cc89bb09ad) (w 0x185c37886df0c1e 0x16dc385870f0c3e 0x13543e7808100fa 0x26dc3d983330f6e)) (q (w 0x1bc226ac1830656 0x130a307c4d3110e 0x117a26ac6e709aa 0x1edc4d6844301f6) (w 0x1ecc1a487bb0682 0x26b60528270910f 0x182430586270086 0x1ccc0398413000a)))) (q (q (q (w 0x11243df87a70ed6 0xd0c3dd8887091a 0x134c268817b0692 0x16dc385861f0de2) (w 0xb3c3e787b30d02 0x7640cc860e8c13 0x1f3c2ec85d70c12 0x154c2c585010a06)) (q (w 0x14fc29e85a50b52 0x18c03084d50a76 0x1f1c041808100fa 0x1f4a26ac4cd0306) (w 0x1bc426985550c02 0x1f3c2d8870b0c3e 0x7640f181990b7a 0xe62304c08100fa))) (q (q (w 0xe6628f851b0752 0x1f4c1d4c5550bc1 0x187c38f86010c1f 0x17043e785b10e16) (w 0x60c3e384d50c12 0x182624684aa89ab 0xc9226ac4d50f95 0x1f4a443c20b040e)) (q (w 0x187c38f88d11246 0x6c43d685bb0e16 0x20403e84f703ba 0x26de0c184d50f86) (w 0x82c4ddc2070639 0x26f64be85dc8417 0x5c431ac63500b9 0x2940b780ea9387))))))) (q (q (q (q (q (q (w 0x271e0b98324938b 0xa4a306c71b0c19 0x26dc3e549c985ca 0x9ec46a868e936f) (w 0x169c3e9855305e6 0x272e041808111a2 0x111c3d983330f6d 0x272c3e549cd8896)) (q (w 0x6640d885c10f5a 0x1f3c27d81dd03c6 0x1f426a87c3136e 0x175a26ac1830102) (w 0x29c44849b78c0a 0x1dac39980730142 0x20429d899e8143 0x1c8432540a78106))) (q (q (w 0x6443d5499f8d16 0x130a26ac4d51397 0x22424e7c53d066a 0x121c4e8c4070812) (w 0x27560d184d693a7 0x30c4ebc2e704f9 0x276e206889493b3 0x13524eec55509a5)) (q (w 0x14043e548f991f2 0x20403e81e313bf 0x1edc4d585f893c3 0xbcc3dd87d3088e) (w 0x9fc13d80c305ca 0x7743d687a70332 0x6443d582970536 0x17040c1808100fa)))) (q (q (q (w 0x135430a868d0b86 0x272a4d5c8f90f9e 0x23e43e789ab13c2 0x27413b48f98306) (w 0x155426849ab859e 0x186434289aa93c3 0x186647c84c50dd6 0x13124f1c58b0b4d)) (q (w 0x279638f861f0dca 0xc7c30ec61d0d51 0x108405c46a98e56 0x14ec3e589b713cf) (w 0x39c02287370c32 0x27a645a84c48c33 0x23e44f5c8cf04ed 0x18643e782cf013a))) (q (q (w 0x27b630085d68c33 0xbb44f7c173063d 0x27ce30085d893e3 0x18644fac53b0bb1) (w 0x27e617685e493ef 0x26f24fdc3a508f5 0x16d438786170dbe 0x27dc30287cf02e6)) (q (w 0x26f630c853b0f96 0x22d44de88f90989 0x15444f385dc93ef 0x1cdc4fb87cf0c0a) (w 0x39c0248047008a 0x27a43e749fd8c32 0x2806210849893ff 0x13124f2c9e50bc1))))) (q (q (q (q (w 0x23c420e497192e2 0x27dc3e789cd0992 0x2441d2847b0962 0x11f421087b7016e) (w 0x12402287370bb6 0x27f404e806300be 0x23e40738619137a 0x1240228a00816f)) (q (w 0x27f430c80b70bb6 0x17fc4f385da816f 0x2dc4ff80450e6e 0x26f430c80e711f2) (w 0x5ae0b584b8816f 0x9dc30cc2cf0bb9 0x1a0437384c50a76 0x1f3c2d8870d0c2a))) (q (q (w 0x108604e84550842 0x1084478c4030f6d 0x26f647c80b70f4e 0x23124f3c7210cfd) (w 0x11343d989f7916a 0x10843db89bd0f76 0x1f3c47c80b70f4e 0x27f620187ba937b)) (q (w 0x10843db89bd089e 0x2de47c80b70f4e 0xa3a053c605014d 0xb942f24421852e) (w 0x27fe246842c937b 0x1cdc246833b0859 0x100c3db80b70092 0x169a500c40b0f7e)))) (q (q (q (w 0x17842a98a038c0a 0x280422888f0940b 0x281e27f87ca91e3 0x28063e584ff1401) (w 0x9ba504c40b0f7d 0x154c2d14a0b859e 0x187c38f8a04941b 0x1f2c05384c50dca)) (q (w 0x280447c80830102 0x29c3e54a058fa6 0x284619f838a941f 0xd041a487b308a2) (w 0x169c3e1855309a2 0x12439b860311a2 0x2814041808100fa 0x1314372861f0de2))) (q (q (w 0x280647c8a01141e 0x159c502c5430b49 0x1c2a509c0830102 0x27f43db4a158d9a) (w 0x28660b984b4942f 0x131a50dc19104e5 0x64413b4a1d8322 0x12d44a3870e943f)) (q (w 0x2a4a3c1730b6a 0x10a510c76f0e6e 0xd7c5084a238a7e 0x18c3b780490e6e) (w 0x1eaa508c08300fa 0x1b8c3494a258346 0xb4415646cf8d9e 0x28a60d284d2944f)))))) (q (q (q (q (q (w 0x248a515c0d90209 0x2214516c61f0e3e 0x28be25e8530910b 0x2312518c5430b15) (w 0x28d61378a3391da 0x1c4437a4a378322 0x1a3a51dc7251473 0x28f6392868f8e22)) (q (w 0x9ca51fc1a309a5 0x28643d34a418152 0x13e4225838e9487 0x2916041807d06aa) (w 0x1782523c53b0985 0x292637a86170e4a 0x171426a89cd0991 0x1692053c511014e))) (q (q (w 0x1ecc2c58333148e 0x18405384ff09e6 0x1444041808100c6 0x1c2c2d887cf0c0a) (w 0x1c8c30f86150dca 0x13cc2d340a78e3e 0x20c040860509ab 0x169c2e785a28b17)) (q (w 0x10a525c0830102 0x268c20e820d0262 0x1ecc4e78333118a 0x182c3138a4b09ea) (w 0x12d40a7805d0c66 0x185c36186e70dbe 0x16c4386870f0c2a 0x15543e1858b0f9e)))) (q (q (q (w 0x17942a982370ab6 0x1ccc03980a70bc2 0x1f1c3e9847d0ed6 0x181449c87ce814f) (w 0x20452585530b52 0x2452361c5430106 0x1c2c163861f05ca 0x1f3c2d585b103fa)) (q (w 0x164c30285350a62 0x150c03080470ba6 0xccc50e49158d86 0x14043d987ab149b) (w 0x1c2c2d887cf09fe 0x14ac1664a4f8dca 0x1eb41328a518b5a 0xb9417682f30f5e))) (q (q (w 0x293c30f871f0bd2 0x150c2d285530d86 0x29c48a80810106 0x1264235846d0f96) (w 0x1edc02480450fa6 0x127424c40a7942e 0x1240228a17014e 0x1b0e4ba868a814f)) (q (w 0x1dbc143835b087d 0x1dbc1ad491580c6 0x644262497580c6 0x294e25f85ac949f) (w 0x1a2c30f86e5149d 0x25d421f80bb0502 0xb9448a87ad0346 0x2042d285f70a76))))) (q (q (q (q (w 0x1eac27f85c90106 0x171427987c30a02 0x2956195842a8503 0x19fc37284c71356) (w 0x4a40ff82cc94af 0x1eb421f826501be 0x134c26881a30682 0x64452b861f0de2)) (q (w 0x17142c6828094af 0xa0630080a7088e 0x137448a85031395 0xa1c141843f0b5a) (w 0x10fc27b89748507 0x140c4a387a701e6 0xcac2158283053e 0x185437384c50986))) (q (q (w 0x16342d985f70e1a 0x1e9a141c7cf0a76 0x3cc04e836501da 0x10fc21587b30176) (w 0x130c1a0832b071e 0x1bc4373865109a2 0x1c5430f86150c36 0x1f0c2d9870b0e1a)) (q (w 0xa0c52588d10aa6 0x29c23e808300fa 0xa043e786010a76 0xa0e47c89e881db) (w 0x9c4143c31b0969 0x1a2c34086df04fa 0x1c3c30f86150c2e 0x1eb42da870b0e1a)))) (q (q (q (w 0x41c05d80d9013a 0x3b44a387a7020a 0xa0c23e807f00fa 0x284c29d82810f9e) (w 0x288c26140ed8c02 0x182c1b183f50c4e 0x17428186330f66 0x1eb40d181a70f56)) (q (w 0x5c40b6843f01b2 0x12cc25a834107a2 0x1b9c36f84d309a2 0x187c30a86170de2) (w 0x16c4385870d0e1e 0x1e9c3b5873300e6 0x251c3d38449128e 0x1eac52b82e28503))) (q (q (w 0xa043e784470a02 0x18402f8047008a 0x3644c342818f8e 0x15b414087c28507) (w 0x16a42d285530be6 0x180450980ed13e6 0x29c23e80830102 0x154c2fb40ed893a)) (q (w 0x1bc413d84d305ca 0x27452a42818d16 0x185616789f48c17 0x9ba076c0ed0f95) (w 0x123425746178322 0x186e053806300be 0x1f406c82990209 0x3b430d461f80fe)))))))) (q (q (q (q (q (q (q (w 0x18c02f860881db 0x9c2053c0ed014e 0x14b41d240ed813a 0x182605d827c8a5b) (w 0x1b8230dc12513f5 0x26c42fc46278dc6 0x1b9e2aa89388dc3 0x251a378c94d0969)) (q (w 0x25363d3891588fa 0x1c1c4bac6f709a1 0x27d620587ba9397 0x25364a687cf088e) (w 0x12644a6844913e9 0x25363df80450092 0x172472c8e50b61 0x222436046378c6e))) (q (q (w 0x289651284d29447 0xb1c09480950879 0xbb43d687af04ca 0xb9402f804505e6) (w 0x295e30287ca94ab 0x150c3e185550f8d 0x2042a985a50b16 0xa645214a598106)) (q (w 0x28962808a249487 0x18c5258a310b51 0x28c6041808100c2 0x28943d68a430b91) (w 0x1c8437a86db1462 0x1784392871f0e22 0x1f2c52c89450f86 0x177c52b894d08fa)))) (q (q (q (w 0x9bc4f382808e3f 0xc240c887ad0346 0x1eac2ec82cf05c6 0x15b4280858d0f86) (w 0x17e42e285f50f96 0x11452b871f0fa6 0x1c7e4a680a7008e 0x27d434586090879)) (q (w 0xb942d9870b0e42 0x25343df80a70bf2 0x22143e9871f0f9e 0x17624f3c71f0f9e) (w 0x17d4184858d05c6 0x29c02380450bf2 0x1f1a4f3c9e70f5a 0x154c2aa85a50a86))) (q (q (w 0x1c4439285e1144b 0x279c3e985b30e1e 0x1c7c3e780830102 0x20c0408a248e1f) (w 0x1c3e38787c293cf 0x1f4c4fa8a551235 0x1efc05385d30c02 0x1c3c38f87cf129a)) (q (w 0x10ec1a088e48e1f 0x1f3c3e1894d014e 0x1c3c52585530e3e 0x18c1af838e8e1f) (w 0x2896041807d0ede 0x1c3e3df870f13e9 0x28c6300856d0be9 0x13dc3408a1b0f55))))) (q (q (q (q (w 0x154c3868a4b0e3a 0x10ac04e89390b62 0x1eec21d83550676 0x1c3c51887d31412) (w 0x253405387370092 0x12643e5871f0f9e 0x3aa340c0450092 0x254163470f8152)) (q (w 0x2536199841c8e3f 0x237e39b876f11bd 0x49a504c2a103c1 0x17c0228a438132) (w 0x1b8605386e094ab 0x1eb252dc2f30fa5 0xb943704a5d85e6 0x14bc16646e194b6))) (q (q (w 0x2ec13e87ac94b7 0xc241d2898a94bf 0x13441a0844314be 0x1c1c39086f70d16) (w 0x154c2d887130e16 0x17e42fa87c305ca 0x1243008a131462 0x1a04053805f00c6)) (q (w 0x1944387468b8f96 0x16d40b987150dc6 0x1eec05d80d90f4e 0x1946340848d0f6e) (w 0x292c383855312e9 0x117c2da83790e26 0xd04340848d0b5e 0xd6a371c7cb0f86)))) (q (q (q (w 0x1dbc03186e3089a 0x13742718a4a8dc7 0x1b8c46f85ad0def 0x29c3288443087a) (w 0x14ca328c7bb0f96 0xe942a1856503fa 0x16b444b8a5508f6 0x1dbc03180490dee)) (q (w 0x29c03080470e6e 0x1aac34a46e38d02 0x1bde39285e48d2b 0x1944387ca5d1235) (w 0x19463dd868b0fa6 0x1aca345c44510f9 0x14bc23d46b38e22 0x18c503835a90fb))) (q (q (w 0x1b8c3e548978ede 0x10ec2e288970dc7 0x29c3dd86510f9e 0x25d64e58726912f) (w 0x19443e78a57112d 0x193e388864e912f 0x1dbc03186e306b5 0x19443e788970896)) (q (w 0x288c20e46e38f76 0x273437080a904fa 0x11f400580df0f5a 0x12343db87370ede) (w 0x2ec44b844f0f4e 0x19443e786e30886 0x194605386810f76 0x16b2370c7110dd1)))))) (q (q (q (q (q (w 0x13cc3e546e384ca 0x1b1638886c48dd3 0x12343db84030ca1 0x17fc2fa46818d02) (w 0x225e18482928edf 0x19224e5c2e50bf9 0x17406486390e0a 0x6400e842c940f)) (q (w 0x640a089349447 0x13444b984c29497 0x2164228882c92e7 0x214c1a4897294ab) (w 0x10a409d847914aa 0xcac00e8935074a 0x153429d840b085a 0x23b413749739496))) (q (q (w 0x2976228833a94ab 0x2a319c7190c65 0x1d640054a5f8f06 0x25cc4f647938f26) (w 0x154c2b685670ae6 0x29861d2847692e7 0x102c41d489f913e 0x153449a813b113e)) (q (w 0x25cc3c3874d13da 0x25ce2b385750ae6 0x112c531c35b0885 0x16342fc85c502c2) (w 0x1e1c03889ed094e 0x15d42b988391086 0x5842214a658ada 0x129c1ad85f914cf)))) (q (q (q (w 0x29ae032844514d3 0x297600e8a5d109d 0x111c535879f00e1 0x15cc214842d14ba) (w 0x292c2a6856d0aea 0x25cc3008a6513da 0x64452a8a4e92e7 0x2996202882c94bb)) (q (w 0x1e0c49a813b113e 0x15d42b985670e92 0xa0244fc9ed0a9a 0xa5c0ee87d70332) (w 0x1dcc39d87d5007a 0x9c413780a90306 0x1bac39087070d0a 0xccc51b84c30dca))) (q (q (w 0x164429d82cf113e 0x18044f6858d0b8e 0x164625385f88503 0x22ec2c846eb8622) (w 0x29743d5459180e2 0x180c2d38501113f 0x9c245dc0830102 0x132405486ef0d12)) (q (w 0x273447c87b70f4e 0x16342e28447089e 0x27b429d8a131176 0x10c432885db059e) (w 0xf0c2eb46518c06 0x165e2cb88bb87fa 0x1fca4e6c4470851 0x2974535c7f7080a))))) (q (q (q (q (w 0x175452589cd14db 0xc4c11f85a50a76 0x24143c34a6f859e 0xbc3c18777146e) (w 0xc3c03889058056 0x13fc280859714de 0x1294253849d059e 0x180c32885f70bea)) (q (w 0x3c44a582708b2f 0x1dcc01881730152 0x1c43c187770f0e 0xff23c1c29d061e) (w 0x8fc2d085a70a9a 0x112c3c182970626 0x171c2e28447089e 0x17dc25284a70b2e))) (q (q (w 0xb3c32886030bea 0x163e2c788ba8b2f 0x5143c1c21b05c5 0x214a45dc5d70b52) (w 0x25cc2b68281080a 0x4ec48082818b5e 0x22ec11185d505c6 0x171414d844b0b1e)) (q (w 0x165c2b985010b8e 0x21c22c7c6030ca2 0x17e423a815d0276 0x17142278281093a) (w 0x27b4111854d0b1a 0xa0630186510b2e 0xb8a438c4050f0d 0x126245dc281028a)))) (q (q (q (w 0x129c2fc81611186 0x22ec02a890500e2 0x165c2b98575059e 0x5142c786030ca2) (w 0x5744fd458f8502 0x17e44c780711177 0xa042c7849d0922 0x159c32886030862)) (q (w 0xa062cb85750ae6 0x20722c7c44b1261 0xb442cbc819080a 0x74215490194da) (w 0x252e4cc89318032 0x2402438c8710f1d 0x16342fa849d1296 0x14ec32885c50a02))) (q (q (w 0x180c2c7828113e6 0x27cc29d890092e7 0x111c301858f0502 0x15d42d3490192e6) (w 0x5845314a6d84b2 0x21c4534807094c7 0x29be25288b894d3 0xf2c1fe8a6d14d1)) (q (w 0x24042ed89f30a02 0x180c2c786510502 0x21c42c8428194de 0x240618585f690e3) (w 0xa044388a698aea 0xa0653786030ca2 0xb3c53489050b21 0x17144a589730a02))))))) (q (q (q (q (q (q (w 0x163c3288281088e 0x2522140ca6f0c06 0x10d42778591805a 0x251427985f7094e) (w 0x1944301856d1462 0xa06140887194de 0x263c2ba8a6300e1 0xa0424e85f90bea)) (q (w 0x180c2c786510862 0x171a140c87114de 0xd8c2594651853a 0x2416223894a90e3) (w 0xff24a4c2e704f5 0x180c2e243c5878a 0x14c02a82e29297 0x7540e9839092e7))) (q (q (w 0x75623f894683a7 0x263e24b849500ad 0xd641ed83e90b45 0x1bd646a86f494c7) (w 0xd242d88a150865 0x5840b288c291ab 0x4ec45e8056942b 0x29b623a84730446)) (q (w 0x1542537c48d0bb6 0xab2538c05300a2 0x6c41454a7385fa 0x1ac638c86b094eb) (w 0x1c7a38cc49d0bf9 0x15dc2fe471f84d2 0x141422b85cc94ef 0x29e616780ec8b9b)))) (q (q (q (w 0x29ee116822b04f5 0x124b6c96d0589 0x2ec13f460d8c1a 0x1b3c2194a7d8332) (w 0x18ba367c0c304fe 0x9ea317c0430db2 0x12e253fc237046a 0x18cc02e4a8187de)) (q (w 0x2a0e0fc82c48c67 0x2a162a2854700ad 0x1be2543c15f058d 0x1c4434146f98e3a) (w 0x1bee38386fa8d07 0xe8425e85790a61 0x16841ef85a88e23 0x2a2e1d084729513))) (q (q (w 0x97a546c26514e9 0x744cd42118422 0x2a3e1dd83a49337 0x65a0cac01b0329) (w 0x7419d4a918036 0xcfe00e833e8677 0x6e20dbc02d036d 0x1fc0ba41b9805a)) (q (w 0x97e040825e82eb 0x6d205cc0190171 0xac07241b5805a 0x38e01580e281cb) (w 0xf2460c02f1181 0x1fc0bc403d8052 0xee014803a82f3 0x98a0bbc07f02ed))))) (q (q (q (q (w 0x20413042638102 0x976040825c84c3 0xffa05ac0190169 0x20c1fe43ff8106) (w 0xfe014803e87fb 0xd6a19ec01d0679 0xbc1ae435b805e 0xd66017835886bb)) (q (w 0x10021afc02f06bd 0x744c944018106 0x284e3008a129327 0xf1230fc44f0c3d) (w 0x20410843c58106 0x65e10981968423 0xfda01bc00f006d 0x3c019421380f6))) (q (q (w 0x3e00780348067 0xd3a01ac015066d 0x940d54337804e 0x6a601281a88357) (w 0x332064c0230191 0x4405640cd8046 0x95603c8254815b 0x1732065c0230195)) (q (w 0x264529434f8536 0x17360178a6287ef 0x22c243dc02510f5 0x184400248b18046) (w 0x1630980048c23 0x10a309c62d0085 0x18c4021462b8c56 0x18b631c805c8087)))) (q (q (q (w 0x60202ec63b00b9 0x197c0c046318cb6 0x60632e81808c73 0xeda11cc6750471) (w 0x1a6a1dbc7070d72 0x1aac31c463b8d56 0x196e39086d08c73 0x8e2318c7210c61)) (q (w 0x1c7434c42398e42 0x197e38e86d28cbb 0x18fa0c0c71d0301 0x1c6c336463f8e36) (w 0x189638486248cdb 0x191a320c7090c81 0x1c2430846478e12 0x19d6382867a8c23))) (q (q (w 0x184a002c7050009 0x1c1431646138e0a 0x17636c805c8c5b 0x2a021c69f0085) (w 0x1a4005402b8056 0x19ee396800a80d3 0x2a00fc01f0015 0xb400540298052)) (q (w 0xbe017800a805b 0x2a032c0650015 0x1db4005406780ce 0x1a6e3c7800a8d33) (w 0x2a34fc77f0015 0x1dcc00546ab8eee 0x1b463cb800a8d73 0x2a369c7a30015)))))) (q (q (q (q (q (w 0x1dec00546d98f3e 0x1c1e3c3800a8e0b 0x2a384c78b0015 0x24038400b8f36) (w 0x1c639880708013 0xca01bc021006d 0x8400740338042 0xde03a8036801f)) (q (w 0x3a019c0750065 0x5c01e400f80ea 0xee00b803a807b 0x84201fc017007d) (w 0x6c0cb42118476 0x8ee006867a832f 0xa200fc72f003d 0x1cd434c4029802e))) (q (q (w 0x1c639b80708cf7 0x1a7a34cc7550d35 0x1cfc355469b8e8e 0x1aae39d86b88d3f) (w 0x1b4235cc74914bd 0x1da436946d18eba 0x1b663b286d88da7 0x1c1a382c7430e09)) (q (w 0x1d4438447078e9a 0x2e3b0800a8e13 0x131238dc681136d 0x85c29c418f831e) (w 0x13e42e5471d8a62 0x109a396c4510e43 0x1cc61cf846b0676 0x11ac247871d00ad)))) (q (q (q (w 0xbc01684f08eab 0x1dce02981268edb 0x1d523bbc0df0519 0x109a053c0a70916) (w 0x9aa0a1c42b0286 0x1f401f4755800e 0x1dee0b180e4807f 0x1dfe03480650961)) (q (w 0x12a6256806d0951 0x1624256c06b0961 0x248c401478787d6 0x1e3e0af81268f17) (w 0xd7a3c5c9f90f15 0xac21f479787ce 0x2a14298479b805e 0x18c02f84ae8f3f))) (q (q (w 0x26de0af81288f47 0x168a52fc0c30865 0x1f521bfc37f0702 0xf9c1c74a63938e) (w 0x7dc29a4a9387ba 0x2a5e1688616952b 0x25de2da89770e15 0x12d44a084850c69)) (q (w 0x195632a88769533 0x2476176891d152d 0x24743fb4a9b904a 0x1a2454b4a9d90b6) (w 0x2a8629d85d6953f 0x1fca551c72313f1 0x14fc0c74aa5923a 0x2aa614c85c6954f))))) (q (q (q (q (w 0x2162555c405108d 0x100c5554aad8b66 0x2abe20588389557 0x1a62555caab1076) (w 0x17223dfc7bf0012 0x12e2558c29908ae 0x1712559c07b00ee 0xb9c40a4ab589f2)) (q (w 0x2ae6320862a956f 0x172255dc1111121 0x2afe22a8abd8532 0x2b0605680050c85) (w 0x1fd254ec40b1539 0x2a7654e8851123a 0x2474561c9770ffd 0x233e4678a96958b))) (q (q (w 0x2b144378ac79002 0x2b2e2d5828c9593 0x131443b853d0c51 0x2b3e0868ac0959b) (w 0x1caa568c2fd04f9 0x17944f78ad38c3a 0x2b5e0a2849895ab 0x104c208810f10f1)) (q (w 0x1ac635886ac95b3 0xa3256dc18d04dd 0xfd42594add81b2 0x26a4570c48115bf) (w 0x2b96224842695c7 0x9c2356c6330d59 0x67443c4ae785a2 0x36421e4ae98342)))) (q (q (q (w 0x9ca576c44915d7 0x24dc49d84c70c16 0x11a42ab8ad88c17 0x135c2ac8513033a) (w 0x19fc32d887109a2 0x109c04e847d04e6 0x1314263832b0856 0x64430586f30dba)) (q (w 0x196c54f86ee8cb7 0x196e3e887a10ece 0x2a7e43184f310d9 0x196e22385c50cb6) (w 0x196c41b84ff10d9 0x225232dc4470b8a 0x150426b86fd033a 0xb8c23e820310e2))) (q (q (w 0x104c20885d7028a 0x131c29d83b3120a 0x6442668a5d0a16 0x218c41b84470b8a) (w 0x189c43689450b1e 0x1a1434388a5115a 0x111c32d8a9705a2 0x1d9c1528ac710de)) (q (w 0x196e40087d30f42 0x216a438c0311371 0x182a32dca9d0cb6 0x1e4431a49058322) (w 0x111c2e24ac78f82 0x2bbe48e865a95b3 0x239c17fc2ff0bc9 0x15742ad870b0c6e))))))))) (q (q (q (q (q (q (q (q (w 0x25fa578c9390b62 0x1fb4474c5b311d2 0x62c0f6818095e7 0x1c3420884130c22) (w 0x2bc42ae86630356 0x2bcc13c89390b62 0x1dd439e87a90dce 0x8ac1688a628303)) (q (w 0x2b443f681a90532 0x183421f86610176 0x2774268818b0682 0x1a3c51c860b0c3a) (w 0x104439287230e56 0x1cf42aa85e10826 0x1ff2330c4470eea 0x172433087f9128a))) (q (q (w 0x1fdc0c087ff088e 0x60632d8a9d15de 0x2b40f886710c85 0x1fb41038a7b0316) (w 0xa6418e826f04e2 0x81e3ea82d10b92 0x112410385b50ffd 0x27bc08681110faa)) (q (w 0x197430e82ad0556 0x1cac341868f125a 0xb442f287250e46 0x105454e87f705da) (w 0x1c020c0c1810cb6 0x602103c5410086 0x18420c0c65b123a 0x121456f465b8826)))) (q (q (q (w 0x101c20488948cc3 0x1c063418a968ce3 0x240c54b4a638e4a 0x2b4620c84c6953b) (w 0x12143144adf84e6 0x24745354aef890e 0x101442d4af18302 0x2bc457ac84515e7)) (q (w 0x18ec39541818302 0x2bc62b284e88c77 0x114457bc3c90675 0x2be62468429085a) (w 0x22f423c80910f1d 0x29bc57c814100ae 0x176c2eb82231446 0x1141714a6f891a))) (q (q (w 0x176c2eb8223054a 0xf8c5474045891a 0xa940228a6e95f3 0x2bee44185d8808b) (w 0x29b62ed8a6d0bad 0x2112022c0451549 0xa9402287d314de 0x1a0c30b40458302)) (q (w 0x12342ed82cf0e4a 0x2bfe0c888fa95fb 0x2b0e5618afd13f1 0x2a92566c55d1599) (w 0xb3c57f4aa59586 0x2114437848d0bb6 0xb2552caa51002 0x1145524ac38012))))) (q (q (q (q (w 0x8a432a40458302 0x9c418e8089022a 0xbb416882ad0556 0x1c8c32e87250d06) (w 0x9c232ac72b0c3a 0x2bf616c8aa58156 0x2c0624381710969 0x45432c867504a9)) (q (w 0xab4138805b0112 0xbb41688655063a 0x1cac30e87230cba 0x16e392868315fa) (w 0x1956168816d063d 0x9bc32a819300b5 0xbb43ba87a908c2 0x1874392868305a2))) (q (q (w 0x16e17685e50e56 0x27bc4a1c94304e1 0x112c1c84afd8152 0x2c16054894c9607) (w 0x7c608a88cb03e1 0x16a465c44b1569 0x187c3dd405b923a 0x12ca30fc7ad0f4e)) (q (w 0x64456f493f927e 0x2ad6386893b126e 0x10243084adf8b6a 0x712583c637080e) (w 0x2b0a117c22f046a 0xd5421f4b0986ae 0x2c3606c8b0b889a 0x1842587c2670da5)))) (q (q (q (w 0x2af2588c657080e 0x163c4364abd889e 0x1a1c499898d106e 0x1fac054817304e2) (w 0xb441738815157a 0x6441688a349627 0x172422b8837146b 0x100c4284b158532)) (q (w 0x2b7c4378b13162f 0x68c54f4b139002 0x2a5c33f888904f6 0x113c55e85c5102a) (w 0x4b45888114953f 0x195418f80c50336 0x1a8c13e827b055a 0x19fc49d888911ba))) (q (q (w 0x2c5440a8a9705a2 0x1d9c2308a9f10a2 0x200456f886f0f42 0xb4457e40c59626) (w 0x31446ec7eb025b 0x71a02dc05b1626 0x2254312819d001e 0x2ac05189a90c56)) (q (w 0x11402d8180801f 0x16e39185e4808b 0x31620384090c19 0x3120c0c33306d5) (w 0x113c5754a9f8316 0x9d605582749623 0x40a0c2c1851121 0x2c4441c4b1381b2)))))) (q (q (q (q (q (w 0x12e258ac8070fba 0x15544304b1987e6 0x10cc04680c89637 0x2ae655c80ac8193) (w 0x3ba58ec5b50f39 0xdb258fc153029e 0x22321a2c3f3068a 0x24ec50d488d8346)) (q (w 0x2c862da870d1437 0x26b2591c2ed0259 0x64456649ad85b2 0x2c9e32e86a2964b) (w 0x2ca609c80910169 0x94595c191038d 0x6cc2784b2d8042 0x12e41d684b4965f))) (q (q (w 0x2cc60af8478875b 0x2c92599cb2908f1 0x57c04d4b258ab6 0x2cde1f384ae966b) (w 0x187459cc2ed137d 0x16b259ec72b1677 0x19040564b3f84ce 0x2cc659884728c83)) (q (w 0x2d064e68b2908e9 0x27e25a1c3730675 0x1a9459c4b45967a 0xb3c15647018e02) (w 0x1c8622b8720968f 0x11456286050ff9 0x25d44af4ac5923a 0x21324bac55f068e)))) (q (q (q (w 0x2d2640887e71622 0x10a25a5c3bb08f1 0x11242144b4d891a 0x22a60c188a8969f) (w 0x12d25a8c445084d 0x18aa5a9c171026a 0x18144364b558c4a 0x2b140228ac916af)) (q (w 0x2b26594842c808b 0xeec19d4b5988ea 0x134a5aec42716b7 0x5cc1914b5f833a) (w 0x9d616c827496c3 0xb8a5b1c0430d7d 0x22cc1384b658446 0x2d9e05488b38b6a))) (q (q (w 0xd6a5b4c08f0169 0x2db621f8b6b87ce 0x10be00c801d085d 0x2d425b7c56509d5) (w 0x27c1384b718672 0x6c414b81de813f 0x9f4119827e96e7 0x2dde0ad80e296eb)) (q (w 0x2de625285810bf9 0x223a578c4bd15e1 0xc24162488f8316 0x2dd4178863296f7) (w 0x5fc0f74b7584fa 0x231c269417f8462 0xb1c10a82cc8463 0xb841e4805696fb))))) (q (q (q (q (w 0x12342ed85d705be 0xf242eb4b7f94de 0xb7c170898f00ae 0xd2c1a688789703) (w 0x2e0e27f83908697 0x5d25c2c1930989 0x111c4984b8782b2 0x2e2e201874c9713)) (q (w 0x11e25c6c7511446 0xcbc4484b8f87c6 0x28dc3a44b91866a 0x1c28084ff0d3e) (w 0x2e5628285ca9727 0x2ba25cbc30f0ea9 0x1a625ccc4d70182 0xc443aa4b9b8816))) (q (q (w 0x2e762bb85f68eab 0x2e2c5cfc48d1735 0x2e863a88b8d000e 0x1d445c68007173d) (w 0x2e7e302800a971b 0x41c081815502e9 0x6400b8b12820f 0x1c27f800a82ab)) (q (w 0x2e8e14d85c89627 0x249c20e4ba5889e 0x1bbc364868904e2 0x68c11846c98dda) (w 0x1d743a186e50aaa 0x6442a18265098e 0x1e4c34f85d90d36 0x14043b482cf05a2)))) (q (q (q (w 0x1d841408b9309e6 0x2e243a68333000e 0x8c658987491742 0x1762589ca4d0e91) (w 0xbcc57e82cf148e 0xa5c3a182810ed2 0xccc3648b130e7e 0x113c35580a90e92)) (q (w 0x1d342e2844b000e 0x8c42e38ba11712 0x12e2118c0070016 0x2e7c11846c98c4e) (w 0x28cc1394231800e 0x24ac18f4a338322 0x1e2a5c9c1731257 0x5a407f4ba191ee))) (q (q (w 0x2ea648d86d8974f 0x2eae17680070462 0x12c00c8017020d 0x1d561868754975b) (w 0x2e5e0388a69172d 0x1b625d7c19113d1 0x2e6c3a84bb18b62 0x1c425384a31767)) (q (w 0x17dc2fc85750ae6 0x12845d94bb5800e 0x1c2b985f5094a 0x1d565da8755172e) (w 0x99447389230e85 0x2eac2da869b0e16 0x1da400382310db2 0x9ca3aac7550463))))))) (q (q (q (q (q (q (w 0x27fc3834b978836 0x1c20584030d32 0x14ca5d5c01d0032 0x18043aa4bb583f6) (w 0xbb4132869a8eab 0x1d541184bb78e0a 0x64c16d826e8463 0x1c2424e86988eab)) (q (w 0x1c118800a9773 0x2eee16e831e8463 0x113421e4bbd82e2 0x19561758654977f) (w 0x1c20284031771 0x110c222835a9773 0x1c2c444827e9783 0x29fc11c4bc38b6e))) (q (q (w 0x5ec0be830114f6 0x1cbc00686710c66 0x27fa11cc8890e6a 0x18ca180c01d0032) (w 0x6d42784a7f8ab6 0x68c1a486ce978b 0x28ce0548a328d9f 0x175a550caa10985)) (q (w 0xc045cd4bc792fa 0x17e423684989737 0x1da416385ff0bb6 0xb4417282f30d36) (w 0x2224138827d059e 0x3ac326864b1276 0x1d0c118804b009e 0x2e243a680a902e6)))) (q (q (q (w 0x192e0038bab0e12 0x26dc03882470599 0x17e424e84a5094e 0x1a6c3b485ff0bee) (w 0x1c17282e705e6 0x26de3a182310096 0xa745e4c5010015 0x1c07385c90b8a)) (q (w 0x2e7a5e5c007173e 0x8e42644bcd800e 0xfcc1fa88a51352 0x253425d86c10d8e) (w 0x176423e853b0666 0xb6c16e8bcd0bb6 0x192c57e80bf059e 0x5cc3a18735001a))) (q (q (w 0x26dc5c4874d0152 0x1c245e5844b0e92 0x110a11cc0071756 0x17e418688c101c6) (w 0x176c24c849d0bea 0x2bf409682cf0d36 0x26dc11c87690bfe 0x2eac3848b890e9a)) (q (w 0x1cdc025804f000e 0xf3c296423981ce 0xb1443b84730bfa 0xb6c34c8629093a) (w 0x12142438709059e 0x1d342018b6708fe 0x34027847d1446 0x1b6411887350e5e))))) (q (q (q (q (w 0xbc417782e50472 0xb9c34d82f30ed2 0x1b644a380070e86 0x288a25dc0070472) (w 0x2a4383852d922a 0x76434f81c101e2 0x9ec191819904a2 0x2224499861d0976)) (q (w 0x16d438587150e2e 0xa8400b801b02e6 0x8e436c874301ce 0x13ec2e54239800e) (w 0x192e163869a8977 0x91c038857d03fd 0x1b1e17389b28d83 0x9ba4d9c2dd1549))) (q (q (w 0xb2a0c4c2db0312 0xc2c16649b783fe 0x93418b4a2383f6 0xb1436085fc954b) (w 0x1c17282e70d36 0x1b063a18231009a 0x3125d5c6290c89 0x1914137827b02f6)) (q (w 0x1c2c065893b1112 0x1d342da84090e1a 0x40422784490db2 0x5c00680070176) (w 0x8e439d872f0032 0x1d0c18f816d0862 0x1c140800a9797 0x1c34a87171762)))) (q (q (q (w 0x1c5c30e8bca8d2b 0x40422786d90b6a 0x1c34a827d0176 0x1cec3a18019002e) (w 0x180400546958472 0x1a5417285f9179f 0x2f460258175000e 0xca498c4491261)) (q (w 0xda41b583f516aa 0x6ec22183410666 0x3fc226829f0e92 0x222413e80bb0202) (w 0x16d4389870b0d6a 0x6400b800d0b5e 0x24c43a687430e6a 0xb7416d82390e76))) (q (q (w 0x17e4460843a81ff 0x1d9422785ff0ede 0x2f4416786c101fe 0x1cec02581750e6e) (w 0x7ec16640ff8472 0x1d345dc80fe853f 0x1b0600e80190856 0x1b042248bb90e99)) (q (w 0x3fe11c873b01fe 0x1cec003844f1751 0x1cde34786f68d83 0x5c08080bb04fa) (w 0x5d411c873b0032 0x3fc3b482f30096 0xbcc11c86c10e86 0x3fe3a180ff0ed2)))))) (q (q (q (q (q (w 0x1d0c17982390d81 0x4045c3843c8d83 0x6400b844916ab 0x645aa4b878096) (w 0x3fc06b804b002e 0x192a5aac2390e76 0x1c18f86c7059e 0x2f3a325c7430462)) (q (w 0x5a45e54ba9800e 0x1c2c444864b04fa 0x1b642da87170c3a 0x1d0c0038b55089e) (w 0x17e2325c2390e76 0xbcc3b484a71752 0x8c416382cf0c96 0x1da2325c0ff0e86))) (q (q (w 0x2d54325830d0d82 0x101434c464b81fe 0x2e1c3a6864b0246 0x8e439d80ff01ae) (w 0x5a434a40ff800e 0xb4447486c70ed2 0x187407f874705ce 0x113c36c85b50e2e)) (q (w 0x1cec3a1800716aa 0x100c3a840ff8472 0x192e51b869e8473 0x24aa34ac0ff1719) (w 0x9c2360c2dd02e2 0x6bc277474392d2 0x1a545c587508ed3 0x26ec13740ff81fe)))) (q (q (q (w 0xb6c56d469585b6 0x1a3c392892291d3 0x26ee302894492d3 0x9ba56dc22b0639) (w 0x8cc56d4b5582f6 0x2e3606c82a295b7 0x1ae422889af0e99 0x2ea600389b90062)) (q (w 0x17f25dcc249036d 0x164c2fc4bcb8612 0x53c2f24bcf8bfa 0x15f425085fc97a3) (w 0xa245d3832097a7 0x3fc00c801705ca 0xa2627d8b728033 0xc8607f80170036))) (q (q (w 0x8c414680d90471 0x113c0aa4b7381fe 0x2e6c3a8415581fe 0x1c5d684491737) (w 0x2eb630085f8974f 0x2e9c296c52d0d55 0x18d25d3c0070db2 0x2e245cd4bd585ee)) (q (w 0x8e25d3c007174e 0x5565d3874d02aa 0xccc4a6847d1541 0x100c384844b0e92) (w 0x3ac326893711de 0x5cc05480070176 0x253449389ee9543 0x193432788ef0d4a))))) (q (q (q (q (w 0x2f2439f49278152 0x5cc0548927131a 0x13e45dc4927800e 0xb9449386b90a0a) (w 0x1aac550828d051e 0x2f342e485c702aa 0x3fc5d3874d0462 0x2a40074155800e)) (q (w 0x1cbc006827311d2 0x3e19781910e6a 0x13d43c984c7066a 0x1c0c88a4d0d72) (w 0xed44d989a8924f 0x1cbc006841d0ce2 0x2a8649d88ef0e6a 0x2254019834306d5))) (q (q (w 0x3431489a90c46 0xca5e4c7350e5e 0x101c1b788950c42 0x2a40558bc9075e) (w 0x8340c58aa10146 0x1e4c19984c3118a 0x1cfc28184f70e92 0x1cbc0068761124e)) (q (w 0x24ec49b8ba70e9a 0x1c4c35a86690e1a 0x1c0aa86d90b76 0x35606a8070924f) (w 0x2ec06c89af0d55 0x25825e4c0ff000e 0x2e9c5c54bcd8682 0x1cec00c8b729717)))) (q (q (q (w 0x64c55080a904da 0x9444d188c50316 0x293439f81df03c6 0x1c3438b89370c3a) (w 0x5c00d83330b76 0x55436c8ba70e9a 0x1c200cc927000e 0x1c607f8307060a)) (q (w 0xa3438a89331791 0x1d3407f82310b76 0x1c0aa86d9174e 0xfe41a8838a84db) (w 0x6435c826d00e2 0x5c0038b8b0e12 0x8e2038c927003a 0x5c1fc838b06a2))) (q (q (w 0x249c5d3874d003a 0x78c128831c8473 0x2bfc38b873f0c3a 0x5c00d82e50b6a) (w 0xb4449381550db2 0x1cea136c747000e 0x1cfc05481ad01aa 0x1c3449d8a9704e2)) (q (w 0x9b42dd828d0516 0x8c400c86b90472 0x1b645d3874d01fe 0x1d1c00382d102aa) (w 0x66003800b00e2 0x1c61f782510b45 0xa4a06ac5550bc5 0xb4452e415581c2)))))))) (q (q (q (q (q (q (q (w 0x29341d9800e8473 0x24ec334874d098e 0x1c4c06c8b87126e 0x16c45d782a30e1a) (w 0x64400c80ff0b5e 0x2e0a007c0070d3e 0x263435c844b1502 0x2a450d864d0dba)) (q (w 0x2e24355874d02e6 0x1d8400787650532 0x1a7c00c801d002e 0x2e6c007c0ff000e) (w 0x1d4420180070e0e 0xd6c221400f801e 0x1b6414a852c84db 0x3fc00c800f052e))) (q (q (w 0x102c3a843f9800e 0xb6c0c982768a5b 0x188c01b89648e8f 0x249e19a83330c52) (w 0x130a50dc735001a 0x62c50d8a819542 0x2a43a389b3126e 0x1c3438a89331276)) (q (w 0xfe43a681bb0b62 0xa5c36c82950d56 0x1c07f8019001e 0xfe43a680a904e6) (w 0x1aac2d8870d1276 0x3c14b82950db2 0x3e00c80ff000e 0x62c49389371501)))) (q (q (q (w 0x3449d82731366 0x2ec21fcc0a90e6a 0x1c07f8019052e 0x1c5449983f88e9b) (w 0xfe639f874d0e1a 0x5c1aa844b0719 0x2c4a00ec4f9003a 0x1c24342801d114a)) (q (w 0x644003840304e6 0x6407381bb0546 0x3c3ac80a907f2 0x1a7c12989c6803b) (w 0x1a8c386874d07f3 0x7416d87471276 0x271a00ec0a9000e 0x6c427b81dd04a2))) (q (q (w 0x6400b801b0546 0x39c07f800f0eb2 0x2c7c319473f8d4a 0x120c37689a91266) (w 0x12d40188b19098a 0x271c3a4822d15c2 0x11440c8817313de 0x1cfc19089bb0d3e)) (q (w 0x1d6439a872f001a 0x1c1c1808699001e 0x1b7c3528007003a 0x2682376c0070016) (w 0x94412c832303fe 0x5c00d84f703ba 0x1d640d88231009a 0x4a200bc0ff001e))))) (q (q (q (q (w 0xc244ab829302b6 0x5c2a885d90c0e 0x13c15181b102e6 0x64118804d0096) (w 0xc0407f800f0eb2 0x39c00e87070d4a 0x17042ed4017800e 0x5cc25a847d085e)) (q (w 0xb3c168869b002e 0x7438380190dda 0x39200dc6df000e 0x22743ac404b82b6) (w 0x1a6a026c231001e 0x1cfc16782d1002e 0x2f1a00bc04d000e 0x1d8400b860502e6))) (q (q (w 0x1b7c026801b0a76 0xcc41158634802f 0xd140e381c9014a 0x304018898d143a) (w 0x26ec2288ba90e92 0x1d4439a872f001a 0xc8434f81911712 0x1c1c0058173000e)) (q (w 0x1acc4968bb1000e 0x5c370864f0cce 0x1c00e800f0eb2 0x1d945c4852c801b) (w 0x1c1c18086990b6a 0x5e4968007003a 0x6e003832107f1 0x14fc00d89e90db1)))) (q (q (q (w 0x1a9416d804d0eba 0x1c0068193002e 0x17da006c00f0eb2 0x24ec137400f8c02) (w 0x6e57f869e802f 0x7625e857b1769 0x13649b8ad111e5 0x1c1c18089311765)) (q (w 0x6442dd870d009a 0xa6414a86d90d3e 0x1c00c800d0e76 0x30c075400781fe) (w 0x660c58272801b 0x13e0d0822f09a5 0x3fe262818f0309 0x6162ee8a790859))) (q (q (w 0xcbc44741c7891a 0x15dc278422f866a 0x154c2784231897a 0xc8620587088603) (w 0x1a621a2c4af0886 0x251c35543218642 0xc8414089870db2 0x123423e802b005e)) (q (w 0xac0178345000e 0x1a4246869900ca 0xbcc5db4321800e 0x49a1a2c6d31236) (w 0xd1436c43f98276 0xc842eb89ed0c0a 0xd16223879a8643 0x2a217c21b04bd)))))) (q (q (q (q (q (w 0x1c1a243218642 0x14b62298100868b 0x173c2ea89990015 0x175600383211442) (w 0x109c21684530169 0x154453883390c6b 0xcac26146678446 0x1a42cc83fe8d67)) (q (w 0x2a376c0070642 0x1bb41c7872f8b2a 0xbc01481410bb6 0x109c1e4833b0852) (w 0xf2600383210baa 0xf24376c9350015 0xf2600383211442 0x10b2397c72f0641))) (q (q (w 0x153452587358676 0x1cfe0a080b48e77 0x1cec0054749885a 0x176c39dc3211442) (w 0x199a3a6c5d50e5e 0x10b452581411106 0x1cbc2ed874d0702 0xf242ea83211442)) (q (w 0x175439d4667800e 0xc8451086ec8e5f 0x166c12f46ed800e 0x144527869f03ba) (w 0x24dc26281830dda 0x19c01485b10e1a 0xc8401686670a76 0x1c2ea872f0bb6)))) (q (q (q (w 0x166c5cf86d88b37 0x166e2ea872f0bb6 0xe2c52585990bb5 0x1c3449b86b3085a) (w 0x114436c800b0b62 0x17541e486670b36 0xa451083210a76 0xb22190c007005e)) (q (w 0xda1e4c145027a 0x6407880c50c46 0x2262062c0a902e6 0x1c4414599800e) (w 0x15e00380568b37 0x24d22eac0071135 0x1c4cc4623800e 0x1ace0038a848ccf))) (q (q (w 0x1e6a376c007131d 0x1c3b6472f800e 0xbe003802e8e77 0x1a2016c0070059) (w 0x1c0154069800e 0x19600380648057 0x1e7a053c007014d 0x1c3bf474d800e)) (q (w 0x19e00380668ea3 0x2c223acc0071585 0x1c536475d800e 0x1d960038afa8ec3) (w 0x2dfa3b6c0071701 0x22844244007800e 0x1e9c00486aa8eff 0x1e7e5c784748f37))))) (q (q (q (q (w 0x132e00a80130995 0x1a2c46c816301c5 0x1eb400487049107 0x13dc0d784ea911f) (w 0x226e37084c69133 0x176c2eb82e10c45 0x13bc069802c91e7 0x196a493c35511b2)) (q (w 0x51402b465b8822 0x111c21349318796 0x255e46384d0926b 0x157c206840f1731) (w 0x231c36689570866 0x263e1348704918f 0x26661478bb90519 0x286e28082970b8d))) (q (q (w 0x12e2536c5030f95 0x13d43e54a798426 0x2a1629d85a29503 0x2740ee8a7d0201) (w 0x1f447d82710306 0x1c3449d808100fe 0x29f62d9870b1112 0x2a861408a010f75)) (q (w 0x109c3db828113f9 0x1243e584ff0676 0x1b92561c5c50d02 0x296429d84c3121e) (w 0x2b0c3e986810bae 0xcec21387b70666 0x1a0402484ff0f66 0x11e2487c7cb0b8a)))) (q (q (q (w 0x1aa42f44a59824a 0x2b0e52787aa8d53 0x243a568c1730de1 0x114405c490f94ae) (w 0x114439a4a5788ae 0x2bee29484728e6b 0x283c3e9855313c9 0x13cc47c88d10b16)) (q (w 0x27963e5890f097a 0x18c302828113c5 0x1f2c041808100c2 0x18142d449e393ca) (w 0x1f2c04180810a42 0x14842a185a28a43 0x1f2c041808113c6 0x16342eb452193fa))) (q (q (w 0x148448785bd0d02 0x20c0408a050f96 0x1f2c290890f0b7a 0x1f2c140860e8a43) (w 0x239c3e389e50f86 0x280446287bb0dca 0x1f2c487852111f2 0x112c27f8a108a43)) (q (w 0x243c3db85210f66 0x1f4a290c9e50f96 0x154c2b384d11492 0x183e04180810b46) (w 0x11e44f1c40b0f7d 0x24422387bb0a4a 0x243c39a80b71442 0x17c29080490d02))))))) (q (q (q (q (q (q (w 0x1eb2500c06300c2 0x1eac4cc81911192 0x280430785c30a02 0x2dc1a48a21011e) (w 0x1cd43dd87b3013a 0x1f0c290844708a2 0x16ac02487cb13ca 0x2872290c90f0d02)) (q (w 0x170e2d8870d126e 0x1172307cb630425 0x12f45e04735815e 0x243e09282ca9193) (w 0x24423c8525038d 0x1f3c2d8870d1276 0x109c05b8a210a42 0x141a0e3c681085a))) (q (q (w 0x1e8c2558a1316a2 0x12f4290805f00c6 0x1a042168427016e 0x23244fa49e5838e) (w 0x2dc510808f13ca 0x1efc340842d084e 0x17c0308063038e 0x27d650987ca93cb)) (q (w 0x23c22e88c90f46 0x2884057852100c6 0x1a042168427016e 0x2d441af41c7838e) (w 0x12f44f281c70716 0x18c2168427016e 0x71e340808300fa 0x1f2c3df8afb0b45)))) (q (q (q (w 0x14ec4fa84b10816 0x16c438689370986 0x204030805f00c6 0xe0419586810106) (w 0x71c19d84450f76 0x1e8e29087cf0092 0x23e4464c8e10b61 0xcac29087cf0f46)) (q (w 0x73c14647a3838e 0xb3c13848e18526 0x24ec261853b0bba 0x2742d9870d126e) (w 0x71c19587a30852 0x71e29087cf0d02 0x285a3d1c2090639 0x7543df49e5838e))) (q (q (w 0x17c031809508ea 0x1f3c0e387b700c2 0x1e9c51086810a42 0x68c53687aa80bf) (w 0xd6c1c88aeb0f5a 0xcfc03e8063099a 0x1c4c45684d70092 0xd040e380830b62)) (q (w 0x14843e789e50876 0x17e4f2843d00be 0x133425f85430f95 0x1f4076810083ab) (w 0xa8203fc2cf00fe 0x5cc18f82e50526 0x1e9c16785210b56 0x7640c188fa8203))))) (q (q (q (q (w 0xa3c3d681a30f56 0x1774167807f0202 0x10e426b819903aa 0x20403e83890682) (w 0xcfc34085ab0106 0x24ec02f89e50092 0x187438988ad0e1a 0x1f3c0e385b10e2e)) (q (w 0x2d9c3d3405f8a42 0x14843e781c70f6e 0x27b43e9407f859e 0x9f453e850705e6) (w 0x3643d681910f56 0x2ec2ee82cf00fe 0x23144d1843f0a76 0x222402f87b306b6))) (q (q (w 0x16c4386870b126e 0x71c3db868100c6 0x279429087cf099a 0x834288820680bf) (w 0x23144d1866111f2 0x1c3449b80730e66 0x17c2d887150c4e 0x14843e781c70f6e)) (q (w 0xbdc1048a9880c7 0xb3c18f832505ea 0x1cc399853b0bba 0x5cc38b861d0ed6) (w 0x18c3d9844d0f4e 0x239c38a86271602 0x71c3db85b10e16 0x1f3c02f89e50d02)))) (q (q (q (w 0x3fc01b407f8a42 0x18ac5108625010a 0xcbc20d888701e2 0x121403f84c3098a) (w 0x11343d38173128e 0x1ccc58080630f66 0x24dc4f2876b00e6 0x1c5431389330e1a)) (q (w 0x17c2d887170c3a 0x14843e781c70f6e 0x3c4312803680c7 0x3fc443841b0c56) (w 0x2145808173128e 0x1ecc22687a71442 0x268c2628335065e 0x1dac03987330986))) (q (q (w 0x24cc386893713ca 0x1c5c30e87150c4e 0x71c3db805f0b62 0x1f2a01bc5210f9e) (w 0x1f4c01b853b13da 0xe2a01bc68100c6 0x116c22f83551502 0x1484041807d01ce)) (q (w 0x1f0c02481c7067e 0x34c4fe405f806e 0x18e51081c70f6e 0x279458588c50f65) (w 0x1f3c2da870d126e 0x23e40e387b70a42 0xdc3e184bd00c6 0xe2202fc05f0f4e)))))) (w 0x20c03e839109ba 0x1f0c02481c7067e 0x2fc05f006e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(3,9445854482457324724368),(4,927837191354343568),(5,1966226),(6,10330568524683647590420),(7,140203907727550),(11,27984887844),(12,20669816852),(13,92368775618620),(14,1062978720179380399),(15,1196039),(20,1196169),(21,1237138),(22,1368210),(23,1630354),(25,145138219417609),(26,11953868503918762827842),(27,15234900071),(29,92369178460297),(30,109961364504713),(31,13423149193),(33,15089778950057228369924),(34,17047027771),(37,963855542610223250),(38,27985092644),(39,13209201878893743906852),(43,112161730035856),(45,27918327870),(46,14942214005766452543494),(47,15235358865),(50,1302674),(51,1433746),(52,1695890),(56,8892402629997260054577),(79,169328817414163),(80,359028303870629451561504546837),(83,71939757254721205549359317),(86,10182981046451145187346),(90,85772108734610),(91,128657424294033),(92,116558702772373),(98,762655692143438047075794731012),(100,103373414358607431060406296),(101,10256777031044749778962),(102,10256777044239291965458),(106,1720444883825385534),(113,819742003801809042),(114,963857191877664914),(116,1724912746170343449),(118,20670750780),(127,59152836500852785484785768382091804676),(131,7969822187946138304648),(150,46733405413401),(161,118761551593629),(170,7932955736241568268447),(181,193519415451673),(186,10805821596),(187,10805821592),(188,10805805208),(191,1342104577746755623),(192,1477227411921223688),(194,1387238442367885508),(196,20669898787),(199,195720317870121),(202,1376421),(203,1400997),(212,10846928735012546469922),(213,10847144912193109426215),(218,100067236446375),(219,126455515512999),(220,126456052433063),(227,15235457169),(233,65289669010055928265121957),(248,17614096474918247351157474233877225490),(259,32947139636540034250833924),(261,175926021562405),(264,16107577515),(265,1513254010252525640),(279,210470662014088171226866434052),(280,1148547113099509926),(284,7248240681),(285,1196037),(298,1369121227842879528),(302,97318457409704),(303,131953275027628),(304,131953275027624),(305,131953275011240),(310,8486502191234996043926),(314,1387155418434011165),(320,140204444623063),(321,968391031162069145),(323,193520221020221),(324,9187518980837935972488),(335,8670825501388973662362),(349,8191345281054270775475),(383,210015244214303),(384,1040455772025438319),(400,14295654546),(411,12027736546106405347394),(413,13691846853),(414,14228717765),(415,14228750533),(418,136903627808914),(421,17115575191167699038926681480905146372),(423,1153058407294771353),(428,117661570236615),(429,126457663258823),(430,126458200129735),(431,126458200178887),(447,72846562344929316084162736),(460,896368328881499156793367478314),(468,210015244607591),(470,23622950944),(475,128452353245149422426865732),(482,130306155331784),(484,995399983804268701),(507,128658296758419),(508,851282594758877330),(510,114912791199944),(511,131955422773452),(512,131955422773448),(528,9187302805307043135638),(535,131954080358574),(596,139652943790294),(598,1144036915261587631),(605,1121523315305283753),(613,23891640325),(618,77380440019383342121746608),(656,16711966865),(662,64382716206256697879199880),(709,1121528814340202641),(711,1153058409979502793),(712,927846537807249552),(715,119860996030522),(716,1067482316988178576),(717,130307899752592),(737,8120729641),(742,72846488539936973401940144),(746,121510733119632),(755,210015244632123),(772,170434436251703),(773,229262671650852),(774,14499438098204019703812),(775,200569863221943472370722406404),(776,14647012050793696116740),(777,14794631044877875544068),(778,17180762173),(779,20670021673),(780,15839494205),(781,70730351788226115544768659),(782,3547457),(783,1121476027580071960),(785,132507057225872),(787,3514721),(788,14499483139698522718212),(789,14610163604140780027908),(790,14794640053176776130566),(791,14942204997467551956996),(792,1860009738398629923),(793,14351918195407746891782),(794,8117526769666905833618),(795,14610172612439680614406),(796,1950081730946039843),(797,3137851),(799,3219733),(800,14647093112288856678418),(803,3252503),(805,756685007451922492),(807,3449113),(808,9445854489602069692568),(809,3186971),(810,21475319839),(813,1787979082126901252),(814,3416379),(815,3416411),(816,193519751372873),(817,3252519),(819,1153054010053722256),(820,3481897),(821,3547433),(822,3219755),(824,1751946986573053956),(826,3285297),(829,1196049),(832,1810577),(833,3449141),(836,3547445),(837,1040453574143418569),(839,3449143),(842,175942530482221),(843,169878707724330),(844,14630928474),(845,12483444794),(847,11275485224),(848,2629943),(852,572017629976821792),(853,10201743384),(854,11990734953972924284934),(856,2679109),(857,1085497818096042128),(858,3481929),(860,13422968904),(864,8120680477),(865,2924855),(866,3449173),(867,175925820317728),(868,28790358048),(870,3383639),(871,3800421132487614603289),(872,15704670314),(873,17046847614),(876,16644194424),(880,3449189),(881,15168135351),(883,69827109412967),(884,136904835915921),(885,1153061706769293471),(886,121510330466448),(888,25703448608),(890,197370860912702),(891,28186763326),(892,3416427),(893,3481963),(896,69822948122649),(898,12215009334),(899,14228275284),(900,14362493014),(903,100065289953401),(904,1062978720179642575),(908,1148548761561784510),(909,136905372827793),(910,1071985919098699949),(911,855787295843999891),(912,1121523314298650777),(918,1121523315104096440),(919,14497276050),(920,71032620136623418419798216),(922,74961407666922430445822099),(923,20871897150),(925,130857387704466),(927,103914050592914),(929,11364050136150568026132),(931,20669898772),(932,8117526766917656969362),(934,72846562340430664325890192),(936,139652943757458),(938,2523181),(940,927837191958413456),(942,69823399079008524513296528),(944,1153043565163274384),(946,1153050709840855184),(948,8781695141206178521257),(950,9445692340774500786320),(951,140204444598494),(953,923340188796805266),(955,7932955736791659724947),(957,1004420374849577106),(959,93700237486225270851952681),(961,103916332523676),(963,9372026984762097524950),(965,210019204644991),(967,1004404981955256466),(969,15436234854),(971,126458804224199),(973,927837191354384408),(975,120960977592474),(977,1441211808303513645),(991,981897980142665818),(1080,1261048030589820950),(1081,69823841800875090709463190),(1082,972895730301067417),(1083,14462598659850004201478),(1084,1582191371073917402547305542893572),(1085,2089281327771555914135819929124868),(1086,8670992153819391287450),(1087,1148538865957069002),(1088,1148547112361484495),(1089,69823399142073763710042258),(1090,8523817015),(1091,175924880646176),(1092,3383607),(1093,3088695),(1094,544992183921860649),(1095,927841590474686518),(1096,1541626551262151142884897198227460),(1097,14124589081765993300714309715285295108),(1098,14351864145614343290884),(1099,9408681751339450286230),(1100,8892402627248079102121),(1101,28253388836),(1102,15772475570),(1103,92368708403260),(1104,1396172513494884393),(1105,1396163717401862169),(1106,3481957),(1107,999920078253678739),(1108,20670881941),(1109,1148548761293119647),(1110,3481959),(1111,2941239),(1112,2089303614319446410256819423412228),(1113,8120664084),(1114,2924665),(1115,140203907727582),(1116,140203907596495),(1117,70730351788226115544801439),(1118,17181548747),(1119,1148554810352320734),(1120,1076469725167599760),(1121,1121518367436087446),(1122,195718774595620),(1123,68623971403457890512896667250684116996),(1124,8120729636),(1125,1153058409308414153),(1126,1121523315238314134),(1127,8120655913),(1128,1148550411701772433),(1129,968391031363518614),(1130,544992185599729686),(1131,544958097450631176),(1132,1040449725718405270),(1133,2523141),(1134,9371630605862749847611),(1135,12282388625),(1136,8597038522895112151190),(1137,1148538315932745878),(1138,66527836299334),(1139,3383679),(1140,20669898793),(1141,69827109437502),(1142,2924853),(1143,3416405),(1144,1121524964639514711),(1145,1153054010523476112),(1146,5),(1147,3137657),(1148,128657424261157),(1149,8120664100),(1150,2547833),(1151,986406529182982294),(1152,1153061708312830127),(1153,2548021),(1154,229262671650857),(1155,1153058408234655928),(1156,1121523864994226360),(1157,3137845),(1158,1153061708514517182),(1159,8080520683831013228691),(1160,1058466323385409690),(1161,855786745887121558),(1162,14832050201),(1163,27717001278),(1164,25301082174),(1165,8523817022),(1166,8523309097),(1167,983045),(1168,204805),(1169,25636626487),(1170,170432825581606),(1171,71939646596770362845372569),(1172,1144036913717887150),(1173,66524614721568),(1174,3449209),(1175,990910679573176521),(1176,1067474620406661264),(1177,3514649),(1178,1121517267924459716),(1179,3416421),(1180,8523817070),(1181,3416373),(1182,2302073),(1183,1720568580225597519),(1184,1720568580225490976),(1185,21542436884),(1186,1153058409979633880),(1187,8120926233),(1188,170428262178854),(1189,1148554810352271576),(1190,1531274456545697812),(1191,23690469486),(1192,8781695141208057897161),(1193,1153061707843354831),(1194,1153061707843297487),(1195,227056533954630),(1196,8781695141208057634985),(1197,14227791877),(1198,2916357),(1199,210015244574799),(1200,66527366266918),(1201,8080529691030267969683),(1202,153933305774088),(1203,127006949130407),(1204,20871897143),(1205,1121523864993988761),(1206,71939794188723605458084010),(1207,1612349146651091017),(1208,572017633063845924),(1209,13758865594),(1210,69825901224009),(1211,8523817019),(1212,14361993221),(1213,210015244632119),(1214,23624130592),(1215,210015244214327),(1216,16040059001),(1217,25637544063),(1218,8892402627248079315110),(1219,968391031161823382),(1220,9445818460806728736944),(1221,67103463630901187827941534),(1222,10330505466592283009044),(1223,102816552476726),(1224,77380144830941916288123055),(1225,14832795845),(1226,140752119775435),(1227,70126220762173494508462216),(1228,8486331036855090610326),(1229,14228742341),(1230,169330495422489),(1231,2547993),(1232,846779546229620799),(1233,195720318197833),(1234,1603391428238344277),(1235,25234964625),(1236,14315015698961427202052),(1237,169337475473444),(1238,169328750338073),(1239,153937332346902),(1240,17249067153),(1241,20670226461),(1242,20670013476),(1243,70729097265498520043225242),(1244,153933305790472),(1245,136905372786904),(1246,25637150847),(1247,175926021677081),(1248,96723474268936069720817689),(1249,1582216129875072058551673668288516),(1250,153933574250518),(1251,175925887369241),(1252,824256599484973119),(1253,140203706269759),(1254,1121517267924459668),(1255,195720251088973),(1256,210472777892553940955178254340),(1257,230282539784850818281427222532),(1258,1612345296145539113),(1259,170428262178838),(1260,1396163717200535577),(1261,14351958721206518071300),(1262,1612358492768493606),(1263,136904835408017),(1264,1612358492768493638),(1265,981897980142665815),(1267,9445818412972603465831),(1268,8121057316),(1269,66524480307220),(1270,140203907711196),(1271,175926021685273),(1272,1441221703773937689),(1273,140203907711164),(1275,66526158331940),(1276,25636626491),(1277,8634076146023695745178),(1279,120410819035284),(1281,9187564047075007660208),(1283,1582161660512826952449269436645382),(1284,614088383898493834126666432648),(1285,20671078436),(1286,8892393620597372223599),(1289,140203907702929),(1290,1121514519010992287),(1292,23623073817),(1293,1153058409979240617),(1294,23891312681),(1295,169328817545236),(1297,9408897926320587399322),(1298,8560325196877145907345),(1299,172627486793754),(1300,1612349146650828835),(1301,65289927187904618030112904),(1302,27717001271),(1303,1071986469458731210),(1304,140203907670238),(1305,46734143463449),(1306,46734143610921),(1307,46734143619113),(1308,3449191),(1309,3137895),(1310,3137847),(1311,1612349146650828841),(1312,169330495225881),(1313,837767947586076827),(1314,1121523315238314129),(1315,23892697156),(1316,24093122670),(1317,1085497815008977040),(1318,195718774595625),(1319,23891640361),(1320,8818602117611753193626),(1321,15705358514),(1322,23958356004),(1323,1121515617717026965),(1324,990912328102273171),(1325,71032767638504118662086810),(1326,7248248873),(1327,1540278906014588953),(1328,70730351792736862132076698),(1329,25703178281),(1330,119860189896776),(1331,999917328065355935),(1332,1153061708514156719),(1333,119860995883048),(1335,9445854482457324634256),(1336,131957302050973),(1337,11585127268431583174682),(1338,8523251547150365376681),(1339,1148547113099706558),(1340,12988021080252375171104),(1341,170427993694255),(1343,963155738054457713162245505030),(1344,128108608430225),(1345,8670825501939333480621),(1346,8892402627796626964589),(1347,8228103644170304241823),(1348,9445818463007429746864),(1349,1058467972988494031),(1350,8523251548799699968169),(1351,128656686538949),(1352,1409189),(1353,8560293671679284551816),(1354,8781713157803979694253),(1355,20670013481),(1357,1116994970693074985),(1358,20871340073),(1359,1769961385283862532),(1360,9408961006405942976657),(1361,27918327867),(1362,1144045709810909342),(1363,195720250761257),(1364,1153058409375260825),(1365,14631485652),(1366,206724830806106),(1367,117661971996756),(1368,1153058407294886041),(1369,2883601),(1370,25300738089),(1371,1144014369366466619),(1372,1703910586891928834940339568640004),(1373,123875410563966681466545386598760192196612),(1374,1153058408234410137),(1375,1153058408100192409),(1376,1703885825068828578298268649308164),(1377,195724345221228),(1378,139649252057147),(1379,4665206772184756009858194104090628),(1380,990909029164474520),(1381,1022421581367271574),(1382,3969705527226055608408041352943449498923876356),(1383,123876739791962463359845468934518691905540),(1384,25703448601),(1385,3137857),(1386,69823149604889),(1387,995415378645057725),(1388,1153058409375523029),(1389,175925887361063),(1390,7932955736791659724953),(1391,8120868905),(1392,193520154026057),(1393,960747859315217389068165971972),(1394,990910129817288857),(1395,20670013460),(1396,17115392637100354808231985657279463428),(1397,999917878961954969),(1398,999917329071923353),(1399,14499559723433250127876),(1400,1085496718383702214),(1401,139652607492181),(1402,139652608196734),(1403,15906439365),(1404,128657827389637),(1406,46733405421593),(1407,8120664105),(1408,23623016477),(1409,75264192528649149941842056),(1410,1531274456545697817),(1411,210473382429250725664115441668),(1413,1040449724912705686),(1414,1040449724912951449),(1415,139650259116158),(1416,1121518367435841689),(1418,75263823580189798806503448),(1419,139652339056725),(1420,193519348686880),(1421,9150620958301275152491),(1422,25234964487),(1424,8120508436),(1425,69824693100569),(1426,484583194241461855984767061255241351610372),(1427,2629947),(1428,10403119253),(1429,162730472685576),(1430,19864559623),(1431,8781690634857772146863),(1432,120960977551519),(1433,990912328101986453),(1434,8228049585029373919379),(1435,1144036915529965726),(1436,175930383753241),(1437,238052790722585),(1438,210565000028185),(1439,15168102547),(1440,75263823616291722141278360),(1441,128106796474565),(1442,8523309081),(1443,1414234191004393498),(1444,9187559534669488111640),(1445,990912328303681690),(1446,120411020501140),(1447,990910129816936596),(1448,990910129817329860),(1449,23622557717),(1450,169328817528867),(1451,141304291860606),(1452,8191345281055881461912),(1453,13624737989),(1454,990910679573160136),(1455,1612349146650714147),(1456,175926021586969),(1458,130304812990620),(1459,66526158225433),(1460,85772108750997),(1461,126458804109511),(1462,8486506695384983208086),(1463,8892389116999288766630),(1464,990910129817362633),(1466,117579473290159396143366150),(1467,819740354534367378),(1468,1148544913002586302),(1469,9408686257138436554922),(1470,855786745484386458),(1474,23891640365),(1478,9150553436196930125975),(1480,1724175665335251888982071854546948),(1481,66524614721561),(1482,1121515067961442473),(1483,1387159818225623076),(1486,1153061708111863998),(1488,102266796236921),(1489,1153058408301404313),(1490,1153058408234295449),(1493,10293625490892744949764),(1494,140203907596478),(1495,8121057321),(1501,175926021455901),(1502,21475344413),(1503,999917328266371222),(1505,66524144779286),(1506,71939609680754869359984808),(1509,1148548761762881719),(1510,109409527980070),(1511,1148550411768807614),(1512,210015244001311),(1513,1148547112294277310),(1514,21103076649220552562976365720838914052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108305,get4 s2108305 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108305 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a417a82f714fd 0x1f4c58085e50bc2 0x130c29d853f13da 0x24dc4738627139e) (w 0x16ec386870b0e2a 0x1dac03987330f96 0x1f0c25e87c70d02 0xccc29087cf006e)) (q (w 0x71c3db805f0f66 0x17e17988a2806f 0x18e17a85610bc5 0x20c040856d09a9) (w 0x40601b86e280ff 0x71e27d81b903b1 0x5cc48b86db0971 0x13564bd87ac83ab))) (q (q (w 0x60c14d8a410f4d 0x9ec0cc81dd03c2 0x1a3c341808100fa 0x1e9c14d81e08a43) (w 0x1f413d88a30332 0x22a44e646258102 0x6643db87bb03ba 0x1f413d85210c4a)) (q (w 0x1a3c34186810102 0x14043d682f30e4a 0x150c2eb45218f96 0xbcc29085e28c4b) (w 0x23dc26a45218f5a 0x148629084d58f9e 0x280a454c9230f59 0x154c38787cf0a02)))) (q (q (q (w 0x20c04087cb0a42 0x1c3e2c587ca8a43 0x24b42d987cf0aa6 0x279a48bc8a90e4a) (w 0x1f0a4bdc7cb0c0a 0x16cc3e7897b122e 0x22a64548725125a 0x16a447c853b12e1)) (q (w 0x13cc30289bb0aca 0x1f2c04180810b16 0x22a43d682f30b17 0x1bd637a84d2922f) (w 0x13524b8c2f30346 0x22a44b887c3122e 0x13563d685210f56 0x24b42d9858b0f9d))) (q (q (w 0x1eba290c5e30e4a 0x1cac30e81011672 0x9e4218861f0bc6 0x162e47587cf09aa) (w 0x14141958a1d0f55 0x1edc2288a250712 0x1eec041807d0806 0x25bc26883410f66)) (q (w 0x17a439286e11472 0x23ac3e7858b0f76 0x16b2290c5210f86 0x40426a458b806e) (w 0x148426ac2ed0f5e 0x187e17b85e48a43 0x1792080c1010f5d 0x16c438588e709aa))))) (q (q (q (q (w 0x83c19244d58f9e 0x25ec29042098412 0x1c3c3e148a989aa 0x14842a984d51152) (w 0x148649b84c289ab 0x1eea05bc0b70859 0x1c3e05d80c311b2 0x1712454c56d1309)) (q (w 0x245e27c88eb8bfe 0x24b626a87d308a2 0x664454c8a90f95 0x25ee26a87d3006e) (w 0xdc26a88a90fa5 0x261617289c09153 0x131a080c9bf0201 0xeb41b3862b0326))) (q (q (w 0x198c03987330972 0x271408082330356 0x261414980bb01de 0x24dc49986270c3a) (w 0x16ec38687150e2e 0x9e40cc84cd02e6 0x13543e9897b0f66 0x2a5c3d7410191be)) (q (w 0x18042ed41ab84ca 0xb9418f82cf0f96 0x3bc05d81ab0526 0x1c5c49d89330c3a) (w 0x5cc2dd870d0e2a 0x13543e981990d02 0x25ec3d981010062 0xdc37484ea8203)))) (q (q (q (w 0x40608087cf0332 0x4040d5c56d0f95 0x1f4a080c4d50fa6 0x13120d5c4d50356) (w 0x2f443c423382f6 0x1dac0398733017e 0xdac1f9832d1372 0x1c5435a893306da)) (q (w 0x67c01885b70e26 0x13cc3d587cf0336 0x13ac1a087cb09ee 0x66401b81ab09e2) (w 0x4043d6897b0f66 0x1fe301807e8203 0x16dc38986691655 0x13dc3d580310202))) (q (q (w 0x15b404180810b4e 0x13543e9807f0f9e 0x67e26a87d30c02 0x6ae2dd86c90e29) (w 0x109a0cfc19f0f95 0x24b43d940b7816e 0x1c3c5e1436b833e 0x67c3d981010f5a)) (q (w 0x168a080c36b0f9e 0x1f2c29d856d09ea 0x1f4c0418081098a 0x1b2645a819109aa) (w 0x40445481b10f56 0x67c3d9836b0f9e 0x67c36487b28203 0x1b2619f839086d7)))))) (q (q (q (q (q (w 0x291427c87bb11e2 0x1ba6041807d0092 0x1eac27e88d10f95 0x1f4c37487cf06d6) (w 0x4040cf87b309aa 0x254422d86c886d7 0xdc041807d0092 0x1ecc07385af1502)) (q (w 0xdac2bb8101033e 0x1f2a01bc4d50fa6 0x1f4c01b87cf00fe 0x277c2e3403789aa) (w 0x252c27f89a48093 0x284c38d8aa10a76 0x27b203fc4d50fa6 0x1f4c4d181018a76))) (q (q (w 0x67e3db87cb09aa 0xdae26a81010fa5 0x61c0df80a112c9 0xd043d584d7031e) (w 0xcbc1c883890a06 0x131426188f90656 0x1f40cf87b306d6 0x284c3e389cf0106)) (q (w 0x1c544998713115a 0x1f0c03f87cf0b6e 0x1f2c26a87d3006e 0x2da03fc6810f6e) (w 0x175c29d84c30656 0x1f4c3408a130c02 0x1fe03f87cb09aa 0xc7c192822d04a9)))) (q (q (q (w 0x1f4c2ff89a68143 0x1fc452871309aa 0x1eec1a58a5e830f 0x27405487b7139a) (w 0xa5c3d682f104e2 0x1cc399818b0092 0x1b3401b87c30ed6 0x1a2404f81870dca)) (q (w 0x6443d5807f0dde 0xc94116868904de 0x1a042ed82cf063e 0x1f3c377861d02e6) (w 0x1fc45287130b62 0x2dc3db4037830e 0x14ec26189a30656 0x1c3449b86810bae))) (q (q (w 0x13543e98a130b62 0xe442818ac28093 0x130c262832b11f2 0x1243d985d70a76) (w 0x1f42d8870d126e 0x1f4c50986810106 0x1263e787cb09aa 0x122039c4530851)) (q (w 0x12626a87d31362 0x18414d81c703c5 0xdc3d3808100fa 0x11c548889f0092) (w 0xb3c2eb853b11be 0x13543e985ff0bb6 0xde2c580490d02 0x11e4e6808f1185))))) (q (q (q (q (w 0x270a024c0310391 0x2744c6406182da 0x1fe01b859080fb 0x20601b80090e75) (w 0x1e4a025c0950095 0x2dda041c0370012 0xf841ad40b7812a 0x63e12181fc830f)) (q (w 0x22620cfc26516f5 0x1d5c56341bf8ae2 0xcbe0128ae8838f 0x8ba1a5c5df1589) (w 0x4e402b422f8026 0x99c3bb436b806e 0xe4629f8b848713 0x92c22dc0370eb1))) (q (q (w 0x162e0b088c089ab 0xe341c783c1067d 0x1a0612685848b23 0x17d2364c57f0bed) (w 0x1b22374c4a50afa 0xa5c0db46c9861e 0x4fc01c81028e1f 0xa2a0bbc17502ee)) (q (w 0xee41ff471b835a 0x62c449473387b2 0x240154759880e 0x162c2fa476b806e) (w 0x49a2c5c0370bf2 0x4f40934777812a 0xc4a3d3c47b08e6 0x6443f747ab82c2)))) (q (q (q (w 0x1ebe1de83a48f5b 0xea067c0cf00c9 0x8920ebc03703ae 0x15cc2fa47b383ca) (w 0x1eee0ae84748f6f 0x2d823e1c3510875 0x5943dd47c784a2 0x1dde0ad87768f77)) (q (w 0xa4a3e5c5830bf9 0xf841d147cf81be 0x16ac0b18b348fa7 0x226612281fc9127) (w 0x14d2322c63f0c89 0x2434d48999132 0x91c0fe489f806e 0x11e2454c5370a62))) (q (q (w 0xc6413748d18916 0x19ac344827b038a 0x131c37286ef1112 0xdb20e2c1a30322) (w 0x2a1a18cc34707e6 0x23c071466b82ca 0x237e09e87768dcb 0xf9423d88e308e6)) (q (w 0x110c22680e291e3 0x166c29948f98876 0x2d4c307492d806e 0xbcc436460f8966) (w 0x17dc26a829292a3 0x129c252800892cb 0x2b724bdc0370db2 0x87c5484985852a))))))) (q (q (q (q (q (q (w 0x18ac0858636931b 0x2696224842a8217 0xdc247848b00ad 0x26c62a18534934f) (w 0x13ba4dcc2951455 0xdc22d8009005e 0x15bc1a984ee9377 0x83c137435389ea)) (q (w 0x16624e0c193098a 0xdc2cd4599806e 0x15e01b80568b37 0xf2460c0371181) (w 0xdc01d403d806e 0x175601b85d48077 0x199a311c0370c45 0xdc5254667806e))) (q (q (w 0x1ace01b86b29387 0x22376c0370dd9 0xdc3a64009806e 0x1d7601b875c8e9b) (w 0x1d824efc03714dd 0xdc3b24761806e 0x1db601b876c8ecb 0x23ca003c037000d)) (q (w 0xdc49848f3806e 0x24c60578072806f 0x1e8a4f2c19b1249 0x1804479420f841e) (w 0x279e16f86ec8f47 0x27d630087a30cce 0x27f617082df00ad 0x248a500c5830bed)))) (q (q (q (w 0x1792501c9f115a6 0x29244ee46f18de2 0x13fc4a549dd8aaa 0xa5c2e54a0588a2) (w 0x2a0a507c50508a2 0x111c21d4a1185be 0xa6414b803a9427 0x4741cf8056942f)) (q (w 0xa3a510c47508e6 0x157453f4a258362 0x29160fe85349457 0x1daa524c94f096d) (w 0xa2a525c5810b06 0xd6252fc1b3061e 0x13f427743db87b6 0x235e01888d694db))) (q (q (w 0x7840ef821904bd 0x6cc3ae844294df 0x20426e844294fb 0x243844a7f9376) (w 0xd5c004802e8e13 0x38427384429503 0x87412e44e7894e 0x1daa10ec5a70b3e)) (q (w 0x1daa541c56f0ae2 0x110a2bcc57b0af2 0x243694a8781be 0x2a8611f85a49533) (w 0x2364561c0df0055 0x5561888154958b 0x2b1e14987cf0055 0x2b4e54384a50011))))) (q (q (q (q (w 0x2b4a525c0e11495 0x109a569ca87094e 0x2d207ac42d01ea 0xa4a0a1c42b0286) (w 0x11143e14ae9835a 0x2bee2ba800e8f87 0x1f3a584c0090015 0x2c4e13380090366)) (q (w 0x13c2563c1b3158d 0x6cc56385ab005e 0x2c4e25384a51626 0xb34335821503fd) (w 0x238a58fc15f04ca 0x13d44934b358056 0x129c252876a924f 0x29b25b1c68b11b2))) (q (q (w 0x43455d4a6d86aa 0xc0e34e83029577 0x10f41ab80d70ed5 0x129c447469d8876) (w 0x2744594b73894a 0x11e25bdc42d16ef 0x10725bfc79f151e 0x1d6646284090eb2)) (q (w 0xccc49b88ef139e 0x15662ac84d29703 0xbec43b4b838342 0x92418b42f985f2) (w 0x15c1cf874c85f7 0x1c1c5b3879a970b 0x2e261708056970f 0x204c3f488a3109d)))) (q (q (q (w 0x2e2e346870d0b62 0x11dc5c7c2b70bb9 0x2e6e4fe85dc9733 0x21aa5cfc6070bad) (w 0x21925d3c7fd175e 0x2ea6436885f13ba 0x2ec643785c31001 0x206258dcb1b10cd)) (q (w 0x21325d9c81b0806 0x2ede4208bb58806 0x2ee6411812d0fcd 0x2f0640f89bf0fc5) (w 0x49a5e1c3810851 0x57423b4bc78272 0x17c42eb4bc982ca 0x20525ecc47717af))) (q (q (w 0x2004431886f111a 0x934122853297b7 0x1142d9882497bb 0x1f9c367884c97bf) (w 0x217c3fe88331022 0x2f865c78b7e8d9f 0x12c25f1c3730679 0x2445e34be5887e)) (q (w 0x1ddc09d85dc978f 0x1bc5f184b1087e 0x11cc5eb833d0702 0x2f8e035899b08f2) (w 0xcfa5f3c0451031 0x2f643b9c0090ee6 0xc544cd8bc910fe 0x2f664cd8bc917c6)))))) (q (q (q (q (q (w 0x1d425e2c4fb1789 0x1d4623c81250e5e 0x17c44cd833d0702 0x2f644cd8b990bae) (w 0x2f6604a80e49733 0xe045f1c9730675 0x2dfc5e38be9969a 0x2e665cc87bb0bba)) (q (w 0x2e625f5c069151d 0x1bc1894b9997c2 0x2486490873897c3 0x1fd25f6c2ad1049) (w 0x2023bfc8090efe 0x113c05b4bef8b0e 0x29625f8c4430876 0x11ca5f9c00907c6))) (q (q (w 0x22625f5c8a717d6 0x22a25fac24d152a 0x1dcc23c48a980aa 0x15444c4bf79336) (w 0x2fdc23983eb067e 0x22664cd8bc917ea 0x11d44698bd70961 0xdcc2148bc7011e)) (q (w 0x2fd45ad80670702 0x2e6444c87bb00de 0x2d6c5e38bc29793 0xc525e1c47308ea) (w 0x2f242eb8bc30be2 0x22665cc88990f76 0x11e2545ca8b0011 0x15a5ccc5350586)))) (q (q (q (w 0xb7c17082b71696 0x264c15bc8990bba 0x2d2e13380689133 0x130a5e4c3f7024d) (w 0x123444c48b5916a 0x1ddc23d42b7856e 0x2a861268aa09133 0x2e4a5ebc09b00c9)) (q (w 0x99c04d4bf985a2 0x2fee0b0815d00ca 0x2f6e5ed891917bd 0x20fc42280d51079) (w 0x2ff6022882697bf 0x11ea5ffc1610ed5 0x100c3834c018586 0x301624e843a9807))) (q (q (w 0x1cba5ebc5ab17ad 0x30262d68c0784d2 0x14da605c5030675 0x9944db4c0d83f2) (w 0x8fc11249b7860a 0x123419f4c0f848a 0x15544324c11878e 0x137c2d64c1390be)) (q (w 0x2f2260ac201049e 0x2a3a5e4c47900a6 0x305e2398bc300da 0x208260cc009024d) (w 0xf1c2394c1b85da 0x1cba60ecb5b0676 0x116c1494c1f8712 0x266a610c0090056))))) (q (q (q (q (w 0x1772611c473182e 0x309e19d8c2592e6 0x57c5e34c299822 0x30b65bf8b4d1857) (w 0x14c3c784f507ed 0x30b419f899b08f2 0x30446118c290702 0x30be60d85e49853)) (q (w 0x11e412187770525 0x30c64cd8bf70a6a 0x11d45e1809100c9 0x14342b28a2e9867) (w 0x30ac23c4a2f96b6 0x2b0c21f4c3588e6 0x30e60908064986f 0x30ee21f808f0e5d))) (q (q (w 0x3a61ec63b0555 0x1bc5f24c3f8ace 0x2cc4522878f012a 0x14c02a847308f2) (w 0x2916608833f1336 0x2f6c5f2c2f31005 0xa4c5d88bdb808a 0x12c40358163036e)) (q (w 0x85449685ab1876 0x30cc0a082e30742 0x164c5228b4d186a 0x30fc19586250bba) (w 0xdcc1c082b71822 0x29166148a2f09ea 0xbb44fc863b055d 0x29146128c0a855f)))) (q (q (q (w 0xf945474a459822 0x305e6168c169763 0x30a62fe8bb108e5 0x30fe2c181af09e1) (w 0xa2c149829517b1 0x30866108bd9835a 0x12f419f899b1151 0x13c40fb818e9153)) (q (w 0x127c3b585790a66 0x12f4388843b11b2 0x14cc12180808af3 0x2e7425185ed0462) (w 0x310653b84bd0e22 0x14c2bd815f1831 0xcec60e853111a2 0x1c4425e88a916b6))) (q (q (w 0x99c032457b89fa 0x311603585889887 0x14b2623cc330851 0x1bc0fe4c4982ea) (w 0x10fc3c384b10a6a 0x15423c8b310eee 0x264c19f899b00a6 0x20444bf882283fb)) (q (w 0x290c1318c148f0f 0x14c02a84fd0b06 0x98e19f833d0ee6 0x30d41318be90bb9) (w 0xadc2508a8f08f2 0x98e6088c23148a 0x98c6088a45173d 0xcfc4cd8bc884c7)))))))) (q (q (q (q (q (q (q (w 0x98c2838381185a 0x98e6088c23148a 0xdcc2bc8c410961 0x15ec2878bc30702) (w 0x291415b87111152 0xaa22bcc2631822 0x19744088bb305ce 0x210a2bdc5b10e1a)) (q (w 0x1dce42787118806 0x17740f282cf0af6 0x2fdc2bf85351862 0x7f408484a1093a) (w 0x14c23984791486 0x7f6608833f1336 0x2e2a2bdc08f0055 0x24c417382711276))) (q (q (w 0x22cc41288130db2 0x24b42d5857b11c2 0xb8c24e85ed042a 0xb3c04e81410c0e) (w 0x17745a685d71786 0x14241c0837303fa 0x291415b85790a0e 0x23820fec2631822)) (q (w 0x128c61942638af6 0x266c5ad8381169a 0x181c60881fd1662 0x7f66088a450bae) (w 0x20421b9c2e7100d 0xb9c3bf457985ce 0x2a3a3bfc81b1012 0x22a623a84790942)))) (q (q (q (w 0x290e44f89f91531 0x110a522cb171089 0xbb440f4b1782b6 0x2ade55b88269793) (w 0x11d21a5c34b1045 0x15545e44be98eee 0x116c3b5829097ef 0x17945fb8c1a982b)) (q (w 0x30b6176881697ef 0x2032618c1a31291 0x264c2eb4c3385ce 0x31060fe85ff13be) (w 0x2a3c625c06d178d 0x2662626cc3516fe 0x30d42144c4f8af6 0x12b603784ac98a3))) (q (q (w 0x12c462181631331 0x7144014c1f983e 0x114629c7ef103e 0x30d462383e3183e) (w 0xcec5a6850509f2 0x16f42df8973067e 0x310460885d70bba 0x7f615b832b03fa)) (q (w 0x204a60fc5671709 0x24e43694c4185e6 0x3156179880c988f 0x2fba62bc9511021) (w 0x2fbe033806900ca 0x170e36c85c30d3d 0x205262cc1c5111d 0x13c262dc801038a))))) (q (q (q (q (w 0x2a62ec3e707d6 0x7f462fcb7f024a 0x296419585c298c3 0x318427a84f716b6) (w 0x9a42d64c6183fa 0x1b4a632c00b18c7 0x17724c0c6d91302 0x7f45108c6785be)) (q (w 0x12f463281fc98d3 0x13dc5174c6598c2 0x28be6308c6509ea 0x15a630c2f3101d) (w 0x11cc23a83bb023a 0x7f44f68c5e98cb 0x317c37386d298bf 0x296436c87930da2))) (q (q (w 0x28bc0fe8beb15f2 0x317e60985e08da3 0x1b42635c1710141 0x288c5f94c6998d2) (w 0x31b62518269024a 0x31be23c82bd0a6d 0x260652c89810a61 0x11c416382690b85)) (q (w 0x170a4c0c32b1302 0xadc195898118da 0x260663486d103fa 0x16ac16381250b85) (w 0x7f415b832b1302 0x2e144c18a989303 0xfcc4584983983e 0x2354206896106d2)))) (q (q (q (w 0x1b4c24e87090692 0x16ac14987051246 0x1c2c35a88e71306 0x1ae403485b30e26) (w 0x8ec33d80670f26 0x2cc436c802d0056 0x14c02a83bb14b2 0xcac4c08c0b0a06)) (q (w 0x1b4451781fd056e 0xeec4fe46d398d2 0x11c452d48b198de 0x6c36c44718b56) (w 0xb3c458847114b2 0xadc0fe86d118d2 0x159c623401b8da6 0x1b6415e85350aa6))) (q (q (w 0x302c1dd8a5908f2 0x7f436886d30036 0x1b4e2f685d68037 0x1a415e85350b12) (w 0x11c452c847900ce 0x31a400d85dd1162 0x1b4451781fd056e 0x16f41dd87508037)) (q (w 0xb7c2eb80570bfe 0x177400d81fd05c2 0xade3018a688037 0x177400d82df18c9) (w 0x248c407401b83fa 0xf741f585a483fb 0x1b46201884a87bb 0x6b41274751907e)))))) (q (q (q (q (q (w 0x22c662b85e4901f 0x143a4c0c0c304fd 0x6443f9450f987e 0x90c12384f09307) (w 0x296e5fb85e0945f 0x15540fe4b8591ee 0x100c41f4bf78bc2 0x30fe1f58586983f)) (q (w 0x175200dcc110035 0x7144094c1183f2 0x2ff2623c8610ffe 0x68c5d44c658696) (w 0x2ea63fe885f1022 0x1106017802b0881 0x31a63f981a3100d 0x2ada637cc030e11))) (q (q (w 0x28743ff4c7185da 0x21844f08866943b 0x1b64446869e98e7 0x269a3c9c7050f26) (w 0xc140044c7596fa 0x9b63b5826c98ef 0x263a63cc1870885 0x2436c498f84ca)) (q (w 0x92e125858898f7 0x1eda487c269121d 0x2fcc4534c7d8942 0x32064d3847498ff) (w 0x178a620cc4110dd 0x269c5644c839826 0xde421e4ac99902 0x34401543798886)))) (q (q (q (w 0x1bee37d8726990b 0x10c20686af0069 0x10b42298b288d5f 0x2ac16e8276990f) (w 0x179417b8acd1913 0x1e443e089390ab6 0x1c3449d89370eae 0x322e2d9870b11ce)) (q (w 0x123421689ab0bb9 0x1fe40c88c8a9357 0x1c3449d89ab107a 0x14ec29f85b30036) (w 0x1b9c3fc8baf0322 0x18bc5e88bba9917 0x150437e86ff0c66 0x27042a0420f841e))) (q (q (w 0x83a5ddc6330dfa 0x24e42af8bbb05ee 0x187438588e71276 0x22b4334804f0e2e) (w 0x131c5d783b30e26 0x6442d9870d126e 0x1d6c42e87fb009f 0x83e64587c50f2a)) (q (w 0x1e561958a470035 0x21dc1098bd10971 0x1fee02186290d7e 0x2882523c39f0799) (w 0x9426b4baf8baa 0x7e402b4bbb804e 0x32361da84c29917 0x323e1328a11175d))))) (q (q (q (q (w 0xbb41798819100e 0x323c62a4c9185ca 0x322a647c2e51792 0x322e16382c5023a) (w 0x2e266458a111711 0x130a027c511009d 0x1aec1098335075e 0x12d42598bd10c66)) (q (w 0xfec24883cc9927 0x13a64ac543073e 0x189c4ae8bbb1566 0x1c4c38a8937115a) (w 0x1772027c5b30e1a 0x80c3f7805705c2 0x121424387fb008a 0x257c2b08c9308fa))) (q (q (w 0x1ea43ba873d0bc2 0x1ea6004869e8e7b 0x24dc47386270e79 0x16c4386870b0e2a) (w 0x32541b0804f0fe6 0x83c28685430036 0x2e241328c54809f 0x17941728045103e)) (q (w 0x32542d8870b11ce 0x143402785430036 0x1e4191404f841e 0x122c1e6407980ee) (w 0x15141cf83fb0672 0x6dc1488bda8a8b 0x12c425682df0f76 0x11d43cf8057011e)))) (q (q (q (w 0x2ca40a082a30e7e 0x109c5a8842d08a6 0x12342a1801b0bba 0x1434107804f0a8a) (w 0x6de4d38a20809f 0x21dc109816d096d 0xc1c1828c7a841f 0x21dc109816a896f)) (q (w 0x157c1a684d082d7 0x18a435f816a8a8b 0x7ec00440438086 0x300429a416b893e) (w 0xc1463d83a10ad2 0x2df464046bf860e 0x106c307473d8246 0x24ec313827311d2))) (q (q (w 0xcd42af868d0d26 0x311c0d1897104f6 0x1f343b188131882 0x1ffc0c8884310c2) (w 0x99435f8b88866b 0x6c64a8361066a 0x2e6220dc04f0a1a 0xe842b489b11822)) (q (w 0x2e240b2830518f6 0xd8420d833504ca 0x1434027801b192a 0xcd602787ff1536) (w 0x247402b82df1049 0x12342ee842d0282 0x1ffc2868c95066a 0x83a19ac01b009e))))))) (q (q (q (q (q (q (w 0x18a41e8820f8d7a 0x2e5c1e8cb010966 0xd8450e81910722 0x1ffc3e6879d0ec6) (w 0x189c6398843139e 0x1ca437086831472 0x27742f081a10e4a 0x219c2aa87ff0a1a)) (q (w 0x6860278861066a 0x6442f0890b1355 0x155400d87ff0342 0x13c430833510ce) (w 0x155453185e68343 0x20943ff886110ce 0x150c2ca804f11e6 0x13e0d0854f0baa))) (q (q (w 0x243c0c189f70d71 0x1a41d241a1844a 0x7e448786d8866b 0x107405589d08837) (w 0x24dc47787588c1f 0x27e440c46938666 0x239c5e485e48d7b 0x116a35fc5b10e16)) (q (w 0x27e44124759835a 0x1ee41a4836c8ff7 0x1c1a03ac07b00ea 0x96c0fc81a1121e) (w 0x6862a18baf05be 0xdb623a8109144d 0xdac61c82df178d 0x11cc2ee842d073e)))) (q (q (q (w 0x150c00d848d08ea 0x26ae168831c86d7 0x131a20dc2df0835 0x2f524eec937153e) (w 0x2acc40c86611602 0x158461689f9143b 0x80c2f085e512be 0x323c2f24a218baa)) (q (w 0x27dc1068a1c94c7 0x25744fc88171346 0x22b45dd870d126e 0x257c38a86270e26) (w 0x239c2f285e10ac2 0x32442b0c5b10e16 0x1c2c47385e50342 0x686281836b0b62))) (q (q (w 0x16c438588e714c5 0xb2a0d0c04f0342 0xb7c0fc8c0d0b56 0x25745dd8a20943b) (w 0x189c50e85e51792 0x1c5449b88ad11ce 0x16c438687130e16 0x1754246846b08da)) (q (w 0xae42ee4a218a86 0x175a15cc5ab0a66 0x298e1cf83cd0b3a 0x154c17282b91712) (w 0x150c00d85e10bca 0xae62d8870b11ce 0x158435e4a9b9442 0x2a6c2d8870b11ce))))) (q (q (q (q (w 0xb9413145618a06 0x14cc2d585e50f16 0x291c02b82df042a 0x5042d8870b11ce) (w 0x175c216859d0b26 0x150c00d85610bba 0x1afa131c5031442 0x140c51082630572)) (q (w 0x11ac2368a1c84c7 0x98c0d042b98baa 0x229c36c41a1809e 0x81a131c41b0baa) (w 0x107433084b50262 0x1ca436285210c4e 0x80c4fc87250e46 0x1d8c288847d0baa))) (q (q (w 0x289a20dc3330f9a 0x197423a810905da 0x209420d87fb0e46 0x20d41b5884304c6) (w 0x98e02785030342 0x298c2a182b91735 0xae62a1801b0572 0xdae246841b1085)) (q (w 0x150220dc2b90ff5 0x62c33886fd0cc2 0x130c106879d0ec6 0x15863708333118a) (w 0x189c2b081851085 0x106c39287290d06 0x98c15c882506d6 0x150c00d81a1106a)))) (q (q (q (w 0x61602785030a22 0x18ba0d0c17f0731 0x150434986ff090e 0x98e4d1820d0cc2) (w 0x1a4c24382f7038d 0x179429f855d0ab6 0x71e4e789a30bc2 0xae60c589d30d25)) (q (w 0xdae41783a91061 0x1f1441f826313ed 0x24dc1d4895d1776 0x189c38988ad0e1a) (w 0x1c2c473836b0e2a 0x21740e3883c84c7 0x98c3e087910eae 0x1c2c49b88e706d6))) (q (q (w 0x2dea0e3c5b10e1a 0x165400d85dd059e 0x140c0e3848d11e6 0x71e0c2804f170a) (w 0x2314261853f0571 0x1c9439186e1139e 0x1d8c42183330752 0x140c41a87cd0f3a)) (q (w 0x71c4338861009e 0x24436c4263830a 0x2d6c2468475085a 0x71c027850308e6) (w 0x318a1b5c263091a 0x112405a841b897e 0x1774213842d05c2 0x123447985950036)))))) (q (q (q (q (q (w 0x112459c87e88ac3 0xfe43334593884e 0x6c5bf859507ee 0x127c2b088250b26) (w 0x28e430e896f109e 0xdac1d487250e56 0x219c2aa8263091a 0x6140e38861106a)) (q (w 0x2a52027c04f0a06 0x201a0c2c6b30ad6 0x2dfc21641c78806 0x175c31189c30276) (w 0x123433382638c4a 0x7d60fa82c486d7 0x1bca2b0c245058d 0x29542634593809a))) (q (q (w 0xac417581148b3b 0xf4426846938556 0x18a410743d18aae 0x176c2ca85dc8d67) (w 0x1afe55a88008d7b 0x2112045c08b0159 0x13c43785b30d7e 0xf4c35680348d7f)) (q (w 0x70426384d3081a 0x3ac0a9822d0386 0x271c1d684b901e2 0x114c3f581731726) (w 0x109c04e82cf10a2 0x123421686bd16a2 0x18743ca86bf082a 0x24dc45689330c4e)))) (q (q (q (w 0x1c3438987150e2e 0x218c3d087d10b66 0x21bc28683611002 0x62c33841c1809e) (w 0x2c04330820d1352 0x1c5449b86271346 0x21144fb85b10e1a 0x21bc3d087670fa2)) (q (w 0x13c0e08503106e 0x70e24682628383 0x70c2ca801b16f5 0x70424686bd059e) (w 0xae2027c04f10de 0x70649b88c50326 0x24e20e1c71d036d 0x181c2ed42639826))) (q (q (w 0x14dc1f285888573 0x152c1088257125a 0x181c24987648d5b 0x25dc41146bd809e) (w 0x175435e82df0d7f 0x13c15c46bd809e 0x166435f42b98d7a 0x1af402786070bae)) (q (w 0x98c027886b0572 0x114c2134263809e 0x13c131886a8573 0x1af612181b884c7) (w 0x1afe24889fd0bb1 0x11d41bc809507f1 0x1c765948b7e8dfb 0x109a3b1cb290851))))) (q (q (q (q (w 0x130a38ec4290e3a 0x176a117c4c5045e 0x166c24987958b32 0x98c027886c8f8b) (w 0x98e0598072809f 0x113422080d306f1 0x34c01547d1893a 0x274e00487068ff7)) (q (w 0x12742fa4a21861a 0x298e0048c6e94ab 0x2a6e1868a5518fa 0x2a7e46a84031079) (w 0x1e4a55ac471179d 0xc2418687938012 0xe8455a82e50616 0x159c0fc85330a6a))) (q (q (w 0x2a5c34f4ab5809e 0x2e665fa8009113e 0x128c5cc846b13d9 0x180463e85f50bee) (w 0x2ad60278567156a 0x24ec55a85d513d9 0x2ad602785b50e1a 0x21f6092887d121d)) (q (w 0x17d25ccc601009d 0xff42d24bd58ace 0x2f6e2ea849104b6 0x159c5cc8c7d13da) (w 0x2ad655a8503009e 0x2ad25facbc70859 0xde463c4ab58a86 0x30460b9800c9803)))) (q (q (q (w 0x5840ae8c0108f5 0xc3c2fb4c01893a 0x9b2639c575188f 0x31f45e785751802) (w 0x27b2647c49d14aa 0x27ea648c5f50b1a 0x124445d8c939832 0x17d45e785750926)) (q (w 0x2e6455a8c9118fa 0x25bc35c4c95809e 0x15d404180090e12 0x153c5ed4c978aa6) (w 0x19840e04bdb8baa 0x1c3441c874f0f12 0x16c438a86271566 0x62c20788908383))) (q (q (w 0x130c09583310722 0x27b429d862313d2 0x103454f802311ea 0x2acc38689370382) (w 0x7062d887150c4e 0x70441484031055 0x128c3a88c9717b6 0x14346478c950942)) (q (w 0x16c438988ad156a 0x7060278b9906d6 0x31f45e7857517fd 0x1fca54fca5506f2) (w 0x2b7c3fa4bdb952e 0x100c5ed4adf9072 0x24ec1b58bb315be 0x325424e85b10e1a))))))))) (q (q (q (q (q (q (q (q (w 0x13c5cc81c10a06 0x21ee43d84d68383 0xdaa236c46d18e9 0x2a7c6474adf9732) (w 0x325c2fa4a9f893a 0x22b45e7830d18fa 0x2a7c0e085b10e26 0x1e4a5edc04f1732)) (q (w 0xc2c184830d18fa 0x140c0278bcf05ca 0x1e4e0e08b9917b6 0x325c5348a9b0bed) (w 0x128c2508a9f0382 0x1e4c2d88713115a 0x2a6e0278b9915be 0x2e0c55383d10d65))) (q (q (w 0x1e243fa89cf1602 0xf4642488390e9e 0x131c0b883ab0d5d 0x260c25a84b30722) (w 0x2acc38689370806 0x256c2d887150c4e 0x22b4386893707a2 0x1c543138ab30e26)) (q (w 0x2e5c2e143d18b62 0x2fcc34f81910e0e 0x128c1e8847d14d2 0x1d442d8870d1276) (w 0x1e4c54d83610a06 0x2a7c0e08ab515be 0x1ec20e0c04f1732 0x17da03ac7c100ea)))) (q (q (q (w 0x18045ea43d18aea 0x26c423586248b87 0xdac388469f848a 0x13c3008a9f109e) (w 0xe840e141c18382 0x1abe1858afa8387 0x2f1a359cbf508e9 0x1c4623a842d02ba)) (q (w 0x27ea3a8cbc30d65 0x17f23c9c3790eee 0x56c1bc47b18b0a 0x58408247c188ea) (w 0x23c43b5415782ae 0x93460083791182 0x27ee16888b292b7 0x30124adc95b0bf1))) (q (q (w 0xfa44784a9b86a2 0x1b4035858491e3 0x2ad60f689d0954f 0x123423a8c390ea1) (w 0x37c034876a95bf 0x1f443eb4b8386f2 0xb9413e8807025a 0x1f461bc87190176)) (q (w 0x60c15582510f65 0x1ece4da82d11356 0x17542e785d31766 0x2e5e172865d1276) (w 0x22040848a27113d 0xc445c18b9708ea 0x17d42fe82e5061e 0x1874386865d15be))))) (q (q (q (q (w 0x70428385b10e2e 0x9f44014b83809e 0x1c643e880bb05ca 0x100c40d47d186f2) (w 0x174c17287b2972f 0x223a5ccc5f50bfa 0x100c4044bc385ce 0x2f1e5d9837305ce)) (q (w 0xdb42ea854b1731 0x2e0c3e88bb3178e 0x1c3432e893b15be 0x1c5c30e870b1112) (w 0x13c0e085070b62 0x1f461d88c8c86db 0x16ac294889911c1 0x2b7e01583789133))) (q (q (w 0x2b7c1338c4318dd 0x141c44c85ad04ce 0x12342bf857d0382 0x17be02785ef0926) (w 0x201c3bc80c50fad 0x1dac06b88db13ae 0xd840dd83790176 0x1c2c444870d1276)) (q (w 0x22662d987151266 0x226456fcbc70f65 0x24ec32e861d1046 0x17bc2d9870d0e2e) (w 0x15f40e085070ba6 0x1234027836d0afe 0x298a2f7c5d50a96 0x2e0e2fc88998622)))) (q (q (q (w 0xc7c114814b03e1 0x224097814b863a 0xaac13788b302fa 0x2e0c5d98bc7055a) (w 0x1c5c49d865d0c3a 0x1d942d882cf0e1a 0x144423085ef12b6 0x15fc2be81c10a0e)) (q (w 0x124c246804f06da 0x109a044c5d50406 0x2f1c156412f990e 0x19740978bb303e3) (w 0x1f0462185b30e1a 0x177404c82cf07f2 0x14a429185ad0036 0x22423a84730212))) (q (q (w 0x14241b681c10a0e 0x2d2c52940898382 0x24ec56f42298112 0x208c38b861d0cba) (w 0x174c1b6c5b30e1a 0x8a418985fb0e32 0x12340e0804f00da 0xc442fe42298baa)) (q (w 0x1f0660087188bdf 0xdb42e988bb0bf5 0x12442498c930baa 0x324c2f787c1091a) (w 0x704044804f0452 0x17f2114c4930922 0x1e4c5db436d861e 0x224283822900de)))))) (q (q (q (q (q (w 0x124c248848d0382 0x22ee0368be08453 0x13c11485cf0be9 0x256e53885dc8453) (w 0x17bc1fb83f9024e 0x1ddc37e895a8bdf 0x1bf623a83790f82 0x16cc386865d03e1)) (q (w 0xb4441141f19046 0x4bc2f786fd03e2 0x8a461184750212 0x7040448507009e) (w 0x206c60887d883e3 0x14c1d242299006 0x1f9a1bcc3790eee 0x24cc2f7c841135e))) (q (q (w 0x36405d85b10e2a 0x2edc47887928dfb 0x13c24684910926 0x70404481f10a0e) (w 0xde43a88bb6809f 0x13c23a847307ca 0x2240f88aa70a0e 0x1234359404f8382)) (q (w 0x204461887fc8113 0xde61f283a483e3 0x1e4e40c89af0fb1 0x1f063f984030fe9) (w 0x21aa56fc403109d 0x11d2027c04f0382 0x237c23d4b4b9872 0x23c434048df88e6)))) (q (q (q (w 0x2e6645c8c7a9707 0x2e0e2fa8b830bf1 0x21125e3c48d0ec1 0x237a2aac83f0aaa) (w 0x2f3e21e843b030e 0x227a5eaca370fe9 0xccc41b4bdb8afa 0x9341364be1908a)) (q (w 0x2e0c2fa8c010dd2 0x2fce5e785bd0bf2 0x13a5fac06d1889 0x62c0a54bf397e6) (w 0x1b241888bda8297 0x2fa25edc5f90bea 0x2fa61d280530922 0x1f625ffc0451765))) (q (q (w 0x20643f788171466 0x13c5888c01808a 0x304627f8c64980b 0x30160278bff180a) (w 0x11f44a68b3b0d95 0x2d242de80a90ec2 0x9e45da8431179e 0x208c4368833009e)) (q (w 0x301428285011082 0x2cf42f346cb809e 0x1f6a4a6c819162a 0x2c5640b8c2d025a) (w 0x13c5ff8501176d 0x200451987ea9677 0x113c6004b3d906e 0x30440278b3b179e))))) (q (q (q (q (w 0x315c5dc4b49809e 0x2f3c2278c019082 0x2cec5a485050a02 0x2662365c6cb009e) (w 0x192c35c4b3b81be 0x192e18880090e0e 0xc4c0ae837908f5 0x27cc24882cf0c96)) (q (w 0x170c2c688b91922 0x17fc2fc824d09fe 0x163602786cb0ede 0x243cd812d0e0d) (w 0x9341728bdb0afa 0x2102325c5f90622 0x2f6e1728b499772 0x17e42c6850b1562))) (q (q (w 0x3016365804f0bfe 0x208c42f8a9d03e1 0x163460281f18ffa 0x14045f98bb68b1b) (w 0x13c365858d0a0a 0x20e409687de8b1b 0x166c62646cb9036 0x11d421381390036)) (q (w 0x277c24685bd0852 0x172a027c04f0b1a 0x163622781398536 0x11ea54ec3110e11) (w 0x9b40ae816118f2 0x22ec2fe426d8896 0x192e32585f497e7 0x30164228b450fb9)))) (q (q (q (w 0x276a608c29b0b8d 0x15d413649db881e 0x308e2fa85f918fa 0x17e4374857f04d9) (w 0xe92136c5f51706 0x170c3b0847b0922 0x194c08a4b8398fa 0x201c09687d69873)) (q (w 0xc4c0ae8b82988b 0x17fc3b785f9049a 0x31d60048c029707 0xa0463e88991705) (w 0x1dbc2ff85f9049a 0x26fc35088a29133 0x201c41c87dd0d43 0x2d2414d81f09707))) (q (q (w 0x22642e385f905ca 0x11ca63cc04f0bfe 0xe2c3b783e51326 0x9b4340845907be) (w 0x285c55485c51132 0xc44460804f0b8e 0x17fc2fc876f18f2 0x13c63c8aa90c96)) (q (w 0x2a43ef426d8bfe 0x1c9434182710806 0xb3c2a98a450bc6 0x188c12d85d90b42) (w 0xe2a1efc4930baa 0x26241f083d903ae 0xcfc23b8a6108b2 0x153409d85c70b8a))))))) (q (q (q (q (q (q (w 0x18142eb85db0c46 0xf7e1ef8c04867f 0x31c4302833f008a 0xcfe136804f1766) (w 0x192e2d48a8907f9 0x124c2ea825b0c46 0x171c3b0829d0922 0x1814027833f0b1e)) (q (w 0x22661a78044867f 0x188c2ec821b0c95 0x262624884930baa 0xde403783d90439) (w 0x171c23b8a610536 0x176c311854d0276 0x2eca10ec6050bae 0x8744c4858f1132))) (q (q (w 0x1814136804f067e 0xcfe50d8bfe843b 0x8761368605043a 0x8742c789890ec1) (w 0x77210ec605009e 0x171414e83870372 0x15ac2d4821f0b8e 0x17544c4821b0b42)) (q (w 0x181431285430bb2 0xe1c22b85c4870f 0xe1e30286251312 0x18944c4858f067e) (w 0x9b40278605043a 0x20cc51987fc843b 0x874600433f8fce 0x25ac5db447784da)))) (q (q (q (w 0x13c23b8c650536 0x2d2223bc21d04da 0x100c365476185da 0x2ecc602886d05da) (w 0x1f945c087da8d97 0x26743d287390ee2 0x179c39287230d06 0x208c609894d05a2)) (q (w 0x1b2c218844b10da 0x87402782970b96 0x9e42ea820308fa 0x9b4632826d08ee) (w 0x2c445db4739843a 0x11de23b821d0e72 0xb8a39cc3bf0aa1 0x1ce639c85dd0276))) (q (q (w 0x1b2e136821d0d95 0x110c036844b06b5 0x1443bb8127087a 0x11d423983f70e72) (w 0x11de23b821d0d96 0x289a365c9f10fbd 0x179e17685e70c76 0x212231dc21d176d)) (q (w 0x31923bbc83d0806 0x11dc31d896b0536 0x11de10e826d009e 0x9b6136821d10d9) (w 0x16b23b0c7611045 0x894220852f012e 0x11d42ea85d30b9e 0xa7405b81d703a6))))) (q (q (q (q (w 0x266c5818a1701ee 0x172c2e288df0e66 0x26720e9c44b087a 0x1d8413641d79216) (w 0x18ec0e98bcf089e 0x74e027821d08ee 0x1f745c982e51759 0x19dc63580ac843b)) (q (w 0x27040c589db0c7a 0x187449b82d115fe 0x1c3449d89b50e2e 0x39c136c40f0b6a) (w 0x9c43c2874b043a 0x16d4386893b05a2 0xbb45ef421d9072 0x1c2c473821d108a))) (q (q (w 0x8760e988430b6a 0x183a220c1d315bd 0x27040c58477939e 0x1e2442584170832) (w 0x23bc49b84030f72 0x16d4386893b11b6 0x1c3449d89b504e2 0x106622082d10b6a)) (q (w 0x872220c3111925 0x291210ecbb30832 0x16d438588e713f2 0x74c10e85c30ee6) (w 0x74c435421d9766 0x5b4495421d843a 0x88c01b42eb85d6 0x10662468426806f)))) (q (q (q (w 0x1d7231dc2a518e1 0x31b4453463d8366 0x61602881848ebb 0x3132131c48f04c5) (w 0x124c479448f884a 0x1f960358b1e8f4b 0x2c4a44cc76b14fd 0x1ac5ec490b8b06)) (q (w 0x25362d58bee9257 0x2cea097c48d025d 0x177c458499384ce 0x27c660b84269337) (w 0x2b3207fc4cb01fd 0x2acc02144cb8ab6 0x2f741df87d28087 0x13c404082450a72))) (q (q (w 0x25542fa84a700fe 0x15dc52a84bd173a 0x1f3e13387ce942f 0x1f9250ec54b1439) (w 0xc3c48547e582ca 0x2536134894c9217 0x2e0a52ac0391891 0x189c4be4a6186e6)) (q (w 0x14ec34385d712fb 0x286c3f98a5d152e 0xb443ee817314c2 0x115c4a54a618c0a) (w 0x1404608494b89fe 0x155c1974a7f8c0a 0x20fa2abc40d081e 0x175410a85571362)))))) (q (q (q (q (q (w 0x325c26b865508d6 0x255c35185d713e6 0x19fc49d853b115a 0x1fcc54b82390d0a) (w 0x252c414834914fe 0x1d2c41c87b514c2 0x155e25184a10c0a 0x20a41c3855512dd)) (q (w 0x114280834f1436 0x28ec4fc434f8c0a 0x155c5308845069e 0x2a5c3ea434f9072) (w 0x2bf22aac2d1133a 0x1c243ef8afb05ca 0x128c25082d10806 0x1a8e201834e8aaf))) (q (q (w 0x28ee41582d117a9 0x155c4a58a7f0d46 0x1b2a2abc21d069e 0xb3c395861d0806) (w 0xf7c52285db0f16 0x181450d863b0a02 0x155c0228a7f008a 0x8765d9821d069e)) (q (w 0x9bc138818b1581 0x87610e8bb6869f 0x30c21efc0090d71 0xf422abca971206) (w 0x8743bb43d18c06 0x169c1e285a0843b 0x169e4ce87ea878b 0x1dca34fc69f15f5)))) (q (q (q (w 0x267c006421d843a 0x6e2006c17313b2 0x6e60f181df047a 0x8f6146870f0525) (w 0x124c4fe86230bb1 0x1a8e30288f30922 0x288235cc5af043a 0x141409c46cb8616)) (q (w 0x9a40928a228273 0x1afc2eb470f80ce 0x1dce25f8b3e8d7f 0x108235cc6b9176d) (w 0x64444d442184ca 0x5bc25a47778666 0x201c634892482df 0x128c18685f89137))) (q (q (w 0x7fe5be81fe9207 0x1dac447898f112d 0x11bc164489788b6 0xd6c21f446f981a) (w 0x10fc488835a9297 0x141439780d3024a 0x267e14d844f0b96 0x2886015802d051d)) (q (w 0x2444511c07f051d 0xe2409280df060e 0x298613282971442 0x24b41d0824b03c1) (w 0x1442a58c0d0d5a 0xf40dc81971522 0x301c2de85c10896 0x29ba125ca610b5a))))) (q (q (q (q (w 0x1cbc01680670b7a 0x27f42e88a468d5b 0xbec0ec4a478ba6 0xb1c0cb8211093e) (w 0x1004523890f10fa 0x298435681251222 0x7ec3b542118b56 0x10fc21d890f02c6)) (q (w 0x2444200835b148e 0x8442e0872f024a 0x1ae4125803d067a 0x27f41cf8a588423) (w 0x127c18b42fb8ba6 0x243c43e82c703f6 0x112c397812505f6 0x298412585ab0422))) (q (q (w 0x1f1435f42118d72 0x1712108c2110497 0x1006225833d8a0a 0x84635c899f0421) (w 0x10f4488816b121d 0x1cbc069812505f6 0x1ab619f824b089e 0x2444165816b10f9)) (q (w 0x16ac005812505f6 0x112c603416b8496 0x8440b585ad0d5a 0x9040f0416b8d72) (w 0x5ae0b588408423 0x3182356c0b708f5 0x320c62a8c830752 0x1f164d787d68d7f)))) (q (q (q (w 0x204243ec72f0d71 0xf344fe499f84fa 0xc1438d43cd8bba 0x3143f1471b84ca) (w 0x2242523c7570f22 0x23141a184c3041a 0x257458088330666 0x21045598409139e)) (q (w 0x13445dd8a2910ca 0x12fc37148919826 0x2242530c16b1453 0x1ca43708a390c4e) (w 0x204442f86bf0e4a 0x21b453086b90896 0x5ae0b5841b10fa 0x1afe23d87af08e9))) (q (q (w 0x21b23d7c0d91295 0x126c3d7887d8ec2 0x1ebe35c816b03a6 0xa4413380670629) (w 0x10dc3ac8891851e 0x127c24d82970f5e 0x1d6635c816b03a6 0x1d843d7cb3d1089)) (q (w 0x252c14c896a9297 0x5ac35c87590a16 0x252e14b8b948eb3 0xa6444889930059) (w 0x74c24f876101b2 0x1d64225894b02d6 0x112c4a58bfd0d72 0x1d6635c816b0eb2)))))))) (q (q (q (q (q (q (q (w 0x21da3b0c45b14dd 0x187413d865515b6 0x1c8c39589dd0d1e 0x27e419989750e4a) (w 0x1e643af88111066 0x208c2bc82d10f92 0x1d64436884110be 0x2374422489182d6)) (q (w 0x163246ec827156e 0xbcc13e49938a0a 0x22444c98c0093bb 0x1d663ac816b0d72) (w 0x22463f789711005 0x5ae3ac816b18c9 0xe3c1c683c107fd 0x10f40c386ac871b))) (q (q (w 0x60c0ee41878876 0x31542f243ff8332 0x181450d46ad97ee 0x25c65f8847a8eb3) (w 0x5aa530c0d3087d 0x90412e4ac18d46 0xb2a120c5a90b3e 0x16ac149425d8ac2)) (q (w 0xc5422d876b0ac3 0x11ac10a81850a6e 0x150c31285d90baa 0x127c24d816b0c0a) (w 0x14de35c8ac103a6 0x206440b87770fdd 0x1ebc52d80450e4a 0x18143ac858f157a)))) (q (q (q (w 0x14dc560816b0d72 0x1dde022889e8a6f 0x14042ea846b030a 0x5ac30283870c4a) (w 0x2b040e9849f0936 0x11e20c2c5370d72 0x25cc311813b074a 0x207a1c3c5db0bae)) (q (w 0x154c5fe80451122 0x14042ec821b0b4a 0x17544c483fd0c46 0x163c1c384910926) (w 0x5ac29b8605030a 0x1ae456081d30936 0x9640d681e082d7 0x78618a8c14830b))) (q (q (w 0x36414c8a2315b9 0x289c0a582aa870f 0x14de2258b9488d7 0x163e017802b0885) (w 0x274c3d48a330f35 0xf944b845a587be 0x240c18486811182 0x17fc3b7824b0bf2)) (q (w 0x5ac24e81d3093a 0x308c2e241d38d72 0x12740e98603153e 0x162a0e9c6b902d6) (w 0x71c404458b8bfe 0x1a061108a90838f 0x243a35cc26912c5 0xa5c38d4891842e))))) (q (q (q (q (w 0x258e37181b48e37 0xf961f283e109d1 0x25c627684d509d1 0x186e30d8491114d) (w 0x288e25e89898016 0x1772519c2971519 0x16b45d782bb0a96 0xaee0e988a717de)) (q (w 0x124c2cd81f908dd 0x253424889fd0baa 0xaee0e982bb0b5a 0x2a237c33f1081) (w 0x288c15d494d914e 0x229c0344a8d83a6 0x229c5be85d4953f 0xaec2d58069024a))) (q (q (w 0xbc4b842bb951a 0x2b064918806951b 0x2a9215dc6a30575 0x2fbc15f892d00ca) (w 0x1b8c16084750926 0x178a15fcc630b5a 0x161a160c5190df6 0xafc0e94587849a)) (q (w 0xafe0e98a230576 0x25c403f88c109d5 0x288e0c887fc8df7 0xaec18b8a87176d) (w 0x11ec1f0806f00da 0x1a8c15f8069024a 0x7e42a385328577 0x13a427d8962857f)))) (q (q (q (w 0x1bc62e83e707d6 0xb322a3c2bb03a6 0x318c5f741ff83fe 0x16f4603496383a6) (w 0x2a344b1824b0962 0x74c2d68c630576 0x1a8c631854700ca 0x19413481fe8a8f)) (q (w 0x1ae4033496380d6 0x1ae2546cc3f048e 0x26ec27780670486 0x161c2774a8d951a) (w 0x2eda2c3ca8d00fe 0x12f415d85870936 0x9c22c3c1d30a8e 0x266c4364a8d8d06))) (q (q (w 0x2e41c38a8d0e4a 0x26c167809d0282 0x12c4092843904ba 0x138c1f3802f1376) (w 0x151c2d582bb0b0e 0x22f452c40b983a6 0x161e18b81fe89c7 0x16f421f80d308dd)) (q (w 0x1c94347827c88df 0x296423788bc959b 0x13ec4fe82df0baa 0x13e42a3800b09ba) (w 0x161c256825d03a6 0x49425e85ab0576 0x74c05c85470016 0x126c63b87ce88df)))))) (q (q (q (q (q (w 0x137c005846f176e 0x74c2a382bb0172 0x172c07b803a8173 0xd542258591087e) (w 0x2e635180b881ef 0x2e4091816512c5 0x74c15d8547097a 0xaee2c0876e8173)) (q (w 0x22237c30b0f95 0x74c05c846f0576 0x17fc50042bb8016 0x151e00580090616) (w 0x2e415d84a103a6 0x161e2b689ba8577 0x13cc30182b718fa 0xaee05c81d30576))) (q (q (w 0x2e415d85ff1205 0x1a8e13d88108577 0x161a45ec35912e1 0x12844a9458789e6) (w 0x22a6454842c95bb 0x277a19ec4510679 0x1c3a446b98d72 0x1ae43a4c48d0bb6)) (q (w 0x1062126c247049a 0x1ae622a8007800e 0xc2c4ef424d849a 0x6a126c24d0bee) (w 0x57435f4afd95ee 0x17ce18985f31607 0x128c35c80090e91 0x9341b585850bea)))) (q (q (q (w 0x1ae622a8ba2849b 0x93612684a1178d 0x2c465ad8af70a69 0x936126824b13bd) (w 0x93a589c0af0855 0x8420fbc1f704ae 0x1d8a108c76109aa 0x227a12bcc81134e)) (q (w 0x62c4ed47619786 0xd7e1af838c8ec7 0x2afa126c5ff0499 0x12c0ff489f8bfe) (w 0xc24132828d14be 0x23c26f828e94bf 0x10ac0a18267167e 0x277a26fc24d0b96))) (q (q (w 0xcd43d34b1f8b7a 0x2c7c2ff85c69677 0x2cf61878a00963f 0x128427985bd1612) (w 0x2c7c26f4b818946 0x137e126889f14be 0x171c4b885f11595 0x21fc0258b8106b2)) (q (w 0x107c5bf84731662 0x137c5ad848f169a 0x107e126889f14be 0x2b744818b3d112d) (w 0x9e412684190b82 0x154028844089bf 0x2cf456e8ac90bf2 0x161c0054441849a))))) (q (q (q (q (w 0x2cf422084a30012 0x137c20c85c115ba 0x225a220c299049a 0x12842518a5900ce) (w 0x9e419d8c1d0916 0x170459e44df96b6 0x122c4688c511832 0x1284251833b00a6)) (q (w 0x11045ad84df183a 0x1cea20fc41f049a 0x107c25e8577167e 0x2b744c4441f849a) (w 0x22fa220c5ff049a 0x110612684410ada 0x932245c5ff0bed 0x110425184a10a8e))) (q (q (w 0x137c15b858689bf 0x93422084a10946 0xadc2ff89de856f 0x11062c08bf2856f) (w 0x26ea26fcb030bf9 0x128c45e45479202 0x9a439d45878942 0x227e44e8577097a)) (q (w 0x24c03348bd849a 0x128c0538081085a 0x22742bb84bd0942 0x2f12053c2b7049a) (w 0xd6411884e90492 0x15dc25e8a770882 0x28bc57b8532917f 0x128c053808106b2)))) (q (q (q (w 0x15dc45e88bf0942 0x93420f82b7097a 0xade5f488de814f 0x1274461858b1425) (w 0x1eb426440a7814e 0x114448b824c883f 0x2bc00540a7814e 0x1174246842d049b)) (q (w 0x151a2c5c419014e 0x128c2c5856d0c02 0x12344a645478942 0x1cf444b458b8a8e) (w 0x2f2c18482650b02 0x224239ec46f04f2 0x6d412d85a30446 0x11ec1ec83e109de))) (q (q (w 0x26ec4d38069024a 0x17f418689bb153e 0x11bc39e858b0ada 0x1b4c4dd43d98a8e) (w 0x2bdc2468a5900ce 0xf6425084a315f2 0x109a1ecc3d9183a 0x19c09288a90e6a)) (q (w 0x128458480a7091a 0x151e1ec8afd0946 0xcd42fe83bf171d 0x229c19085ad09b6) (w 0xf6419ac47308ea 0x12343d1848d0a8e 0x1284251808087b3 0xf6644f83d88103))))))) (q (q (q (q (q (w 0x27c403387350859 0x2c241ec80a715fa 0x136e24684a10946 0x1c2c44485790d45) (w 0x6cc43588230b76 0x136c2c184ef0332 0x29c1ec84a106b2 0x128c2508b0889b7)) (q (w 0xd6427744db89b6 0xdaa2a3c583035e 0x136e26d858b8c02 0x1ce403680550749) (w 0x1cd638885fc8da7 0x11d451886d30111 0x136c1ec847316b6 0x137e03684de89b7))) (q (q (w 0x25c226dc48d09b5 0x20405383590a1e 0x128c26d84bd0aee 0x1654299450f8942) (w 0x8c403f8243173a 0x161c2bb84bd06b2 0x128425180810a1e 0x20626d8577097a)) (q (w 0x307453b848d0e21 0x136c1ec80810463 0x90e24e83348103 0x1d4219ac49d0e69) (w 0x90c19a84e1162e 0x1274239847516b6 0x2a7a121c48d0102 0x11bc45589bb091a)))) (q (q (q (w 0x186c2c74335893a 0x127419a858106b3 0x222121c0810486 0x127426f8089983a) (w 0x2b2219ac2430102 0x10f4224837900aa 0x11d45ad86b302b6 0x90c040849d08e6)) (q (w 0x1afa0adc48d066a 0x2a1c59d41218242 0x90e24e83570882 0x11bc0e188ab1131) (w 0x8c42bb84bd093a 0x2060ad8081093a 0x2042d6841b0641 0x70e3b685da82b7))) (q (q (w 0x56e04084bf02b5 0x208c118c2d116f5 0x56c053833590d6 0xfe44ad878e86f3) (w 0x2d921fbc3f707b3 0xfe62eb85db14e2 0x2041bc83f716fd 0x56e246815b0946)) (q (w 0x96c0f182210b45 0xfde118869a86f3 0x25340adc58b02b5 0x11045ad83348883) (w 0x162c053815b08e6 0xcd61f78a0c82b7 0x27ba0adc48d02b5 0x1772220cbed164e))))) (q (q (q (w 0x152429a8479057a 0xc842d68b8908e2 0x1234251870f18fe 0x21ea26dc5ed0be2) (w 0x255c04680c707a6 0xd2446a840d06d2 0x1c2c38988ad0d6a 0x236c408884d0b62)) (q (w 0x1ad403a870d1276 0x107a063c5b10e26 0x14e429d81e50566 0x16ac14a81530a62) (w 0x8d41498291140e 0x103c1e984d70332 0xda44ab80bb0046 0x11e4084834911aa))) (q (w 0x123461a89ff0656 0x1c3432e893701ce 0x1c2c38988ad0d6a 0x31c42682790b62) (w 0x16c438986b500ea 0x30d44ff832b10be 0x314422e8833091a 0x75891a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372529668),(3,1153058408503115989),(4,113261375897747),(5,1966226),(6,391845606865444884),(7,140203907727550),(11,27984887844),(12,20669816852),(13,129758010237125),(14,1062978720179380399),(15,1196039),(20,1196169),(21,1237138),(22,1368210),(23,1630354),(25,145138219417609),(26,11953868503918762827842),(27,15906611389),(29,11275534473),(30,13423018121),(31,13423149193),(33,58487614030674031571490072207470673924),(34,17047027771),(35,9187478468785342161043),(36,10920801280799883427865),(37,117658147291287),(38,27985092644),(39,1049465171914481850),(43,13691617436),(45,27918327870),(46,14942214005766452543494),(47,1396185709312139289),(48,193141617416390632146481496068),(49,210015244574767),(50,1302674),(51,1433746),(52,1695890),(56,8892402629997260054577),(57,990909029500002452),(58,22655951792040682953540189576676046478910116282489),(60,21475344401),(62,10330847757756753248281),(63,113262516822174),(64,1148544913271070920),(65,1035941175671111782),(68,8191340774156846710942),(69,1243039678521868309),(79,169328817414163),(80,11807285334449135616032),(83,140204444442837),(86,10182981046451145187346),(90,85772108734610),(91,100065961246871),(92,1144051209248342203),(98,762655692143438047075794731012),(100,103373414358607431060406296),(101,10256777031044749778962),(102,10256777044239291965458),(103,10671562903),(106,1720444883825385534),(113,819742003801809042),(114,963857191877664914),(116,1724912746170343449),(118,20670750780),(122,990909029164458135),(123,75264192600710593008705704),(127,7220805236920506040623262741954566),(128,140203907580013),(131,7969822187946138304648),(133,65798368007487139863547262943834980356),(144,8634076146023695376531),(150,46733405413401),(151,986405429872984219),(156,1121515067961319577),(161,972894630654967954),(165,435579043755315770397467999638603014823954),(170,9408807852129016660127),(171,7969853728537095381128),(173,1148546562538512584),(181,1144051209986597076),(183,193520220741657),(186,10805821596),(187,65289410679062857648423062),(188,10805805208),(191,1342104577746755623),(192,1477227411921223688),(194,72846340749794557503545480),(195,569519521534910338388012220568),(196,20669898787),(199,102266125508775),(202,1376421),(203,1400997),(207,1148521271623344298),(208,492783704000775463913650723540852478935079),(212,10846928735012546469922),(213,8120827936),(218,100067236446375),(219,8670969634171584471212),(220,70126183868684796863742088),(223,1085494518957334697),(224,1117025214377279707),(225,1153042465181704379),(226,56629412683817),(227,117661972742198),(233,136904634491092),(234,69824357580825),(235,210562181464089),(240,76774390441858018972123294),(248,1080990366889853096),(250,7010609527555859275949),(251,71939757092565227463319718),(254,1720503712730833002),(255,8633932013241554550938),(259,32947139636540034250833924),(260,175929175679008),(261,175926021562405),(263,7951576102227283599425978381762566),(264,594283460734921598935651041416),(265,1513254010252525640),(270,8486488679886760657016),(276,84632703417257186367586324),(279,107598382825243280509370374),(280,990909029164195899),(281,195720317820963),(284,7248240681),(285,1196037),(286,75264118629069118980341910),(288,77380144848956864553386152),(289,5172593874693108241112054520823966),(293,140753260732603),(294,131955690774677),(298,1369121227842879528),(299,8191340775806986453144),(302,846779546229661850),(303,131953275027628),(304,131953275027624),(305,986405429872664729),(310,299607786742957374666906320900),(314,1387155418434011165),(320,140204444623063),(321,968391031162069145),(323,193520221020221),(324,9187518980837935972488),(335,8670825501388973662362),(343,571990141984653338),(347,8634076146023695597719),(348,990909029500354713),(349,136903896236219),(351,8892402629447102455981),(352,4685968450062046019646),(373,66524480495647),(380,118477608298068373619736582),(381,9482684920208349946003),(383,210015244214303),(384,1040455772025438319),(385,122106156644342787438133278),(396,1477237307928551432),(400,14295654546),(407,2089281327771039405301756061679620),(410,8892393620595224207441),(411,12027736546106405347394),(413,13691846853),(414,1153058408100339881),(415,1080973873007231061),(418,136903627808914),(421,131953878958207),(423,6247190151800804193506147891724292),(425,1085494517682479270),(428,8634076146024299741371),(429,126457663258823),(430,126458200129735),(431,594281345040995349531188600968),(437,140753663385813),(438,1148548761762848943),(441,954863182198333499),(444,596759038582046463027678879880),(447,72846562344929316084162736),(451,75263565298804501731590297),(452,968378385838825619),(454,72544109439018734414512264),(456,23891632173),(460,896368328881499156793367478314),(468,210015244607591),(470,23622950944),(475,128452353245149422426865732),(482,77380144857964063674138800),(484,995399983804268701),(486,8707854109071696756923),(488,1148554810351927471),(492,594281949245668738815967322258),(493,117661771563207),(494,9445818463006825767088),(495,927851486079336520),(498,1044962122311262411),(507,8117526766917455593593),(508,1153053461707456698),(510,114912791199944),(511,8560081976653508829221),(512,1153058408234557609),(524,120411020501188),(525,128658297020563),(528,9187320822454331687062),(535,131954080358574),(544,74960263545368472956649497),(557,113261375971486),(565,435613604007794057115843484379836900933650),(566,67405768890801585246396594),(567,1148544913472184495),(568,71032767728592055201939643),(571,484618584855682865146583720297808011509764),(581,140204444598462),(583,8634062631925674623125),(596,139652943790294),(598,139652943757487),(603,9150512907099087233144),(605,1121523315305283753),(613,484583194241461855984582593814504256094212),(618,131405465313438),(621,77682892808186039023345851),(625,9445723878067594027155),(627,77077839584549566758051999),(656,27985281092),(662,64382716206256697879199880),(667,1121514518205628585),(674,1612358492499927119),(675,631419546256441234327877312681),(682,1387201054408089659),(683,56628808704041),(684,1612347497383321638),(688,1022421581300023446),(700,131953609662523),(701,1237141),(709,140203907571925),(710,1121523864993865881),(711,14899929234),(712,8560262144282467025032),(713,24092778532),(715,119860996030522),(716,130307900022971),(717,15906726044),(718,4563894308),(722,64080669398949308855992472),(723,11364338347281776025660),(737,140203907703006),(742,72846488539936973401940144),(746,14832853164),(755,69826370822170),(759,1261139851287396374),(761,5172606255000195419084581445746862),(772,170434436251703),(773,229262671650852),(774,14499438098204019703812),(775,56494056013015239330133498997078278148),(776,14647012050793696116740),(777,14794631044877875544068),(778,17180762173),(779,20670021673),(780,15839494205),(781,8634076146023695605907),(782,3547457),(783,25636626463),(785,16175177884),(786,140753663516892),(787,3514721),(788,14499483139698522718212),(789,14610163604140780027908),(790,14794640053176776130566),(791,14942204997467551956996),(792,1860009738398629923),(793,14351918195407746891782),(794,8117526769666905833618),(795,14610172612439680614406),(796,1950081730946039843),(797,139650191056955),(798,8523364145387386757278),(799,3219733),(800,14647093112288856678418),(802,2285845),(803,3252503),(805,77380144848956864285180080),(807,3449113),(808,9445854489602069692568),(809,3186971),(810,21475319839),(813,1787979082126901252),(814,3416379),(815,3416411),(816,193519751372873),(817,3252519),(819,140753663336636),(820,3481897),(821,1004406083547447455),(822,3219755),(824,1751946986573053956),(826,3285297),(829,1196049),(832,1941669),(833,3449141),(836,3547445),(837,1040453574143418569),(839,3449143),(841,777511577262185825677240139794),(842,175942530482221),(843,169878707724330),(844,14630928474),(845,12483444794),(846,8523395679932774727833),(847,633902378027517762805140512943),(848,391847256401567769),(849,1396247838094508070),(852,572017629976821792),(853,10201743384),(854,1720503715952509055),(855,140203907309743),(856,2679109),(858,3481929),(860,1153058408100077721),(862,126456052408487),(863,1053964373293908122),(864,8120680477),(865,2924855),(866,3449173),(867,175925820317728),(868,1153061708111470767),(869,9408794353975390855252),(870,3383639),(871,72544035643031940511367320),(872,128657222615125),(876,16644194424),(880,3449189),(881,15168135351),(882,819742003801809045),(883,69827109412967),(884,1153061708111732943),(885,1153061706769293471),(886,14832804012),(888,69825162887200),(890,572017632728301606),(891,28186763326),(892,3416427),(893,8560329705973794463902),(894,8855405545860984135801),(896,69822948122649),(898,12215009334),(899,14228275284),(900,963883581633183830),(903,1148547112294113455),(908,1148548761561784510),(909,1121499123834806441),(910,8634067138825112166552),(911,855787295843999891),(912,1121523314298650777),(918,1121523315104096440),(919,14497276050),(920,71032620136623418419798216),(921,16107839691),(923,20871897150),(925,130857387704466),(927,103914050592914),(929,11364050136150568026132),(931,20669898772),(932,9445854482457324355730),(934,8892402629447102578844),(936,70428120337833205308014750),(938,2523181),(940,136905372393641),(942,9408897944465280819347),(944,7600896327966262542399),(945,1751948086286008324),(946,140753260478620),(948,8781695141206178521257),(949,113261375897751),(951,140204444598494),(953,128658296987795),(955,9371873833233950245022),(957,1004420374849577106),(959,93700237486280254487330902),(961,103916332523676),(963,1720507011534602367),(965,210019204644991),(969,10331131546663133855766),(970,1153051812507123899),(971,126458804224199),(973,927837191354384408),(975,120960977592474),(977,140203907580091),(978,1153054010456367261),(979,8191340768108593004690),(980,927837192025522216),(981,860289795624386711),(982,102265856147493),(983,9371900862527893078142),(984,631421964218832994419017760942),(985,792376537183740426608500523067),(987,1153061708514443471),(989,120960977461407),(991,981897980142665818),(992,117661972627496),(993,999917329072120009),(994,10330996419978118742038),(995,175933739221017),(997,1148544913472209071),(999,968378385771577491),(1000,23891517517),(1001,119860459299015),(1010,1053964920902049951),(1021,14429659287),(1031,71938096854073946102120617),(1080,1261048030589820950),(1081,69823841800875090709463190),(1082,972895730301067417),(1083,14462598659850004201478),(1084,1582191371073917402547305542893572),(1086,1144046260976042136),(1087,1148538865957069002),(1088,1148547112361484495),(1089,69823399142073763710042258),(1090,8523817015),(1091,175924880646176),(1092,3383607),(1093,3088695),(1094,544992183921860649),(1095,927841590474686518),(1097,1022439721631121555),(1098,14351864145614343290884),(1101,93699573259368513571446868),(1102,15772475570),(1104,1396172513494884393),(1105,1396163717401862169),(1106,3481957),(1107,999920078253678739),(1110,3481959),(1111,2941239),(1112,1720514711739875455),(1113,8120664084),(1114,8121057348),(1115,140203907727582),(1116,140203907596495),(1117,113812272791734),(1120,131404995747998),(1121,1121518367436087446),(1122,195718774595620),(1123,68623971403457890512896667250684116996),(1124,8120729636),(1125,1153058409308414153),(1126,1121523315238314134),(1127,8120655913),(1129,968391031363518614),(1131,4464440851153048338457),(1132,1040449725718405270),(1133,2523141),(1134,9371900854832251207806),(1136,8597038522895112151190),(1137,1148538315932745878),(1138,66527836299334),(1139,3383679),(1140,20669898793),(1141,140204444549336),(1142,2924853),(1143,3416405),(1144,77077839544019371282784442),(1145,140753663393979),(1146,5),(1147,3137657),(1148,67103315993896003271114898),(1149,8120664100),(1150,2547833),(1151,986406529182982294),(1153,1153061707037761695),(1154,229262671650857),(1155,1153058408234655928),(1156,1121523864994226360),(1157,9408879931715770310831),(1158,1153061708514517182),(1159,986391685037899923),(1160,1058466323385409690),(1161,855786745887121558),(1162,14832050201),(1164,25301082174),(1165,8523817022),(1166,8523309097),(1167,983045),(1168,1245189),(1169,25636626487),(1170,170432825581606),(1171,72846562322410219241021593),(1172,1144036913717887150),(1173,64684541936387270565503131),(1174,1071985919098437788),(1175,990910679573176521),(1176,990909029500002451),(1177,3514649),(1178,1121517267924459716),(1179,3416421),(1180,8523817070),(1181,3416373),(1182,2302073),(1183,1720568580225597519),(1184,1720568580225490976),(1185,21542436884),(1186,1153058409979633880),(1187,8120926233),(1188,170428262178854),(1189,1121515067961434281),(1191,23690469486),(1192,139654083371063),(1193,1153061707843354831),(1194,1153061707843297487),(1195,227056533954630),(1196,8781695141208057634985),(1197,1080992568194859165),(1198,2916357),(1199,210015244574799),(1200,66527366266918),(1201,1053946778959995034),(1202,633902376736029476273035395222),(1203,127006949130407),(1204,20871897143),(1205,1121523864993988761),(1206,71939794188723605458084010),(1207,1612349146651091017),(1209,13758865594),(1210,69825901224009),(1211,8523817019),(1212,14361993221),(1213,9408956492909435535480),(1214,28791513120),(1215,210015244214327),(1216,1396163716931960857),(1217,116559507521573),(1218,7932955736241568293017),(1219,968391031161823382),(1221,67103463630901187827941534),(1222,1548453),(1223,12550823990),(1224,77380144830941916288123055),(1225,1121514518205505689),(1226,140752119775435),(1227,70126220762173494508462216),(1228,8486331036855090610326),(1229,210022828523647),(1230,169330495422489),(1231,1396247838094508054),(1232,846779546229620799),(1233,195720318197833),(1234,968391031027605652),(1235,121510733455532),(1236,14315015698961427202052),(1237,175926021677104),(1238,169328750338073),(1239,153937332346902),(1240,1085498367852232874),(1241,20670226461),(1242,20670013476),(1243,70729207950471510334210202),(1244,65289927183393321821347976),(1246,25637150847),(1247,175926021677081),(1248,23893278765),(1249,132507057496213),(1250,153933574250518),(1251,175925887369241),(1252,824256599484973119),(1253,140203706269759),(1254,1121517267924459668),(1255,195720251088973),(1256,210472777892553940955178254340),(1257,954876382378442836),(1258,1612345296145539113),(1259,170428262178838),(1260,1396163717200535577),(1261,1751948086084681732),(1262,170432825581590),(1264,1612358492768493638),(1265,981897980142665815),(1266,1396185707164540963),(1267,121510330605755),(1268,8121057316),(1269,66524480307220),(1270,140203907711196),(1271,175926021685273),(1273,140203907711164),(1274,140203907522747),(1275,66526158331940),(1276,25636626491),(1277,8120655892),(1278,13691756731),(1279,120410819035284),(1280,1153061707843092655),(1281,571990141984759833),(1282,1148554810352115913),(1283,1582161660512826952449269436645382),(1284,614088383898493834126666432648),(1285,20671078436),(1287,1121513418693992617),(1288,1058450378587521197),(1289,1121518367436087494),(1290,1121514519010992287),(1291,1153061708111864023),(1292,23623073817),(1293,1153058409979240617),(1294,1058456975657246874),(1295,169328817545236),(1296,101167352135826),(1297,16107503653),(1298,8523224525002509721750),(1299,172627486793754),(1300,128658297020599),(1301,117572721930475793989894150),(1302,27717001271),(1304,140203907670238),(1305,9187518984687434784937),(1306,46734143610921),(1307,46734143619113),(1308,3449191),(1309,7896107275837910982715),(1310,3137847),(1311,1612349146650828841),(1312,169330495225881),(1313,14094456499881630875806),(1314,139652339761278),(1315,762655697493354150510641872936),(1316,572017631990251552),(1317,9408915964910835785879),(1318,195718774595625),(1319,23891640361),(1320,8818602117611753193626),(1321,15705358514),(1322,527423211493718783650184741012),(1323,1121515617717026965),(1324,990912328102273171),(1325,1720503715952541823),(1326,7248248873),(1328,972895730300821651),(1329,963886882315681950),(1330,119860189896776),(1331,999917328065355935),(1332,1153061708514156719),(1333,119860995883048),(1334,8781690628810659405990),(1335,72544109294885952004866184),(1336,131957302050973),(1337,11585127268431583174682),(1338,8523251547150365376681),(1339,1148547113099706558),(1340,12988021080252375171104),(1341,170427993694255),(1342,69823657405488098287272086),(1343,136905372278937),(1344,1040449724778659998),(1345,1085498917339250839),(1346,8892402627796626964589),(1348,9445818463007429746864),(1349,71032583247640517277892755),(1350,28253323284),(1351,128656686538949),(1352,1409189),(1353,8560293671679284551816),(1354,8781713157803979694253),(1355,20670013481),(1356,1144027566728003710),(1357,9408825884671951364297),(1358,77076917134742696456732758),(1360,9445818463005819003055),(1361,27918327867),(1362,1144045709810909342),(1363,1080995317913796767),(1364,1153058409375260825),(1365,14631485652),(1366,206724830806106),(1367,117661971996756),(1368,1153058407294886041),(1369,2883601),(1370,17780148636624279442798721177256771588),(1371,1144016572148334655),(1372,1703910586891928834940339568640004),(1373,15121510078609214046209153087049875460),(1374,1153058408234410137),(1375,1153058408100192409),(1376,1720491618102927444),(1377,14429905047),(1378,1040449725718405303),(1379,8523364140439584522415),(1381,1022421581367271574),(1382,210560637919254),(1383,123876739791962463359845468934518691905540),(1384,25703448601),(1385,9408807860375689478291),(1386,69823149604889),(1387,995415378645057725),(1388,1153058409375523029),(1389,175925887361063),(1391,136353804124245),(1392,193520154026057),(1393,960747859315217389068165971972),(1394,990910129817288857),(1395,20670013460),(1396,7010587004609718722710),(1397,999917878961954969),(1398,999917329071923353),(1399,14499559723433250127876),(1400,1085496718383702214),(1401,139652607492181),(1402,139652608196734),(1403,15906439365),(1404,128657827389637),(1405,140203907334319),(1407,8120664105),(1408,23623016477),(1410,1531274456545697817),(1411,210473382429250725664115441668),(1412,131955221184670),(1413,1040449724912705686),(1414,1040449724912951449),(1415,139650259116158),(1416,1071985917353828522),(1417,972894630654976147),(1418,7379535382585918791752),(1420,193519348686880),(1421,9150639029325103300719),(1422,25234964487),(1424,8120508436),(1425,69824693100569),(1426,484583194241461855984767061255241351610372),(1428,10403119253),(1429,162730472685576),(1430,19864559623),(1431,8781690634857772146863),(1432,120960977551519),(1433,990912328101986453),(1434,1148538315932745874),(1435,1144036915529965726),(1436,175930383753241),(1439,15168102547),(1440,75263823616291722141278360),(1441,128106796474565),(1442,8523309081),(1443,1414234191004393498),(1444,1080980471284957246),(1445,122060556427423),(1446,120411020501140),(1447,990910129816936596),(1448,990910129817329860),(1449,23622557717),(1450,169328817528867),(1451,141304291860606),(1452,8191345281055881461912),(1453,13624737989),(1454,990910679573160136),(1455,1612349146650714147),(1456,175926021586969),(1457,9408879927317589729454),(1459,66526158225433),(1460,85772108750997),(1461,126458804109511),(1462,8486506695384983208086),(1463,8892389116999288766630),(1464,990910129817362633),(1465,9408843898518490169398),(1466,117579473290159396143366150),(1467,10000212028),(1468,1148544913002586302),(1469,990909029164195900),(1470,855786745484386458),(1471,1053963273782206618),(1474,1053968769125179513),(1475,524948842756889979924457136188),(1477,15348808079693894058046),(1478,9150553436196930125975),(1480,1724175665335251888982071854546948),(1481,66524614721561),(1483,117660227117114),(1484,77078171670982737490329720),(1485,129757137699003),(1487,1144050660902011100),(1488,102266796236921),(1489,1153058408301404313),(1490,1153058408234295449),(1491,136355549347948),(1492,9372026982013318119592),(1493,10293625490892744949764),(1494,140203907596478),(1495,1058467972921122988),(1496,131407344656581),(1498,16107880533),(1499,16107880660),(1500,1080966175351545918),(1501,24025817095),(1502,21475344413),(1503,999917328266371222),(1504,11806952137353191014462),(1508,1035930177400258623),(1509,1148548761762881719),(1510,109409527980070),(1512,210015244001311),(1513,1148547112294277310),(1515,1022404536923504788),(1517,1080980471620780184),(1518,1062978719843868847),(1520,1144030867007455301),(1521,109964384772282),(1522,837769594772381754),(1523,1144030866068275284),(1525,8634076146574323916987),(1526,94909827262544455701856282),(1530,1144046262788341919),(1532,66524614713369),(1533,105015642677396),(1534,139650460352638),(1535,1144031967324881064),(1537,14228275287),(1539,118761685737651),(1540,124259311214779),(1541,1085495616992747689),(1543,8707723493685574607012),(1545,1080992568865448047),(1549,1053944575909773375),(1551,128657088397399),(1552,529900603504439915668638515355),(1554,129757137707194),(1555,1062970471761879226),(1556,77077655076579184211435710),(1557,122608030015637),(1558,900822188578897983),(1559,1720503712999268458),(1560,1396172513293557801),(1561,1035927976698961979),(1562,990912328102264981),(1563,118761685827767),(1564,14351972229807048187922),(1565,118761685827733),(1566,1724912746170376234),(1568,1144050657008746559),(1569,12282388639),(1570,7822239225952076259382),(1571,1153061708312797359),(1573,113811936993429),(1575,8486331036855090610325),(1577,8486340043503917629498),(1578,1035927978377003071),(1579,139654084345919),(1580,62266395108709436267986985),(1581,9371765736944066945092),(1583,1720507014756221055),(1585,15168135315),(1586,139654084378792),(1587,129757137559725),(1591,7896161339930066534546),(1593,1153061708514123951),(1594,954876382378442839),(1597,1117005968963780728),(1602,12282175639),(1604,169330495225885),(1605,71032472495102539003814066),(1609,4746633558828223189341617905713308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108305 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12344ff80af07ed 0x17b426d807516b6 0x29c040849d0be2 0x117439840c782b6) (w 0x2040538075018e 0x136c2f685f1093a 0x2d6c4ff407582b6 0x166c09d814108f2)) (q (w 0x123403a85d70bb6 0x162c053886b02b6 0x12342a58c6680eb 0x56c03a81b70103) (w 0x12345a58088818f 0x11e203ac0c700ea 0x22619c83bf025e 0x2241d28a5900cd))) (q (q (w 0x76a063c4a100ea 0x2ddc4ff412f89fa 0x177416789fd0672 0x128458480c700ea) (w 0xec1c540c78946 0x5044ad415b8a12 0x76e03a842d0c6a 0x128c0ed83d916fd)) (q (w 0xefc61241db818e 0x12842168c35074a 0x6644c087d486d3 0x17c457f824f03c6) (w 0xb3c10d821f042a 0x14ec40885dd0bae 0x24dc444884d0986 0x16cc150870d0e16)))) (q (q (q (w 0xa3449582a283c7 0x12c05381e3061e 0xe041c18057093a 0x2dfc21480990236) (w 0xda41958339091e 0x31c03a81db1262 0xec41d584b28097 0x12840258b08818f)) (q (w 0x1542025c48d0946 0x175c2ed80890446 0x1d402585ed091a 0x18d2025c0a710d6) (w 0x229c23a811d17d6 0x226246804b00ea 0x2d6208dc30b03e9 0x1d402581db8572))) (q (q (w 0x87e1f086be83c7 0x17720f1c48d03c5 0x1974261853b168e 0x16d4411870d126e) (w 0x4241958c2905ca 0x12c246808908ea 0x272c220422383c6 0x4245d887e905a2)) (q (w 0x123423a847300e6 0x78c247804b00ea 0x29c0448223104a 0x1ce26d824a8097) (w 0x2274044c0930641 0x24cc118822883c7 0x7da111c5b10e2a 0xb8c2f88009035a))))) (q (q (q (q (w 0x17742eb81410e7e 0x2242d685290a4a 0x213c00687e88113 0x22411188251026) (w 0x1e5c399809d02b6 0x114c0398c3503c6 0x29c246841913fe 0x128424e804b00ea)) (q (w 0xc3c574400d8946 0x340ed80748113 0x15dc39d400d891a 0xa41af415b897a) (w 0x114c131859b0036 0x12c0ad84a1093a 0x228c447415b80ea 0x19c384879b0ec2))) (q (q (w 0x76e2d8870b1112 0x1b620f1c5211715 0xb945c941db83b6 0x1aac190829305a2) (w 0xb634d802d0db2 0x1cc0ad877b03b6 0x12c00684a30942 0x49a039c0a7093a)) (q (w 0x78a040c0570102 0x1114072802d1396 0x95c2ee853b0a46 0x14408e82630276) (w 0xcac02580a70102 0x11d400680750672 0xb6039848d08e6 0x6443f689d90fa9)))) (q (q (q (w 0x24ec444826f0efe 0x1ce2d8870d0e16 0x13a2016c0650059 0x24c5a683710702) (w 0x20603a84bd113a 0x26340dc807318a5 0x22d429d85dd059e 0x204c17386a080e7)) (q (w 0x396412884f0fd2 0x1f9a039c2a100e6 0x16c438b861d138e 0x93c2ee8251059e) (w 0x6b423c852f0a4a 0x2cfc18782671842 0x15fc24e848d1262 0xb425084a30012))) (q (q (w 0x131a093c0750096 0x16c438689371446 0x21ac006832b024e 0x2745a64127814e) (w 0xb3c039838304e2 0x14ec49d85dd0036 0xcac2d988b50e1a 0x20409380e5091a)) (q (w 0x1d4053848d1262 0x15fc387849d001a 0x128401684a30012 0xdb403940818096) (w 0x2d342bf84450706 0x2640488a8b113a 0x2d2c3ae89310ea2 0x12c053848d08ea)))))) (q (q (q (q (q (w 0xb403a800d0656 0x964407400d8102 0x362c5800c805b 0x772025c4f50381) (w 0x11ea039c1af0072 0x4846494075843e 0x26601c852c8103 0x29e006849d176d)) (q (w 0x802072c9a31065 0x345db4121842e 0x56e27e8768824f 0x1fca0d6c4f70a8d) (w 0x76e4218819119e 0x78e40b87ad13ed 0x100c51d41f7904a 0x340ed81f7093a))) (q (q (w 0x29c25081ad0d5e 0x17c42d041ad893a 0x65c548824f0442 0x4842d141f78aea) (w 0xa841bb830f005a 0x7dc03981dd025e 0x15d412c81af02b6 0x1ce5cb81da805b)) (q (w 0x100c42788cf0fe9 0x1abc01681db00e6 0x127400681ad0096 0x1abc053402d814e) (w 0xf1411f8afa8097 0x7042ba84a10c02 0x282039c0a7005a 0x1d8c136867702e6)))) (q (q (q (w 0x187449b8a970722 0x24ec13889b50e2e 0x206416885b50e1a 0x4863a58785107e) (w 0x34025821d0806 0x1a4a0adc02d093a 0x194c20789db03da 0x9ec12c83fe835b)) (q (w 0x22243e08039136a 0x1c2c44687df1276 0x16d41738b670e1a 0x1804623880905a2) (w 0x20e440d88490aea 0x12c10e815b001a 0x3401681c100e6 0x2642016c0a7093a))) (q (q (w 0x251427783c506ea 0x180c2798249047e 0x15d401681d307a2 0xb6250800d014e) (w 0x1a7a025c00d1081 0xb4053857f0c02 0x1ce0118a06805b 0x274c24e84030e11)) (q (w 0xb400684a10946 0xc7410282a8805b 0x18042fd40a785a6 0xb418588410aea) (w 0x170c090415b801a 0x210c420802d001a 0x22da090c15b001a 0x100c090415b8aea))))) (q (q (q (q (w 0x11bc0ad885e8243 0x56c42641af805a 0x1ff20e0c02d0242 0x3e407d8a3f0422) (w 0x23e407188110a0e 0x13441a088e30876 0x1c3c30d846f00d6 0x1c642a9806f005a)) (q (w 0x1c4c45681c10616 0x6bc016815b0b6a 0x76e06c85ee835f 0x16d438a8933109a) (w 0x99426a82930176 0x340ad81af1796 0xb4090806b00de 0x48442641af8616))) (q (q (w 0x82c16a8ab48243 0x18744e782ad0566 0x1c3438b89370cba 0x219441989f70b6a) (w 0x1f243cc875f1046 0x238c08483551082 0x1f2c17282b70d7e 0x6bc037802d001a)) (q (w 0x9545b041f78242 0x42422680a70fce 0x10f433b86bf06b6 0x69405d867111c6) (w 0x222430e86a304fa 0x1c3438587170cba 0x20442bc85b1111a 0x1e643af885f1046)))) (q (q (q (w 0x7dc113800d1082 0xb403781af0242 0x238c05d81da814f 0x154c00684d10682) (w 0x1c4c456885f06da 0x29c2d887151266 0x29e016812103ee 0x1c3432e8a271045)) (q (w 0x124c23a85b10212 0x12f41728245125a 0x29c2bf81af0f96 0x2822090c02d02b6) (w 0x10f41ad844d06f6 0x222413e80bb11c6 0x16e4446870b0fe6 0x34027883d100e))) (q (q (w 0xd6c2268bb8809f 0x9f405d88e3087a 0x20442d8870b1112 0xb94124823f009e) (w 0xdb409081c10e32 0xb40ad80a70afe 0x21aa027c1af00de 0x13e027802d02b6)) (q (w 0x1dba053c12d0fd1 0x3402781d30b06 0xccc41a404f805a 0xb451881268243) (w 0x56e2018788824f 0x345d688b90d95 0x9540d68676835f 0x1b0434a89ab034e))))))) (q (q (q (q (q (q (w 0xb9c13d8c3105a2 0x222430e81af1032 0x1c2c38b893b0cba 0x210440385b50e1a) (w 0x11843a58785107a 0x49c201802d001a 0x240c45c8708835b 0x273c4e841af8c02)) (q (w 0xb9c4a48695034a 0x18744d981af1036 0x1c5c49b893b1112 0x21242da870d0e16) (w 0x1e2441c8809109a 0x340d6874f0f72 0x6b6093804f005a 0x6b4425800d183d))) (q (q (w 0x18044818b98835b 0x6b410e81af90d6 0x49c027802d001a 0x22e418889d2824f) (w 0x13c2018841175a 0x6b6093800d005a 0x21345d688b91539 0x49c027802d035a)) (q (w 0xb5c08a82b0824f 0x18444d4865703ce 0x7e429a41ad912a 0xe8443f8baf0b9e) (w 0x12a0e0c57d0bea 0x100c01681270b86 0x76e0278b088097 0xb409385c31099)))) (q (q (q (w 0x26fc3ee404b8096 0x79e2e1886a824f 0x7de025802d06b1 0x7e416f890f0b1d) (w 0x242c74201975e 0x208c2bc8a26840b 0x4242da870d0cba 0xb45d681f70d7e)) (q (w 0x238c3e7802e83ef 0x16140fb8a4b09ce 0x12c1028719175a 0x238a0fbc02d009e) (w 0x82e0b0815d00ea 0x12c027820503ee 0x1ecc41141f7805a 0x1c5c49d865d0c3a))) (q (q (w 0x174c2e785b50e1a 0x285c17287bb0baa 0x8042e1820514ee 0xb4027804b03ee) (w 0x876268883c8423 0x207a10fc21106b5 0x30cc5e0422191ca 0x88611088e50447)) (q (w 0x882114c0d7177d 0x8a42d987170c3a 0x8041028341043e 0x12c38c8553009e) (w 0x87e10881f7005a 0x1f12093c373024d 0x18743c9812713ae 0x1c5438b88891266))))) (q (q (q (q (w 0x2ec06b85b30e16 0x804102821f11fe 0xb4006804b009e 0xd6c47140d783ee) (w 0x84410280d701c2 0x49e016804f0096 0x6640dd84d9148d 0x310c14682930546)) (q (w 0x87409383610452 0x1c5449d88ad1266 0xd042d8870d0e26 0x3406b80e111c6) (w 0xb4108804f040a 0x35e02587190aa6 0x8a400685c317b5 0x80410888e306b6))) (q (q (w 0x81406b816103ee 0x35e025802d009e 0xd5c47180d300d1 0x49e13e880681c3) (w 0x24cc093827d0f89 0x16cc38587151112 0x2de4172800d01c2 0x35c1ab88e30176)) (q (w 0x2b4c59a40e18096 0x12c027835701c2 0x29bc3fe40e181ae 0x28fc0cc80f901f6) (w 0x217c26988e30876 0x13c38c855307d2 0x16c438988ad0a0e 0x12c01688b901c2)))) (q (q (q (w 0xccc23b40f981ae 0x6943af88330406 0x135c5dd847d0baa 0x219442f847300f2) (w 0xb445c834107c2 0x1824471407985ca 0x210407c82e500f2 0x23bc45688890c3a)) (q (w 0x1c4c3858717126e 0x3440885b10e1a 0x35c02588b901c2 0x113454d4079805a) (w 0x1e606b804b00f2 0x3e6006845f030d 0x3e41a8841b11f1 0x1b4025802d00f2))) (q (q (w 0x1c6203cc0e101ae 0x13c03c88f10626 0x35c025802d00da 0xfa437e88e280f3) (w 0x12c45c800d1796 0x3e6016807901ae 0x2d2207dc7730f4d 0x3ec1f088e301b2)) (q (w 0x3e4478871905ca 0x22e403680e100f2 0x3406b804b005a 0x1974159882280f3) (w 0x14d40f285b10e1a 0x70408485cf05ca 0x1ba4488888117a6 0x22e403c857d0742)))))) (q (q (q (q (q (w 0x1e606b804b005a 0x35e47888bb0e31 0xd5c121839b1315 0xf8407d40e180da) (w 0x3ee09186be81f3 0x1e4027802d035d 0x61e2738154824f 0x31ec1058bad10d5)) (q (w 0x1e4016804b009e 0x35c03680f8835f 0x36405340e181c2 0xb9406b80e111c6) (w 0xb40d788f10e32 0x209400688430096 0xb40f38079024e 0x28c40ed404b80f2))) (q (q (w 0x74c01685ff12a6 0x17ca03cc00d0096 0x15dc4a982bb009e 0xc4400681d30ede) (w 0x12c2ff85f900f2 0x7b4155400d805a 0x19bc35b81a0805b 0x13e18485f88097)) (q (w 0x204203cc99d0fb1 0x48442140a7910a 0x53c0a6827c81af 0x3e632780ea81c3) (w 0x2112093c0b911b9 0xa6c093414d880a 0x2132093c29715ea 0x68642b814f8816)))) (q (q (q (w 0x12c20d7c3cb0931 0x2a120e0c4ab001a 0x76e26984c50aa6 0xfa0f3c1630381) (w 0x120c0b741f786fa 0xd0c1a3887882df 0x81613483208403 0x29b2105c4551625)) (q (w 0x12bc54983eb039a 0x1a2c04780dd169a 0x230a0e6c88311b2 0x50c047821196da) (w 0x181456c408f8856 0x125419d421d8a02 0x886372821f8852 0x1b40b1835b1425))) (q (q (w 0x8c622382210453 0xa5c11fc08f0422 0x2b642e486b909f6 0x842121c447067a) (w 0x12345994211888e 0x14c19d4249969a 0x8c410f80df016a 0x111c28284fb0422)) (q (w 0x13ec2828447011e 0x315413e880c843f 0x1c943478a3909a2 0x82c1a242318bc2) (w 0x93e02a8b430497 0x1cba12bcc57133d 0x111c127843f01a6 0x2734057872e849f))))) (q (q (q (q (w 0x93e223824f0dda 0x87a131c0d90421 0x111c11f421f849e 0x1f5c59c8802847f) (w 0x1a3c30e89dd049f 0x21b43c387250e56 0x1bc2e983170e3e 0x1b9407184af0852)) (q (w 0x2ec2ff844702c6 0x2a542a9823081c7 0x173c2d6886d097e 0x11c06e80970012) (w 0xd043e180bb0bfe 0x1f4c02b83451426 0x8fc19c80e31426 0x125c2bd89cc812f))) (q (q (w 0xa5c121821d012e 0x87c2c684470b96 0x2d040b186e4812f 0x163404b8b4d091a) (w 0x111c10f85cb052e 0x322c12e8316812f 0x2b9a06ecc0713fa 0x1e1c071c7250d06)) (q (w 0x9b643682319046 0x2745948af901ba 0x111c5a68249093e 0x37611f83390bfe) (w 0x10a45eb85cf0a61 0x27f410282c68543 0xa8404e826d040b 0x285419c87d3088e)))) (q (q (q (w 0x12bc035858902be 0xd442ff88c301ba 0x88a136c23f11a6 0x28e430e882309a2) (w 0x1e2c60987250e56 0x57c136820510da 0xd4406e84af142a 0x25c46988c30682)) (q (w 0x90c2ff821d0672 0x111c2e58297047e 0x1b1a04bc21f0b1a 0x5cc06ec2d11286) (w 0x8c43f58815104e 0x1f4c25f8a1d0447 0x2ca40498c3b0b5a 0x50c24a86ed013a))) (q (q (w 0x25c49a842b0832 0x163412185ff043a 0x111c10f85cb052e 0x8a611486e4812f) (w 0x8c619d80551521 0x10fc21d81630441 0x97c4b381dc8443 0x11c04984af00d6)) (q (w 0xcec0298055016a 0x924118822106ae 0x87449a89cd16b6 0xa5c04b81cd007a) (w 0x90c2ff84470b96 0x50a023c21f0b1a 0x16b419d842b0126 0x19ac1114093888e)))))))) (q (q (q (q (q (q (q (w 0x30ec4618357095e 0xcec215809d0af6 0x12342e980930b56 0x25c0e68047092a) (w 0x87c2e5858d052e 0x111c10e82430bfe 0x248c1798acc808f 0x25e50c87de8127)) (q (w 0x2f9205ac2f31015 0x2aaa0a1cab70c76 0x87652281cd801a 0x206210fc9231011) (w 0x201c3ee88451406 0x1c94347805e8443 0x7ac155405f9246 0x9c404e8bfa8447))) (q (q (w 0x6ba118c93b05a2 0x2e453241af94e2 0x8fe41b8415162a 0x273209cc4550271) (w 0x24b2121c42b078e 0x782124c05103f2 0x7860048a2104ca 0x180c55f8abd18dd)) (q (w 0x97e004829903c2 0x34136c4050f7d 0x1dac46685a48543 0x2413687068553) (w 0x1c2415481d304db 0x78414b825f18ea 0x78600487070542 0x1794479897d0e51)))) (q (q (q (w 0xc8414982e5062a 0x1dac22d8a990c0a 0x1e6c0b9800903c2 0x344f1425f84be) (w 0xd14384825f0553 0x16420f0c00903c2 0x1014383425f8896 0x28d434d42b18012)) (q (w 0xac434c800d0172 0xac600487070f52 0xa6c3cd81d70bd5 0x1d842a985c705a2) (w 0x2e454c84ef0d36 0xbc22d800d03a6 0x9b4004870703c2 0x31620ebc6050562))) (q (q (w 0x1ea4383833303c2 0x75c27980830a02 0x102c38441d78012 0x1efc00481d7068a) (w 0x22bc13d426d801a 0x1ae43d481a313aa 0x223c1368a9905e6 0x2514041834903c2)) (q (w 0x75c22a872f0e12 0x223a041c6050012 0x9b454c81e100be 0xd1438480830f36) (w 0x1e6a041c00903ae 0xfbc179813903aa 0x1144502838f1532 0xf7c27f81e1111e))))) (q (q (q (q (w 0x2401780290106 0x7560048c030273 0x24017802904bd 0x75e04183df09fe) (w 0x4e40eb81d50e11 0x181447987768273 0x1ca431384b308fa 0x4e40f0888f1246)) (q (w 0x281454c838f07de 0x13fc014802f08a2 0x24531808307be 0x20c1a281d68107) (w 0x20e004800b0012 0x4e604185b118f5 0x1c120eac59b0bb9 0x248c2f2898f1392))) (q (q (w 0x243b5845b1486 0x4e438588e70bbe 0x1a6c4c782928273 0x2a620ebc2e505da) (w 0x2e1a0f0c1390552 0xa4c14a82d10642 0x2434d87610522 0xb9463d876b08b6)) (q (w 0xa8454c425f8106 0x1e8c584426d8272 0x261c3cd894708fa 0x1dac12f826d0e0e) (w 0x20c63d8009005e 0x4e454c81e10e12 0x27bc0c58ace83c3 0x9c413782ad0826)))) (q (q (q (w 0x24ec32e84110c3a 0x1a6c2da870d0e2e 0x1efc11d801f0f46 0x199c16781e1001a) (w 0x1c1c300808318f6 0x4e454c800904da 0x1c244d2879a8477 0x187404e840b13de)) (q (w 0x16d460587171166 0x1bb424a821b03ba 0x199c167898d0476 0x1efc014845b0c02) (w 0x20c63d81e1001a 0x9b438381391532 0x2e004800b0012 0x2c2423e810101fd))) (q (q (w 0x7c4a38ae102de 0x1c5431389370cf6 0x1e6c1ef84110826 0x1c1c01788d3130e) (w 0x1c342058709080a 0x2c3d480090b6e 0x343df808318f6 0x221454c400b8ed6)) (q (w 0x7e0418c7b0016 0x31ec005891b1531 0x7c38281d70106 0x1dac22d800b1532) (w 0x2a4c1c640098012 0x111c1aa84f90d16 0xa624680b88017 0xc5a07fc1730fcd)))))) (q (q (q (q (q (w 0x2a5c3fb410180de 0x9bc2aa89828273 0xc4400441d785a2 0x178411b85e483c3) (w 0x9413f87788477 0x129400f425f8046 0x5da00fcb73094e 0x2bac06c89b902b2)) (q (w 0x4cc55c40398072 0x62c001801904de 0x9b6473897e82ef 0x2dba13fc4bd0e99) (w 0x15bc0044291897a 0x13dc14842a18ae2 0x9a433542a98362 0x63c24982fb08ea))) (q (q (w 0x14c02881170fa6 0x23f44a44053805e 0x21bc02b8249104e 0x14c0cc82a9102a) (w 0x13a40df83e50012 0x159429985310522 0x14e27b8543097a 0x14c02a8c63031d)) (q (w 0x14cc14884e9005e 0x13dc2b284bd0a86 0x63c3d287d280a7 0xee402b829109d2) (w 0x167c25e85330a62 0x13dc02985a104b6 0x22029c5430aca 0x19e032806900ce)))) (q (q (q (w 0x117a034c16514cd 0x45e221843d06aa 0xbc278806900fd 0x2004618882680d3) (w 0x19a03fc863102a 0x2c4033418f914e 0x6fe25380088163 0x9264aa85f91402)) (q (w 0xa46186830b0011 0x215a124c9550492 0xade42082b1880a 0xaec15842b98576) (w 0xb4e202880a8563 0x102434a8bab0195 0x12d40b9816d04fa 0x248458086611566))) (q (q (w 0x1a0c34786270c3a 0x248c39287290e56 0xb4c11f8af305e6 0x2e9420084310eb2) (w 0x2b44491423f8502 0x8fc40387dd108a 0x8fe3ac8ba50502 0x11f415c82d39556)) (q (w 0x62430942d78576 0x62632b86590c22 0xbee16b86051081 0xbec16b86050561) (w 0xbee17286f085af 0x49c20a85370439 0x2d5c2e24127882a 0x49c422850508a2))))) (q (q (q (q (w 0x181424a88f2824f 0xc1414f431193fa 0x293c36188a0853f 0x40603681008627) (w 0xc562b4856b0011 0x4bc1bb86810b45 0xd4c0048259030a 0x4be0d884f709de)) (q (w 0xf41bc8a9103bd 0x37c068812f07b6 0x584541802b09de 0x6c427b8a75144a) (w 0x168c1ab83fc825f 0x1a040e880550b9a 0x7720c2c4f71522 0xa8427781850f8e))) (q (q (w 0xf417281b109ee 0x21bc2db87170c3a 0x4bc14a87eb052e 0x8c44134185961e) (w 0x16dc3868185060e 0x2c3c097829710de 0x21443458844830b 0x1afc42d840b080a)) (q (w 0x209a0e8c15d02ca 0x744004830517f2 0xaa40d8818506a6 0xa5c43782950fd6) (w 0x6161728b0f025e 0x216c03a83e70961 0x214454184ef0816 0xac06f80db012a)))) (q (q (q (w 0x6c458781850526 0x19a015c4f70552 0x13ec2c6407584d2 0x37e1f581c081b7) (w 0x6162eb8ad70bb1 0x1ba436486eb0011 0x90416b82e283a3 0x51402a84950786)) (q (w 0x224c04040558c0a 0x2bc4150857100ca 0xdd40c2800d02d6 0x2a24325845114ae) (w 0x27f410d85a90b42 0x5142e2805500ae 0x19630285d70bb2 0x1a3c30e827b049d))) (q (q (w 0x49c2f587250e56 0x3459f81b50286 0xa1413540818332 0x15c427680810b5a) (w 0xdd40c2800d02d6 0x154c325845708a2 0x27f410d85a90b42 0x171c2e2805500ae)) (q (w 0x18142eb85d9028a 0x185c3f6405580ca 0x20617e80d480cb 0x165a0b5c4051031) (w 0x1314377868903ae 0x2c8c3f941b58322 0x6d40ebc7ef0faa 0x26dc16341b58f5e))))))) (q (q (q (q (q (q (w 0x2aaa0dac1b504ca 0x14ec55481b50896 0x188c09e85d5006e 0x18142e2854f0dda) (w 0x2aaa09ec0550a86 0x175409e8651089e 0x18142e2854f0dda 0x1bb40e6413d80aa)) (q (w 0x4f402a854f0502 0x17dc0b285f4827b 0x177c140821c836b 0x1814169813c839b) (w 0x153c37685d508fa 0x1e440c413d80aa 0x77657b842c80f3 0x176c4e181cd140a))) (q (q (w 0x736302813d00aa 0xe920efcc451005 0x11e4118c47507c6 0x26e04d80668483) (w 0x2bd2127c1430e6d 0x62408a42598bca 0x12140a884070f7a 0x1e4539822108fe)) (q (w 0x1c9439186830cba 0x8c0a18af503be 0x9f448f8259011a 0x4ac2d7823f049e) (w 0x2bd40ef8aab059e 0x150c2a6813b0482 0x286c53f81cd0286 0x23cc02a86230bb6)))) (q (q (q (w 0x77203cc605027a 0x176c4e18079067a 0x1e63028055027a 0x2362ed82cf14b9) (w 0x1fdc08ac40b0fe9 0x111c29d836b011a 0x181409e80550b8a 0xbb440e408d80f2)) (q (w 0x5ae176816a8257 0x150c0b582410255 0x176c09d88f30a9a 0x181402a8623027a) (w 0x904555412b811a 0x234311813b0a9a 0x4f42ed80550a86 0x2c54414416b8c0a))) (q (q (w 0x27bc2aa87d88313 0x130c37786890c3a 0x8e440c41cd8666 0x113c0c481d7039a) (w 0x23cc29d812b02d6 0x15409e85db059e 0x23430285c500f2 0x116414087ae80ab)) (q (w 0x4ac227821c8257 0x18142e2807900aa 0x101441e4055811a 0x8720b5c8530257) (w 0x171402a844b011a 0x177c5ff41898c0a 0x23402a844b0312 0x4f447980790b8a))))) (q (q (q (q (w 0x196c31540558c0a 0x1fb448e881480f3 0x18141888666811b 0x18141b581d2827b) (w 0x2aac0c4c05509e6 0x102c09c881c839b 0x1fda0ebc6f31276 0x75c1a489d50816)) (q (w 0x14040c481cd027a 0x102c40541d780aa 0x214a0ebc18903ae 0x13cc0c481d70816) (w 0x155c42441d780aa 0x75c40d88090fea 0x4f402a84f30a02 0x102c41641cd839a))) (q (q (w 0x15427f81cd1056 0x282c2ec41cd8312 0xc4c346853b1276 0x6440d182f3124a) (w 0x1fc4402882f106e 0x2cac1b284c683af 0x24dc0d189d50322 0x1a4445686690d1a)) (q (w 0x774491880083bb 0x1c9414080550a02 0x185452741df8d1e 0x75c0ef87ed00ca) (w 0x13cc27f81cd0502 0x24dc30280550a02 0x1fca032c68d1276 0x1143f78405027a)))) (q (q (q (w 0x62402a85010fee 0x75e14082f31142 0x1fc09e8be118b5 0x73414084ff03ae) (w 0x1fe02a850109e6 0x202c09e84051135 0x75e02a85010312 0x20540eb808d1005)) (q (w 0x19402a850100fe 0x4aa032c1cd0502 0x13cc0c48853027a 0x247440f407f80aa) (w 0x1943fc886300fe 0x140427981cd0502 0x304197406580aa 0x24cc0778b2b0632))) (q (q (w 0x1a1434386690d6a 0x214c54b803102e6 0x1d4c3f087bd103a 0x1034207882d0fee) (w 0x29403c407f8816 0x3c4198819d04a6 0x24cc2638b2b0092 0x1a1434388a50cd2)) (q (w 0xc40c88a9702e6 0x1fd4424881b0fbe 0x211c3dc87891056 0x13cc280807f0e9e) (w 0x4f40c4805509fe 0x1263028065157e 0x23c09e8be30ccd 0x15427984ff157e)))))) (q (q (q (q (q (w 0x19402484470c0a 0x1f7420287e08093 0x20b4202882880cb 0xcc4052820680f3) (w 0x131c07888e90752 0x193c34188e7149e 0x12d436f86db0dc2 0x5cc5f388f308fa)) (q (w 0x1ed43a581910062 0x13fc03c828115ea 0x2af403284f302d6 0x12453586051556) (w 0x1fe02a85010312 0x1fc46288ed1481 0x1e42808a6b0322 0x2af4032805509fe))) (q (q (w 0x62402486051556 0x201c4b4889a80cb 0x2aac140850115ea 0x13cc0c4804902d6) (w 0x249203fc06500aa 0x101440581a303ba 0x1e40b5806500fe 0x2aac1408af514d6)) (q (w 0x13fc27985010092 0x612024c18900aa 0x92202ac5d912e6 0x17fc09340658bfe) (w 0x6bc02a40798802 0x15fc004405587f2 0x12943db407f8afa 0x23e2ff8a16811b)))) (q (q (q (w 0xb3417080950251 0x16144b28247033e 0x13c2fb83eb154e 0x2204ac2650612) (w 0x138c3a440c1861a 0x1c2ed845513fa 0xa600680290576 0x12b425887bb03fd)) (q (w 0x49413488a70f3e 0x1c72093c48d001a 0x2bc0334129891a 0x4ae22a8b4d015f) (w 0x4a4223812700cd 0x2bdc61341278256 0x49c2478b4d08a2 0x25cc1184129891a))) (q (q (w 0x27fc2468c351652 0x4a420c8455024e 0x115459482308257 0x4ac2ee83bf0832) (w 0x49c09489ff186a 0x2e46324127891a 0xa5c25d4129801a 0x1240938bb68257)) (q (w 0x4f406d8128827b 0x2042094c12703a6 0x4a209ec86d0126 0x2e443e41298092) (w 0x4a40068049024e 0x265c10c8a908173 0x14dc01e81278512 0x12ea094c4fb052e))))) (q (q (q (q (w 0x49a0b5c4550536 0x13ba093c4fb052e 0x5c425c41858542 0x67602f884c8313) (w 0x67e42082b110f9 0x1bea0d7c32b098d 0x99c03441cd82ca 0x2bac0b283871182)) (q (w 0x1a6227887506ae 0xe1a0ebc389005d 0x75c0b280690b56 0x113c575887506ae) (w 0x2ec09e40698532 0xd2a0ebc43f027b 0xa6c227886d1812 0x57c0b281fe83bb))) (q (q (w 0x2e41a584af00d6 0x34c21e843f06ae 0x7742d584bd00ce 0x34e436844f0536) (w 0x77603384dd14c1 0x774631802f03ad 0x1a406d85cb0696 0xbe069844f10da)) (q (w 0x23aa069c7fb1615 0x21020ebc02f089e 0x167451b832b0496 0x19441182d10322) (w 0x1ff4069802f1066 0x215a017c1d709f6 0x213400681d78816 0x2ed20efc02f03bb)))) (q (q (q (w 0x28b433f4219805e 0x8c60c8826f0443 0x12345a680b303a9 0x75c11cc4550172) (w 0x21b44268231059e 0x77c420816b0ffa 0x2cc0ba402f805e 0xa34082810302ae)) (q (w 0x1c8401f8c850207 0xbc408829904ca 0x210422a816b0696 0xbe0ef886d0432) (w 0x9c4411826d0cfd 0x27419c82cf13fa 0x215c5a684190472 0x115c2ff886d0816))) (q (q (w 0x125c3b241059022 0x1bb42eb41578bb6 0x55e0ab82df0b32 0x115c082800703ad) (w 0x19c0688998800f 0x17fc436834b04ca 0x1c14c8abf1296 0x10c45db8457005e)) (q (w 0x135c1a08986800f 0x182c4d286f301e6 0xcac42b84051082 0x68c0c881c50052) (w 0x2ac42e4881103e2 0x1ff422b802f10be 0xa6003884d1326 0x21d408181f712d5))))))))) (q (q (q (q (q (q (q (q (w 0x34606c829904ca 0x315c4588a3d1141 0x3ce436885f1022 0xb940c8804d00b5) (w 0x994068828d1082 0x115c07980d90532 0x1c42689930ffa 0xa42ff886d005e)) (q (w 0xa42ff886d0696 0x1e003884d1326 0x6a014c4550b95 0x102c42b82390ba2) (w 0x115414c85cb157e 0xbc0038263109a 0x6c10580668037 0x3462ff80f28037))) (q (q (w 0x53c2ef813d0421 0x3ce00d8007005e 0x1e003802f0a15 0x21b400385ff1745) (w 0x1ff2003c45501e6 0x21342c68ad901a2 0x1c00d802f0816 0x215c1268b4c800f)) (q (w 0x2102003c455000e 0x74c15b401b880a 0x1f9c003c02f000e 0x3464fc8822805f) (w 0x19a042c08500cd 0x24403340f384ce 0x40e09280668123 0x19a082c11f00cd)))) (q (q (q (w 0x99414f40678232 0x47e2b2827e8233 0x252092c10512c5 0x1244364095801a) (w 0x5d622381c0827b 0x183431b82f90445 0x12441141a38c22 0x77e0518272838b)) (q (w 0xe614a844d0071 0x17820fbcbd10969 0x2502105c4390602 0x3cc149421982e6) (w 0x1360c5804c8447 0x131a118c63d0525 0x2a401942398f5a 0xed41d7841d06de))) (q (q (w 0x62c33886211352 0x23244d181910326 0xebc03040338666 0x712030c4b3096a) (w 0x1584597423f808a 0x6c427742418366 0x12940df424789ee 0x926482868c837f)) (q (w 0x8d626b823509a1 0x17e2125c3c70675 0x12f437140c18182 0x93e19d842a849b) (w 0xc2c0df42598dca 0x12ca131c5f50bee 0x1782133c48107e2 0x11c2134c61f1456))))) (q (q (q (q (w 0x11e43cf80090f76 0x1b8c0c781030232 0x17fc05c8054831f 0x9b605c81a084d7) (w 0x1dbc2ff8c47037e 0x172213fc86d0aa6 0xcfc14e884102ea 0x13ec13f81b5000e)) (q (w 0x9b42ff84a509f2 0x5d62a9886d0ede 0x5d4285804704d5 0x154c43685ff04c6) (w 0x112c14e85c882eb 0x17fc13f81750a0a 0x5d6136800710da 0x94c134816f15c5))) (q (q (w 0x199436e87230392 0xc422381910c16 0x1f2401787fd109a 0x20cc27d87990ebe) (w 0x21042058c1309f2 0x5d405c8857080a 0x5d626e8c088063 0xada018c03110c9)) (q (w 0x111c0d041b58172 0x75a0e4c0b9036a 0x1f441941d78172 0x75c426800b139a) (w 0x6d423e802f02e6 0x1c01d87250c9e 0x304c0e4812b0ffa 0x2744e6814e8017)))) (q (q (q (w 0x271c352868304ee 0x28cc3fe8253031a 0x17944d482e505b6 0x120c240800b04d2) (w 0x1f243af879908fa 0x6d45a2882310ca 0xbc05c88571826 0x494118843e8017)) (q (w 0x68413284471586 0x304c0da8b451046 0x2c17d802f0172 0xa72005c02f02e6) (w 0x1c01dc909008e 0x215c00d80310016 0x2c408819d0172 0x2b645a4400b805e))) (q (q (w 0xb942ff800704c6 0x154c00681a10916 0x2e018800b10da 0x111c4e6824b0855) (w 0x1f61f3876e8063 0x122a014c2990051 0x22095c76f039a 0x6361628307060a)) (q (w 0x9620cec0af0851 0x111c509843f02c6 0x72603a85ac836b 0x7e416580910855) (w 0x73637682df04ca 0x10aa0ebc48d0bb9 0x50404d4231815e 0x94e3ca85d68497)))))) (q (q (q (q (q (w 0xd619b86b10069 0x10a212cc0750595 0x1ec0d5426381da 0x24f4077407780ee) (w 0x1f3402487c880f7 0x6fc34e407780ee 0x13a403e812a81df 0x1f627d84bd0aee)) (q (w 0x4ae42b804910b1 0x6ae01180270865 0x1e74012802712c1 0x9ae0248798804b) (w 0x5cc03d4025804a 0x6fa011c0210046 0x222c12f407b98e6 0x9c0c0425f8b6e))) (q (q (w 0x19a459640218042 0x9ac3ce85b30e26 0x6061358b1c804f 0x56c06980210f01) (w 0x943c887130d6a 0x1dc2010c1810f0a 0x1e74010815b8046 0x1b340d5402184d6)) (q (w 0x3643c485b10e16 0x1e740ad826b0f3a 0x8c3ce418184d6 0x27e43be402384d6) (w 0x1dc414a8a2504ca 0x16cc38588e70046 0x1e7401287910302 0x9c3ba402384d6)))) (q (q (q (w 0x242c07740238046 0x1e44010844915da 0x9ac3ce815b004a 0x1e32010c0230f42) (w 0x8c3d0800d0816 0x1e7412f80210f12 0x124408402184d6 0x9603b89a88047)) (q (w 0x18aa013c0770c51 0x1dc317415b80ee 0x6ae03b86128303 0x176010807700b9) (w 0x97e01080770c59 0x9ae03b80210c65 0x9de01080770c6d 0x9fe010807710ed))) (q (q (w 0x1842140c0211129 0x8430642858042 0x1601080048513 0xa5e03b80211649) (w 0xa660108077160d 0xa6e03b80210995 0x19c214fc07715dd 0x845ba42a18042)) (q (w 0x8446342b180ee 0x8432d42b780ee 0x1dc010810a85a7 0x8403b8a2a8217) (w 0x8403b8aba85af 0x1dc010860e85f3 0x10e010804285f7 0x83e0108077041d))))) (q (q (q (q (w 0x8ba062c0210189 0x81a117c0770042 0x841a7420780ee 0xc4601089da8603) (w 0x1d8a039c07700e5 0x840d643138042 0x1dc5c841ad80ee 0x1dc10043178042)) (q (w 0x1dc0bb42018042 0x8403b81a282ef 0x8403b82688347 0x8403b806084d3) (w 0x8403b803280c3 0xce13580248043 0x9203bc2810049 0xa060b8816d1872))) (q (q (w 0x11a4169848302b5 0xc8608184788633 0x2df41cf824b00ad 0x492125c123058e) (w 0x3ee03680fb02ca 0x58c236824b1661 0x3ee07d807502ca 0x48c07d848d08e9)) (q (w 0x2418381fe81f7 0x2c435412384ca 0x51e059814682c7 0x92e40089f90fdd) (w 0x7d20f0c30f03c1 0x283c01e41f5981e 0x12943e14127824e 0xf1c5a181b4861f)))) (q (q (q (w 0x1b6036835a836b 0x6a2108c2290421 0x7020d4c2770cc6 0x4aa114c06f00d6) (w 0x8444e6412b8b5e 0xcbe0958aac8423 0x19f2199c64704ed 0x125c31143378302)) (q (w 0xd0e1988024867b 0x28e05180ab00ed 0x1ae035830d03fd 0x2b640df84e11425) (w 0xe8c29a40ab8b06 0x92612488a0868b 0xd1e30f823b04fd 0x5e21a5c105058d))) (q (q (w 0x248c402413f827e 0xd4e202812a869f 0x4a21aac55f068d 0x2b0c221412980d2) (w 0x3cc0aa435986ae 0x16042c1800909ce 0xd7e48581be82ab 0x29a404681bf0181)) (q (w 0x306043827c811b 0x189c38588e703ed 0x12442f41f78e2a 0x21c320436590c2) (w 0x1a5413e89ef02b6 0x1c5c30e870b1112 0x9f6386893b04e2 0x222417880e1063d))))))) (q (q (q (q (q (q (w 0x38638b861d0e16 0x69e0d382ef04f5 0x17621b4c4051085 0x22e41f18535056a) (w 0xc2c00485730a86 0x279c3d1430b861a 0x1ffc124886086d7 0xff428184f5070a)) (q (w 0xb942ba8aa10b42 0x111403642499026 0x102c4278443087a 0x594518800d10b2) (w 0x22ec12480090f56 0xf7445c406d867a 0x25cc03681e102cb 0x1bb410d833d06d6))) (q (q (w 0x213c00f8bac80db 0x216400785750816 0x102c427400f801a 0x3c6398bad12f6) (w 0x3e006885900da 0x6a200fc19911ad 0xc0a036c4d7046a 0x2c402b423580ba)) (q (w 0x92621384290672 0x214a181c7e501bd 0xcf62a9856d12ae 0xaac1e781eb00e5) (w 0x17dc17281e113de 0x18042078433067a 0x1c2c366865d108e 0xb4438b861d0caa)))) (q (q (q (w 0x782039c2790e1a 0x9219ecbad1172 0x14ec18984c3018e 0x1a5418e825102ca) (w 0x24ec313861d136a 0x1c3438a8717126e 0x1d4c16885b50d82 0x31cc0df8847103a)) (q (w 0xb9409588590c02 0x10a063c33d03c2 0x26fc44383ad05d2 0x26409c404382e6) (w 0x2745a980430fc2 0xd344da8271105a 0x24ec313861d0692 0x1c5438b80731076))) (q (q (w 0xb442da84030e1a 0x37c42a81e702b2 0x17dc42985670ae6 0x6fc42380c7121a) (w 0x21643a98c73067a 0x10e40e86010256 0x2b6c12a83110ced 0x1a5418e817b037a)) (q (w 0x222430e89b51292 0x1c3438587171276 0xb9c3a988470b6a 0x4ac42c82d11016) (w 0x95433a864880e7 0x6f456d80870196 0x275c34a831d137e 0x10c40582e71292))))) (q (q (q (q (w 0x9c44fc865510b6 0x239c444861d136a 0x1c3438587171276 0x10c42d9881d05a2) (w 0x216a04cc12b10b2 0x1c2c47389f90086 0x216404c80730b6a 0x20ea021c81d0256)) (q (w 0xa9402140738806 0x8cc13d404390ae 0x31e178827e8133 0xa8a09cc0bf04d5) (w 0x57c0354159815e 0x5ee48c832e80d7 0x17da0c2c3570309 0x6f62b386010616))) (q (q (w 0x1bb20f3cb01045d 0xc2e4b682e983f2 0x173c18543118bba 0x27d4039430b82ae) (w 0x215c300808d108e 0x1ce42d8043103a 0x29f4149417b82f6 0x99444e81251586)) (q (w 0x33416d809e8627 0x33214fc9af053e 0xc7616e89c5013e 0x1b544a383ad0911) (w 0x9dc323831d04d6 0xbd431381731282 0x187c0bd82f30862 0x24cc039870b11ce)))) (q (q (q (w 0xcbc386893b0e2a 0x3321a4c12b10b2 0x191c1a489af0812 0x24cc0b9894104ee) (w 0x239c30f87150c4e 0xbcc17a832f0e16 0xd26218807302f6 0x20ec4c384e50dc5)) (q (w 0x1fdc586882d149a 0x1f8406c89850526 0xcbc38689370692 0x10c40e826505ca) (w 0xd26039817b016a 0x640c58b530535 0xa6e20682890722 0x84c25981890911))) (q (q (w 0x156c14d827e8427 0x1d4c44e8855010a 0x189c386893b126e 0x99417a861f0e2a) (w 0x10c40e817b016a 0x239c1a485e1108e 0x5ee039832f0e16 0x1c2c47383a910a9)) (q (w 0x5ec4298073065e 0xa2c0dd8b8c8537 0xbcc13281a90526 0x10c40e82e5016a) (w 0x214c031895f0c3e 0x239c095807302f6 0x2d60cc832f0e16 0x2d4c46483b3040d)))))) (q (q (q (q (q (w 0x640c582331382 0x211c15b80c88467 0x133c11980b50352 0x1d4c2f289230bc2) (w 0x1b34386893b126e 0x9dc32387150c4e 0x239c30f806312be 0x214c039832f0e16)) (q (w 0x1444095885902f6 0x21414440b58536 0x257c13f87530652 0x5ec429806312c2) (w 0x1c2c05a88e70c3e 0x1cc0958859065e 0x18c44e081f28257 0x144405a812b0316))) (q (q (w 0x18c13f866d0536 0x187c0bd885312be 0x1c2c49b893b11ce 0x10c039832f0e1a) (w 0x6243e880248087 0xb7413840738966 0xeb425a8025026a 0xbd458c805c816b)) (q (w 0x2ef40b886ff05ee 0x89202ec2070a82 0x1bb4124412b84b6 0xb7c0fc812a82f7) (w 0x2b0c17f881a8313 0x102c169829304ee 0x154c2ad84eb0b56 0x8ec2f082e51836)))) (q (q (q (w 0x6c427b802b0bca 0x6a638588e70552 0x17942f083551791 0x5cc0b880ac83e7) (w 0x209c16880a104e2 0xa24002864303e6 0xb4c20884130cf2 0x239c386893b080a)) (q (w 0x1638b861d0e16 0x10440d1826705f1 0x289c43486550222 0x209c029881505a2) (w 0x140d481430bca 0x64c0c581910496 0x239c386865d0026 0x187438a86270e16))) (q (q (w 0x1462002c5b50e2e 0x99c29e83930ac6 0x1c3437c870302b6 0x1da009c7150c4e) (w 0x21ba029c3970726 0x7144124111827a 0x1242ff80948353 0x5b417b831e812b)) (q (w 0x13e409480f683e7 0x8ce202804281ef 0x92e02483531081 0x25212dc0491081) (w 0x68204ac5ff04a6 0xaec1a941a18092 0x17fc027428b84b6 0xa6e1f68008809f))))) (q (q (q (q (w 0x7e411281f504c1 0x12fc0fac2df0a96 0x283c228819502f6 0xa2c13285ad0092) (w 0x287c56a87d4844b 0xb942f287250d06 0x4640ea823d059e 0x27459480b10af6)) (q (w 0x28a40fa86ed0852 0x9940ca850b0052 0x8941458049027a 0x134c56a87e28053) (w 0x2c4439285531472 0xb9415a81990bca 0x75411e8421059e 0x10a421380b10af6))) (q (q (w 0xa2c132871b044a 0x125419d81cc832b 0x10a40578194839b 0xa4112813d039a) (w 0x9942d684bf0516 0xa422381a08053 0x102c04b40298516 0x194c01240978c4e)) (q (w 0x10fc3f28b36832b 0x9342238ac31186 0xa60d0828b0052 0x672093c16b024d) (w 0x2ac181416b88aa 0x122c027809502ae 0xa4184828b0bfe 0xb7c08d8082812b)))) (q (q (q (w 0x1bb40ab83eb00d6 0x2542ff848b009e 0xa4184828b04ca 0x63a027c0b90053) (w 0xa2c014804f091a 0x13e03f8aa48053 0x2fd2035c4470485 0xa4027830d0092)) (q (w 0x14d204ac1c9097a 0x2ae122825d0b32 0x166c0ea82b50a69 0x240b08bd70162) (w 0x40450e86ed0156 0x2540e480750052 0x2ae2ff8156812b 0x2745464095812a))) (q (q (w 0xeec2f2842d0e4a 0x2ac4fe85d3027a 0x14bc16582cf02ae 0xb9403a81c9012a) (w 0x10b42288b10812b 0x4041a241618852 0x584055859b092a 0x40c0488067009e)) (q (w 0xa404a82c302ba 0x15c2d58a10809f 0x5841e4892d009e 0xef429a4095809e) (w 0x2560b080950796 0x25403a80910599 0xf8c1904095809e 0x3ec0db89a70012)))))))) (q (q (q (q (q (q (w 0x1772055c1fb03f2 0x16b404a82bd0a4e 0x3ee04a81f90dda 0x1b3a080c2e90129) (w 0x10bc0cb85c103b2 0x114401e804902ae 0x12f435e81fb088e 0xb1c04a80290b5a)) (q (w 0x13c080816b01f6 0xfb40b3808282bb 0x7ec24584a902f2 0xf0407d852f0156) (w 0x15ec05884270676 0x924108835d0852 0x5ac04a81f902ba 0x16b425e80290202))) (q (q (w 0xb12041c075009e 0x13c16f81f900ea 0x2ae03a8a50812b 0x25402b806b0122) (w 0x2aa035c083009e 0x20c027806b00ce 0x13c055808280cf 0x16f40dc86ce80d7)) (q (w 0xc544c681570b82 0x14ac1628029097a 0x20c082804f00ea 0x10a4228803d00ce) (w 0x5ac03580910392 0x72429582c513ce 0xa2c041804f00ea 0x13e32280ca807b)))) (q (q (q (w 0x2e4033c40b0085 0xa2c023884d007a 0x124136406b8092 0x34c14e4083807a) (w 0x2f414240918e5a 0x2ef4196833102b6 0x130c1c8825713ca 0xbc4a887fd1066)) (q (w 0x1a3c30e88650ebe 0x1784392872b0dc2 0x4f401e800b00d6 0xa404880290046) (w 0x9b4032828b00d6 0x98a032c049007a 0x1a0c1678083088e 0x12400585e10e4a))) (q (q (w 0x12542eb85ff027a 0x19429d828b13fa 0x5d461d400b807a 0xa421282310076) (w 0x2c032853b0bba 0xcea041c28b088e 0x111c215803b01a6 0x6d401f81068077)) (q (w 0x10ac01d84f90b7e 0x1ac01484470106 0x177424a84970bb2 0xa2c032800b0a76) (w 0x12405c8043029e 0x11c145400b807a 0x241c003829c8077 0xec15c80290bfe))))) (q (q (q (q (w 0xec00580291752 0x10c0a78049007a 0x1e024803d0172 0x1204234400b847e) (w 0x3402140298632 0xf600680668077 0x44201fc2ed15a9 0xb44426803f007a)) (q (w 0x1c0e285af005e 0x294a01fc049007b 0x13342ff81d101e6 0xfc023800b007e) (w 0x5543b7406584b6 0x4f2033c03f06be 0x49c3fe80670e02 0x71442f802f1082))) (q (q (w 0x1960328049000e 0x4a420a80f7067d 0x124032803f00d2 0xfc0e98232807f) (w 0x67a01fc065082a 0x71402289930092 0x7140228047000e 0x177c03c4047800e)) (q (w 0x1240f84065808e 0x17fc465803f000e 0x372023c065008e 0xbc0188173013a) (w 0x8c0248007038a 0x152011c047007e 0x8c02480070bfe 0xc603e802f801a)))) (q (q (q (w 0xc406d804910f9 0xba003c0070046 0x217c003800b011e 0x74c12540078092) (w 0xf40118007099a 0x295462d40078092 0x26c46c810510c6 0x125413c87fb0676)) (q (w 0x2d3c4d2832b092e 0x442005c0750fd6 0x14f428e40238b66 0x104c169805302b6) (w 0x624095886903ca 0x75c2ee80430dda 0x20040c182cf05ba 0x9cc00c82710c46))) (q (q (w 0x2c04e80b31642 0x1c3449d86f90eaa 0x1fac08887670046 0x414257400b90da) (w 0xf9c057809b169a 0x994576828301b2 0x1fac224800b102a 0xbe03a834a8017)) (q (w 0x8540b289951361 0x340a282e30436 0x18942a181bd0ace 0x362a189f30c02) (w 0x10a4216844515ed 0xf60ca81128063 0x2840b881730601 0xfe0c582d30cf2)))))) (q (q (q (q (w 0x11e209840511f6 0x12630f823b04d5 0x143202ac4bd06b5 0x1c3f44065800e) (w 0x1a6003884280cf 0x1172035c007109d 0x1c41a4079800e 0x20e003886a80fb)) (q (w 0x219a047c0071025 0x1c3034091800e 0x2ae00387fe812b 0x2e7a05cc0070545) (w 0x1c5f640bd800e 0x36e0038c408197 0x12da06ec00715bd 0x1c5d340f7800e))) (q (q (w 0x406003812081f7 0x45a06bc00701ad 0x1c1b44105800e 0x3e003800e820f) (w 0x2c6a08bc00702b1 0x1c0024121800e 0x1e1688c3c800b 0x5cc25c80710649)) (q (w 0x49e2d58ac680e3 0x4a606c8295051d 0x13dc4ac85ab025d 0x4f60798a24825f) (w 0x4f20a2c4730085 0x12545b8413d81b2 0x4f614a813c829f 0xc5a0aac2650319)))) (q (q (q (w 0xc9c01a4015802a 0x4600880a2806b 0x10a000c00102ed 0x126c02140a3873e) (w 0x5761d0804282b3 0x10a0b0c49f0085 0x123402141658922 0x47608e804282d7)) (q (w 0x10a0bac4930085 0x11d402141038206 0x10e23c804282ef 0x12ba0c4c4610951) (w 0x6c40c2418d88c2 0x33c004418589ee 0x63e56d8558819f 0x1ee300807b0679))) (q (q (w 0x6560bd854b0621 0x53c222829113fa 0x61c0044197861e 0xd7c5bc85fd0f96) (w 0x7841af8358830f 0x686202803a833f 0x1a4333800f13d9 0x20c29d86010342)) (q (w 0x7b420882f8836b 0x2a8c32e82ab144e 0x14fc29e891f05da 0xab20dbc1110352) (w 0xdcc65d021a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11363572693558177849368),(2,9372031459217350811685),(3,210560637952042),(4,13825851550),(5,9371914380474875625496),(6,17114734827),(7,77380661380302879579414648),(8,3136288802389140717589),(9,65804432571767144817624442097174282244),(10,3136257265096450080786),(11,27984887844),(12,20669816852),(13,16107864155),(14,1062978720179380399),(15,6161757496308828241945),(16,881516078767467093850547519492),(17,25235013758),(18,1747438439814627332),(19,1769956437951479812),(20,104575441037377402713620484),(21,9372031483960523825278),(22,11585037197538614534179),(23,104466222637215),(24,1067474072396013716),(25,23576857594774246886965252),(26,30830707804499984368853061),(27,15906611389),(28,968384433085554841),(29,2089050),(30,188184417019210815777936654340),(31,435612606782546220302618077660469872705540),(33,120959836307546),(34,17047027771),(35,6491133680806097977946969653706756),(36,213880648228942),(37,65804128296009008342655520523503894567),(38,27985092643),(39,10219883542897330675730),(41,264946674236677399775751061508),(42,1058470720827883719),(43,13691617436),(45,27918327870),(46,7140200500497947273001259713789956),(47,69824827285529),(48,106389493930669485815332868),(49,210015244574767),(50,128108541313192),(51,10201530392),(52,14228062292),(53,14362280022),(54,886396200846194710691126198302),(56,871606510614879513860219830297),(57,14316276876185371508740),(58,1532083),(59,22972025741072761161400324),(60,119311374549144),(61,140203907539127),(62,13422755912),(63,140203773485214),(64,14093884488297558270007),(65,1966200),(66,19),(68,9408663734191960432790),(69,1243039678521868309),(70,1153061708514386107),(71,12214796342),(72,15704457322),(73,8523276310),(74,17249059056),(75,1932161898087415899),(76,13135477955743474704419),(77,97866870866068),(79,169328817414163),(80,11807285334449135616032),(81,129206375243866),(83,131953610186873),(85,11275272232),(86,10182981046451145187346),(87,14295441557),(88,14295474325),(90,14316258837595190198276),(91,100065961246871),(92,12416516248),(94,139654084788444),(96,1396149973036474387),(98,93097618669853277230931972),(99,1765453939111026734),(100,103373414358607431060406296),(101,11585393013795148234778),(102,10256777044239291965458),(103,113261375856791),(104,210022828556415),(105,127008023060633),(106,1720444883825385534),(107,116561655300165),(109,139650191523903),(110,14362280021),(111,131406606549150),(112,207261968818207),(113,25703178260),(114,1603413422161887317),(116,1724912746170343449),(118,20670750780),(119,9408879927867479539865),(121,1499315),(122,990909029164458135),(123,927846539149631608),(124,1896033036986925076),(125,16107503724),(127,16107372577),(128,109959216537669),(129,12550627418),(130,8523395679382817407126),(131,14228062299),(133,980472087971674499862600310788),(136,17046683768),(138,117659019206696),(139,117110404874389),(140,1058448729051619482),(141,9408686257138100986029),(142,102814874558554),(143,1085496718316355740),(144,1053968765165699183),(145,8634004070835928023194),(146,128655612666015),(147,8523418197379478118575),(148,7932924208294793625753),(149,72846488341756047795757220),(150,46733405413401),(151,8892402627245260595369),(156,14351918200356623032343),(158,1040449723704877209),(159,10805772437),(161,139650460467263),(162,122060556288090),(163,66498779238544706291056793),(165,435579043755315770397467999638603014823954),(166,139652204839003),(167,118211795853513),(170,927844889882189994),(171,140753260683451),(172,122609976598618),(173,1783467236833591300),(174,129206509461594),(176,122609976205402),(177,131957099790447),(178,14832738394),(181,14832803930),(183,193520153632793),(186,14832345178),(187,122060555894874),(188,10805805208),(189,118761551634604),(191,1342104577746755623),(192,1823999633479925764),(194,72846303995931193209331870),(195,9408879927316046078130),(196,139652943757403),(198,1144036914724323419),(199,13209309967487582306351),(202,589330491061696187392824148155),(203,77077802709075819861975227),(206,120960776315033),(207,1148544913002455223),(208,2089045),(209,427412432859333708665878816354712972050436),(211,170431214968879),(212,12483231802),(213,1805985234970443780),(214,427412433102747384523873203891730399772676),(215,23892369444),(218,17113743469),(219,76773652274816258396610620),(220,15384994419128744239133),(223,140202699579566),(224,122609909481630),(225,1153042465181704379),(227,117661972742198),(228,1851579),(234,129207381754012),(237,7261984124261610060405939573669924),(238,17114726614),(239,169330495225875),(241,7379535391381609160762),(243,1603474988638838802),(249,175930383761439),(251,207266465415199),(254,1720503712730833002),(255,8633932013241554550938),(256,255037713608641146354984435716),(258,959378883568165018),(259,4021867631413578399748),(260,175929175679008),(261,945856013819046017100032434303),(263,118487717244435602417975342),(265,871614976599831573951188402248),(268,1720568580225490969),(270,14363033726),(271,1720492717614555222),(272,20737679415),(273,104465886920854),(276,14967029935),(279,1603340846676279314),(280,118761551593625),(282,38084041293694983679098910),(284,1603383733200126010),(285,25636626479),(288,71939609554649681814216854),(291,8892402627246200119465),(294,129208119943351),(295,972894631192232084),(297,140753260740795),(298,1369121227842879528),(300,103366643761306),(303,220457316237342),(305,1387229646006427708),(307,193520154042445),(308,213880648228971),(309,213860246470686),(314,1387155418434011165),(315,217708537167902),(318,933432179867572989856397361156),(319,215509513912350),(320,27203635044604887640981508),(321,968391031162069145),(322,1787965338231652356),(323,193520221020221),(324,1769950939722170372),(328,140201558532283),(331,7220852289221612453233704883683332),(332,3136297798592608059396),(333,71939277558298949392384158),(335,534975061757315995620540598449098203537412),(336,213860716134404),(343,571990141984653338),(344,1752070684584370198),(351,8892402629447102455981),(352,4685968450062046019646),(361,218259165298692),(363,1751970081485447198),(373,66524480495647),(381,841827035144198526891075059716),(389,71939757232197707773739195),(391,1148536116775346377),(392,71939794188736249976029371),(393,8523395679381341298871),(394,132507192090782),(398,762655699263944317619381968921),(409,153387106943006),(410,8892393620595224207441),(411,1373639670742876164),(413,13691846853),(417,14315002201907514277892),(419,215529915670606),(423,1720485021033160776),(430,126458200129735),(434,15436021862),(447,72846562344929316084162736),(456,23891632173),(460,896368328881499156793367478314),(468,210015244607591),(470,23622950944),(475,128452353245149422426865732),(486,8707854109071696756923),(565,435613604007794057115843484379836900933650),(674,1612358492499927119),(713,24092778532),(723,11364338347281776025660),(755,69826370822170),(773,229262671650852),(780,15839494205),(782,3547457),(783,25636626463),(785,16175177884),(787,3514721),(796,1950081730946039843),(799,3219733),(803,3252503),(807,3449113),(810,21475319839),(814,3416379),(815,3416411),(816,193519751372873),(819,140753663336636),(833,3449141),(839,3449143),(842,175942530482221),(843,169878707724330),(852,572017629976821792),(854,1720503715952509055),(858,3481929),(864,8120680477),(866,3449173),(870,3383639),(872,128657222615125),(880,3449189),(881,15168135351),(883,69827109412967),(886,14832804012),(890,572017632728301606),(891,28186763326),(892,3416427),(929,11364050136150568026132),(931,20669898772),(938,2523181),(946,140753260478620),(961,103916332523676),(965,210019204644991),(969,10331131546663133855766),(982,102265856147493),(984,631421964218832994419017760942),(1010,1053964920902049951),(1080,1261048030589820950),(1081,69823841800875090709463190),(1082,972895730301067417),(1090,8523817015),(1092,3383607),(1102,15772475570),(1110,3481959),(1113,8120664084),(1114,8121057348),(1122,195718774595620),(1124,8120729636),(1129,968391031363518614),(1132,1040449725718405270),(1133,2523141),(1136,8597038522895112151190),(1139,3383679),(1143,3416405),(1146,5),(1147,3137657),(1149,8120664100),(1154,229262671650857),(1161,855786745887121558),(1162,14832050201),(1165,8523817022),(1166,8523309097),(1167,983045),(1168,1245189),(1169,25636626487),(1170,170432825581606),(1171,72846562322410219241021593),(1172,1144036913717887150),(1175,990910679573176521),(1177,3514649),(1179,3416421),(1180,8523817070),(1181,3416373),(1183,1720568580225597519),(1187,8120926233),(1191,23690469486),(1198,2916357),(1199,210015244574799),(1207,1612349146651091017),(1209,13758865594),(1210,69825901224009),(1211,8523817019),(1212,14361993221),(1215,210015244214327),(1217,116559507521573),(1218,7932955736241568293017),(1229,210022828523647),(1232,846779546229620799),(1233,195720318197833),(1238,169328750338073),(1240,1085498367852232874),(1241,20670226461),(1242,20670013476),(1246,25637150847),(1248,23893278765),(1249,132507057496213),(1250,153933574250518),(1255,195720251088973),(1264,1612358492768493638),(1267,121510330605755),(1268,8121057316),(1269,66524480307220),(1270,140203907711196),(1271,175926021685273),(1274,140203907522747),(1276,25636626491),(1277,8120655892),(1278,13691756731),(1292,23623073817),(1295,169328817545236),(1308,3449191),(1316,572017631990251552),(1325,1720503715952541823),(1337,11585127268431583174682),(1340,12988021080252375171104),(1341,170427993694255),(1344,1040449724778659998),(1350,28253323284),(1351,128656686538949),(1355,20670013481),(1361,27918327867),(1367,117661971996756),(1376,1720491618102927444),(1377,14429905047),(1378,1040449725718405303),(1381,1022421581367271574),(1386,69823149604889),(1392,193520154026057),(1394,990910129817288857),(1396,7010587004609718722710),(1397,999917878961954969),(1398,999917329071923353),(1403,15906439365),(1404,128657827389637),(1408,23623016477),(1410,1531274456545697817),(1414,1040449724912951449),(1416,1071985917353828522),(1420,193519348686880),(1428,10403119253),(1436,175930383753241),(1442,8523309081),(1447,990910129816936596),(1448,990910129817329860),(1449,23622557717),(1450,169328817528867),(1453,13624737989),(1454,990910679573160136),(1455,1612349146650714147),(1457,9408879927317589729454),(1460,85772108750997),(1461,126458804109511),(1469,990909029164195900),(1474,1053968769125179513),(1485,129757137699003),(1488,102266796236921),(1496,131407344656581),(1498,16107880533),(1502,21475344413),(1508,1035930177400258623),(1510,109409527980070),(1512,210015244001311),(1518,1062978719843868847),(1534,139650460352638),(1557,122608030015637),(1558,900822188578897983),(1559,1720503712999268458),(1563,118761685827767),(1573,113811936993429),(1575,8486331036855090610325),(1578,1035927978377003071),(1579,139654084345919),(1583,1720507014756221055),(1602,12282175639),(1604,169330495225885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108305 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11a4087810d0065 0x4362ad855d0a26 0xaca0dec4670565 0x120c013827f021e) (w 0x156c2ae8515021a 0x6da086c65f0cba 0x147c0f68029054e 0x43437c865f054a)) (q (w 0x247c048853d0a7e 0x4360da811105da 0x197408685170379 0x6d408882ed0122) (w 0x4360da81111546 0x2ef4087c2d302b5 0x11f410741b78002 0x54412a85dd10e2))) (q (q (w 0x19f413f8323059e 0x604013817313de 0x187448f8bbd036e 0x1cac32786830c4e) (w 0x14ec2f287250e52 0x49c0ff41518222 0x99420586e300d6 0x71650f80a0837b)) (q (w 0x54417281bd01b5 0x6a429f853d0212 0x1574090855b021a 0x54604881b50222) (w 0x21d406c88730dc5 0x197c36e8060837b 0xb5c012848308d2 0x15742ad891f05ee)))) (q (q (q (w 0x16a0e6c5130222 0x18740f9405b8cbe 0x9c39582cf04fe 0x11f424185e50bba) (w 0x5440e6805b08d2 0x14ec2ad855d0a26 0x24429f853d123e 0x1aa202dc1b50222)) (q (w 0xb3c13f82f702da 0x11f424185dd004e 0x9940de4151923e 0x5444a78060837b) (w 0x14fc29e891f0a76 0x5460da81110122 0x9c16781f304fd 0x247c23e84830bba))) (q (q (w 0x5c40b68032839b 0x54602d815082db 0x1ac0a789fd04b1 0x147c205810903ca) (w 0x197c37c807d08d2 0x1784524872307e6 0xf20e8c091072a 0x11a40e8841302e2)) (q (w 0xe5402c81a9123e 0x2442f087230cbe 0x7bc0be826e807b 0x17740c082cf0ce6) (w 0x147c01e847d0906 0x1c9439186830df2 0x14ec0a883950bc2 0x24429f853d123e))))) (q (q (q (q (w 0x1a408681b50222 0x7a4169403d80b6 0x120c0ad84630a3e 0x1c8c37c8091123e) (w 0x16608882f50bd2 0x6da086c91f036d 0x66409441518d06 0x4a64b7806b09a6)) (q (w 0x1874392891f02a1 0x44417a85e90e56 0x1ca431380591432 0x16c01e82f50bd2) (w 0x6d4088853f0a7a 0x2b54088403d8122 0x564081812280b3 0x16e3718313024e))) (q (q (w 0x134c2688b550401 0x1f402d83650242 0x5da091c91f029e 0x40c0a8c1ff0452) (w 0x28e404f812302b7 0x27e132816b0d06 0xd92091c26502b5 0x244091805b0752)) (q (w 0x27c392412382d6 0xbdc17a80db0246 0x166088805905ca 0x27e0b580af169d) (w 0x10a091c453125d 0x10b45ad815b8206 0x1640338123015e 0x5ac2ee82cf13fa)))) (q (q (q (w 0xdfc09d878280b3 0x2be45ad8bb102ee 0x1c8c32e80ca8277 0x4240d482ed0bca) (w 0x10a409d816b0086 0x5ac2ee82cf085a 0x312c0bb413b8222 0x10a0becaf9151e)) (q (w 0x1c920dbc1451856 0xbb416785e5151a 0x4ec04e81110352 0x16409dc16b0bba) (w 0x6d4041853b007a 0xa14085403d80d2 0x1f40f581ed1632 0x189c03380390556))) (q (q (w 0x4b414080dd0cba 0x1c8c3948409080e 0x11417682d10bce 0x48420282a514b6) (w 0x14f448f80910222 0x24429f81b5007a 0x62c0d2863883a3 0xb6413841d383da)) (q (w 0x74c1508011004a 0x1cac29f853d123e 0x20439284070d06 0x4441b281d1011e) (w 0x4604881b5007a 0x1ca401286271601 0x20648f85eb0542 0x9408582d5055d)))))) (q (q (q (q (q (w 0x102420382a1050a 0x156c2ae8515123e 0x20604782fd0102 0x177423e82810969) (w 0x189c15582b3059e 0x25fc39187290cba 0xc17e891f080a 0x14f429d808103da)) (q (w 0x1e2a001c08f0a7e 0x23c17e82a5000e 0xe0018110800f 0x121c13a84c105f5) (w 0x1c9401286c50d06 0x20648f85eb0542 0x2a5c033813d0155 0x14f4040410b825a))) (q (q (w 0x7b428a81110a7e 0x42a040c11105da 0x20406e82ed0d2e 0x22001c0030222) (w 0x42040c16102b2 0x2440da803d0006 0xbec0c588c48007 0x1f436286e1123e)) (q (w 0xa82008c41501ae 0x35e34184170032 0x34c0088487004a 0xa840124011923e) (w 0x42e05489b30032 0x1a0c00881d180ce 0x4629f853d123e 0x1bda085c93b0215)))) (q (q (q (w 0x6d408880910022 0x16c06d4011807a 0x6a40da801105ca 0x101401e80dd0006) (w 0xa140254011807a 0x1c8c37c86f5034a 0x101429f891f0bd6 0x2782025c4070812)) (q (w 0x19bc0bf851f07aa 0x24448f81a5050a 0x101c204812106ca 0x28e437c86f50222) (w 0x12c2f587250e46 0xd9400180910a7e 0x6d408880110242 0x247c0e8404b807a))) (q (q (w 0xf4048853f0a7a 0xe4094807c81bb 0x44090836501ba 0x100c03581b50222) (w 0xc0d48265007a 0x147c1ea839881bb 0xa1433786b702fe 0x2ac5af84d309a2)) (q (w 0x1a0c51c86f901ba 0x247c06a87250e46 0xd9409084050a7e 0x6d408880030022) (w 0xf420384090122 0x134a025c04b011e 0x2ac0cc81910b26 0x35606c89850526))))) (q (q (q (q (w 0x3ac4af83330199 0x42c054864d0e46 0x99406a806702e6 0x36c17982f505ee) (w 0x100c035804b05ca 0x441b281210812 0x44429f853d123e 0x6a401e8091036a)) (q (w 0x67c0c340038006 0xa0c5b58aec8023 0x12e205806a807b 0x2b0c04481bf0885) (w 0x1114118408981e6 0x3cc08b8c4e8153 0x366081817681ab 0x51206ec11d0085))) (q (q (w 0x4740a340eb8146 0x178419a84b28217 0xafc0518056822f 0x40c16541298a62) (w 0x6ac36b41478b56 0x5042ee417f8912 0x50602b86ed0852 0x279c2ec41878aa2)) (q (w 0x2ef413e419f8bae 0x31a0dac7170c3a 0x30405640c785de 0x20c43ad805c815b) (w 0x30604a85da80bb 0x1ec20e8c3151361 0x46c14881bf16c6 0xcdc12a411b861e)))) (q (q (q (w 0xb4c04c819b0a7a 0x222438689370026 0x21b204cc22b0e16 0x16ec38588e701a2) (w 0x2b840b684b481a3 0x6dc0be84268337 0x30431185dc82fb 0x10c57c81768183)) (q (w 0x5f60be84288087 0x10a0dfc0430859 0x1440bd41d39652 0xb7c0bd405183aa) (w 0x2d740a2405180a2 0x24183816682f7 0x2da408c83cd073a 0xb844fe8b290846))) (q (q (w 0x27ec40d41d58bba 0x109c57b85d683af 0x9620ecc079012a 0x67c10b824f1652) (w 0x1bb403c809513fa 0x75a0f0c1d9092a 0x27404181d78816 0x5ac24a81e1049e)) (q (w 0x266a0ecc07903b2 0x21b42f282e51226 0x76421380fd01ea 0x239c04a81c3085a) (w 0x268207ac5b50e16 0x29c2f2821704ca 0x1c2c376803711ce 0x67c04185b501ea))))))) (q (q (q (q (q (q (w 0x20a01bc09510da 0x1e201bc03701a2 0x10c21684270166 0x10c21340a7823a) (w 0x34605780791652 0x3d621681030085 0x120c03040d181a2 0x2b842ad88b5004a)) (q (w 0x7f43a38269069e 0x8dc313870d1276 0x1c2c47385e50bc2 0x1862da87151242) (w 0xcac03082650e85 0x24ec03c8b29084e 0x3442f282e50e1a 0x2742da870b11ce))) (q (q (w 0x102c10f4061815e 0x3f62da870b11ce 0xa4c0d984e50535 0x9943718125190a) (w 0x102c1d48848833f 0x131c261820d00ba 0x27f41d383c1033e 0x2d6c07e8af70bba)) (q (w 0x10a421680790656 0x17942a982e500c2 0x24dc06881890bc2 0x189c38588e70e1a) (w 0x16d438b861d0e2a 0x2d4c207807680bb 0x1e40738001081a 0xe9c138809d0852)))) (q (q (q (w 0x29c06082cf13fa 0x1c54313893b082a 0x24dc1c888510ece 0x17443485b50e1a) (w 0x17602e88510816 0xdc053862300b1 0x174035840b00ba 0x176051815a80b3)) (q (w 0x47c0fd835d0535 0x59c5ad83c11622 0x4fc5948b69084e 0x33a030c0af00f2) (w 0xaf41ae809b07da 0xf04588811f03f6 0x10a4216807916b6 0xb942a9807500c2))) (q (q (w 0x1c2c47385e50bc2 0x102c42840618b6a 0x1740c4806100ef 0x9c4110808e80c3) (w 0x174030804a8137 0x150c2ee89fd05c2 0x22ca02cc03700b2 0x16d438a8627050e)) (q (w 0x1c52030c8f70bca 0x9a04bc5b5012e 0x2b8425a827f0262 0x18447a855b03ee) (w 0x1c5431381fd069e 0x17942f082370b6a 0x4144406191ee 0x236c415834715c2))))) (q (q (q (q (w 0x104c205841107ae 0x994163810908d2 0xb9404b80e700c2 0x179449d865f0c4e) (w 0x23dc38687150bc2 0x80c23e84150b6a 0x1640b586ed05be 0x1dc02c816b0096)) (q (w 0xc2a030c05902d6 0x17842f2855305ca 0x25e37682df11ee 0x18403b816b0096) (w 0x8e202cc05902d6 0x1e2c1f38247008a 0x57c0e080df14b6 0xcac5ad8043028a))) (q (q (w 0x24dc47380af085a 0xdc2da870d0e16 0x1640b5817d00f2 0x2cc08481be80c3) (w 0x4ec32e86230196 0xb4417689f90e46 0x5f403c80610352 0x1860b58059006e)) (q (w 0x10b421380af00f1 0x150c2ee89730676 0x1de0b58059006e 0x62c29e8b530359) (w 0xcac20789b50986 0x24ec32e840d0c4e 0x1c545bd88b3126e 0x16d416882eb0e1a)))) (q (q (q (w 0x1d9c413886910a2 0x5ac03b80610222 0x2740eb406180b2 0x1de02c80610096) (w 0x64408a8295025d 0x10b403c832b098e 0x2e1401b80770852 0x24dc2f085530f16)) (q (w 0x16d438588e70e1a 0x1de02c80610096 0xe4403b847d0335 0x30bc11d855b185a) (w 0x189c46d85e10bca 0x1c5449b893b11ce 0x12c2da870d0e16 0xca03bc06100b2))) (q (q (w 0x1bb449f81f70406 0xb3c09985dd08fa 0x2b84002826f04e6 0x17842f28c2d046e) (w 0x24ec473862711b6 0x16d4386870b0e2a 0x1dc2a1806100b2 0xce030804b006e)) (q (w 0xb443868005002d 0xcc08888270b6a 0x5e01b805900c2 0x11245948b5b0859) (w 0xce0bd8177028a 0x122201bc1270dc5 0x191c4a383f5063a 0x9dc3eb86d500e6)))))) (q (q (q (q (q (w 0xe4430f89230092 0x1c3449d8937082a 0x1c5449989210c4e 0x1c2c47385e10ab6) (w 0x239c0fe834f0b6a 0x35202cc5b50e16 0x164132805b15d2 0x2ca40218427086e)) (q (w 0xb9404082270862 0x16d438588e70bca 0x5c057816b0066 0x5fa021c16b01ea) (w 0x2e6a02cc4b5075a 0x2540e885430146 0x1860b5815703f6 0x484172803701b5))) (q (q (w 0x130a01bc5e10bca 0x64c264407786ce 0x2d4c21680590656 0x12e403b80f1013a) (w 0x27c033841502e6 0x1ca4370864f0c4e 0x1f400180370e4a 0x2040308043123e)) (q (w 0x5c0b5803302c2 0x2d4c09b88b2806f 0x24dc313839100b2 0x251c0b9870d0e2a) (w 0x4443b3800b0b6a 0x204030803710d2 0x10540b5803302c2 0x2a042214037802e)))) (q (q (q (w 0xc4c18283071586 0xa340c280b88087 0x1f5c0b7802480c3 0x2b841c8892304d2) (w 0x1c3449b81fd069e 0x248438588e70c4e 0x5b203cc5b50e2a 0x11f437684b50406)) (q (w 0x1b8c18984be813f 0x239c2f282e500f2 0x5c01b85b50e16 0x7fc037818c814f) (w 0x2e2037c2650fca 0x10dc14682930362 0x17941728429097e 0x9942da870b11ce))) (q (q (w 0x189c570809f0dc6 0x248438588e70476 0x29e204fc5b50e2a 0x251c0b986bb0902) (w 0x27c41887db04d2 0x2ca40af818d079e 0xb9403c80a700de 0x1c5447386270bca)) (q (w 0xdc00b85b50e16 0x7dc169827680df 0x40578b4f08fa 0x24ec313839115c2) (w 0x23d43868715126e 0x7f41a7855b0b62 0x5c03780e7082a 0x1e601b85e10476))))) (q (q (q (q (w 0x2bb443a81bd16d5 0x11242f282e500f2 0x1be47b801700de 0x1784172806102c5) (w 0x29ec13540618bca 0x2c6405a80798646 0x1a0c34786270c3a 0x1c94394872b05b6)) (q (w 0x248c04980bf01d2 0x5cc48f808f01b6 0x1f94030818c813f 0xea41b280431586) (w 0x732030c2650122 0x18640c989ef05ea 0x10b41958af70992 0x11f403b80f1013a))) (q (q (w 0x2b8425a84b91632 0x1b8432786270c3a 0x18439287290e56 0x5c0338173013e) (w 0xdc037800300fa 0xfd424083b680c3 0x1a5408683310726 0x1c9c39586830c3a)) (q (w 0x23c06d89230e4a 0x63407b812480ef 0x1dc576887507ce 0x24403080e70892) (w 0x1054037807d0006 0x27a2030c037002e 0x12401281930412 0x1be0b781731632)))) (q (q (q (w 0x1c54313870b11ce 0x1de2da87170c3a 0xd3c03b89230fad 0x16d438588e71242) (w 0x44c1eb802880ef 0x6ac012865904d6 0x27400c89eb0326 0xf0425c842d17a2)) (q (w 0x45c2d1848307de 0xa3405c81cf0396 0x21403b8ac30526 0x27f42e983a700ea) (w 0xb942a98311059e 0x248411d85e50bc2 0x24ec32f88e70c4e 0x16d4386870b0e2a))) (q (q (w 0x150c01b82a5002e 0x1de0308157012a 0x67417285d30615 0x1c2c2a988e70bca) (w 0x11240ab85b31272 0x1de030801700ee 0x10b436f809d01f1 0x168c1f783c10972)) (q (w 0x174c05c81cf0396 0xa4c14680cd13fa 0xb942a986470622 0x17942f0861f04ee) (w 0x5cc2a181570476 0x76a053c26504f2 0x66405c81cf0326 0x944149828d039a)))))))) (q (q (q (q (q (q (q (w 0x27bc19282e505ea 0x12e423e83ef0c32 0x189c30e8ae1096a 0x1ca439586e11472) (w 0x2144ba80a70e4a 0x9941268ac306ca 0x10c4033809f02e6 0x1f40ab80950a86)) (q (w 0x1a5420a810c810b 0x1cac30e87250d06 0x4aa04fc08f1246 0x241430580ab0306) (w 0x27f40a081f9014f 0x248c391809f074e 0x2542a1808f01b6 0x21422480e702ae))) (q (q (w 0x5c01b806100ee 0x27c126803c813f 0x5c0308077010a 0x26413d403d806e) (w 0x18744448323177a 0x1c3449b83910e2e 0x2fc03c40618e16 0x2d401382b1018e)) (q (w 0x1d9c40a816f15c2 0x187438588891276 0x1c543138b190e2e 0x24dc41b839102e6) (w 0x1de08885b50e1a 0x2b0c1478191003d 0x44401580b91002 0x62c087401f81ce)))) (q (q (q (w 0x54c438402b93d2 0x27bc0c780a104fe 0xac29d85dd059e 0x9c33e801f10c6) (w 0x5bc570847d0302 0xe4403b8265128e 0x1c3449b886d0ece 0x18744998713115a)) (q (w 0x1c543138b190e2e 0xdc41b81730b6a 0xf408880170016 0xae25e81c8803f) (w 0xde05a81390561 0x1d540158863034e 0x1c3449d8767102a 0x189c58c870b1112))) (q (q (w 0x20dc0b985b50e2a 0x1c203bc8690222 0x2e40e78149062a 0x8b45658293046a) (w 0xb3c4f7832505ca 0x2b0c4a3847d0bba 0x1dc13c82650dc6 0x2c6400f88690a86)) (q (w 0x1c5438b86270c3a 0x20dc07385b502e6 0xf4088800b10da 0x246a00fc017054a) (w 0x2d3a01ec01f0286 0x1c94033868301da 0x23c16889f901d2 0x7c0a1803d0352))))) (q (q (q (q (w 0x90201ec01702d6 0x17942f082e50aa6 0x16d438588e714b6 0x5ac0be8437086a) (w 0x238403240778102 0x227418f807105ca 0x17740798ac3059e 0x5cc41183150a86)) (q (w 0x2d6c0db406582d6 0x1c60b58b4f15ca 0x1c44fc80650fb1 0xcc01e807702c2) (w 0x189c38588e702d6 0x16d438b861d0e2a 0x162019c017003e 0x189c4d6826f0326))) (q (q (w 0x2ce435286a70d06 0x247c0d4817305a2 0x1054038803300ce 0x12d2019c01f002e) (w 0x156c012816d0906 0x8ec2f082690722 0x1c5c30e806e807b 0x1d1438a862715c2)) (q (w 0x16d438588e713f2 0x15407985ac80cb 0x112443a8aeb07ce 0xf441080650fb2) (w 0x189c4fc8ae10e8a 0x1c2c38a893711ce 0xcc5d085b50e1a 0x205a02ac017003e)))) (q (q (q (w 0x15600f805512ee 0x21c0568655009d 0x24c34781b90c3a 0x2d1439287230e56) (w 0xb443c5808f0136 0x1b2027c1a905da 0x2b8432a89750002 0x18741a083650d2a)) (q (w 0x4f43418a390c4e 0x1ca4395844910ea 0x27e402280670e4a 0xbb420a891d168a) (w 0x4f4033406584f2 0x13c03281a880df 0x15403e84150862 0xce00f80170066))) (q (q (w 0x1fac0b980a500b1 0x143b3841500e2 0x24ec31389b50eaa 0x8c38687151166) (w 0x444413886d05a2 0x5e00b801f0066 0x150c2ee805d13f9 0x7e0b58157012a)) (q (w 0x5cc060810b0fad 0xe9c1d689fd02d2 0x12435d86d50426 0x156c0b584151246) (w 0x5c1b085e103fa 0x1c54313870b11ce 0x47416340338b6a 0x54202ac16b0182)))))) (q (q (q (q (q (w 0xce4091842d1652 0x7c0b5805513fa 0x27f405980c080ab 0x19622981230852) (w 0x152038c2db00b1 0x239c0198265137a 0x5c00f85b50e16 0x2d440e984288067)) (q (w 0x194019844500ef 0x7e00b816b003e 0x62c05a831b04dd 0x156c13b82d30eaa) (w 0x1d3c425861f04d2 0x239c386893b0816 0x16d438a86270e16 0x7542164033846e))) (q (q (w 0xb8419c83fb02f2 0x1442a185dd13fa 0x55c04b809500ca 0x17942f080fd0066) (w 0x6242da870b11ce 0x81200fc01f002e 0x266c46c8927016e 0x12fa019c14f0d5a)) (q (w 0x65401986e3158a 0x17942f082e50aa6 0x7c0a789fd088a 0x15200fc8f7002e) (w 0xb9406d82650816 0x1c2019c06b0bca 0x15417289ef177a 0x17c0b9808f04ca)))) (q (q (q (w 0x10540b5806500ce 0x1ca4313806b123e 0xcc205872b0c3a 0xce00f806b002e) (w 0x11140b5806500ed 0x23c562836480a3 0xb0202fc9230752 0xd9409081a500a6)) (q (w 0x1a5405d841311b2 0x23c5de8093124a 0x244001891f01b6 0xd4456188d280a7) (w 0x48428d81e502aa 0x1be430e8053158a 0x1c8c39586830d1e 0x244028805f0e4a))) (q (q (w 0x53c4fe801f0006 0xc42028c0170066 0x17942f082e50aa6 0x1c8c22280a680a7) (w 0x150c0a081f900a6 0x27f40288157012a 0x7c019814f088a 0x271402c401f802e)) (q (w 0xce0b980c30eaa 0xb94360807113dd 0xcc40a826500aa 0x5ac03287eb02e6) (w 0x21440888767082a 0x24ec00b88510816 0x1c5431389330e1a 0x7c01187170c3a))))) (q (q (q (q (w 0x10a405880c08067 0x5c0a789fd088a 0xcc00589150066 0x84a005c01f0222) (w 0x1aec36a8173075a 0x7e4fc80490fb2 0x30bc22985e10ab6 0x5ac1b0841502fa)) (q (w 0x126079889c8067 0x151400f84530339 0xd8420a89f91036 0x17943c580491792) (w 0x189c0198713115a 0x239c0b580170e2a 0x7e2da800b0e16 0x7c4fc840b1035))) (q (q (w 0x2c2da870b11ce 0x6ec1a0806c803f 0x27406a8c370032 0x6ba019c4450852) (w 0x1f6401c80a90f5a 0x22b4019847d128e 0x1c3438989371276 0x2b1440f895f0b66)) (q (w 0x1e2c4fc89230c3e 0x23dc00b800b003e 0xb440b58262803f 0x1a0c02584530352) (w 0x27e456a872500ce 0x6a416882ed002e 0x1792019c01f0016 0x5ac214809d01c6)))) (q (q (q (w 0x7c00581a905da 0x14600b8033088a 0x2ac0338039009d 0x1a0c30e8a971672) (w 0x1442f287250e56 0x6a417680330862 0x2c00b8415003e 0x5cc4d68058803f)) (q (w 0x5ac21484530fd6 0x21b40028767082a 0x1d544da87150c4e 0x24ec138809d0222) (w 0x209c16880230e1a 0x1600b800b003e 0x2e00289f503b9 0x5e00289f50105))) (q (q (w 0x6446480a50685 0x104c13582890316 0x18417782f1018e 0x3fc3f384111632) (w 0x1c54313881110ca 0x1c3449d875511ea 0x177c01d84cd0b66 0xb7400940199066)) (q (w 0x448282d3008e 0x10544328ae10822 0x1c5c30e87150c4e 0x16cc386893b0eaa) (w 0x89c22480e7099a 0x6422480ef1066 0x27d4005803b0bbe 0x4e015800511ea))))))) (q (q (q (q (q (q (w 0x2c00982650021 0x270401b4011800a 0x1f9c42f81a71632 0x24ec49b881101fe) (w 0x189c38588890e1a 0x24dc4ae85b30e2a 0x4441985b30e1a 0x222009c00513ea)) (q (w 0xa4c05c8199179a 0x27d442f8ac31596 0x2c37182650022 0x4600280130612) (w 0x67424a833b0461 0x4600580110892 0x27d40c380750235 0x4e0a789fd088a))) (q (q (w 0x4c0cb802f00fd 0x53c18789fd0522 0x5c002800b0022 0x23ec0c880468017) (w 0x208c3008667059e 0x24ec3aa803b0822 0xfa008c7170c3a 0x4416889b5152e)) (q (w 0x104c20a87170c3a 0x24ec3aa803b0822 0x16cc386893b11b6 0x12a005c00b000a) (w 0x3c4f689c30062 0x20c01d86010cce 0x68a002c00b000a 0x19743138267005a)))) (q (q (q (w 0x3840da84130822 0xb442da870d0e2a 0x26cc012400b85ce 0x315c2f182d70d2a) (w 0x52007c86d0ebe 0x1340ef84c71912 0x21943fe853f0322 0x92008c93b126e)) (q (w 0x1442040138722 0x5e06287e6802b 0x5a00acbb50029 0x1d7c07289a301a6) (w 0x1c3449d89370376 0x21042da87151266 0x1429d801781f6 0x31200cc0bd002a))) (q (q (w 0x3c09e87e7160a 0x4429e81bb0c3e 0x24ec477875f10ca 0x24cc38588e70e1a) (w 0x16d438b861d0e2a 0x210400b801908fa 0x3e00a886d000a 0x3c38588e718bd)) (q (w 0x3e04185b110da 0x5d40b289fd0ec9 0x10144fc882304a6 0x16cc38588e7012a) (w 0x21b40028841001e 0x594075400f8106 0x4e4e780128023 0x5608280bb0f25))))) (q (q (q (q (w 0x5409e8b0d03c5 0x4d40e240158086 0x5cc4a38059026e 0x1041b18034802f) (w 0x1fcc4c182971192 0x5c0648341048e 0x1d2c266839100e6 0x19dc2ad8553100e)) (q (w 0x156c12f864905ae 0x18742f0823b0c3e 0x24ec47386cd0c4e 0x1c2c38a8717126e) (w 0x20e4442800f0e1a 0x16a00bc5b1000a 0x27e42f2881905ca 0x201c00b88f7000a))) (q (q (w 0x5e002883f110a 0x1c2c4738923038d 0x286200cc0050b62 0x24cc386893b053e) (w 0x201200fc7150c4e 0x7c3eb80d30042 0x156c12f827f0c92 0x178411d861f0e82)) (q (w 0x24dc00c84311246 0x1c4c35a870d11de 0x189c580870b11ce 0x1c2c47381fd0e2a) (w 0xb5c00940198b62 0x24dc2f0861f003f 0x189c580870b11ce 0x1b4438689790e2a)))) (q (q (q (w 0x49c10582228047 0xb9400a80810366 0x27e401180050bca 0x1c2c38a88e71266) (w 0x562d880170032 0x5e41f86e71079 0x178430f8757003d 0x239c38689370752)) (q (w 0x1c543138b010e16 0x257c02682988033 0x1d6c386861f003f 0x5c00c885d00c6) (w 0x1c2c4738015000a 0xeb401e40158b62 0x1c54313870d126e 0xf200bc70b11ce))) (q (q (w 0x1f74586882915c2 0x201c557801702e6 0x24dc002874b107a 0x248c38a86270e1a) (w 0x101438588e70752 0x5c202883e802f 0x562d88015000a 0x1344d982a10025)) (q (w 0x1442288690ece 0x54386893b126e 0x35c05a40138b62 0x1a0c48f81731432) (w 0x940c582a0802b 0x1f408086610992 0x1a5400a806701a6 0x1a0c313861d1366)))))) (q (q (q (q (q (w 0x1c94394872b0dc2 0x44448f80db0bca 0x56034840300d6 0xbb4022812d00dd) (w 0x3dc02d40178222 0x5c0d4804302b2 0x1a4201806b002a 0x5600980050006)) (q (w 0x1ca4370862703cd 0x1a420483a90e4a 0xd9404880050006 0xe0098111002a) (w 0xa00ac005020d 0x4c0028069080a 0x24a40ba80d88007 0x4a403a89fd058e))) (q (q (w 0x14c40518103003a 0x3c2a18565097a 0x50c2f240138006 0x16d438588e70026) (w 0x1c2c4738ac08027 0xbd400f40178b6a 0x187c00b85e518aa 0x1c2c473870d11ea)) (q (w 0x4e00980050b6a 0x1c2c473801f0e19 0xebc03940178b6a 0x13411782a1040e) (w 0x14444d989c10812 0x1c3449d89370ece 0x21142dc87150c4e 0x4e00180050026)))) (q (q (q (w 0x5dc00cc17500ad 0x5d406e40118022 0x7e4004805702ba 0x27f416382cb060e) (w 0x172004c11904ca 0x40c004801d82ca 0x12400b881e8013 0xbd417b87451032)) (q (w 0x24002891b05da 0x20da00bc0030026 0x169c10e80210072 0x1ad45fe89b305a2) (w 0x1c4c49b88ef1276 0x211441385b10e1a 0x2400280170ece 0x962009c0030026))) (q (q (w 0x40c4fe801103f2 0x7e400c85dc8023 0x2f7200bc9fd0592 0x5c49481fb028e) (w 0x150c08189fd0022 0xc00e8003001e 0x29cc204814a801f 0x187413789b30d2a)) (q (w 0x1c8c39586830cba 0xb442f280070e4a 0x36c047800f0352 0x1a408880030a22) (w 0x11aa003c013000a 0x26cc34a826f0812 0x1cac341865d0c3a 0x14442f287250e46))))) (q (q (q (w 0x6a4168811105da 0x4c03480070012 0xd1a001c003000a 0xa401380010432) (w 0x120423284630eaa 0x1c3432f893b0906 0x10143a587150c4e 0x62da870b11ce)) (q (w 0xc6c31f808b04e1 0x251c25a834702e2 0x24ec2028001127e 0x179438a86270e1a) (w 0xc2da870b11ce 0xc002814d000a 0x60028003020e 0x872001c6010119))) (q (q (w 0x1e00085df000a 0x2c40c80031081 0x143a5883f100e 0x1c20280010076) (w 0xea001c0010076 0x14001800d0036 0x1ec42040038002 0xc00085df043a)) (q (w 0x6840004003800a 0x401d80150006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have u105 := (R u41 Z2064 41)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108305 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4047,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1055 u69 69) u81 81),(R Z2062 u112 112),(R u126 Z3292 126)⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1347 u28 28) u59 59),(R u48 Z2331 48),Z3564⟩,⟨Z575,Z1552,Z2691,Z3817⟩,⟨(R (R Z814 u25 25) u49 49),Z1839,Z2849,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),Z2156,Z3351⟩,⟨Z425,(R (R Z1424 u90 90) u96 96),Z2422,Z3614⟩,⟨Z619,(R (R u32 Z1611 32) u64 64),Z2727,Z3881⟩,⟨Z905,Z1892,Z2907,Z3977⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4119 u56 56),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),(R Z2221 u123 123),Z3415⟩,⟨Z481,Z1466,(R u50 Z2560 50),Z3707⟩,⟨(R u70 Z676 70),Z1746,(R (R Z2777 u56 56) u62 62),Z3909⟩,⟨Z957,(R u70 Z1944 70),Z3097,Z4003⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4155,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1214 u96 96),Z2276,Z3500⟩,⟨Z519,(R u126 Z1517 126),Z2626,Z3762⟩,⟨(R u71 Z729 71),Z1799,Z2824,(R Z3932 u56 56)⟩,⟨Z1002,(R u71 Z1997 71),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),(R u57 (R u41 Z2074 41) 57),Z3317⟩,⟨(R u1 Z373 1),Z1365,(R Z2354 u62 62),Z3570⟩,⟨Z580,Z1573,(R Z2695 u114 114),Z3854⟩,⟨(R u26 Z850 26),Z1847,Z2857,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4102,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),(R (R Z2166 u105 105) u122 122),Z3373⟩,⟨(R u26 Z437 26),(R Z1449 u25 25),(R Z2429 u112 112),Z3619⟩,⟨(R Z628 u69 69),(R u41 (R u1 Z1655 1) 41),Z2738,Z3885⟩,⟨Z919,(R u6 Z1915 6),Z2911,Z3981⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4126,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),Z2253,Z3427⟩,⟨Z495,(R Z1478 u125 125),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3713⟩,⟨Z686,Z1754,(R u126 Z2787 126),Z3916⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1950 70),(R (R Z3101 u122 122) u123 123),(R Z4007 u56 56)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4161,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1261 121),(R (R Z2300 u47 47) u61 61),Z3512⟩,⟨Z528,(R u32 Z1536 32),(R Z2641 u123 123),Z3778⟩,⟨Z739,(R (R Z1820 u44 44) u52 52),Z2835,Z3938⟩,⟨Z1017,(R u71 Z2003 71),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4073 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),(R u57 (R u41 Z2081 41) 57),Z3321⟩,⟨(R u65 Z399 65),(R Z1373 u123 123),(R u126 Z2363 126),Z3577⟩,⟨Z599,Z1579,Z2700,Z3861⟩,⟨(R u50 (R u26 Z860 26) 50),Z1851,Z2889,Z3967⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,(R u7 Z1122 7),Z2170,Z3380⟩,⟨Z454,(R (R Z1453 u25 25) u61 61),(R Z2433 u112 112),Z3642⟩,⟨(R u6 Z644 6),(R u50 Z1705 50),(R Z2747 u125 125),Z3898⟩,⟨Z933,(R u6 Z1923 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3991⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4131,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,Z2263,Z3437⟩,⟨Z503,(R u32 (R u26 Z1482 26) 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3733⟩,⟨(R u7 Z697 7),Z1777,(R Z2802 u114 114),Z3920⟩,⟨Z988,(R u7 Z1965 7),(R u126 Z3199 126),Z4013⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),Z2317,Z3522⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1540 32),(R Z2646 u123 123),Z3784⟩,⟨(R u48 (R u32 Z755 32) 48),Z1827,Z2839,Z3943⟩,⟨(R Z1027 u5 5),(R u48 Z2013 48),Z3247,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4079,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),(R u41 Z2126 41),Z3335⟩,⟨(R u65 Z411 65),Z1411,(R Z2377 u112 112),Z3591⟩,⟨Z612,(R u32 Z1589 32),(R (R Z2721 u49 49) u61 61),Z3866⟩,⟨Z898,(R Z1874 u5 5),Z2899,(R Z3971 u56 56)⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,Z1132,Z2214,Z3386⟩,⟨(R Z473 u90 90),Z1459,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3675⟩,⟨(R u70 Z664 70),Z1730,(R Z2752 u125 125),Z3903⟩,⟨(R Z950 u81 81),(R u70 Z1935 70),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4137,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1196,(R Z2271 u112 112),Z3446⟩,⟨Z510,(R u26 Z1487 26),(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨(R u71 Z721 71),(R Z1794 u97 97),Z2819,Z3928⟩,⟨Z998,(R u71 Z1988 71),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4018⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1322,(R (R Z2327 u105 105) u125 125),Z3547⟩,⟨Z562,Z1545,Z2681,Z3803⟩,⟨(R (R Z791 u96 96) u112 112),Z1833,Z2844,Z3949⟩,⟨Z1039,Z2043,(R (R Z3260 u123 123) u125 125),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4063,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,(R u57 (R u41 Z2067 41) 57),Z3295⟩,⟨(R u71 (R u70 Z345 70) 71),Z1349,(R u48 Z2333 48),Z3566⟩,⟨Z577,Z1560,Z2692,Z3821⟩,⟨Z845,Z1840,Z2850,Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),Z2158,Z3352⟩,⟨(R u26 Z431 26),(R (R Z1427 u90 90) u96 96),Z2424,Z3615⟩,⟨Z622,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2729,Z3882⟩,⟨Z907,(R (R Z1900 u69 69) u97 97),Z2908,Z3978⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4120,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R (R Z2222 u105 105) u123 123),Z3417⟩,⟨Z484,Z1468,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3708⟩,⟨(R u70 Z677 70),Z1749,(R u126 Z2781 126),Z3910⟩,⟨Z963,(R u70 Z1946 70),Z3098,Z4004⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4157,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1215 u96 96),(R u41 Z2281 41),Z3501⟩,⟨Z521,(R (R Z1528 u90 90) u96 96),Z2632,Z3763⟩,⟨(R u71 Z730 71),Z1800,(R Z2831 u56 56),Z3933⟩,⟨Z1003,(R u71 Z1999 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4068,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u6 Z1074 6),(R u57 (R u41 Z2076 41) 57),Z3318⟩,⟨(R u41 (R u1 Z377 1) 41),(R Z1370 u123 123),Z2360,Z3572⟩,⟨Z583,Z1575,(R Z2696 u114 114),Z3858⟩,⟨(R u50 (R u26 Z854 26) 50),Z1848,Z2858,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R (R Z2167 u105 105) u122 122),Z3375⟩,⟨(R u26 Z440 26),(R (R Z1450 u25 25) u61 61),(R Z2430 u112 112),Z3620⟩,⟨Z633,Z1693,Z2739,Z3886⟩,⟨Z923,(R u6 Z1918 6),(R u121 Z2943 121),Z3982⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4127,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1155 71),Z2257,Z3432⟩,⟨Z496,(R Z1479 u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩,⟨(R u7 Z688 7),Z1760,(R u126 Z2788 126),Z3917⟩,⟨Z982,(R u70 Z1951 70),(R (R Z3102 u122 122) u123 123),(R Z4008 u56 56)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4162 u56 56),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1263 u81 81) u90 90),Z2304,Z3515⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1537 32),(R Z2642 u123 123),Z3780⟩,⟨(R u48 Z746 48),(R (R Z1823 u44 44) u52 52),Z2836,Z3940⟩,⟨Z1019,(R u71 Z2004 71),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4074,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R u57 (R u41 Z2083 41) 57),Z3323⟩,⟨(R u65 Z402 65),(R Z1374 u123 123),(R u126 Z2365 126),Z3578⟩,⟨(R Z601 u5 5),(R Z1581 u96 96),Z2703,Z3862⟩,⟨(R u50 (R u26 Z863 26) 50),Z1860,Z2890,Z3968⟩⟩,⟨⟨⟨Z162,(R Z4109 u56 56),Z162,Z162⟩,(R u7 Z1127 7),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3382⟩,⟨Z460,(R (R Z1454 u25 25) u61 61),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3654⟩,⟨(R u6 Z650 6),(R u50 Z1707 50),(R Z2748 u125 125),Z3900⟩,⟨Z942,(R u6 Z1924 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4134,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1174 32),Z2264,Z3441⟩,⟨Z504,(R u32 Z1483 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3735⟩,⟨(R u7 Z703 7),Z1778,Z2806,Z3921⟩,⟨Z991,(R u7 Z1968 7),(R u126 Z3200 126),Z4014⟩⟩,⟨⟨Z315,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R (R Z2323 u105 105) u125 125),Z3524⟩,⟨Z556,(R u32 Z1541 32),Z2678,Z3786⟩,⟨(R u48 (R u32 Z758 32) 48),Z1828,Z2840,Z3944⟩,⟨(R Z1028 u5 5),(R u48 Z2016 48),Z3257,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4080,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),Z2135,Z3337⟩,⟨(R Z417 u105 105),Z1421,Z2419,Z3596⟩,⟨Z613,(R u32 Z1590 32),(R (R Z2722 u49 49) u61 61),Z3868⟩,⟨Z900,Z1880,Z2900,(R Z3972 u56 56)⟩⟩,⟨⟨⟨Z188,Z4114,Z188,Z188⟩,(R u71 Z1139 71),(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨Z474,Z1460,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3689⟩,⟨(R u70 Z667 70),(R (R Z1742 u97 97) u114 114),Z2753,Z3904⟩,⟨Z951,(R u70 Z1938 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4139,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1202,(R Z2272 u112 112),Z3477⟩,⟨Z512,(R u32 (R u26 Z1492 26) 32),Z2621,Z3758⟩,⟨(R u71 Z723 71),(R Z1795 u97 97),Z2820,Z3929⟩,⟨Z999,(R u71 Z1991 71),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4020⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R Z2328 u105 105) u125 125),Z3548⟩,⟨Z563,Z1546,Z2682,Z3806⟩,⟨(R u1 Z795 1),Z1834,Z2845,Z3950⟩,⟨Z1045,Z2049,(R Z3261 u125 125),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1060 6),(R u57 (R u41 Z2070 41) 57),(R u126 Z3301 126)⟩,⟨Z368,Z1350,(R u48 Z2340 48),Z3568⟩,⟨Z578,Z1571,Z2693,Z3823⟩,⟨(R u26 Z847 26),Z1842,Z2855,Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z2161,Z3353⟩,⟨(R u26 Z433 26),Z1428,Z2425,Z3616⟩,⟨Z625,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2732,Z3883⟩,⟨Z913,(R (R Z1901 u69 69) u97 97),Z2909,Z3979⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4122,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),Z2251,Z3424⟩,⟨Z490,(R Z1476 u125 125),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3710⟩,⟨(R u70 Z679 70),Z1751,Z2782,Z3911⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1947 70),(R (R Z3099 u122 122) u123 123),Z4005⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4158 u56 56),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1255 121),(R u41 Z2283 41),Z3509⟩,⟨Z522,Z1534,Z2636,Z3775⟩,⟨(R u71 Z732 71),Z1803,Z2833,Z3934⟩,⟨Z1004,(R u71 Z2000 71),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u6 Z1076 6),(R u57 (R u41 Z2078 41) 57),Z3319⟩,⟨(R u41 (R u1 Z383 1) 41),(R Z1371 u123 123),(R u126 Z2361 126),Z3574⟩,⟨Z590,Z1576,(R Z2697 u114 114),Z3859⟩,⟨(R u26 Z856 26),Z1849,Z2886,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4104,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),(R (R Z2168 u105 105) u122 122),Z3376⟩,⟨Z443,(R (R Z1451 u25 25) u61 61),(R Z2431 u112 112),Z3632⟩,⟨(R u6 Z635 6),(R u50 Z1696 50),Z2742,Z3896⟩,⟨Z929,(R u6 Z1920 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4128 u56 56),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),Z2258,Z3433⟩,⟨Z500,(R Z1480 u125 125),Z2594,Z3716⟩,⟨(R u7 Z691 7),Z1763,(R u126 Z2793 126),Z3918⟩,⟨Z985,Z1952,(R Z3103 u123 123),Z4009⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4164 u56 56),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1286 26),Z2306,Z3519⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 Z1538 32),(R Z2644 u123 123),Z3782⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1824 u44 44) u52 52),Z2837,Z3941⟩,⟨Z1022,Z2005,Z3245,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4076,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),Z2117,Z3331⟩,⟨(R u65 Z405 65),Z1409,(R u126 Z2372 126),Z3579⟩,⟨(R Z602 u5 5),(R Z1584 u96 96),Z2704,Z3863⟩,⟨(R (R (R Z895 u81 81) u90 90) u114 114),Z1866,Z2896,Z3969⟩⟩,⟨⟨⟨Z163,Z4110,Z163,Z163⟩,(R u7 Z1129 7),Z2201,Z3384⟩,⟨(R Z468 u90 90),Z1456,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3656⟩,⟨(R u6 Z651 6),(R u50 Z1710 50),(R Z2750 u125 125),Z3901⟩,⟨(R Z945 u81 81),(R u6 Z1925 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4135,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1186 u56 56),Z2265,Z3443⟩,⟨Z506,(R u32 Z1484 32),(R (R Z2617 u49 49) u52 52),Z3742⟩,⟨(R u71 Z717 71),Z1780,Z2817,Z3922⟩,⟨Z992,(R u7 Z1971 7),(R u126 Z3204 126),Z4015⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R Z2325 u105 105) u125 125),Z3536⟩,⟨Z557,(R u32 Z1543 32),Z2679,Z3787⟩,⟨(R (R Z789 u96 96) u112 112),Z1830,Z2841,Z3945⟩,⟨Z1032,(R u48 Z2022 48),(R (R Z3258 u123 123) u125 125),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4081,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨Z421,(R (R Z1422 u90 90) u96 96),Z2420,Z3611⟩,⟨Z616,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2725 u49 49) u61 61),Z3875⟩,⟨Z902,Z1881,Z2902,Z3973⟩⟩,⟨⟨⟨Z189,Z4117,Z189,Z189⟩,(R u71 Z1142 71),(R (R Z2219 u105 105) u123 123),Z3412⟩,⟨Z477,Z1462,(R u121 Z2525 121),Z3690⟩,⟨(R u70 Z668 70),(R (R Z1743 u97 97) u114 114),(R u50 Z2759 50),Z3905⟩,⟨Z952,(R u70 Z1940 70),Z3095,Z3997⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4153,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1210 u96 96),(R Z2274 u112 112),Z3479⟩,⟨Z513,(R u32 (R u26 Z1493 26) 32),Z2623,Z3759⟩,⟨(R u71 Z726 71),(R Z1796 u97 97),Z2821,Z3930⟩,⟨Z1000,(R u71 Z1993 71),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4021⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1345 u25 25) u28 28) u59 59),Z2329,Z3550⟩,⟨Z569,Z1547,Z2683,Z3810⟩,⟨(R u1 Z798 1),Z1835,Z2846,Z3951⟩,⟨(R (R Z1051 u69 69) u81 81),(R Z2059 u112 112),(R (R Z3263 u123 123) u125 125),(R Z4044 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),(R u57 (R u41 Z2072 41) 57),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u1 Z370 1),Z1354,(R u48 Z2342 48),Z3569⟩,⟨Z579,Z1572,(R Z2694 u114 114),Z3830⟩,⟨(R u50 Z849 50),Z1843,Z2856,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R (R Z2164 u105 105) u122 122),Z3372⟩,⟨Z434,Z1436,Z2427,Z3618⟩,⟨(R Z627 u69 69),(R u1 Z1644 1),Z2733,Z3884⟩,⟨Z916,Z1905,Z2910,Z3980⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4123,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),Z2252,Z3425⟩,⟨Z493,(R Z1477 u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨Z682,Z1752,Z2783,Z3912⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1949 70),(R (R Z3100 u122 122) u123 123),Z4006⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4159,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1258 121),(R u41 Z2294 41),Z3510⟩,⟨Z527,(R u32 Z1535 32),Z2639,Z3776⟩,⟨Z735,Z1812,Z2834,Z3937⟩,⟨Z1013,(R u71 Z2002 71),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4028 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4072,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),(R u57 (R u41 Z2080 41) 57),Z3320⟩,⟨(R u65 Z396 65),(R Z1372 u123 123),Z2362,Z3575⟩,⟨Z596,Z1578,(R Z2699 u114 114),Z3860⟩,⟨(R u50 Z858 50),Z1850,Z2888,Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),(R Z2169 u122 122),Z3378⟩,⟨Z451,(R Z1452 u61 61),(R Z2432 u112 112),Z3641⟩,⟨(R u6 Z638 6),(R u50 Z1701 50),Z2745,Z3897⟩,⟨Z931,(R u6 Z1921 6),Z3052,Z3988⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4129,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1158,Z2259,Z3434⟩,⟨Z501,Z1481,Z2613,Z3722⟩,⟨(R u7 Z694 7),Z1769,(R u126 Z2794 126),Z3919⟩,⟨Z986,Z1958,(R u126 Z3198 126),Z4010⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4166,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),Z2311,Z3521⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1539 32),(R Z2645 u123 123),Z3783⟩,⟨(R u48 Z752 48),(R (R Z1825 u44 44) u52 52),Z2838,Z3942⟩,⟨(R Z1025 u5 5),Z2011,Z3246,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4078,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),(R u41 Z2124 41),Z3333⟩,⟨(R u65 Z408 65),Z1410,(R u126 Z2374 126),Z3589⟩,⟨Z607,(R Z1585 u96 96),Z2710,Z3864⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),Z1869,Z2897,Z3970⟩⟩,⟨⟨⟨Z164,Z4112,Z164,Z164⟩,(R u7 Z1130 7),Z2203,Z3385⟩,⟨Z469,Z1457,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3665⟩,⟨(R u6 Z653 6),Z1715,(R Z2751 u125 125),Z3902⟩,⟨(R Z947 u81 81),Z1926,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3994⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4136 u56 56),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1190,Z2269,Z3445⟩,⟨Z507,(R u26 Z1486 26),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3746⟩,⟨(R u71 Z720 71),Z1789,Z2818,Z3927⟩,⟨Z994,(R u7 Z1974 7),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4017⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2326 u125 125),Z3545⟩,⟨Z561,(R u32 Z1544 32),Z2680,Z3789⟩,⟨(R (R Z790 u96 96) u112 112),Z1832,Z2843,Z3946⟩,⟨Z1034,(R Z2034 u56 56),(R (R Z3259 u123 123) u125 125),Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,Z4084,Z88,Z88⟩,(R u70 Z1100 70),Z2154,Z3341⟩,⟨(R u26 Z424 26),(R (R Z1423 u90 90) u96 96),Z2421,Z3613⟩,⟨Z618,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2726 u49 49) u61 61),Z3880⟩,⟨Z903,Z1886,Z2906,Z3974⟩⟩,⟨⟨⟨Z190,Z4118,Z190,Z190⟩,(R u71 Z1144 71),(R (R Z2220 u105 105) u123 123),Z3413⟩,⟨Z480,Z1465,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3696⟩,⟨(R u70 Z670 70),(R (R Z1744 u97 97) u114 114),(R u50 Z2760 50),Z3906⟩,⟨Z954,(R u70 Z1941 70),Z3096,Z3998⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4154 u56 56),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1213 u96 96),(R Z2275 u112 112),Z3486⟩,⟨Z516,(R u126 Z1516 126),Z2624,Z3760⟩,⟨(R u71 Z727 71),(R Z1798 u97 97),Z2823,(R Z3931 u56 56)⟩,⟨Z1001,(R u71 Z1994 71),Z3211,Z4022⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z1346 u25 25) u28 28) u59 59),(R u48 Z2330 48),Z3563⟩,⟨Z574,Z1550,Z2690,Z3816⟩,⟨(R u1 Z804 1),Z1836,Z2847,Z3952⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z2061 u112 112),(R u126 Z3291 126),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
