import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2170242 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (lf 56628003266595) (lf 6912794691) (lf 13355938164705535475786)) (node (node (lf 1302673) (lf 3506559) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 14832738501) (lf 8855513644349823500462)) (node (node (lf 819738705199775878) (lf 10201735192) (lf 819738705199775878) (lf 819738705199775878)) (lf 1482805) (lf 6376022087) (lf 140203706269886)) (node (node (lf 4228112411) (lf 131953610063926) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 122610177917086) (lf 3162407))) (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (lf 8486322024707295297670) (lf 1477224663142154248) (lf 62129722712109)) (node (node (lf 1319057) (lf 12482723845) (lf 1319057) (lf 1319057)) (lf 91277957943850287122169894) (lf 14027448519) (lf 141303419347177)) (node (node (lf 119307817394313) (lf 15436226662) (lf 119307817394313) (lf 119307817394313)) (lf 31339772698647) (lf 1794139) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 136352864600136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833759) (lf 6913024067) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 58829979607107) (lf 62129856929871)) (node (node (lf 12013756563) (lf 17046683653) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 62127843418185) (lf 15168323762)) (node (node (lf 102814874558611) (lf 126454038577176) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 1810525) (lf 3293453)) (node (node (lf 87650737709102135901454371) (lf 139653412798566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644342851) (lf 61029808365639) (lf 3440955))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 129205167038635) (lf 5167996997) (lf 132507192090855)) (node (node (lf 6641530511650192507012) (lf 13422878792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 14698586323) (lf 2097372)) (node (node (lf 6241394717) (lf 100067638165556) (lf 6241394717) (lf 6241394717)) (lf 11584834533905444192282) (lf 6376087583) (lf 3408153)) (node (lf 3557138469) (lf 5167980613) (lf 136905372803303) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 127007083520195) (lf 13355938164155175485482)) (node (node (lf 1433735) (lf 139269) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 1695823) (lf 1974385)) (node (node (lf 18143619768341) (lf 12080783412) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 1540282755110715414) (lf 141304358969585)) (node (node (lf 6375858207) (lf 14228602938) (lf 6375858207) (lf 6375858207)) (lf 12819325111) (lf 6376005665) (lf 3375401))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (lf 31339370061863) (lf 128107132035269) (lf 7584194605)) (node (node (lf 1543675923) (lf 1736709) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14966972619) (lf 9445818464107210014896)) (node (node (lf 972861642219094152) (lf 16107315312) (lf 972861642219094152) (lf 972861642219094152)) (lf 11437260579666835849238) (lf 12765561280206010400794) (lf 3449251)) (node (node (lf 2214830105) (lf 15705210986) (lf 2214830105) (lf 2214830105)) (lf 17248542881) (lf 15504007363) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044928033423917192) (lf 129206509478091) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 1105937) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 114912858317001) (lf 25233924152)) (node (node (lf 120409073901723) (lf 139648178307096) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 121510733455565) (lf 3244303)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (lf 6644392003) (lf 1612349146650951718) (lf 3244349))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (lf 1053937981860438178) (lf 6241787981) (lf 132507192058031)) (node (node (lf 1677910035) (lf 14630838362) (lf 1677910035) (lf 1677910035)) (lf 3959840787) (lf 14698569875) (lf 69826438225983)) (node (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (lf 104466155454634) (lf 8523604047) (lf 3522841)) (node (lf 99517413499043) (lf 117111747322053) (lf 136904835915945) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 1035937878814244998) (lf 130307900137643)) (node (node (lf 1695919) (lf 10200743941) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 7449747535) (lf 1657386792662171696)) (node (node (lf 10330428900450345598984) (lf 12483436602) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 99517816152213) (lf 136903762026697) (lf 2105593)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (lf 12819292335) (lf 193520355377184) (lf 3506473))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (lf 10920724715757726105608) (lf 8560226109437932765320) (lf 15906726093)) (node (node (lf 5570224147) (lf 15435874309) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 16040845519) (lf 9445818463007429755056)) (node (node (lf 50031738724379) (lf 17046839422) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 121510733439179) (lf 3383707)) (node (node (lf 10805813401) (lf 126458467762266) (lf 10805813401) (lf 10805813401)) (lf 17181425824) (lf 1053968771877191842) (lf 3506485))) (node (node (node (lf 368657) (lf 3457393) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 120410416439491) (lf 61030076833871)) (node (node (lf 117108257235091) (lf 11274616839) (lf 117108257235091) (lf 117108257235091)) (lf 16174686381) (lf 1080978823360118928) (lf 140754200363224)) (node (node (lf 981886983818403986) (lf 109962437656616) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 14832853149) (lf 3391763)) (node (lf 8338730055520019054755) (lf 15235326147) (lf 131407277777063) (lf 3309887))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703019) (lf 7315628109) (lf 131407411994831)) (node (node (lf 2080563219) (lf 15704580202) (lf 2080563219) (lf 2080563219)) (lf 12148170915) (lf 117112149942421) (lf 1720444884026638398)) (node (node (lf 14832378013) (lf 136351522422836) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 6376087583) (lf 3178785)) (node (lf 810742502000967812) (lf 954875284410613892) (lf 132506789159081) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 40136939708425) (lf 1062978719843958954)) (node (node (lf 270353) (lf 12080021509) (lf 270353) (lf 270353)) (lf 4228243499) (lf 6375989319) (lf 1657386792527724592)) (node (node (lf 119307817394327) (lf 1736849) (lf 119307817394327) (lf 119307817394327)) (lf 99517749035156) (lf 136354006204616) (lf 3187075)) (node (node (lf 14966579355) (lf 119860189937736) (lf 14966579355) (lf 14966579355)) (lf 17114325151) (lf 876643) (lf 3309867))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (lf 128104447402149) (lf 1663051) (lf 1080994218401956012)) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 5436465225) (lf 203416228479026)) (node (node (lf 10404368998033204142098) (lf 102264782405656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 999920078253867162) (lf 3178765)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (lf 1597507) (lf 195719646969892) (lf 3424567))) (node (node (node (lf 630813) (lf 3391859) (lf 630813) (lf 630813)) (lf 102816082665643) (lf 981897982156300482) (lf 69826438291535)) (node (node (lf 99516339658901) (lf 12214919222) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 680003) (lf 140754200363224)) (node (node (lf 4093878299) (lf 128654135607336) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 1826911) (lf 3277077)) (node (lf 3557072931) (lf 8338874188302428700867) (lf 1071984270166999206) (lf 3195205))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (lf 7315267629) (lf 15906480331) (lf 140203773452495)) (node (node (lf 87421443301523) (lf 16644104312) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 990910679573217428) (lf 140754603065566)) (node (node (lf 2214846487) (lf 14228570166) (lf 2214846487) (lf 2214846487)) (lf 34638576148527) (lf 8523603999) (lf 3293473)) (node (lf 56627600613411) (lf 5302198343) (lf 1080992019110232232) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (lf 56628540137507) (lf 6912860231) (lf 13355938164705535475754)) (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 15906480325) (lf 9372026984762365821102)) (node (node (lf 819742003801809030) (lf 11274616849) (lf 819742003801809030) (lf 819742003801809030)) (lf 31339638579237) (lf 5570617367) (lf 17249067257)) (node (node (lf 6375596059) (lf 136351656640566) (lf 6375596059) (lf 6375596059)) (lf 69823216672815) (lf 139652943790238) (lf 3211559))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (lf 1384489) (lf 1477224663142137864) (lf 7315742797)) (node (node (lf 1450129) (lf 12483338298) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 14966989007) (lf 132507057856689)) (node (node (lf 720660063086346376) (lf 15704342545) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3326211)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 9371806279240076607646) (lf 6913024035) (lf 3309873))) (node (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447385737) (lf 12175256455500821782594) (lf 62129856929839)) (node (node (lf 14161240211) (lf 17046741118) (lf 14161240211) (lf 14161240211)) (lf 11215841098488869093392) (lf 7583965261) (lf 2039929)) (node (node (lf 120407060603027) (lf 128653061865496) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 6241869901) (lf 3326221)) (node (node (lf 11208532131) (lf 131957099724906) (lf 11208532131) (lf 11208532131)) (lf 5033746499) (lf 1612349146651181126) (lf 3522875))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 6241755211) (lf 140203907735787)) (node (node (lf 7822122132367603810436) (lf 1736711) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 14295916739) (lf 17181802716)) (node (node (lf 4093878293) (lf 102266661453876) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 778319) (lf 3424537)) (node (lf 88253503491431971867082756) (lf 11953832472922519257092) (lf 132506789404873) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 127007486189767) (lf 131407546245323)) (node (node (lf 1695879) (lf 1187845) (lf 1695879) (lf 1695879)) (lf 1062946280693907620) (lf 5436465227) (lf 62129856946257)) (node (node (lf 18143619768329) (lf 12214255633) (lf 18143619768329) (lf 18143619768329)) (lf 11363446580124630417428) (lf 188022797254678) (lf 17249067257)) (node (node (lf 86441664369572614550798358) (lf 119859250413626) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325103) (lf 193520355475536) (lf 3408169))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 26940786647049) (lf 128107668906181) (lf 13429734148749316948012)) (node (node (lf 1812111379) (lf 1736837) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 16040714443) (lf 8892402629997261095088)) (node (node (lf 972865490711134344) (lf 16643981329) (lf 972865490711134344) (lf 972865490711134344)) (lf 11437260579116744491030) (lf 12765570287405265141786) (lf 3482023)) (node (node (lf 10625473221738958618640) (lf 16107864176) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17248428193) (lf 15504007331) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044931881915957384) (lf 120410282221763) (lf 69826572574799)) (node (node (lf 10182728842672787832836) (lf 1187975) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702701) (lf 132505178595529) (lf 25233924152)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 14832853205) (lf 3260687)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 13356277955) (lf 13208364209366475784230) (lf 3277117))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 1053944578930204834) (lf 7315529805) (lf 140203907735759)) (node (node (lf 30238650343447) (lf 15435874311) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 981901281160872082) (lf 210015244632158)) (node (node (lf 10537361557) (lf 126455917625396) (lf 10537361557) (lf 10537361557)) (lf 104466155454618) (lf 8523603999) (lf 3162395)) (node (lf 99517413531813) (lf 7822338331541218279556) (lf 128108608430249) (lf 3424585)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1035941177349128326) (lf 1071986469458690250)) (node (node (lf 927837191354318982) (lf 10201636888) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 10330428900450345582600) (lf 13422362641) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148162724) (lf 119311307448473) (lf 2105585)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (lf 12819292319) (lf 193520221159456) (lf 3522857))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (lf 10920724719606218129416) (lf 8560262138234951729288) (lf 15906726061)) (node (node (lf 3422773267) (lf 15436128358) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 8781650092566125297862) (lf 811091)) (node (node (lf 50031738740763) (lf 92369177608216) (lf 50031738740763) (lf 50031738740763)) (lf 104465887019174) (lf 121510733439131) (lf 3178761)) (node (node (lf 725166411895472272) (lf 128657491050586) (lf 725166411895472272) (lf 725166411895472272)) (lf 140750240481440) (lf 7315431461) (lf 3522869))) (node (node (node (lf 630801) (lf 3482023) (lf 630801) (lf 630801)) (lf 58827831894059) (lf 129206509461699) (lf 61030076833839)) (node (node (lf 99516339626131) (lf 11275395112) (lf 99516339626131) (lf 99516339626131)) (lf 16174686377) (lf 1080978823225868432) (lf 17181909224)) (node (node (lf 981886983952621714) (lf 14228455464) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638710399019) (lf 14832804045) (lf 3178773)) (node (lf 1351717) (lf 13624729795) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 3020251173) (lf 14027432139) (lf 131407411994799)) (node (node (lf 3691175955) (lf 16107044871) (lf 3691175955) (lf 3691175955)) (lf 12148170899) (lf 121510599237781) (lf 1720444884026638398)) (node (node (lf 14832345237) (lf 139650057355316) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 69825364451407) (lf 3211553)) (node (lf 1368103) (lf 954875284611965060) (lf 136904835670185) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 44535120437257) (lf 1071985919098699946)) (node (node (lf 401425) (lf 12080685108) (lf 401425) (lf 401425)) (lf 4228243495) (lf 7449731143) (lf 132507192107185)) (node (node (lf 88520954912905) (lf 14630469649) (lf 88520954912905) (lf 88520954912905)) (lf 12148048020) (lf 119311240331416) (lf 3195139)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 140200551866551) (lf 811075) (lf 3457327))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 128104984289447) (lf 50032947060803) (lf 1957999)) (node (node (lf 12013707411) (lf 16107217008) (lf 12013707411) (lf 12013707411)) (lf 26941189365801) (lf 62127843434569) (lf 1859795)) (node (node (lf 87421711769747) (lf 109961363914776) (lf 87421711769747) (lf 87421711769747)) (lf 855784546461073558) (lf 999920078253801626) (lf 3195149)) (node (node (lf 3422855203) (lf 128658296356966) (lf 3422855203) (lf 3422855203)) (lf 4765294659) (lf 1603340847549022244) (lf 3506487))) (node (node (node (lf 630829) (lf 3424627) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 1053955576194228418) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 12482723847) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 679955) (lf 17248919773)) (node (node (lf 6241361947) (lf 131952670539816) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051498) (lf 778331) (lf 3162391)) (node (lf 29140078370853) (lf 1613893) (lf 1044962122311188646) (lf 3227973))) (node (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (lf 4094009381) (lf 14027432133) (lf 140203773452463)) (node (node (lf 100615582834835) (lf 17046683655) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 972894631594852500) (lf 140754603065534)) (node (node (lf 4228128799) (lf 119858981978166) (lf 4228128799) (lf 4228128799)) (lf 34638576148511) (lf 140202699612367) (lf 3457315)) (node (lf 30239724216359) (lf 56630151028807) (lf 1117024664621220008) (lf 3359063))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 98531217785703672605851654) (lf 13355938164705535279146)) (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 15906611405) (lf 9372026984762097385646)) (node (node (lf 819742003734659206) (lf 11275477032) (lf 819742003734659206) (lf 819742003734659206)) (lf 33538930286629) (lf 6375923735) (lf 17249067249)) (node (node (lf 4228112407) (lf 139650191573046) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 139652943691934) (lf 3227943))) (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (lf 26940786663461) (lf 128106595147973) (lf 7315742765)) (node (node (lf 1712273) (lf 13422362629) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 16040730831) (lf 141303419347153)) (node (node (lf 7969714099905612644488) (lf 15704662122) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579666835947542) (lf 12765570287955625000986) (lf 3350935)) (node (node (lf 2214846493) (lf 14631469146) (lf 2214846493) (lf 2214846493)) (lf 12819243169) (lf 7181459523) (lf 3326257))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 792726454291169416) (lf 12175328513094859710530) (lf 69826572574823)) (node (node (lf 1220629) (lf 139271) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 7583965257) (lf 3080313)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 6241869853) (lf 3162383)) (node (node (lf 11476967587) (lf 136355146301546) (lf 11476967587) (lf 11476967587)) (lf 5570617411) (lf 1612349146651181094) (lf 3178813))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 7315497035) (lf 140203907735783)) (node (node (lf 1237015) (lf 1736839) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 14295916691) (lf 1933532)) (node (node (lf 6241361941) (lf 109963242962996) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 1040479) (lf 3473689)) (node (lf 95119098552483) (lf 112713432342723) (lf 132506789404841) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 127007486173379) (lf 131407546245291)) (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 5436465223) (lf 62129722499121)) (node (node (lf 10330428900450345598996) (lf 12215001142) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 188021991850006) (lf 17249067249)) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (lf 12819325087) (lf 193520355475488) (lf 3424553))) (node (node (node (lf 1105927) (lf 3506533) (lf 1105927) (lf 1105927)) (lf 10920724719606218145828) (lf 8560262142083443769540) (lf 16175177963)) (node (node (lf 5570207763) (lf 14630469637) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 972865490711117960) (lf 16644186232) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642841239) (lf 122610379350219) (lf 3514795)) (node (node (lf 10805829789) (lf 16644735096) (lf 10805829789) (lf 10805829789)) (lf 12752126112) (lf 15772442819) (lf 3424565))) (node (node (node (lf 7379454313395251101828) (lf 3408241) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044931881915941000) (lf 129206375243971) (lf 69826572574767)) (node (node (lf 10182836931262867980292) (lf 10200743943) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879702697) (lf 132505178579145) (lf 25233924152)) (node (node (lf 837756402579759250) (lf 100066832859176) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 121510733455517) (lf 3293455)) (node (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (lf 13624713411) (lf 128108608643239) (lf 3309885))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 1053944579064422562) (lf 6241755205) (lf 140203907735727)) (node (node (lf 2080579607) (lf 15436144742) (lf 2080579607) (lf 2080579607)) (lf 12282405043) (lf 121510599237843) (lf 210015244632126)) (node (node (lf 14832345243) (lf 128654940913716) (lf 14832345243) (lf 14832345243)) (lf 104466155389082) (lf 6376087631) (lf 3195163)) (node (lf 774711505958748292) (lf 918844288368394372) (lf 136905372803273) (lf 3457353)))) (node (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 1646665) (lf 1071986469458690218)) (node (node (lf 1187857) (lf 11274616837) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 6375989323) (lf 13577312605488510795824)) (node (node (lf 88520954929301) (lf 13422960712) (lf 88520954929301) (lf 88520954929301)) (lf 12148162708) (lf 136903762026649) (lf 17249018097)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 17114325175) (lf 1859683) (lf 3162411))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 8560262142083443769480) (lf 16175177933)) (node (node (lf 82814444134824463330082835) (lf 15704342533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 1712209) (lf 811059)) (node (node (lf 50031738707987) (lf 98966247473176) (lf 50031738707987) (lf 50031738707987)) (lf 104465887019158) (lf 121510733373595) (lf 3227913)) (node (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (lf 140750240481440) (lf 195720318304324) (lf 3359031))) (node (node (node (lf 368645) (lf 3506545) (lf 368645) (lf 368645)) (lf 58827831861283) (lf 129207314800843) (lf 69826438324303)) (node (node (lf 117108525670547) (lf 12080021511) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 1728595) (lf 17181909208)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 14832803997) (lf 3195157)) (node (lf 29139809902627) (lf 14161600707) (lf 131407143526599) (lf 3547567))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (lf 3288703013) (lf 13758980293) (lf 140203773485263)) (node (node (lf 3691241495) (lf 16107233392) (lf 3691241495) (lf 3691241495)) (lf 12550856883) (lf 121510330671253) (lf 141304358887647)) (node (node (lf 990879889489084564) (lf 102266795671606) (lf 990879889489084564) (lf 990879889489084564)) (lf 1423171021246398492) (lf 69825364451359) (lf 3244321)) (node (lf 25841275035683) (lf 1630279) (lf 1117024664621465800) (lf 3244363)))) (node (node (node (node (lf 73733) (lf 3440993) (lf 73733) (lf 73733)) (lf 6715398561535624495238) (lf 1477224663142154308) (lf 1941613)) (node (node (lf 663569) (lf 12214255621) (lf 663569) (lf 663569)) (lf 7449468967) (lf 7449862223) (lf 141303419363561)) (node (node (lf 119307817394325) (lf 14630920282) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 136354006204568) (lf 3219847)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 811043) (lf 3178801))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (lf 128104447402121) (lf 58829979623499) (lf 62129856929895)) (node (node (lf 14161191059) (lf 16643981317) (lf 14161191059) (lf 14161191059)) (lf 62125695688749) (lf 7583965263) (lf 1859763)) (node (node (lf 102815008792731) (lf 14228324376) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 990912328639266970) (lf 3244301)) (node (node (lf 2886000675) (lf 131956831289446) (lf 2886000675) (lf 2886000675)) (lf 5033730115) (lf 195720318058532) (lf 3522871))) (node (node (node (lf 9887797121271134814212) (lf 3473779) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102815948431523) (lf 1053962173398221003) (lf 110620845065368920025317422)) (node (node (lf 117110136316053) (lf 12483354682) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 6107586627) (lf 17181802716)) (node (node (lf 2214830101) (lf 136350717116456) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 6376087631) (lf 3277079)) (node (lf 3020234789) (lf 4899512387) (lf 1071984270166769830) (lf 3342661))) (node (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (lf 7315365933) (lf 14832771277) (lf 9372026984762366017742)) (node (node (lf 100615985504407) (lf 17046757502) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 990909030104334484) (lf 140754602934462)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (lf 69823216705591) (lf 140202699612319) (lf 3522851)) (node (lf 56628003282983) (lf 6912811079) (lf 1925227) (lf 3408215))))) (node (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 113812943986883) (lf 13355929156955920744490)) (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 8707854109071898132676) (lf 9372022478413690945710)) (node (node (lf 1253401) (lf 12080021521) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 188022797254726) (lf 2105599)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (lf 11732412989545260630046) (lf 6376104017) (lf 3309863))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (lf 22542605918217) (lf 128107668906183) (lf 7584194637)) (node (node (lf 1204243) (lf 13422862408) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 13893198023) (lf 141303419314353)) (node (node (lf 972865490711134356) (lf 16107044881) (lf 972865490711134356) (lf 972865490711134356)) (lf 11437233557518980268054) (lf 12765570287955624935450) (lf 3416479)) (node (node (lf 2214846489) (lf 15436775526) (lf 2214846489) (lf 2214846489)) (lf 17248542897) (lf 15772475619) (lf 3277107))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957412) (lf 113813212455107) (lf 62129856897103)) (node (node (lf 29138736029715) (lf 1187847) (lf 29138736029715) (lf 29138736029715)) (lf 11216124826914660876304) (lf 101553901283135817486237712) (lf 25233924152)) (node (node (lf 102815008776339) (lf 136349643374616) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 1567303803656044572) (lf 3211535)) (node (node (lf 12013838499) (lf 139653681234026) (lf 12013838499) (lf 12013838499)) (lf 6644359235) (lf 1612345298024710182) (lf 3195197))) (node (node (node (lf 1417349) (lf 3424633) (lf 1417349) (lf 1417349)) (lf 837765199746654370) (lf 5436448837) (lf 132507192058063)) (node (node (lf 30238247673875) (lf 14630469639) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 14698569923) (lf 2089087)) (node (node (lf 6241624093) (lf 14228553780) (lf 6241624093) (lf 6241624093)) (lf 102816351084699) (lf 778271) (lf 3490073)) (node (lf 99517145063587) (lf 117111478853827) (lf 136904835915977) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 927851487757353094) (lf 130307900334251)) (node (node (lf 1695903) (lf 1187973) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 6376005711) (lf 1657386792662171728)) (node (node (lf 10330428896601853558792) (lf 12482723857) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608667668) (lf 188022797156374) (lf 17249018097)) (node (node (lf 10805829783) (lf 128655343566906) (lf 10805829783) (lf 10805829783)) (lf 17114325179) (lf 1585318752055590944) (lf 3457321))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (lf 10920688686960707141640) (lf 7969930299079227113608) (lf 132507057873101)) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 17046683665) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 122610379350171) (lf 3547567)) (node (node (lf 10805829785) (lf 17047388286) (lf 10805829785) (lf 10805829785)) (lf 17181425840) (lf 15772442787) (lf 3473717))) (node (node (node (lf 237585) (lf 3441009) (lf 237585) (lf 237585)) (lf 1400875) (lf 129207314784459) (lf 69826438324327)) (node (node (lf 99516071190675) (lf 10201653272) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 941365585509941392) (lf 141303956185305)) (node (node (lf 981871590655615122) (lf 102265856147496) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 14832853197) (lf 3326223)) (node (lf 15235113123) (lf 14161584323) (lf 131407277777095) (lf 3277119))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 7315497029) (lf 140203773485287)) (node (node (lf 3691192343) (lf 15704342535) (lf 3691192343) (lf 3691192343)) (lf 12550840499) (lf 121510330785941) (lf 210015244501054)) (node (node (lf 10805813397) (lf 131953475846196) (lf 10805813397) (lf 10805813397)) (lf 102816283967642) (lf 8523604059) (lf 3490079)) (node (lf 810740302977712260) (lf 954873085387358340) (lf 136905372803241) (lf 3490121)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 44535120453701) (lf 1071986469458493610)) (node (node (lf 139273) (lf 11275378728) (lf 139273) (lf 139273)) (lf 3154468903) (lf 7449731147) (lf 1657386792661942320)) (node (node (lf 119307280507029) (lf 1736721) (lf 119307280507029) (lf 119307280507029)) (lf 99517749035156) (lf 136903761928345) (lf 3162371)) (node (node (lf 12819095707) (lf 14228717640) (lf 12819095707) (lf 12819095707)) (lf 17114325167) (lf 843875) (lf 3195179))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 92919941079177) (lf 8560262142083443753096) (lf 16175177901)) (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 5436465229) (lf 679987)) (node (node (lf 10404224882845128286226) (lf 100065759117336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 100617260679318) (lf 999920078253867210) (lf 3326217)) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (lf 17181311136) (lf 195720318304292) (lf 3408183))) (node (node (node (lf 368669) (lf 3359091) (lf 368669) (lf 368669)) (lf 10994520702001000833058) (lf 129207314768067) (lf 69826438324271)) (node (node (lf 117110136283283) (lf 12080701492) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 745555) (lf 16712007896)) (node (node (lf 2214830107) (lf 126455112319016) (lf 2214830107) (lf 2214830107)) (lf 34638576115755) (lf 995415378645057692) (lf 3227925)) (node (lf 2751766563) (lf 15235342531) (lf 1071984270166999238) (lf 3178821))) (node (node (node (lf 647185) (lf 3359103) (lf 647185) (lf 647185)) (lf 4094042157) (lf 14832738507) (lf 140203773485231)) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 990910679573217476) (lf 141304358756543)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 8523604047) (lf 3277089)) (node (lf 30239321546787) (lf 4899528771) (lf 1117024664621465768) (lf 3293515)))) (node (node (node (node (lf 172037) (lf 3473761) (lf 172037) (lf 172037)) (lf 8486285992611741450374) (lf 1477220814650114056) (lf 7584194667)) (node (node (lf 1187977) (lf 12214902838) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 14027448523) (lf 132507192074417)) (node (node (lf 119307280490633) (lf 15435874321) (lf 119307280490633) (lf 119307280490633)) (lf 34638441930775) (lf 136354006106264) (lf 3227907)) (node (node (lf 14966841503) (lf 131954818023496) (lf 14966841503) (lf 14966841503)) (lf 140200551833775) (lf 7181492323) (lf 3211569))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 58829979639883) (lf 69826572574827)) (node (node (lf 10403111059) (lf 16644087928) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 5436448841) (lf 1728691)) (node (node (lf 120407194837147) (lf 119856968712216) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 999919527894007962) (lf 3260685)) (node (node (lf 3422904355) (lf 136354877866086) (lf 3422904355) (lf 3422904355)) (lf 5570601027) (lf 1892455) (lf 3391803))) (node (node (node (lf 1286289) (lf 3506547) (lf 1286289) (lf 1286289)) (lf 129204227498147) (lf 5436448843) (lf 110621361574202983892762670)) (node (node (lf 117110136348821) (lf 13422362631) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 6107586579) (lf 2097388)) (node (node (lf 4093911069) (lf 139649252048936) (lf 4093911069) (lf 4093911069)) (lf 11584825526706189451290) (lf 8523604059) (lf 3375385)) (node (lf 3557105701) (lf 5167947843) (lf 1071983720075411622) (lf 3162439))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 15906513101) (lf 9372026984762366017710)) (node (node (lf 711652314142883974) (lf 10200743953) (lf 711652314142883974) (lf 711652314142883974)) (lf 6863008549520194945170) (lf 990910679573102740) (lf 1153061708313116862)) (node (node (lf 2080595991) (lf 128655075131446) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 139652943790286) (lf 3227941)) (node (lf 56628540153895) (lf 5302181955) (lf 61030211084363) (lf 3424599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273e0a6800700e1 0x184a4e8c2130bb5 0x218a4e9c3d1079a 0x1ae4363885710f2) (w 0x275e3a3807e93ab 0x1fc38d88730e8d 0x80c10289d9800a 0x277622883d893b7)) (q (w 0x27424efc37d0dd9 0xbbc1b549d18d7a 0x18cc318807093c3 0x279641885c293c7) (w 0x1cc44f3c8630d89 0x1ed24f5c7fb13d3 0x21c439c49ed90f2 0x144f7c05d0e2e))) (q (q (w 0x16b42d7801893e3 0x16b422b861893e7 0x27de38b800493eb 0x1cea4fcc63d0b89) (w 0x27ee02e873b8e3a 0x19d404947478e8e 0xbf400c49fd8cee 0x153c03849ff85f6)) (q (w 0x13a427380189403 0x140f089ee9407 0x279639889e493df 0x24a502c5a70d81) (w 0x1b7a503c57d0af6 0xc8a37ac60d0dea 0x3bc1924a0983fe 0x20ae395882a9417)))) (q (q (q (w 0x14e2506c14b0a71 0x20da507c36b033e 0x3cc4ed4a1190a6 0x21d44324a1381ea) (w 0x1b7250bc827142b 0x7cc0e84a1988f2 0x11e4141807083a3 0x28762cc86089437)) (q (w 0x20ea50fc2b50125 0x187c301483b90f2 0x12bc0494a218b32 0x12bc50f4a238cf6) (w 0x1fc443887d6943f 0x289614782568fe3 0x1c7438d859b0009 0x286623b8a18944f))) (q (q (w 0x20c2514c5970b6d 0x1c1c36f4a2b90f2 0x28be1768336945b 0x28563658a150f55) (w 0x141a518c6650d5d 0x28ce26b856d0806 0x28d645283fd083d 0x1d2451bc8610fc5)) (q (w 0x28ee38a86d29473 0x1ffc51ec86910f9 0x141c24e85c2947f 0x21ac3664a418806) (w 0xeda521c78f0e56 0x291615c81a30e22 0x291e010801f0615 0x218c3664a4985b6))))) (q (q (q (q (w 0x1ae2526c7311497 0xb6c1854a4f85ae 0x294e38886d294a3 0x21aa3c2c8610f09) (w 0x295e3f68a5590a6 0x209c52cc5970b71 0x1b2c4328a5b8e4e 0x170a52ec0230042)) (q (w 0x21a44274a5f87f6 0x28ac4314a6190ce 0x299643c887694c7 0x1b343768a6790c6) (w 0x20ac3d74a698c8a 0x29b638886d494d7 0x219443a87ab0615 0x299c3644a6f8d96))) (q (q (w 0x1ece39787b294e3 0xeda539ca15060d 0x29543c74a7585a6 0x29de521823094ab) (w 0x1bba53cc2ed0669 0x1c9c4194a7b8abe 0x29fe38586d294fb 0x1b4a540c6650df5)) (q (w 0x8c444a4a838bd2 0x2a1e395878e950b 0x22541fe82131161 0x212c3484a89883e) (w 0xcd2545c8770e62 0xb4c1da4a8d85ea 0x1cc443b86ee951f 0x2a4e32586ea9523)))) (q (q (q (w 0x2a56283849b0dd5 0x2a5e3648a670ddd 0x2a5a54cc4570a79 0xbd41b54a978aca) (w 0x1db6439876c9537 0x219a3b5c8710ed5 0xfa427b4a9d8e52 0x2a8651e86ec953f)) (q (w 0x21b4551c8230ecd 0x2a9e31b8070954b 0x1baa554c875104d 0x21d43d54a7194e2) (w 0x1cb443686c89557 0x742f98a84955b 0x12443754a858042 0x2abe2b485910923))) (q (q (w 0x2072558c3f50b85 0xac40494ab38e52 0x2ade5328818956b 0x294444c4ab98dd6) (w 0x2aee1098a2e94a3 0x1bb44f4c9e910ed 0x2afe33c86f8957b 0x1bba560caa90f15)) (q (w 0x2a244524ac38aca 0x7cc3698a850462 0x8c010801d145e 0x2a2610985d8950b) (w 0x1712546c3891519 0x22c2562c5970c8a 0x7454185f3146a 0x70c1894a358046)))))) (q (q (q (q (q (w 0x220c2df821f158f 0x108c34685bc9593 0x179c2f088a51172 0x22541178ac91162) (w 0x7cc1c886d3146a 0x741768a2f14f2 0x1f9c3c480230042 0x28d43694acb904a)) (q (w 0x22641a48895159b 0x171a567c7e71596 0x165c2e14ad18b2e 0xff456ac64515a7) (w 0x17bc45888a51172 0x2b5e3698a830be6 0x2a9a56cc39514f1 0x8452c46358c6a))) (q (q (w 0x1c9c4138adb8046 0x2b7645886c510ca 0x21dc39888250b71 0x2b86532882495bf) (w 0x1baa3c6c8690f19 0x1cbc3c94ae38cb2 0x1cc44188ad08e5f 0x15642c847939496)) (q (w 0xb641854ae5898a 0x2ba656d88b095cf 0x107a575c6bd0c29 0x21dc3f786ef0a0a) (w 0x1e243c887310e5a 0x1492282c023003a 0x29423c4c4d70ab6 0x1eac3c787ed150a)))) (q (q (q (w 0x1d843b287270e56 0x22923b0c021003e 0x2b2445885e70a0a 0x20c456b88950462) (w 0xe440f987311182 0xbb45658377072a 0x740108a79145e 0x227407287110da6)) (q (w 0x2914119450581de 0x1e2c3f48acd112a 0x7418587ab0e4e 0x228416d8021003e) (w 0x44c2828899151a 0x1c4454688a10ec2 0x7c07280ef113a 0x13142c84505803a))) (q (q (w 0x1d961bb8ac28ec3 0x21dc53c83951182 0x14143888acf0e62 0x1e3e07280ef113a) (w 0x2a0c3f48a5b1161 0x8c01086d3146a 0x1e3c44c8349112a 0x1d3a282c5050e22)) (q (w 0xc4a392c07f0e4a 0xb341d6474f85de 0x124624784908f1f 0x29ba3f4c21315b9) (w 0x1fbe010801f05b2 0x22965248a8d1141 0x167c51ac3fd0b85 0x29463b28a78948b))))) (q (q (q (q (w 0x1b24431873110ee 0x296c452889894b7 0x1b2443287270f56 0x1f1e43987c6914b) (w 0x1eac18582d70669 0x8400f88650e4e 0x1b241ca8a791132 0x22f407288a51182)) (q (w 0x1eae077889d0a0a 0xe1c3a588450f9d 0x1fa451747cf80fe 0xd3c1a688951132) (w 0x22f4077889d0f56 0x2092282c0e50a0a 0x145445447ab9456 0x229643c87fa8fd3))) (q (q (w 0x141a52dc8690ffd 0x21e44124a6f947e 0x2b2638888bc950b 0x141444887e90da9) (w 0xcda3f4c8bd1592 0x169c2eb4ac983e6 0x2b361be8ac29597 0x2af2567c55b0b19)) (q (w 0x2af620685df0c76 0x1b123f6c8530fd9 0x27a43774ad7953a 0x1b12576c56515bb) (w 0x932577c72710ca 0xd043f74af1859e 0x2bce50b86c48fdf 0x2a9a57ac2d3075d)))) (q (q (q (w 0x1baa553c171090a 0x102c2eb4af78c76 0x2bee1ca86fc95f3 0x2bf633584cb0d5d) (w 0x1b84500c5511401 0xfc257fc6df0c6e 0x12041f54b018902 0x2c0e109824a87d7)) (q (w 0x16644df86611389 0x155431a4b058b2e 0x1c4c583c6e10dbe 0x2c2e27085389613) (w 0x2c361e6847507e1 0x4d4220843d13e1 0x95429285230262 0x1ac44944b0f84a2))) (q (q (w 0x2c4e1fe85069623 0xda24fbc71913ed 0xd343644b1586ee 0x2c66362892c962f) (w 0x24a433285c31241 0x17258dc5990c3e 0x17ac2eb4b1d8e72 0x28c3828a30963f)) (q (w 0xff42e34a31814a 0x1bea590c24503e6 0x2841db4b23872a 0x3241844b258146) (w 0x193c3868930964f 0x218c39888310b8a 0x7cc367892d0d8a 0x28c04f8245049a))))))) (q (q (q (q (q (q (w 0x11942214b298b32 0x2c92304c6090c06 0x2ca60e989251652 0xb0a595c2d90649) (w 0x2cb614880950f3e 0x2cb438e87d907c5 0x1a441dd8467082e 0x213c2e285c30d1e)) (q (w 0x219c39887291062 0x88c44586c510c6 0x27c2f9824c8e3b 0x27944254b2d8146) (w 0x24541fe84c50d1e 0x9d438e49e5965a 0x219c394884f0d22 0x16d44f2892d0d8a))) (q (q (w 0x160238ec82703a6 0x18f438e49e58a96 0x166459489290c3e 0x3bc286471d924a) (w 0x2cb61fa850c9653 0xcac597c3770759 0x2cc605180a10d6e 0x1b041bb82d70655)) (q (w 0x17442e68a030e02 0x223c122824d041a 0x2474051809f1196 0x15642b2855b1262) (w 0x2422598cb310a16 0xb8416c89110e9e 0x2841d6491183a6 0x1fa599c3770146)))) (q (q (q (w 0x2ccc19147478e8e 0x218c39887b51222 0x37428c49118d8a 0x93409189090bd6) (w 0x3bc48089110682 0x28404f8b3101ca 0x1ed436181d30146 0x1b1443187310ff6)) (q (w 0x24440f982449223 0x24840e980a3013e 0x2cc632087469223 0x91238dc8730e35) (w 0x27c488890d0426 0x1c7449081d30146 0x2cce30f85b49223 0x21f43764b358b32))) (q (q (w 0xc8c55087b8966f 0x24b42f4824c9543 0x27c38e89211222 0x1a6238ec1d30146) (w 0x1ed44278327044a 0x1d7c3b187310e52 0x1d7e1a180ef0222 0x2434488c2ed0625)) (q (w 0x6a448081d30ebe 0x1c5c38c873900ba 0x25435b84db000a 0x145448088c71116) (w 0x1c6617086b88e2f 0x1c5c39cca4f0625 0x74c4928599098a 0x24240eb81dd10b2))))) (q (q (q (q (w 0xf741f085b303be 0x246428a89010082 0x1b7238bc71d120a 0x166439c475f8e1e) (w 0x1c3c3704739924a 0x1ce426b891d0a96 0x74c48c87171252 0x24140ef890910b2)) (q (w 0x144448c47178e3a 0x2c4238bc717122a 0x294051861d0c3e 0xc5c26b8a4e8e73) (w 0x1d7c2a584f3123a 0x16d430e861f1252 0x1c5c48c89250b32 0x242442c882703a6))) (q (q (w 0x1c5e38e890503be 0x1b923afc1ff0b8d 0xf6c27e488b8c3a 0xbcc1768104949f) (w 0x232c06e83170246 0x2c46050809f0102 0x3bc1938227021d 0xb5c17680c5121a)) (q (w 0x1ed43b383130636 0x218c43687310e5a 0x2c44480834f0d96 0x24140ef890903a6) (w 0x246438b892d0e3a 0x1c5e2ac8536844f 0x107a38ec4d913ed 0x1b3220fc3dd07ee)))) (q (q (q (w 0x193c2e2472d869e 0x2bbe57782269623 0x1a3a59cc4c50d31 0x1b3c1db4b3b898a) (w 0x2bbc49680a30142 0x2cfe2b286ea967b 0x1c544944b418c7e 0x1b4c38589311682)) (q (w 0x2bbc496887b167a 0x89e49282270e4e 0x2bbe39488290b6d 0xff459ec64f0b85) (w 0x2d1641285b69687 0x1b725a3c8770e62 0x1c1436f4b498e0a 0x2d3630e86de9697))) (q (q (w 0x16da5a7c45b0a7d 0x209c2db4b518b32 0x2d4e36488650e4e 0x1baa5aac4f30aad) (w 0x2d525abc63f168e 0x177a5aac06300be 0x2d0c4904b598432 0x2bcc2db4b438bc2)) (q (w 0x2d760d3859096b7 0x1ce25afc7130d59 0x18ec37c47398e1e 0x141c2e18b618ab2) (w 0x24942cc87fb1062 0x141a5b1c3fd0e12 0x2474395855b1002 0x2d2458d854b106e)))))) (q (q (q (q (q (w 0x28a430e86ad0c76 0xff45b18731104a 0x1c2436985e11242 0x89c49280a50146) (w 0x178434386ac8e57 0x20c30e87390d9e 0x249405280a3010a 0xcd41bb86ee8d0f)) (q (w 0x39407782d7121a 0x215c43b850b0d72 0x16dc41287310ff6 0x1cac49885650d0e) (w 0x240411389250b32 0x152c27e472b8a2a 0x2c6e2a586e08e73 0x187c5ab4b498e12))) (q (q (w 0x13a40a64b658b32 0x2da631f86ea96cf 0x2474262855b0b15 0x2464288854b122a) (w 0x24a441387271036 0x18c31c86dd0a82 0x2472393c6cf00c2 0x2d8c26b89191692)) (q (w 0x17b42f089151242 0x1c9e41287310e4e 0x1cac5a484d71239 0x24a42f689151232) (w 0x166439385b70c3e 0x2d0a393c227124a 0x1a1c48a85b70f56 0x15945b289290bda)))) (q (q (q (w 0x24942cc87271262 0x2ab44014227844e 0x1c9e077850a8d0f 0xc2a395c8a510c5) (w 0x77c52c4aad83be 0x2acc4334b4987b6 0xf5c1e884309567 0x1ff443a885896c7)) (q (w 0x4c00a85b096d7 0x1cc442b86b896db 0x200c41187ba8e63 0x165c10185c490af) (w 0x2dc60ae858c96df 0x21f45b9c8691069 0x1ee643487b896eb 0x29f442c4b7790fa))) (q (q (w 0x2de635c85c514fb 0x13142c54b7b83fe 0x2dfe0ff85c496fb 0x2df45c0cab30d89) (w 0x28e651c807e9707 0x99a5c2c61d0b69 0xbd41334b8785ee 0x5c2d6861b0d82)) (q (w 0x1baa5c4c08300c2 0x20d43948b8b90fa 0x2e3632286ea8e53 0x1aaa5c7caf70c25) (w 0x29405186af0db6 0x2e464f486ea8d5f 0x28a2542ca850f69 0x2db43604b9383be))))) (q (q (q (q (w 0x3141ed84fa96db 0x2e5e0978524972b 0x2e6631e859f0b85 0x28a25cdc4f5085d) (w 0x19145c84b9d904e 0x212a5d0c921173f 0x1a3c43bc87710f2 0x21404089e49747)) (q (w 0x229440c40859232 0x2e96072850a93cb 0x143a5cdcb9b0249 0x14fa5d3c3f501ca) (w 0x1afc22b89f506ce 0x2ea62a5891886cf 0x2d3e00a814b169d 0x20825d5c1d30b71))) (q (q (w 0x1c141db4bad9046 0x21e440c8b7d1252 0x144c28589150ff6 0x28404088cb0206) (w 0x156c26b80e50146 0x40e3838afa8103 0x40c48640818102 0x2142a08080975f)) (q (w 0x1bbc5bb83248103 0x2e425d8c37d05c2 0x2adc2c64bb38c9e 0x2ed617686c0956f) (w 0x284597cb2f1585 0x208c4408bb78146 0x39426b850b1006 0x20604089310abe)))) (q (q (q (w 0x1d2c42287770355 0x219c3624bb980fe 0x21a443e8bb69777 0x1c4c1d94bbb9776) (w 0x1bbc4948377177b 0x150440e887d16fa 0x2efe56b80a30142 0x135c2ad8727175d)) (q (w 0x2ebe43188790ff6 0x24c448080850d8a 0x20dc2e14bbb9776 0x141c4008bc190a6) (w 0x89a5e2c3fd1787 0x89e38186d30cde 0x2004429883715a5 0x24845e3c3fd0a0e))) (q (q (w 0x1c0c37c863b044e 0x2e1a113c511122a 0x2e24360861b13fe 0x18ec49289210b4e) (w 0x2da448683fd0872 0x1c9c28385230dd6 0x208c3ff88091102 0x206c410886910ea)) (q (w 0x24a4262858b103a 0x20c030888f1196 0x186498855b09ae 0x1c3c041c5e10da5) (w 0x2e1e57b89309043 0x18b449285971685 0x22045c386af0d5a 0x200c4298823106e)))))))) (q (q (q (q (q (q (q (w 0x24841fe85071002 0x1c3c49880a50146 0x156c11380611042 0x24b4288891509ae) (w 0x2142a089011776 0x2d54040812309da 0x27c02f80630aae 0x1fa030c91d0142)) (q (w 0x5c27540818e92 0x215c19242278026 0x2d5653786ea9687 0x2b4a5c3c61f16a1) (w 0x131420e4b8987fa 0x214c4284bbb87fa 0x18fc5d18b689793 0x2f3631d86ec9797))) (q (q (w 0x1bba5e7c20d0bb1 0x216a5e8cad516ea 0x28f635c86eb147a 0x2f4e26b85970c8a) (w 0x24925eac06114d9 0x18ec32786ad0c5a 0x157c5c880a50146 0x10bc27a812c8d5b)) (q (w 0xff45d789151202 0x214c41b85c307ea 0x28404f86c510d6 0x18448e8085014a) (w 0x18ec5ea892d0b2e 0x21435689310df2 0x2f544968921123a 0x248653386ea8d5b)))) (q (q (q (w 0x20c2356c7130d59 0x28444004831949a 0x18ec5c88930924b 0x156c35686af1462) (w 0x1abe5ea892d123a 0x28c638286650df1 0x1abc2f18bbf1229 0x28c4498891d0ab6)) (q (w 0x2f5449680850d5a 0x148c1e184048d5b 0x1d2443087e30a0e 0x1634377817b00fe) (w 0x202440e887d0ff6 0x218c43a886910f2 0x1934325886510ce 0x231c04a8b910d8a))) (q (q (w 0x16fc26b855f1706 0x1be204ac55f1742 0x3945cd46af8e0e 0x1fec283850b07ea) (w 0x2454431890110f2 0x156c5c186c5175e 0x24a404a893109ae 0x15045ea892d0d5a)) (q (w 0x21405280a1013e 0x18c2ab8061123a 0x2fc1b5405f80be 0x18e1bb86ec80c3) (w 0x532042c66f0df1 0x1c1c37e40958182 0x1d263ea87bc8d5b 0x1b523dec8690fd5))))) (q (q (q (q (w 0x1c2c37c47e38e2a 0x231e38586d48fd7 0x21fa494c70b0df9 0x21a43b14a4d9782) (w 0x17e5d4805e8ec7 0x200c41188810dd5 0x2e8643488289737 0x171a5d4c2f50d81)) (q (w 0x74c5144baf83e6 0x2f061cd833a977f 0x2e725eac2db060d 0x21143ae4b9d90ea) (w 0x1d7603f80f70e96 0x2f5e013802b09f9 0x2f6635c8b6b0a0d 0x1eae2e187ab0b69))) (q (q (w 0x2f6e4db85111331 0xc1a5eec3cd08b5 0x21c43a24a6b94d6 0x1ae453e85c28e8b) (w 0x2dac3934a7d87fa 0x16644dd47198e32 0x29ac5c94b6b8b2e 0xb644ba4a6b83be)) (q (w 0x17bc3694bdf85b6 0x9c01584fa97c3 0x2f961cb86fa97c7 0x1ae255ac03b1569) (w 0x3f419a485990b2 0x1c243684be78726 0x2fae246850697d3 0x1c25f6c5630b22)))) (q (q (q (w 0x1aaa5f7c5550aa6 0x2fc620784a1095e 0xe145f9c5790ddd 0x2fde395850e97eb) (w 0x2fdc3624bf98d92 0x1ac31c4bf787fa 0x86419d4bfb80da 0x2ffe109833297fb)) (q (w 0x2b0c3228377134e 0x1c2c4d589af167e 0x166c1f14c018e2a 0x1f7a601c5b70b7a) (w 0x1d143ce4c0590e2 0x25e2603c2c300fe 0x2db2604c3410712 0x5041b540c38186))) (q (q (w 0x112422980710032 0x302e2cb85c496db 0x1b144358853106e 0x269c17a833303e6) (w 0x303617a83330426 0x2db4038862f0c25 0x5a413089f30126 0xeb41b480bf032a)) (q (w 0x9840f849f393c2 0x27cc023824d06d2 0xccc107820b05a6 0x2db62f882f5151a) (w 0x164401f84b50869 0xfd45de81a30222 0x21a440e85650a1e 0x218c43c87fb10ce)))))) (q (q (q (q (q (w 0xd3443688230ece 0x17c45b6893d0a3a 0x27cc4b386c301ca 0x26ac32789a905a6) (w 0x18ec10989a70c8a 0xccc107820b181a 0x246447282f5151a 0x1acc28649f39156)) (q (w 0x27cc4cb83fd0b8e 0x214c43c88370ff6 0x394362886b10c6 0x84c4d381f3151a) (w 0x26924f9c2f50666 0x15ec2858b6d89ae 0x167c4d44bbd8ab2 0x1c0431d89fd0b8a))) (q (q (w 0x239448c8093177a 0x27f40ca8a9a93fb 0x214c43c88370ff6 0x394362886b10c6) (w 0x269c10781f3151a 0x26bc17a83330426 0x67404949f393e6 0x27f637d86fd0962)) (q (w 0x27f25dec63b1815 0x17cc36c49fd8e16 0x142c35985c4981b 0x159443487ff106a) (w 0x30044d5887d0c8a 0x8ec1d747ff8e2a 0x1ffc36982f50666 0x239410789fd135e)))) (q (q (q (w 0x269c4f989ad1232 0x39419981f30426 0x10ba3ffc2f5151a 0x1d3c4b349f3896a) (w 0x6340b481b293fb 0x18617e80609803 0xda2607c0b906d5 0x15645c84c1185de)) (q (w 0x305613283689827 0xdb260bc55f1721 0x193c3754c1984c2 0x93260ec55f1837) (w 0x15945c84c1f83a6 0x1914611c9ad1843 0x26ac2f589a7184b 0x26ba613c5f30be2))) (q (q (w 0x309e6138c298e0e 0x1b5a614cc251851 0x63c0824c2b8a2e 0x23943ff83ad00c2) (w 0x27fc20485d6985b 0x308c31d836b0d7a 0x269c4d788e51156 0x30ac38389af184a)) (q (w 0x40416989ab184e 0x1ffc0308105032a 0x442030cc2d11ca 0x11c49e80ef068e) (w 0x30944d74c2b807e 0x30b661489a6984b 0x175a617ca3f0e4d 0x2da44d485a70ce2))))) (q (q (q (q (w 0x6bc04985650816 0x1012618c8e51232 0x21c42bb83bb0fbe 0x1ccc2dc850b0a1a) (w 0xc9c02286b50d6e 0x24f407783470222 0x2b144d382111862 0x88c48b88a911c6)) (q (w 0x21d441381a3082a 0x21ac429883710ca 0x1ed4433886910fa 0x1d9c43188790ff6) (w 0x7cc362886d1046 0x209e38989aa8fbf 0x74c38389af0fbe 0x1d9c615824d0496))) (q (q (w 0x26b4362886d1046 0x25e41d681a30e22 0x16323b3cc270ffe 0x17cc61647df8a82) (w 0x1d9c16989ab0bd6 0x169c57b85d8984f 0x2da44d48c29134e 0x21f438389af0aca)) (q (w 0x26b4362886710d2 0x30a61fa85d695ef 0x1fec611850f0c76 0x26b4362886310f2) (w 0x303c00c4c2b8aca 0x52454c49ff93fe 0x24c4d28a011406 0x175c31d8671182e)))) (q (q (q (w 0x169c10689ff0812 0x2bdc0f98ac5134e 0x26bc2b28b691352 0x22ac02381230e0e) (w 0xb3c16688e51232 0x20dc16989ab0756 0x21a443e886b10a6 0x1c444d686c510ce)) (q (w 0x1860308767184e 0x269c4d485a71855 0x26bc61186450c7e 0x24f4077870713ff) (w 0x25e4613871100c2 0x1d9c16989ab0ffe 0x72c0e4836880c3 0x280e0d183ac8ecf))) (q (q (w 0x7c254cc0470245 0xfd42874af7838a 0x308e03083ae981f 0x1b662f985170db1) (w 0x100426b8a130a15 0x17142e189a5097a 0x18ec2ac8a070d2e 0x238c48c86fb0dfa)) (q (w 0x309447289171152 0x214c41b88510b2e 0x218c43c87fb10d6 0x26a241bc9ad0d8a) (w 0x19bc3488a078c3e 0xec2612c6fb0c76 0x17ac61289af1862 0x214443e8837134e))))))) (q (q (q (q (q (q (w 0x21ac433885310d2 0x26ac36c89ad0d8a 0x308c15c82d3059a 0x1b6603087ff12f2) (w 0x184613c5f30da5 0x1ffc41b89789857 0x17ac61289fe906f 0x214c4288837134e)) (q (w 0x26b41a386cb10d6 0xb4c16689ab1856 0x24f40778c230572 0x1843ff89790db2) (w 0x1b6643987d880c3 0x1f6614982910645 0xda23edc8610fb5 0x1cec3cf47ff95d6))) (q (q (w 0x1e7e161873b80ba 0x1c238dc71b0009 0xec4143848502e2 0x1c4436f86e1075e) (w 0xed241bc8ab1232 0x214c40f49ff8326 0x2e8c59f4aeb90a2 0x2b5c4274c23898a)) (q (w 0x30ae26b8506984b 0x205c3a04c2d8ade 0x222c34c474180ba 0x15040d183ad0572) (w 0x13142b28b830b22 0x2074435885310a2 0x265c362886710d2 0x26bc41b89ad00c2)))) (q (q (q (w 0x1adc1934c318e0e 0x5941844c338e4e 0x280e15c8a02986b 0xc8a61bc5a70bbd) (w 0x209a14ec29f053a 0x156437f48279862 0x207434b85910c76 0x219c429886910a2)) (q (w 0x26ac26286c510d6 0xec415c82d30346 0x209c0308997075e 0x30c64d78837135a) (w 0x155a61cc28304d1 0xec40b884771402 0x1a6430e86130dc6 0x169c1d782b9059e))) (q (q (w 0x191431f89a71352 0x209c48c88ab0c76 0x214c42884c51862 0x1844cb86c510d6) (w 0xeba618c837135a 0x131461886970572 0x21ac4298851104e 0x26b403089970d8a)) (q (w 0x1d1403f4061906e 0x18457a89aa8e8b 0x9841b44061904e 0x9dc13a8306904f) (w 0x30c630e8690906f 0x2a9e36f8aa70dc1 0x20f261dc1690761 0x15bc4d2483d90ea))))) (q (q (q (q (w 0x1eb643487ac987b 0x2da261fc6110a79 0x4b2620c86314ca 0x5c42ab4c43808e) (w 0x21064298840988b 0x2bb2623c33f1415 0x1d944d74c4986ee 0x21a443e8061071e)) (q (w 0x312e4d686c510ce 0x105c3474c4d8e22 0x20d442885b515aa 0x21fc43488531052) (w 0x19141bb86ed10fa 0x165c030838f135e 0x265a20bcc4d169a 0x105e6268417184e))) (q (q (w 0x1b1c0e98c0913f9 0x21a441488670b6e 0xddc2cb8b4d166e 0xe3c4d78645189a) (w 0x26ac20b89ad00c2 0x12943584061934e 0x31345f044178d52 0x6c41db406180c2)) (q (w 0x1860308c4a9053 0x1b7a41acaa7076d 0x313454148518c5a 0x4aa030cc4b00c2) (w 0x1c4c41a4867808e 0x27f617a8bfe906b 0x1c9c4cb85171279 0x2a9e2ad84d716fa)))) (q (q (q (w 0x2cde0f381eb04d1 0x7cc35b8b2d0bb9 0x1ed43fd8329064a 0x3bc364886310f2) (w 0x1fee0158b0c8f6b 0x3002586c47517b9 0xa40f74b2d8142 0x7b601481ec83df)) (q (w 0xfca0f8c02903e1 0xac1f643f38056 0xfc601583f087db 0x88210fc03b043d) (w 0xe408242218076 0x87601d821c820b 0x3fa080c0390201 0xf450f40ff8072))) (q (q (w 0x6ce05081b2943f 0x12a512c2711449 0xdc024404b806e 0xb5605182d48093) (w 0x382071c02701c5 0x29426840e1804e 0x133e05284ce89a3 0x132052c0a509a5)) (q (w 0xac1f7404d806e 0x104601e841087df 0x104a207c03d081d 0xac5804413807a) (w 0xfae01583ea89a7 0x1b7a580c7111649 0xa0457b4b258e22 0x11600e804495ef)))))) (q (q (q (q (q (w 0x10a263c09d098d 0x8c1f14043803a 0x101601a840487c7 0x822103c033040d) (w 0xc407b42098066 0x78e01081e281ef 0x332161c09b0585 0x7c06540cd803e)) (q (w 0x6ae04c81aa8197 0xb12163c09b058d 0xf451142c58136 0x2f7617b8bfc9447) (w 0x2bfa522c63d1489 0x13a45a74aff8e26 0x30e06080c2969f 0x276a5f8c03d17e1))) (q (q (w 0xc450949db8066 0x1eae2cb87aa9427 0x123dac3470f69 0x1c84002471f8e3e) (w 0x1639180048e43 0x172391c73f00b9 0x1d0c02e473d8e7a 0x1cfe3a5807e80bb)) (q (w 0x2d203fc74d00fd 0x1dbc0c540b58ea2 0x1d0e3be81c08317 0xa820e0c77b0381) (w 0x1e9c17542a18f36 0x1d2e42e86b885d7 0x1ae23a6c85b0d71 0x214c0e046b990be)))) (q (q (q (w 0xa8642982a08383 0x20323a8c8231005 0x208c0c5476f9046 0x1da63ea87688317) (w 0x1d0a3bdc7d50f85 0x21e440347438faa 0x1e6e43a87be8efb 0x2d23d3c8751011)) (q (w 0x21d442c40b590ea 0x1d36434874c8f7f 0x1e023adc8710eb5 0x21c43ca478190e2) (w 0x1d5643987548f2b 0x1fca3cbc8730f2d 0x218439a47c390e6 0x1d5e43087568e6b))) (q (q (w 0x1c7a3bfc8610efd 0x2114390471f90c2 0x1c8e42287228e43 0x1de239fc8450e7d) (w 0x205c3fb4779902e 0x1fe40b807e8fab 0x1e9239bc7d30e6d 0x1f4c00247a58fa6)) (q (w 0x1763e9805c800b 0x6201cc0390031 0x220c00c408b8116 0xb601680188fa7) (w 0x6201bc0370031 0xf400c403b8076 0x21e0438018807b 0x62044c0890031))))) (q (q (q (q (w 0x232c00c47f39192 0x200e47480188fef 0x62403c8dd0031 0x23b400c480991a6) (w 0x205e4678018901b 0x62411c8d70031 0x23c400c484591c2 0x216647e801890a7)) (q (w 0x6242dc8f90031 0x239400c485d91b2 0x6647a801890bf 0x24a006c00d0125) (w 0x44049400f801e 0x24e44380928023 0x10a022c02f0089 0x25c0224043805e))) (q (q (w 0x10e04b8042808b 0x122025c0250095 0x940264049804a 0x21860148af6809b) (w 0xb23e9c01b0fa5 0x9401b402d910a 0x1fce44687f2806f 0x24a3fbc88f0fed)) (q (w 0xe2454d4093911e 0x200e457880290d3 0x2022403c8a3100d 0x22cc4064809912e) (w 0x205e4498816901b 0x2112411c89b1045 0x22dc4294845914e 0x2166461885890a7)))) (q (q (q (w 0x217242dc8bf10b5 0x22ac42f485d913e 0x6645d801890bf 0x186a438caeb0d31) (w 0x1b5a439c6130506 0x21e628888758bce 0x1c2441c0d70629 0x1204296854d10e6)) (q (w 0x221e27084fb09f2 0x221c1ed85950b69 0x225c48284e109f6 0x140e28183269193) (w 0x232e01e803b0bbd 0x233e01480270635 0xbfc01c803b0671 0x177c21385fa91a7))) (q (q (w 0xbcc44148d78bb2 0x49e06e81269107 0xb54143827f0c29 0xbcc27286c091b3) (w 0x24fc077897a91bb 0x1c00482fe91c3 0x13604f804c85ff 0xc5418d82f103d9)) (q (w 0x23960ce8104813f 0x1b02474c19d01fd 0x184a476c4e30b5a 0x1612478c69d0d42) (w 0x15fa47ac08b010e 0x1b022bfc583011e 0xc5a2c1c5af05e2 0x108218bc029004e))))))))) (q (q (q (q (q (q (q (q (w 0x1bba47cc4c50082 0x16642da48fd86fa 0x16ac2d488f49537 0x2bde31e860095d7) (w 0x2ff64e389cb1382 0x23f44c08b6912fd 0x2c462cf8b109803 0x3026043808b0b01)) (q (w 0x312e25684a907b1 0x313630d887304cd 0x2732627c0910952 0x31464c1899311fa) (w 0x8ca10bc2170bbd 0x24ca629c34f0082 0x24da62ac347068a 0x315662a894d069e))) (q (q (w 0xc5262bc0ef0a1d 0x12f43a34c5981be 0x6a40d38c5b8986 0x27244a3858d0b16) (w 0x317645e88f71256 0x317e25184ad0869 0xc8a630c25b0c2d 0x156c4dc4c6385c2)) (q (w 0xd044a64c658aca 0xd2c4b04c679296 0x1b1c633cc67068a 0x275c3e1844498d3) (w 0x31b63b689d698d7 0x27c2637c7710355 0x156c4d24c7186e2 0x31d62ad896898e7)))) (q (q (q (w 0x219463bc5970f7d 0x31ee38f87f498f3 0x1efc63ec597134d 0x101400287e498ff) (w 0x1dda640c0350926 0x32160d58c838e46 0x1b72643c61d0db9 0x28641ec84830902)) (q (w 0x1b8462283b09433 0xbdc17c88d31432 0x234e19a86bd0d7e 0x23f4622c7bf10f5) (w 0x322e17b821e9913 0x25e2646c37f0eb9 0x23f41fa80e511a6 0x1ff443d85070a16))) (q (q (w 0x234e4d284d71156 0x11141f084650b79 0x275a232c4931902 0x1bbc375837f092e) (w 0x119428387511102 0x4d438d871f0fea 0x150429285230266 0x166c2ce85990dc2)) (q (w 0x2aa43d387bf0b2e 0x238c48b88a911a6 0x254c0ef89a509ae 0x234e16d8c65135e) (w 0x323e2cb859d1901 0xec2469c8d312cd 0x324e2c68c918346 0x31b409b4c959036))))) (q (q (q (q (w 0x234e469898898db 0x1df441d8b0f0c05 0x234e37e88d2992f 0x1c7c3fa84650a0d) (w 0x15042928523026a 0x166c2ce85990dc2 0x296c3a687a70b2e 0xb6c43e887b1742)) (q (w 0x259c37781df09ae 0x254c45488e3134a 0x1efa64ccc65135e 0x32644c44c9b85b6) (w 0x269c33789a89933 0x26aa64ec5970b32 0x1b545188541154e 0xc8c0ff89a70dc2))) (q (q (w 0x1edc1ca8979067a 0x1ae43df88190ea2 0xb6c3f58c9d0e62 0x254c4d2896709ae) (w 0x1fd42224a3186ee 0x1efc64e86f8954f 0xb6c1a586c910ca 0x26944b389ad09ae)) (q (w 0x200a518ca3112a6 0x2474008800d001e 0x32645188988993b 0x1b7a469c8d306ee) (w 0x1b842aa8a3193c6 0x327e2a086e09933 0x328604e80990b21 0x1bac24d8a390809)))) (q (q (q (w 0x1b42651c03506fe 0x1972652c5110bce 0x328c03f8b7d108e 0x329e01a837f0dd6) (w 0x230c4988c99138d 0x162c2468ca71953 0x142c0c28ca1193e 0x1ff440d887b0a0e)) (q (w 0x16642cd859709ae 0x6ac1a48bd49957 0x13142104cad86aa 0x1d4c46689f6995f) (w 0xd2436a80cb0a2a 0xd541868bd5003e 0x327c2928131026a 0x135c6558aab0f4e))) (q (q (w 0x16742cd81df05b6 0x2a41a480ca919b 0x2c741b8830d17aa 0x32ae16d85450a86) (w 0x14942c681311959 0x1d143ac87771956 0xdfc375849b0e7e 0x32b60c28ca1006a)) (q (w 0x1504658cc870b6d 0x1efc4128c9503be 0xb6c26b88cd0e62 0x24044498c98919b) (w 0x145436a4c959286 0x3a46388bd49967 0x31ec2324c718692 0x148c01a87e9026a)))))) (q (q (q (q (q (w 0x1e9c283850b0a4a 0x21f443d8ba114b6 0x16742cd859709ae 0x1bbc65444658b32) (w 0x77c361859908ca 0x1cc440c8c9298f7 0x327c16d84d718f6 0x32644ac48cd919a)) (q (w 0x225c482859918f7 0x2c245b4895a9927 0x1efc43d8c9912b2 0x257c48288971926) (w 0x233626b82db119a 0x25b265ac13513e1 0x242444d85991932 0x25bc2f0896a996f))) (q (q (w 0x32e63758b690c9e 0x142c16b80e50669 0x32e443e8a5b0e9a 0x258464c86d312da) (w 0x32e6484889b06fa 0xb84072833512c1 0x296c3a6850b05ae 0x32dc65c8ac310fa)) (q (w 0x233626b88cd12e6 0x31c42cc8cb31929 0x142c65080350fd2 0x2eb42a285430a0e) (w 0x220423287ad14b6 0x135c3618ac310fa 0x77c2ce859b06ee 0x119664985991952)))) (q (q (q (w 0x702638c1df1961 0x1cf438f89d703ea 0x5e4098813513f6 0x9bc21f83c3087a) (w 0x148c2c68525161e 0x32a4638854117de 0x230c498895f03be 0x328428586ef0fd2)) (q (w 0x1d443b7887b006a 0x1d2c5ec88251032 0x119439886b90f7e 0xddc26b86c305b6) (w 0x195c12982a08383 0x1c7c040873d0576 0x3b44b283f707f2 0xcdc49a851103e6))) (q (q (w 0x3264659896d0daa 0x235448488991136 0x150c150c0e5120e 0x4c415042bb8a8a) (w 0x148c2c5852508be 0xb8417489610576 0x141c28582d705ce 0x296c3a687a7175a)) (q (w 0x21f443d887f1102 0x25cc4a58ac3196e 0x23341bb84d70382 0x26d404189b08383) (w 0xa863758b690c9e 0xdcc148873b0589 0x8c411986230c4a 0x1045b285b717aa))))) (q (q (q (q (w 0x1b5449f8bdb0692 0x246c45686c31966 0x1d6215dc59903be 0x1196065845f8e42) (w 0x2e843c687ad0575 0x32644d982a110fa 0x22bc4aa891d12d2 0x70663281c11372)) (q (w 0x142a150c5990f7d 0x2eb428382bb995a 0x2aac3d3873b914a 0x1b1c432886310da) (w 0x1bbc4e288b50696 0x126c64f8ca6919b 0x1ff440d85071942 0x16642cd85970d66))) (q (q (w 0x31c637783810dd6 0x1b1c431873b10d9 0x1bbc00d88bf0696 0x28405183b28e77) (w 0x2aac3d3873b1932 0x166435988cd18e2 0x286377837703be 0x22fc4968c991389)) (q (w 0x1b1c53380a08147 0x2862cc80a30696 0x284482889718f5 0x32644d940a18b32) (w 0x32a405088af123a 0x1b1a050cc650b32 0xaec5ec40a38696 0x1d4439887a91032)))) (q (q (q (w 0x21ec37786b90ede 0x22f416d84d70f7e 0x1cc443181df0146 0x257215dc2db09ae) (w 0x1cc443182bb0d8a 0x257a15dc2db09ae 0x218c15d89cd0146 0xaee16d84d70e62)) (q (w 0x1cee1c0837f0e8d 0x1954311862506e6 0x16dc18386ef0dd6 0x2aa45558a651366) (w 0x28c43288631932 0x24744db81df0696 0x239c48d88af12aa 0x28415d89b9115a))) (q (q (w 0x1c7a050cc6505b6 0xd64040852b0786 0x1bbc24d818506fe 0xb9c17485070a16) (w 0x1e9c3df88a514ca 0x1b1460b886510c6 0x25c44b484d7196e 0x25cc44c88d5120e)) (q (w 0x27ea050cc650142 0xaee2db89d70c46 0xd4446981c10141 0xafc34b40a18afe) (w 0x32ac0ed8b1c8383 0x10145be85450a86 0x144fb87e50ea6 0x1f9631f8c1686b3))))))) (q (q (q (q (q (q (w 0x267445389151931 0x2336257840e915f 0x28f2469c87b0dd5 0xc92482c59f0c9e) (w 0x167c5e2491586fa 0x28f655c8b7c923b 0x2c3c1ad4ab98c8a 0x26aa638c7c11016)) (q (w 0x267263dc9a916d2 0x2762649c9c3098a 0x325626f84dd0266 0xc1a653cc050fad) (w 0x1b12654c37103b6 0x12fc2c54c419882 0x1d143eb44bf8a86 0x7f40fc89d89957))) (q (q (w 0x169426e87be995b 0x16e45ca830a8b4b 0x1d1a5cacaa91556 0x1a3a658c91f11d6) (w 0x23f265bc4c50c7e 0x2f2a65cc6c714ce 0x14925e5c61f098a 0x13e45ca85410d66)) (q (w 0x2aac18580c50f4e 0x275c23789fa9977 0x137c38f4cbd8b72 0x2ce630e8b38997f) (w 0x32a2660c64513bd 0x330e1a58ca985b6 0x175a662c63f13bd 0x12a45864cc78cc2)))) (q (q (q (w 0x1b842a88a309993 0x26ac5b289a91997 0x22ac48c81df15fe 0x2d9658d89530aca) (w 0x2d965b28b1b135d 0x205602e88150a8d 0x16f25b2cb650141 0xf6c2de4ccd83be)) (q (w 0x77c50a8bd4999f 0x166432b82ba99a3 0x2e4c32d8cbc8577 0x1a3a65ec1df0b2e) (w 0x108a669c6270986 0x3401d4cd58082 0xafc62d4cd78022 0x1b8266cc6910d1e))) (q (q (w 0x12442c54cdb8aa2 0x337e057835c99bb 0x27121e0c3c10f7d 0x26c1194ce18b32) (w 0xdc466f4ce3812e 0x337e16d89fb0e36 0x32325a2c7311689 0x15945c64c8d8702)) (q (w 0x289e2ce8a2699cb 0x25ba673c49b0a0d 0x25aa674c96d0c7e 0x25b2675c96f0c8a) (w 0x316c2c54ced8b32 0x2d9458d896699df 0x15a466e40a18142 0x15dc5378ae296cb))))) (q (q (q (q (w 0x2a562bb8a9494df 0x2fb266eca110e95 0x6ac2c84cf18356 0x33d62b48cf38922) (w 0x275a67bca151985 0x21f440e877319e6 0x32a44fd89d70ad2 0x33ce36488651556)) (q (w 0x33e626d80af0a15 0xd40188bf911ed 0xdfc1c08cf297f3 0x1ec4551810e99e7) (w 0x2b4054850a99f7 0x74282810e99fb 0x12e42c84cff803e 0x340e32789be9a03))) (q (q (w 0x143c28380b101ed 0x1fbe3f7889c8163 0x2022682c00f10b5 0xfe42104d07801e) (w 0x2bc09c44b98972 0x19144d540af82fe 0x5746374139934e 0x32845b2858d0e8a)) (q (w 0x31be0bc81aa82ff 0x34008800f1045 0x11cc2674d099212 0x245617089149a17) (w 0x162c0d5846b1905 0xd0c505446b8b1a 0xe041bf89d69a1b 0x33de1a58cf69a1f)))) (q (q (q (w 0x1852688c0c51559 0x55c4f1835f049e 0x16340d5815506e6 0x169c16d87c1103a) (w 0x1d144d38a9d0ee2 0x31ec32586450d8e 0x26b41a587131356 0x2464455891711c6)) (q (w 0x1bac1c0837f0c76 0x254c05085650dde 0x21945558aac8f83 0x31ee6698b1c9233) (w 0x2c9e16d8373164d 0x33ba689c1d50615 0x26ac5558bad164e 0x33dc389886510da))) (q (q (w 0x245c47189ad162e 0xdfc1c083491152 0x1f042b289530dde 0x131465147c18142) (w 0x2eb42838591078e 0x1ec4452873119df 0x191437783810f52 0x316c2c847b18dd6)) (q (w 0xdcc61a4d158356 0x2eb46618d15186b 0x219443687771556 0x26ac32586c70e7e) (w 0x238c4d6834b0e26 0x1bac16d88a9122e 0x345e377837f0702 0x27ec238846d1999)))))) (q (q (q (q (q (w 0x192c59389d71a33 0x21944d58aa91556 0x26b458b8cf70e26 0xd24454891711c6) (w 0xdfc1c086eb1a2e 0x22946774d178dde 0x2194431886d0f7e 0x1bac32286ef0702)) (q (w 0x159468b895299df 0xc223e0c0a10f82 0xb6c68a817f06e6 0x1bac325873f0eee) (w 0x345e377837f0702 0x30d248cc9190145 0x344427c4c3585b6 0x346e38989809a23))) (q (q (w 0xd40178caf11bd 0x347638988f2995f 0x1cfc61a87771a29 0x5fc1844d179a2e) (w 0xe0416d8373186a 0x345a0bfc6ef06fe 0x192c377837f0702 0x2e40704d178dd6)) (q (w 0xaec32e4d1f82d6 0x1fc42381df197a 0x143c0848aac8577 0xb6c15d849b155e) (w 0x33dc1bf83810dd6 0x292443188a51552 0xd2c4328aab164e 0x2c5c4368bad1942)))) (q (q (q (w 0x162a15dcd1d0dde 0xe0462d8d0f1a32 0x345a423cca106fe 0x2eb45248cc31942) (w 0x1b1c432886d1556 0x8c2556c34b17f2 0x211c017803303be 0x33dc37586ef0c96)) (q (w 0x2eb44358a871552 0x2aac5938a4910da 0xbe1a58b1710ca 0xaea423c46d0b15) (w 0x1d6c058402f805e 0x126c55781ab0ee2 0x11a42c640b18dd6 0x1ddc0d582bb8b22))) (q (q (w 0x328467980b10e7e 0x22945d68a4902fe 0x218c4368a9d1556 0xe0447e80a310ca) (w 0x1bbc68e834b06fe 0x5fe39f87768163 0x2842b2802f0161 0x1594050802f155a)) (q (w 0x232410d88d6805f 0x21cc30e8d1f04ce 0x115c309853d0c36 0x1b0417c82f71012) (w 0x15fc2d384e10a96 0xbdc40440b18e26 0x2c2c36084570182 0x306270854b0a6e))))) (q (q (q (q (w 0x1efc28580e9144d 0x1bac3258d0f09ae 0x218c45288650dde 0x255446888951206) (w 0x219455480b10182 0xb6c1a88107162e 0x169c47e894d0c76 0x2564375864512ae)) (q (w 0x284389895b16d2 0x23260cc853c8163 0x292662784570b0a 0x1b0417c82f71012) (w 0x15fc2d384e10a96 0x55c2a28524955b 0x219467787a70356 0x1b1426b86ef0702))) (q (q (w 0x2c455680c112aa 0x1cfc4ab87770b4e 0x2da4325864512b2 0x23444a6871312b6) (w 0x2841a8802f1206 0xe0447e87c105b6 0x1bac31d86ef06fe 0x235c443402f8aca)) (q (w 0x14f41338d1f0436 0x232c22b861b10e6 0x152c36082f905ee 0x15fc058c5a709c2) (w 0x115c46540c18e26 0x1b0429b82f905ee 0x55e2d384e10a96 0xf1c651846119a9)))) (q (q (q (w 0x1d343d385070a46 0x207440d87bd14b6 0x316c4fd854318ba 0x191445e837f0702) (w 0x1bac4e4864b1a1e 0x41c37788f71256 0x1ec4593487389ae 0x8ca443c2db0352)) (q (w 0x2a1c452850b0216 0x32a43d787a90f62 0x221c43981db0582 0x272449582db09ae) (w 0x3040ab89b70692 0x22fc4ae863b020e 0x26fc5b489c5125a 0x28438989c90c8a))) (q (q (w 0x42e1a88c510dd6 0xbe417b8a491195 0x13842a581570d82 0x4d464647a98b4e) (w 0x296c3d385250a16 0x27ec40e881b0a86 0x1cfc3bb8d0f1a2a 0x1ebe26b838106fe)) (q (w 0x203c127877b06bd 0x4c44f185250c2a 0xb6c0aa854506e6 0x1ff43d3852a86bf) (w 0xc09a8cfd088a 0xdc40ed830d0196 0xb6c3d787b100b6 0x1f0c3aa8b6911fa)))))))) (q (q (q (q (q (q (q (w 0x1ddc0d584d71a1e 0xdfc375864b0e7e 0x216a39fc6ef0702 0x13dc17c82f707ce) (w 0x86442d47558d82 0x135c1af873e8eef 0x169c08587a9136e 0x2da432289c5137e)) (q (w 0x24ac62887131392 0x22f445f892d11ee 0x1bac31d802f12ba 0x1f0405083510aca) (w 0x1494231852a805f 0xd7e09885248217 0x1b02231c88b1999 0x1b9239fc2f70b5e))) (q (q (w 0x138429b81570c16 0x2c44e241578a96 0x152c5eb863b0c7e 0x2c64e4892d09c2) (w 0x2f243bdc88b19b1 0x21f43d68ca910fe 0x164426188148f5f 0x22f403c81a718ba)) (q (w 0x1e64e481071256 0x152c1a880b10f5d 0x24ac47b88bd12ba 0x18fc3d740b19392) (w 0x2f5c0588157138a 0x23dc45e84e10a96 0x2c64e4895d1256 0x23dc45e86450ef5)))) (q (q (q (w 0x1dee4e48ca91256 0x260c3d7c37d1415 0x1e43bd89bf0162 0x21fc5e487b905b6) (w 0x41c2a58881175a 0x21f43d68ca9164e 0x14844ae83490e26 0x1e6050802f13d2)) (q (w 0x18ec31f87a91389 0x2c6270854b17ae 0xdcc61a8b710611 0x2eb443e87ad05b6) (w 0x11c440a477b9102 0x2baa235ccd908d6 0x144c27c875501a2 0x5842c847b197ae))) (q (q (w 0x2c323e0c4c516fa 0x3441f385ab0116 0x13dc3aa853702ae 0x2f5c28987b109f2) (w 0x20523d8c4e10a96 0x1a3c16084710f82 0x26842628b7d0d2e 0x14844e480b10f62)) (q (w 0x2c649588bd12ba 0x143a238c5131a21 0x1dec235859102f2 0x2eb443f8bc914b6) (w 0x21f43d68ca91102 0x11c44d084c507fa 0x148443e87ad05b6 0x24ac47b88bd09c2))))) (q (q (q (q (w 0x2d2427b4471928e 0x8a42e447b18a26 0x268426283fd0d2e 0x26fc32284710f62) (w 0x2dcc5d083510162 0x2eb443f8bc910fa 0x251c2a584e11102 0x257438989c900f2)) (q (w 0x2c6050802f13d2 0x11ac68a864b02fd 0x21fc5e480f50ef6 0xcf46548881175a) (w 0xc8c0fd887d0f5a 0x260c1be833d064a 0x1e438989c90162 0x257445e88f71256))) (q (q (w 0x1ee416d80a113d2 0x1e6290802f10fa 0xd62058c9e9005d 0x27da0bfc10917da) (w 0x164458e81091a26 0x1eb462e8c5b0a86 0x22f44408bad10fa 0xd24083892b11ee)) (q (w 0x7d411641099392 0x1f415f835903aa 0x3a407683c70212 0x135c28587bf0a0e) (w 0x296c3c6887b05b6 0x23dc45e8881175a 0xd246548b271256 0x16fc4e4887d0f5a)))) (q (q (q (w 0x1a5a03ec95d136e 0x27dc15f8b1d0986 0x3b42d185a10212 0x135c28587bf01d2) (w 0x2f2443e8a5b10f6 0x24ac47b88bd10fe 0x32a44e486451392 0x21f43d68349164e)) (q (w 0x1c4c03e89bf05b6 0x1f64db895d0142 0x5e40d584c31905 0x33c2084c58d0b16) (w 0x2eb443e8a5b00f6 0x31bc2c841d59102 0x1f840ea8405098a 0x4242a189fb0ee6))) (q (q (w 0x2eb43d68ca90ef6 0x135c283850b1102 0x4220eac87d14b6 0x4262a08bef04de) (w 0x13942718777066d 0xd7c08441f58d7e 0x2eb443d87a70a82 0x144c3aa41099102)) (q (w 0xdfc0008cde8453 0x1dcc3ad874501ee 0x16440bc81ab0ee2 0x131425f87c107f2) (w 0x7d408482291342 0xf1c0ea833d1306 0x296c285850701ca 0x22045d6879b10fa)))))) (q (q (q (q (q (w 0x23dc49688bf117a 0x16542df89471256 0x21ec16d84d70f7e 0x3de2a2835e8003) (w 0x25744e48001136d 0x6050871300fa 0xb6c43d84d718ed 0x2c44db8001137e)) (q (w 0x62b2802f00f2 0x403cc9e91359 0x1c6c6874001805e 0x1f64648536805f) (w 0x2c61e5842507d9 0x605087110001 0x1d1a084c4a109a1 0x164425f81d5834e))) (q (q (w 0x8a62a08b7c83eb 0x10121acc77d1031 0x145c43a435f878e 0x11ae26b87be878f) (w 0x11c640087ed195d 0x2ee42c847558a1e 0x27462d475b9942 0x1dee26c85068eef)) (q (w 0x19641fd8a4d15c5 0x1f862708c648f63 0x203e270854b09f1 0x26e429284d51975) (w 0x77c18580c5101e 0x118a407c7a71556 0x13842a58463949e 0x16742cb817e902b)))) (q (q (q (w 0x141c398850b0b36 0x31c45282db09ae 0x314554846282ff 0x2aac16d81df0616) (w 0x118e1a586c710ca 0x31440a817f1371 0x230416d81df0616 0x2aa4431892f11f6)) (q (w 0x2194555886d175a 0x27341a589cb0d8e 0x11920bfc00112be 0x1cc42cd859d19fa) (w 0x229447d88c109aa 0x166c2ce846490e7 0x144c4078b95026a 0x118c2a08b831346))) (q (q (w 0x31440a89b910e6 0x77c668830b06e6 0x230416d817f1292 0x2aac554886311f6) (w 0xd2c4e586c710ca 0x5fe00089cd12be 0x1f84231854b18c9 0x44af89cd02fe)) (q (w 0x118e1fb877a82ff 0x5fe050871302fd 0x1196261846f0d1d 0x1c44000817f135d) (w 0x5843ad417f8142 0x16441c0837f0c96 0x25ca407c6ef0dd6 0x13f240ac17f0aca))))) (q (q (q (q (w 0x152c439c5391a3e 0x2054407487592d2 0x218c53288d512e6 0x5fc362886d175a) (w 0x203c2b28b82901f 0x23260ee8c02910f 0x15142a189fb0c52 0x1b64060815712d2)) (q (w 0x192c4b689d712d6 0xe041bf863b0c8a 0x1bbc3758b6912c2 0x226444d835111fa) (w 0x25cc48388d51212 0x2844a5871312de 0x29944328aa902fe 0x5fc4b9856510c6))) (q (q (w 0x55e46489fa8183 0x130c34581a90db2 0x1bac2c5858d1a1e 0x2d944328aa90dde) (w 0x21b45d6886314ca 0x25cc08380c10aca 0x25bc48388d51132 0x5fc050894b0e26)) (q (w 0x1a2c2a281568183 0x203c36c896908d2 0x25b44eb896b0f52 0xdfc31d86450c96) (w 0x1bac5b489610702 0xd4440a88fd0dde 0x241c46a88991136 0x252c389896f12e6)))) (q (q (q (w 0x219455480a112e2 0x5fc060886314ca 0x2ee426b80f682af 0x25ac3d4858d12d2) (w 0x18ec322864b12da 0x2da44b0838106fe 0xd4447e86ef0dd6 0x25cc48388d51136)) (q (w 0x2eb406081570aca 0x218c43687a714ca 0x1c4c4b7897310ca 0x25c4362817f0142) (w 0x11d41f640c182fe 0x11a627b8157879a 0x19144b68acb12d5 0x1ea63758b690c76))) (q (q (w 0x15642af87e110e9 0x10841ed83f50f52 0x25cc083804119aa 0x17ec2628887098a) (w 0x25cc050871312de 0x299443587ed082a 0x252c06086c510c6 0x1712060c17f12e2)) (q (w 0x259a0fcc5a303f2 0x284388817f0182 0x168e16086988183 0x1ea62e186b30a0d) (w 0x17ec2eb480f87fa 0x167c3df481587ea 0x221e31f86ec90eb 0x1bb2464c1df19c5))))))) (q (q (q (q (q (w 0x23561bf88d18c9a 0x235e04e809b0d2d 0x1d2a484cbc90d1d 0x2b845b4492d9056) (w 0x2e1a526cb351493 0x2e940954a4f83be 0xf4c253840e955b 0x2bae5d08a4e9597)) (q (w 0x1fa45238cfb1121 0x2d523f4c01f003a 0x1efa523c64b07f2 0x2dc0704b4989b2) (w 0x9c01584fe96ab 0x2e562b98ae2970f 0x2e9600780110071 0x27e25f6c6bd1899))) (q (q (w 0xb7c18449f98b3e 0x84c1244bf9818e 0xc9414d8326986b 0x31460c489d6989b) (w 0x31762d485ab10a5 0x31be2ce82dd0f7d 0x3fa641c5a7198d 0x7cc19983370742)) (q (w 0x7644f74c8d8b8e 0x328e49685b493df 0xc1a654c46107c5 0x2e843d685b70d6a) (w 0x16644968a4e995f 0x32ee554884c925b 0x30e2657c1df195d 0x32f64f0836f055a)))) (q (q (q (w 0x330e3478a610d8d 0x315a663c16d06dd 0xf2c2094cd18ac6 0x337e0a2853c99b3) (w 0x33be200840313b1 0x1434678c9250b8d 0x33de06e831499e7 0x200a67dc1e116a1)) (q (w 0x1c9c26b885f1636 0x3bc19287bb0ea2 0x1eee0058009000e 0x24a688c8cf05fd) (w 0xce409182b3035e 0x48a689c027004a 0x9c01281af01fa 0x345e254853c9a2b))) (q (q (w 0x163268cc67117d9 0x2f5c4554d1d8346 0xe3c4944d218d7e 0xe3c1ca8d109253) (w 0x349638186fd1a47 0x349e2ac85651186 0x12c42c0854b1155 0x34943818d230df6)) (q (w 0x2f1c4534d299a42 0x155c26b8be30a22 0x2034694857d1006 0x349c35f806500d2) (w 0x1bec31d8d211a4a 0x2400587031a46 0x174419c4bc7800e 0x24c0ce8d110da6))))) (q (q (q (q (w 0x1bec2588bc70cf6 0x2f1e69287031a46 0xddc688c66f0df5 0x1d24527832510a6) (w 0x1c9c3fe88051552 0x200c40b84d701de 0x24003854b0a2a 0x22ac19e87030016)) (q (w 0x17842f480191012 0xbbc4118d2705ae 0x34845e382f5113e 0x2c38186d50da6) (w 0xdb2694c0070012 0x24c1ce86fb055e 0x155c2bd857d0a5e 0x2f0a1cec06500d2))) (q (q (w 0xddc37d85970c76 0x3bc4028749064a 0x135c1fe8b13067e 0x145440188a7102e) (w 0x20341ce854b0a22 0x349c16b86d51a52 0x349417788230e06 0x348400380090016)) (q (w 0xe765e382f5113e 0x4262198109086d 0xedc2f088d90c71 0x1c4454186d30dbe) (w 0x6cc35e806700d2 0x10440478091095e 0x10460058065081e 0x1c3c31d8a3d0031)))) (q (q (q (w 0x2400386d30bae 0x236669386bd0016 0xf84076829f18d5 0x148c56186eb16d2) (w 0x299466a841f0a16 0x20643de8a5b0f4e 0x291c020881d1036 0x6440484c516fa)) (q (w 0x1c46c85e10bd2 0x2234442800b0012 0x184a20fc4d71a4e 0x18ec32788530c5a) (w 0x1c5be86eb1176 0x10e435e800b0012 0x1e9c40e887d0a46 0x203458987fd14b6))) (q (w 0x205c26b8411083e 0x144428a8803114e 0x349c69085410a96 0x230c00380090016) (w 0xe7653688ab073a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9371756729744878952501),(2,15089733908562725355524),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(22,106663500726279),(23,21103076624461752256839064645472927748),(27,106663500726409),(28,873787398286360708),(29,873790147803627652),(30,896322989347455108),(33,145140366901257),(34,145140367032329),(36,92369178460297),(37,109961364504713),(38,13423149193),(46,15089778950057228369924),(47,1810577),(48,14228611241),(49,210019539738734),(60,25704726740),(62,990912328639266975),(63,14942214005766452543494),(64,14610172612439680614406),(65,140754200436967),(66,1153061708111864030),(67,873787398823231620),(68,873794545850138756),(69,932351786366419076),(73,113261375897733),(74,837767947586076827),(79,99517346414740),(80,1153061154664546363),(81,206716306628649),(82,131955422757064),(87,1270064574820999191),(88,128106796474565),(90,126033542186047456325828627),(96,139650057699387),(97,128658296758419),(101,1243008891927830546),(102,1243022086335799314),(112,810733705035423890),(113,954848893111279762),(123,12765570287405265018909),(127,86871620378770),(128,100065759912082),(129,17114579127),(130,100066162565266),(132,72544109439017634902868104),(133,12765570287405265166362),(147,7969952806079697199254),(156,1080990368634232943),(171,13624737989),(191,1144013272673378357),(197,129660762420795607546544150),(213,1297054836638056472),(217,88521290514584),(224,13577312605486631477289),(232,8338730055519884828711),(234,12961514535936590303646308439838212100),(241,10773132750418941878306),(246,94569275629730),(247,98967322140834),(248,98967590576290),(250,32154084280180270561156870592750759830465087062020),(252,1612349146650714147),(259,10846928735012546469922),(260,10847144907794660253730),(267,8781690634857772081315),(270,819750800968704162),(271,1035923583082487970),(272,1035927981531652258),(275,119860996235427),(276,1585388572453355593),(334,11437481256048577101871),(336,229255355711538),(349,193520355352608),(353,1369121227842879528),(354,1369155862660497452),(355,1369155862660481064),(362,1080961229026328744),(373,120894722026998438381764626),(383,837769598330101893),(395,12148162693),(428,2892123),(431,12027736557651680100423),(435,71335294326897291684176051),(462,16711573637),(480,1878046129221296178),(483,136904701452441),(497,1459208065542299714),(501,995412079304810690),(502,112163609419970),(503,116561655931074),(504,116561924366530),(505,116561924391109),(514,12027736546106405347394),(519,113263121064130),(521,126457663250626),(523,9445818463007429746864),(559,10219793473103403728900),(561,188022797180995),(562,1657386792661917765),(564,8117540287063797620936),(565,229254751805490),(568,188579666862087),(584,210015244394575),(604,180325209153544),(607,1585318751988457545),(611,12396716465226540220488),(615,114912791199944),(616,131955422773452),(617,121510263562434),(641,93694813499436360385576998),(642,1677910021),(703,17047478490),(705,129206710608035),(721,13577312604387119833129),(722,1878059874593038386),(772,7343049350197241128486661276581930),(794,1085497812794343556),(835,23019331640),(854,17114579134),(855,17114710238),(860,235302065684530),(876,3219781),(890,1148549312391405739),(907,990912328639266911),(908,3615985221895981555737),(909,14499438098204019703812),(910,14351940706808008589316),(911,14647012050793696116740),(912,14794586003383372529668),(913,14794631044877875544068),(914,15089787958356128956422),(915,1540282755110592537),(916,197370860912734),(917,3088727),(918,206716306530329),(919,3547433),(920,227055728476210),(922,3252489),(923,3350793),(924,986405430476963988),(925,21103076649220553042591711637287256068),(926,14610163604140780027908),(927,129206710624419),(928,14942204997467551956996),(929,130869835760325128897200163),(930,14351918195407746891782),(931,1582216129875072045039775274549252),(932,3547447),(933,233103042428978),(934,231453774987314),(935,12550840484),(936,3514711),(938,7379206587923457818631),(939,3252501),(941,7139640937394167932271273084911622),(942,1582161660512826952449269436645382),(943,13208332681418425950249),(944,1585329197550215200),(945,3449113),(946,25637150847),(947,104466155364515),(948,3547417),(949,3186971),(950,3219739),(951,3514715),(955,279798931323641768027426439172),(956,3318049),(957,188022797156419),(958,3383643),(959,3252517),(960,3186983),(962,3252519),(964,190221686366234),(966,3449129),(967,104465350074528),(969,544992184458739750),(970,3186987),(971,3219755),(973,3416379),(975,188181697009966716149051817988),(978,3350833),(979,3416411),(980,13209409048328652177478),(981,495455339551440964),(982,3449141),(983,93696436758871651297673241),(984,4685936919366223913033),(985,3547445),(986,71939646596718675664232473),(988,3449143),(989,633865500365884026992720232473),(990,3449161),(991,229254751731762),(992,1585329197550215197),(993,3219787),(995,3219773),(999,193137688850243785514731831302),(1001,106663500726277),(1002,3318091),(1004,11437233557518980358191),(1005,3252549),(1007,193528878317600),(1008,139652272644191),(1009,16712081624),(1010,572023680713711707),(1012,5608350661152870907909),(1013,140204444598494),(1014,3481929),(1015,100063678734341),(1016,2711877),(1017,106663500726289),(1019,106663500726417),(1021,14228742341),(1023,8781713157803174486186),(1025,981891382267494490),(1027,873800593164091450),(1028,873790697559441448),(1030,1035934577795940454),(1031,13209409048328652177481),(1034,614090803816416128958354227271),(1035,873787398353469464),(1040,16712081639),(1041,873797294629208116),(1043,1058450378587521197),(1044,140749300801689),(1045,3481957),(1048,24093073464),(1050,132502963486852),(1051,11363446580124630523949),(1053,3383659),(1054,3416427),(1056,3481963),(1058,900826588974825544),(1059,1585318751250260037),(1064,17181843691),(1065,1053948976305422442),(1067,2810167),(1068,1144020968852832382),(1069,1116999371088609400),(1070,873798394140835894),(1071,116561252991122),(1072,12080996517),(1075,7969898756287098986646),(1076,12550856858),(1080,1589832798117167152),(1081,549711876443420933127109247128),(1082,1878059875398467634),(1083,3137905),(1084,136904701550793),(1089,14295670931),(1091,1720444884228071486),(1093,1802349),(1106,3383639),(1111,1153038616017846344),(1123,17114800344),(1124,1333096279584350225),(1125,71939609680752668994322564),(1126,131405062922434),(1127,1482885),(1128,1720444884227702831),(1129,228706942304350),(1130,1720444884227678255),(1131,202317723713553),(1134,124259109609619),(1136,981884784526180375),(1138,122607761547410),(1140,122605748281490),(1142,129206912049330),(1144,9482711950605160300746),(1146,9371950398824856567940),(1148,12101573059248231096345),(1150,1720444882952609847),(1154,4685954936513512489010),(1156,1914091971422290000),(1160,12282405028),(1162,11437553315291949621270),(1164,4464364296557258154004),(1166,4058765638007387734089),(1168,207266465562718),(1170,2941271),(1172,140204444467387),(1174,4169446090902021226537),(1255,61662079763847515659788432),(1256,8560329690579088072873),(1257,1071986469458452675),(1258,544989436484976690),(1259,14462598659850004201478),(1260,1582191371073917402547305542893572),(1261,2089281327771555914135819929124868),(1262,68312389428000567644946627),(1263,1720444884026351671),(1264,104466155479194),(1265,1067482314773233796),(1266,2892119),(1267,3375225),(1268,3137657),(1269,2809977),(1270,3383607),(1271,1541626553982344917482255098626052),(1272,1541626551262151142884897198227460),(1273,7969898772232433369169),(1274,1062978719374139562),(1275,14351864145614343290884),(1276,1612350796187099174),(1277,14499483139698522718212),(1278,1040435980078080169),(1279,1153044112905470111),(1280,995415925716025476),(1281,12751085601),(1282,129208120131762),(1283,128657088454765),(1284,93695551328666912121307177),(1285,11437260579666835947545),(1286,8191345281055680061587),(1287,66499000698567627424129178),(1288,3481959),(1289,255039224581488759049312927748),(1290,20737630264),(1291,3088741),(1292,9445750894717556015299),(1293,8744671015681398014084),(1294,1630363545428901930),(1295,1076469725167599760),(1296,1630365194897940522),(1297,9408915964909761839248),(1298,1342104578082299938),(1299,1769969080590188548),(1300,195720318345252),(1301,3383655),(1302,2089196),(1303,100617462005910),(1304,1153050707693273220),(1305,188023401308239),(1306,1612349146651181129),(1307,3252551),(1308,12064521930267762491398),(1309,16712081640),(1311,3137879),(1312,13209409044480025837647),(1313,19932323896),(1314,1612350796187099209),(1315,4685981953162669056073),(1316,1607854893543809118),(1317,27649843256),(1318,572019282264440900),(1319,1603343596931948585),(1320,1720475675117404287),(1321,2040040),(1322,3088681),(1323,3088713),(1324,195719982514212),(1325,3449175),(1326,66527366152197),(1327,13208364209366475857993),(1328,3088753),(1329,3088743),(1330,3383679),(1331,3137913),(1332,4686017992406457630776),(1333,32644797429120939409686569),(1334,2040024),(1335,572013783028457542),(1336,572023680512278584),(1337,4464382312605236477988),(1338,140753662976160),(1339,4464364289959383040008),(1340,104465887043734),(1341,210015244476478),(1342,4058747620859293802546),(1343,17114800360),(1344,1153061708514517182),(1345,140754200354985),(1346,2924855),(1347,3481897),(1348,8781695141208057634985),(1349,1724940787072729136),(1350,12550856854),(1351,1153054008510062752),(1352,227057674731582),(1353,1720444884227965007),(1354,1720563082667376719),(1355,69827109044280),(1356,7416352313939464470676),(1357,195720318378052),(1358,3449209),(1359,8117540287063797637321),(1360,38387453335714659312222246),(1361,3514649),(1362,3088665),(1363,14610298730824520523842),(1364,3416421),(1365,3416373),(1366,103371127291150699110056018),(1367,1720568580225490976),(1368,1612398075388420194),(1369,3088737),(1370,927846537807249552),(1371,210562785706016),(1372,4685981958111276793929),(1373,1040432131384615062),(1374,571996610096484253262846828606),(1375,1153061707843354831),(1376,2924841),(1377,25636626494),(1378,1612358493171146790),(1379,99517749059747),(1380,100617260548135),(1381,13624737991),(1382,210015244214327),(1383,193520221249568),(1384,196819494158374),(1385,196819964190790),(1386,1612358493171146822),(1387,3448953),(1388,140200014946454),(1389,23891599365),(1390,69827109306430),(1391,210563053944868),(1392,3137893),(1393,1720444883556876367),(1394,1585389671964811296),(1395,11363446581224343371796),(1396,23892639749),(1397,1896077572711030825),(1398,8523817022),(1399,231454446207012),(1400,1044930232648499336),(1401,2924665),(1402,140753663148201),(1403,109411956125732189210689610),(1404,8781695141208057831625),(1405,140754602934455),(1406,77380661380308926490812592),(1407,132505849168004),(1408,2039953),(1409,8560329682332281020552),(1410,1117025214779031651),(1411,1153054010053361796),(1412,132505446514820),(1413,999920078253891738),(1414,128656686538949),(1415,470968576149796767899684002923542193684484),(1416,1612358492768493606),(1417,1540287703718445129),(1418,102816283967551),(1419,206716306628633),(1420,25234964625),(1421,17181663445),(1422,14315015698961427202052),(1423,8781690634857973596329),(1424,886418267100133482537880928329),(1425,140754603065527),(1426,2040044),(1427,11363460092572981239833),(1428,1540276157235519513),(1429,11437260579666835972118),(1430,10805797016),(1431,210018533376127),(1432,153826075057111709574152350216366183202820),(1433,1603343596932317252),(1434,195720653922372),(1435,8633891473697612832933),(1436,1657454962584133680),(1437,1657386792662171721),(1438,13208440772759500111942),(1439,25636626542),(1440,210015244656747),(1441,12654745688531666354198),(1442,486442641329111076),(1443,210563725279268),(1444,229254751608882),(1445,17114734828),(1446,2097261),(1447,70730351788226115544768659),(1448,195720318378020),(1449,544994935116857380),(1450,810733705035440277),(1451,38387564223372724861124644),(1452,8781690634857772146851),(1453,66527702040612),(1454,1585318751249883161),(1455,1085498367919390896),(1456,140754602025055),(1457,8560311681679344820360),(1458,1720568580225597519),(1459,8080624266071344644251),(1460,1720444884228071518),(1461,15705358435),(1462,14631469139),(1463,1612349146650828835),(1464,1585318752055173141),(1465,3449191),(1466,3137895),(1467,3137847),(1468,4058747620859293614118),(1469,33249260510079333622497321),(1470,1585329197550370889),(1471,13208364209366475661353),(1472,2891897),(1473,544997683627786313),(1474,195728975347780),(1475,120960776315013),(1476,196819964190793),(1477,230905965559902),(1478,1720444884228038750),(1479,115461123694870047895838814),(1480,69827109437534),(1481,1603340847884443689),(1482,1720444883556851791),(1483,12765845008632473411666),(1484,1612350796187099206),(1485,188574767890526),(1486,229255422992420),(1487,572023680713678942),(1488,3449189),(1489,1724940787072729168),(1490,62266099888742817472839812),(1491,188029844250718),(1492,124258908332215),(1493,195724143509572),(1494,3514721),(1495,1612380482732572742),(1496,4685896365526550503446),(1497,572023680311025758),(1498,124258908299445),(1499,25636774015),(1500,193132549993065123368197554182),(1501,1477242807097303108),(1502,196828621234214),(1503,195724143591527),(1504,9408681751339450286230),(1505,4058747620860099182662),(1506,4058747620860099182665),(1508,3481969),(1509,572019282264440905),(1510,210022760964158),(1511,8781695141208057520291),(1512,4685981958111276613694),(1513,4685981958111276785714),(1514,11363464597822077575204),(1515,120960574963845),(1516,441404446032314418),(1517,8043757814362546061384),(1518,1040435979809480854),(1519,102266795630643),(1520,140754200436905),(1521,118761551708293),(1522,140754603065519),(1523,100617260621977),(1524,1148554810352271576),(1525,1540282755110805583),(1526,71939757146614470708412578),(1527,995412627181142148),(1528,72846488539929276753395888),(1529,210015244238879),(1530,210015244181535),(1531,544992186069491734),(1532,11363464596172608577555),(1533,131957302050973),(1534,7342861222606044955649991049494602),(1535,1040435979809603753),(1536,115461271264294843655635003),(1537,107606351922292306368299012),(1538,3187015),(1539,193133457167108237248782532614),(1540,8228229748256727515268),(1541,196819964190758),(1542,1153058408301666473),(1543,188029843783702),(1544,104466155479210),(1545,122604070314094),(1546,1058450378587521187),(1547,69827109437531),(1548,1058450378587480218),(1549,1720444883825385566),(1550,1720444883825385563),(1551,1044931881915711525),(1552,8523817070),(1553,572019282465882185),(1554,3022969),(1555,140754200109225),(1556,1071984270166999111),(1557,188022797328454),(1558,188025011920966),(1559,1724930339832782873),(1560,1657454962584436784),(1561,846844682090460359467689254934),(1562,8560329682331811217544),(1563,1071985919434211494),(1564,1067481766225600674),(1565,140750240325787),(1566,119860995547231),(1567,71637525772793750729613466),(1568,572023680713711710),(1569,7969898756287098986644),(1570,210563054059570),(1571,11437260579116945915929),(1572,12818833529),(1573,8338932739496235008195),(1574,11437233557518980341782),(1575,71939757254721204609564834),(1576,118478235554923072574324742),(1577,89464975092337560468619289),(1578,819747501359702073),(1579,1540282754305286169),(1580,117110136520861),(1581,2292112845403273363680678060802052),(1582,1053969321632612458),(1583,8560293671679284551816),(1584,8781713157803979694253),(1585,11437260581316170539046),(1586,17047437407),(1587,819754099503210553),(1588,1693453527530406009),(1590,1582171564033141253508066162376710),(1591,229253677752355),(1592,38365611197765780921311502653806152128594427559940),(1593,14631469151),(1594,119858847801396),(1595,229255087276082),(1596,207264854720562),(1597,960752695830319220014297776132),(1598,15436775523),(1599,1878127502678442034),(1600,252562438029986288850331385860),(1601,1085496718383702214),(1602,188180185373013794954013704196),(1603,17181671533),(1604,38387010757986372278476850),(1605,8486326531056171548839),(1606,7261734042842257528600254479089734),(1607,29923681371371338769514500),(1608,17181425697),(1609,1080992566852010065),(1610,15121652085187000624538223610226065412),(1611,37726237701609613682603340368872850858710633857028),(1612,1153050711518478468),(1613,1878054926186668085),(1614,981897980142665818),(1615,2097245),(1616,23623090193),(1617,486442641329258546),(1618,1153058409308397769),(1619,2679109),(1620,1459207515786485826),(1621,11990734953972924284934),(1622,17115392637100354808231985657279463428),(1623,15532644931812305838121),(1624,4665206772184756009858194104090628),(1625,140754200207513),(1626,123875410563966681466545386598760192196612),(1627,13577375657532561645641),(1628,4686017981958144327735),(1629,3023205),(1630,71637488730665922738798746),(1631,119989245278008415965200388),(1632,14093884491596093153335),(1633,4464621033075992297528),(1634,14093884491596361588791),(1635,995398333932847261),(1636,128657827389637),(1637,1153050711921131652),(1638,1603340845535633449),(1639,195726291075108),(1640,1540274507968077849),(1641,202317723713613),(1642,12101424440460393652249),(1643,62266099929281262238433412),(1644,126457663250629),(1645,17181663389),(1646,197368914526258),(1647,8117553796212875288733),(1648,136355146301539),(1649,1333096278779002897),(1650,210015244656743),(1651,1540292101764956239),(1652,8855491096657959706676),(1653,8855473082259450224692),(1654,128654940856372),(1655,2089263990565602016948735816286212),(1656,1544791303614152742),(1657,3800470677032324612118),(1658,945892586112053204432405626904),(1659,117110136520857),(1660,188022796804115),(1661,1603340848152879149),(1662,188022796754963),(1663,153935386189829),(1664,1585318751183118368),(1665,9150620958301275152491),(1666,614080526323379183558149144696),(1667,510089935508051612032952303656),(1668,927840490963058740),(1669,114912791191752),(1670,11437260579116744515609),(1671,118479416146543790858043398),(1672,1153061708111863998),(1673,72240918636317006307180677),(1674,100615985504389),(1675,8228238769203099328666),(1676,581901641568073349944506171554),(1677,141299458900022),(1678,193524851785820),(1679,98966449619093),(1680,14765416581),(1681,140200551800965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2170242,get4 s2170242 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2170242 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230a208c6fd1185 0x16744fb441f8206 0xb4c12648d98b36 0x152c2af8802947b) (w 0x2c004800709fa 0x2f1e35f802b004e 0xdb2635c19b0245 0x2d4a692c19f0332)) (q (w 0x1b1442d4d2783be 0x2c0048007073a 0x940148a3c9a53 0x34ae2cc8b52947b) (w 0xbfa696c34b03be 0x292a17fc38f072a 0x135c40b8731069a 0x15f40ce88030246))) (q (q (w 0x24c45b859f0326 0x19b43358663101a 0x9437d86fd0cca 0x216c467882305ae) (w 0x1c0058009073a 0x198e46782ff004e 0x3242050c0a11145 0x292e377858d06ee)) (q (w 0x218c4368a65175a 0x13f42a08bc70d8a 0x216c01580270d7e 0x217c33188c3073a) (w 0x198e004800b000e 0x1c1ce86c910b5 0x164a648c00b0012 0x135c4ea4d2f8352)))) (q (q (q (w 0x217a699c8031a63 0x1c26b88030e72 0xac013800b0012 0x2f5c42f47398d7e) (w 0xa743764d358a82 0x1c4c3314d378706 0x34e6079850a8cc7 0x2f1c2a5880309be)) (q (w 0x218c452885f09fa 0x1afc01580271922 0x34ee0058009000e 0xd0469ec8cf1135) (w 0xe7442d8d3b1a7f 0x34ee0058009000e 0x34ee69d87071185 0x142c2ac85650821))) (q (q (w 0x2294192837709b6 0x34ec648886313da 0x216c69f80f305ae 0x2c0048007073a) (w 0x9c27d88aa8823 0xce269dc6bf0056 0x164a6a0c20f0722 0x144c2a088a7098a)) (q (w 0x9c0d1885f09fa 0x198c00c86bf0056 0xbb4411834d1126 0x104442e839d10b6) (w 0x34ec004800b000e 0x1c0269dc86d175a 0x200c461853f0956 0x15642ad85650126))))) (q (q (q (q (w 0x91426d850b059a 0x48c072832f065a 0x1b1443188a51a76 0x1afc01380250052) (w 0x34544e7834b112e 0xbb4411834d1126 0x217417a839d10b6 0x1c00580090822)) (q (w 0x223c032806700d2 0x18ec30a8852865b 0x1a6434b861d0c3e 0xb344538267098a) (w 0x92412285eb0572 0x19c01280290426 0x21ac5e482f50d7a 0xcb433180190d9a))) (q (q (w 0x104442e839d10b6 0xcbe003800b0012 0x19143758bc71155 0x230c000832f101a) (w 0xbb441182f51146 0x64366886314ca 0xe7442d832d0cc6 0x2c004841110ba)) (q (w 0x344c449432f800e 0x136c28580e501d2 0xbfc2ac86fb0962 0xbb419787070206) (w 0x218c452841110ba 0xe7442d832d0d9a 0xcb60058009000e 0x291a197c0ef0219)))) (q (q (q (w 0x34d42c644118aee 0x1afc0058009000e 0x1b840d187de948f 0x18ec34882b90766) (w 0x156433180190df6 0x21b45d6886b1792 0x2c00480071922 0x216a3efcd230e0e)) (q (w 0x24003839d1a7e 0x14b422c439d8016 0x344e00580690952 0x1f7c691c61d1459) (w 0x248464847df873a 0x1f7c4618559073a 0xefc0ec871e9a6b 0x289c39885b70b6a))) (q (q (w 0x34d432589d70102 0xe1440382ef1046 0x221400d838306fa 0x2aa419682d7111a) (w 0x230c36f861d10ca 0xe7464888630fbe 0x2400386630032 0x1f7c46186ef0016)) (q (w 0xe74648886314ca 0x344c5c7432d8ab2 0x214c1968d210db6 0x15643ef88c316d2) (w 0x299433180190d7a 0x1c1ce8c9110c6 0x1baa196c00b0012 0x1c9a3efc64b0ad2)))))) (q (q (q (q (q (w 0x211428988170e72 0x217c5f18bc716fa 0x6435f8d210a82 0x2eb443188a50cc6) (w 0x1c1ce8c9110da 0x22ca39cc00b0012 0x16642cb88530cde 0x2f8e0058009000e)) (q (w 0x230c19683770d59 0x156c523432d8e72 0x9c27e854b1006 0x21b45d686bf0056) (w 0x24003839d1922 0x48a39cc8ab0016 0x224c01380250346 0xc9407280ef0e72))) (q (q (w 0x324443189ed065a 0x1a5a196c2d7073a 0xe045f9439d8fb2 0x1c1c17f86fa8e73) (w 0x2df42f58844948f 0x217c4598bc71512 0x291c46180c10c8a 0x228c33180190d7a)) (q (w 0xcb442e82ed05ea 0x2eb40058009000e 0x34842a08d2910da 0x2cfc46146638c76) (w 0x198c694886314ca 0xbfc38383b08cc7 0x15642c681a305da 0xcb442e86630206)))) (q (q (q (w 0x1504003800b0012 0x34a44368bad1a42 0x18f42cf8b7a85ff 0x1a4415c8244865b) (w 0x1d34196884f112e 0x187c2cf80250052 0x198e26b8802865b 0x2c00480070a7e)) (q (w 0x273c170832d09aa 0x223c032838f1146 0x12ac258863b113e 0x884003880d0032) (w 0x19e40058009116e 0x19d4335806900ce 0xda4403488f8126 0x2c004800705c2))) (q (q (w 0x223c35649cf85fe 0x201a447c0930962 0x1c17089cf071e 0x226a4e7c00b0012) (w 0xc5e17f833d062e 0x1b02523c38f06d1 0x227a5bdc2ff09aa 0x244068019065a)) (q (w 0x273c31d800b000e 0x22dc00485b116f6 0x19ec159800b0cee 0x227c447866d055e) (w 0x16c63988862865b 0x24003857d0cc5 0xe64356488f8016 0x48a447c32d111e))))) (q (q (q (q (w 0x22da4e7c027004a 0x19943378019125a 0x208c16c81ff1166 0x24003800b119e) (w 0x2f1e1fe88a696f7 0x20342f98be30b86 0x2dec44b8a830492 0xb6419f832703e6)) (q (w 0x1c01488cf1046 0x18ec012800b0012 0x28443a480ef0e16 0x205c3938801100a) (w 0x15640ce8193139e 0x24003870b0dfa 0x43a5bdc3990016 0x1d140638733008a))) (q (q (w 0x158c20a81ff19de 0x147c62683270a1a 0x6c08380ef0e4e 0xd0416c888d110a) (w 0x24005800710b6 0x2a8c43188a513da 0x16845094be390da 0x158c28685c30b92)) (q (w 0x144c453880f07fa 0x6c5b78be31126 0x22944358a11111a 0x216c1a086cb10c6) (w 0x2f8e0058009000e 0xbfc36085950f7d 0xd04365886505b2 0x2c004800710b6)))) (q (q (q (w 0x187459d801897e7 0x22cc36e88a70cca 0x1c1c5f184ed0a26 0x224c07281af024a) (w 0x200c2ad87270a16 0x9c0128bf309c2 0x21ac5e481770c76 0xd043658863114a)) (q (w 0x240038b7b10b6 0xcb444788ab0016 0x142a196cd3d113e 0xcb4357488f81ea) (w 0x24c2bd8d3296f7 0x1bec2ca83970732 0xb6438382ff0d82 0x1c00588cf1046))) (q (q (w 0x227c5bd832d0012 0x32cc2ab86e097c7 0x24c2bd87bb1126 0x1bec1bb83970732) (w 0x1c1c2ac806500d2 0x2c467882305b2 0x4a25f9c009000e 0x9c01286e109da)) (q (w 0x3bc5a1872689db 0x15ec27584ed102e 0xddc1cb83990126 0x216c5f184d50df6) (w 0x233c41182d917e6 0x1c1c2ac800b0012 0xcb45bd800711ca 0x16644ea44eb913e))))))) (q (q (q (q (q (q (w 0x8841d2824489db 0x2a0c0128029072e 0x273c3838317112e 0x233c411833f1126) (w 0x34fc45f80090016 0x1c472889f09d6 0xcb438386fb16f6 0xcb638586fa862f)) (q (w 0x412221c3bd0885 0x4b4275c129035e 0x273e0138025000e 0xdf417085650f75) (w 0x165c5ec47bb9146 0x2f8e28a88aa96f7 0x1eea5f9c893139e 0x233c4118bf3067e))) (q (q (w 0xc5c461889f0e22 0x1eee00380090016 0xd04461837d152d 0x1c00588cf1046) (w 0x24005885b0012 0xc5c45187bb000e 0x65408247bb913e 0x394192837706d6)) (q (w 0xd0416c82ff000e 0x218c4f687bb113e 0x2bd63898af4952f 0x9142f2838b0441) (w 0xa41698a3d15ea 0x2fce3dd80250012 0x229c0528ae50965 0x11542f586710ba6)))) (q (q (q (w 0xaac13480930442 0xddc1b58369029e 0x91412681f30646 0x19401280690052) (w 0x1eec44f82ff00ce 0x240038bf30032 0x102c21840698016 0x1a6425a84c5108a)) (q (w 0x169c33886130c3a 0x24003823b0442 0xae401580250016 0x229c59c861295cb) (w 0x2ce62f585a70ce2 0x2ce42fa85131155 0x53c22a8ae50492 0xdac1b482690126))) (q (q (w 0x1a415c83a5059a 0x48c09481a3035e 0x2f244f68bad152e 0xa4435886310da) (w 0x19c0328027004a 0xd0416c86c305fe 0x2fcc00c87bb113e 0x1b1c0058009000e)) (q (w 0x1f2a034c89f0682 0x198a54bc3750e46 0x1c26a8bd70a96 0xdaa331c00b0012) (w 0x2b962928377025e 0x152c59cc4e109f9 0x2fce015802717af 0x2fcc401855f0e4d))))) (q (q (q (q (w 0x218c452885f0cc6 0x2400583410d8e 0x1c0348817000e 0xc5c461800b0012) (w 0x3ac1924069913e 0x2ac09b4663870a 0xc940c386ee826f 0x1c4c36f4187870a)) (q (w 0x1d0431388bb1923 0x187413e83750f9a 0x22ee0b1888d0036 0x157c37584970a55) (w 0x31345f987451006 0x27dc05580a910be 0x349c359859d0b36 0xc2c18381871176))) (q (q (w 0x2aac3d38a6513da 0x6c363886510c6 0xd0416c888d110a 0x1c004800b03be) (w 0x125e3eb83e28157 0x164c2c8855f0a8d 0x125c629841b0356 0x349c666859b030e)) (q (w 0x16c13b827d0466 0xc2c183816306ea 0x2a1c53289ed175a 0x218c4368aa91556) (w 0xb64363886510d6 0x1f143b881df0682 0x20241a880ab1022 0x2c004800700d2)))) (q (q (q (w 0x1eec44f83171186 0x2ae10e85de80d3 0xa403483191135 0x28f2034c2ff004e) (w 0x1e9c57244978bde 0x1ff44028749064a 0x2fcc40184d70a16 0x1c19f80ef10be)) (q (w 0xb6417f800b0012 0x2f8c44947498aca 0xa43a788230e92 0x150400480070016) (w 0x205a3b8c7110dc2 0x227c3b889cf0e92 0x1d3c41183171186 0x1c4437085410052))) (q (q (w 0x240058069117e 0x1c9a034c7bb000e 0x17a436b43178ab6 0x1dc62cb880c8e93) (w 0x1eee096818f0209 0x141a44dc72b1625 0x170a44fc57707f2 0x131434b48bb8932)) (q (w 0x2b9631d85dc939f 0xcea5f1c70d1645 0xac410f4c5383e6 0x5ec0be86ee9a27) (w 0x34a625886129a43 0x2b0c4614d338a6e 0x1a469ac377072a 0xa42f48c349a77)))))) (q (q (q (q (q (w 0x24a61ac069004a 0x1c446594d3f8962 0x230c5088c8c9a87 0x2f0c28386451002) (w 0x2fcc40184d70ab6 0x29b428888a707fa 0x1c005806905fe 0x642cb8d430012)) (q (w 0x125e61a8497101a 0x350c40b8349112e 0x2400388cf1046 0x2ebc1244bc38016) (w 0x144c45385f507fa 0x165c2df80250052 0x159457d88c2975f 0x68c2a0858d0ab2))) (q (q (w 0x9c012812d170e 0x208c1a6889300d2 0x217c5e1885b119e 0x30d6003800b0012) (w 0x2ebc45382d31641 0x28445d68c350a26 0x165c362886b10da 0xd2c44b80250052)) (q (w 0x233c411834d1126 0x1c42f8bc310b6 0x34ea590c00b0012 0x1a417f8bff13d2) (w 0x233c411834b112e 0x1c42f8bc310b6 0x4b261ac00b0012 0x9416983ab175e)))) (q (q (q (w 0x27cc4224baf804e 0x68c2a083fd0b26 0xac013812d170e 0x171c1fa886d175a) (w 0x2c845d7824503e6 0x94014834d1126 0x208c1a588970b2e 0x1b144358a11119e)) (q (w 0x2f0c42d8c35101a 0x2c004800710be 0x9c2898bc6804f 0x2ebc12281f30b8e) (w 0x1b14590886b1422 0xa461a880d0b2e 0x224c1a58897004a 0x216c4678823069a))) (q (q (w 0x24003885f1786 0x156c28540278016 0x1c1437e402b89ae 0x2c862b7850a93e7) (w 0x33f2564c0e51591 0x221400d89f70ab6 0x16dc35a830b0b3a 0x2e1e0ef8aab1552)) (q (w 0x9dc119841b0d31 0x2fcc4018b87163a 0x1ad4183830b02c6 0x16f42db83dd07c2) (w 0x2f24555888d0036 0x218c452886b150e 0x217c467882303be 0x9c36688651552))))) (q (q (q (q (w 0x2c00480070032 0x1b7c38380c0970f 0xb744fb4baf86ea 0x2f0e442801b05be) (w 0x1f2c5e18baf060d 0x223400d8b1d0e46 0x1c004800b1046 0x34540a788688f97)) (q (w 0x3245ea8893100e 0x2c004800702c6 0x2a9a032c06900ca 0x1494294871f092a) (w 0xb7c16e815902ce 0x194185830f0d6e 0x208c442801b0f96 0x1c00580091006))) (q (q (w 0xf742cd85b88037 0x189c3148bf30036 0x77c5278b870c3a 0x6442f88cf1046) (w 0x2aa40058009000e 0x1b3443287a71556 0x1aaa00dc223004e 0x107411684b50572)) (q (w 0x320c2ec83f503e6 0x166445988530cc2 0x16e452c861d0b2a 0x2c0048007199a) (w 0xae45f8406583be 0x320c2ec81f3045a 0xc3e00586610b4e 0xe241ca80c11145)))) (q (q (q (w 0x106411847cb80d2 0xccc0f984198f26 0xbfc187880d0f96 0x24453822300d2) (w 0x1bb23e5c0070016 0xddc1ca88c30c9e 0xbfc20c81f30666 0xe54050441980d2)) (q (w 0x28618080690712 0x105c1da818f0125 0x7cc10d822d0572 0x22cc05083350666) (w 0x1f2c45b87130832 0x229c03482ff0c3a 0x2860ef83010446 0x1664429862d061d))) (q (q (w 0x28451485b71166 0x2400381df00ca 0x2a1c4328aa90016 0x218c532886b0fda) (w 0x229c00d80270d9a 0xff43c9401b9a7a 0x92410981f3101a 0x1c014801b112e)) (q (w 0x1a4012800b0012 0x22fa00dc8a7004e 0x125a00dc01b14a6 0x1960058009000e) (w 0xcdc050c39301fd 0x1a417f80070666 0xed42f082d4845b 0xcc4046818f043e)))))))) (q (q (q (q (q (q (q (w 0x19c004800701fe 0xe540bf421f80d2 0x87c54683351146 0x29b43678065045a) (w 0x233c411885f1a86 0xbfc0058009000e 0xcd2032c01b00d2 0x1a417f817f9a6a)) (q (w 0x9c366886314ca 0x24003806510b6 0x135c590430f8016 0x10645f988028833) (w 0x125e0058009000e 0x17d220fc069083e 0x1bf4380870d0ba2 0x394474841e8f27))) (q (q (w 0x1b3443188a5061e 0x1c032885b004e 0x1e4a187c00b0012 0x22ca20fc069072a) (w 0x15ec5fb80930436 0x229c20f80690ab2 0x2c004800710b6 0xe54199802b1006)) (q (w 0x229417f84971186 0x9c00d86cd10c6 0x24003806510b6 0xc3c0348d150016) (w 0x6c072817e8037 0x218c532806905fe 0x1c032885b0d9a 0x22ac013800b0012)))) (q (q (q (w 0x200c5f9885e8037 0x34ec19a80e50832 0x2c03482ff1186 0x34fa032c009000e) (w 0x1c1c19986fb0566 0x1a417f83950206 0x1a468a80650127 0x1c07f833480cb)) (q (w 0xcd20bfc06905fe 0xe540818093033a 0x22aa049c06905fe 0xe4c19a80e5092e) (w 0x24c461806905fe 0x64534880c861f 0x228c06085f10bd6 0xc3c0bf83770712))) (q (q (w 0x218c53288a500ca 0x6c01380690d9a 0x24003800b119e 0x2a320bfc0931186) (w 0x3041168807043e 0x17cc38886d50a2e 0x6c034817f117e 0x24003800b119e)) (q (w 0x2b14406401b8126 0xb5400c821302ff 0x2cb41d883ad0e26 0xda419982ab03e6) (w 0xbfc033838910d2 0x1944358a1100d2 0x1b244318a65114a 0x216c01380931186))))) (q (q (q (q (w 0x24003801b14a6 0x5fc00c40658016 0x92451e821303e6 0x2c00480070052) (w 0x228c0608069004a 0x1b244358a1100ca 0x230c00d8a5310b6 0x2400388cf0126)) (q (w 0xf8a003c0270016 0x15dc57140098fba 0x6e37380c08017 0x141a012cc530b89) (w 0xff4013c4d70ab6 0x1962f28a888053 0x1bea033c56f16d1 0xe5419c40698e0a))) (q (q (w 0x76416e830a8127 0x21745e0880682ff 0xe416b82d905b6 0x27f210fc0070076) (w 0x75c4f8422d8712 0x5f408642ff83ba 0x142a086c0ed0a16 0x1b92187c50d0932)) (q (w 0x15942c5441f8a96 0x14360de8208892f 0x22461c8b150dd9 0x316442f4793800e) (w 0x30dc40647cb85de 0x201c4ef863b0c8a 0xf44318a650f96 0x21723e5c0070076)))) (q (q (q (w 0xe436287cb145e 0xe8a3e5c0070076 0x5cc1d8831505de 0x28bc38886e102e2) (w 0xe404487cb10b6 0x1c42c80870076 0x278c2aa885e8f97 0x2032442c0070fee)) (q (w 0x223631d86451196 0x221437087070f95 0x1fdc4f1862d0032 0x19bc2ef47cb800e) (w 0x123c62848858b4e 0xd0416c8a729127 0x228e0b6814e912f 0x217a453c1710365))) (q (q (w 0x1c3fb88ab97de 0x1b7a459c7130dc2 0x1c4c45988b78c6e 0x22fe2b789209167) (w 0x1b82461c1710dc1 0x1c3fb806b1156 0x6cc06e885e9157 0x121431c82890636)) (q (w 0x28c445980870dbe 0x1c1db87f71156 0x121431c48ab8dc2 0x1b7c3e58287119f) (w 0x22ae45588b30dc2 0x1f2c3c9863f10a5 0xa04500479385de 0xbbc4f08369029e)))))) (q (q (q (q (q (w 0x1b940b98765000e 0x1c04387f70f26 0xbbc3a7831513d2 0x1c4442d88b30032) (w 0x1e4e455870710b2 0x1b144318a651599 0x21643c9880711d3 0x1c1c388885b10ba)) (q (w 0x1c44647939156 0x22ae1408266911b 0x155c27a84f3085d 0x28bc3c949f182e6) (w 0x1e4e003803b0072 0x27f6406863b0bbd 0x28f600387f71611 0x2162092c5130249))) (q (q (w 0xbd4081880711aa 0x6a43938c5b10ba 0x5e44f88125102e 0x16342c588450346) (w 0x156c604802b16fa 0xb43f987d309ae 0x150401c803d006e 0x200c3fb8bef04de)) (q (w 0x22c2a984d10a96 0x2eb443188a514ca 0x6437286c510da 0x1c592885b147a) (w 0x2c4c4fe868e824b 0x207440f8a5b1792 0x1af401d803d0b16 0x135c2ad8007098a)))) (q (q (q (w 0x152c40185410c3a 0x1fdc36d8b070032 0x208a4fec007024a 0x17cc404892d0f26) (w 0x214c16b85110da2 0x200c26b85551462 0x642a589fd108a 0x49436d87f7160e)) (q (w 0x16c436246d1800e 0x135c368885b13fb 0x28c440188530b32 0x1fdc36d854b0aaa) (w 0x1b46003812505ae 0x176c3b84a3d8dc2 0xf41ed842b0b6a 0x1dc600386bd0076))) (q (q (w 0x33bc4fb864918f5 0x141c074880d0802 0x20242ad802b0bd6 0x14e40ef81e11006) (w 0x5ac086817f0616 0x1dc427e8431018a 0x2aac5e488a51546 0x218c436834d1552)) (q (w 0x205c268886510d6 0x1fcc3e985130d8a 0xb5c01b808b005a 0xf434486d10c3a) (w 0x1f2c41186310d7e 0x1fdc09289e302aa 0x17ac2ed410d800e 0x33342cb8809101a))))) (q (q (q (q (w 0x2c5c4328aa90b6a 0x13dc06d83db102e 0x278c411810d09f2 0x1af401d87f70f96) (w 0xf436881250c3a 0x27f2086c0070d7e 0x434429817f8b32 0x11e422d410d85ae)) (q (w 0xb5c150885294e7 0x2a9e2b786ea8543 0x13dc36180db0a3d 0x278c31883ed09fa) (w 0x43436288650542 0x1afc36881250fee 0x2bcc3b8410d800e 0x5ac27e84f907da))) (q (q (w 0x14dc23c845b13c6 0x43426b88030a72 0x49430e808b0fee 0x43600386bf0da2) (w 0x49404586a509a1 0x17ac40642a1800e 0x16d466685971012 0x2c56388885a8d4b)) (q (w 0x1a94415886b0d8a 0x208c37082a1086a 0x187401e803701be 0x120c1f683db09f2) (w 0x49435f86d109ee 0x2bcc59a46a5800e 0x214c370871110b6 0x1a9431a89e30032)))) (q (q (q (w 0x1afc3fb84f707b6 0x1a9600386d1024a 0x64086870711e9 0x1c42d81250d42) (w 0x2c86484886a821b 0x1b825c3c48307d9 0x1b82086c6d1021a 0x1a94368810d0d9e)) (q (w 0x214c31e8b3a821b 0x1fdc31a89e30032 0x2f2442281250c3a 0x176c40686c510d6) (w 0xec01e86bd021a 0x92440447f7800e 0x1fdc06f88231726 0x21945548a2903a6))) (q (q (w 0x203430e80370d8a 0xf435e810d0bb6 0x4945c384fd0076 0x2c5400386d10d7e) (w 0xa82368c6d10dc2 0x2aa43b8843108fe 0xdc51e86c510ca 0x144442d81250c3a)) (q (w 0xf408686a50da2 0x5b41b6410d800e 0xa8638386e0824b 0x1c2352c00713c5) (w 0x1c50d4071800e 0x1dc60038a008da3 0x2c223fbc00715fd 0x1c31a485b800e))))))) (q (q (q (q (q (q (w 0x278e0038b068c6b 0x20d2500c00717dd 0x1c4654835800e 0xf6003803c9197) (w 0x22a01dc0070075 0x1c01c408b800e 0x21e00380868073 0x22247ac00711e9)) (q (w 0x1c66b4089800e 0x28f60038cca9437 0x28c257fc0071931 0x1c5d24a31800e) (w 0x1dee1dd877a800f 0x205a583c2d916f5 0x24040078011001a 0x138468b8b0a902f))) (q (q (w 0x1b1c50b8b349203 0x8c01085bc9613 0x1c4c16986b08b7b 0x34008885c962b) (w 0x2a0a486c90d001e 0x19ec5f24b7b8e16 0x17625d7c707174b 0x56c6364bc18422)) (q (w 0x56e29585230302 0x32fa0c0c169029d 0x23c34144dd89ba 0x1ea25e1c2b50746) (w 0x23423d4ca2b114a 0xbf442e48d18526 0x126c2024bc785f6 0x126e2b286eb0a0e)))) (q (q (q (w 0x38a5f7c7251091 0xfae0b983eb002a 0x2fc619b8d130669 0x1802281c6b70a05) (w 0xb4c3544bf38c3e 0x10d466c84368d53 0x16e435a830a9813 0x4ac05b8104986b)) (q (w 0x1c841754c51825a 0x1bbc1bb8a7885d7 0x2a4e5328a9298a7 0x316e1c1864d0de1) (w 0x31b626b8c4514f5 0x14f263dc3d1170d 0xf441f84c838296 0x226e44d86c4991b))) (q (q (w 0x17fe29185ff0dd5 0x16e264cc14b06dd 0x1b822dcc6c5142e 0x69c2c64a178e26) (w 0x332e30f8b5a997f 0x123e247849d0d1d 0x2a52506c4e91419 0x339a54ac8a514ca)) (q (w 0x15e42854cd7893a 0xe0c3764cd981da 0x322c19c4ce78c9a 0x6142854c8b866a) (w 0x2c4a68ac6ef1a27 0x2c7268bc4d70ade 0xbb41994d358c52 0x34062b48d009a77))))) (q (q (q (q (w 0x38269ec51114d9 0xb646234d3f802a 0x165c55485b4988f 0x74c5ad4d4590ca) (w 0x2c065808b189a8f 0x2c044318a65176d 0x12f43258cc29603 0x2ede2cc8cca9633)) (q (w 0xcca665c2ed17fd 0xa844984d49872a 0x197a02fc05f1602 0x6dc2db465f97de) (w 0x1e7416149318b3a 0x2fbe10487811603 0xc9a6a5c7a70a45 0x72c5634d4d85b2))) (q (q (w 0x1f743d282c2958f 0x33426a7c3e30f4b 0x310a668c7450806 0xaa6a8c51301ba) (w 0xcca395c6c50e56 0x144c27c4d538416 0x2ac6558842e9aab 0x2fb26abc1c503d9)) (q (w 0x1c2c6594d5987a6 0x357600980e09ab7 0x357e2878a3f1585 0x286a631c37d18c5) (w 0x17c55a4a1b801e 0x4400788ca956b 0x2be46b0c05f001a 0x34008880c95f3)))) (q (q (q (w 0x10da6b1c05f001e 0x3172250c4330942 0x7144554c5d8b4e 0xef61de8ca89157) (w 0x224a10bc5ab042d 0x167c59e4893813a 0x313e2588c4e967b 0x32021e4c3c9191d)) (q (w 0x16645f94c818786 0x323e4588cb097e7 0x349a5dcc0991771 0x18f448e4ca98696) (w 0x32b60198cac923b 0x33ba000c6e70001 0x8417f4cb1806a 0x19f4048867e85ff))) (q (q (w 0x17c0b580708cfb 0x18963128cfa8cff 0x6a000c3010001 0x17c50d401b8446) (w 0x92a677c2b31437 0x11c1264cfb808e 0x35960cd8a1e9a4f 0x10cc21a847b07e1)) (q (w 0x1a026b4c4131acf 0x19dc37d4d6b856a 0x2f9633b8be49adb 0x2e626b6c39f1ad9) (w 0x11cc2684cdd99ba 0xae41234d6f893e 0x16d26b8c1d303e6 0x340034d738b2e)))))) (q (q (q (q (q (w 0x2fc0a6400780be 0x35de0ef894e9aeb 0x35e64b182e112c1 0x1bce3df887b0de5) (w 0x21a6bdc20d0491 0xb845a14d7d81f2 0x127c6854b4386fa 0x148c0c18136893f)) (q (w 0xf8420e41378a52 0x16642d841838982 0x13061a38960883b 0xdba294c5f119f5) (w 0x6546ba45b1828a 0x35d600a80fe9a17 0x35fe0468091081e 0x360600b845304d1))) (q (q (w 0xff452289250a1d 0x284443f8ce4924b 0x361615682669b07 0x361e30986170b5e) (w 0x1bc46c4cb751815 0x3636159821c9b17 0x1762685c16d1a15 0x17c19b85db1aca)) (q (w 0x17c0088d069acb 0x1dc422585369a0f 0x112e02f84e700e2 0x363e02f86a50c29) (w 0xc6a6c8c0d9013d 0x33bc19d4d938512 0x446824d958df6 0xa2418c4d0580be)))) (q (q (q (w 0x15240384d978dbe 0x17722a6c05f0a9a 0x9f41834d998816 0x228a6cdc1e11452) (w 0x228e1b78369032e 0x1c2352c05f0d49 0x17c50f407180be 0x12e02f804a943f)) (q (w 0x1b42024c05f0091 0x17c51146d180be 0x1dc602f87709447 0x216a3fbc05f0fed) (w 0x17c31a485b80be 0x278e02f89e28c6b 0x20d2500c05f1401 0x17c008483580be))) (q (q (w 0x3602f800c8023 0x28f2007c05f001d 0x17c57f4a3d80be 0x17e02f8a3095ff) (w 0x2f62518c3651b09 0x10f43a34d8587fa 0xdbc0cb814e9b3b 0x19ee33d86fa9b3f)) (q (w 0x176a6d0c5eb081d 0xc4a466c5d9119a 0x1c4457f4da383ce 0x193c3948b109b4b) (w 0x1b8414488ce8e53 0x27445118a88919f 0x24c19980fd0d7a 0x2fa2511c213072a))))) (q (q (q (q (w 0x1b5a5f4c5110bda 0x17e26d3c5f30a22 0x36a636986d50a2e 0x14dc0a2844f00e1) (w 0x36b62708b0b1b57 0xa2a6d5cdab0a71 0xcda350c6a70d42 0x36418a46a78426)) (q (w 0x36c61cc86fa9b5f 0x99a6d9c5e51629 0x73e30b8613039e 0xec4167817100e1) (w 0x18b41344267875e 0xdac15182fb05aa 0xa1c038816d024a 0x49638883af090a))) (q (q (w 0x185e17982f110b1 0x25e44d3822d12a5 0xa1416a4db59312 0xd3c0208a769b6f) (w 0x1b34552810e94ef 0x7b2552c34f0082 0x36e618980e300d6 0x36ee2d585a90071)) (q (w 0x1126dec17301c5 0x1cf26dfc7450e66 0x19c4003477f8efe 0x1c19b4dc18ce6) (w 0xe4c55a82ed0722 0x3400888589b87 0x37166b28bfe90b3 0xe846e3c0fd0671)))) (q (q (q (w 0x17ac33c8d989b93 0x17ac20489d09b33 0x13f408b84f693a3 0x1a633680689b97) (w 0x1b344328aa9149d 0xbe417b810c9b9b 0x278e38289e29b9f 0x8726e8c7fb0861)) (q (w 0x4c465a4dd38562 0x32d60f5831a8263 0x1c26bdc1e71af5 0x11cc1ec4daf9b5e) (w 0xc22239c3e50862 0x13f40628a15942a 0x185e30b83189bab 0x13844808b0d0a79))) (q (q (w 0x376617783189baf 0x92a6edc389075d 0x33726eec2d30bca 0x3c42c4cdd8b3e) (w 0xde41bd89d690b3 0x20c64188c0a9bbf 0x378630f85991945 0x378e0ca80bf0209)) (q (w 0x20324edc9db0645 0x2234322863f18ba 0x22365278952901b 0x308a6f2c5990b71) (w 0x16ac3604c238c7e 0x2724696896e9bcf 0x2d02696c9c312b6 0x2d026f4c6c514ce))))))))) (q (q (q (q (q (q (q (q (w 0xff44cf4ae195c2 0x1ca44e14deb937a 0x272a6f6c9cb137a 0x1b144d64def8aca) (w 0x340e68189c49be3 0x25926f9c59f0b89 0x360c4b5896d148a 0x29164b5897312de)) (q (w 0x1c26fac16b0299 0xbdc18980df03d2 0x67c0cb853a9bef 0x2b7e56f86ee9bf3) (w 0x37ee15a82ad0c29 0x2b7c4e38de51399 0x26141a08b0895bf 0x24926fec9c71396))) (q (q (w 0xf2c1f7492581de 0x11ec1f943ef884a 0x2e46fa44258852 0x23404885848853) (w 0x271c59a89ca9beb 0x38064e68af31bff 0x1b144e28b331391 0x1bbc43e8ba1153a)) (q (w 0x38065b58b339c02 0x22a701c0c11311 0x2642702c4e709d2 0x1acc35a898f1bc2) (w 0x2cce1bb8b330182 0x38026f0c2ed0629 0x2cce1bb8b330bd6 0x2aa700c00d0031)))) (q (q (q (w 0xf2c20740ab8bd2 0x2b7e0e98ade9c0f 0x38264c2834112e5 0x2242705cd7712c5) (w 0x33a44b9489199fe 0x273400d895c99d3 0x1a0c6b04cff9326 0x273470486c69c1b)) (q (w 0x12a42748c829c1f 0x31846c34c83801a 0x65c0a64c61856a 0x139c29f4d8782da) (w 0x1fec26980151b0e 0x20ac4358df09c23 0x1bde37b86de9be3 0xab41bb8adf0515))) (q (q (w 0xac42ef8b6b054e 0x2b7e3b88559056a 0x2cca709c2d116bd 0xe8c2588e13176a) (w 0x1dc42738adf0022 0x29b437b819f0ab2 0x139c2158d870a7e 0x134c64683f3002a)) (q (w 0xf6c3fd83ef084a 0x2a6a1f7c6e50902 0x2441d146f795e6 0x2bce10985de95bf) (w 0xfbe372854b07dd 0x2cce372854b1c21 0x323400b8c4f0021 0x67c2a5848109a6))))) (q (q (q (q (w 0x1b94599852d18c2 0x12c400843ef87de 0x2ed607789389667 0xc6256fc08f15bd) (w 0x3044ca4c6182e6 0xc6c17980e29c23 0x134c3724e138626 0x385e17d81ee9c2b)) (q (w 0x3856372854b1c29 0x186270cc4b30021 0x2cd44d44e1b84c2 0xf6c70ecdf11356) (w 0x2cca710c7f71c3f 0x274c1b2853f033e 0xf3427386191bf6 0x152c710436587a2))) (q (q (w 0xfbc70a83650dca 0xfbe1778e1686cb 0x270a1b2cb2506c9 0x26ea599c9bd0c9e) (w 0x2cce59986450c7e 0x13ae096888309d5 0x171a441cc550d8d 0x6642144e178a06)) (q (w 0x388e1be89789c43 0xccc01c8215000d 0x15943944e25866a 0x2f7e5ef8d789c4f) (w 0x35e629b8e210a79 0x1862714c56514e1 0x379a715c5af04be 0x7ac1894e2d85e2)))) (q (q (q (w 0x38c604686849c5f 0xc22610c6451841 0x38ce4c0896f0682 0x25f271ac1b11885) (w 0x264271bc98d11fa 0x38dc322898111fa 0xd041a689369c73 0x184c15786189c77)) (q (w 0x38fe05b80389c7b 0x85e6b082171195 0x78a465c2e11305 0x2c4c4cb41e38efe) (w 0x85419d477f934e 0x9e434742158d7e 0x85401d42798d2e 0x85635f833b1436))) (q (q (w 0x25026b0c7271285 0x11546944e418e4e 0xe401d83389a53 0x96c165828a9c87) (w 0x34ce22a8d328597 0x2642722c1690129 0x38e43754e4796d2 0x39262b289cc9c73)) (q (w 0x25b205fc0bf0071 0x25ba725c98f0002 0x263a726c9910002 0x3352723cc011c8e) (w 0x1c19c4a5794ae 0x32b42e34e4f9436 0x373e6e786c09ca3 0x258c31f834b1c51)))))) (q (q (q (q (q (w 0x1a729ce4b129e 0x1f404a4e5581fa 0x263a04ac6bf0a7a 0x264449c8975124a) (w 0x10a2492c987131a 0x375c5868429811e 0xcca6ebc4e11af2 0x38f43424e578436)) (q (w 0x16644d44e598c26 0x39761778cf69cb7 0x22404580871c19 0x398611c82b69cbf) (w 0x177a731ca4f1299 0x2a2a732c4ad0962 0x225a545cb690c7e 0x25b44ac897f03be))) (q (q (w 0xbf43604e67938a 0xd0419c885c9cd3 0x1baa735c0390076 0x2ccc4904e6d9666) (w 0x39c631d8b909cdf 0x4260ac2fb1829 0x139c03e8d331c7a 0x964730828a9a67)) (q (w 0x27245248a9a9cc3 0xfbc1b44a49938a 0x39bc36243ef8d42 0x272430f8a489cdf) (w 0x77c4a94a49938a 0xa8c1d74e7392ce 0x33344ac4e7586d2 0x2a6c4b64e779536)))) (q (q (q (w 0x12c43414e779cee 0x23c647883b29cf3 0x15644d780790dd5 0x18ec008841f0afa) (w 0x14b44e98d291c7a 0x387c70a83d10dca 0x1e6592841f0fee 0x3862296c5e707e5)) (q (w 0x7fc4bc4d2984b2 0x13144cb4e1992a6 0x1a7469483ee9c3f 0x2c41b285f10dbe) (w 0x5243b883f3084a 0xfc427380790a7e 0x107c3fd86e50902 0x441648e6087df))) (q (q (w 0xfbc2fb867d0966 0x2c41b28e1b0292 0x14fc3b88425191a 0x12041f884e700f2) (w 0xfbe20f87fb0dca 0x37c436f8bab0d41 0x5c1ed8b6b04da 0x1a7c478426d87e2)) (q (w 0x32341b2826d13a6 0x5340c6808d0ee2 0x14fc00a855107de 0x12041f884e700f2) (w 0x9b620f87fb0dca 0x23c1368e591c39 0x32341ed83ef029a 0x1e429f8551002a))))) (q (q (q (q (w 0x1b9424083f109ce 0xd94356841f0ff6 0x3872136cb2500f2 0x32341f98e1b0bc6) (w 0x9b424083db0ff6 0xfbe372854b0ee2 0x38744fa827f0759 0x6343b8836507b6)) (q (w 0xf3429f8015029a 0x38542a884e700f2 0x12041f985e307de 0x1e613686e50a96) (w 0x1b94240854b0a59 0x9a203cc26d00f2 0x5364f0836f055a 0xb121b2c4510021))) (q (q (w 0x147a162c7450f3a 0xfbe27b84fd01ba 0x3412212c2f5178d 0xbf464c4481801a) (w 0xd8c228853e8a5b 0x1a766418a0c8cfb 0x1bb234fc28306d1 0x131448446a19666)) (q (w 0xd2c1a789348d5b 0x50e0a1853891e3 0x24264b3834112f1 0x274e4b2834112ed) (w 0x12644278b731679 0x16842e14bab891e 0x2f1e06c831a8b43 0x21fa641c0fb0071)))) (q (q (q (w 0x277c4c04c8d9082 0x2d044bf4c999322 0x32665998c9913be 0x34164e18c930d1d) (w 0x270a694cdc30669 0x110a588c9bd1622 0xa046ab4df1892a 0xf6c5c2826c9aaf)) (q (w 0x36ae3b88daa970b 0x385601a80330b8d 0x302a71ec26100e1 0x164a0fec1fd0cb6) (w 0x51471e4e5982be 0x170a71ec36b06d2 0x34683448d891a 0x27404c85929a0f))) (q (q (w 0xfa42a484869cc3 0x121e317844f099a 0x13361c5838d0901 0x131e4eb84c716b9) (w 0x152632c84030b85 0x1744fd87f9098d 0x1dc41688dda898f 0xbbc2d880708c5f)) (q (w 0x79412f828a8b63 0x1fe60f5874e83cb 0x38f273dc4e109ed 0x108273ec2f50712) (w 0x39fe04e809707fa 0x265a6a9c2f71aa5 0x152c4d64b899712 0x3a0e42d89a69d03))))))) (q (q (q (q (q (q (w 0x2092742c1eb0489 0x2d9c29d4e879076 0xb6c3984b678a6e 0x3a2e156836a9d13) (w 0x27fa266c4cd06d5 0x12a426649ff833e 0xdba266c1450a7a 0x6c431a4e8d85f6)) (q (w 0x3a3e38986e3076e 0xc52056c0ad0195 0xd045954e9182de 0x218643082449657) (w 0x1a72490c6451241 0xab4130838d0a9a 0xbf40a5852d06d6 0x1a76268842e8a9b))) (q (q (w 0x1a92749c3771821 0x3a56372831501b2 0xb2c48881e50441 0x1b6c0f582cf1d0a) (w 0x2a62165ca3d0ee2 0x3640d881751bc6 0x1b9474a86a505da 0x384a165c0470596)) (q (w 0x152c3b8855103d6 0x51461f85b09c27 0x35e422b87928b63 0x1a9431985b101a6) (w 0x351a61fc6e50c62 0xbc461f4d478c3a 0x28e274ac3130636 0x1bac24d8cd90c9a)))) (q (q (q (w 0x26f42b289410fbe 0x1acc2cd891f11d6 0x21945548b5b1452 0x1b1443188a514ca) (w 0xc4c35f8e949d2f 0x3a5c74dc1d31d33 0xb2c70986e50c3a 0x1fdc2fb85f5082a)) (q (w 0xebc36d828a9d2f 0xbc411082b10556 0xb3c74289110626 0xeb2145c77103d6) (w 0x3a1408e82210562 0xf4c31c842f059e 0x1e4c6b787fb08f2 0xbcc04a82f101ba))) (q (q (w 0x1d3c48883130636 0xa2c3728bfb1a8e 0x391a3fdcb6b008e 0x218c5328e9d8aca) (w 0x351c362874f1222 0x2dac3fd8e130dca 0x1fdc2fa85f71d2e 0x29947248e6c8ff7)) (q (w 0x165c0e985b7104a 0x2fca74bc61d137e 0x326421c887b107a 0x24441898993012a) (w 0x27145fd8e970e9e 0xb2c14586e51933 0x19142fa85f7008e 0x1fec4df87f71392))))) (q (q (q (q (w 0x264c4ef89829d2f 0x18c461f85b11bc2 0x16c637286330d4a 0x16c427384e90f25) (w 0x79c2db882514ca 0x3a64372861d03a6 0x3a5c70986e51932 0x26fc4e485970c8a)) (q (w 0x16c63fb85f70ff6 0x2ac23fdc4ab0d09 0x12d42cb8645170a 0x165c5ad4ab18d1e) (w 0x32662708d54987f 0x2e845b98bc91561 0x13da558c87d10fe 0x152c4d54d558a26))) (q (q (w 0x4b406d89aa9d2f 0x3a5c37286a50362 0x144c4d5412d808e 0x306a096c12d1d2f) (w 0x1b144318a651bde 0x17dc2fa812d1386 0x306a096cc210fee 0x152c4d34e998aca)) (q (w 0x3a8673d89a69d3f 0x1a9435981b11559 0x3a7c750826d170a 0x21944318aa9114a) (w 0x9b602385650d8a 0x9b61368513134d 0x2fcc5b484390e2d 0x2194431883d14ca)))) (q (q (q (w 0x2ab62b28e6e8e2f 0x17dc2fa812d04da 0x326c469412d8fee 0x3a0473d89ac84db) (w 0x39be28989ac91a7 0x1fdc2fa807911a6 0x11c55886ea91a7 0x17d42b289c90c8a)) (q (w 0x234c30e87f70bee 0x17d4737812d137e 0x882096c12d0fee 0x912469c2ab0392) (w 0x7cc15c8ba1177e 0x39b43948a8b10fa 0xd3449c4ab18c3e 0x33944d54bbf92c6))) (q (q (w 0x152c362886314ca 0x1b92737c6e50fee 0x742737ce6f1d3e 0x28845628823049e) (w 0x1aec35f84e709d2 0x21ac38b883d1422 0x2d6c36281d310ca 0x7464b7896d0c3e)) (q (w 0x25141a68def14e1 0x2c9c4fd48239666 0x343c5558bc908ca 0x21ac5848b1914d2) (w 0x2c5c1a6898910ca 0x245c45489a900c2 0x259c4d5893d11c6 0x18cc74f8ea19666)))))) (q (q (q (q (q (w 0x18742a5877104de 0x9d449881e29d3f 0x28443488cd3158a 0x21944358aa91792) (w 0x241c44c86c516b6 0x3a8e2cb896f19d6 0x326c56184db005d 0x16143088d251322)) (q (w 0x240429e877b0a92 0x2ce468f8def1616 0x2e146b989ab09c2 0x284453288a503b2) (w 0x21ac4318b5b1552 0x23cc4a28b1710ca 0x165c74f89271172 0x187435281551d46))) (q (q (w 0x88c2d8812d1cde 0x22017c7f70bee 0x2b540f0805d0776 0x28a46b988d708ca) (w 0x2aa45e48a1115b6 0x2b6e322886510d6 0x554751802f0d8a 0x39bc30e82230d4a)) (q (w 0x17dc2fa84150b62 0x165c0e8402f8fee 0x208e599882303a3 0x1b1456d80571d41) (w 0x11439b87dc9d43 0x3241dd811307c6 0x35cc56a834d0352 0x284455180591286)))) (q (q (q (w 0x21b456d87171552 0x1384362886510d6 0x2ccc0e888231d42 0x3a7c30e8223005e) (w 0x10542d8812d1cde 0xbe3fb85f70bea 0x5dc3bb8847191d 0x347c58589010b0a)) (q (w 0x16d40f08b390aca 0x22c44758b53170a 0x21b45d688651552 0x25041a68b190d8e) (w 0x336451c41d192d6 0x744359859b0936 0x2294475891f0c9a 0x2c644d386a502aa))) (q (q (w 0x218c53289bd0c3a 0x25ac4a0834d0d8e 0x10542d8812d1d3e 0x1fdc73785f70bea) (w 0x218c5328b3f005e 0x4b44a0834d0d8e 0x7462d8802f12d6 0x234422187c31125)) (q (w 0x2da437684670922 0x16d4661869117e6 0x7445b58b331376 0x2aa441e8bc914ca) (w 0x1b1c432886b10c6 0x26f44b58941069a 0x39bc30e802f11d6 0x4b42d887f70a42))))) (q (q (q (q (w 0x74620f89ad005f 0x14f417d84570219 0x36b40a2854d099a 0x27ba248c4e10aa2) (w 0x2e845e48a2919a6 0x136c26c887d10fe 0x264c2b2826d0dd6 0x18cc0aa89ad0922)) (q (w 0x22f40e8861d0d4a 0x16c44b8892b11ee 0x1fdc4e486450b2e 0x1e8a0e8c02f137e) (w 0x133622184918faa 0x347c5f984390a79 0xf6c43d8b39107a 0x13842b28a491836))) (q (q (w 0x7444e28e81135a 0xbc4df89c90c8a 0xbe3fb85b1025a 0x1fdc2fa82cb0bed) (w 0xdc413a8bd4825b 0x2fcc56b883e83a3 0x187474d8b5a8597 0x17dc0968e130dca)) (q (w 0x27042cb89cd0fee 0xbc4d7412d805e 0xa44348454d883e 0x28445e486491816) (w 0x1c5e06d8c988b63 0x330c34c8647180d 0x24042c281770eee 0x2e1427e8d1f1616)))) (q (q (q (w 0x7845548bc90b62 0x2c5c5ad886510d6 0x138438b8949069a 0x1a940aa8551135e) (w 0x4b44b9854d0c3a 0x24bc2fa85f70446 0x272c4e688fb1182 0xbc4e085970fee)) (q (w 0x20f421c8bfc825b 0xc4c3a78865012a 0x1b945fd8d470d8a 0x271c30f8597139a) (w 0x4b44d7854b1396 0x1c5e01787f71382 0x18e417a83890d3d 0xf6c2418dd71bfa))) (q (q (w 0x13842898c9909ee 0x14f400a8a728e6f 0x13f468f80e11202 0x25241a68b0907b6) (w 0x25cc2a68bfb0e6e 0x26bc270854b0e2e 0x27342fa812d138e 0xbe3fb802f1396)) (q (w 0x38609482430635 0x4b62d684571a65 0x244a2a6cb89134d 0x217a2fac91f1cfe) (w 0x1c5e0068011001e 0x2d9a336c66d0df5 0xeb239bc06d090a 0x65c3804823859e)))))))) (q (q (q (q (q (q (q (w 0x211e07a8b2a907f 0xb0a449c1e70635 0x66c09544918922 0xe6438b49018322) (w 0x27be2cf8af6923f 0x28e6047808d0d01 0x12bc25583d90115 0x2b6e0f589109493)) (q (w 0x1bf257bc6af005d 0x247e3838b1b123e 0xbc57b86750cee 0x94c26682c295ef) (w 0x1a4434784610916 0x26a44d586010c06 0x2f24432883d16d6 0x26aa245c6c510d6))) (q (q (w 0x2d3424544cd976e 0x9bc31d85211312 0x2c6c11187711c3a 0x12ac5b3448b8e0e) (w 0x1bf451c848b1ad6 0xbc3838cdb0df2 0x122e3fb85f715ee 0x116a505ca0b1285)) (q (w 0xe64240445b8956 0x18cc7154af7872e 0x26b2298c7710a62 0x122c01787071636) (w 0x14dc685853e8917 0x2d3619e89709673 0x26bc5c4ce231311 0xbb46e18e2497ab)))) (q (q (q (w 0x301e0e1803a97fb 0x13ae06e851509d5 0x203a64cce3f0629 0x203e5b98a5b0aca) (w 0xeb266cc00f1c01 0x18f44e34d0b965a 0x22c34e4d339666 0x23c718469d807a)) (q (w 0x36b615882209a8f 0x37f61fe8d8315a9 0x380619e8349126d 0x1b8205dc0bb01c5) (w 0x388e38788b70ee2 0xa246c980bb0625 0x1b843b88da90177 0x388c592871119b6))) (q (q (w 0x2d9a712c48b1b53 0x47c6c94b679bf2 0x384c14587710daa 0x47e59287110dc2) (w 0x380c145c48b1c4a 0x2b865708a4e9bf3 0x1532712c7111479 0x28f469989af1b06)) (q (w 0x269c4d586890e22 0x122c6fc85f30bde 0x1b745fd8b669b07 0x14fa5b3c7030dfa) (w 0x116e00a84e908b6 0x1b541db85170365 0x12ac5b38771050e 0x336c51e83991ad6))))) (q (q (q (q (w 0x1c0c37e87eb164a 0x1fdc2fc8d830916 0x30e061845a9bf3 0x269a22dc61f12d9) (w 0x135412281f316f2 0x361c1db853f0242 0x1dc406182cf0512 0x146c2558b670e6e)) (q (w 0x2f7c36a8b6b1ad6 0x40c5928a3d0732 0x1c0c37e87eb0c76 0x17bc6c185f30516) (w 0x375a061c48b1bf2 0x13dc0b580790d4a 0x152c36784f91616 0x122c06184e11636))) (q (q (w 0x2e40b580e28187 0x122e30e868e8517 0x203a39bc5171885 0x136c38e480f8c8a) (w 0x1ac420b84ce8e3b 0x2c2e06186d2882f 0x25f25b3c4790c71 0x1c445854b799c82)) (q (w 0x194c1028df29617 0x192410085c48ca7 0x27ec58e89d713ee 0x6060c681808403) (w 0xfaa324c18d1c89 0x118422143eb89ea 0x35ae0488d808887 0x39ea230c4611be1)))) (q (q (q (w 0xea44614d818a96 0x2d662d58b589187 0x3a12699c5bf1a65 0x13d46eb4d83859e) (w 0x6e180801a89eb 0x364265ec2ef1979 0xbbc0a64d8780d6 0x36461c58e74829b)) (q (w 0x29ba162c09b0589 0x15dc5494a6f8806 0x1a7601b869c8aef 0x4a2549c5bd1805) (w 0x32842634c038a26 0x3d407989da898f 0x1a246994325864a 0x4960928b2493b7))) (q (q (w 0x28a2601c0471805 0xed2699c62903c2 0x2c2c4d64dd7835e 0x37c623f84d09617) (w 0x21126f9c63d1351 0x21160068011001e 0x1c5c1cb87090cd9 0x302336c57b0afa)) (q (w 0x2612384c71517c2 0x1c226fcc9490e4e 0x19b64c483010cda 0x91441981d31739) (w 0x145c090854d0bf2 0xed40d98a53118e 0xaa45928cdb0c3a 0xe5c37d863b19de)))))) (q (q (q (q (q (w 0x15ec336870b0e2e 0x17cc6b841218afa 0x380c2db8ac51516 0x389459289a90c3a) (w 0x21f45b98ba10602 0x26bc4d586450dd6 0x1bac43e880f132e 0x15644d589af0c8a)) (q (w 0x269c58581210cda 0xed642b8c468243 0x4864d68c7d0241 0x4844b3811f1b51) (w 0x9241528220823f 0x47c4d64121849a 0xa961708c88823f 0x153637783771829))) (q (q (w 0x170c669840107c5 0x33ca2fcc597146a 0x19b601a80310066 0x1642384c1a90b19) (w 0xa4c34689d702f6 0x1a3616c89848527 0x8ca407c3fd11f1 0x1ccc58e804303b6)) (q (w 0x76e20085a08087 0xdb22d0c2f50665 0xb9438f47338a6a 0x28d62b28e6c91f3) (w 0x26a44d78e191c4d 0x376c71289a700c2 0x1b845928771050e 0x2c2e361811f0e22)))) (q (q (q (w 0x153c133c2670249 0x2c2c1c7870b0dc2 0x2f82585c6c3023e 0x1ccc70d47158e2a) (w 0xfce24183f28e67 0x2e764bf861f1301 0xf4621983d11acd 0x10d4219847b09a1)) (q (w 0x3226745836e97c3 0x1b8266dc20f0495 0x359e3888125824a 0x22d447789230e8d) (w 0x35c61c786fc8e8f 0x139c70280390429 0x36a60b783b6842b 0x180a6edc28903e1))) (q (q (w 0x26f44e18e198b3e 0x38ae15183689c4f 0x33ea583c3fd160d 0x12bc2ed4cfb8be6) (w 0x129c2eb44af8bb2 0x33bc2eb4e318956 0x1a941b34e418bb6 0x16ac2d4885e86cf)) (q (w 0x36ac31986e49c8b 0x38f431886e49b57 0x1cca6d5cdab0d7e 0x1dc42a886a504c2) (w 0x38f631f89a88e67 0x3912737c6830155 0x1a0a506cb0b141a 0x39d62ed85d70566))))) (q (q (q (q (w 0x23c27383650a6d 0x1c4437043658122 0x267c5a0899c9cf7 0x3a063888a829cff) (w 0x10344ee4e859ace 0x3a2e7428b0a93bb 0x52472083d30079 0x176a74dc5370a72)) (q (w 0x39d274fc03b007a 0x154429f836707a6 0x139c3608e9b06c6 0x13a473443679d3e) (w 0xad415885de9cd3 0x389472f83d31cde 0x1b045d483630a7e 0x397a1b1ce6906ce))) (q (q (w 0x39a41b184e71c4a 0xdbc0a286a486c7 0xbec29882650dca 0x14fe15a868286cf) (w 0x14fc2ec838d1569 0xd8c17d8de706ce 0x85a737ce8b1616 0x39bc2f3840f071a)) (q (w 0xbec6f383670a7e 0x2c2c7348363002e 0x2d3c72243639d16 0xd8c2d38a0d0a9e) (w 0x287c2ec43639616 0x3a7a1b3ce41156a 0x22a207c4e709d2 0x381473486c10cfa)))) (q (q (q (w 0x19f620683d88a7f 0x14fe745853f06c5 0xbec3b8825d06dd 0x12ac2538b58941b) (w 0x39ec2998a0c894f 0x14ce29f82fb0d82 0x14b62968c391649 0x16a404585a70122)) (q (w 0xd8c2998b0b0b56 0x24b44a843639c46 0x267c31f899c8a67 0x287e71e89aa8a7f) (w 0x25cc4c28c471291 0x12b425885d6969f 0x283425680ab16b3 0xe2c2978e0d1cf2))) (q (q (w 0x2c2c7428e7b0712 0x9a2055ce2506c6 0x67c742452f84fe 0x388c58583630156) (w 0x37d429688f48157 0x169c2d585a906c6 0x1c5a055cb0b0156 0xe3c494867b0af6)) (q (w 0xd8e0558b0b0e16 0x2ac1b1857d1251 0x17742d3868286c7 0xf401d80891d3e) (w 0x14b6339861a8077 0x390233dcdb90629 0x2f0247ace3107a6 0xe5464549298ce6))))))) (q (q (q (q (w 0x293c65d868e941b 0x14446064bc1898a 0x55c63d861a981b 0x96c16482b69977) (w 0x36e617b8de68593 0x432706c1af0759 0x27740084e2385f6 0x2c8436249dd8b52)) (q (w 0x11e43724b218c3e 0x38f62a582a09c4b 0x1b123d4c7a913cd 0x37418d4d459a8a) (w 0x39a636886e49c8b 0x1d6a41fca39107d 0x1c1c57f475b8f82 0x2c741fd87449cdf))) (q (q (w 0x20c466985c30522 0x131413c89cf0b2e 0x20c6270887287f7 0x3bc1a38c4d19a1) (w 0x273e26d87be90e7 0x162a668c40907b1 0x143a73cc46d08ce 0x301438e84050062)) (q (w 0xef43f884429d17 0x13846aa88308fe3 0x355617983149063 0x130671d84c11269) (w 0x26aa4a6cca91299 0x16647444e1f9c3e 0x190424986049c77 0x143c38e840504aa)))) (q (q (q (w 0x2294432883d0a16 0x1c62602cc0510c6 0x8943d24e9b8b32 0x1a444fc85f904ea) (w 0x2aa45e48a11166a 0x187c5db886510d6 0x269c3d2c63d0d8a 0xa3471e89a91356)) (q (w 0x26b41cb8069175e 0x1c2c5d2428d9c7a 0xa3671e828d1616 0xa36146870717c9) (w 0x1c5a4fcc0310eb9 0xa3438b4ba59c7a 0x15ee71e857b0afa 0x18546c786db0285))) (w 0xa1c4e90b4e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92367500042293),(2,15089733908562725355524),(3,113261375897751),(4,1837510434241421378),(5,210015244574799),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,69822948220969),(18,886422498857074025895694229602),(19,22951977030),(20,188023401308233),(21,22951976982),(22,106663500726279),(23,1144050660432199899),(27,106663500726409),(28,106663500767378),(29,628946084066479752377110118546),(30,109414427410578),(33,4326747475466501712712138131430251301357879300),(34,145140367032329),(36,11275534473),(37,13423018121),(38,13423149193),(46,15089778950057228369924),(47,17181794460),(48,14228611241),(49,210019539738734),(50,8892402627248079167657),(51,1720444884228071515),(52,140203907334319),(56,13691617436),(60,129758010237125),(62,990912328639266975),(63,14942214005766452543494),(64,14610172612439680614406),(65,140754200436967),(66,1153061708111864030),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,140200014823574),(74,8117553791813754970268),(79,99517346414740),(80,860288144343490706),(81,206716306628649),(82,131955422757064),(85,1144051209248342203),(86,1243039128766054421),(87,1270064574820999191),(88,128106796474565),(90,126033542186047456325828627),(93,8744711553576743436440),(95,106663500800151),(96,139650057699387),(97,1049465171914481850),(101,1243008891927830546),(102,1243022086335799314),(112,70427898801236443508424852),(113,954848893111279762),(123,12765570287405265018909),(127,86871620378770),(128,100065759912082),(129,17114579127),(130,100066162565266),(132,72544109439017634902868104),(133,12765570287405265166362),(134,959373385271623826),(143,1035948325047058552),(144,70126183859670450447859848),(146,1153058406556721320),(147,7969952806079697199254),(150,1062978719441445059),(152,15121510078609214046209153087049875460),(155,7018411948854286449054533474811925),(156,1080990368634232943),(161,636373119949962699951945629843),(166,8633918499143734804634),(171,13624737989),(173,3858156880637391879129872562009310750438457350),(191,66527634800690),(192,119857573224594),(193,1477242805352472646),(195,115463853326510728799469599),(197,129660762420795607546544150),(213,1297054836638056472),(217,88521290514584),(224,13577312605486631477289),(231,71939794188730202393526444),(232,11363460092572981403693),(234,12961514535936590303646308439838212100),(237,196819964190787),(241,1541591888941272553707278082113540),(242,8707921645471974891683),(246,94569275629730),(247,98967322140834),(248,98967590576290),(250,32154084280180270561156870592750759830465087062020),(252,1612349146650714147),(254,1612358492499599401),(256,267897727120140612170597113742653769388235147372969988),(259,10846928735012546469922),(260,10847144907794660253730),(266,66196474005684598133211282),(267,589329282504779927391449628818),(270,819750800968704162),(271,9408713264989821378611),(272,1035927981531652258),(275,119860996235427),(276,1585388572453355593),(278,127006143865001),(307,9445854483556232315067),(310,38387453497865138430500917),(316,1657386792661942317),(325,116558635663509),(326,17114554543),(329,65139311481448758735695417424637722630),(334,11437481256048577101871),(336,2089180),(338,4685914399168258334775),(349,193520355352608),(353,1369121227842879528),(354,33852800861986789043453958),(355,1369155862660481064),(356,71939757092565227463319718),(357,544997684701651018),(362,1080961229026328744),(373,1338782651207984607975840436764676),(383,188186834760201105790816354310),(391,188021991923734),(395,1540281105843150873),(402,51509674117993261889267651377434329092),(406,140204444598462),(407,10330428913095199105044),(428,2892123),(431,12027736557651680100423),(433,136903896236219),(434,999920078253842627),(435,8560329705973794463902),(462,7464694291124384699911276423692335),(474,1544768760739962905),(478,178125917454405),(480,1878046129221296178),(483,136904701452441),(484,3652793136153727483908),(488,70126073332352037504467080),(497,1459208065542299714),(501,995405482033348757),(502,112163609419970),(503,74961518342881623808704693),(504,116561924366530),(505,130306356609221),(509,33618529656716747266721858413762303177946120110084),(514,12027736546106405347394),(519,8560329705974667042978),(520,572019280586596425),(521,126457663250626),(523,77380144848956864285180080),(524,188025011920918),(526,207265123156018),(527,15839486165),(530,106665178718262),(532,113811936993429),(545,1486237360290619461),(549,999919526887129244),(557,1053941276435390516),(559,10219793473103403728900),(560,1486240109874995269),(561,188022797180995),(562,1657386792661917765),(564,8117540287063797620936),(565,229254751805490),(568,188579666862087),(569,574472490285780533497394913416),(576,1117005968963780728),(579,8892389109851255054537),(581,1657454962584436816),(582,13208364209366475874383),(583,1657386792527847503),(584,1490718417781882920),(587,193522570068048),(589,945889565199456730109268525122),(591,14027415752),(592,8560262141533687939208),(595,1040445327000658083),(599,1044962122311262374),(604,180325209153544),(607,1585318751988457545),(608,819754098429468729),(611,3925083617061781419952412678152535570640846852),(614,1080980466922512420),(615,114912791199944),(616,131955422773452),(617,121510263562434),(622,14647124667723489001476),(629,9187437915495692705928),(630,544994384287301682),(634,8634062631925674623125),(641,11437355163505415086118),(642,1677910021),(646,10847144907794861588519),(660,8892235963821471350937),(662,8671010170415783207082),(663,1053939631262097570),(664,1058467423165505699),(665,495226794768022015288283668530),(671,8855491107653075984456),(676,1612358492500017231),(678,14094370921041806483550),(699,227057674887247),(701,17114587355),(703,17047478490),(705,129206710608035),(720,104466155495590),(721,13577312604387119833129),(722,1878059874593038386),(728,1914091971288031279),(732,66527030706212),(734,23891640325),(762,180335343632401),(764,111234384732531069169754181),(767,7748737161489540230007468514304082),(772,7343049350197241128486661276581930),(779,9371819787288971477118),(786,195720250826797),(791,9445818454760219959479),(794,16175177884),(804,102266595188891),(809,1612347497383387183),(815,2555858464789129534723152861593606),(817,93696436745360302324047897),(822,56631426170887),(829,64079746962663132638675090),(830,69823804956935886315487427),(831,112161730027669),(835,23019331640),(838,1144014369366384691),(846,594276508378418635290772258962),(847,1067457577842262189),(848,14094393464882962882622),(850,15906726044),(851,1040432131183288470),(852,9445818464107210014889),(854,1914091971422289993),(855,17114710238),(860,235302065684530),(872,130305752391836),(876,3219781),(889,38387453497865138430525490),(890,1148549312391405739),(891,66527702114372),(900,1585318752055173145),(906,16712081577),(907,116562058395806),(908,3615985221895981555737),(909,14499438098204019703812),(910,1751945887061426180),(911,14647012050793696116740),(912,14794586003383372529668),(913,14794631044877875544068),(914,15089787958356128956422),(915,1540282755110592537),(916,572015983461122086),(917,8120918038),(918,206716306530329),(919,3547433),(920,227055728476210),(921,8670987649670008258747),(922,3252489),(923,9187383865151929393300),(924,210015244214303),(925,21103076649220553042591711637287256068),(926,14610163604140780027908),(927,129206710624419),(928,14942204997467551956996),(929,130869835760325128897200163),(930,14351918195407746891782),(931,579387977797812130688010534940),(932,136904701575337),(933,233103042428978),(934,231453774987314),(935,12550840484),(936,3514711),(938,7379206587923457818631),(939,3252501),(941,58488323959578419826590064518528958470),(942,1582161660512826952449269436645382),(943,13208332681418425950249),(944,1585329197550215200),(945,3449113),(946,25637150847),(947,104466155364515),(948,3547417),(949,3186971),(950,3219739),(951,3514715),(952,14832853164),(955,279798931323641768027426439172),(956,3318049),(957,188022797148227),(958,3383643),(959,12618608890893283606610),(960,3186983),(962,3252519),(964,190221686366234),(966,3449129),(967,104465350074528),(969,106664775925906),(970,3186987),(971,3219755),(973,3416379),(975,188181697009966716149051817988),(978,544997684500291630),(979,3416411),(980,544996034964340806),(981,495455339551440964),(982,3449141),(983,93696436758871651297673241),(984,4685936919366223913033),(985,3547445),(986,71939646596718675664232473),(988,3449143),(989,65288709563166571759812744),(990,3449161),(991,229254751731762),(992,1585329197550215197),(993,3219787),(995,3219773),(997,8744815143515535458450),(999,193137688850243785514731831302),(1001,106663500726277),(1002,3318091),(1004,11437233557518980358191),(1005,3252549),(1007,210015244656719),(1008,139652272644191),(1009,16712081624),(1010,572023680713711707),(1012,5608350661152870907909),(1013,140204444598494),(1014,3481929),(1015,100063678734341),(1016,405366852450582597),(1017,106663500726289),(1019,1974491),(1020,102816485318825),(1021,9372026984762097361070),(1023,8781713157803174486186),(1025,981891382267494490),(1027,873800593164091450),(1028,873790697559441448),(1030,7158066364011812626543),(1031,12101573075741106839577),(1034,614090803816416128958354227271),(1035,927837191354384408),(1040,16712081639),(1041,104465215856800),(1043,1058450378587521197),(1044,140749300801689),(1045,3481957),(1048,67103500542409781271888052),(1050,1974448),(1051,11363446580124630523949),(1053,3383659),(1054,3416427),(1055,77077876491556762013655195),(1056,3481963),(1058,927851486079336520),(1059,11437526295343385714719),(1064,17181843691),(1065,1053948976305422442),(1067,2810167),(1068,1144027566728003710),(1069,1974485),(1070,873798394140835894),(1071,116561252991122),(1072,6641620594089442721928),(1075,7969898756287098986646),(1076,12550856858),(1080,1589832798117167152),(1081,529536193713646644055971642487116828639238),(1082,1878059875398467634),(1083,3137905),(1084,136904701550793),(1089,1693453526724968569),(1090,1148547113099509926),(1091,1720444884228071486),(1093,1802349),(1094,13135036635968764207157),(1095,1540282755110592543),(1096,153941828894725),(1097,99517145047188),(1099,544968543952085028),(1101,544992186069565513),(1103,1540300897052647497),(1105,8154442768114672550034),(1106,3383639),(1107,121506840690840),(1109,102266259726501),(1111,1153038616017846344),(1113,132504171593874),(1115,17181843629),(1117,13208364209366475989071),(1119,207266465562715),(1121,12819112093),(1123,17114800344),(1124,1333096279584350225),(1125,1116992771199557683),(1126,8560329705973391835302),(1127,1153053461908897957),(1128,1720444884227596335),(1129,126456052408487),(1130,1720444884227678255),(1131,202317723713553),(1132,1751954682080706564),(1134,124259109609619),(1136,981884784526180375),(1138,122607761547410),(1140,69827109019703),(1142,129206912049330),(1144,810731503931039785),(1146,8560329705973593170078),(1148,119988322814695694584037380),(1150,1720444882952609847),(1152,972882533544042632),(1154,4685954936513512489010),(1156,954863188641259577),(1158,927841590474686518),(1160,12282405028),(1162,11437553315291949621270),(1164,4464364296557258154004),(1166,4169446102449645043785),(1167,1148539965468688558),(1168,1697926886091186270),(1170,4868357730335400622956250915389498),(1172,8671014676765800259753),(1174,4169446090902021226537),(1176,195720317820963),(1190,55012323443469328975314997),(1255,229254751469587),(1256,8523301092793580413097),(1257,7379517383580169338937),(1258,544989436484976690),(1259,14462598659850004201478),(1260,1582191371073917402547305542893572),(1261,1144042955796766823),(1262,69823546702512806597869726),(1263,1720444884026351671),(1264,104466155479194),(1265,17114734805),(1266,2892119),(1267,3375225),(1268,3137657),(1269,2809977),(1270,3383607),(1271,13355951675504417628234),(1272,547235391496071458296798814344),(1273,140203907596478),(1274,1062978719374139562),(1275,14351864145614343290884),(1276,193134968324319696343904960528),(1277,14499483139698522718212),(1278,66527030820914),(1279,140752455073951),(1280,14832804012),(1281,12751085601),(1282,129208120131762),(1283,128657088454765),(1284,93695551328666912121307177),(1285,767593552125670840301001302066),(1286,9408875406123158798486),(1287,66499000698567627424129178),(1288,3481959),(1289,255039224581488759049312927748),(1290,4464382312605236477972),(1291,1974492),(1292,9445750894717556015299),(1293,113261375971486),(1294,1630363545428901930),(1295,1080992567657488495),(1296,1630365194897940522),(1297,9408884439711296594073),(1298,1342104578082299938),(1299,1769969080590188548),(1300,195720318345252),(1301,3383655),(1302,2089196),(1303,100617462005910),(1304,860282098304696475),(1305,188023401308239),(1306,1720507014756221055),(1307,3252551),(1308,1080995317913796767),(1309,16712081640),(1310,17181794523),(1311,3137879),(1312,13209409044480025837647),(1313,19932323896),(1314,76775645036653103243755572),(1315,140200283357354),(1316,72241656596165144261968018),(1317,14094897880128943800412),(1318,572019282264440900),(1319,1603343596931948585),(1320,1720475675117404287),(1321,2040040),(1322,3088681),(1323,13909205359683929710617),(1324,195719982514212),(1325,3449175),(1326,66527366152197),(1327,13208364209366475857993),(1328,3088753),(1329,3088743),(1330,3383679),(1331,3137913),(1332,4686017992406457630776),(1333,32644797429120939409686569),(1334,2040024),(1335,69825901248591),(1336,572023680512278584),(1337,1067481768373346498),(1338,140753662976160),(1339,4464440851153048338457),(1340,104465887043734),(1341,210015244476478),(1342,4058747620859293802546),(1343,17114800360),(1344,1153061708514517182),(1345,140754200354985),(1346,2924855),(1347,3481897),(1348,8781695141208057634985),(1349,4685981960860928294960),(1350,12550856854),(1351,1153054008510062752),(1352,227057674731582),(1353,13135541006139197554724),(1354,227057674633295),(1355,22971841336687916407193604),(1356,7416352313939464470676),(1357,195720318378052),(1358,3449209),(1359,8117540287063797637321),(1360,38387453335714659312222246),(1361,3514649),(1362,4464440851152175808532),(1363,210015244632155),(1364,3416421),(1365,3416373),(1366,1080992568865448057),(1367,1720568580225490976),(1368,39881586526898230883233467332702298206),(1369,3088737),(1370,113262516822174),(1371,210562785706016),(1372,4685981958111276793929),(1373,1040432131384615062),(1374,571996610096484253262846828606),(1375,1153061707843354831),(1376,2924841),(1377,25636626494),(1378,1612358493171146790),(1379,12148072611),(1380,100617259638807),(1381,13624737991),(1382,210015244214327),(1383,193520221249568),(1384,196819494158374),(1385,196819964190790),(1386,1612358493171146822),(1387,3448953),(1388,140200014946454),(1389,100617462063273),(1390,69827109306430),(1391,1144028117624897718),(1392,572019282264105001),(1393,1720444883556876367),(1394,1044962120431878255),(1395,11363446581224343371796),(1396,23892639749),(1397,1896077572711030825),(1398,8523817022),(1399,231454446207012),(1400,1044930232648499336),(1401,8781690634857772146857),(1402,16174792873),(1403,1148554258247311480),(1404,71939646596776409353797790),(1405,140754602934455),(1406,77380661380308926490812592),(1407,17181794517),(1408,1747423596542001192),(1409,8560329682332281020552),(1410,1117025214779031651),(1411,3800452662634016596021),(1412,544997684500004920),(1413,136904634491092),(1414,128656686538949),(1415,470968576149796767899684002923542193684484),(1416,108207716346633456886612006),(1417,1540287703718445129),(1418,1085497268139327657),(1419,206716306628633),(1420,4686017992406793314360),(1421,17181663445),(1422,14315015698961427202052),(1423,8781690634857973596329),(1424,544997684701651024),(1425,140754603065527),(1426,2040044),(1427,11363460092572981239833),(1428,1540276157235519513),(1429,11437526295343385714710),(1430,10805797016),(1431,210018533376127),(1432,153826075057111709574152350216366183202820),(1433,1080992568865448047),(1434,195720653922372),(1435,8633891473697612832933),(1436,8191340772507713486999),(1437,1657386792662171721),(1438,1612358492768493638),(1439,25636626542),(1440,210015244656747),(1441,12655038424156780027926),(1442,486442641329111076),(1443,210563725279268),(1444,229254751608882),(1445,17114734828),(1446,9150395774467387613225),(1447,93701122785877303921459262),(1448,195720318378020),(1449,544994935116857380),(1450,810733705035440277),(1451,38387564223372724861124644),(1452,1044962122311393487),(1453,66527702040612),(1454,1585318751249883161),(1455,1085498367919390896),(1456,140754602025055),(1457,8560311681679344820360),(1458,1720568580225597519),(1459,1080994218401947820),(1460,1720444884228071518),(1461,15705358435),(1462,14631469139),(1463,1612349146650828835),(1464,1585318752055173141),(1465,3449191),(1466,3137895),(1467,3137847),(1468,103371643899063402742136914),(1469,140204444541097),(1470,1585329197550370889),(1471,13208364209366475661353),(1472,2891897),(1473,544997683627786313),(1474,13135131245652913725538),(1475,130305551278274),(1476,954865387798782015),(1477,230905965559902),(1478,1720444884228038750),(1479,115461123694870047895838814),(1480,69827109437534),(1481,1603340847884443689),(1482,1720444883556851791),(1483,12765845008632473411666),(1484,1612350796187099206),(1485,188574767890526),(1486,1080992565644075062),(1487,572023680713678942),(1488,3449189),(1489,1724940787072729168),(1490,1148538315328569502),(1491,188029844250718),(1492,124258908332215),(1493,38387564223372725196677199),(1494,3514721),(1495,17114652847),(1496,4685896365526550503446),(1497,572023680311025758),(1498,837753097467387927),(1499,66528037658660),(1500,23575750731575332442406918),(1501,1477242807097303108),(1502,196828621234214),(1503,6862999526923884249145),(1504,34156213174257078814285865),(1505,76775645059173299799933110),(1506,4058747620860099182665),(1507,99516809453721),(1508,3481969),(1509,572019282264440905),(1510,210022760964158),(1511,8781695141208057520291),(1512,4685981958111276613694),(1513,4685981958111276785714),(1514,1144030866068389951),(1515,120410819035284),(1516,441404446032314418),(1517,8043757814362546061384),(1518,1040435979809480854),(1519,102266796671027),(1520,72544109439018734414512264),(1521,140203907727543),(1522,140754603040943),(1523,100617260621977),(1524,1148554810352115913),(1525,1540282755110805583),(1526,71939757146614470708412578),(1527,30829416388282042290593826),(1528,8486326530506013032598),(1529,1630365194897940554),(1530,210015244181535),(1531,544992186069491734),(1532,11363464596172608577555),(1533,131957302050973),(1534,7600932357313507082386),(1535,1040435979809603753),(1536,115461271264294843655635003),(1537,7859218291844371890324),(1538,35536962401903076817966944599194891384849319378948),(1539,106663836426386),(1540,70126184012814281074090120),(1541,196819964190758),(1542,1153058408100339881),(1543,188029843783702),(1544,104466155479210),(1545,122604070314094),(1546,129205368479907),(1547,69827109437531),(1548,1058450378587480218),(1549,1720444883825385566),(1550,1720444883825385563),(1551,1044931881915711525),(1552,69827109462119),(1553,572019282331656265),(1554,3022969),(1555,140754200109225),(1556,1071984270166999111),(1557,188022797328454),(1558,188025011920966),(1559,1724930339832782873),(1560,1657454962584436784),(1561,846844682090460359467689254934),(1562,107605761446326966176481300),(1563,1071985919434211494),(1564,1067481766225600674),(1565,140750240325787),(1566,119860995547231),(1567,66527702081572),(1568,572023680713711710),(1569,7969898756287098986644),(1570,210563054059570),(1571,1396149973036736537),(1572,12818833529),(1573,8338932739496235008195),(1574,11437233557518980341782),(1575,8670987650768714547362),(1576,7969813182946242404488),(1577,14094136730561775919198),(1578,819747501359702073),(1579,1540282754305286169),(1580,117110136520861),(1581,14093884491595489140783),(1582,127008827916394),(1583,8560293671679284551816),(1584,995395035397914781),(1585,11437553315291949621286),(1586,17047437407),(1587,819754099503210553),(1588,1693453527530406009),(1589,7047376899518871273608),(1590,572011034853228594),(1591,229253677752355),(1592,38365611197765780921311502653806152128594427559940),(1593,14631469151),(1594,119858847801396),(1595,229255087276082),(1596,207264854720562),(1597,130307363242181),(1598,15436775523),(1599,1878127502678442034),(1600,30830375736082308503060484),(1601,873798943896707223),(1602,188180185373013794954013704196),(1603,17181671533),(1604,102816284008602),(1605,8486358058452586397846),(1606,3137899),(1607,569483248557709473859642834972),(1608,1974508),(1609,1080992566852010065),(1610,15121652085187000624538223610226065412),(1611,37726237701609613682603340368872850858710633857028),(1612,873797845458894999),(1613,1878054926186668085),(1614,981897980142665818),(1615,2097245),(1616,23623090193),(1617,486442641329258546),(1618,1153058409308397769),(1619,2679109),(1620,544994935116832809),(1621,11990734953972924284934),(1622,2089281327771039405301756061679620),(1623,15532644931812305838121),(1624,255037108223340089959562477572),(1625,140754200207513),(1626,99517413531796),(1627,13577375657532561645641),(1628,4686017981958144327735),(1629,8781717661403473027242),(1630,8744810636067617390746),(1631,1585318752055189529),(1632,14093884491596093153335),(1633,4464621033075992297528),(1634,14093884491596361588791),(1635,995398333932847261),(1636,128657827389637),(1637,1040435979809628329),(1638,1603340845535633449),(1639,195726291075108),(1640,69823804956933137469309123),(1641,202317723713613),(1642,12101424440460393652249),(1643,188023938105423),(1644,8855365003568129228912),(1645,8560113505701809430664),(1646,4169446102448839639090),(1647,8117553796212875288733),(1648,136355146301539),(1649,1333096278779002897),(1650,210015244656743),(1651,1720444884227645487),(1652,9372026982009962094644),(1653,8855473082259450224692),(1654,128654940856372),(1655,131405465313438),(1656,1544791303614152742),(1657,3800470677032324612118),(1658,945892586112053204432405626904),(1659,117110136520857),(1660,188022796804115),(1661,9187383869000824176793),(1662,188022796754963),(1663,9372062984418702459000),(1664,1585336893124976672),(1665,9150639029325103300719),(1666,111230030895653536008077418),(1667,927837192025522216),(1668,927840490963058740),(1669,104465417068696),(1670,11437260579116744515609),(1671,118479416146543790858043398),(1672,1153061708111863998),(1673,1540282755110658079),(1674,14094852773211955413023),(1675,1540300898462031945),(1676,581901641568073349944506171554),(1677,141299458900022),(1678,193524851785820),(1679,98966449619093),(1680,210015244001311),(1681,2089069),(1682,122608097247391),(1683,8560194570494699405465),(1684,927842140700426390),(1685,544994935720837156),(1686,74962256307203669542961260),(1687,1585317651738239001),(1688,544989437088956466),(1689,1603343596663513133),(1690,117269973957713831009583108),(1691,115463853326510728799469615),(1692,1540282755110592531),(1693,104465887043750),(1694,16711852233),(1695,878300893853974677),(1696,100617059377302),(1697,16711852185),(1698,66527702081604),(1699,1144046262788341919),(1700,140200014921894),(1701,15385007946422381330506),(1702,11437233557519181594646),(1703,188188649182078811798258417704),(1704,7859218298442515480729),(1705,104465886945443),(1706,12147916947),(1707,11476992165),(1708,589330490434425815846331203746),(1709,140204444393625),(1710,810737553594581141),(1711,572008834420686870),(1712,103371791337882714293026871),(1713,1035941175671111782),(1714,70126220951329077374369958),(1715,136901949874344),(1716,574473699432992604957456220296),(1717,932356736383549611),(1718,1153061708111470767),(1719,16107839691),(1720,140754602934459),(1721,195720318345284),(1722,107212988154007),(1723,837761893560393765),(1724,8117553796212875280533),(1725,8560329681232299581576),(1726,873787398823288983),(1727,900829338626359447),(1728,120411020501188),(1729,815246651652620424),(1730,3800470683630199971890),(1731,99517077889177),(1732,210563859537958),(1733,4685968447312394436646),(1734,1076460377775333538),(1735,1071985919098437788),(1736,140750039171247),(1737,130304276013204),(1738,633902376736029476273035395222),(1739,1153021022355955860),(1740,9408879922918737649830),(1741,107605761603952953134563373),(1742,145655974592827369775372087065332959723524),(1743,65893504667504445333143698),(1744,8597223183125627551913),(1745,99517749076131),(1746,16712032469),(1747,136903493492905),(1748,140749300801685),(1749,8670969634721742962875),(1750,1035932929870848162),(1751,918833841732681881),(1752,140754603065503),(1753,1085497268072218793),(1754,954819199988318248),(1755,1080961229026295973),(1756,127007687368867),(1757,127008827957394),(1758,995412076083191954),(1759,193140408490553001469529890822),(1760,1076489519061254295),(1761,113262516953269),(1762,70126220951324678992240806),(1763,855784545655709849),(1764,1148518521434792089),(1765,8117526774614708134039),(1766,4464621031423234973737),(1767,1017930627868541111),(1768,70125519893996081396629640),(1769,860287595661549730),(1770,4462657538735940263678972145344562),(1771,1153025970023948441),(1772,102816485245076),(1773,130304208838818),(1774,1085494515132055688),(1775,118477608298068373619736582),(1776,12282405012),(1777,12215083159),(1778,66527634685988),(1779,127007687327907),(1780,69827109462123),(1781,1080990367828803655),(1782,76775645036653097337471014),(1783,139654083772511),(1784,131957301846222),(1785,1053958868621451367),(1786,17047478447),(1787,7859231810341714550933),(1788,103372529342778942411227218),(1789,1062978719843868847),(1790,69826572509257),(1791,13135225826743652696132),(1792,819738698890780713),(1793,1144030866068373672),(1794,120410684907682),(1795,113263121064133),(1796,9371765743541136859193),(1797,837768498012176421),(1798,104465417101465),(1799,13873095594086592053374),(1800,1144016572014461054),(1801,995415926320210072),(1802,196819494387719),(1803,886458763679823088169953714214),(1804,13355938164705535516714),(1805,8707921672961711890605),(1806,1117024664688427076),(1807,131955624050769),(1808,122608030015637),(1809,959373385808634002),(1810,14765629643),(1811,896341132625904312767847694378),(1812,69827109437496),(1813,855786745484419247),(1814,127007687352483),(1815,99517749108905),(1816,1044962122311262411),(1817,6247576424156337638436999453360148),(1818,7969898756286897660052),(1819,115460902113240587350884446),(1820,115461271246282647860666462),(1821,1860045475479511093),(1822,17114554581),(1823,106663500767381),(1824,8560329705973794521246),(1825,873802793596764306),(1826,117110136406169),(1827,115461271264297046370148446),(1828,139654620708959),(1829,8633913994994082898026),(1830,8855274923878597517424),(1831,927845989125308574),(1832,487301465229098891434045293365726900518916),(1833,579412160077754590009360261178),(1834,927842140230459543),(1835,1040435979809603759),(1836,1585317651738501149),(1837,15705210979),(1838,117110539198617),(1839,628946084140266739667064602770),(1840,23623073809),(1841,107601113317211693811941429),(1842,1040455773703495846),(1843,74962034712087604405026876),(1844,120959903555740),(1845,58639912743720936706351157),(1846,14094393464882962882654),(1847,17114685653),(1848,131400163336286),(1849,116560313516069),(1850,628946084140271246017618886854),(1851,13135135721761327120452),(1852,193520355352645),(1853,2040028),(1854,1058466322647048375),(1855,14094393464880949616712),(1856,16711999657),(1857,16175120486),(1858,136904701362363),(1859,2974053),(1860,1860040527677186101),(1861,64640648131694164024721964724667039748),(1862,102815747039386),(1863,132505916539033),(1864,99517749010589),(1865,102816485294143),(1866,8670960626972128354468),(1867,1080983221070667888),(1868,210015244607591),(1869,3948026615222753484825),(1870,14094393464880010543231),(1871,8560329705972988919954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2170242 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223a2becd6f1ba1 0x834257488f8ace 0x19045904dd18b56 0x27dc079830e9d43) (w 0x190c0e0430f8e8a 0x2afc1cc8ba48383 0xa342bd87070dfa 0x3a8e1408268974b)) (q (w 0x1e92752c7071ae1 0x21ac50889790ca6 0x269c4d487a58d8a 0x15ec0818ea5023e) (w 0x26aa08fce3d174a 0x47e71e811f0fee 0x1c7c18780f31899 0x25ba187c73d163a))) (q (q (w 0x8825d2c9810682 0x36aa626cd270386 0xa3448f47338e66 0x19d4357428d8af6) (w 0x47e2bd811f051a 0x1bf20e4c1c90439 0x3c429428d872e 0x33622bdc011001a)) (q (w 0xa1c1d946af8022 0x16645ab89cc8767 0x299c7234853976e 0x247e4e389c50d8a) (w 0x1a6201fc03f0845 0x108e26287c10f3e 0x144c3eb8e8b1bf1 0x190421189a307c6)))) (q (q (q (w 0x261449788c1053a 0x353a211c77b1cf2 0x2c8434884c50fb2 0xb6452781d90846) (w 0x2edc30f89850c4a 0x108e59a877b1cf2 0x30123ecc1d30e9d 0x1f5c4ca894901de)) (q (w 0x10541f187d901ba 0x2304211897307de 0x2edc30f898511f6 0xf6c4f6886b1792) (w 0x1dec4368bad1cf2 0x22944328aa9166a 0x3744a4442390c6 0x2f5c2118e09068e))) (q (q (w 0x2aa459a83db1b02 0x152c27086c510ca 0x271c211c11f130a 0x211a533c559023e) (w 0x324c3ad4847870a 0x23bc08385131cfe 0x13642028c568eb7 0x147c6b08943082a)) (q (w 0x23bc0408a370eb6 0x289a3adc92318b6 0xf6c2da86b31a72 0x316c4eb875b1b02) (w 0x2da449188ef116a 0x1b9430e8b1917ea 0x2aa453288a5175a 0x1b1c432886310da))))) (q (q (q (q (w 0x39744b6475b8a96 0x27a47238b691286 0x1d6e3ad83470682 0x1d6e3ad8c4112fd) (w 0x23be2ac85bf14ce 0x181c0dc827304ad 0x2a6c3cb87c30886 0x195c30e89d70b6e)) (q (w 0x1bac5fa86e50caa 0x2aa441e8a651802 0x1484362886510c6 0x152c2ac86078b32) (w 0x249c4e1811f1396 0x1e5e477898111e6 0x29944d78b691351 0x47c2ac86c510c6))) (q (q (w 0x142a3cbc7971356 0x17e450987d70e3a 0x22946ff8c0b16de 0x10045548bc91422) (w 0x219443588630806 0x23ec46086c50f52 0x2614201c9db125e 0x17e62ac811f1382)) (q (w 0x17e62fc8b331825 0x272c4e18bb31379 0x1e5c2ac811f0bf2 0x13143f88a4c8bf3) (w 0x2f2430f868f097a 0x21ec41e8bf310fe 0x1564290863f16d2 0x271408f89cd1392)))) (q (q (q (w 0x18fc5f945f98bf2 0x271c20184228f2f 0x32a45804403823e 0xfbc2b389730e8a) (w 0x190c13a892f11f6 0x268c2628b210d32 0x152c5db859909c2 0x1b144358bc9091e)) (q (w 0x108e08f89c70c3e 0x1a64321822b1b7d 0xcbc08785891642 0x25242b3834701de) (w 0x123c21184150a26 0x36045eb80c50806 0x2f245518dff07b6 0x2194435886d1552))) (q (q (w 0x271c30f86c5176e 0x100e08f88fb125e 0x1d6a165c63f0595 0x100e2018565173e) (w 0x100c4c282cb12fd 0x152c29b8439023e 0x181a165c4e10bf2 0x260447989271bde)) (q (w 0x47c4e589c30a96 0x135c18b42cb8596 0x100e35e8af2862f 0x13642b183ff0a0d) (w 0x1e0c3c3871b00fe 0x9d45f743ff8412 0x1c20dbc1b70522 0xc543a780df0512)))))) (q (q (q (q (q (w 0x2794285442385de 0xb7c063830a8ac7 0x18745ad4607869a 0x104c00a81048eb7) (w 0x79c10582488827 0x1ea601c8787820a 0x66c477c1af0761 0xc5417982ed020a)) (q (w 0x247c26689ac9247 0x2ce43428c6517da 0x239401e83d3080e 0x1afc17982ed05de) (w 0x1cdc6a881d3062a 0x248c1d5831b1126 0x41239bc2d3059a 0xbcc1768221011a))) (q (q (w 0x244046841291cb 0x101c3d444138442 0x2f9c07d820f000e 0x349c0e188e50826) (w 0x1cde02387370496 0x11ec472ccb500e1 0x310c21a84330362 0x2ad41d64923808e)) (q (w 0x24404682cd0496 0xeb4198822094cf 0x412198ca670496 0x23c6f08af39aaa) (w 0x1b6c0e744d189a2 0x1a141d88e1d13c2 0x54082808f0336 0x134421883db07e2)))) (q (q (q (w 0xcc40ba82d30afa 0x144c023807114ce 0x7ac28b81170232 0x35521f8cde303ce) (w 0x1cdc23944d1822e 0x4140cd8e0d0482 0x11c18a8de10d7e 0x79c2688039022e)) (q (w 0x11ce35e83148073 0x3834120873707e1 0x378417981050336 0x45c2398039062a) (w 0x2bca01cc1170636 0x1c1c1d88399072a 0xe601c81170232 0x10c21f8c02b1369))) (q (q (w 0x8d42ed44d18992 0x21c6dd83ad0812 0x299c00380f90336 0x11c6bd81190636) (w 0x46608b80390bd6 0x15f610882cd0495 0x1cde2f58b0315e5 0xc6c11a84730bb5)) (q (w 0x45c003840b0e6e 0x11c01c85eb0afa 0xe404781188073 0x46641180708073) (w 0x36421a843308f6 0x6bc0438c430812 0x35ec01c80f90336 0x41207cc5eb008e))))) (q (q (q (q (w 0x33c25283d11512 0x102c491843501ba 0x17ac2be80f9000e 0xcc207cc039008e) (w 0x38fc1f28071059e 0xf461668cda8663 0x10cc2038007020a 0x4543c38e3f0662)) (q (w 0xe402380cf01b2 0x83c209410581f2 0xb34693824b03ce 0xe449180f9008e) (w 0x101c6aa87a8841f 0x414491820f000e 0x1b92082c039008e 0x1c4107c47d08fe))) (q (q (w 0x23c604812103d6 0x36407c80fd008e 0xe408281af1886 0xcc400b8d688663) (w 0x41404781af1aa2 0xe607c8039008e 0x4160f382f10625 0x218c452802b1349)) (q (w 0x26aa198c9ad0d8a 0x247c4d689a70f4a 0x391c36289cc8827 0x11ee08f802e88e7) (w 0x17cc23d80e50661 0x2bca01cc0f90072 0xe46a880dd035e 0xbb467b803881f3)))) (q (q (q (w 0x36471a403981f2 0xcc6242855681f3 0x10bc6c183e500e1 0x129604884a30442) (w 0x13246f8847d0dc9 0xf94219842f0be2 0x349c2f984128e6f 0xacc1558d8f18ca)) (q (w 0x30c2f887010442 0x17ac11082b30562 0x1af416789111a4e 0x7ac6c183130e9e) (w 0x4143c9873700e2 0x4a406780dd01f2 0x104a061c0470072 0x91415982ab0c36))) (q (q (w 0x10246a083d707a6 0x1c1c632818113c2 0x4416683af0e22 0x1e4c43381af080e) (w 0x4a406780dd020a 0x1b02209c0470072 0xf5c1ea84130622 0x4a406781050f26)) (q (w 0x26fa1ebc039008e 0x13344e689c917a2 0x91402f81d3123e 0xea41c58c6519f6) (w 0xf5c1bb8397156a 0x3504166840907ea 0x219c0d784070022 0x37407c81050f26))))))) (q (q (q (q (q (q (w 0xe40238129019e 0xbc0f5812087af 0x104e08f8b0b0896 0xf5c29482b115e9) (w 0x441668d410826 0x6bc0618409080e 0x3e4082879310ce 0xe409480cf01ba)) (q (w 0x47c2c240c3808e 0x112e20383d78b02 0x24442f584a507ad 0x1c40f582cf1a4e) (w 0x1e4c061844b0e6e 0x4a406780f9020a 0xe443381af008e 0x7ac1678d268187))) (q (q (w 0x11c626824a81f3 0x12961c98e0c8897 0xe406c81b11531 0x8d425282208b03) (w 0x1b145318ad0894b 0xac41eb87008b0b 0x2b6422580910566 0x101c26847018072)) (q (w 0x155a203c3e50022 0x18d47478b1508fa 0x144c16985f10fee 0x1e4a268c5810186) (w 0x12942034737819e 0x33c08e8c0714ce 0x79c023824b0186 0x160469381eb00e2)))) (q (q (q (w 0x247c30f8852894b 0x1b9423b861b1bda 0x214c48f478798ca 0x31943c3861d1bda) (w 0xaac6fa8d8f0826 0x6bc38080890566 0x112c35e82f305de 0x12946f083151532)) (q (w 0x74c0f581e700e2 0x11c1258d2703e6 0x30c28985170072 0x1e4a209c4d10b02) (w 0x224c17981af080e 0xe402383151532 0xbb41888120880f 0x1c1c1cc83b08243))) (q (q (w 0xf5409086c0894b 0x83c1f28b630862 0x101c06781050f26 0x104c16782cd00e2) (w 0x28ba090c581008e 0xe8a209c9110472 0x9041db870700c2 0x1af435f83d88e03)) (q (w 0x90438083ac87b3 0x4422383d90626 0x33c0828793023a 0x26fc55889cc888f) (w 0x133648f84cd1392 0x1334352844d039d 0x74c12083ad071a 0x3194047868500de))))) (q (q (q (q (w 0x28620e7c47b094a 0x1af435f81a1074e 0x1d3c189824502a2 0x111c252857f039e) (w 0x47423d84130442 0x54606781050f26 0x74c26685ad1b1d 0xe2c1cb824518ca)) (q (w 0xeb415882b5055a 0x1e4c0a882cd1a82 0x11ec067811d020a 0xf6423b8e2482a3) (w 0xc5444982f30f26 0x24446d6415182a2 0x7ac6c181050232 0x5444728071023a))) (q (q (w 0x1344090842b084e 0x144c28b8039008e 0x3e201cc5810186 0x10c2061c0390bd6) (w 0x33c3c9840907ca 0x35ec2be820f080e 0x1c401c80470bd6 0xeda01cc5810186)) (q (w 0x377450d81af0e26 0x30e023857d05a6 0x3e6432887b08e5 0x92c12482cf03e1) (w 0x48656e89ae8233 0x78a0a8c19d07ad 0x1a444988275044a 0xaf434c41cf9452)))) (q (q (q (w 0x6ac3b989fb0c52 0x1f042c881791772 0x15143844179898a 0x78e17e8e228357) (w 0x1f9c0f5c8a50051 0x83e3138d3483e3 0x1a3a156ce2f00e1 0x78c1b542b18c3e)) (q (w 0xaf62af897a83c7 0x2db21d3c59912fd 0x23321f2c9af023e 0x139c2748e9f041a) (w 0x2dc33d44078d76 0x7c44074413862a 0x10ae3228aa6884f 0x156c4c2811f12f5))) (q (q (w 0x47c49744318aca 0x128c1b244479236 0x10fc328860086cb 0x128e06e89ae88e7) (w 0x104a266cd8d0bb5 0xbb469d8a790432 0x160631085a289a3 0x2c94310cbfb0661)) (q (w 0x1c4c42846518542 0x1ac1308d8e8cf7 0x1c062ad8d848d0b 0xa238bc85b0e2d) (w 0x2b443b9c8390ea2 0x1efc10f8d088f0f 0x106440985468f4b 0x1f042c581790e46)))))) (q (q (q (q (q (w 0x2f245d6827919a6 0x21f443f888114b6 0x13143f987d3005a 0x3400887170032) (w 0x6440686eb001e 0x3c008800d0e2e 0x9e464241798aca 0x1f9c0c187c11a02)) (q (w 0x15dc1fc88191096 0x1594406817900f6 0x1f4c40b8d5b10b2 0x1c5c00c84c50fe6) (w 0x3c008800d10be 0x15dc3f384b880f7 0x1a3c4fd829282f3 0x1f0413c8cd30d2e))) (q (q (w 0x299440f884f0de2 0x13143f387ed0f7a 0xafc0ea41838aca 0x9e434b87c10b22) (w 0x21fc4408bc9175a 0x60c66a83e1167e 0xb42b2880d02f2 0x6426287f30fa6)) (q (w 0x3c00680110e2e 0x21720bcc07b0082 0x293c18b8d0915b2 0x640038ba114b6) (w 0x3c00680110e2e 0x2cc20c1c11f193a 0x1a3c2c081c1034e 0x213c07b8591097e)))) (q (q (q (w 0x201c0c1880b103a 0x156c30f870b1ae2 0x221464e857b09ae 0x1ec0bc8859023e) (w 0x1fcc3e9802d1436 0x6401e84c507ae 0x3c00680110e2e 0x17a45bd803a80f7)) (q (w 0x4438b807b1012 0x122a03dc00f001a 0x1c0c3f586dd0c76 0x2f2440e858b0a82) (w 0x156c014880114b6 0x13141eb811f193a 0x1c5c00c807b1ac6 0x5e6007800d0022))) (q (q (w 0x358c0bc8dfd10b1 0x4438b801900f6 0xcea03dc00f001a 0x1efc40382d70712) (w 0x21745178d091936 0x142c2cb85c51426 0x29bc43e887b14b6 0x1f4c0038a1b0dd6)) (q (w 0x3c00680110fe6 0x36020bcc1db0aca 0x200c2888be1170a 0xdc35984d710be) (w 0x3c008800d007a 0x2dcc0bc41838e2e 0x1bac43e8ba10306 0x159403d88450b7e))))) (q (q (q (q (w 0x179c01d417990b2 0xec0bc8d628077 0x4438b807b108a 0x358c322800d001e) (w 0x1c5c00c88590076 0x2114007800d0022 0x11f436e403b80f6 0xdc34e842f0c62)) (q (w 0x2bfc2694179807a 0x1fac34081790dc2 0xec1eb87170e06 0x3403d88450b7e) (w 0x24320bcc011001e 0x35c44038a0d0e32 0x5e428b86cf102e 0x3c00685f30b2e))) (q (q (w 0x21141eb80070022 0x32742ad84d700f6 0x5e62df803b023e 0x5e45f0851110bd) (w 0x44006803d006e 0x1ec4228717001e 0x358c2f38a7e82f3 0x1ec422803b02f2)) (q (w 0x10642b78b9a8077 0x22142cc857a80f7 0x44006803d1436 0xa464e4179801e) (w 0x60e43188a5023e 0x3c0068c0310bd 0x32720d3c0070022 0x2294486811f062e)))) (q (q (q (w 0x69c42241c190c6 0x2ef437f41a78306 0xe941d584011426 0x914013802b1466) (w 0x31418581d307ae 0x342410f8341034e 0x1f4c0e088170072 0x3c00687f3006e)) (q (w 0x327401d84810022 0x286c049890d023e 0x28444328aab000e 0x211443188a510d6) (w 0x144c42f41a78306 0x44007800d10ce 0xc5c40b41c1800e 0x243408f8c9d0382))) (q (q (w 0x22940038a1b0126 0x69c0c1884510c6 0x342410f846a8307 0x60c6b181790f26) (w 0x3c008800d10ca 0x1204362811f193a 0x229418b41798076 0x620c1c6c910c6)) (q (w 0x1bac1bb8af5101a 0x3c006855f14f6 0x1b244318a650022 0xec240817910b2) (w 0x70635286e4834f 0x3c00687651c85 0x7560bc88590022 0x3c008800d1019)))))))) (q (q (q (q (q (q (q (w 0x1aba10fc17910b2 0x69c401821f0fee 0x69e008800d001e 0x216401d8e290901) (w 0x7520bcc1a702f2 0xd04431885d14ca 0x3468481790d8a 0xec2408011001e)) (q (w 0x34008800f0f26 0xf42d3821682f3 0x69e008800f001a 0x21720eac4250675) (w 0x1e4a10bc3450126 0x1e94008800f001a 0x44007800d0b2e 0x286c0068216843f))) (q (q (w 0x12040038011001e 0x85e0bc8d070076 0x1b2c43284d7043d 0x120408f8c9d042e) (w 0x140459e421f8076 0xa4e10f88591836 0x2fdc2e381851959 0x75c52c433b87fa)) (q (w 0xf401b843307b6 0xe1c53c80c0806f 0x205c1a78e1710ba 0x1f4438f80370a26) (w 0x1c03f8081195a 0x27b44328aa9005a 0x21141bb86eb0cb6 0x136c26c86ef0676)))) (q (q (q (w 0x1acc4318a650016 0x341c362886b1422 0x21643e987f302f2 0x135c401802f0902) (w 0x342df821f0076 0x2172017c011001e 0x1ce45fa88071cfa 0xcec4228487005e)) (q (w 0x1f4c5cf86ef0d5e 0xa4c2bd86b30fe6 0x2994005886b1422 0x5e468386c510c6) (w 0x136426d848110b2 0x3c00884d71006 0xbe10f803b001a 0xbc2bc85011ca1))) (q (q (w 0x1f4c00584db09b2 0x44007800d0fe6 0x218c532886b1422 0x341c10f88590d8a) (w 0x1acc01d848102f2 0xde1c481d4805f 0xdc0eac01b100d 0x1c50d8bfd1a12)) (q (w 0x5e4683821f10b2 0x44006800f10ba 0x196424c85c8800f 0xbc63c403795c6) (w 0xbe01d84810d8a 0x284435a84010b8d 0x341c0ff86c510d6 0xbc01d848102f2))))) (q (q (q (q (w 0x3ac1944293800e 0xa4c38f8081070a 0x201c32d8e5d102e 0xb941718b7f1a12) (w 0xbc35a82d905c2 0x1c1a281ff006e 0x343f987d3005a 0x21ac5088011001e)) (q (w 0x1b1443189ed14ca 0x5e4683821f10b2 0x3442f803b0902 0x3272003c011001e) (w 0x22cc357402d982e 0x1c0d38d62805f 0x18fc01740378c76 0x4400780370af6))) (q (q (w 0x293c0174037801a 0x342405188651552 0x34008800f0f26 0x5e4683803b0902) (w 0x58c13e8a96805f 0xb2075c30b060e 0x156401d84810e66 0x299437686eb06ee)) (q (w 0x15ec01b80a310c6 0x1c6b1802f18ba 0x5e4683803b0902 0x4400787931a12) (w 0x1e4c68481d5001a 0x341c008800f001a 0x1e4c684402d82f2 0x1b2c4328aa9149e)))) (q (q (q (w 0x6401d8481042e 0x2164442857b0e2e 0x1c6b18a1b005a 0x3c008800d007a) (w 0x2672006c1791a0e 0xf542ed400f8c3e 0x317c5f04011919a 0xbbc6cf8c10805b)) (q (w 0xde0b98314805f 0xbbc451828300e2 0xf636f86e1090a 0x1c465e80b91b2d) (w 0xbbc009803700be 0x28e36f86e1090a 0xf408f854b0155 0xf638886e10146))) (q (q (w 0x13dc27c84830cfd 0x5e606f86a48147 0x1b920d3ca911031 0x1ac03782830aae) (w 0x536177836f029a 0x26aa0eac48309ed 0xe8400642179be6 0x9f626b8a7c843f)) (q (w 0xa4e375829f0ddd 0xca653d8a3f0831 0x299443287a70bfd 0x199c006433b90c6) (w 0x147c27f43878cd2 0xe960d686a48743 0xbcc086845317d9 0xc540b4889313c2)))))) (q (q (q (q (q (w 0x3433886a51186 0x2c427e4169874a 0x280418a86bf0bbe 0x8446c985a70c62) (w 0x65c1d140b18ce6 0x5d42118241075a 0x18c45008de10636 0x2c40b48e6f0d4a)) (q (w 0x65c1d640b19b26 0x8d467781ad02ea 0xf2c65d85db0ce2 0x43445584fd07ce) (w 0x224c21186bf05e6 0x18c450083150636 0x2c46c985a70d4a 0x2c62d380b11252))) (q (q (w 0xf9c038804b15e1 0x5e405841698906 0x135c61788fc8163 0x26dc4c189930ade) (w 0xfba0bcc9cd128e 0x312c37c43a58d7e 0x1af408f870708ba 0x6cc1d643ab8d7e)) (q (w 0xfba211c08f15be 0xeac211845d1c26 0x360c2e985d107b2 0x239416780dd0096) (w 0x2c45fd8639021a 0xbb417782f10d7e 0x17a42f585e505e6 0x22c044800c821b)))) (q (q (q (w 0x43424283a48113 0x37fa045c5e90bd6 0x218c5548a651c8e 0x31940bc86c510ca) (w 0x13d406e83eb0542 0x120c0588bfb11ca 0x17ac2f4808b07b6 0x22e17682ef0bca)) (q (w 0x239414480dd02d1 0x4362418bfb0c72 0x38c4341811f08b9 0x8442048cd10bae) (w 0xb3c12682470096 0x33441d241698c72 0x1afc35e8479090a 0xa2406e8168848f))) (q (q (w 0x2fec123863911ca 0x1afc42d8a53021a 0xbcc17886bd1d3e 0xab2045c08b0162) (w 0x1ed44c240b198b2 0x21c044410d9292 0x2266e18cca810f 0x5a606b84e509f9)) (q (w 0x91e4d98bb71369 0x147a1d2c63f1391 0xfba1d5ccf70bd2 0x334427b83ab14a6) (w 0x79c04385a909c6 0x11e424281690626 0x22e04580b10906 0x35e42ca8b5b02f1))))) (q (q (q (q (w 0x74c1b780bd0d82 0xc54189828b01c6 0x1efc2cc891e82d3 0x1f46328b6d01f2) (w 0x5a435f82d705de 0x35ec2be8269001a 0x3e60448e810096 0x1af417882f31cbd)) (q (w 0x272c42989c68757 0x5e456b887d1c8e 0x2cdc1b7807d18ca 0x4321ecc1d3001a) (w 0x5e415b837715ba 0x14f413585d518ca 0x2f41ec8cbd0d82 0x38c0f38237047e))) (q (q (w 0xeac18a83130516 0x3e421b842d0812 0x1b6c389861d0112 0x1bc036851d0e0e) (w 0x18c423f84790906 0x5a205ec08b1d02 0xc5407180b70d4e 0x3a0436d87070c3a)) (q (w 0x9a423c806d0116 0x2f404886311ba2 0x19f41d540e380de 0x2f407186bd0d7e) (w 0x1c1c24184790c62 0x2ec31c40bd8e26 0x2f4389808b17f6 0x5e41bb81208177)))) (q (q (q (w 0x84c11a836f075a 0xf542eb85db0c1a 0x79c20787cb18ca 0x3a0438383130d82) (w 0x34c0b585a70116 0x2f605d86a502de 0x169c00688f51a31 0x6841bb8adc81c7)) (q (w 0x31940bc89af01c6 0x1f2c0808e950afe 0xbc417782ed0622 0x34c0b780bd0d7e) (w 0x1a9438386db02d6 0x3a0405d85a71252 0x39c42ec40bd8116 0x31940bc8235135e))) (q (q (w 0x5d40cb813f075a 0xbcc3e580e3035a 0xc544498de105de 0x1a9449480bd0636) (w 0x3a0404580bb0b4e 0x2e2205dc6db0e0e 0x2994377837713c2 0x31944d786c510c6)) (q (w 0x115c03e40bd935a 0x3994179800d010e 0x37d42fc85a70d82 0x182c0a187ca81f3) (w 0x14dc5b384570c22 0x21a07cc6db01f2 0x3e4086c4e909ce 0xa240f3823901f3))))))) (q (q (q (q (q (q (w 0x14e474a85f88287 0xc6c189828b0d7e 0x1c1c740808b0286 0x2ee05d86db0e26) (w 0x1bba05ec28b0179 0x1b144318a651712 0xc541778179135e 0x22c05d80bd18ca)) (q (w 0x28205dc7071d02 0x2aec6658de1016e 0x391c4d740a18176 0x261205bc86314ca) (w 0x1b8205dc949068e 0x34c1448071090a 0x2f617983150626 0x2840458dbd0dc1))) (q (q (w 0x3194090817881a7 0x9041bb80e3094a 0xedc1d88bfb059a 0x384c472817114ea) (w 0xbbc3708087090a 0xc6c18a88931bc2 0x3a0404580a101a6 0xc52050c0a1017a)) (q (w 0x1af42d485ab0e6e 0x34e05b86c4817b 0x360a0a1c8cf0625 0x46c0d78adf156a) (w 0x1c416783b7075e 0xbbc370848511ca 0x50e0508bfb0286 0x5a608f86210541)))) (q (q (q (w 0x35940bcc241076d 0x332c6f08911022a 0x50c17682131576 0x28405e808b02d2) (w 0x50e3958246822b 0x50c4e6807b136d 0x103470285df0c76 0x22436080e503a6)) (q (w 0xbb41098abb1222 0x5a60cd8c508287 0x14640954117822e 0x45e01c8243022e) (w 0x26b404a8c650241 0x240455a412187a6 0x146409085df047a 0x1d3c1898bc315be))) (q (q (w 0xe41bb83a9022e 0x33c043814301b2 0x8ec706800c822f 0x34c4d641218422) (w 0x208c07c80d398ca 0xbbc0438143035e 0x33c08281170242 0x2f408a87070db6)) (q (w 0x3e6050808b1d02 0xb341d6811b0489 0x45c09080f9001a 0x45438386db020a) (w 0x22c74080a1017a 0x277406940f98622 0xbbc07c808f0122 0x33c08280870286))))) (q (q (q (q (w 0xfcc3838e81017a 0x28401c81150116 0x34e05080bd0d82 0x2dc36288531391) (w 0x6041b580f9923e 0x31940e98241075a 0x34c35f84e70626 0x45c04381430c3a)) (q (w 0x1c1c36d80cf020a 0x3a0405080bd022a 0x292473a40d38116 0x319405b41178bae) (w 0xf4c4d680950d8a 0x21c36082ef022e 0x3e205bc3f3012b 0x74c1088c39005e))) (q (q (w 0xf541898c650bb6 0x34c05b86bf080e 0x33c08280870286 0x3a04045861d01b2) (w 0x1c1c05080bd0072 0x38205bc1150db6 0x25412185190f76 0x2fec1f986bf05e6)) (q (w 0xc6c18a88931bc2 0x45438386db016e 0x2f401c8e810116 0x5c474740958142) (w 0xb4c389863514ea 0x8fc63580e2816f 0xedc1d882cd0482 0x38c0ca8122819f)))) (q (q (q (w 0x34e1668241047e 0xe8c0a984570a59 0x34c1d68a31032e 0x33c38386db02ea) (w 0x378417782f3010e 0x3646d7831b1126 0x18c435286330362 0x28405e80b7012a)) (q (w 0x2861c6800c812b 0x2f633886730019 0x3902067c38d06d1 0xa240f640d396b2) (w 0x252431f894281c3 0x10241f3842c81c7 0xe641cb800681f3 0x196c1bf86ec800f))) (q (q (w 0x4561328e8c820b 0xcd208bce910365 0x354043411b81f6 0x486388826681ab) (w 0x379a0a1cbfb0dbd 0x1bd46924211844e 0x34cc31481ce844f 0x8d62f98a52839f)) (q (w 0x8de30a84ab0c31 0x282211cc2ef06dd 0x8ee16c8b93150a 0x8f638d83df13f5) (w 0x1a3a11dc33d0475 0x332121c647091a 0x33608881130152 0x27a133c2fd010d)))))) (q (q (q (q (q (w 0xb52135c173184e 0xade1d883b7054e 0xf5a166c857062d 0xc4651c82fd8962) (w 0xe3637e83478df6 0xa2c18a43a38e06 0xbc417980868753 0x1a8c6d4809e85e3)) (q (w 0x842179c6350c6e 0x2d0c39341cb8396 0x25ca108c0ef0686 0xeae63a8565023e) (w 0x2c9402f863304d5 0x1b7a02fc7110dc2 0x175a135c6e10662 0x5446454331899a))) (q (q (w 0xf4e5f186650cd6 0xe244af8001129d 0x38ac16a43d5872a 0x9fc1b442d585ea) (w 0xb5617a83ad05aa 0x21a416a811b0301 0xf6617e86fa8303 0xfae383810317ce)) (q (w 0xfac0608181129d 0xf5a0c0c94b07aa 0xfae37d84b111de 0x3041ea87070206) (w 0x252c0c082f5129e 0x1b1455987608303 0x30540968e6a87df 0x25621f9c6a5025b)))) (q (q (q (w 0x47c4af895b1bd2 0x209c3b883f2880f 0x21a40a2814b080e 0x47c060894f05ea) (w 0x24cc63383d50302 0x18ba0c0c94b069a 0x3044a781810e26 0x9a21eacc67023e)) (q (w 0xfce72b83330432 0x47c4af8bb312ad 0x1e41b286aa880f 0xe1c735821513ba) (w 0xfcc168825d001a 0x4b44ac84071cae 0xda40a281490c6a 0x15940c083d510d2))) (q (q (w 0x3044a7838905ea 0x47c4af8c671296 0x253c17a83890236 0x24cc633811f0182) (w 0x1caa03cc94b069a 0x1e44aa8a8d01ca 0x1a41e9407998ce 0x253c06083950206)) (q (w 0x1a6633818100f2 0x45a03ccd870c69 0xbb419a83b1031e 0x1bf41cc800c8237) (w 0x606577884e825b 0x1f5403f857508c1 0x85624a82570f32 0xdbc05c816b005d))))) (q (q (q (q (w 0x26c205cc2ef1bb2 0xb6c4b9416b8ade 0xb6c4a54257932a 0x8444a1425d929e) (w 0xd964bf898f12b2 0xb121e9c4d71d35 0x135c58342c58c4a 0x101e26b89b887ab)) (q (w 0x1b7a206c4d712f5 0x216c5b642f385e6 0xe4c645440f8fee 0xbca211c00d01fa) (w 0xbce51d85ef0e1e 0x109651d85e11d05 0x165c1fe87730ebd 0x265c4d2895312f2))) (q (q (w 0x28ec2f685ef10b6 0x2c4a212c4250fee 0x1ae2216c3fd19e2 0xe24092442f85b6) (w 0x109451d85ef0e1e 0x262416d8700824b 0x26944d389670b2e 0x28ec2f685e1132e)) (q (w 0x494179840f0fee 0x10fc6ce412590b6 0x19d433b800c85e7 0xe3c2428120881f) (w 0x48638186e1164a 0xb364a182cd1415 0x39ea212cb1b06c5 0x16ac04344338a96)))) (q (q (q (w 0x364c70144538b52 0xa1c54183b7023a 0x2ac592871114da 0x1dc42198b0b023e) (w 0x64445340ab9cf6 0xa1c08ec3b7075e 0x1dc459287110867 0x1d22055c0ab1cf6)) (q (w 0x137c07b445d8a2a 0x27dc02e8a250ac2 0x1f5c3ee87950e8a 0xd9e0cf836680bb) (w 0x118616c81df1689 0x174433c8dc91c9d 0x26aa23cc3950df6 0x1664230447f9966))) (q (q (w 0x1c4423f448189ae 0x26002800888ff 0x13aa241c51714d9 0x47c4da404d809a) (w 0x122e0c2875c890f 0x171c56182931426 0x21ac4318a1114ca 0x1acc26d87b10d8a)) (q (w 0x37bc58984630a1e 0xa44da811f1396 0x12363628863114a 0x41c49388f31172) (w 0x37ac23f89c9137a 0x25436f4495933e 0x133623c8a228933 0x1b244da84d70839))))))))) (q (q (q (q (q (q (q (q (w 0x25bc4c0834105b2 0x39bc24c84cd1386 0x11fc4e48baf0e0e 0x1b144e4441d823e) (w 0x107620e84948933 0x1d5c3a2877519e9 0x2dc2266c0cb0ea6 0xa4c67e84cd02ca)) (q (w 0x57c0b3858c82cb 0x1d143bc8cf4899b 0x13341ba87c50f9a 0x594719830b04f6) (w 0x41c49388f30526 0x211c23f89c912de 0x27b44528bad02cb 0x218c4368aab14ca))) (q (q (w 0xd0416c849910ca 0x27244c88e5d12de 0x10746f789cb08fe 0x2a7424c427b863a) (w 0x11fc13d8acd10fa 0x100a13dc41d1396 0x218c31d88a5181e 0x3944e486c51722)) (q (w 0x31245ff84998672 0x9ec4c084d38426 0x125420e89cb1bde 0x9ee23f85191392) (w 0x139e5468c531c99 0x143c229863b1029 0x139c07280fb1722 0x1b144318a65114a)))) (q (q (q (w 0x3ee2b2847f1392 0x11e406981af0949 0x86c35e87070206 0x3941fa8093066a) (w 0xe544da83f1004e 0x218c4e588a5023e 0x11fc4e486c501f6 0x37ac24640d39302)) (q (w 0x23cc45c80d3137a 0x11fc4e48107124e 0x364c50040d3933e 0x3ee06e82a10dbe) (w 0x26d410dc4d702fd 0xfc616c89c3023e 0x272c6f780c102c9 0xc744b782d907e2))) (q (q (w 0x27b453288651556 0x21b45d68863114a 0x11fc4e483450d9a 0x2b344e543f192b6) (w 0xfc472e80fb1322 0x1b344318a6515fe 0x256c23f89c9068a 0x25bc16c816487e3)) (q (w 0x37bc47e89911cba 0xc741f887071396 0x27b453288651556 0x21b45d68863114a) (w 0x11fc4e483450d9a 0x146413d80d312b6 0xa9c6db416588fe 0x36606c8de084f7))))) (q (q (q (q (w 0x1af419b81cd17e1 0xe0c14e86f0839b 0x59674b8164854f 0xfc615084850dbd) (w 0x114e2ad84871bdd 0xebc0b8828700e1 0x1b7c23cc4850762 0x12361c486e1090f)) (q (w 0x389c420887f1d31 0x270c1f989bd1666 0x93c16c898105ae 0x11121f9c2830c3a) (w 0x2b5c405852b0216 0xee4244871f0fea 0x26d4043800d0abe 0x3054131813d0282))) (q (q (w 0x17f431886a51cfa 0x23cc45c86e507e6 0xb7c16e89c90d6e 0x21a4097838906d2) (w 0x260424687071396 0xb5c16d899105b2 0xb7650089aa8217 0x142c149848b0ddd)) (q (w 0x207440c8a5b14ca 0x41c2448def0b1a 0x68c0c68b2d001a 0xb7413f8259075a) (w 0x1c1c4e5810b0a82 0xe244348369091a 0xb6416f89911302 0xb5c49388f305b6)))) (q (q (q (w 0xa04017410b8d6e 0x5cc500854b01ae 0x18aa0c6c9ab005f 0x210c2af846f0676) (w 0x1c7c4e58b5b0b72 0xd3c1dc87070d92 0x25144ad8019023a 0x37dc1378285136a)) (q (w 0x152c67b8e2f01ae 0x26044d585531402 0x264417082e905ce 0x23cc45c8541031a) (w 0xc544e486b70d6a 0x42c4b7831303a6 0x1d6c372401985ae 0x6418981d30d6a))) (q (q (w 0x2724085896f05ae 0x343388af88033 0x63617d82668217 0x42a12cc0e510cd) (w 0x9ec1d8410b9252 0x23b40434267876e 0xe6401d427b91ba 0x2f9437c86fd0cea)) (q (w 0x11fc4a2403b8e16 0xbee3228b3a84ff 0x26e44da89b11332 0x3fe00980fe8677) (w 0x402009c013029d 0x540a94101802a 0x5600a814e82a7 0x21a053c0a7010d)))))) (q (q (q (q (q (w 0x1394043414f85f2 0x52e0a5808685f3 0x21a068c0d1010d 0x4ec0434147828e) (w 0x5060a080868277 0x53a043c0d7010d 0x138c17c40d785ee 0xbe64e880d6829f)) (q (w 0x11ca1f9c5310219 0xb843d744458b3e 0x11ce1788c9888df 0x357a245c199107d) (w 0x165c121448d8aca 0x73e02d81ce8487 0x10b2100ce150401 0x53c360442d8b2e))) (q (q (w 0x1c62252c5cd0432 0x16ac71f44e589ae 0x76411e44e78b52 0x8f651385b70b6a) (w 0x34aa274c56b197d 0xa543a244eb8c3e 0x29945fa449d893a 0x261c28886d489eb)) (q (w 0x2bfc4c7861f1676 0x1bac43f8bc90e22 0x264432289890abe 0x262a28bc995131a) (w 0x145e09285170156 0x7fc31d8be312e9 0x135c2ad842d178a 0x261c08f898b0b2e)))) (q (q (q (w 0x262a216c94f17d2 0x24e44a7811f084e 0x145c21689911ab6 0x231a216c98d1312) (w 0x10b44c385118a22 0x2492216c5171312 0x1c54606855b1cde 0x262c4c4870b1ab6)) (q (w 0x14662168517023e 0x156c5e2863b1645 0x47c4c5859709ae 0x14643858da7130e) (w 0x26344c48517085a 0x145e4f28028885b 0x327a28cc55f1571 0x66c07f452d8e22))) (q (q (w 0x66e1998a2f01ff 0xbb427b814f094a 0x13bc18a44a58dae 0x16a404344ef85da) (w 0x14c61768db90d82 0x10b425284ef09f6 0xbb42798314894b 0xbb410c819a8aeb)) (q (w 0x53c29884fc8337 0x10b425285750336 0x13fc27784fa8337 0x66e0cd851501ba) (w 0x14c2252c2ed19ed 0x10b40cd8de109e2 0x2bfc5328e468337 0x265424b85651032))))) (q (q (q (q (w 0x261c4c884c50a5a 0x314133831a89df 0x1da4088810f0346 0x47c4c58317100a) (w 0x25d41a1882109de 0x2a0c4a780410336 0x2ed42168879130e 0x24e40cd89750e22)) (q (w 0x11741e3804c89df 0x66e216819b09de 0x1d0426e843b026d 0x1f343e4876b13ee) (w 0x32406383750f8a 0x2f7c0fb83070616 0x228448788db12ea 0xcb2064c9630692))) (q (q (w 0xe5404981510962 0x32465b89950206 0x8c411981f30582 0x1df439787b3109a) (w 0x293c412882f1552 0x1041a48e0b0c3e 0x262c4c78987129e 0x2bfc4c88ca51506)) (q (w 0x10b409287110156 0x24e40cd89630a5a 0x1aaa064c9891a86 0x4de2f282d3093e) (w 0x61a0cdc65914bd 0x22ea118c34105b2 0x52216cae30cb2 0x4a05fc0bf032a)))) (q (q (q (w 0x13b205fc0bf032a 0xd14276419589ae 0xbb4694443b85c2 0xe441c9800c88bb) (w 0x13be2bc8d14893f 0x133a278c3870d55 0x30406444cf88fa 0x14b65bb8acc89ff)) (q (w 0xc5a298c8bf0d99 0x344094457594b6 0x15c4076850a81a3 0xe242d0412989ae) (w 0x15ee43b8aa68ae3 0x380449a834312c1 0x168600a818c8afb 0x15742a184b70b15))) (q (q (w 0x2a945648a76896f 0x192c2b98a708b73 0x10ac5ba8ac48ae7 0x9d414a879e8b8b) (w 0xc4a2e3c68f0d32 0x29ec4e545c984ce 0x84c5ff8d4906ee 0x2b5c43e889b137a)) (q (w 0x12622e6c99f09ae 0x173420e89cb1892 0x135c44d89bd0426 0x34c23f89c9133e) (w 0xc74069441d863a 0x34c269849481a7 0x10744da811f1396 0x283a069c47f1392))))))) (q (q (q (q (q (q (w 0x12a4006441d8292 0x107464485390a7a 0x11fe2ad8718883b 0x25da24cc9db1381) (w 0x1f040fa44d3862e 0x20742c081f58ab6 0x37e44008a5b1792 0x1184674804d1292)) (q (w 0x13144d78c65080e 0x26e449788c111f6 0x257c32186410156 0x187c2f389a30bd2) (w 0x271c4e584990b32 0xe4c08b4581930a 0x46e176811b0b92 0x1cbc11982c103e9))) (q (q (w 0xd24416882f175a 0x46c4b98a4f03be 0x23ec08380410e22 0x190c320892f1182) (w 0x25244e584c512be 0x2ac4dc89af1a86 0x12642f389a30bd2 0x16062c089c71396)) (q (w 0x1b82219c4331401 0xb32114cbad0452 0x26cc4bf833d05b2 0x259219ec96d12b2) (w 0x254400789770902 0x3e4cf8999133a 0x26d44c083b5062d 0x32cc21943b584fe)))) (q (q (q (w 0x2ac32882a1164a 0x16062c085c98e06 0x18fc4d945cd943e 0x160426b85d3936a) (w 0xddc1da45d58156 0x264401e8e8519d2 0x256c2af89810422 0x2ac2e985d50bd2)) (q (w 0x8462c08b330dce 0xb121dac3891d09 0x1ff441282330252 0x32464d8e890f16) (w 0x33a40ef8349076a 0x1c4465982110236 0x166432a865711e6 0x17a44ad80411386))) (q (q (w 0x2ac2e985d50b9a 0x2ccc2f3853f0dce 0xddc19e42118b02 0x2ac1b2803d1d0a) (w 0x392a162c7111966 0x15bc16283b50236 0x174c2f482110c7e 0x17343888cb30156)) (q (w 0x8462c08b330baa 0x32cc10880e304fd 0x160437385cd0e22 0x16ac043421194a6) (w 0x21c18a427f8b52 0x1af42d585a9058b 0xd9618b8984867b 0x296c52789730236))))) (q (q (q (q (w 0x25244af89cb1742 0xed64d787111966 0xedc0c888c30365 0x27620c8c711075e) (w 0x642076c0ed01d2 0xed442786930572 0x131430f87111966 0x294c2f485e71346)) (q (w 0x26bc4e389cb0422 0x268a1dac0ab1372 0x26bc4e584271a7a 0xed44e080ab1372) (w 0x31945e244279292 0x160611a89a3080e 0x167c2c0842712bd 0x270410880ab138e))) (q (q (w 0xed64d78d43076a 0x1162213c57b0d2d 0x15ee30a86190956 0x141e63284070a0d) (w 0x26bc6d281250769 0x16062af89b4876b 0x9aa268c49f09a1 0x1c4402f81438286)) (q (w 0x17e52985e71616 0x15ee00b85af0af5 0x25544b4801b1315 0x395c72a83348b9b) (w 0x175625e8ea08ba7 0x17a62ce82e70e61 0x10162028ca707c5 0x1b142f7ca610d31)))) (q (q (q (w 0x1f41eb85368bf3 0xc6c06f81c080fb 0x257c372808b0932 0x9d40ee8a010d22) (w 0x2a920eec1d304de 0x13142e382ff01ce 0x252439e87db07c6 0xc6c06280dd03ba)) (q (w 0x261449788c111f6 0x21ac5e481d31222 0x2ca44a441dd8d8a 0xefc1dd82f119ee) (w 0x24444c281dd0772 0x218c4528973135e 0x2aa42db81d30b6a 0x272c4e686c510ca))) (q (q (w 0x44c2c4877a83bb 0xbfe5eb850684eb 0x218c452834d04e9 0x9d6362886d1546) (w 0x25242898d810a0d 0xeec17f80c504ea 0x1b1443188a507c6 0x24bc39e87db07b6)) (q (w 0x26bc26289a31182 0x1cf42628735008a 0x7740ef81e10b8e 0x21ac5e4892f1182) (w 0x219455485b50b6e 0x1164e689cb0d8a 0x261417280e7064d 0x8944b9871f1222)))))) (q (q (q (q (q (w 0xb0c65481d7069e 0x2ee4040807f0f46 0x17e4247817d052a 0x119c6698e790b26) (w 0x11402d846d07be 0x2f2449788c111f6 0x2eb443189ed10d6 0x16dc0e985b510da)) (q (w 0x273436288651552 0x128c18d40459396 0xb0c654897302fb 0x123c4a4807f0f46) (w 0x164c2c581a9034a 0x21b45d6892f11f6 0x219455485b703a6 0x1a3c2fc829500ae))) (q (q (w 0x776362886b1792 0x9d648881c10595 0xb0c3ce85670939 0x26bc13a897303be) (w 0x5842a285911372 0x1a3c14a81dd0a82 0x2f2449788fb0bf2 0x74c4368bad10d6)) (q (w 0x1b144328aa90b6e 0x55402b89cd1396 0x1dec053800883bb 0x25cc69f8d5d03b2) (w 0x2f5c6c082750a26 0x161c2a289b9135e 0x229446088fb0a82 0x74c4e686c510c6)))) (q (q (q (w 0x268c0aa805907b6 0x2522004c9cb098a 0x20c428985590e12 0xb2e4dc854b1b02) (w 0xf8c0d285b11955 0x9c3bd858d080a 0x21ac49788fb18ca 0x21b45d68863114a)) (q (w 0xb2c29080590d8a 0x1b144368bad135e 0x273418089a307b6 0x31942a5827480b3) (w 0x25240d4858d135e 0x2402c897302fa 0x5540ee84c5097a 0x16dc2da81d3008a))) (q (q (w 0x21b45d688651552 0x264e689cb0d8a 0x27c2022c513024d 0xbb46f080b10092) (w 0x68c25a80451bf2 0x16342c583f501ca 0x319420380270056 0x21b45d68863114a)) (q (w 0x107c4dc85530a82 0x187437289cd0d8a 0x802022c9af0012 0x371202cc1ab01d2) (w 0x49e2f5821305f2 0xed44af834b1399 0x6960a5836e82fb 0x239a0d4c3bf0781))))) (q (q (q (q (w 0x179435441dd823e 0x9d619f8bb08403 0x1bec506867502a1 0xb965ac83668597) (w 0xbfe47b88bd13b1 0x63218dca570e59 0xbc4058436788ae 0xefe46882c28163)) (q (w 0x13ea1e0c0dd122d 0x15941da43df87ce 0x245a203c7031942 0x2322233c92b1b4a) (w 0x11b6495834b1486 0x187437285411cc1 0x21b45e48bad0d32 0x26c04e86c710d6))) (q (q (w 0x186224cc67b124e 0xfcc6ab855708ee 0x70436080dd0626 0x3641768de10d4a) (w 0xd2c47f890b120e 0x88c24c834f068a 0x338a1f9c4670b4e 0xd2c233c6c714aa)) (q (w 0x2fe61d80be8933 0x44224ec5ef0d8d 0x187c34a44fb81de 0x84404d809d0a0f) (w 0x13c03987470d12 0x14403b805300ea 0x161e41089268acf 0x1a542e3caeb109d)))) (q (q (q (w 0x1d1c2e385668bdf 0x14c03a804f00e6 0xc4c483805100ee 0x159e092892707e6) (w 0x1d1c04d809d0bdd 0x1d4027807307e6 0x171e028807700a6 0x249c4648ac1149d)) (q (w 0x241c2b3846c8bdf 0x49449343138626 0x2743de884f0d2e 0x134448545678136) (w 0x23fc1a48343120e 0x10844898879078e 0x12bc1fa863b0ace 0x25c04e85db0bb2))) (q (q (w 0xd0c48543498446 0x11cc39b8a2f11fe 0x16ac2d481ef062a 0x25c11781f30692) (w 0xc4c0e982230136 0x1e445d6840683df 0x1a4a0f7c6d303de 0x249c108861f0302)) (q (w 0x26c04e81ef0bc2 0x1d1c2cc831303a6 0x1d4027807307e6 0x606028807700a6) (w 0x49449382110a0d 0x274671878d109e 0x13c03987470136 0x14403b805300ea)))))))) (q (q (q (q (q (w 0xc4c0e9818103df 0xf046f0418187e6 0xd141a7890b11fe 0x24ac18981d308ce) (w 0x1264483422f8302 0x24ac18981d3045e 0xbb448541818302 0x8be1a58345120e)) (q (w 0x249c108861f0b8d 0x1cc1f987470106 0x1dc0298075009e 0x604117892b00a2) (w 0x604117892b0e22 0xf1c02689168107 0x8bc4958223009b 0x604041890705da))) (q (q (w 0x8bc1a188fe845f 0x20c48382ed1216 0x2a422f40838302 0x1d8c0898111019a) (w 0x7bc34981d7109e 0x264444809d0c3e 0x1d1c462809b012e 0x14c03a804f00e6)) (q (w 0xc04041805100ee 0x8440c082f10772 0x161c47f83f30d12 0x25c04c84fa8153) (w 0x21b455182ed1216 0x24ac0c080830d8e 0x13da04bc0a911fe 0x21dc46b40a987ce)))) (q (q (q (w 0x24bc493863f110e 0x249a066c7070e26 0x1b7c30e8079093a 0x1e604d809d019a) (w 0x24bc1508707090d 0x88c03c837706fa 0x13c03983f30e8e 0x14403b805300ea)) (q (w 0x242c177890f0106 0x1e604b818105da 0x25c03c804d1255 0x1360c0822305da) (w 0xfcc3a381250bdd 0x14c03a804f00e6 0x241c041805100ee 0x134483846d009a))) (q (q (w 0x26c04e8426809b 0x18c69d40798c8a 0x20e30e8b2480c7 0x242c03189071726) (w 0x165c5628b7f03e6 0x29944278b731742 0x249c32288d71096 0x14c0268c8f024a)) (q (w 0x1d40288077009e 0x157c736406380e6 0x24bc2888916812f 0x7c42fa40cd80c6) (w 0x13c029804d191e 0x1cc03a805100ee 0x111a026c0cd1226 0x21c2026c04d00c6))))) (q (q (q (q (w 0x150436f8e610c3a 0x1c1c04d809d0542 0x216c48b4063925e 0x1642031c063124e) (w 0x26404e85651702 0x134495806380c6 0x2666ac80d6809b 0x1c204dc55b1941)) (q (w 0xb4c294409d8282 0x4635d8010819b 0x240c0318e811255 0x1e46474111809a) (w 0x1dc02780530222 0x249c039807500a2 0x1e6031892b024a 0x303448985170135))) (q (q (w 0x240c03c892f0e06 0x323c031892b009a 0x1dc02780530222 0x245c039807500a2) (w 0x134055891a809b 0x219a026c0631256 0x26da027c1af1afa 0x1aa2028c9b5024a)) (q (w 0x2bfc4d640538be2 0x1ce092871300c7 0x51c09e844d00e1 0x23e203ac26504c2) (w 0x165c679407785c6 0x135c0198031006a 0x1b0c23d807991ce 0x339447d409b8b7e)))) (q (q (q (w 0x19b426b88e7023e 0x2b44508887f0b2e 0x1e1a088c0350066 0x17b446f80350066) (w 0x26c47b811111e6 0x23ec2b2850e8137 0x1d4404d88e7023e 0xc401a8ad11072)) (q (w 0xd4287409b8066 0x47c47d85650062 0x2e3451d88f28223 0x15940888a5b10fa) (w 0x26e08f88fb0136 0x23dc01980350b09 0x23ea019c0790136 0x494479407983ba))) (q (q (w 0x156c23885088137 0xd408f88e709ae 0x44604d84150062 0xc401a85650ea9) (w 0x44447d809b082a 0xac2b280788137 0xc601880350a1e 0x23ac04d887911bd)) (w 0xc2019c8e30066 0xc601988f713d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,92367500042293),(2,15089733908562725355524),(3,140201558532199),(4,9372063014101892038754),(5,210015244574799),(6,13825851550),(7,594281949061111223888777642056),(8,1044962121304572070),(9,981874339568910491),(10,981891931754954907),(12,136355548889139),(13,69822948220969),(18,886422498857074025895694229602),(19,22951977030),(20,188023401308233),(21,22951976982),(22,72544109470549429364244616),(23,8154420250116736983189),(24,7),(27,121508183031965),(28,110513066680473),(29,140204444573918),(30,16711639221),(31,1477255999693332548),(33,4326747475466501712712138131430251301357879300),(34,76775940211563936166690914),(36,11275534473),(37,13423018121),(38,17),(39,65289410724098853989245081),(40,119854821408858),(41,9445818464107209760937),(44,17979777208435041118209782403322785140641742270862339308912644),(46,258937625823242484991772593896565196514078413247528964),(47,1121528262839312565),(48,14228611241),(49,140754133278840),(50,8892402627248079167657),(51,1720444884228071515),(52,810740300024061992),(56,13691617436),(57,16175161464),(58,8670884048183659585691),(59,14647012062340782800900),(61,69826371084310),(62,990912328639299786),(63,14942214005766452543494),(64,14610172612439680614406),(65,2039917),(66,1153061708111864030),(67,959373385405841557),(68,1040444775902650537),(69,1067480119575486633),(73,140200014823574),(74,130307631521961),(75,14094393464882962882651),(76,589330490434385281800417427618),(78,7527145383217088184475),(79,99517346414740),(80,113262516986030),(81,71636972352453842398707867),(82,131955422757064),(83,13020446739),(84,8117540287063797604547),(85,2040027),(86,1243039128766054421),(87,1270064574820999191),(88,959378883836551337),(90,126033542186047456325828627),(91,132507057332377),(92,981887535252062372),(93,9371765728147974070329),(94,131407411994782),(95,1153041364126228631),(96,139650057699387),(97,72846340961476386118508697),(100,16711630906),(101,1243008891927830546),(102,1085478022457639065),(103,102816283967647),(104,65289853445952774123733128),(105,72543408390673691807973470),(106,959373384130732181),(107,13020618931),(108,100617461932185),(112,130303403532450),(113,9371999915327724838936),(117,51177488808550476600909050504810725380),(118,1582191371073917380032056185110532),(123,12765570287405265018909),(124,70126220906305177406480579),(125,1153061706635059353),(127,105014300442775),(128,107214598766743),(129,17114579127),(130,1720444883556589615),(132,72544109439017634902868104),(133,71032952232065437472727198),(134,14698569890),(138,129205166956698),(139,815249399894753432),(140,8560099991054032584840),(141,9445813930267321368728),(142,140752320856216),(143,2089179),(144,17114800315),(146,2040049),(147,1040455772226904233),(148,188022595510297),(150,1153061707239243950),(152,15121510078609214046209153087049875460),(155,72846562344937012799799465),(156,1080990368634232943),(157,873787398823321755),(160,873801142919995547),(161,1153053461707440340),(165,986394983572717723),(166,70730204182737881572589722),(167,14295916706),(168,14966964375),(169,981891933634019483),(171,13624737989),(173,3858156880637391879129872562009310750438457350),(178,131955959210096),(180,65289041735169235863396488),(181,1035947769586303071),(188,1153049609054232736),(190,1144006672785023029),(191,66527634800690),(193,544985586449440793),(195,115463853326510728799469599),(197,129660762420795607546544150),(198,13020651699),(200,16711549080),(202,544994384891281458),(205,13208440770560141156425),(210,8080547705428777451682),(211,194072325898302),(212,229252805451826),(213,1585318751988064281),(217,88521290514584),(219,459394102711345189),(224,15772385436),(228,819750801170038951),(229,1040451374918459555),(230,1035952721147265174),(231,61151708623732728287013357033615392772),(232,11363460092572981403693),(234,8744747601617900683469),(237,196819964190787),(241,959373386010026138),(242,8707921645471974891683),(245,227056064094281),(246,94569275629730),(250,3925084977692829175058192771249308651629887492),(252,1612349146650714147),(254,1612358492499599401),(256,9445818464107210006697),(259,10846928735012546469922),(260,10847144907794660253730),(263,14315182367881767813124),(264,136905305702511),(266,172879228499638258845803380607088704225286),(267,1080992567657357415),(269,66527634874418),(270,819750800968704162),(271,1148531167496429742),(272,1035927981531652258),(275,9408915967110395945119),(276,1932184985214369865),(278,127006143865001),(280,115463853326546462927396895),(282,16711753897),(283,1062978719843999914),(284,102816485294234),(285,3984960624771434192937),(286,65305546098163960627262069445190795268),(289,13578415989046484197455),(291,8855491117548277809188),(299,1144016572014116915),(300,7969898756287098986519),(302,837768498012119080),(307,1153053457277821088),(309,140752119824540),(310,38387453497865138430500917),(314,38386863026392951834222614),(316,1657386792661942317),(317,8670987645269411512482),(318,4058747620859897782322),(319,1040456322788008085),(325,116558635663509),(326,140754602934447),(329,210015244501039),(334,11437481256048577101871),(336,2089180),(338,4685914399168258334775),(339,945879886450947027661186547759),(342,918833841732657308),(344,1657386792662163536),(347,1153053457546281120),(349,193520355352608),(350,981884782848499766),(353,1369121227842879528),(354,959373385405972642),(355,1369155862660481064),(356,71939757092565227463319718),(357,5192928278987741581511248080912552),(358,579401881477822929842563637298),(362,8855292942126404665504),(366,131956227801200),(370,1044962122311393471),(373,1338782651207984607975840436764676),(376,13020602547),(377,17780270328602092265278209970992627716),(380,1040442027123564713),(381,13577375657532561612873),(382,16040845470),(383,5030334710891531416292169246457872),(391,2096685876935456528627668220226119086246789859548002828292),(392,1080995317913796831),(395,188022595706905),(397,4464472393944639283225),(402,51509674117993261889267651377434329092),(404,69825095778326),(406,140204444598462),(407,10330428913095199105044),(408,70126220951332925597876386),(413,911200644559058514433419346010),(414,127008828465333),(419,77380661375806427918753982),(428,2892123),(431,12027736557651680100423),(433,136903896236219),(434,12618716960786700001305),(435,1058466322579939507),(451,132507192058014),(454,9445881515601370595518),(462,7464694291124384699911276423692335),(464,74961518342876125981769876),(465,9408961005856187269310),(466,9150665994297548857451),(467,128655075074102),(468,954862638751506584),(469,12080373812),(473,1153051809486839968),(474,17047691390),(478,178125917454405),(479,115463631965613179963539496),(484,3652793136153727483908),(488,1044935730609332360),(489,3948026620170555809817),(490,3800452667581818921013),(491,14966964382),(492,1153061707306221726),(495,7969952822025367609492),(497,1459208065542299714),(498,14228111443),(501,1153061707306221721),(502,112163609419970),(503,544997683627630624),(504,17181958349),(509,33618529656716747266721858413762303177946120110084),(511,465523226537879964454676911387775179210756),(513,8781690619463602692265),(514,30830486434561701509111874),(518,119858981920822),(519,140203773485214),(520,572019280586596425),(521,64079746962663132638675095),(523,77380144848956864285180080),(524,188025011920918),(526,8117553796211868582042),(527,15839486165),(529,8486430116046624325785),(530,140754200256699),(531,4685981961959366066224),(532,113811936993429),(533,1720444884228038747),(534,14094924830806597451855),(535,1927594522087743541),(536,12214591542),(537,1153051811567542424),(541,4464593996081776746537),(545,1486237360290619461),(546,13355929156956256428111),(549,574473698879455158262861996185),(553,16107044959),(557,1053941276435390516),(558,113261980065942),(560,3984938117768413618217),(561,188022797180995),(562,1657386792661917765),(564,8117540287063797620936),(565,229254751805490),(567,11437553315291949621273),(569,106664775925911),(572,140753394966718),(575,3615971711097099444249),(576,3984978655112862277673),(577,16711753881),(581,9408920470160737034395),(582,69823686492182),(583,1657386792527847503),(584,1490718417781882920),(586,1080990367829139568),(587,193522570068048),(589,945889565199456730109268525122),(591,13825990839),(592,8560262141533687939208),(593,1144013821423296638),(594,117110270763161),(595,1040445327000658083),(603,193520154042445),(604,180325209153544),(607,1585318751988457545),(608,819754098429468729),(611,3925083617061781419952412678152535570640846852),(614,193520355221533),(615,121510062309576),(617,12618473766404473028633),(622,14647124667723489001476),(626,3615985226843783880729),(627,127008827957397),(628,1585336893997047833),(629,544997684499906596),(630,544994384287301682),(631,1720563082667376671),(632,72846488539946319787458718),(634,227057674412063),(639,1144051207033487528),(641,11437355163505415086118),(642,1677910021),(646,10847144907794861588519),(652,4685981958111142568009),(662,170982581428279),(663,1053939631262097570),(664,572023680512254008),(665,495226794768022015288283668530),(671,8855491107653075984456),(676,1612358492500017231),(678,14094370921041806483550),(689,194070111207446),(696,12550856870),(697,4686017992405652463672),(698,231453305004057),(699,227057674887247),(701,8707921668563799457955),(702,819754098428944425),(703,17047478490),(704,1080983765860089951),(705,129206710608035),(720,8043622687684577951899),(721,13577312604387119833129),(722,1878059874593038386),(728,1914091971288031279),(732,453139856041862882764267921428),(734,23891640325),(738,572019281995980838),(740,140204444614890),(742,8043618184635377246298),(745,8523323608042938187929),(746,66528037658703),(756,227054654545955),(764,544997684567212080),(771,11363739314099469885459),(772,7343049350197241128486661276581930),(779,9371819787288971477118),(786,195720250826797),(794,16175177884),(804,102266595188891),(809,1612347497383387183),(815,2555858464789129534723152861593606),(817,93696436745360302324047897),(829,1974507),(834,1071985919098577069),(835,23019331640),(838,1144014369366384691),(847,1067457577842262189),(848,14094393464882962882622),(850,15906726044),(851,1040432131183288470),(852,9445818464107210014889),(854,1914091971422289993),(872,130305752391836),(876,3219781),(889,38387453497865138430525490),(891,66527702114372),(906,16712081577),(908,3615985221895981555737),(909,14499438098204019703812),(910,1751945887061426180),(911,14647012050793696116740),(912,14794586003383372529668),(914,15089787958356128956422),(915,1540282755110592537),(916,572015983461122086),(920,227055728476210),(923,873797844385079445),(924,210015244214303),(925,21103076649220553042591711637287256068),(926,14610163604140780027908),(927,129206710624419),(929,130869835760325128897200163),(930,14351918195407746891782),(931,579387977797812130688010534940),(933,233103042428978),(934,231453774987314),(935,12550840484),(941,130300248866852),(944,1585329197550215200),(947,104466155364515),(950,3219739),(951,3514715),(952,14832853164),(955,279798931323641768027426439172),(957,188022797148227),(959,12618608890893283606610),(960,3186983),(962,3252519),(964,190221686366234),(966,3449129),(967,104465350074528),(971,1630372891680661578),(973,3416379),(975,188181697009966716149051817988),(979,3416411),(981,495455339551440964),(982,3449141),(985,3547445),(988,3449143),(990,3449161),(991,229254751731762),(992,1585329197550215197),(993,3219787),(995,3219773),(999,193137688850243785514731831302),(1004,12550840357),(1007,210015244656719),(1008,139652272644191),(1009,16712081624),(1010,572023680713711707),(1012,5608350661152870907909),(1014,3481929),(1015,100063678734341),(1016,405366852450582597),(1019,1974491),(1020,102816485318825),(1021,9372026984762097361070),(1023,8781713157803174486186),(1040,16712081639),(1041,104465215856800),(1043,1058450378587521197),(1044,140749300801689),(1045,3481957),(1050,1974448),(1051,11363446580124630523949),(1053,3383659),(1054,3416427),(1056,3481963),(1069,1974485),(1072,6641620594089442721928),(1075,7969898756287098986646),(1076,12550856858),(1081,529536193713646644055971642487116828639238),(1082,1878059875398467634),(1084,136904701550793),(1089,1693453526724968569),(1090,1148547113099509926),(1091,1720444884228071486),(1093,1802349),(1094,13135036635968764207157),(1095,188021991727135),(1096,153941828894725),(1097,99517145047188),(1099,544968543952085028),(1103,1540300897052647497),(1106,3383639),(1111,1153038616017846344),(1115,17181843629),(1123,17114800344),(1125,1116992771199557683),(1128,1720444884227596335),(1129,126456052408487),(1130,1720444884227678255),(1132,1751954682080706564),(1136,981884784526180375),(1138,918833841128571028),(1140,69827109019703),(1142,129206912049330),(1144,810731503931039785),(1150,1720444882952609847),(1154,4685954936513512489010),(1156,954863188641259577),(1160,12282405028),(1162,11437553315291949621270),(1164,4464364296557258154004),(1166,4169446102449645043785),(1168,1697926886091186270),(1174,4169446090902021226537),(1176,195720317820963),(1190,55012323443469328975314997),(1255,229254751469587),(1257,7379517383580169338937),(1258,544989436484976690),(1259,14462598659850004201478),(1263,1720444884026351671),(1264,104466155479194),(1265,17114734805),(1267,3375225),(1268,3137657),(1270,3383607),(1271,13355951675504417628234),(1273,140203907596478),(1274,1062978719374139562),(1275,14351864145614343290884),(1276,193134968324319696343904960528),(1277,14499483139698522718212),(1278,66527030820914),(1279,140752455073951),(1280,14832804012),(1281,12751085601),(1282,129208120131762),(1283,128657088454765),(1288,3481959),(1290,4464382312605236477972),(1291,1974492),(1294,1630363545428901930),(1295,1080992567657488495),(1296,1630365194897940522),(1299,1769969080590188548),(1300,195720318345252),(1301,3383655),(1302,2089196),(1306,1720507014756221055),(1307,3252551),(1309,16712081640),(1310,17181794523),(1312,13209409044480025837647),(1314,76775645036653103243755572),(1315,140200283357354),(1317,14094897880128943800412),(1318,572019282264440900),(1319,1603343596931948585),(1320,1720475675117404287),(1321,2040040),(1325,3449175),(1326,66527366152197),(1328,3088753),(1330,3383679),(1332,4686017992406457630776),(1333,32644797429120939409686569),(1334,2040024),(1336,572023680512278584),(1337,1067481768373346498),(1339,4464440851153048338457),(1341,210015244476478),(1343,17114800360),(1344,1153061708514517182),(1347,3481897),(1349,4685981960860928294960),(1350,12550856854),(1351,1153054008510062752),(1353,13135541006139197554724),(1354,227057674633295),(1357,195720318378052),(1358,3449209),(1359,8117540287063797637321),(1360,38387453335714659312222246),(1361,3514649),(1363,210015244632155),(1364,3416421),(1365,3416373),(1366,1080992568865448057),(1367,1720568580225490976),(1371,210562785706016),(1372,4685981958111276793929),(1373,1040432131384615062),(1374,571996610096484253262846828606),(1375,1153061707843354831),(1377,25636626494),(1378,1612358493171146790),(1379,12148072611),(1381,13624737991),(1382,210015244214327),(1383,193520221249568),(1385,196819964190790),(1386,1612358493171146822),(1389,100617462063273),(1390,69827109306430),(1391,1144028117624897718),(1392,572019282264105001),(1394,1044962120431878255),(1395,11363446581224343371796),(1396,23892639749),(1398,8523817022),(1402,16174792873),(1403,1148554258247311480),(1405,140754602934455),(1406,77380661380308926490812592),(1407,17181794517),(1410,1117025214779031651),(1412,544997684500004920),(1413,136904634491092),(1414,128656686538949),(1415,470968576149796767899684002923542193684484),(1416,108207716346633456886612006),(1419,206716306628633),(1422,14315015698961427202052),(1423,8781690634857973596329),(1426,2040044),(1427,11363460092572981239833),(1429,11437526295343385714710),(1430,10805797016),(1431,210018533376127),(1433,1080992568865448047),(1434,195720653922372),(1437,1657386792662171721),(1438,1612358492768493638),(1440,210015244656747),(1443,210563725279268),(1444,229254751608882),(1445,17114734828),(1446,9150395774467387613225),(1447,93701122785877303921459262),(1448,195720318378020),(1449,544994935116857380),(1450,810733705035440277),(1453,66527702040612),(1454,1585318751249883161),(1455,1085498367919390896),(1456,140754602025055),(1458,1720568580225597519),(1459,1080994218401947820),(1460,1720444884228071518),(1461,15705358435),(1462,14631469139),(1465,3449191),(1467,3137847),(1468,103371643899063402742136914),(1469,140204444541097),(1470,1585329197550370889),(1473,544997683627786313),(1475,130305551278274),(1477,230905965559902),(1479,115461123694870047895838814),(1480,69827109437534),(1481,1603340847884443689),(1482,1720444883556851791),(1483,12765845008632473411666),(1484,1612350796187099206),(1486,1080992565644075062),(1487,572023680713678942),(1488,3449189),(1489,1724940787072729168),(1490,8855256909476933795897),(1491,188029844250718),(1492,124258908332215),(1493,38387564223372725196677199),(1494,3514721),(1495,17114652847),(1499,66528037658660),(1500,23575750731575332442406918),(1501,1477242807097303108),(1503,6862999526923884249145),(1504,34156213174257078814285865),(1507,99516809453721),(1508,3481969),(1509,572019282264440905),(1510,210022760964158),(1511,8781695141208057520291),(1513,4685981958111276785714),(1514,1144030866068389951),(1515,120410819035284),(1516,441404446032314418),(1517,8043757814362546061384),(1518,1040435979809480854),(1519,102266796671027),(1520,72544109439018734414512264),(1521,140203907727543),(1522,140754603040943),(1523,100617260621977),(1525,1540282755110805583),(1526,71939757146614470708412578),(1529,1630365194897940554),(1530,210015244181535),(1532,11363464596172608577555),(1533,131957302050973),(1535,1040435979809603753),(1541,196819964190758),(1544,104466155479210),(1546,129205368479907),(1547,69827109437531),(1548,1058450378587480218),(1549,1720444883825385566),(1550,1720444883825385563),(1551,1044931881915711525),(1552,69827109462119),(1553,572019282331656265),(1554,3022969),(1556,1071984270166999111),(1557,188022797328454),(1558,188025011920966),(1560,1657454962584436784),(1561,846844682090460359467689254934),(1562,107605761446326966176481300),(1563,1071985919434211494),(1566,119860995547231),(1567,66527702081572),(1570,210563054059570),(1571,1396149973036736537),(1575,8670987650768714547362),(1576,7969813182946242404488),(1578,819747501359702073),(1579,1540282754305286169),(1580,117110136520861),(1581,14093884491595489140783),(1583,8560293671679284551816),(1584,995395035397914781),(1585,11437553315291949621286),(1586,17047437407),(1587,819754099503210553),(1588,1693453527530406009),(1590,572011034853228594),(1591,229253677752355),(1592,38365611197765780921311502653806152128594427559940),(1593,14631469151),(1595,229255087276082),(1597,130307363242181),(1598,15436775523),(1599,1878127502678442034),(1600,30830375736082308503060484),(1601,873798943896707223),(1602,188180185373013794954013704196),(1603,17181671533),(1604,102816284008602),(1606,3137899),(1608,1974508),(1609,1080992566852010065),(1610,15121652085187000624538223610226065412),(1611,37726237701609613682603340368872850858710633857028),(1613,1878054926186668085),(1617,486442641329258546),(1620,544994935116832809),(1622,2089281327771039405301756061679620),(1623,15532644931812305838121),(1624,255037108223340089959562477572),(1625,140754200207513),(1626,99517413531796),(1628,4686017981958144327735),(1632,14093884491596093153335),(1633,4464621033075992297528),(1634,14093884491596361588791),(1635,995398333932847261),(1636,128657827389637),(1637,1040435979809628329),(1638,1603340845535633449),(1639,195726291075108),(1640,69823804956933137469309123),(1641,202317723713613),(1643,188023938105423),(1646,4169446102448839639090),(1647,8117553796212875288733),(1648,136355146301539),(1651,1720444884227645487),(1652,9372026982009962094644),(1653,8855473082259450224692),(1654,128654940856372),(1655,131405465313438),(1659,117110136520857),(1660,188022796804115),(1662,188022796754963),(1663,9372062984418702459000),(1665,9150639029325103300719),(1666,111230030895653536008077418),(1669,104465417068696),(1670,11437260579116744515609),(1671,118479416146543790858043398),(1672,1153061708111863998),(1673,1540282755110658079),(1675,1540300898462031945),(1677,141299458900022),(1678,193524851785820),(1679,98966449619093),(1680,210015244001311),(1681,2089069),(1683,8560194570494699405465),(1686,74962256307203669542961260),(1687,1585317651738239001),(1688,544989437088956466),(1689,1603343596663513133),(1691,115463853326510728799469615),(1694,16711852233),(1695,878300893853974677),(1696,100617059377302),(1697,16711852185),(1698,66527702081604),(1699,1144046262788341919),(1701,15385007946422381330506),(1702,11437233557519181594646),(1705,104465886945443),(1707,11476992165),(1709,140204444393625),(1712,103371791337882714293026871),(1715,136901949874344),(1717,932356736383549611),(1718,1153061708111470767),(1719,16107839691),(1720,140754602934459),(1721,195720318345284),(1722,107212988154007),(1723,837761893560393765),(1727,900829338626359447),(1729,815246651652620424),(1731,99517077889177),(1732,210563859537958),(1733,4685968447312394436646),(1735,1071985919098437788),(1736,140750039171247),(1738,633902376736029476273035395222),(1740,9408879922918737649830),(1741,107605761603952953134563373),(1744,8597223183125627551913),(1745,99517749076131),(1746,16712032469),(1747,136903493492905),(1750,1035932929870848162),(1751,918833841732681881),(1752,140754603065503),(1753,1085497268072218793),(1754,954819199988318248),(1755,1080961229026295973),(1760,1076489519061254295),(1763,855784545655709849),(1765,8117526774614708134039),(1766,4464621031423234973737),(1767,1017930627868541111),(1769,860287595661549730),(1770,4462657538735940263678972145344562),(1771,1153025970023948441),(1773,130304208838818),(1775,118477608298068373619736582),(1776,12282405012),(1777,12215083159),(1778,66527634685988),(1780,69827109462123),(1789,1062978719843868847),(1790,69826572509257),(1791,13135225826743652696132),(1793,1144030866068373672),(1795,113263121064133),(1796,9371765743541136859193),(1797,837768498012176421),(1799,13873095594086592053374),(1800,1144016572014461054),(1804,13355938164705535516714),(1805,8707921672961711890605),(1807,131955624050769),(1808,122608030015637),(1812,69827109437496),(1814,127007687352483),(1818,7969898756286897660052),(1819,115460902113240587350884446),(1820,115461271246282647860666462),(1821,1860045475479511093),(1823,106663500767381),(1826,117110136406169),(1827,115461271264297046370148446),(1828,139654620708959),(1829,8633913994994082898026),(1830,8855274923878597517424),(1833,579412160077754590009360261178),(1835,1040435979809603759),(1836,1585317651738501149),(1837,15705210979),(1838,117110539198617),(1841,107601113317211693811941429),(1842,1040455773703495846),(1843,74962034712087604405026876),(1844,120959903555740),(1846,14094393464882962882654),(1847,17114685653),(1849,116560313516069),(1851,13135135721761327120452),(1852,193520355352645),(1853,2040028),(1855,14094393464880949616712),(1856,16711999657),(1859,2974053),(1860,1860040527677186101),(1863,132505916539033),(1865,102816485294143),(1870,14094393464880010543231),(1873,1053937981793280162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2170242 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b406a813b02e9 0x33dc01c89528067 0x106418f8a7a806b 0x26e06e83de80f3) (w 0xada088c2f10d7e 0x254a089c3b7050e 0xd601c80350222 0xe401a851312a5)) (q (w 0x1afc289809a806b 0xd1404dc97905e2 0x33dc4bc413b806a 0xd41a2813b028f) (w 0x26e04d8146806b 0x2ba088c11119ed 0x2be1ad836102b2 0x2622088c5130221))) (q (q (w 0x4ee63289af1972 0x128c3778d571d25 0x4ec177874f062a 0x3194363886314ca) (w 0x26c01a80390222 0x51e6c3826a8277 0x218c5328b411355 0x4ec4d787f70d8e)) (q (w 0x7020acc9a9006a 0x27d40d241819b0e 0xbbc3a7826103d2 0x6b65668988834b) (w 0x60436d8771034a 0x218c5328159147a 0x4ec4d780390d8e 0xd608880350136)))) (q (q (q (w 0x47c0888707028d 0x1b7a01ac039006a 0x277c4c5409b8226 0x27a43758c17057a) (w 0x262461e88fc8227 0x169c085413b92f2 0x1c1c0a1410b8bd6 0xdf46c54143823e)) (q (w 0x27344c1864503fe 0x51e4e489bf12ba 0x264e085970011 0x2e0a0acce371381) (w 0x11437289a30a82 0x273400485970c3a 0x232c4c940459396 0x75e663826a834b))) (q (q (w 0x3fe19b80ff0665 0x2c3a0eec03105d5 0x32b20f7c031009a 0x13458e41f1809a) (w 0xaf602689fa845f 0x1fa171c04d0e79 0x1c9203fc031009a 0x1d12175c031009a)) (q (w 0x202189c04d0062 0x275a040c031009a 0x27da18fc031009a 0xc438f43378062) (w 0xc40268c948693 0x1340188c7086b7 0xf06018871a86c3 0x121e3c0310e41))))) (q (q (q (q (w 0xc43bb40058062 0xfce0188bb887bf 0x101e02680310e75 0x111e018804d1a1d) (w 0x32c222fc031144d 0xc426e4467809a 0xc40268c9688db 0xc4026815a88e3)) (q (w 0x11ee01888d882b7 0x4c6018804d0261 0x121e02680311bbd 0x10a24cc031098d) (w 0x1343cf4043809a 0x128e018871c893b 0xc92257c04d13f1 0x1341874325809a))) (q (q (w 0xc41fd430f8062 0xc443943fb809a 0x13407544c7809a 0xc402683fe81d7) (w 0x134018865e87ff 0x83e026820e89a3 0x8520e7c04d039d 0x1f3a10ac031009a)) (q (w 0x8f226ec031009a 0xbca11ec04d0062 0x172179c04d0062 0x7d202ec031009a) (w 0x3b20fac031009a 0x3212076c031009a 0x13402c44fb809a 0x13602682fe80b3)))) (q (q (q (w 0x8ba018c03100ed 0xcdc11740778626 0x141e2cb89bc85ff 0x1072284c3490101) (w 0x2d344c1441d89c2 0xb8a288cc6712ba 0x14ac293846d0a8a 0x156c08f89b68a2f)) (q (w 0xe944e245299c92 0x14ae31180ea874b 0x27144b6834112fd 0x16160f3874e8acf) (w 0x2304458864f1169 0x24424f878e8b0f 0xe9610883a48b8f 0x20f42e1849313dd))) (q (q (w 0x1bac43e887b16e6 0x124e2cf86451756 0xcda2e1c5af0c31 0x5d2078c31301e2) (w 0xe7c10f45db81b6 0x53c10c8010843f 0x2804168811c8023 0x334208ec6350dc6)) (q (w 0xa3400642d18b52 0x4c41ae428d87ae 0x460088dce873f 0x186a03ec54b00f9) (w 0x28022f0c5a70ce2 0x17be0c886e1050e 0x17d606e8cb51401 0x17be3888cb30bdd)))))) (q (q (q (q (q (w 0x20207fc2f701fd 0x90408d42f7946e 0x49448887110322 0x90636c831e8237) (w 0x17fe129825105e5 0xd6607b83590355 0xd0c2378b771989 0x2043c2820688df)) (q (w 0x18e3838062840f 0xdb41b4848b0b41 0x1c1c23c448b823e 0x251c29484e48b43) (w 0x26fc2cf811f136e 0xe544c18993138a 0x1b7c03185a1071e 0xc92305c7070dc2))) (q (q (w 0x10043db8361060a 0x337443a874d1452 0x2fec13580fb12e2 0xe540d2898306ee) (w 0x209430580070912 0x47c4db84d708e2 0xe3c4c989c90c7a 0x27144df859f0a82)) (q (w 0x187403185a10a52 0x22f438386e10dbe 0x2afc57b86fc800f 0x4cc32182f2864b) (w 0x3dc0f785250c06 0x1d2c3b788410a46 0x4ce45e8971085e 0x3ec4a387191305)))) (q (q (q (w 0x14a42a0861d0266 0xe5408f89b709ae 0x1c1c19282fd0df6 0xe541c78993034a) (w 0xa1c4ff82fd0df6 0x338431c826b04de 0x12144e4811f17f6 0x18c4e286e10dbe)) (q (w 0x1e3838007064a 0xe32031c61f1781 0x7be0928133872a 0xb2a143c2e51a21) (w 0x212165cbe5072a 0x36243764085850e 0xb962f68a3a850f 0x26c370817104d5))) (q (q (w 0x2f6a04dc1250e22 0x26cc30f86d51846 0xed436187111b4a 0x192c18f4325934a) (w 0xc94361805086c3 0xe2405f886880a3 0x17bc04d40bf951a 0x10cc370409b964a)) (q (w 0x2694192cd430dbe 0x2692028c0510e06 0x1b144db438d9cde 0x64c095442f80a2) (w 0x11c662f815107ae 0x13261f484c9086d 0x92612482850495 0x9241058c8301a1))))) (q (q (q (q (w 0x132403884a107ce 0x3f443340d1808e 0x3441e8800c81fb 0x1741de40d1808e) (w 0x27bc70c8cd30d22 0x143ee42498c7a 0x102c2658434800b 0xf461a589188497)) (q (w 0x28042a5825f0af5 0x33ac553425f8aa6 0x271c58489ca8817 0x128604a86e4886b) (w 0x272a264c0db1c69 0x15ee4e489b5182e 0x26844db8519137d 0x5ae322816a8a33))) (q (q (w 0x270436281eb10c5 0x36944e689a31372 0x30844d041eb9cde 0xfca2cfcda51bfa) (w 0x15dc5c8864d1a42 0xfbc431816114ca 0x266c2b286c51706 0x41c6d2859f137e)) (q (w 0x36c352841e8aef 0xa41ed89b917ae 0x218c3f688a51776 0x268c4e086c510d6) (w 0x216c24a8577139a 0x107a24ace6f1b4a 0x39bc42d80090c3a 0x2cea0f5c1eb1b4a)))) (q (q (q (w 0x280a2bbc96519d6 0x29ec2fc83ef06ee 0x218c53284c50abe 0x191460b459f8d8a) (w 0x7ac2cf85a19336 0x24fc2628d2e8b3f 0x1b9420f85411332 0x1a5c3ce83be8bdf)) (q (w 0x29941bf831304f2 0x29a42b585691792 0x6c538886b10c6 0x13143228b17069a) (w 0x26dc4b4893f1316 0xefa1bfc9991362 0x13144cd41d183a2 0x74434886990c8a))) (q (q (w 0x1ce43ef83130f3a 0x250200dc01b11aa 0x6c1a6893b05f6 0xc4c1f0822e8037) (w 0xd340828d451b36 0x25144de87390016 0x2aac16d801b133e 0x218c532886b1792)) (q (w 0x1b144328aa90b7a 0x264417d898c8037 0x15dc4b74105930e 0x21ac5e481050036) (w 0xf84203401b8d8a 0x34cc6b9819b0dda 0x212c5d08b7314ca 0x19142cb8b3b109e))))))) (q (q (q (q (q (q (w 0x26844b889bf1326 0x187400d88bd1392 0x152c0e086e502aa 0x7ac24a8da510b6) (w 0x2f244458b3a8037 0x2ae4375854110fe 0x26fc4db855f0c8a 0x2e0a082c9c91342)) (q (w 0x1b942a0819b8abe 0xdfc2d0859f0c3a 0x216c24a801b020a 0x101a0e8cda503d6) (w 0x6ac25f82db1b36 0x26d453d800b069a 0x25144de85811322 0x2eb40e888b9133e))) (q (q (w 0x21b45548aab14ca 0x414362886510c6 0x369424a81eb0036 0x305c4b441d190b6) (w 0x6c08281d119d6 0x6e0f58da510b6 0x25a420f861d0aed 0x7464b78ceb182e)) (q (w 0x51466f83670839 0x8be270854b0382 0x167c4cf8d171379 0x39bc372861d0676) (w 0x2f2443188a5045e 0x7ac00d86c510d6 0x196c03b42fb90b6 0x12fc2748b950356)))) (q (q (q (w 0x26f42c089b50af6 0x1de45c899f128a 0xfea0cdc19b0b41 0x17bc322834d09d2) (w 0x26644d8893f115a 0x2f240e88a110336 0x9bc03b86db10d6 0x2eb417d85411402)) (q (w 0x1b144318a6510da 0x12540f5801b045e 0x216c6d28e6f15fe 0x7ac00d822f020a) (w 0x1a9200dcda510b6 0xc5203bc2ef18b2 0x280413080b9005e 0xbbc11780770dca))) (q (q (w 0x18646fd87fa805f 0xc5404385ad0c2a 0x1b9412f8e6f10b6 0x3415483ac80ef) (w 0x18646a384ab0366 0x2e604385ad0c2a 0x150408985191391 0x26140ff8a76820b)) (q (w 0x268c4e0894912be 0x5ac2c04113939a 0x51e0a3899282d7 0x33dc03b80b90629) (w 0x1554737825f10b6 0x56203bc01b0dca 0x319455b86eb008a 0x37ec15483ad0346))))) (q (q (q (q (w 0x18ec6a384ab001a 0x1af417686150c32 0x39bc6d2885b00ee 0x1b942a0841f005e) (w 0x16cc18d40458036 0x244af8113098a 0x27344d189cb1292 0x2e60b5810480ef)) (q (w 0x21f454e8883028d 0x360c03b80b91c72 0x24441108e450096 0x2804022828104b6) (w 0x216c20f86e504be 0x6c0178e6f1b4a 0x138c28f84f8808b 0x1de06f83a107da))) (q (q (w 0x2b7c0cb807d02a5 0x48c1e6823f075a 0x2c435f8de309fa 0x33dc5e381b10bb6) (w 0x37c6f080770302 0x11436d86a50c62 0x2bfc737801b005e 0x3c43eb40459b4a)) (q (w 0x35142d88e7907c6 0x1b144368bad10d6 0x1f61cc8dd680ef 0x156c1da811f00a1) (w 0x35d471f40b98aca 0x4161ca83a281e3 0x1c2c08282cb0075 0xee2f385ed0be6)))) (q (q (q (w 0x1642082c2ab0391 0x51e3e0811387e6 0x168a0a9c0c708bd 0x2f2440e81f50c52) (w 0x24520acc80114b6 0x7ec550416b8a5a 0x33f423d419b8c9a 0x10f412882fe8367)) (q (w 0x180430182e70882 0x25f20e4c83b0e62 0x7464bf8977123a 0x2e1a05fc425017d) (w 0x4c40ee41eb9a7e 0x72e0e58dd28263 0x2a9a0eec3c70eb1 0x1fc3d141ff94ca))) (q (q (w 0xa542b082c300ff 0x130c2a185f90b16 0x16c25b8cd30c4e 0x7401082328443) (w 0x5b40e2814c803b 0xbbc13581d718c2 0x75e1ec8afa829b 0x922117c2ed1409)) (q (w 0x8fe4f784450882 0x1c4457f8da703a1 0x10344bc81251302 0x74674084310156) (w 0x7460e880ab0135 0x9ea042c5a70109 0xba40e4425185e2 0x1dc20241c98f7e)))))) (q (q (q (q (q (w 0x2eb459a83bb1cf2 0x6ec432886d1552 0x2e745db85d50d8a 0x25fc44e83a70e62) (w 0x2294013802b082a 0x7444c1811f12f6 0x278c08f840d1302 0x35403840778862)) (q (w 0x53c27b84f907d2 0x351c2558cee81ab 0x330a0ddc6190c2a 0x2f2466b848f17d6) (w 0x96e43188a510d6 0x97e34884650939 0x3f213dc865085d 0x144c26480d1035e))) (q (q (w 0x74c66784fc81a3 0x45c0c7845c81fb 0x45e176849f075a 0x25ec49f88e11865) (w 0x2861c580a0831f 0x27214ac85b1349 0x1d400684491ad6 0x34da03ac26304c2)) (q (w 0x12c4006409d85b2 0xaae15a819f0553 0x90c2d884910885 0x187c58486010d22) (w 0x28445e4883d149e 0x21945548d3310d6 0x39946d042438d8e 0x138c10685d90bbe)))) (q (q (q (w 0x35215ac6bb029e 0x26ca054c14f0152 0x6740eb40d5949e 0x24e1ca87070126) (w 0x1c14540419d8426 0xb9e0c983b08597 0x40c1ca870703ae 0xc6e0728bdc85f7)) (q (w 0x1c4c370885b0299 0x27f44f18b6c829b 0x262c56682e11372 0x29942cc85fd029a) (w 0x1444db86c510c6 0x1b7c07d8432829b 0x26e415087070286 0x25ec0a689b51682))) (q (q (w 0x1b144318a650bfa 0x292a0a1c051136e 0x1b8c4dc8c650a82 0x2d6c389861d1696) (w 0x50c48881d3048e 0x218c53285990bfa 0x26dc362886d175a 0xe344d9414380a2)) (q (w 0xbc4d2414d8286 0x218c5328acd1316 0x1444db897b0d8a 0x5344dc81431366) (w 0x142c0728a508677 0x24844d8822f09aa 0x10bc4318a65114a 0x26cc33d89b518ca))))) (q (q (q (q (w 0xcec0a689b90286 0x53617783148287 0x262c16d8b6d13f9 0x1444db814312d2) (w 0x18f412143158b2e 0x50c4b4885b136a 0x90e2cb8051136e 0x17545f987f11669)) (q (w 0x3442f889b50c7a 0xd344bd8955127e 0x20f412183410696 0x25a418a827b1552) (w 0x266402889b70286 0x26dc6328b9e8487 0x26d413dc9b900a2 0x90c4d98e6f10b6))) (q (q (w 0x1444fe89b68487 0xb6c2cb824316da 0x90e0a189691316 0x26d4262863d0561) (w 0x10bc4358bc910b6 0x10544d2801b1366 0x6e2df81430486 0x28042aa82830915)) (q (w 0x1c1c1c786e10dbe 0x9ec121c85b1cde 0x6c42d89b50b7e 0x89c17e401b934a) (w 0x1c1c1c78d710df6 0xe3c1a38d70844f 0x27fc34d86de84f7 0xe3c4f986fb05fa)))) (q (q (q (w 0x2afc09642838e26 0x2ba096c707175e 0x4b463240af8a1a 0xac600d89b10ab2) (w 0xc561ef84fb0b21 0xc26266815d0611 0xf7c10781e11525 0xc7c18986d90612)) (q (w 0x125c2c684c3097a 0x21945558aa91706 0xa9c4368bad09ea 0x1b244318a6513da) (w 0x2042184c34105b2 0x151c18585b70366 0x1c9a0d9c05b03c2 0xc7c1f9823d09b6))) (q (q (w 0xf7c2c88cc30c96 0x70430e81550366 0x26cc18485410dca 0x2aa445689b516d2) (w 0x13d445288651556 0x27b4153886d175a 0x2994158812d1372 0x6c4d886c910c6)) (q (w 0x1444db834105b2 0x25ec14a814312d2 0x30dc5d383388367 0x2b0c109863b06ee) (w 0x26c40a185cd0dd6 0x2da44d988a50036 0xc7a153ca65136a 0x122422f829309de)))))))) (q (q (q (q (q (q (q (w 0x32a40068cfd0d66 0x1874352813d07a2 0x98c43488a5115a 0x26cc1c482f506d2) (w 0x8b44aa8a6516d2 0x25a43648863054e 0xac409689b90286 0x26d400d89b10366)) (q (w 0x2e3c02889b7052a 0x21a41b48c1500ea 0x169c153838905ea 0xa544da8b691366) (w 0x6cc09689b90562 0x26c4364886314ca 0x4f602889b70036 0xa4c2778a9509b9))) (q (q (w 0x4f435b82db1586 0x1b244318a65114a 0x1444db814312d2 0x26c409689b90562) (w 0x4f60d9831d0036 0x1af403282a713cd 0x2b0c31d837717fe 0x8b402889b70dd6)) (q (w 0x25544f4801b1362 0x26e40d9813d0696 0x26dc0a18969025a 0xac400d89b100a2) (w 0x1d8473c84fa80cb 0x26d459a86250f82 0x22144cc85e51366 0xf5c2568d990bba)))) (q (q (q (w 0x2aa445683990556 0x311c4368bad10ca 0xc8c0f98b2b01ea 0x1b2443189ed05b2) (w 0x26dc0a189690682 0x15fc17d897b00a2 0x25541f5801b1362 0x2cac47087070562)) (q (w 0xd04364886313da 0x25a44bd8051136e 0x1942bf82fb0286 0x344406a89b4827b) (w 0x219455487071502 0xbec4bd83410d92 0x6c4d880650afe 0x1444db814312d2))) (q (q (w 0x2d241e040d5827a 0x1224732831f0b2a 0x7dc06a839907ae 0x3cc0f9813d03f6) (w 0x22b4595832301ea 0x218c4f6886505b2 0xbec4bd83410d92 0x6c4d880650afe)) (q (w 0x1444db814312d2 0x25ec1a08dcc81ab 0x26dc0a1896905f6 0x26cc54089b500a2) (w 0x26c406a83771a22 0x1942bf87070036 0x6dc03e818e827b 0xbec4bd83410572))))) (q (q (q (q (w 0x25a402889b70036 0x91c30f86910286 0x18ec17e89b3027a 0x2a0437d8d11136a) (w 0x27b445280d506ee 0x1b2443588631792 0x1c1c17d897b0682 0x26dc0a189690afe)) (q (w 0xac400d89b100a2 0x984500401b80ca 0x19637280518ffe 0x14657f86db00a1) (w 0xab206ace7907c5 0x273a09ec2ed01b2 0x83a0a1c46705be 0x32a41e8830702c6))) (q (q (w 0x2804054418f83be 0x110421e82fe8153 0x7ee1da89cc8367 0x2fa123c0c91325) (w 0x5041b740bf8e22 0x281214ac5ad0c1e 0x12cc00642a785ea 0xab62a68e6c8557)) (q (w 0x28020eac48503a9 0x1af414a42b19832 0x18cc09282b6852b 0x1c44370817100c2) (w 0xbee5928da50d4a 0xb6449681251355 0x254c17d89a912ce 0x7441b18b6d00c2)))) (q (q (q (w 0x24d217ec03d017e 0xc5c49942ff862e 0x270c240895a8613 0x3c59d832392de) (w 0x21fc5e488790036 0x7441da8c650dd6 0xf474082fd017e 0x48417d80ab0422)) (q (w 0x9ea007c083024a 0x9ee00782fb0e16 0x3a8a0bcc17904cd 0x15d449a41c5838a) (w 0x2914553848310fa 0xed4055803d0036 0x3c05f81d104f6 0xf609282fb0422))) (q (q (w 0x2c92133c9050769 0x14543888e7b0866 0x1bca13dc06114da 0x31941bb84d716d6) (w 0x359c108801b076a 0xbec09280ab0242 0x74401e82d9001e 0x1422007c27b017e)) (q (w 0x394194403d83ee 0x48600784fe817f 0x9ee30185ff0c01 0xbee28b85430a4d) (w 0x2f6217ec11f0035 0xed219dc3fd18fa 0x17221a3c11f02d6 0xed21b1c7151b4a)))))) (q (q (q (q (q (w 0x296c43e8363159a 0xd8e00780c90056 0x3bc1b180ab0035 0x3221b1cda71276) (w 0xd0c04d800f068e 0xd8c4a8893b01de 0x26e6a18d3d03a2 0x4944cf8e810a65)) (q (w 0xb6c055801b09ae 0xd1e00780c912ca 0xd1c4cd81ef04cd 0x46c26b896505b6) (w 0x350c4578a530036 0x3240558da50e22 0x34f404d80b9001e 0x24f463e87188137))) (q (q (w 0x2c2c5b6800f0192 0x484172805e84cf 0x99a02fc09b046a 0x294c2f384830172) (w 0xec53f42358136 0x265c02f823503a2 0x135c136403b8136 0x157c00780c916d6)) (q (w 0x369452282110036 0xec20a86e7024a 0x2e4272894080bf 0x356c00d800f0192) (w 0x36940f781d116d6 0x1b0c02f81fb0e16 0x8445b58bdf04fa 0x1c2c0928da503de)))) (q (q (q (w 0x3c361805f03f6 0xcea02fc01b0076 0x269c01d8b6d18e6 0x259c00780c905b6) (w 0xf4a02fc0ab00be 0x3244b689350756 0x26e0e8801b001e 0x20f45d68b5d04f5)) (q (w 0xd6459d884d10aa 0x256426b861f0b32 0x2ac6d2801b0422 0x225405c8933098a) (w 0x145401d800f0192 0x12e415f81f48173 0x1e343de8bad0466 0x104262884f10aa))) (q (q (w 0x7bc1b88cae83df 0x1b7c30e8b3b109e 0x3240ef80631286 0x1c446d2803b001e) (w 0x1b0c3f480ab0036 0x18e00780c905b6 0x4b419685d10125 0x484049ca53072a)) (q (w 0x145402f80630136 0x8440558a6d0172 0x7fc40c40639b4a 0x326262858b0137) (w 0x2cea04dc2110135 0x1bc443f8bc9190e 0x84406485410e22 0x3694055801b076a))))) (q (q (q (q (w 0xddc1d840c98076 0x26c2c881a30192 0x15f404983b518ca 0x350c536801b0172) (w 0x13140558da50e22 0x18e031803b00be 0x1874049832303a1 0x6c3858da50dbe)) (q (w 0x18c72681fb023e 0x49402f800f0d86 0x6da031c05f1d02 0x208402f409b844a) (w 0x24e049805e8173 0x259c4a9892d1351 0x72c732828c8193 0x169c3378d111b62))) (q (q (w 0x2dec385811f00c6 0x32402f812d0126 0x2e40318b6d1356 0x2f7c02f8b7b023e) (w 0x482031c00f0126 0x17e02f80631d02 0x21fc5e480830d31 0x64408d82b90276)) (q (w 0x17c00780ab14a6 0xec20a8e1f1356 0x7ec28d88c6801f 0xec20a86c3001e) (w 0x105428d87e2801f 0x2f1a007c00f0076 0x3c13581b102f2 0x17c52987110156)))) (q (q (q (w 0x3e3888325024a 0x2cc220843d0261 0x17e17588488077 0x180c4ac8ca912d9) (w 0x2dac3638865107a 0x20e023847080c7 0x3c4d083d512e1 0x166c2ce830e8127)) (q (w 0x2ce3168b4a8157 0x17da05cc18d06d5 0x3c2fd40c9801e 0x47e00789be8237) (w 0x25c2090c00f128d 0x3c4d64125801e 0x4ee007851e8263 0x27220bcc00f1341))) (q (q (w 0x3c4c14191801e 0x72e00789c4836f 0x22f20e8c00f0a39 0x3c4ae41ef801e) (w 0x7fe0078b0483eb 0x383a108c00f19fd 0x3c7334225801e 0x99e0078d2c846b)) (q (w 0x338200cc00f0031 0x3c004426b801e 0x136007804c8013 0xe820d2c00f0349) (w 0x3c003427b801e 0x9f60078528800f 0x159a146c00f0a21 0x3c68142bf801e))))))) (q (q (q (q (q (q (w 0x306c6468a20801f 0x2ccc0c8811f0396 0xbae29d801a85cb 0x7d2187c5370035) (w 0x29740f7406980d2 0xcb670481fa864b 0x5e219dc9090261 0x2efc123434793a6)) (q (w 0xd8e3f781ee86b3 0x3ea03ac26500e9 0xbbc06740fb8e0e 0x92e2f1824a84cb) (w 0x30a1b3c5130991 0x141407640c38bd6 0xdfe1dd840481db 0x10ca10fc21f1b29))) (q (q (w 0xe540eb438b8db6 0x8f62de823c83af 0x2720cdc3830335 0x1a24682409d8682) (w 0x7600e8042871b 0x172021c055039d 0x1ad4055405584e2 0x2ae270801a80bb)) (q (w 0x6a086c10d0035 0x115c00d41cf889e 0xe8e22a801a8743 0x6a1d3c54f0035) (w 0x52400d43b18a96 0x5160a2801a8293 0x6a09fc13f0035 0x154400d43b58a6a)))) (q (q (q (w 0xf1e228801a8777 0x6a0a5c14b0035 0x14f400d43cd8a72 0xf4e290857e8037) (w 0x521eac52108b1 0x148400940158a42 0xf6629085568027 0xb521efc70707e1)) (q (w 0x15c02142d58712 0xb1e1df82c68087 0x17202ac28f00a9 0x33b4235405d8d66) (w 0xefe43282fd051f 0x30ac39881350791 0xeac29285231706 0x1b8457f854107ca))) (q (q (w 0x49444c86e7077e 0x218c45288650f4e 0x258c5ef82fd0e0e 0x2bfc4b34135871e) (w 0x219417e828f0e0e 0x5dc072821e851f 0xd240b080810316 0xba40e4835704a6)) (q (w 0xec523852512c6 0x6fc139843f0882 0x180c5f985b7049e 0x218c44c82fd0c3e) (w 0x20f43d38aa910da 0x1adc35a82d710ca 0x12c431d8559063a 0x40c38383950df6))))) (q (q (q (q (w 0x544012896a8077 0x12c401d896d1a22 0xe5408186fb0c76 0xb5c383886b1422) (w 0x66415440258d6a 0xdac37d86fd055e 0x9409a8bdf06d2 0x1b14147870705ae)) (q (w 0x216c4b34025824a 0x152012c02512de 0x1a4422083bd0372 0x1804510844519a6) (w 0x1e9c41e884f0b6e 0x1eac4198b731552 0x12a41ea403b9732 0x185430d80170c62))) (q (q (w 0x26aa00bc105043a 0x187c0c84055940e 0x216c09841058396 0x2a7a082c105026b) (w 0x10a41e641518a26 0x6a0c5ccc9161a 0x1d0a0dcc30f1c42 0x166412a81d90406)) (q (w 0x7263898200837f 0x36cc3718667099d 0x2cf2100c7130392 0x166450e86090786) (w 0x33a10ec31f0f86 0x712067c08d038a 0x1c210fc2391912 0x4c0f48253874e)))) (q (q (q (w 0x1d9c297401382da 0xda42b88d91075e 0x10e418742738712 0x94e1dd8252851f) (w 0x91a154c24f1821 0xcfc09042af86fa 0xcfe109833885d3 0x25244a08c211289)) (q (w 0xd2c0344349869a 0x156c02c434b8602 0xef414c824080b3 0x16d43cb8a21091e) (w 0x2da40c485990c3e 0x2aa420a863f0dda 0x21ac5e48865107a 0x1a62120c86314ca))) (q (q (w 0xcbc08785890456 0x3bc1d884fd018a 0x21ac5e487e10ab6 0x315a087c86d1546) (w 0x26140878e7906fe 0x444488894918aa 0x2edc2ea83db03a6 0x9044b98dff0c3e)) (q (w 0x21945548223082a 0x21b45d68863114a 0x335c17b410f8bfa 0x2a9c14984ef0936) (w 0x51400d422b89ae 0xa66085897c8483 0x2f2411fc5b1047d 0x7640f087a7107a)))))) (q (q (q (q (q (w 0x2edc6a2886510d6 0x4b44be82f78d8a 0xcbe17e81b7113a 0x11c417b85eb12f9) (w 0x39bc15f8b9d065e 0x22744b089790a26 0xbf41468047082a 0xcbe0db84c1174a)) (q (w 0x33bc0e18ddb0d51 0x1c3403e8afd049a 0xcbc16985f1019a 0x6dc260828d008e) (w 0x36b40d78386865f 0x346c57a83b700a6 0x17c412681c30d12 0xd5e066804705a6))) (q (q (w 0x24426584f10895 0x30a048c5f105a6 0xb4c159844b0cce 0xd5a159c0cd0be2) (w 0xb4c12681c31bb6 0x13042f880cd008e 0x2e420e1c28d036e 0x23c5f043578862)) (q (w 0x11c19d851318a2 0x130414685eb0386 0x144c12c437f836e 0xdfc1fa89790a1e) (w 0x10c43628863114a 0x9660db84c1051a 0x9644be864506ad 0x70c5d2832f065a)))) (q (q (q (w 0x2e7c0db4259836e 0x29945a082bf0532 0xcb414686c510c6 0x6bc0e18ba5065e) (w 0x6dc260843104b2 0x1ce446a83f28387 0x299459742598fbe 0xa3416986c510c6)) (q (w 0x2f345af4299836e 0xa3416983770c6a 0x2bd40db84c10362 0xa640d18593096a) (w 0x2eb44318a650a82 0x6dc14686c510da 0xcbe0e7830e8533 0xa3416982991d1d))) (q (q (w 0xf6214cc1b70982 0x18d442d8b5f08fa 0x3433582fd1d1e 0x1f441483af072e) (w 0xb4c14c89850e1a 0x1f60db84c1051a 0x764181839f12e9 0xe3c1f083dd060a)) (q (w 0x2cd45db862506ee 0x28b415f86e108f2 0x2aa43cd897915fe 0xbf438386c510ca) (w 0x70c1a38961113a 0xa660db807d174a 0x9e4468807f058d 0x15ac2b486e90d2e))))) (q (q (q (q (w 0x189c326831480ff 0xae42fc86970c52 0x68c0b0817b075a 0x131403f8b830ec2) (w 0x218c532886b1792 0xc0e362886d175a 0xcb42188add036d 0xddc18143058532)) (q (w 0xa3411183050607 0xd1c4b0834d113a 0x2e9414c832d0386 0xf3203ec1b700fa) (w 0xe8c30941c3828a 0x1b145308b3a8533 0x44e4478112860b 0x2e941a3830315d9))) (q (q (w 0x2264083802512e6 0xa34111807d0682 0xd5e1d0801a862b 0xa3435283670675) (w 0x2da218ac31506ff 0x944b989e90756 0xc5415f807d0682 0x76410a4315974a)) (q (w 0x1894301879711a2 0x1a445b489df0b6e 0x213443d88251082 0x1efc398874b1946) (w 0x2b1408f421585b2 0x20942f581f31456 0xa2454d824d048a 0x13dc03883db059e)))) (q (q (q (w 0x4c428983b102a2 0x135c26a80470c3a 0xe945fd826b042a 0x1f4146837f057e) (w 0xc540c881250c3a 0xc540034215865a 0x64210ac215048b 0xc5410a8179098a)) (q (w 0x9f42b18590849b 0x3cc0aa83f30513 0x1acc135845f0d4a 0xdfe083831f03de) (w 0x16dc34c81e1058d 0x1d344158bc910fa 0x2b4186439f8e96 0x1a64163827700ae))) (q (q (w 0x2aa453287b3109a 0x7642db8825105e 0xe7c26c84db0782 0x1d4c3ce824d06fe) (w 0x41c30e8313063e 0x49416c819103de 0xcb4146822300fa 0x21fa02bc315048a)) (q (w 0x18743268ce70d5a 0x192c5d187de815b 0x93434742c78976 0xe7e18a81910c3a) (w 0x16dc1868cfd08bd 0x1a64161809b04ee 0x1e0c3c0824d0f3a 0x24c41cf86450412))))))))) (q (q (q (q (q (q (q (q (w 0x1ee452d8bc90656 0x21f443f8ba10f5a 0xe142bc8bf501ea 0x187405682c700ae) (w 0x5e416c819103de 0x88c03e8125042a 0xc54122832d051a 0x3d4079804c80af)) (q (w 0x13041748124809b 0x2dc02b409b80fa 0x14a02bc28d0136 0x2a9c1d840538566) (w 0x944b980570dca 0x299419d807d0682 0x30a05bc6c510c6 0x13d40a342098496))) (q (q (w 0x218c4368bad0756 0x51e08386c5098a 0x193432585eb068e 0x25cc04d8ba519d6) (w 0x1f41a0828d004a 0x85619d885b016e 0x35bc0388475086d 0x169c30a861304c2)) (q (w 0x258c104863b19d2 0x1b144318a65159a 0x25cc02383670a26 0x18ec0e44209804a) (w 0x9161468057016e 0x2e94326864b028d 0x26c1048347048a 0xd04012897300ae)))) (q (q (q (w 0x2dc19d828d00fa 0x216c6754147842a 0x25cc19d80b7028e 0x2de03e8341004a) (w 0x2420a3c1cf00e1 0x184a048c0c3011e 0x19c414c40c3828e 0xd8437541cf8b4e)) (q (w 0xd82104cce717ea 0x15c51642158c9a 0xc3c4118146848b 0x4fe0cc813f032e) (w 0x386c05083b506d9 0x299403c414784c2 0x125c40e881914b6 0xcb403e85410762))) (q (q (w 0x6440bc84c5048a 0x15c37280b70262 0x916469886080f3 0xafc1358c4516d1) (w 0x1f405b812505b2 0x16b40a5836e8497 0x5a4433424d8d7a 0x280428980471046)) (q (w 0x91c5cb82b082d3 0x92c15283771016 0xb6426b8c6d0e9a 0x15040c8807d024a) (w 0x28b419683b10abe 0x92e05b80570676 0x9ac6c780bd023d 0x6bc12585950b2e))))) (q (q (q (q (w 0xcec1b380b702d2 0x5a6146809b00f2 0xa0412285eb1a4d 0xcec50082cf02d2) (w 0x26c1468079008e 0x2f3a03cc0570dca 0x7842db41698b56 0x196c1028286848b)) (q (w 0x80403c42058706 0x47a100c28d00ae 0x9f403e82010126 0x26c3898053016e) (w 0x24e146807900ae 0x184a100c3210b95 0x165c0ff811f026e 0x2dc02b828d04d6))) (q (q (w 0x72a09bc59500f2 0x47c46989050c2a 0x165404882b3019a 0x26c14681370d66) (w 0x1f409282d900ae 0x24c17e832d00f2 0x1e2048c0b704fa 0x143a066c0b700e6)) (q (w 0x2e2c52d8b730402 0x47c007813787fa 0x1f414680cd0392 0xbf4196807900ae) (w 0x5e4048827d0126 0x4dc03e400f816e 0x18ec0bc809104fa 0xbf419680b7001e)))) (q (q (q (w 0x65c17540cd8126 0x105c547847d033e 0x1c4c0d782d30d62 0x21ec41e86010872) (w 0x47c2f283870dd6 0x26c15f8105019a 0xcb4146807900ae 0x2dc13e809305fa)) (q (w 0x336007863b0122 0x3343308137023d 0x1f40bc800f0c76 0x24c17e832d00f2) (w 0x3e04880b704fa 0x26c007871300a5 0x3e146807900ae 0x33dc0fa83430241))) (q (q (w 0x38472240538116 0x1afc1a18e2d0242 0x14e045805303ea 0x15e35f8da3029d) (w 0x1af42d785ad0589 0xbc46d1808680f3 0x157c0d38b7c80fb 0x78a045c5410762)) (q (w 0x90425483a10142 0xec405581c1028a 0x6c368836c8123 0x26e1f382d08127) (w 0x137453288a509dd 0x2b744318655053e 0x33600381fa816f 0x9f409bc1911796)))))) (q (q (q (q (q (w 0x8b40db419790b6 0x1d3452782d903ea 0x9b443e82471742 0x6440fd83a51682) (w 0x9f413580070bfa 0x65c0bc815109aa 0x17f442d8553024a 0x374250809e82a3)) (q (w 0x72a06ec55300de 0x154c03681510382 0x9f45e5406d81ba 0x30740fd40dd8396) (w 0x251459a894282a3 0x67e2b0831e832f 0x163c0ae817b0e8d 0x1a2c5328bad1586))) (q (q (w 0x29c4431886d0c9a 0x41431386c70ae6 0x13720aec55f1386 0x5ec0ae81df15ce) (w 0x2b0c149868b0b1e 0x2aac5328bad14e2 0x218c436855f04de 0xec4500857310ca)) (q (w 0x256437286c70a82 0x4144e1861d0002 0x8240af82bc834f 0x1a2c5328bad0b1e) (w 0x2854538886310da 0x9bc16c86270d8e 0xec4500897f0abe 0x1874372822d0a82)))) (q (q (q (w 0x69c08289c3116a 0x23543ef831282bf 0xdcc532820f0e72 0xb6c3638a1510c6) (w 0xec40ae815f131e 0x22d4314888b0a82 0x57642d81051386 0x2ccc29883b11115)) (q (w 0x576082885b02ba 0x1a320afc1891a25 0x1354004817f045a 0x272c30f8ca912be) (w 0x6be2cc81fb10b6 0x13540d7825702fd 0x1b920d7c1fb0602 0x14e18e800f00a6))) (q (q (w 0x13f20e4c20b01fd 0x2e1a0f1cc7b04fe 0x4ec13d84f9079e 0x6e40c584f683ff) (w 0x8fc4ad418b8156 0x1782100cbc912ae 0xc5c49c420b894e 0x2ac0c584f8847f)) (q (w 0xfe42b68c2a8317 0x218c45285731346 0x2c444e5424b8d9a 0x271c170821a84db) (w 0x34c2137c985132a 0x7aa13fc59905b2 0x11a418741eb97f6 0x19c4b742878156))))) (q (q (q (q (w 0x271a146c97312da 0xc6c15641af835e 0x29ec2b7841906ee 0x2ac0a7828d035e) (w 0x31bc0768196851b 0xa4c29f8cd707ee 0x2a9c20c8c2d09ae 0x65e5548dff0ade)) (q (w 0xaaa14cc40b12e5 0x7aa152c60d04c6 0x3740c842ab95fe 0x113430940dd82f2) (w 0x31bc07642ad8b5a 0x55c0dc42b188c6 0x1cfc04c86c08567 0xafe0a2836a8133))) (q (q (w 0x56e00183c302b5 0x17042c38c6f0285 0x28dc0ad849b0b7e 0x30b40af8a950102) (w 0x229453287a709ae 0x1920a1c29f0dd2 0x1bbc37583770c76 0x57e1d0809a82b7)) (q (w 0x34ba162ca0501ae 0x46c2eb42d18a8a 0x836442866f041a 0x1dc16c817f1ac1) (w 0x38ec4e14077914a 0x26420142e99322 0xbae5b589d48133 0x45202fc05f0cb9)))) (q (q (q (w 0x1a940614115828a 0x1afc1ab80d68187 0xc362d3812685e3 0xc564c6800112d5) (w 0xc6e67483ab14e1 0x1e5a033c06712d9 0x20f45548b350886 0xcae1b188988643)) (q (w 0x7c0108c351131 0x4e460b401f8046 0x1a1415f80c28043 0x30e1d3832e8047) (w 0xafe37088b704a5 0x1c2129c2530dc9 0xcb606183cd0776 0x87a197c4391a95))) (q (q (w 0x1b7c31a8c6102da 0x67a0b6c6e105de 0xa74268419f8aba 0x39cc1cd8bfe8677) (w 0x3a245db82d71312 0x944d4859902fe 0x26a402a82f68683 0x1a9a17bc9ab1152)) (q (w 0xd0e5aa8d3f01ae 0x391a1a3c2570329 0x1b144318a650ade 0xc3c34f8b6686af) (w 0x2da4443855906ee 0xd8e0bf89a886c3 0x117c1b7c0f30831 0x1564147438793fa))))))) (q (q (q (q (q (q (w 0x2147cb690f2e 0xa4c1bb84dd17fe 0xc742b784ef14f6 0x2654116895e8003) (w 0x218c5548e89149e 0x22321cdc59910ca 0xe7e4d4896700c2 0x25bc4de82d918ed)) (q (w 0x23c403443af9302 0x7141518d0a80d3 0x26443a78c1113c2 0x2994561837706fa) (w 0x7164c086c510c6 0x187459983610719 0x316437284a1002a 0x87c067814d010e))) (q (q (w 0x1d3c2c282ef1402 0x29944358bc90ff2 0xec4147408790c6 0x2b0c2af807f1926) (w 0x2f2453280871c8e 0x21944358863107a 0x21e0e286c50446 0x9ec68f8d3f0171)) (q (w 0x18745fd8a9b07b6 0x12fc15e40b98dca 0x2d942af831f0356 0x264405c85410762) (w 0x274561837706fa 0x25144cf82310c4a 0xcac4c089c312de 0x27b453288651552)))) (q (q (q (w 0x1b244368bad10c6 0x15c04340b9801e 0x13dc0f584f8810f 0x1ba45be40cf8dca) (w 0x15041d8853114f6 0x71409d80ce838b 0x29944368bad1cfe 0x3c05c86c910c6)) (q (w 0xa4c07680e2819f 0x227c29881b508c6 0x2ac0a787e10a16 0x229473f80cf09aa) (w 0x1b2405c886314ca 0x208a043c087001e 0x29ec1bb86e91a3a 0x21b45328bad154e))) (q (q (w 0xec450086c510c6 0x21c02284a10a82 0xec404882868173 0x4040d082a4819f) (w 0x55c0b780a50796 0x7040ea8b8706da 0x53c05184f709f2 0x3054342805100ca)) (q (w 0x29ec1e9863b06ee 0x1142d380cf154e 0x32e44c840a58276 0x13e2067c98108a6) (w 0x40605584f70566 0xaa0abccb9047d 0x24dc4bb84d70562 0xa7c374815712c2))))) (q (q (q (q (w 0x3c5538a7b0496 0x5be1d8810082af 0x4ec05280cf02ae 0x218c4528a6510ca) (w 0x16d20abc00f0d92 0x2b344c841a188be 0x2e40ab41b59302 0x102458f4087810e)) (q (w 0x26c0a040b9831a 0x2e41b4836b00ea 0x1440e08295029e 0x2de205cc065182a) (w 0x39e424c415789ae 0x35cc2168d9b128a 0x55c16b86450b2e 0xa5405c82990d82))) (q (q (w 0x53c0e0861d02aa 0x1ba460a805100ca 0x29ec31d829f06ee 0xcac0438415154e) (w 0x28444328aab1552 0x218c4528a6510d6 0x3c364886d175a 0x2440e181c082af)) (q (w 0x55c048c3b10156 0x29ec0a1831a82af 0x21941a88415154e 0x3c364886314ca) (w 0xf9c69f84fc8387 0xf1426d83c083ab 0x1c9c53882151262 0x3bc6a6856518ae)))) (q (q (q (w 0x25fc4a182d9030e 0x29944328aa906c2 0x1b2443188a513da 0x17ac57241eb8c3a) (w 0x39b437581f307ea 0x114c0778d4d18ae 0x29940f58981128a 0x1b2443188a513da)) (q (w 0x2fec18d81d5031a 0x70c1d880ab0dca 0x21c007832b02ae 0x1b945b5875a82af) (w 0x1d3c50081d30942 0x55e0ab802f0ff2 0x135c115859b13f9 0x2a9c53d86450dd2))) (q (q (w 0x1b2443188a514ca 0x1b244318a65036a 0x21c20a800f17be 0x13cc07c41b582ae) (w 0x154c6b788e50162 0x25425086130aaa 0x18ec3748e390bd6 0x25603c8aa714f6)) (q (w 0x160c12883e709f9 0x1e402b81c101be 0xd5c4f4809480af 0x2560ab8087036a) (w 0x42a058c0ab02bd 0x2c42f581690066 0x38e4375863b0382 0x3c364886314ca)))))) (q (q (q (q (q (w 0x21c2b283b100ae 0x3a72019c09502ae 0x55c019808793d2 0x2565ea8a7a8067) (w 0x18440c680a106d1 0x70412083a10746 0x45408640f98dca 0x25207cc0f90382)) (q (w 0x1b1404ac86314ca 0x55e0198060822b 0xcc0ab8bd515b9 0xb841be80ae8067) (w 0x2be6608c63122a 0x2a4a019c5650065 0x55e0ef8ccd1cf2 0x82418486d905fe))) (q (q (w 0x24dc09484dc82bf 0x1874052841502be 0x15cc377829302b6 0x2194554835118aa) (w 0x2eb443188a514ca 0xbc0198c6910da 0x260418b8944814b 0x218c4528091014a)) (q (w 0x296019802f18d2 0xc4c0afc45f031d 0xe1416c860702d3 0x254c49e8e730412) (w 0x2194555897912ce 0x1bbc4368aa31122 0x1b144318a650526 0x5320dacc550ae6)))) (q (q (q (w 0x26aa0a6c9e10516 0x1bbc1bb814d036a 0x294362886314ca 0x5a410441b58066) (w 0xb6430381870fbe 0x259c4a9893d1ce6 0x22444f688651556 0x299462d886d1546)) (q (w 0x31544bc86c510c6 0x8e20b4c0a50066 0xe9c03882610752 0x3e617780f90776) (w 0x6d407c81691355 0x63a052c565014a 0x38c4ac83d102a6 0x2da410482d90626))) (q (q (w 0x157c03385730a62 0x1c9a071c3850706 0x250c65485650d66 0x1b94147861d12b2) (w 0xcac07183b10156 0x2aac62a8ac30636 0x218c4528a65107a 0xcc6348865014a)) (q (w 0x219455480a5073e 0x2582071c03318d2 0x294071897f1cc6 0xcc63488651552) (w 0x640ef852a81c7 0x270c4ad896f04ce 0x219455580e31172 0xd440198c5518d2))))) (q (q (q (q (w 0xc143f840e3814a 0x2c2430f87df0abe 0x25645b4863f0f2e 0x218c5328865107a) (w 0x7dc1e040f98d8e 0x136c281820902a7 0x250c6b08c5709b2 0x299462a8b69116a)) (q (w 0x5a643188a513da 0x1f841d88e69061d 0x37c0b485590abe 0xddc6088d570632) (w 0xbbc05280f91586 0x1b1c4318a6501c6 0x28820b4c03318aa 0x221c31f83770552))) (q (q (w 0x29940b489a9031f 0x1b1c4328863107a 0x38c052803318aa 0x27a441e818e82d3) (w 0x5a44bf86c710ca 0x38c052803318aa 0x136426d803c81c7 0x315c39386550a06)) (q (w 0x2b0c1c1845314e2 0x2fd445289ed1172 0x256c362886314ca 0x38c4c089c3128a) (w 0xf60198c55014a 0x339c189815f063d 0x27b433186070fbe 0x24e46bb8aab14ca)))) (q (q (q (w 0x22844b18975129e 0x2f7c060886510c6 0x54a052cc5518d2 0x1c9c28184d909b6) (w 0x253c49c856518ae 0x2fd41be831f1142 0xf46738ac30fbe 0x218c45289ed14ca)) (q (w 0x38e0198c550d8e 0x3a4076877b0341 0x135c015820f0bd2 0x2d20a9c8a50356) (w 0x37c04f40e981d2 0xec437281c10c66 0x2aa4052843102a6 0x22744368bad10ca))) (q (q (w 0x235418f8313126e 0xf44ba87df0e72 0x3154363886314ca 0x38c4bc80e30066) (w 0xf40198c55019e 0xc843e18446813f 0x38c4bf8975110e 0x299472387df0abe)) (q (w 0x3154363886510c6 0x33c01e809f0066 0xce0198c55007a 0x18201ec09100c1) (w 0xee4115409f805e 0x1b6c0d885db0282 0x56c5cf854d0d4a 0x244561855f0606)))))))) (q (q (q (q (q (q (w 0x2994111810715fe 0x184017801f114a 0x2aac55488630066 0xaa052c6c710ca) (w 0xa4c26e80cf830a 0x3a071c55f14f6 0x7204fc0a5013e 0x8cc34c8ccd0836)) (q (w 0xdd413b820f00b6 0xc4c44b81630f8a 0xb6411881df07a2 0x2a1c5e488651552) (w 0x299467389ed10d6 0x8aa00ec6c710c6 0x5041f983b90ec2 0x1a940aa81b10bb6))) (q (q (w 0x1534083815b00a2 0x29653d83770abe 0x57e4a9801d12cd 0x2fd431d8645014a) (w 0x41c2b9853119ce 0x218c4528a6506a2 0x2aa400f886d175a 0x29636388651556)) (q (w 0x2aac554801f02bd 0x1c20afc6c710ca 0x1b940e783a7028e 0x57a0a3c6a50b4e) (w 0x1b1c4318a650fbe 0xd4408380a50122 0x8da052c033013e 0x2840098a7b049a)))) (q (q (q (w 0x3044132823906ee 0x6043a786a51aae 0x15cc07140139b0e 0x1b1c43188a514ca) (w 0x28404889788143 0x218c5328013014a 0x27c1a880330d8e 0x218c53280128143)) (q (w 0x27c050800f0d8a 0xc0c0a140138066 0x41c033853114f6 0x2994555801f0446) (w 0x1b1c4328aa910c6 0xf9c0c6869e813f 0x267428984f70146 0xddc1818bfb0126))) (q (q (w 0x2ac56186e5051e 0x18411181070762 0x20f4532801f013e 0x21944318aa91556) (w 0xd44019800f0d8e 0x397403040938026 0x25fa049c0330126 0x19c2b98a4f003a)) (q (w 0x1f7c00e409f801e 0x2ac147897f12da 0xd4407c809f0762 0x7c4318a65107a) (w 0x31a44328aa91556 0x2194554839f001e 0x2edc4d4409f98d2 0x1d3c72e80a183a6))))) (q (q (q (q (w 0xcc0838093013e 0x27402f40138026 0x27b427a8a950b7e 0x219443183af14ca) (w 0x260429886c909ae 0x17e2fe896f001e 0x4c02f80911355 0x17c01789aa80bf)) (q (w 0x59427b405f8026 0x1bda049c0ab0762 0x1b9430e809307b6 0x25bc4e1827f0762) (w 0x2604019800f1356 0x26aa02fc01300be 0xcc009805f1cba 0x82426b83868027))) (q (q (w 0xfcc1f7405f8abe 0x27f407b8a3706be 0x1ce426b8c2d0102 0xa4c5cf805f12ea) (w 0x22943d38bdf0abe 0x21945548aab003e 0x1b1c4318a650fbe 0xd9c4c3405f801e)) (q (w 0x2aac00f83030382 0x17c1d888651552 0x1b1c4318a651586 0x24e1118107001e) (w 0xc0c0e0836712ed 0x7c111809306fa 0xec44328aa91556 0x218c5328ac300be)))) (q (q (q (w 0x17e083800f0d8e 0x25d44a7801d12c5 0x41c3ef805f0182 0x218c53280130066) (w 0x21945548aab003e 0x262200ec00f0d8e 0x2043b68785015e 0x1f7c6738187063e)) (q (w 0x218c4f68a650f36 0x25411186c710ca 0x3c3638bdf003a 0x740098e030026) (w 0x299474e801d12f2 0x4c00786c710c6 0x1142fa84a0803b 0xcc4565861880bf))) (q (q (w 0x71c08d8d5701c2 0x391403c804500be 0x29940d6408199ee 0xd404086c510c6) (w 0x25e4009801d0066 0xcc00e80350102 0x740098086803b 0x26044748990803b)) (q (w 0x502009c013003a 0x70427e804507ce 0x209c0a78a01054e 0xbd44348389182a) (w 0xae461886e4803b 0x208c1d68b331402 0x32a2019c389045a 0x52c03387e5034e)))))) (q (q (q (w 0x2ea42ca85ab0b52 0x1b1c4318a6510d2 0x57422d403581f2 0xd459980631442) (w 0xbd41b4824f051a 0x219441e80130712 0x1b1c43188a514ca 0x1b1c4358bc90066)) (q (w 0x21a468f801d165a 0x309401940358026 0x2cb400e803500d2 0xce00988691a3e) (w 0xe0410386271261 0x29a4562842d080e 0x21945548d330b2e 0x299446a886b1422))) (q (q (w 0x137201ac6c710c6 0x35c6ba829302ee 0xc745ff833f0aca 0x15ac26e406386ee) (w 0x2b145cf829b010f 0x1f7c18e8063131a 0x1afc2d3809880c7 0x18ec298816e8127)) (w 0x35c6ba808d0126 0xc345ff833f0276 0x12b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,63477573954797794876147730803023527989),(2,1463706165060976644),(3,17114726520),(4,1144046262183510124),(5,210015244574799),(6,13825851550),(7,12215287865),(8,70126220951341173143257271),(9,1144046258962292857),(10,878288799226093659),(11,4827795385800098565462872194080859),(12,16107044915),(13,990907380299677786),(14,1058463022971281556),(15,1603450804214628357),(16,8855473099851636351067),(17,71939757254703061325463642),(18,17114234932),(19,22951977030),(20,188023401308233),(21,22951976982),(22,72544109470549429364244616),(23,129206911983797),(24,1787965339641208836),(25,5152326314928581057708628665901169),(26,172883549261440304986425634775349023965188),(27,121508183031965),(28,110513066680473),(29,18777576772945729440300421612996968452),(30,129205167005786),(31,1477255999693332548),(33,111234309995293603218694183),(34,129208053047496),(36,11275534473),(37,13423018121),(38,36270652577782188994740247),(39,65289410724098853989245081),(40,8781708646508509249723),(41,8523386671077876244535),(42,131957100544109),(43,8670960623672989491369),(44,267919558412358777496303571088368462680789690005774340),(46,56830784611917385019830206285473873924),(47,8670929091327430041753),(48,14228611241),(49,520010943380986670573662254496662239567930),(50,8781713157804718014651),(51,115461049660141341753696308),(52,810740302104961081),(54,1040448625669513336),(56,13691617436),(57,16175161464),(58,1058457525413044379),(59,562188844042367256301407846619707777630261),(60,129207851720885),(61,69826371084310),(62,959373385405898901),(63,945897415875417029619294396456),(64,72544220105969077979619481),(65,8560293671678881636505),(66,1153061708111872231),(67,38386900005453890555658286),(68,1040444775902650537),(69,8154420217126823993406),(72,129206911983706),(73,589330491614976902517828731049),(74,319903810684684164115939354823096657715256),(75,14094393464882962882651),(77,8523355144236721316035),(80,1053958872111194225),(83,13020446739),(84,972894630990676130),(85,14295916634),(86,8744328710218309885999),(88,8671010163268890681434),(89,17114734827),(90,126033542186047456325828627),(91,7646782893920759938881676846252086),(92,589330491615098509604110688425),(93,9371765728147974070329),(94,131407411994782),(95,83021651468350),(96,139650057699387),(97,1058467972317290586),(100,131957033582760),(101,1243008891927830546),(102,16107159672),(103,188022595772447),(104,8560248627435062763673),(105,72543408390673691807973470),(106,12987967045852671287362),(107,13020618931),(108,100617461932185),(110,1080992566852182136),(112,130303403532450),(116,126033542186047456527155219),(117,6247252051825009350696905579200516),(118,2877989338365145849879),(120,729670011254399125),(123,12765570287405265018909),(125,140202028212377),(126,107602515472476609176567916),(127,100616455348376),(128,8117540287063126392922),(129,17114579127),(130,15704457325),(132,72544109439017634902868104),(133,1058472919515340958),(134,14161297498),(135,513188017173947102067857134292260050337833),(136,117111478722713),(137,58492968631378260595836454995511967768),(138,76774611802785800216584283),(139,927842140700410008),(140,8560099991054032584840),(141,131957033337000),(142,1153054010053460120),(143,15436021862),(144,10201530392),(146,12080578612),(147,1040455772226904233),(148,188022595510297),(150,17114652894),(152,1736824),(153,9445881515601370595511),(154,1974392),(155,1080929888448004169),(156,1080990368634232943),(157,14564262040),(158,918834941445611673),(159,581898317132601241073836318810),(162,102814874558554),(163,1058472918575710298),(164,102815008776282),(165,873801142919979098),(166,954867587158024344),(167,14295916706),(168,14094456452597328699483),(169,37729393638212834090376833912012145846161437302788),(171,881519705397293443300974829609),(172,56992942456892749233860999927057031172),(173,115461123694862900063625310),(181,571989592027619350),(182,1153054011463000245),(183,972894630923681882),(188,13422755912),(190,1144006672785023029),(191,66527634800690),(193,544985586449440793),(197,8634067137175643177050),(199,115465772058179096544157803),(200,16107110512),(202,544994384891281458),(203,567654465598137117322851414060667475886133),(205,38387563989156953713926185),(206,1148544913539260585),(207,215510655131694),(208,14500744182781242916868),(210,102266796179507),(212,229252805451826),(215,9371999948869406277685),(217,264946674236677399775751061508),(219,12214796342),(220,8117513259417108389978),(221,628946084214071732561583095975),(223,1072088416587109031195374403619),(224,15772385436),(226,7748752045183605428368721859649592),(228,100616656674968),(229,15704457322),(230,1035952721147265174),(232,14564360344),(235,140754602614942),(237,196819964190787),(238,1247533382947192836),(241,586853402463165713631264964789),(242,8707921645471974891683),(246,94569275629730),(247,983045),(248,255039224581425708654999519236),(250,11275272232),(252,1612349146650714147),(253,17046683768),(254,1612358492499599401),(255,8744747599967760351380),(256,2605513331639129827871954316788882860736323822931950190596),(258,69825901027375),(259,23576045938032805247467550),(260,14463967798672516431927),(261,8671010159969147633827),(262,631421964255730988364684902563),(263,1747458785141817348),(264,1144016572014461048),(266,1765480880501809182),(267,1080992567657357415),(269,66527634874418),(270,492788352830468668895249913766291731464222),(272,111234162457371459023642664),(274,1693493110083321982),(275,17114685627),(276,1932184985214369865),(277,945889557857539994384740188226),(278,127006143865001),(279,1058472920119435445),(282,8633895980595573243964),(283,1062978719843999914),(285,3984960624771434192937),(286,118790096345335697382801426),(287,12618410699517015310391),(289,140203169325243),(290,1603340847548899373),(291,12483231802),(292,18482006821439823091943128905249822036613858530083788885868548),(293,76774168788156119840841784),(297,15839101018),(299,1144016572014116915),(300,115457101755131004111257624),(301,113945723119710774451888184),(302,837768498012119080),(303,61146779990770794978104158224533127172),(309,15704457315),(310,108208232882491324453748774),(311,76775423459525043369746523),(313,1153050160018153650),(314,38386863026392951834222614),(316,1657386792661942317),(318,983135),(321,17114734779),(324,540477040630169622),(325,116558635663509),(326,63477574011760265942627443715291406516),(329,210015244501039),(334,11437481256048577101871),(336,2089180),(341,5192891141390398637032866229452949),(342,1071986469458518211),(343,837739357732855863),(346,8781690633209511567529),(347,1153053457546281120),(349,193520355352608),(350,1769956437951479812),(351,17181843546),(353,1369121227842879528),(354,71032915257503700668047450),(355,572019282331426889),(356,71939757092565227463319718),(357,140203907670206),(358,579401881477822929842563637298),(360,1585317101982425113),(362,1080966727188414624),(366,131956227801200),(369,1783467236833591300),(370,72544183289001987889938474),(371,140752455188639),(372,124830446366310417776132149),(373,8634112120936322236466),(376,8670960607178838458458),(377,264946674236686412472698241028),(379,594281948839394467197017980981),(380,1040442027123564713),(381,856682920299884805994901094404),(382,2089050),(386,544997684701659209),(390,1058472919515455657),(391,999920077649821786),(392,1080995317913796831),(393,213860246470686),(394,8486340042404406485094),(395,188022595706905),(397,628946084140037001655343317044),(399,215509513912350),(400,126042692117933022031593550),(401,594281947659014520611036422199),(402,6912671749),(404,69825095778326),(405,12215287813),(406,8670969629221030412378),(407,15385498839881343524946),(411,1751936541212688388),(413,51510140695130279204557252237961084958),(414,127008828465333),(415,1040435979809530006),(416,68626567876270974788501604472506425426),(417,69822218401816664664637589),(419,628929761648980646521501081656),(420,76775645018595818478182453),(421,92367097372725),(428,837768496938434617),(429,225330175238654026754770034692),(433,1053958869158084658),(434,12618716960786700001305),(435,959377232891191449),(439,1540300897656430611),(447,4807309921988894620935942253690910),(453,130306960695448),(461,7647097363938854881599257662079029),(462,7464694291124384699911276423692335),(463,13135135739354788823153),(464,129206240960602),(466,1080992561953177711),(467,14832738394),(469,12080373812),(472,14832803930),(473,1153051809486839968),(480,1769950939722170372),(483,113813078171738),(486,999920077649428570),(488,544964695325745172),(491,14966964382),(492,995412079572910171),(495,2089165),(497,1459208065542299714),(498,14228111443),(503,544997683627630624),(505,2877899259225504448536),(511,6936836638121008343319250812944388),(513,8781690619463602692265),(519,140203773485214),(520,572019280586596425),(521,64079746962663132638675095),(524,188025011920918),(529,8486430116046624325785),(531,4685981961959366066224),(533,1720444884228038747),(538,76775645036595923336593464),(541,4464593996081776746537),(546,13355929156956256428111),(547,1765480878152605755),(553,16107044959),(559,216060678782980),(560,3984938117768413618217),(566,1787979085415464964),(567,38387564218842734068572185),(569,106664775925911),(572,140753394966718),(573,213861655527428),(575,3615971711097099444249),(579,1765453939111059511),(582,69823686492182),(585,4685981960860928368719),(590,22971398560786952654913540),(591,13825990839),(592,127008358441129),(593,213860581916676),(594,117110270763161),(599,23576045938027306682605586),(607,1585318751988457545),(611,7890704180503586591124112047063065),(617,12618473766404473028633),(622,2877975834164675854366),(627,127008827957397),(629,544997684499906596),(630,544994384287301682),(631,1720563082667376671),(637,22971214034791723016847364),(643,131956831289443),(661,6247252061194184452710281683173380),(664,572023680512254008),(676,1612358492500017231),(696,12550856870),(698,231453305004057),(722,1878059874593038386),(728,1914091971288031279),(732,453139856041862882764267921428),(734,23891640325),(737,1062978718233084067),(738,572019281995980838),(739,100617059377312),(745,8523323608042938187929),(764,544997684567212080),(779,9371819787288971477118),(786,195720250826797),(794,16175177884),(804,102266595188891),(809,1612347497383387183),(817,93696436745360302324047897),(829,1974507),(835,23019331640),(848,14094393464882962882622),(850,15906726044),(851,1040432131183288470),(876,3219781),(915,1540282755110592537),(916,572015983461122086),(920,227055728476210),(923,873797844385079445),(924,210015244214303),(927,129206710624419),(934,231453774987314),(944,1585329197550215200),(959,12618608890893283606610),(964,190221686366234),(971,1630372891680661578),(973,3416379),(979,3416411),(988,3449143),(991,229254751731762),(992,1585329197550215197),(993,3219787),(995,3219773),(1004,12550840357),(1007,210015244656719),(1014,3481929),(1016,405366852450582597),(1041,104465215856800),(1043,1058450378587521197),(1050,1974448),(1051,11363446580124630523949),(1053,3383659),(1054,3416427),(1069,1974485),(1075,7969898756287098986646),(1076,12550856858),(1093,1802349),(1095,188021991727135),(1097,99517145047188),(1106,3383639),(1111,1153038616017846344),(1130,1720444884227678255),(1142,129206912049330),(1150,1720444882952609847),(1154,4685954936513512489010),(1160,12282405028),(1176,195720317820963),(1190,55012323443469328975314997),(1258,544989436484976690),(1270,3383607),(1278,66527030820914),(1280,14832804012),(1282,129208120131762),(1288,3481959),(1291,1974492),(1295,1080992567657488495),(1302,2089196),(1306,1720507014756221055),(1312,13209409044480025837647),(1318,572019282264440900),(1319,1603343596931948585),(1325,3449175),(1330,3383679),(1333,32644797429120939409686569),(1337,1067481768373346498),(1344,1153061708514517182),(1349,4685981960860928294960),(1350,12550856854),(1360,38387453335714659312222246),(1363,210015244632155),(1364,3416421),(1365,3416373),(1366,1080992568865448057),(1367,1720568580225490976),(1373,1040432131384615062),(1374,571996610096484253262846828606),(1377,25636626494),(1379,12148072611),(1381,13624737991),(1382,210015244214327),(1383,193520221249568),(1385,196819964190790),(1386,1612358493171146822),(1389,100617462063273),(1390,69827109306430),(1392,572019282264105001),(1396,23892639749),(1419,206716306628633),(1427,11363460092572981239833),(1430,10805797016),(1433,1080992568865448047),(1437,1657386792662171721),(1440,210015244656747),(1443,210563725279268),(1447,93701122785877303921459262),(1448,195720318378020),(1449,544994935116857380),(1453,66527702040612),(1456,140754602025055),(1460,1720444884228071518),(1461,15705358435),(1465,3449191),(1470,1585329197550370889),(1473,544997683627786313),(1481,1603340847884443689),(1487,572023680713678942),(1488,3449189),(1492,124258908332215),(1494,3514721),(1495,17114652847),(1499,66528037658660),(1508,3481969),(1509,572019282264440905),(1513,4685981958111276785714),(1519,102266796671027),(1521,140203907727543),(1523,100617260621977),(1526,71939757146614470708412578),(1532,11363464596172608577555),(1533,131957302050973),(1535,1040435979809603753),(1541,196819964190758),(1546,129205368479907),(1547,69827109437531),(1551,1044931881915711525),(1552,69827109462119),(1556,1071984270166999111),(1558,188025011920966),(1567,66527702081572),(1575,8670987650768714547362),(1578,819747501359702073),(1579,1540282754305286169),(1580,117110136520861),(1591,229253677752355),(1598,15436775523),(1599,1878127502678442034),(1600,30830375736082308503060484),(1601,873798943896707223),(1608,1974508),(1613,1878054926186668085),(1620,544994935116832809),(1637,1040435979809628329),(1653,8855473082259450224692),(1659,117110136520857),(1660,188022796804115),(1662,188022796754963),(1670,11437260579116744515609),(1672,1153061708111863998),(1679,98966449619093),(1680,210015244001311),(1681,2089069),(1688,544989437088956466),(1695,878300893853974677),(1696,100617059377302),(1702,11437233557519181594646),(1705,104465886945443),(1707,11476992165),(1718,1153061708111470767),(1722,107212988154007),(1727,900829338626359447),(1731,99517077889177),(1741,107605761603952953134563373),(1751,918833841732681881),(1752,140754603065503),(1754,954819199988318248),(1755,1080961229026295973),(1760,1076489519061254295),(1763,855784545655709849),(1765,8117526774614708134039),(1767,1017930627868541111),(1770,4462657538735940263678972145344562),(1776,12282405012),(1777,12215083159),(1778,66527634685988),(1780,69827109462123),(1790,69826572509257),(1793,1144030866068373672),(1795,113263121064133),(1797,837768498012176421),(1800,1144016572014461054),(1805,8707921672961711890605),(1812,69827109437496),(1823,106663500767381),(1826,117110136406169),(1829,8633913994994082898026),(1830,8855274923878597517424),(1833,579412160077754590009360261178),(1835,1040435979809603759),(1836,1585317651738501149),(1837,15705210979),(1838,117110539198617),(1842,1040455773703495846),(1846,14094393464882962882654),(1847,17114685653),(1849,116560313516069),(1851,13135135721761327120452),(1852,193520355352645),(1855,14094393464880949616712),(1859,2974053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2170242 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x157c32281531281 0x1f7c39c8313182e 0x13f204cca6511aa 0xec41f383a10372) (w 0x33e4074409d8156 0x16d40d086b3018e 0x6a406a409f9552 0xb6c593820f013e)) (q (w 0x2aac00f86e919d6 0x229471486d91552 0x111c432886d175a 0x23543ef87390626) (w 0x7e363886314ca 0x18c00f8c211281 0x218c532886b1422 0x25402284150d8e))) (q (q (w 0x2b0c1bb80330026 0x7e363886314ca 0xfbc05582c5130d 0xa4c26e8d210252) (w 0x2b0c009831d0aca 0x21c5cf40638fbe 0x24e4031831503fa 0x1f7c00f80c1129e)) (q (w 0x284453288a51586 0xc74363886b10c6 0x5ba00fc0330026 0x234049863b182e) (w 0x2b0c1bb833f1aea 0x218c5028dcf14ca 0x3fc362813b029e 0x4c10985a7061a)))) (q (q (q (w 0x25ac1d58b9e810f 0x1a404380958692 0x65a00fc033003e 0x7140c584f707b6) (w 0xbe418d8e7f0276 0x21940098bff0d7e 0xddc4368bad114a 0x1b1c4318a651586)) (q (w 0x299451a8033003e 0x27e00f86c710c6 0x100c2a08e0709ed 0x1314341807f0b16) (w 0x39fc09d808f011a 0xcfc06b82f91aea 0x2eb4561837717fe 0x218c4368bc914ca))) (q (q (w 0x724362814f10d6 0x2540098223003e 0x382c275408f813e 0x23c0348e4b0182) (w 0x21a00fc033003e 0x72019c013045a 0x2fb2034c8691a3e 0x2ffc19f8acb1afe)) (q (w 0x1bbc31d83770bbe 0x169c11682130dd6 0x21e2b281c9061a 0x259c4d38b270069) (w 0x2aac18e8989127a 0x2aa40438ae90446 0x218c532806110ca 0xd6009801f0d8a))))) (q (q (q (q (w 0x18649e834d12cd 0x8a01ac01f006a 0xa4c31d84dd0252 0x229418e86eb0dde) (w 0x218c53287df0b4e 0x51a011c38905ea 0x8c49e4087828a 0x8e43480870abe)) (q (w 0x16b430984b10185 0x43400686a500e2 0x21e0a481450296 0x8c13180750042) (w 0xbd460a882706d2 0x304701838910d2 0x7c3628013006a 0x287c29883208043))) (q (q (w 0x19c19040239352 0x8c432403592da 0x1f7c46a831f0f86 0x1b144318a650e72) (w 0x16fc6da80610047 0x9a2030c223063a 0xda42e388231aa6 0xe2443482f5165a)) (q (w 0x19c011898880cf 0x8e00f80210026 0xd4190834d1285 0x8c1ac84470f86) (w 0x25c03387df0d42 0x2994432801300c2 0x7c01086c510c6 0x8c1cf8e028047)))) (q (q (q (w 0x1b144328aa90042 0x1d4043401f803e 0x3054413836904c6 0x861c4886905ea) (w 0x431d83f50805 0x626b8aa7185a 0x192409f8c4f07ad 0x1cfc1d082f1061e)) (q (w 0xec40558dcf140a 0x326a000c5a70002 0x229406740238a02 0x192c56e886309ba) (w 0x305c2af86c50c9a 0xd618e83510042 0x1acc35b80eb16a5 0x13bc1a58e0b0576))) (q (q (w 0x263426e80011a42 0x258c2b28b9f0526 0x2194555831d1142 0x1f7c4368bad114a) (w 0x29945618013006a 0x372a000c6c510c6 0x100c16483cb1402 0x35c6e38dc10126)) (q (w 0x2ffc109833f0d7e 0x8ac00184ae80c3 0x305c2af86450056 0x1b1443188a514ca) (w 0x19e1d881c08007 0x11420a83670006 0x30446a873900c2 0x1f7c56183770002)))))) (q (q (q (q (q (w 0xc74362886314ca 0x4c00f8035020e 0x4c01a89888003 0x1f0412c40038002) (w 0x2eb44cb85650ec2 0x1b14431886d14ca 0x2b5201ac107061a 0x269c63e86eb0046)) (q (w 0x21ac50888650272 0x1b144b3886314ca 0x400180c1006a 0x263a000c01f0026) (w 0x2ab2001c22d1bd2 0x400980030002 0x540868ba88007 0x6c410c8c830b52))) (q (q (w 0xb54546857117ce 0x394c556886905ea 0x400f80130006 0x2e0c0b082588007) (w 0x39fc262807f07de 0x88c1bb8bff05f2 0x218c532886b1792 0x218c5328ac30d8a)) (q (w 0x30455681070d8a 0x400f80130006 0x2aec1c980f08003 0xbc0a640039996) (w 0x187412940158712 0x26343228c17187e 0x2b6c0f38003002a 0x5648881d31bc2)))) (q (q (q (w 0x262200fc38906d1 0x355c00f893900c6 0x4c00082ed1222 0x1b941d889888047) (w 0x30fc322861d182e 0x29944528023131a 0x355c00f86c510c6 0x24440e982ed002a)) (q (w 0x1f200ac0130002 0x269a011c045013a 0xa2c1968559173e 0xc7c04c810d0046) (w 0x2ba446a87390fbe 0x21b45548a65175a 0xc362886510c6 0x37844888adb03ce))) (q (q (w 0x541a880130002 0x8dc10580e08047 0x36da01ac5a71aae 0xd424f81171cae) (w 0x37c033406385da 0x7340dd833880eb 0x355c17680e10826 0x1f456380fe80fb)) (q (w 0xc7c1bb809900ea 0x235439c87df1586 0x2aa45328bad15d2 0x1b14432886310da) (w 0x378400a802300c6 0x5600980011222 0xab4532863b154d 0x1b141d3873710c6))))) (q (q (q (q (w 0x24446f0813d03ce 0x4c06c81c10d4a 0xd424f85d28047 0x18641ec83a0806b) (w 0x1cdc0f685ad00de 0x11dc6d7406f9aae 0x355c03781e90b86 0x129435281c10046)) (q (w 0x24446f082ed01b2 0x28040e040238026 0x4011801480df 0x139c55e8e3e802b) (w 0x2aec044821306ee 0x2edc4c740239996 0x2edc61089ba80fb 0x74c6f0802300ff))) (q (q (w 0x448881e7002a 0xf1c04d40238026 0x104c239810d022e 0xcd40a98db70432) (w 0x111c1898e570666 0x1f7c149873906ee 0x29945d68add1cfe 0x21b42b285b91552)) (q (w 0x250c4ac886510c6 0x3145db86c5116a 0x355c00f807d1bc2 0x74c00a82ed0046) (w 0x1fc00980011222 0x4c000891103a6 0x284488401f802a 0x4c00f84a5002a)))) (q (q (q (w 0xcc4d540018002 0x187411e40158002 0x26443728b27088e 0x136c26b80210762) (w 0x218c53280131586 0x2aac554834d1b36 0x28442cb854910ca 0x44de8b1710d6)) (q (w 0x26f42cb89fd1356 0x644a2896f002a 0x6f410340158002 0x2c14d8189043a) (w 0x9b404b86a11cda 0x219441e8b33137a 0x218c532886b1422 0xbe409d400b9386))) (q (q (w 0xec41bb818b17fe 0x114c4d586ef09ae 0x1664398800b045a 0x88c00c80151386) (w 0x218c5328013063a 0x44a2896f162e 0x7600e89aa802b 0x13f42a087890761)) (q (w 0x37941ed89ab051a 0x4bc68f801d1386 0x256c72681df10d2 0x1e9c53288a5002a) (w 0x25bc58b886510c6 0x5600089450026 0x30fc30e82dd0dc9 0x74c6f08003137a))))))) (q (q (q (q (q (q (w 0x24440f38adb0002 0x1b12001c013002a 0x1d44d5400b8016 0x26f42cb89fd09ae) (w 0xc00c8de100c6 0x400980151222 0x39b419e86c0803b 0x13b426a84531356)) (q (w 0x218c532801d1386 0xc4ad86c5069e 0x251400a82ed0032 0x26aa001c0010026) (w 0x19a00ac30d01a6 0x26ac26b804506ce 0x544de859713fa 0x4c001801908a6))) (q (q (w 0x17ac06840158002 0x2c22989ab01a6 0xc18e8223002a 0x2d6a005c0010026) (w 0x137407584ef0d66 0xa4c37782bb155e 0x2aac53288a5175a 0x68c432886310da)) (q (w 0x77c16a86c708a6 0x256c72680c10696 0x22e418e896f0016 0x2e00080130032) (w 0xc00584a51355 0x1272000c0130002 0xc142fc829d106e 0xd92001c4c505b2)))) (q (q (q (w 0x25241128863114a 0x4ec080400b8002 0x561d8803d0027 0x31c5fc83550169) (w 0x24c200ccaab09b6 0x2aa42df83ff1116 0x7643188a510ca 0x270400484c7041d)) (q (w 0xde41938019003a 0xec45a780ef06f6 0x27b44c282d91182 0x2c9c1118863114a) (w 0x2524005803d132a 0x8944328aab001e 0x26bc00089731396 0x2444d740198002))) (q (q (w 0x400580191c22 0xcec13c84fa8017 0xa43e08761097e 0x23044d1824b098a) (w 0x6626b888f0ab6 0x68c2c685410381 0xd9c28980470256 0x156c01580e50032)) (q (w 0x261416c800f1396 0x22944f6886b1792 0x8944368bad10c6 0x41c2fe800112e6) (w 0x77200cc001135e 0x27f463780cb0b36 0x23042ad84d719fa 0x58c0838863114a))))) (q (q (q (q (w 0x219455581df060e 0x257c1e8800f044a 0x25cc4c282d90032 0xfc09140198002) (w 0x5d40018de307c2 0x18740aa81b101b6 0x268c26286e50382 0x761d889851182)) (q (w 0x7400fc3670381 0x2441d88e110446 0x1fb44328aab001e 0x89443189ed10d6) (w 0x6400089cb12e6 0x96c19d86908033 0x218c4f6886b1792 0x2c00c89ae803b))) (q (q (w 0x13141f1400b8002 0xcdc17187d705a2 0x8840bf84df08da 0x12a453940198b4a) (w 0x347c69f83cd0036 0xec437284fd17f6 0xb6446081af0032 0x2eb44358bc9130a)) (q (w 0xf6c3128a4f10da 0x2d440ec800f086a 0x8944328aa90c3e 0x25cc00589c71396) (w 0x44d780011292 0x8e16c821a8037 0xf8400181671cb1 0x375428989a3098a)))) (q (q (q (w 0x230401183b109ee 0x293c30f8aab05b2 0x271c0d783db1552 0x2c21a801b135e) (w 0x218c43689ed175a 0x2614007822510ca 0xe00089cb12e6 0x100c19f83930179)) (q (w 0x100402c400b8d4e 0x27042cb8d9b1482 0xac1fa80e50016 0x88426b8129004e) (w 0x2aa41a688c10446 0x28445e488651556 0x2eb443188a510d6 0x25cc4a48b1710da))) (q (q (w 0x4e1d880128037 0xb14014c88b0011 0x6c1d880ab0026 0x272c0348e1104ae) (w 0xd0a00dc0010006 0xec437284fd17f6 0x7641cd86b70032 0x2edc1ed800912be)) (q (w 0x6bc30f8a4f0c4a 0x230400d89c7086a 0x2aa41a680031396 0x2eb44358bc910ca) (w 0x25cc4a48b1710da 0x6600089af0002 0x219c2a081a3159d 0x1141b385130382)))))) (q (q (q (q (q (w 0x2a34708401b8016 0xac1fa80e50036 0x218c4528003004e 0x64362886d175a) (w 0x2f4049401b8002 0x18450283930722 0x9c00f8044804f 0xec405580211c22)) (q (w 0x6400180010036 0x3442f580088037 0xb0c251879c803f 0x190c0ec81e10736) (w 0xc145db80090bf2 0x7c4d186c5098a 0x166430f8ca912be 0x25cc460801b138e))) (q (q (w 0x6400180011396 0x60a001c001135e 0x9ba00cc9490176 0x40888e5d0102) (w 0x44c280190006 0x6e00089af0033 0x26bc1d884a10051 0x6e00080030036)) (q (w 0x7e0208c290841 0x391467b81c701c1 0xc1431d801e8043 0x268c08d81e3098a) (w 0x1874004895f1396 0x2c407e8616803f 0x7c08789c700ea 0x242df80211292)))) (q (q (q (w 0xec405586e50c3a 0x272c00183010032 0x21ac3f688651552 0x6c4af83450d8e) (w 0x44d78001130a 0xa1411b81168013 0x1a940e08a010502 0x37c5db89c700f2)) (q (w 0x24440e98de1094a 0xbb401a80628033 0x2400c89ae8037 0x600180011396) (w 0x13da001c4d31275 0x18ec0ff82b50556 0xc5be83050a82 0x28b430e87070276))) (q (q (w 0x218c452812d0ab2 0xbf4364886d175a 0x1da001c00f0002 0x156400182fd09ae) (w 0x39bc3648863025a 0xe0078001004a 0x3c364822910d9 0x22bc01189768013)) (q (w 0x9438382fd0012 0x144c04140198002 0x156400180190bd6 0x22001c001025a) (w 0x26383830516c2 0x2dac0078d3105f9 0x39bc001824317be 0x83462740038002))))) (q (q (q (q (w 0x36c42f5800d095a 0x19bc04285a7044e 0x660968baf0e0e 0x644bc82d906c5) (w 0x401286e707ca 0x2f7c63f401f8006 0x8e37383e5044e 0x15417b82170609)) (q (w 0x8c01282fd134e 0x400786c710ca 0xe001801f0047 0xbf400c81951385) (w 0xc4c082d9001e 0x275200fc001004a 0x43738e6f07ca 0xd741b981b28053))) (q (q (w 0xd6c243819f05f6 0x111426f86530782 0x169450881bf1b36 0x1e6c3d3883d0f7e) (w 0x21ac4378aa91556 0x1b2c2cb82d910ca 0x28b4121861d1322 0xa44e188b905fa)) (q (w 0xb6400f89bd0b2e 0x3c00080251302 0xe00189ab0006 0x103a00fc19d0205) (w 0xe5408186fb05ce 0x1bec00f83110e0e 0x7e0818707072a 0x32001c0010006)))) (q (q (q (w 0x169c6d880171cca 0x2ebc38382fd0cde 0xb0400e4017825a 0x32a4447816300ba) (w 0x25fc4ac823507a2 0xd2c73b817f1cf2 0x2eb443188a513da 0x219455485bd10da)) (q (w 0x1ad416c894c803b 0x260200ec4d7003a 0xd2c365801d0646 0x4b42ac80171a46) (w 0xc17e86e70b7e 0xa200bc001004a 0x89c0118bdf0a0e 0x94001834b1cde))) (q (q (w 0x80200ec0170002 0x7840ec89590012 0xbf45ad8e771952 0x21ac516861d16d6) (w 0x5c574883d0f4e 0xd2c36588651552 0xc00e8001004a 0x20ec31d86048013)) (q (w 0xd4c41286fb05e6 0xdc41bb837906f6 0x29ac11d8b9306e6 0x28b4121861d1322) (w 0x26f445c870705fa 0x256c4e189ab05b2 0x5c00e80091302 0x401280030696)))))))) (q (q (q (q (q (q (q (w 0xecc50086e08013 0x2ebc0068193145a 0x1c1c1ca86fb0962 0xd0400080090206) (w 0xe5468882fd09ae 0x1b2c43180090e0e 0x401280030696 0x5c26b82e8802f)) (q (w 0x664365886910c6 0xbf45d78d11001a 0x12c401280030696 0x40c38383950df6) (w 0x1dfa00bc0010012 0x156456983f5005a 0x269c0e880490192 0x21ac4318a11114a))) (q (q (w 0x35b41f284230d96 0x941a586e71cde 0xe5437d84b10c76 0x400481030e0e) (w 0x22001c003002e 0x438380170266 0x3ec1c540038006 0x1be2004ca2d0542)) (q (w 0x224c5fd8c4f081e 0xe3c01b81730d7a 0x11e41cb8399001a 0xc1508707145a) (w 0xbf400483d90002 0x400183df0542 0x40048002801b 0x5c403582b6802f)))) (q (q (q (w 0xf7c17e801707b2 0x3400087070542 0x31c0f0830a8003 0x2cea006c45f057a) (w 0x1ee45e48663042a 0x5e104887d10fe 0x345fc805b06e9 0x55400b87c708be)) (q (w 0xd4437281c10c3a 0x40fd819103de 0x83c00b400d85b2 0x3dc073847b08be) (w 0x1efc006824704ea 0x6440f78aab0f4e 0x40fd855f05b2 0x5c122823c801b))) (q (q (w 0x1b940e0861d02aa 0xb6400081fb0322 0x157c00686b309be 0x36554800103f6) (w 0x5e0c88bcb02f1 0x4c200ec83d0f2d 0x14400640238002 0x91c3fe863b06ee)) (q (w 0x9d4015807b0652 0x9f4092800f002a 0x7ec09080ef0046 0x3600081b702f2) (w 0x128401782af0115 0x8c00680010322 0x40fd8179036e 0x19341ce400d8032))))) (q (q (q (q (w 0x21fc02687b91792 0x56566816b10fa 0x193421382911541 0xdfc03240298706) (w 0xa2431d837702f6 0x91c026807b0652 0x10442ce859b002a 0x49416c802909ae)) (q (w 0x5e4262802300be 0x44a00ac0010322 0x1efc3fe881b0f82 0x135c2088029002a) (w 0x6440bc84c504fa 0x8c02f812505b2 0xc7a00ac001020e 0x3cc1ed8ba10342))) (q (q (w 0xb1c27e887d01ea 0x2b406d8acd02d6 0x1b940e082470c3a 0x541d880ab0122) (w 0x34011805f001e 0x7bc0c8801903f6 0x360008179036e 0x5e400681370395)) (q (w 0x91a006c00104fa 0x18ec1bb837d0172 0x91a00ac07b0652 0xec4048805302d6) (w 0x5609080ef002a 0xb3c0f2804f0215 0x424352807107ce 0x11c036851306ce)))) (q (q (q (w 0x640fd8023002a 0x342f58001036e 0x6f46a68124802b 0xec464084a100a6) (w 0x1c9c18b8c5709b6 0x16fc0f7812101de 0x307c2dd401984fa 0x42403883db059e)) (q (w 0x11c036851306ce 0x20f43cb86030032 0x21ec5d087b914b6 0x6441d28b4110fa) (w 0x8c2f58415036e 0x5408281cb04d6 0x40668001001a 0x2c2e78092801b))) (q (q (w 0x24a005c22d1a82 0x35d403d808d0c76 0x8bc08c800b01ca 0x4c0a78dcf140a) (w 0x8b4109804b0392 0x1a9a005c30d0b4e 0x1afc0558377017e 0x8c005802700c2)) (q (w 0x7c00081fb045a 0x954640400b801a 0x3943cb8603091a 0x1a9c41e80a706ee) (w 0x21ec2d585a90666 0x2d0420a812705f2 0x72c13580dd074a 0x7ec123800b020a)))))) (q (q (q (q (q (w 0x3400f8213045a 0x40f781910b7e 0x402281308017 0x91c13a8124801b) (w 0x1ec1d8809100ae 0x9f40db812101de 0xb645e980668027 0x4c01c8367024a)) (q (w 0x644322802304fa 0x2c00681b7023e 0x39bc09840138002 0x4e000801303f6) (w 0x1e8425180311209 0x2dcc16181db0f3a 0xb9443e820304e2 0x2d0439482051516))) (q (q (w 0x6dc0f7822304fa 0x4c0e5863d020a 0x40c8800b023e 0x5600080068027) (w 0x4e00080130199 0x6616d8571048d 0x49456d8c5900dd 0x7cc3df82d70032)) (q (w 0x135c21585c510f6 0x64408f80130b2e 0x6600080230016 0x16d2013c3b10dc9) (w 0x5542cb804304be 0x9c30e86a50b62 0x2e845b98bc91816 0x64375887d10fe)))) (q (q (q (w 0x19140f7822304fa 0x40c8800b023e 0x1fc400e40198046 0x2d04526849310f6) (w 0x40c8827d1bfa 0x20f45e48248803b 0xa5c13884010f4e 0x2a2c43d887f037a)) (q (w 0xb9401d8a4d0926 0x7bc0a88dfd0e52 0x47c32286e70b2e 0x15bc0e581050322) (w 0x414005811f003a 0x2e00080190396 0x4c005801f03f5 0x1c4c15f400b8002))) (q (q (w 0x2c16988348027 0x1a428980a88017 0xe2460a82f5104e 0x400582110262) (w 0x4c447680108033 0x6408d800d0b4e 0x4005821105ea 0x3457081ca801b)) (q (w 0x7ec00581f50322 0x1062006c001024a 0x33dc03a812101da 0x7e40ed85490262) (w 0x21f452d8b7303fa 0x2c0fa85650dd6 0x6c08f86450b2e 0x2c4888de10322))))) (q (q (q (q (w 0x40fd800d05da 0x665a38b408023 0x4408281cb04d6 0x7ec006891103a6) (w 0x3600a80010322 0x2c7014011826a 0x6e33d800c802b 0x14c200ec0130019)) (q (w 0xd2c36684d7016e 0x156c0608963131e 0x5f41a3401f8016 0x2c00f89c712e6) (w 0x302c52081f0803f 0x229412e82df03b6 0x218c19287bf1422 0x1b2c4d3886510d6))) (q (q (w 0x18ec1a5817716d6 0x940eb8a8109ae 0x7c1ca885b17c6 0x34389831d0016) (w 0x4600e801b0022 0x6c00882f504e5 0x472008c00d0e26 0x6e3898cf718b2)) (q (w 0x324401b848507b1 0x6c38982bf142e 0x36006801105da 0xb64739852b1951) (w 0x259c4a989791cb6 0x2194555832b0016 0x19ec4d4800f0d92 0xc006801506a2)))) (q (q (q (w 0x219472d87be8023 0xa0c0598bdf0d96 0x3400784d70022 0x216c00180130006) (w 0x4609880038006 0x9ac42d80190321 0x7ec00881050396 0x49400581f503be)) (q (w 0x21f40ad40158006 0xb64230874d0c3a 0xfcc40e87c08033 0xa2452d8159070a) (w 0x104402684190652 0x9f40f78179098a 0x140ab401b89ae 0x2e8452d8bad06de))) (q (q (w 0x55a002c87d1102 0x1ff452d8aa9103a 0x82436c845f06de 0x162cd859d000a) (w 0x280443d832f1c35 0x244372815b0a82 0x6c20a8004803b 0x166c2ce827d03de)) (q (w 0x169c00c801d0c3a 0x2f4c26b811f0336 0x644108827d0122 0x7d4007801500e6) (w 0x340db82d90016 0xc0fd8011024a 0x1442d8006800b 0x5b2001c0030022))))))) (q (q (q (q (w 0x26ba002c67b0e26 0x40028013022a 0x8fa003c00d0006 0x10ec166400f8d0e) (w 0xb8417582cb06ee 0x361c62a8979001e 0x1b9c1f28a2d0c6a 0x4c33d8005000e)) (q (w 0x2c00680030002 0x24cc2cc847e801f 0x25e40078959129e 0x28b431a83e51b0e) (w 0x19ec00280070dce 0x3400580010026 0x3a1c0c740058006 0x4c2003cb470b6e))) (q (q (w 0x216c0004005800a 0x216c002400f800a 0x21f42ba81208023 0x64400b8b690222) (w 0xc0fd855f0022 0x72c00681b7000a 0x1f64003400f801e 0x7d42378246800f)) (q (w 0x48400381cb0016 0x72c13581fb0042 0x64437281b7020a 0x3c00983b10002) (w 0x14004800d0016 0x69468640078006 0x1ee4005837d03ea 0x340db88fd10fa)))) (q (w 0x40fd802f048e 0x14004800710b6 0x44404040098006 0x9f4004400b90b6) (w 0x216c000800b0242 0x340018005000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h64 h92 h94 h96 h107 h112 h114 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2170242 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,Z911,(R u43 Z1760 43),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3885,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),(R u70 Z1949 70),Z2855⟩,⟨⟨(R Z524 u107 107),Z3980,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1269,(R u43 Z2181 43),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4073,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,(R (R Z2430 u107 107) u112 112),Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3762,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z950,(R (R Z1824 u44 44) u52 52),Z2757⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1132,(R u71 Z1991 71),Z2896⟩,⟨⟨Z571,Z4004,Z571,Z571⟩,Z1330,Z2276,Z3323⟩,⟨⟨Z735,Z4110,Z735,Z735⟩,Z1579,(R u57 Z2502 57),Z3547⟩⟩,⟨⟨⟨Z161,Z3806,Z161,Z161⟩,Z990,Z1869,Z2809⟩,⟨⟨(R u65 Z411 65),Z3937,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,Z2023,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z612,Z4026,Z612,Z612⟩,Z1379,Z2329,Z3378⟩,⟨⟨Z814,Z4157,Z814,Z814⟩,(R u1 Z1650 1),Z2606,Z3593⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1039,(R u6 Z1912 6),Z2833⟩,⟨⟨Z468,Z3956,Z468,Z468⟩,(R u57 Z1229 57),(R u121 Z2096 121),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u6 Z648 6),Z4048,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1454 u61 61),(R u48 Z2386 48),Z3433⟩,⟨(R u50 Z863 50),(R u50 Z1705 50),Z2678,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1775,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3899,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),Z1958,Z2859⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,(R Z1292 u58 58),(R (R u43 Z2192 43) u44 44),Z3295⟩,⟨⟨(R u7 Z706 7),(R Z4079 u42 42),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1561 96),(R u48 Z2444 48),Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z956,Z1837,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z370 1),(R Z3917 u42 42),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2907⟩,⟨⟨(R Z577 u92 92),Z4008,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1347 u59 59),(R Z2301 u61 61),Z3333⟩,⟨⟨(R u48 Z752 48),(R Z4118 u42 42),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1623 96),(R u121 Z2528 121),Z3563⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,(R Z1001 u92 92),Z1881,Z2813⟩,⟨⟨Z433,Z3941,Z433,Z433⟩,Z1190,Z2038,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z622,Z4031,Z622,Z622⟩,Z1389,Z2360,Z3385⟩,⟨⟨(R u65 Z830 65),Z4162,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1659 1),(R (R Z2619 u52 52) u59 59),Z3601⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3861,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1053 u69 69),(R u6 Z1920 6),Z2839⟩,⟨⟨(R u43 Z478 43),Z3962,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1235 57),(R u121 Z2109 121),Z3231⟩,⟨⟨(R u70 Z661 70),Z4054,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u94 94) u125 125),(R u48 Z2390 48),Z3439⟩,⟨Z876,Z1730,Z2682,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,Z931,(R Z1796 u107 107),Z2736⟩,⟨⟨(R u71 Z313 71),Z3903,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3988,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1303,Z2263,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u71 Z720 71),Z4086,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1565 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z975 u52 52),Z1848,(R u126 Z2787 126)⟩,⟨⟨(R u1 Z383 1),Z3927,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2911⟩,⟨⟨Z590,Z4014,Z590,Z590⟩,Z1365,Z2307,Z3341⟩,⟨⟨(R u96 Z777 96),Z4134,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 (R (R Z1636 u92 92) u94 94) 96),(R Z2537 u114 114),Z3569⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3829,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,Z1889,Z2818⟩,⟨⟨Z451,Z3945,Z451,Z451⟩,(R u96 Z1204 96),(R Z2061 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z631 u69 69),Z4036,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R u126 Z2365 126),Z3403⟩,⟨Z840,(R u65 Z1676 65),Z2627,Z3611⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1060 6),(R u6 Z1925 6),Z2844⟩,⟨⟨(R u43 Z487 43),Z3970,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u121 Z1251 121),Z2152,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4060,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R u43 Z2395 43),Z3469⟩,⟨(R Z896 u114 114),(R Z1744 u114 114),Z2692,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z939,Z1803,(R Z2751 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3907,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R u7 Z1976 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z560,(R Z3994 u42 42),Z560,Z560⟩,(R (R Z1320 u94 94) u122 122),(R (R Z2270 u107 107) u112 112),Z3318⟩,⟨⟨(R u71 Z727 71),Z4104,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1570 96),(R u57 (R u50 Z2493 50) 57),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3791,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z981,Z1852,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z399 65),Z3931,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u48 Z2016 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z602 u5 5),Z4018,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1373 u92 92) u123 123),(R Z2325 u125 125),Z3372⟩,⟨⟨(R u1 Z798 1),Z4139,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1640,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3835,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1032,(R Z1900 u69 69),Z2823⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,(R u57 Z1220 57),(R u57 (R u43 Z2078 43) 57),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u6 Z641 6),Z4043,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,Z2382,Z3417⟩,⟨(R u50 Z854 50),Z1687,(R Z2642 u123 123),Z3633⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3881,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),(R u70 Z1941 70),Z2849⟩,⟨⟨Z501,Z3974,Z501,Z501⟩,(R u121 Z1258 121),(R Z2166 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z691 7),(R Z4066 u42 42),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1545,(R u43 Z2401 43),Z3473⟩,⟨Z902,(R u43 Z1751 43),(R Z2696 u114 114),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,Z913,(R u43 Z1763 43),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1093 70),(R u70 Z1950 70),Z2856⟩,⟨⟨(R Z525 u107 107),Z3981,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1271,(R u43 Z2185 43),(R u126 Z3291 126)⟩,⟨⟨(R u7 Z701 7),Z4074,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1552,(R (R Z2431 u107 107) u112 112),Z3500⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3763,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z951,(R (R Z1825 u44 44) u52 52),(R u50 Z2759 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3912,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2898⟩,⟨⟨(R Z574 u92 92),Z4005,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1344 u59 59),(R Z2297 u61 61),Z3327⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,Z1586,(R u57 Z2503 57),Z3550⟩⟩,⟨⟨⟨Z163,Z3813,Z163,Z163⟩,Z993,(R Z1874 u5 5),Z2810⟩,⟨⟨(R u65 Z412 65),Z3938,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1184 u32 32),(R u48 Z2025 48),Z3052⟩,⟨⟨Z613,Z4027,Z613,Z613⟩,Z1383,(R u48 Z2331 48),Z3380⟩,⟨⟨(R u65 Z821 65),Z4158,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1653 1),(R (R Z2615 u52 52) u59 59),Z3596⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,(R u6 Z1914 6),Z2834⟩,⟨⟨Z469,(R Z3957 u42 42),Z469,Z469⟩,(R u57 Z1231 57),(R u121 Z2098 121),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨(R u6 Z650 6),Z4049,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,(R u48 (R u43 Z2387 43) 48),Z3434⟩,⟨Z866,(R Z1715 u42 42),Z2679,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,Z1778,Z2729⟩,⟨⟨(R u71 Z310 71),Z3900,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1105 u94 94),(R u7 Z1962 7),Z2862⟩,⟨⟨Z532,Z3985,Z532,Z532⟩,(R Z1293 u58 58),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u96 Z3297 96)⟩,⟨⟨Z709,Z4081,Z709,Z709⟩,(R u96 Z1562 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z963,Z1839,(R Z2777 u62 62)⟩,⟨⟨(R u1 Z373 1),(R Z3918 u42 42),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2908⟩,⟨⟨(R Z578 u92 92),Z4009,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1348 u59 59),(R Z2302 u61 61),Z3335⟩,⟨⟨(R Z760 u32 32),(R Z4119 u42 42),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1633 96),(R u121 Z2529 121),Z3564⟩⟩,⟨⟨⟨Z189,Z3826,Z189,Z189⟩,(R Z1002 u92 92),Z1883,Z2814⟩,⟨⟨(R Z443 u42 42),Z3942,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u96 Z1191 96),Z2043,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z625,Z4032,Z625,Z625⟩,Z1390,(R u126 Z2361 126),Z3386⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1670 65),(R Z2620 u59 59),Z3602⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1055 u69 69),(R u6 Z1921 6),Z2840⟩,⟨⟨Z480,Z3967,Z480,Z480⟩,Z1237,(R Z2112 u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4057,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u94 94) u125 125),(R u48 Z2392 48),Z3441⟩,⟨Z882,Z1741,Z2683,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,Z933,(R Z1798 u107 107),(R Z2747 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),(R u7 Z1971 7),(R Z2882 u52 52)⟩,⟨⟨(R Z553 u44 44),Z3991,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R (R Z1317 u92 92) u94 94) u122 122),Z2264,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u71 Z721 71),Z4087,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1566 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z977 u52 52),Z1849,(R u126 Z2788 126)⟩,⟨⟨(R u1 Z385 1),Z3928,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),Z2005,(R u57 Z2926 57)⟩,⟨⟨Z596,Z4015,Z596,Z596⟩,(R (R Z1370 u92 92) u123 123),Z2309,Z3351⟩,⟨⟨(R Z787 u112 112),Z4135,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 (R Z1637 u94 94) 96),(R u50 Z2560 50),Z3570⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3830,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1019,Z1890,Z2819⟩,⟨⟨Z453,Z3946,Z453,Z453⟩,(R u96 Z1207 96),(R Z2063 u112 112),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z632 u69 69),(R Z4037 u42 42),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1430,(R u126 Z2372 126),Z3412⟩,⟨Z845,(R u65 Z1679 65),Z2630,Z3613⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1063 6),(R u70 Z1935 70),Z2845⟩,⟨⟨(R u43 Z490 43),Z3971,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u121 Z1252 121),Z2156,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z677 70),Z4062,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,Z2396,Z3470⟩,⟨Z898,(R Z1745 u114 114),Z2693,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z942,Z1812,(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),(R u7 Z1977 7),Z2889⟩,⟨⟨Z564,Z3997,Z564,Z564⟩,(R (R (R Z1321 u92 92) u94 94) u122 122),(R (R Z2271 u107 107) u112 112),Z3319⟩,⟨⟨(R u71 Z729 71),Z4107,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1573,(R u57 (R u50 Z2496 50) 57),Z3540⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z984,Z1857,Z2806⟩,⟨⟨(R u65 Z402 65),Z3932,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1164,Z2017,(R u121 Z2942 121)⟩,⟨⟨Z607,Z4020,Z607,Z607⟩,(R Z1374 u123 123),(R Z2326 u125 125),Z3373⟩,⟨⟨(R u1 Z800 1),Z4153,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1644 1),(R (R u50 Z2566 50) u58 58),Z3578⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3837,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,(R Z1901 u69 69),Z2824⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,(R u57 Z1223 57),(R u57 (R u43 Z2080 43) 57),(R u126 Z3198 126)⟩,⟨⟨(R u6 Z642 6),Z4044,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1450 u61 61),(R u48 (R u43 Z2383 43) 48),Z3422⟩,⟨Z856,Z1693,(R Z2644 u123 123),Z3635⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3882,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),(R u70 Z1944 70),Z2850⟩,⟨⟨Z503,Z3977,Z503,Z503⟩,(R u121 Z1260 121),(R Z2167 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4068,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1546,Z2422,Z3483⟩,⟨Z903,Z1752,(R Z2699 u114 114),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z916,Z1769,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),(R u70 Z1951 70),Z2857⟩,⟨⟨(R Z526 u107 107),Z3982,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1280,(R u43 Z2188 43),(R u126 Z3292 126)⟩,⟨⟨(R u7 Z703 7),Z4076,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1553,(R (R Z2433 u107 107) u112 112),Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3775,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z952,Z1828,(R u50 Z2760 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3915,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2899⟩,⟨⟨Z575,Z4006,Z575,Z575⟩,(R Z1345 u59 59),(R Z2299 u61 61),Z3328⟩,⟨⟨(R u48 Z743 48),(R Z4114 u42 42),(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1621 96),(R u57 Z2505 57),Z3551⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,(R Z998 u92 92),(R Z1875 u5 5),Z2811⟩,⟨⟨Z421,Z3939,Z421,Z421⟩,(R Z1187 u32 32),(R u48 Z2028 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z616,Z4028,Z616,Z616⟩,Z1384,(R u48 Z2333 48),Z3382⟩,⟨⟨(R u65 Z824 65),Z4159,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1655 1),(R (R Z2616 u52 52) u59 59),Z3598⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,(R u6 Z1915 6),Z2837⟩,⟨⟨Z474,(R Z3958 u42 42),Z474,Z474⟩,(R u57 Z1232 57),(R u121 Z2100 121),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u6 Z651 6),Z4051,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,(R u48 (R u43 Z2388 43) 48),Z3436⟩,⟨Z872,Z1720,Z2680,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,Z1784,Z2730⟩,⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u7 Z1965 7),Z2875⟩,⟨⟨(R Z550 u44 44),Z3986,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u96 Z3299 96)⟩,⟨⟨(R u71 Z714 71),Z4084,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1563 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3510⟩⟩,⟨⟨⟨Z88,Z3782,Z88,Z88⟩,(R Z973 u52 52),Z1846,(R u126 Z2781 126)⟩,⟨⟨(R u1 Z377 1),Z3921,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2909⟩,⟨⟨(R Z579 u92 92),Z4010,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1360,Z2304,Z3337⟩,⟨⟨(R u96 Z768 96),(R Z4120 u42 42),(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 (R (R Z1634 u92 92) u94 94) 96),(R u121 Z2531 121),Z3566⟩⟩,⟨⟨⟨Z190,Z3827,Z190,Z190⟩,(R Z1003 u92 92),Z1884,Z2815⟩,⟨⟨(R Z446 u42 42),Z3943,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u96 Z1194 96),Z2049,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4033,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,Z2362,Z3388⟩,⟨⟨(R u65 Z834 65),Z4166,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1673 65),Z2624,Z3603⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1056 u69 69),(R u6 Z1923 6),Z2841⟩,⟨⟨(R u43 Z481 43),Z3968,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1246 121),Z2144,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4058,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1478 u94 94) u125 125),(R u43 Z2393 43),Z3443⟩,⟨(R Z894 u114 114),(R Z1742 u114 114),Z2690,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,Z1799,(R Z2748 u125 125)⟩,⟨⟨Z315,Z3905,Z315,Z315⟩,(R u7 Z1120 7),(R u7 Z1973 7),(R Z2883 u64 64)⟩,⟨⟨Z554,Z3992,Z554,Z554⟩,(R (R (R Z1318 u92 92) u94 94) u122 122),Z2265,(R u96 Z3308 96)⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1567 96),Z2488,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z978,Z1850,(R u126 Z2793 126)⟩,⟨⟨Z391,Z3929,Z391,Z391⟩,(R u71 Z1156 71),Z2011,(R u57 Z2927 57)⟩,⟨⟨Z599,Z4016,Z599,Z599⟩,(R (R Z1371 u92 92) u123 123),Z2311,Z3353⟩,⟨⟨Z792,Z4136,Z792,Z792⟩,(R u96 (R Z1638 u92 92) 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3831,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1022,Z1892,Z2820⟩,⟨⟨Z454,Z3947,Z454,Z454⟩,Z1212,Z2064,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z633,Z4039,Z633,Z633⟩,Z1431,(R u126 Z2374 126),Z3413⟩,⟨Z847,(R u65 Z1681 65),Z2632,Z3620⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3875,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2846⟩,⟨⟨(R u43 Z493 43),Z3972,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u121 Z1255 121),Z2161,Z3245⟩,⟨⟨(R Z682 u94 94),Z4063,(R Z682 u94 94),(R Z682 u94 94)⟩,(R (R Z1505 u32 32) u62 62),Z2398,Z3471⟩,⟨Z899,Z1746,(R Z2694 u114 114),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3760,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z945,(R (R Z1820 u44 44) u52 52),Z2753⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3909,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1129 7),(R u7 Z1978 7),Z2890⟩,⟨⟨Z566,Z3998,Z566,Z566⟩,Z1322,(R (R Z2272 u107 107) u112 112),Z3320⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,(R u57 (R u50 Z2497 50) 57),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z987,Z1860,Z2807⟩,⟨⟨(R u65 Z403 65),Z3933,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1167,(R u48 Z2019 48),(R u121 Z2943 121)⟩,⟨⟨Z609,(R Z4021 u42 42),Z609,Z609⟩,Z1377,(R Z2327 u125 125),Z3375⟩,⟨⟨(R u1 Z804 1),Z4154,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1647 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3839,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1035,(R Z1902 u69 69),Z2829⟩,⟨⟨Z463,Z3952,Z463,Z463⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u6 Z644 6),Z4045,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),(R u48 Z2384 48),Z3427⟩,⟨(R u50 Z858 50),(R u50 Z1696 50),(R Z2645 u123 123),Z3641⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3883,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1077 6),(R u70 Z1946 70),Z2853⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,(R u121 Z1261 121),(R Z2168 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4071,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1547,Z2424,Z3486⟩,⟨Z905,(R u43 Z1754 43),Z2700,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,Z1773,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),Z1952,Z2858⟩,⟨⟨Z527,Z3983,Z527,Z527⟩,(R Z1291 u58 58),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u7 Z704 7),Z4078,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1555 u32 32),(R u48 Z2437 48),Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z954,Z1833,(R u50 Z2765 50)⟩,⟨⟨Z368,Z3916,Z368,Z368⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2903⟩,⟨⟨(R Z576 u92 92),Z4007,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1346 u59 59),(R Z2300 u61 61),Z3331⟩,⟨⟨(R u48 Z746 48),(R Z4117 u42 42),(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1622 96),(R u121 Z2525 121),Z3559⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,(R Z999 u92 92),Z1879,Z2812⟩,⟨⟨Z424,Z3940,Z424,Z424⟩,(R Z1189 u32 32),Z2034,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1385,(R (R Z2354 u42 42) u62 62),Z3384⟩,⟨⟨(R u65 Z826 65),Z4161,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1656 1),(R (R Z2618 u52 52) u59 59),Z3599⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3860,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1051 u69 69),(R u6 Z1918 6),Z2838⟩,⟨⟨Z477,Z3961,Z477,Z477⟩,(R u57 Z1234 57),(R u121 Z2107 121),Z3211⟩,⟨⟨(R u6 Z653 6),(R Z4052 u42 42),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1471,(R u48 (R u43 Z2389 43) 48),Z3437⟩,⟨Z873,Z1721,Z2681,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,Z929,(R Z1794 u107 107),Z2733⟩,⟨⟨(R u71 Z312 71),Z3902,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3987,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1295 u58 58),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z717 71),Z4085,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1564 96),(R (R u48 Z2459 48) u64 64),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z974 u52 52),Z1847,Z2782⟩,⟨⟨(R u1 Z379 1),Z3922,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2910⟩,⟨⟨Z580,Z4013,Z580,Z580⟩,Z1362,Z2306,Z3339⟩,⟨⟨(R u96 Z771 96),(R Z4122 u42 42),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 (R (R Z1635 u92 92) u94 94) 96),(R u121 Z2532 121),Z3568⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3828,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,Z1886,Z2817⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,(R u96 Z1200 96),(R Z2059 u112 112),Z3095⟩,⟨⟨(R Z628 u69 69),Z4034,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u126 Z2363 126),Z3390⟩,⟨(R u65 Z837 65),(R u65 Z1675 65),Z2626,Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,(R u6 Z1924 6),Z2843⟩,⟨⟨(R u43 Z484 43),Z3969,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u121 Z1249 121),Z2150,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4059,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1479 u94 94) u125 125),(R u43 Z2394 43),Z3465⟩,⟨(R Z895 u114 114),(R Z1743 u114 114),Z2691,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,Z937,Z1800,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),(R u7 Z1974 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z557,(R Z3993 u42 42),Z557,Z557⟩,(R (R Z1319 u92 92) u122 122),Z2269,Z3317⟩,⟨⟨(R u71 Z726 71),(R Z4102 u42 42),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1569 96),(R u57 (R u50 Z2490 50) 57),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z980,Z1851,(R u126 Z2794 126)⟩,⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u48 Z2013 48),(R u57 Z2928 57)⟩,⟨⟨(R Z601 u5 5),Z4017,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1372 u92 92) u123 123),(R Z2323 u125 125),Z3359⟩,⟨⟨(R u1 Z795 1),Z4137,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 (R (R Z1639 u92 92) u94 94) 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3574⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3833,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1025 u5 5),Z1895,Z2821⟩,⟨⟨Z457,Z3948,Z457,Z457⟩,Z1216,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u6 Z635 6),Z4042,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1439,(R Z2377 u112 112),Z3415⟩,⟨(R u50 Z849 50),(R u65 Z1682 65),(R Z2641 u123 123),Z3632⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3880,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1071 6),(R u70 Z1940 70),Z2847⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,(R u121 Z1257 121),(R Z2164 u122 122),Z3247⟩,⟨⟨Z686,Z4065,Z686,Z686⟩,Z1534,(R u43 Z2399 43),Z3472⟩,⟨Z900,(R u43 Z1748 43),(R Z2695 u114 114),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3761,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z947,(R (R Z1823 u44 44) u52 52),(R u50 Z2754 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3910,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2892⟩,⟨⟨Z568,Z4003,Z568,Z568⟩,Z1328,(R (R Z2274 u107 107) u112 112),Z3321⟩,⟨⟨(R u71 Z732 71),Z4109,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1578,(R u57 Z2499 57),Z3546⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,Z989,Z1866,Z2808⟩,⟨⟨(R u65 Z405 65),Z3934,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1170,(R u48 Z2022 48),(R u121 Z2944 121)⟩,⟨⟨Z610,Z4023,Z610,Z610⟩,Z1378,(R Z2328 u125 125),Z3376⟩,⟨⟨(R u1 Z809 1),Z4155,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1649 1),Z2594,Z3591⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3840,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1037,(R u6 Z1909 6),Z2832⟩,⟨⟨Z466,Z3955,Z466,Z466⟩,(R u57 Z1226 57),(R u57 Z2083 57),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u6 Z647 6),Z4047,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u61 61),(R u48 Z2385 48),Z3432⟩,⟨(R u50 Z860 50),(R u50 Z1699 50),(R Z2646 u123 123),Z3642⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3884,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),(R u70 Z1947 70),Z2854⟩,⟨⟨(R Z522 u107 107),Z3979,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1263,(R Z2169 u122 122),(R Z3261 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4072,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,(R (R Z2429 u107 107) u112 112),Z3491⟩,⟨Z907,(R u43 Z1757 43),Z2703,Z3719⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
