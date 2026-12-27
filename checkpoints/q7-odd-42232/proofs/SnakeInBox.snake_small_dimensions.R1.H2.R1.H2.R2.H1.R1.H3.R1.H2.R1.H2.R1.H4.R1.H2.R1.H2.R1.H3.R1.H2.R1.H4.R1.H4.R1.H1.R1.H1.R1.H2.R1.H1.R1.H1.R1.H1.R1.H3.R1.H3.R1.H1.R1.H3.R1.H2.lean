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
private def s2168563 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128656283091016) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 14832853197) (lf 3309863)) (node (lf 927837191354318982) (lf 69823216672815) (lf 1044962122311188646) (lf 3277149)) (node (lf 50031738724379) (lf 128107668971721) (lf 140203907735727) (lf 11274616837)) (node (lf 30239724216359) (lf 7583965263) (lf 1153061708313116862) (lf 14630920282))) (node (node (node (lf 303109) (lf 131956831289446) (lf 303109) (lf 303109)) (lf 3959840803) (lf 69825364451407) (lf 3391797)) (node (lf 3422773267) (lf 2105505) (lf 1117024664621220008) (lf 3408231)) (node (lf 6375596055) (lf 981897982156300482) (lf 62129722499121) (lf 15704342533)) (node (lf 8486285992611741450374) (lf 14295916739) (lf 3227907) (lf 14228324376))) (node (node (lf 40134926082057) (lf 11437260579666835947542) (lf 1859683) (lf 3309887)) (node (lf 1237015) (lf 4899512387) (lf 7315742765) (lf 3506545)) (node (lf 10805829785) (lf 14027432133) (lf 203416228479026) (lf 1105972)) (node (lf 58827831877675) (lf 188022797254726) (lf 3260685) (lf 136350717116456))) (node (node (lf 253969) (lf 66524279119913) (lf 195720318304292) (lf 3162443)) (node (lf 18143619768341) (lf 98531217785703672605851654) (lf 69826572574767) (lf 3416479)) (node (lf 15235080355) (lf 7449731143) (lf 140754200363224) (lf 16644104312)) (node (lf 3154468903) (lf 12765570287955625000986) (lf 3227927) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 14631469146) (lf 1335429) (lf 1335429)) (lf 11216124826914660876304) (lf 778331) (lf 3522857)) (node (lf 401425) (lf 12819292335) (lf 132506789404873) (lf 3408225)) (node (lf 10604470418) (lf 8560262142083443769480) (lf 140203773485263) (lf 12214255621)) (node (lf 56628540137507) (lf 7583965257) (lf 2105599) (lf 15704662122))) (node (node (node (lf 1351813) (lf 136355146301546) (lf 1351813) (lf 1351813)) (lf 12282388627) (lf 140202699612367) (lf 3522869)) (node (lf 12013707411) (lf 5033730115) (lf 13355938164155175485482) (lf 3359083)) (node (lf 14966595743) (lf 5167996997) (lf 13577312605488510795824) (lf 16643981317)) (node (lf 31339370061863) (lf 981901281160872082) (lf 3416479) (lf 131951596797976))) (node (node (lf 6198790635083801870468) (lf 104465887019174) (lf 811043) (lf 3195205)) (node (lf 2080579607) (lf 117111747322053) (lf 15906726093) (lf 3473779)) (node (lf 2885984291) (lf 15906480325) (lf 15168323762) (lf 13422878792)) (node (lf 129204361715875) (lf 188022797156374) (lf 3244303) (lf 13422362676))) (node (node (lf 647199) (lf 34638576115755) (lf 61029808365607) (lf 3178833)) (node (lf 10330428896601853558792) (lf 1035937878814244998) (lf 69826438324303) (lf 3441023)) (node (lf 29139809902627) (lf 16040730831) (lf 17181802716) (lf 11274616849)) (node (lf 91277957943850287122169894) (lf 999920078253867210) (lf 3490073) (lf 139650191573046)))) (node (node (node (node (lf 1597575) (lf 16644735096) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 778319) (lf 3457327)) (node (lf 1450129) (lf 17114325151) (lf 128108608430249) (lf 3514795)) (node (lf 6241361941) (lf 58829979639883) (lf 9372026984762366017742) (lf 13422362629)) (node (lf 100616656707747) (lf 1080978823360118928) (lf 17249018097) (lf 16644186232))) (node (node (node (lf 188423) (lf 139654620758136) (lf 188423) (lf 188423)) (lf 11363446580124630417428) (lf 139652943790238) (lf 3473719)) (node (lf 1220629) (lf 6644359235) (lf 1071986469458690218) (lf 3285391)) (node (lf 12819095703) (lf 7315529805) (lf 9445818464107210014896) (lf 1187847)) (node (lf 128104984289447) (lf 990910679573217476) (lf 3547567) (lf 100066832859176))) (node (node (lf 630801) (lf 855784546461073558) (lf 7181459523) (lf 3211591)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 62129856929895) (lf 3408249)) (node (lf 3422904355) (lf 5436465227) (lf 25233924152) (lf 14630838362)) (node (lf 3288703013) (lf 136903762026649) (lf 3358995) (lf 15704342580))) (node (node (lf 1433745) (lf 1414162721943142426) (lf 1612349146650951718) (lf 3473751)) (node (lf 119307280490633) (lf 1477224663142154308) (lf 110620845065368920025317422) (lf 1105925)) (node (lf 3020234789) (lf 14966972615) (lf 210015244632126) (lf 12214255633)) (node (lf 12819226795) (lf 990912328639266970) (lf 3178785) (lf 15435874362)))) (node (node (node (node (lf 873787397950718084) (lf 131956025983066) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 8523603999) (lf 3309873)) (node (lf 1812111379) (lf 2105535) (lf 136904835670185) (lf 3457381)) (node (lf 4228128799) (lf 129206375243971) (lf 9372026984762097385646) (lf 14630469637)) (node (lf 127005875314855) (lf 679955) (lf 3162371) (lf 10200973336))) (node (node (lf 1237127) (lf 34638441930775) (lf 193520355475536) (lf 3391803)) (node (lf 117108257235091) (lf 13624729795) (lf 1941613) (lf 3408241)) (node (lf 2214846493) (lf 14027432139) (lf 9445818463007429755056) (lf 10201653272)) (node (lf 1044931881915957384) (lf 990909030104334484) (lf 3326217) (lf 119858042454056))) (node (node (lf 9887797121271134814212) (lf 31339772715033) (lf 15772442819) (lf 3408201)) (node (lf 819738705199775878) (lf 6912811079) (lf 69826572574823) (lf 3506553)) (node (lf 12013838499) (lf 5302214727) (lf 140754200363224) (lf 15704580202)) (node (lf 3288719403) (lf 136354006204568) (lf 3227925) (lf 12214288438))) (node (node (lf 1695879) (lf 34638576148511) (lf 131407277777063) (lf 3391835)) (node (lf 972861642219094152) (lf 128106595147973) (lf 140203907735783) (lf 1089553)) (node (lf 1368103) (lf 1712209) (lf 141304358887647) (lf 13422960712)) (node (lf 16040583343) (lf 6241869853) (lf 3522851) (lf 17046683706))))) (node (node (node (node (node (lf 548883) (lf 131954818023496) (lf 548883) (lf 548883)) (lf 62125695672361) (lf 14832804045) (lf 3408169)) (node (lf 1187857) (lf 69823216672799) (lf 1071984270166769830) (lf 3342685)) (node (lf 50031738740763) (lf 7969930299079227113608) (lf 140203773485287) (lf 11275378728)) (node (lf 56628003282983) (lf 5436448841) (lf 140203706269886) (lf 15435874321))) (node (node (node (lf 565253) (lf 136354877866086) (lf 565253) (lf 565253)) (lf 3959840787) (lf 69825364451359) (lf 3424565)) (node (lf 82814444134824463330082835) (lf 17248428193) (lf 1925227) (lf 3424615)) (node (lf 6375858207) (lf 1053955576194228418) (lf 1657386792662171728) (lf 15704563818)) (node (lf 8486322024707295297670) (lf 14295916691) (lf 3260675) (lf 119856968712216))) (node (node (lf 79790579942186610048679940) (lf 11437233557518980268054) (lf 843875) (lf 3350935)) (node (lf 30238247673875) (lf 5167980613) (lf 7584194637) (lf 3359091)) (node (lf 88521290481808) (lf 14832771277) (lf 1859795) (lf 12214919222)) (node (lf 58827831894059) (lf 1540282755110715414) (lf 3326221) (lf 139649252048936))) (node (node (lf 385041) (lf 66524279119897) (lf 195719646969892) (lf 3195211)) (node (lf 18143619768329) (lf 127007083520195) (lf 69826438324327) (lf 3359103)) (node (lf 12013887651) (lf 7449862223) (lf 17248919773) (lf 17046683655)) (node (lf 4228243495) (lf 12765570287405265141786) (lf 3277079) (lf 128655075131446)))) (node (node (node (node (lf 1597573) (lf 15436775526) (lf 1597573) (lf 1597573)) (lf 11879702697) (lf 6376087631) (lf 3162411)) (node (lf 663569) (lf 12819292319) (lf 132506789404841) (lf 3440993)) (node (lf 2214830107) (lf 8560262142083443753096) (lf 140203773485231) (lf 12214902838)) (node (lf 56628540203047) (lf 101553901283135817486237712) (lf 141304358969585) (lf 16107044881))) (node (node (node (lf 1613957) (lf 139653681234026) (lf 1613957) (lf 1613957)) (lf 100067571941522) (lf 140202699612319) (lf 3359031)) (node (lf 10403111059) (lf 5570601027) (lf 130307900334283) (lf 3391851)) (node (lf 10671579287) (lf 7315497035) (lf 1657386792661942320) (lf 16644087928)) (node (lf 10920724719606218145828) (lf 121510599237843) (lf 3449251) (lf 136349643374616))) (node (node (lf 7379382255801213173892) (lf 104465887019158) (lf 7181492323) (lf 3227973)) (node (lf 3691192343) (lf 918844288368394372) (lf 16175177933) (lf 3506547)) (node (lf 3422855203) (lf 15906611405) (lf 2039929) (lf 1736711)) (node (lf 11678343330) (lf 1540282755110715414) (lf 3260687) (lf 1736756))) (node (node (lf 647215) (lf 34638576115739) (lf 1612349146651181126) (lf 3359063)) (node (lf 10330428900450345598984) (lf 1035941177349128326) (lf 69826438324271) (lf 3473791)) (node (lf 2751766563) (lf 13893198023) (lf 2089087) (lf 11275477032)) (node (lf 11879702695) (lf 8191345281055680184474) (lf 3195163) (lf 13422362682)))) (node (node (node (node (lf 1335443) (lf 17047388286) (lf 1335443) (lf 1335443)) (lf 3691421747) (lf 1040479) (lf 3178801)) (node (lf 1712273) (lf 140200551833775) (lf 136905372803273) (lf 3375461)) (node (lf 1302559) (lf 58829979607107) (lf 9372026984762366017710) (lf 13422862408)) (node (lf 127004935774371) (lf 1728595) (lf 2105593) (lf 17046683665))) (node (node (lf 319495) (lf 1387137825643986964) (lf 139652943691934) (lf 3506487)) (node (lf 29138736029715) (lf 13356277955) (lf 1071986469458493610) (lf 3309935)) (node (lf 14966579351) (lf 6241755205) (lf 8892402629997261095088) (lf 1105937)) (node (lf 792726454291169416) (lf 8117540287063797563540) (lf 3383707) (lf 11274764328))) (node (node (lf 368669) (lf 31339772813353) (lf 15772475619) (lf 3227975)) (node (lf 100615582834835) (lf 4899528771) (lf 69826572574827) (lf 3424633)) (node (lf 87650737709102135901454371) (lf 5436465223) (lf 25233924152) (lf 15435874311)) (node (lf 7315267629) (lf 136903761928345) (lf 3391763) (lf 16107044916))) (node (node (lf 1695889) (lf 11584834533905444192282) (lf 13208364209366475784230) (lf 3490135)) (node (lf 119307817394313) (lf 1477220814650114056) (lf 110621361574202983892762670) (lf 1089543)) (node (lf 3557105701) (lf 16040714439) (lf 210015244501054) (lf 12215001142)) (node (lf 16040452267) (lf 999919527894007962) (lf 3211553) (lf 15704342586)))) (node (node (node (node (lf 1089541) (lf 136354072559706) (lf 1089541) (lf 1089541)) (lf 3959873587) (lf 6376087631) (lf 3326257)) (node (lf 5570207763) (lf 12819243169) (lf 1117024664621465800) (lf 3506533)) (node (lf 6375612447) (lf 129207314784459) (lf 9372022478413690945710) (lf 14630821978)) (node (lf 127005875298467) (lf 6107586627) (lf 3187075) (lf 100065759117336))) (node (node (lf 1368199) (lf 31339772698647) (lf 193520355475488) (lf 3440955)) (node (lf 83572884127876) (lf 14161600707) (lf 7584194667) (lf 3441009)) (node (lf 2214846489) (lf 13758980293) (lf 811091) (lf 11274616839)) (node (lf 1044931881915941000) (lf 990910679573102740) (lf 3178765) (lf 126455112319016))) (node (node (lf 1679505) (lf 66524279136297) (lf 15772442787) (lf 3424585)) (node (lf 819742003801809030) (lf 5302181955) (lf 62129856897103) (lf 3539321)) (node (lf 15235063971) (lf 6375989323) (lf 17181909224) (lf 16107044871)) (node (lf 3288719399) (lf 136354006106264) (lf 3277077) (lf 109963377180726))) (node (node (lf 1433759) (lf 69823216705591) (lf 128108608413863) (lf 3440987)) (node (lf 972865490711134344) (lf 128107668906183) (lf 132507192058063) (lf 1187973)) (node (lf 25841275035683) (lf 5436465229) (lf 140754603065566) (lf 1736721)) (node (lf 1450033) (lf 1567303803656044572) (lf 3162407) (lf 14228717640))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136352864600136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11215841098488869093392) (lf 121510666338508) (lf 3424553)) (node (lf 139273) (lf 11732412989545260630046) (lf 1071983720075411622) (lf 3318163)) (node (lf 50031738707987) (lf 8560226109437932765320) (lf 131407411994831) (lf 425989)) (node (lf 56628540153895) (lf 62127843418185) (lf 17249067257) (lf 15436226662))) (node (node (node (lf 1122437) (lf 139653412798566) (lf 1122437) (lf 1122437)) (lf 92484965266054652776169490) (lf 8523604047) (lf 3473717)) (node (lf 10134659219) (lf 140750240481440) (lf 13355938164705535475786) (lf 3457383)) (node (lf 86441664369572614550798358) (lf 1679437) (lf 1657386792662171696) (lf 16107044869)) (node (lf 1384489) (lf 14698569923) (lf 3326211) (lf 126454038577176))) (node (node (lf 79791760605864921497911300) (lf 11437260579116744491030) (lf 876643) (lf 3547567)) (node (lf 1677910035) (lf 11953832472922519257092) (lf 7584194605) (lf 3391859)) (node (lf 1335331) (lf 15906513101) (lf 1859763) (lf 1105978)) (node (lf 58827831861283) (lf 188022797254678) (lf 3162383) (lf 12214255668))) (node (node (lf 647185) (lf 66524279021593) (lf 195720318058532) (lf 3244363)) (node (lf 31338296188951) (lf 127007486189767) (lf 61030076833871) (lf 3383707)) (node (lf 8338730055520019054755) (lf 14027448523) (lf 2105565) (lf 17046757502)) (node (lf 7449468967) (lf 122610379350219) (lf 3408153) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 15705210986) (lf 1204359) (lf 1204359)) (lf 16174686377) (lf 8523604059) (lf 3309867)) (node (lf 1187977) (lf 17114325175) (lf 136904835915977) (lf 3473761)) (node (lf 2214830101) (lf 1663051) (lf 140203773452495) (lf 475141)) (node (lf 88858040197222780681601030) (lf 114912858317001) (lf 17249067257) (lf 16107315312))) (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 1387139475112869924) (lf 139652943790286) (lf 3408183)) (node (lf 12013756563) (lf 6644342851) (lf 131407411962059) (lf 3441003)) (node (lf 12819095707) (lf 5436448837) (lf 1657386792527724592) (lf 17046683653)) (node (lf 10920724715757726105608) (lf 121510599237781) (lf 3482023) (lf 139648178307096))) (node (node (lf 237585) (lf 100617260679318) (lf 6913024067) (lf 3342661)) (node (lf 3691175955) (lf 954873085387358340) (lf 131957302051020) (lf 3252619)) (node (lf 2886000675) (lf 8707854109071898132676) (lf 3080313) (lf 1736839)) (node (lf 3288703019) (lf 136903762026697) (lf 3293455) (lf 14630469684))) (node (node (lf 9961593105864873607174) (lf 1414164371814629418) (lf 1612349146651181094) (lf 3408215)) (node (lf 10330428900450345582600) (lf 1646665) (lf 69826438291535) (lf 3506559)) (node (lf 3557072931) (lf 14966972619) (lf 69826438225983) (lf 426001)) (node (lf 16040468655) (lf 999920078253867162) (lf 3277083) (lf 1736762)))) (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 778271) (lf 3211569)) (node (lf 1204243) (lf 140200551833759) (lf 136905372803241) (lf 3391845)) (node (lf 2214846491) (lf 12175256455500821782594) (lf 8855513644349823500462) (lf 1736709)) (node (lf 100617059377319) (lf 745555) (lf 2105585) (lf 17046839422))) (node (node (lf 581639) (lf 1387139475112755220) (lf 6376104017) (lf 3522871)) (node (lf 29139004497941) (lf 13624713411) (lf 1062978719843958954) (lf 3342703)) (node (lf 14966841503) (lf 7315497029) (lf 9445818464107209818288) (lf 1187975)) (node (lf 1044931881915957412) (lf 990910679573217428) (lf 3178761) (lf 109962437656616))) (node (node (lf 630813) (lf 31339772813337) (lf 15504007363) (lf 3342663)) (node (lf 100615985504407) (lf 5302198343) (lf 62129856929871) (lf 3449251)) (node (lf 11208532131) (lf 6376005711) (lf 25233924152) (lf 15436144742)) (node (lf 11068532859376786292772) (lf 136354006204616) (lf 3178773) (lf 16643981364))) (node (node (lf 1302663) (lf 1564735) (lf 128108608643239) (lf 3539287)) (node (lf 720660063086346376) (lf 1477224663142154248) (lf 132507192090855) (lf 1106053)) (node (lf 3557138469) (lf 16040845519) (lf 1720444884026638398) (lf 1187898)) (node (lf 12819226791) (lf 1810525) (lf 3244321) (lf 16107044922)))) (node (node (node (node (lf 73733) (lf 139652607492186) (lf 73733) (lf 73733)) (lf 3691405347) (lf 8523604059) (lf 3277107)) (node (lf 1812127763) (lf 1450145) (lf 1117024664621465768) (lf 3539301)) (node (lf 2080595991) (lf 129207314800843) (lf 1974385) (lf 15435874309)) (node (lf 127005875364007) (lf 6107586579) (lf 3195139) (lf 10201022488))) (node (node (lf 1630343) (lf 34638307680279) (lf 193520355377184) (lf 3522875)) (node (lf 116558232961156) (lf 8338874188302428700867) (lf 62129722712109) (lf 3457393)) (node (lf 2214830105) (lf 14832738507) (lf 811059) (lf 11275395112)) (node (lf 1400875) (lf 6376022087) (lf 3195149) (lf 128654135607336))) (node (node (lf 1679493) (lf 66524279136281) (lf 1053968771877191842) (lf 3457353)) (node (lf 819742003734659206) (lf 6912794691) (lf 62129856897071) (lf 3187075)) (node (lf 11476983971) (lf 7449731147) (lf 17181909208) (lf 16107233392)) (node (lf 4228259887) (lf 1794139) (lf 3162391) (lf 14228570166))) (node (node (lf 1695903) (lf 69823216705583) (lf 1071984270166999238) (lf 3490139)) (node (lf 972865490711117960) (lf 128107668906181) (lf 132507192058031) (lf 10200743941)) (node (lf 30239321546787) (lf 5436465225) (lf 140754603065534) (lf 1736849)) (node (lf 26941189365801) (lf 121510733455565) (lf 3211559) (lf 119860189937736))))) (node (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (lf 11216124826914795126800) (lf 1826911) (lf 3457321)) (node (lf 270353) (lf 11732696719070832476190) (lf 136905372803303) (lf 3375457)) (node (lf 10404368998033204142098) (lf 8560262138234951729288) (lf 131407411994799) (lf 1089588)) (node (lf 56628003266595) (lf 7583965261) (lf 17249067249) (lf 15704342545))) (node (node (node (lf 1220741) (lf 131957099724906) (lf 1220741) (lf 1220741)) (lf 12282388643) (lf 8523603999) (lf 3506485)) (node (lf 10403094675) (lf 4765294659) (lf 13355938164705535475754) (lf 3506535)) (node (lf 10805829783) (lf 5436448843) (lf 13577312605488510795824) (lf 16107217008)) (node (lf 26940786663461) (lf 14698569875) (lf 3350935) (lf 128653061865496))) (node (node (lf 110512261243017) (lf 105015642742935) (lf 811075) (lf 3178821)) (node (lf 30238650343447) (lf 117111478853827) (lf 16175177963) (lf 3424627)) (node (lf 2617548835) (lf 14832738501) (lf 1728691) (lf 13422362631)) (node (lf 10994520702001000833058) (lf 188021991850006) (lf 3211535) (lf 475188))) (node (node (lf 385055) (lf 11511308765289750265880) (lf 1892455) (lf 3293515)) (node (lf 10330428900450345598996) (lf 927851487757353094) (lf 61030076833839) (lf 3408255)) (node (lf 1351717) (lf 14966989007) (lf 1941725) (lf 10201735192)) (node (lf 7449600047) (lf 122610245066955) (lf 3424537) (lf 136351656640566)))) (node (node (node (node (lf 1335431) (lf 16107864176) (lf 1335431) (lf 1335431)) (lf 1080961229026295952) (lf 6376087583) (lf 3457325)) (node (lf 1319057) (lf 17114325167) (lf 136904835915945) (lf 3490145)) (node (lf 6241394717) (lf 58829979623499) (lf 140203773452463) (lf 1089594)) (node (lf 88859811084653856798556166) (lf 941365585509941392) (lf 17249067249) (lf 16643981329))) (node (node (node (lf 73735) (lf 139654083887216) (lf 73735) (lf 73735)) (lf 1387139475112869908) (lf 122610177917086) (lf 3424567)) (node (lf 14161240211) (lf 5033746499) (lf 1071986469458690250) (lf 3457387)) (node (lf 14966579355) (lf 6241787981) (lf 141303419347153) (lf 17046741118)) (node (lf 10920724719606218129416) (lf 121510330671253) (lf 3514795) (lf 11274715176))) (node (node (lf 368657) (lf 104465886920854) (lf 6913024035) (lf 3162439)) (node (lf 3691241495) (lf 954875284410613892) (lf 1957999) (lf 3375481)) (node (lf 3422871587) (lf 1695823) (lf 25233924152) (lf 14630469639)) (node (lf 3020251173) (lf 119311307448473) (lf 3326223) (lf 15435874356))) (node (node (lf 1302673) (lf 1414164371814629402) (lf 1612345298024710182) (lf 3424599)) (node (lf 119307280507029) (lf 44535120453701) (lf 69826438291503) (lf 3539327)) (node (lf 29140078370853) (lf 16040714443) (lf 210015244632158) (lf 1187892)) (node (lf 11745452199) (lf 999920078253801626) (lf 3490079) (lf 14630469690)))) (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (lf 3557187619) (lf 8523604047) (lf 3244337)) (node (lf 1543675923) (lf 1564833) (lf 132506789159081) (lf 3424613)) (node (lf 2214846487) (lf 12175328513094859710530) (lf 9372026984762365821102) (lf 1736837)) (node (lf 127005338443943) (lf 680003) (lf 17249018097) (lf 92369177608216))) (node (node (lf 1122439) (lf 1499191) (lf 6376005665) (lf 3227961)) (node (lf 10182728842672787832836) (lf 15235326147) (lf 1071985919098699946) (lf 3375473)) (node (lf 1318945) (lf 7315628109) (lf 9445818464106941382832) (lf 10200743943)) (node (lf 1044928033423917192) (lf 972894631594852500) (lf 3227913) (lf 14228455464))) (node (node (lf 630829) (lf 66524279136309) (lf 15504007331) (lf 3375433)) (node (lf 711652314142883974) (lf 56630151028807) (lf 62129856929839) (lf 3473785)) (node (lf 11476967587) (lf 7449747535) (lf 141303956185305) (lf 15704342535)) (node (lf 1433647) (lf 119311240331416) (lf 3195157) (lf 17046683700))) (node (node (lf 1433735) (lf 34638576148527) (lf 131407277777095) (lf 3359067)) (node (lf 7969714099905612644488) (lf 1477224663142137864) (lf 140203907735787) (lf 1187845)) (node (lf 11074289796) (lf 8781650092566125297862) (lf 1720444884026638398) (lf 13422362641)) (node (lf 16040452263) (lf 6241869901) (lf 3277089) (lf 16643981370)))) (node (node (node (node (lf 172037) (lf 128658296356966) (lf 172037) (lf 172037)) (lf 3691405331) (lf 6376087583) (lf 3375413)) (node (lf 5570224147) (lf 2105521) (lf 1080992019110232232) (lf 3359079)) (node (lf 4228112407) (lf 129207314768067) (lf 62129856946257) (lf 15436128358)) (node (lf 6715398561535624495238) (lf 14698586323) (lf 3219847) (lf 109961363914776))) (node (node (lf 1122313) (lf 11437260579666835947558) (lf 193520221159456) (lf 3277119)) (node (lf 116558434312324) (lf 1613893) (lf 7315742797) (lf 3482023)) (node (lf 10625473221738958618640) (lf 15906480331) (lf 679987) (lf 425991)) (node (lf 32438747504683) (lf 5570617367) (lf 3244301) (lf 131952670539816))) (node (node (lf 13691388036) (lf 31339638497305) (lf 195720318304324) (lf 3490121)) (node (lf 1253401) (lf 6912860231) (lf 69826572574799) (lf 3219847)) (node (lf 12013854883) (lf 6375989319) (lf 16712007896) (lf 16643981319)) (node (lf 7449485359) (lf 12765570287955625001034) (lf 3211543) (lf 119858981978166))) (node (node (lf 1695919) (lf 69823216705567) (lf 1071984270166999206) (lf 3539291)) (node (lf 1269787) (lf 128106595131529) (lf 140203907735759) (lf 10201636888)) (node (lf 56627600613411) (lf 62127843434569) (lf 140754602934462) (lf 14630469649)) (node (lf 62125695688749) (lf 14832853205) (lf 3227943) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c084806f00bd 0x1c02f4833804e 0x66424048358212 0xadc15a84ae906f) (w 0x1b0c37286ce9073 0x1b241dc5410a9e 0x1b7c2e3483d8b8e 0x20fe002806d0b3a)) (q (w 0x15c2420c1890316 0x151441b484384f6 0x2116264805e906f 0x1532423c69f08d5) (w 0x212e2d988498d9e 0x1b94315484d8cd6 0x166436e85ba909f 0x12428c00500b2))) (q (q (w 0x134423645998b32 0x16f62cf85bc90a7 0x215e2e3885580b2 0x6242cc40100bd) (w 0x211a42dc3a7074a 0x114c2a448478b66 0x217e065824090bb 0x1a92430c5ad0d31)) (q (w 0x18c631888638d7e 0x219606780cd1081 0x1a54433c6e10da1 0x13fc2c3857a90d3) (w 0x21b619f856890d7 0x12a20b2c17902c9 0x7e4040486f888a 0x1aa637286a890e3)))) (q (q (q (w 0x21ce22284bb094d 0x21d628783730101 0x191a438c37310e1 0x71a43bc6610dba) (w 0x111c002487983b2 0x21b243dc59f0b3a 0x110c230486d867a 0x21fe372869e90fb)) (q (w 0x614118846f0c3e 0x1882440c21304a6 0x220e2a9886790ce 0xf02442c4f90a6d) (w 0x221e1ca841b05be 0x222638882d905e5 0x1724445c6cd0ca5 0x223e2cb855a911b))) (q (q (w 0x19bc448c6d50dd1 0xf041b1846a9127 0x1b5c2aa489585be 0x16bc32f48978b5a) (w 0x197e44b86068b5f 0x854010801f0461 0x22662c48568912f 0x1b3c2aa489b8972)) (q (w 0x227e2c9855a913b 0x622ffc6cd0bfd 0x118a450c229044e 0x16a434a88a38886) (w 0x8c01085530da2 0x1b4c36a86ba914b 0x22a64348552914f 0x1b8a455c87f0d9d))))) (q (q (q (q (w 0x22be36788ad8dca 0x22c626c85550ae2 0x1572459c8610c49 0x188411848b58b26) (w 0x22de2a986d10dc2 0x18a245cc8af0aa1 0x220c11646298b62 0x22f620685729177)) (q (w 0x156a45fc5a90d41 0x180c0d648c18b1a 0x15a2461c6210b52 0x13e42be48c58806) (w 0x2326247855a918f 0x1492303c5ad0c0d 0x232e37185b30d6e 0x15ca466c20d0549))) (q (q (w 0x15ba467c5b30dc6 0xd842b748d189be 0x22bc2b948d38782 0x8d438248d58aa2) (w 0x154436885a90c42 0x68246bc021003e 0x7ac0d8820f090e 0x1bc42c982a50ab6)) (q (w 0x92c12782270dee 0x6c638488d70e52 0x187a0f5c41311a9 0x1c1410a8231119e) (w 0x1c342098021003e 0x6c413a828d0e5a 0x3940658709026e 0x1b7c2f540e58182)))) (q (q (q (w 0x17ae2d586d28363 0x17a2386c2c90761 0x3b436c85e98d22 0x1b8434a48d58aa2) (w 0x22e645c856e91af 0x15ba46cc6e10c41 0x105c21e88db86ae 0x237e168846a91bb)) (q (w 0x202470c5ab0d15 0x23642f248e383ea 0x7c00e80ed046a 0x22b434345e58042) (w 0x7446a48e58ade 0x212c37148d5803e 0x23a6131870491cf 0x15ca475c50d0af5))) (q (q (w 0x66423f48ed8826 0x17962f2870491df 0x23c622184d908d9 0x232424c88890e39) (w 0x1c042ad8023003a 0x222632b870504be 0xb64479c44308dd 0x66424c871d0e22)) (q (w 0x110c23548f582f2 0xb6447cc4d911ef 0x125438e87110e4a 0x1c042ad88c90932) (w 0x16cc34f870504be 0x3942f285931112 0x156c47a87008e23 0x16cc382869f04be)))))) (q (q (q (q (q (w 0x16341468889049e 0x3042f287110e5a 0x1796065870901ca 0x2352388c4cb00bd) (w 0x84451488991d2 0x222439448d58046 0x1a4a072c0e50bca 0x1b5430245e5915a)) (q (w 0x2226276856e8c0b 0x23ca2d8c5b10c11 0x182644e85b30d3e 0x195a474c8d50e39) (w 0x10f247ac69f0dca 0x9d447648fb8712 0x1b42d385ce91fb 0x173e1aa88da8b4f))) (q (q (w 0x236e2ee86dd0be1 0x8400f8213116d 0x23fe16c846a916f 0x1ac431f49018896) (w 0xa1603682850b96 0x1c5231fc87f0d25 0x1b94335490387a2 0x241e36a866e920b)) (q (w 0x1ca2484c8930781 0x240c2ae490b8b26 0x1ca448580e50dfa 0x240e229847c8dfb) (w 0x1972485c27b11d9 0x17ac2a6465d8d7e 0x243e4738572921b 0x1b442a649118826)))) (q (q (q (w 0x95c45b49138b52 0x2456434854c916f 0x11fa48bc4cf0add 0xb9423e49198912) (w 0x2476146857e9237 0x1c4448fc8590ad1 0x248e1a382ce9243 0x20a2492c1990371)) (q (w 0x110c222882309ea 0x17c26588c4924f 0xe7c1f648c58b2a 0xad419d82ce9253) (w 0x198636e86609257 0x414189830f10a1 0x7141f083df0202 0xa34152492d8382))) (q (q (w 0x24c629c878c925f 0xf02499c92f0ee5 0x166c2cc493585b2 0x166e48a845e8b33) (w 0x24de24882650ed5 0x24e60dc81990ee5 0x1e4249dc2630aa1 0x11ac3c2493d8a9a)) (q (w 0x111425d878d09f2 0x16ee2dd8058927f 0x24c04885871109 0x250610a8774910b) (w 0x24404684970375 0x23424a81ba9287 0xb6423749458122 0x25260d9894782f2))))) (q (q (q (q (w 0x154c36785b30d3e 0x25143c88091011a 0x11140b389430ef2 0xa342be49438f12) (w 0x253612b876e9297 0x138c3ca894b0ee6 0x1a7a4a7c789099e 0x253c236884b9096)) (q (w 0x1e444a181b302f2 0x1114048808d128a 0x8ba4a1c1670f12 0x95c4994945816a) (w 0x1e52499c091011e 0x1a7c23684e30b1e 0x1e442a686cf0b66 0x6cc0dd81790aae))) (q (q (w 0x253e2228091011a 0x12a4253832b0629 0x1e244a789428953 0x84c120494382ce) (w 0x20c30a8204929f 0x1924162495183b6 0xcb417789510b3e 0x11ac2918525054e)) (q (w 0x16ac34f86bb08da 0x153436786d30b66 0x6ea177c1a50dee 0x167e048808d0932) (w 0xe2429188470d6d 0x167e2cf877905b2 0x1aec29281d105dd 0x1e442a686d30b56)))) (q (q (q (w 0x1a540b3845f0b3e 0x167e1ff842e85df 0xbba423c57b0ad2 0x250c3c684bb09a2) (w 0x90a177c789088a 0xb441e349438196 0x14fc4a6824292a3 0x9d4108824492a7)) (q (w 0x11d442d85830a92 0x6cc0dd819308f2 0x24404687350df6 0x104c20487950f02) (w 0x11d64a983c5080e 0x1dba42dc21b0ee9 0x254e07a80b1045e 0x1b24aac08f011a))) (q (q (w 0x216c4aa485790ae 0x32c3b380c10c42 0x16cc315866b08ea 0x25340b3854d0d9e) (w 0x18860bc81b288eb 0x59c048808d08ea 0x135442b44758f0a 0x167636f859c8c57)) (q (w 0x1dcc42dc1990365 0x59c048808d08ea 0x117a23ac2ef0f0a 0x2556222894d8976) (w 0x11d43c8848f0375 0x24404682ef0f0a 0x86c2a042ef82ce 0x255e2c8856888eb))))))) (q (q (q (q (q (q (w 0x1df24acc4871109 0x12ec498495b879a 0x24c604980910972 0x1dac4aec1730edd) (w 0xfa2177c2ef12bf 0xe5c2cc4961880e 0xb0416982f292c7 0x259e271846c92cb)) (q (w 0x216e048808d10b5 0x6ea489c91305dd 0x148a4b4c091011a 0x214c3c2496b8712) (w 0x5e424a848f0f1a 0x24404681b30376 0x1a84489879112be 0x59c22282ef0b52))) (q (q (w 0x104c2b742ef8f12 0x1e324b6c4d312bf 0x16343ca896d0b2e 0x1e344b6879492df) (w 0x25ce271846a92e3 0xf3405f497585b2 0x8cc3b749778df6 0x15ec20383c10a7e)) (q (w 0x11ac26784e30f2a 0x13342b4497985b2 0xeb44bc8785090e 0x18944bb877907ae) (w 0x16cc2d6866b0d3e 0x156c23086930d32 0xbbc3c4844500b6 0x1a4c23043d78162)))) (q (q (q (w 0x25de37185b30d33 0x1e2422283d712de 0x2fa1ebc0df05de 0x12ec3c68957075a) (w 0x1e2437d83d70972 0x220c11a43d781be 0x2c4177876f04c6 0x15a211ac3d70f22)) (q (w 0x111423043d78b0e 0x16a434a846092af 0x10124bcc5510da2 0x25dc2b7497b875a) (w 0x16c4bd497789a6 0x121c4ba878492f7 0x25f648a846092eb 0x244046825d1271))) (q (q (w 0x25fe09d843c9273 0x15bc26785950a69 0x1e341eb87950826 0x1a5423084b90976) (w 0x1b442d985a90dc6 0xeb43c8854d0d9e 0x1114049809107a2 0x1e2411a87670efa)) (q (w 0x1644498423585de 0x101c267857a875b 0x1a7c1e0846b1263 0x162c3c484450cd6) (w 0x19c41e0498185b2 0x1a943c085ad0812 0x133c1eb893f07fe 0x1a4c43e84b90a6a))))) (q (q (q (q (w 0x1e1416c89810b66 0x2442c5855b090e 0x16b617787890126 0x155c243851b0a69) (w 0x1cc03884b9075a 0xeb63c480930122 0x92c28dc2750ae5 0x30406582110ee6)) (q (w 0x1b0c37183c50a82 0x118434985b30cd6 0x16b43ca8413075a 0x1d9c1778789088a) (w 0x133c42345ad87a2 0x1cc037852312de 0x1ae44b887890976 0x1a542d985a90dc6))) (q (q (w 0x12ec1c484610d26 0x16c2d6878d099a 0x1e24177877d088a 0x5408483f0908f) (w 0xffc1dc82cb056a 0x8d4037805b0df6 0x1e041c9877d127f 0x1de4423896f872a)) (q (w 0x111425d8976908f 0x25de1d3810892e3 0x24924c1c4d30add 0x211a4c2c091011a) (w 0x102421c484792b6 0xffc3bc87810712 0x16a4344877d079a 0x15a41fa878d0d2a)))) (q (q (q (w 0x16a62ab805b099a 0x1de43c2896f1301 0x16cc2d48493090e 0xe543c045a98d26) (w 0x1df42d683ab127e 0x15a43c684930ef2 0x16a423084b90976 0x155c1778789088a)) (q (w 0x118431f89748b53 0x1e3424983ad0ef2 0x16a43ca841312e2 0xeb61778789088a) (w 0x24427b84c70a69 0x32c1e245a98126 0x24fe48286ce8b5b 0x228a4b7c1730461))) (q (q (w 0x1b4a451c2bf02e6 0x3ec3b348e191c2 0xbac16783049303 0x1cc39a805b0df6) (w 0x1b124c3c093011a 0x11724c4c66d0dc2 0x15024c5c013002a 0x18ca2d9c5b30d86)) (q (w 0x11b2361c6730d22 0x10ea4c6c4430312 0x1b54351498f821a 0x18ba4c9c6e91323) (w 0x2656374862f8daa 0x11b445fc8bf0d89 0x10e24cbc1850a82 0x23842a649998712)))))) (q (q (q (q (q (w 0x1b24cec9991337 0x12e422f488d911a 0x268611381ca933f 0x15ba4d1c1cb096d) (w 0x1a8c2d589a58dd2 0x1a8e26c856e8b57 0x24429b85630a65 0x239c2b745638126)) (q (w 0x26a615f8302934f 0x15224d5c17310f9 0x112c235498b9316 0x162449749ad89a2) (w 0xc0a4d7c091011e 0x123c3b549b1875e 0x1a5634a887c9367 0x1e144dac4d9134d))) (q (q (w 0x26e613a82a4936f 0x1ada4ddc519095d 0x148c371c6e30dca 0x1cc0378432937b) (w 0x1cc037859e937f 0x2414343459f8efa 0x26c64d880f69383 0x1634048808f125d)) (q (w 0xb4406083c8925f 0x27161ff877c9387 0x1de24e3c4bb08c1 0x1a4434749c98606) (w 0x24404789b89397 0x1e24496826d1373 0x26643c685870b52 0x1b9431c86790d0e)))) (q (q (q (w 0x1de4336866b0dc2 0x36c10d83cf078a 0x1bc39a86f70ee6 0xe5406087310106) (w 0x162448e40db8812 0x1daa06dc0db139b 0x1dca49cc2651272 0x36c3ba49cf939a)) (q (w 0x90206dc59f07ea 0x9ec10d8573132a 0x274e2b3853493a3 0xa924eac93b0edd) (w 0x23c47682750b26 0x1bb44ea87910122 0x19cc37286910d9e 0x1d9c1ca83c50cd6))) (q (q (w 0x36c3ca840d0182 0x1ac42fb813e93af 0x79c4ecc06d0b96 0x15bc08581150b9e) (w 0xf8421d843911da 0x1a4433c86870dda 0x19ac33986e10dca 0x37c1ca83c50cda)) (q (w 0x1034398808307ea 0x30406d879513ae 0xe2c4c1831681b7 0xf7c1e08327055e) (w 0x1b8437286790cd6 0x19a44ea86d10d9e 0x171436f86dd0cc6 0x4ec2e7806d0b8e))))) (q (q (q (q (w 0x1cc4041843b0872 0x10342b781e7072a 0x1b4c2a6411591da 0x1a2c37481148717) (w 0xf6c176838b0daa 0x274a08ac54b0ece 0x15bc3c684cf0b2a 0xfd434586e91332)) (q (w 0xe2e48680930122 0x273a08ac3f50229 0x19ac1ca84090b5a 0x15342e3c6cf0dca) (w 0x4543ca87670b3e 0x1afc352846a822b 0x273e1e086710cd3 0x140c1d649d385b2))) (q (q (w 0x23da1d6c5850ab6 0xf0433886bf0d4a 0xeb43c289d585b2 0x1de42c2857b099e) (w 0x268425b43ad879a 0x1e243c284530a92 0x1dcc16c830d099e 0xf041ef856f1306)) (q (w 0x19bc33c86ed0b5a 0x1a3c36a86e10d22 0xe2421c868b0d12 0x10241ca80710f1a) (w 0x121c2ad466f8f2a 0x1e524d0c5910d1f 0x110c4ba4917922e 0x158c29a84c70f12)))) (q (q (q (w 0x1a4435286ed122e 0xf0433886730d7e 0x24c048878505b2 0x19bc4d085910f2a) (w 0x1de41ca8409075a 0x1d9c08a8791079a 0x3d41d5859f07ea 0x16c202897b01b6)) (q (w 0x36e3c0808f011a 0x1b208ac9330edd 0x244c4ab43ad8b92 0xea2337c7890976) (w 0x9021d4c013002e 0x24242b749138d86 0x245e25d89569213 0x140c3c6878905de))) (q (q (w 0xb6447b497589f2 0xb641c482f092f7 0x1af635f86bc9343 0x275e26989bd1305) (w 0x15042b788910d8d 0xe5422184d91123 0x277606d88b493b7 0x138c29a84c70f11)) (q (w 0x269c0498091099e 0xebc07e49df881a 0x171c3bc87670606 0x1a9423582d105b2) (w 0x2342a686d70d7e 0x1e042cf8093011e 0x27743c8844301b6 0x277c3ca857b099e)))))))) (q (q (q (q (q (q (q (w 0x1e443c287810b3e 0x22bc2b743af93ba 0xebe2ca83ae8d4b 0xc2418582c705d5) (w 0x24c046873500e6 0x2786431867093bf 0x221426789a70f29 0x1e0420483af0ac6)) (q (w 0x15ea2b1c9dd0f22 0x1de24f1c58709f2 0x10242b184890716 0xebc4f187950f02) (w 0xe2e4ee87910b3e 0xf041ef82af05c1 0x1b42e486cd0ca6 0x19ac21d85730232))) (q (q (w 0x1b9433c868b0dd2 0x1b4c36786e10daa 0x153427084df0da2 0x26743988083134e) (w 0x26dc2338395081a 0x16242bd43af881a 0xb4406089b08ac7 0x1b9433583c1078a)) (q (w 0x171c3bc86cf0ece 0xe54204899d0a9a 0xe2c3c683af0f2a 0x2341fa89dd0f22) (w 0x1e042cf8093011e 0x36e02d840501b6 0x22821c5c5030af5 0x1e521d7c6fb0e6a)))) (q (q (q (w 0x2b408445c7939a 0x15fa329c06f0b93 0x114c3c4466b8b12 0x1b4e26c84d30f0a) (w 0x18d2450c5950f19 0x1b5432d46358c8a 0x26c62c6857a8cb7 0x1baa4dbc58d0ab9)) (q (w 0x1b542f346698cd2 0x36e4e280da8bcf 0x19cc34886ed0add 0x1a5e36a8696938b) (w 0x23416882d91391 0x5e423749c98126 0x4562c4811493bb 0x1a524f1c2150459))) (q (q (w 0x1ac42f146958dc2 0x178e03680d10b96 0x2796013802b0771 0x279e2a089890781) (w 0x117a4f4c0270e21 0x1ff231fc46b0c7e 0xc8a4f5c81b079a 0x22cc11649ed856a)) (q (w 0x171636e85c493df 0xb642a088bf08d5 0x11d44c485ac917f 0x110c222881e88eb) (w 0x5cc4f789aa9313 0x85410987d893e3 0x27d624a855a93e7 0x27de013802b076d))))) (q (q (q (q (w 0x238a4fcc28f0af9 0x1b142a048e38076 0xa2c06a824a8d8b 0x27f62c5855893f7) (w 0xf024ffc2990491 0x104421e8a0186a6 0x2816201805e9407 0x15ca503c9bd1085)) (q (w 0x282e1418a09884e 0x1544506c93f0791 0xb64506854c941f 0xfa4436805e941b) (w 0x942508c39f07fe 0x9ec1374a138336 0x6641244a158436 0x119422382c4942f))) (q (q (w 0x69c2304a1988c2 0x193e36e864e9437 0x11b2057c0af1315 0xe54404498b8886) (w 0x287e267898a943b 0xc0a2b0c4990ac1 0x10344d34a2186f2 0x2896271856e9447)) (q (w 0x104c4d34a27881a 0x28ae28185829453 0xf220abc15702ed 0x12ec4064a2d85a2) (w 0x192636f8648945f 0x192a518c0b1045d 0x16f430a464b8d9a 0x122dec20500b2)))) (q (q (q (w 0x1adc4b5459d8b3a 0xa9230ac69f0dca 0x26f44af469f8252 0xd1429b4a338712) (w 0xe541e04a358a62 0x90a51cc41d146f 0x8ba51dc5ad0a7e 0x114c2424a3d8222)) (q (w 0x79c0f2823e947f 0x17162e2806c9483 0x1aaa521c1d10459 0x1b5431146ab8dc2) (w 0x291602380fc8c47 0x217a357c6bf0d5d 0x9d44884a4784aa 0x114c28284ae9223))) (q (q (w 0xda429c4a49863a 0xd9c29b43698a62 0x11c07d4a4b86ea 0x24ae015892a949b) (w 0x5da4f6c33b13d9 0xac16541778052 0xb3e01582ce8597 0x68a0d0c03b0341)) (q (w 0x9c05f41a38076 0x37601c80dc817f 0x3620cfc03b033d 0xe406b40d98072) (w 0x21c601e887081af 0x21e20a1c08f0285 0xdc0254879839a 0x12601b80488097)))))) (q (q (q (q (q (w 0x2f2107c091041d 0x9c05d40bd804e 0xe4604983908177 0xb321c7c093071d) (w 0xf417442cd8056 0xb9e01e82e685d3 0x248a175c03d05d5 0x123c4c249238056)) (q (w 0x16a62c385a8930b 0x10a022c01d0089 0x8c162401d803a 0xb1601a82e08087) (w 0x63a0c6c0330319 0xc4068418f8066 0x816044820481a3 0x4fa05bc01f016d))) (q (q (w 0x224104413f810e 0x81e04482068413 0x284a170c03d10e9 0x13444804875844e) (w 0x24862ca89209203 0x2102057c0ad015d 0xc443248418066 0x18fe221863e90cb)) (q (w 0x122d0c5a10009 0x169400245a38b46 0x16962e08058800b 0x1622dfc5bf00b1) (w 0x172c03640598b86 0x1b62e6806c8b83 0x28a2e1c5d10145 0x17bc09240a38ba6)))) (q (q (q (w 0x54e2fc8152824b 0x7a20eac60f03a9 0x187411241e98c22 0x172e3648540844b) (w 0x15022e6c6c70a81 0x1afc0ea45418d96 0x7a635f81e883ab 0x19f22e8c6910ce5)) (q (w 0x1a4409245d38d22 0x17be322863c824b 0x19da0a9c64502a5 0x1b942e145f98dca) (w 0x183e37086388b87 0x28a308c6e10cf1 0x1b8436240a38dc2 0x173636a85cc8c3b))) (q (q (w 0x17ea2eec6dd0bb9 0x1b7430545fb8dba 0x175e36f85d68c17 0x16da31cc6df0cc5) (w 0x1b342ec45b78d9a 0x178636685e08bb3 0x168231bc6cd0c6d 0x1ac42d145a18d9a)) (q (w 0x169635885a48b47 0x199a2e0c6b10b81 0x1a14036463d8d0a 0x16e632185b880db) (w 0x1230dc6430c35 0x190c02c40058c86 0xe601c801880b3 0x6203cc0790031))))) (q (q (q (q (w 0xb400c46438de2 0xde01b8018805b 0x6201dc03b0031 0x1d400c403d807a) (w 0x1de03b801880eb 0x62322c7330031 0x1d4400c46638e6a 0x19ce3a280188ccf)) (q (w 0x6233bc73d0031 0x1ce400c46798eaa 0x1a163a080188cfb 0x62348c7490031) (w 0x1d9400c46b18eb2 0x1b163b080188d7f 0x62363c7430031 0x1d7400c46c98e9a))) (q (q (w 0x3600680808033 0x202007c00f0101 0x1bd404040118022 0x11601780448103) (w 0x11200ec02f0039 0x21400e4045810a 0x12e012804a803b 0x55a024c0250091)) (q (w 0x6c32141578052 0xb6379802c8c87 0x191201bc025006d 0x1bec33146458df2) (w 0x20637d80808cc7 0x19ca333c71b0ccd 0x1c0c33b46738e1e 0x19e638f86788cef)))) (q (q (q (w 0x1a1233ec6ff0cf9 0x1c4c34846858e0e 0x1ac639186b08d23 0x1b1235fc72f0d7d) (w 0x1c2c36346c58e56 0x1b2638b86c88d8f 0x157a00cc7270031 0x17a365c3cd091a)) (q (w 0xe7c1db83b5068e 0x1b36381876b076f 0x121236ac3bf0485 0x93a36ec03d0076) (w 0x1b7e11580390076 0x11fc24282fb0941 0x1e8c06587de85f7 0x1c004822a8dc3))) (q (q (w 0x1b9622a847c8457 0xc0a378c13301b9 0x4cc06b46f58592 0xe8422c85488e67) (w 0x1e403a84328e6b 0x10c403e842c8e73 0x146403d8432885b 0x10417a443186ea)) (q (w 0x9ec2b9473d8712 0x1d0e222845e8e83 0x1ce622b84550e71 0x12923a2c12f0211) (w 0x260c3f1474989a2 0x259a3a6c7410fca 0xdc417547518896 0x1fcc3a087e28eab))))))) (q (q (q (q (q (q (w 0x1fc1b689a28eb3 0x1fdc3a088308ebb 0x1040d747618fce 0x32c1e4476584ca) (w 0xe1c1c0885692cf 0x10e409e813b1427 0x1e3c41687ab0876 0xc22527c7290ebe)) (q (w 0x8fa1b3c36706e2 0x102440e4a518436 0x95c3d84a538826 0x9843e24a558f5e) (w 0xf1252aca5504b6 0x18e418b4a57872a 0x17c409f4a59907a 0x2976204880894b7))) (q (q (w 0x187252fc4090f99 0x16843324a618886 0x2996221880a94c7 0x1432a4a678c3a) (w 0x29a601a8359058a 0x4fc535c5a50bed 0x4fc46d80d094db 0x236e08b8101020a)) (q (w 0x15a2537c4b90ad1 0x21b415e8349068e 0x1b7c539c05f14e3 0x15142a382270452) (w 0x18743734a758496 0x89c0d04a778e82 0x29ee13e85e294f3 0xb440608a750fb9)))) (q (q (q (w 0x1b9c1e083c50e82 0xe5438b877d0cda 0x21142b44a759012 0xb0c195846494fb) (w 0xcae1ac8a69062e 0x15bc13e835d1079 0xf042e886ed0ae6 0x16742d086650656)) (q (w 0xf841ef8103020a 0x11144068a7d07ea 0x187422184470892 0x1df453a88d70c22) (w 0x1d2c3bd87150e2e 0x1edc0b98809072a 0x1f2c10a8a531026 0x70c26081d486bb))) (q (q (w 0x215415781fb062e 0xf0c15286610b8a 0x4fc46d85f10be6 0x10ec09b832706a2) (w 0x40c33686890872 0xd743f641d58202 0xcac1e043518afe 0xf7c08285a10cca)) (q (w 0x203453e83f507c2 0x110c2238449088a 0x1a5c48385cd0c22 0xe5410a86e90dce) (w 0x20243e5857302e6 0x1c5c3db87150e96 0xd76529877d1026 0x1fb2330c2150c39))))) (q (q (q (q (w 0x140c406435d86ba 0x199622184451016 0xa343ee825313c5 0x26c433285b30c3e) (w 0x1f2c0b98395042a 0x15ea53ac7b71012 0x1544368861d0cca 0x20441ca821504c2)) (q (w 0x29d43db88090f96 0x3400786668ccb 0x1fb253ac7810022 0xd4413a835d0cca) (w 0xd765028a7c86a3 0x8a44f28a730db9 0x21d44dc824b0a8e 0x2622539c0c10ccb))) (q (q (w 0x1c7c3c28a7f86ba 0x11042b784cf14e6 0x29f44154a738886 0x29cc540c72f0f2a) (w 0xfd416886e7088a 0x22c043843c94e7 0xd8444682c49507 0x223601a827d0ade)) (q (w 0x2a161e6848d0ab1 0x2a1e385877306b9 0x29cc540827b0eb2 0xf04373844507ea) (w 0x1d661ca866d078a 0x1b44cc86b309e1 0xd413e856f111a 0x1e541ae882a94e7)))) (q (q (q (w 0xd4c5398a818e5e 0x47c54187590872 0x1a2437383c1078a 0x111c22183950cda) (w 0x1c7c53f4759888a 0x110c22089b90cca 0x7dc23c8a788ccb 0x19942ad824f0496)) (q (w 0x199616883f50182 0x4fc53fc25f13c5 0x13c41c4843d1513 0x1b42e086b30bee) (w 0x15bc5418361111a 0x174448286ed0d0e 0xd413e827f07f2 0x9ec54387e29517))) (q (q (w 0x2a2c33283c4950f 0x111c2218173072a 0xbd2332c445150e 0x1044138a878712) (w 0x207c40087a7090e 0xd7453f86fe9517 0x156c1e883cd1516 0x19c432e89b90aba)) (q (w 0x5cc1ca86650782 0x1662332c4450886 0x2dc1e885d50e6e 0x278c00f825f0aba) (w 0xf8408081050466 0x23643088a810cca 0x5cc10a83950eb2 0x19962228449088e)))))) (q (q (q (q (q (w 0x278c04b825f016d 0x1cde10a83f90466 0xf8421d81011511 0x17042ed85f70e6e) (w 0xd413e856f06c2 0x11822edc11f1506 0x1d660b983f514de 0x278c070825303a9)) (q (w 0xf841ef843b0466 0x2a0c0b98215072a 0xd41e286fd0eb2 0x1a1c30f85d10ba6) (w 0x18742e589e70d26 0x152c33285b30a82 0xd720eac215072a 0x19963d387670dfe))) (q (q (w 0x342544c3d10ab9 0x97c081859d0bbe 0x278c137809704a6 0xf1401a86fd0466) (w 0x188c483860f0782 0x152c47686e90dce 0x111c0b98215072a 0x177e2228a810892)) (q (w 0x177c2d986930eb1 0xcaa2efc215072a 0xd437e810514c6 0xf041e283e107be) (w 0x1b9c34b89070c22 0x111c22183950dd2 0x2a02195c4450892 0x152c222832b0ae6)))) (q (q (q (w 0x24b4136432b82e6 0xf142b986fd1502 0x1b9c31d80351506 0x279c34385d10ba6) (w 0x16cc2a0861d0b9a 0x8541ca854b0656 0x1ef20eac1d50bbe 0x1dac222832b86ba)) (q (w 0x260c3df45df8e06 0x1b9c1ae87bd118a 0x1dac38185df0c3a 0xe5410a81d50f86) (w 0x1bf6082885083ab 0x1c1c222835d0fa1 0x121c3e747598ede 0x15bc4c184e30fa6))) (q (q (w 0x844060824a90a3 0x1ba448385cd078a 0xd742ad87d110a2 0x1dbc383827b0f8a) (w 0x30412587c490a3 0x17341e282110436 0x214447686e9120e 0xe540ea87d70eb2)) (q (w 0x1114544866483ab 0x23b4374862314fe 0x1114540817304ea 0x29fc3d645df8bbe) (w 0x15cc3e181731512 0x16cc30e861f0dce 0x9d41ca82150bbe 0x13ac0e181e88bbf))))) (q (q (q (q (w 0x16841d685bf03fa 0x3243e482d305aa 0x9343cc83cd02f2 0xd7454487d10aba) (w 0x1cfc3b787050e0e 0xfdc0f4c0c10eda 0x4040f441fd87f2 0xf7c21c83e1064e)) (q (w 0x86c11187c503fa 0xf041e282110442 0x241c2e686111396 0x1ba437386eb0dda) (w 0x1f5c3d788ed0eb2 0x75413a83950bbe 0x2064347881483ab 0x7a62b7898309c6))) (q (q (w 0x2a240feca7f0f45 0x7a4374862302e6 0x1e043e6835d102e 0x75440e871b0f72) (w 0x176c1e241d594a6 0x24144e583c103d3 0x1b6446c8611064f 0x9842a786d10d9e)) (q (w 0x21122edc5731052 0x15342b4872b0f22 0x2a0c1b08a7307ea 0x19b434486d10782) (w 0x111422384430a76 0x177e2b9827f0ade 0x153c36783270db1 0xc9e2b9872b04c2)))) (q (q (q (w 0xd743c882610459 0x177c46c8611064e 0x111429d82150bb6 0xd74414432782e6) (w 0xc9a2edc72b0f22 0x176c130854f115e 0x1c0c1954327888a 0xc9e22283270ed6)) (q (w 0x1c6c3c0835d102d 0x294c2228a81064e 0xcae130854e864f 0x187c34381e913cd) (w 0x15042e985d10b66 0xe5430e86e70ae6 0x1f020f4c173042a 0x16cc36781e90a9a))) (q (q (w 0x1f0a0f4c215072a 0x1b3c0f488310656 0x7a610a83950b66 0x177e13f827d10ad) (w 0xcac36888d90459 0x1ee440d817304c2 0x294c10a832703d2 0xf8c15785a083d3)) (q (w 0x47c13e826b075a 0xf041e2857306c2 0x241445682210446 0x1b4436786110c3a) (w 0xe543ac854d1446 0x1cfc3b687d50f9a 0x294c0f487d70e0a 0x20f425f885483d3))))))))) (q (q (q (q (q (q (q (q (w 0x7540f4426b88c2 0x14aa0eac42d06a2 0x5bc2dd41e98402 0x26641fc83f70e6e) (w 0x166432a85d5058a 0x1de41ae4327800a 0xb9a1a8c8010e26 0x1b9c2b744bf86e6)) (q (w 0x112c27188908cab 0x1a3e13d82408ccb 0x266238dc44b13a5 0x260c407473791ca) (w 0x40c41f4759901a 0x191a081c39d0736 0x5bc116464f8c9e 0xfdc1c184388f03))) (q (q (w 0x22462e2864690a3 0x5fe0c1817f107d 0x1146228839b0c39 0x1e0e3c1875310ad) (w 0x23961c484d30a45 0x24b62a788af0e81 0x275e25d838913ad 0x118c41e833510a9)) (q (w 0x29ce1ce85a094c7 0x1e0253fc4d91085 0x2a2e1308781842a 0x20fa377c5ef0ddd) (w 0xd2402f4a8d889e 0xe7c1ff89e50772 0x2a460538744951f 0x17c4368a9387e2)))) (q (q (q (w 0x2794508ca11151e 0x2a3e1ff8569073e 0x3fc47686ef04dd 0xffc4df89291372) (w 0x26e61b689ec8ddf 0x1bbe10a86ef151d 0x20344dfc85914f9 0x5cc490880f12e2)) (q (w 0x1edc20987170efa 0x2a3c40946ef8dde 0xfea377c6ef0f2a 0x752341c0590d06) (w 0x5cc4f146ef8dde 0x11960b9846492e3 0x2a560b9888313c5 0x9ae22284eb04d5))) (q (q (w 0x110c4d584ef14c5 0xe1c2914a6382e6 0x98454a4a978986 0x2a663e18831152b) (w 0xea54dc04105ed 0x284a54ec011001a 0x2a7e29285230402 0x9ba550c5cf0871)) (q (w 0xab430e4aa3813a 0x2a962228828855b 0x2160428089035d 0x2a8e10a8aa30b39) (w 0x29ea34cc5b30d31 0x5740e54a7b84fe 0x2aa620986a2954f 0xf0243dc44910f5))))) (q (q (q (q (w 0x134c3e94aab86c2 0x13643e74aad8fa2 0x11143e84aaf8fa6 0x2ace50984389563) (w 0xffc2b4839f1421 0x1bbc383876f0f96 0x105c55041d583aa 0x234e21288d28ddf)) (q (w 0x280a508c8630b95 0x4fc21e4a03827e 0x2ad620b8aa18b9e 0x20f2441c8831515) (w 0x1ba434585f31542 0x2642f681069543 0x8543c0822f0b4a 0x20f420b8aa08bdb))) (q (q (w 0x1b4446c878110aa 0x2741e24aa18aa2 0x283c3af4ab78732 0x2a82507c0350062) (w 0xf12550c27d04fe 0x10f255cc09b012e 0x138c4114abb86fa 0xf0404f80d0957b)) (q (w 0x22dc384409f8792 0x2afe00786c4916f 0xbd2560c00f0ced 0x41a561c37d05aa) (w 0x203a04ec11d013a 0x296a083c80b09b2 0x1bbc21d85c5021a 0x45c09f410d9506)))) (q (q (q (w 0x440078684823b 0xe3a52dc76f001a 0x86c34743398672 0x4fc1988a6a8d1f) (w 0x20f2198c43b0872 0x220a562c27f04fa 0x2c44b7488384c2 0x9c40de84b0958f)) (q (w 0x10ec09f810b108a 0x114c10a863b0d16 0x171440585eb0be2 0x1d6426f84d90a9e) (w 0x20441308595101e 0x1df438b877b0e96 0x15bc13f827d099e 0x1edc0ea84130ae6))) (q (q (w 0x251610a89448eb3 0x2aca564c1690461 0x203c46c89cb128a 0x220c2ca86d10db2) (w 0x1dec3a588111276 0x9f413f825f0e2a 0x1d6420987b70ae6 0xe24446475983aa)) (q (w 0x272c1e0843d0562 0x189c48285b31567 0x13642b9827f0c3e 0x284c21e46278ade) (w 0x2a2c51e8acb827e 0x1b642fb88d91396 0x137c2a785c10da2 0x20441308595101e)))))) (q (q (q (q (q (w 0x85438a877b0e96 0x15cc13e827f0ade 0xcdc1998464959b 0x20f4568c855159f) (w 0x235c46c84df128a 0x220c2ca86d1101e 0x1dec3a588111276 0x15bc566825f0e2a)) (q (w 0x2b362b9827d04fe 0x1b6430e89051565 0x15cc13f86d10d9e 0x1eda559c56f09b2) (w 0x7543ac8413159a 0x436086822e8eb3 0x15cc13e827f042a 0x28f610a8a3c959b))) (q (q (w 0x1f92563cac70769 0x2a1c3a34ad38b2a 0x1d6a543c035005e 0x17dc5654ad58b2a) (w 0x2b3656685c1147a 0x9fc10a8a3d0219 0x2b32086c57304fa 0x137c2b9827d04fe)) (q (w 0x29c05d4acd8ade 0x298c13584f095af 0x9ae03686b302e6 0x23741e480e112dd) (w 0x15bc10a826b06c2 0x235c441827d04fe 0x251444b86cf120a 0x2a0c13086d111b2)))) (q (q (q (w 0x15cc49d86d91396 0x2b4421c426b95aa 0x9f413f8a13158a 0x2a0c56644f19506) (w 0x23644e588971516 0x283c2a786d10db2 0x5cc0d646b384c2 0x137c278802f0066)) (q (w 0x235c441856f0ae6 0x1b644e586d70c0e 0x1b4446c8945112e 0xbe13582611276) (w 0x4fc2f885dd013d 0x9ae2b7836111ba 0x4fc21e832f0875 0x2a8413585c10bee))) (q (q (w 0x272c44b810d1506 0x1b642f588d9120a 0x1d0419586d10d9e 0x2b54130827d04fe) (w 0x17042fb410d8ae6 0x104c017810c84d7 0x75401786b303aa 0x67417d402f8826)) (q (w 0x12dc56b81cb0d9a 0x89c33b831f07e2 0xe7c1ff85490452 0x4362ca842d08a6) (w 0xc7c05682270ced 0xffc1f489290a92 0x31443d40ad873e 0x2b141ca861d078a))))) (q (q (q (q (w 0x1b442b9856f09be 0x1c043b486cf120a 0x43405687b90e76 0x133c10a80df1276) (w 0x1eec22987410f62 0x260c3de856f09b2 0x4360ea85950f7e 0x10cc195c12f07e1)) (q (w 0x19dc278c75d063e 0xffc2a48229044e 0x1ace2168453073e 0x4fc08583f907c1) (w 0x9fc3688ab30c22 0x1ee42a683950ae6 0x114c08686b3015a 0x1ef42e087bb0bee))) (q (q (w 0x1efc4c184df09b2 0x1da439d87b10b2a 0x1d6410a81d5005e 0x15cc13e827f0e82) (w 0xbe209856f099e 0x2b5c0ce82fb076d 0xc7c25b83f10396 0x152411482270dba)) (q (w 0x10b4229839f07fe 0xc7c36e40ad8b2a 0x15241f48229044e 0x42e229839f07fe) (w 0xac444683291535 0x173430883c107be 0x1a2c344865b120e 0x284c42a83f7149e)))) (q (q (q (w 0x1364394827d04fe 0x15bc41684df158a 0x37c2b9875f0f1e 0x189c4a2410d872a) (w 0x6ba17dc215027a 0x181c48283c501c6 0x1e04312861f0c4e 0xbec086816f0406)) (q (w 0x20b43c78215072a 0x2b4085881b04be 0x1cac3e084cf01be 0x208c4c188290f22) (w 0x7542ca882d09b2 0x1b72071c7610ade 0x1524114822709e2 0x114c1cf83ff0216))) (q (q (w 0xf140828a7a8217 0xfdc483861107c2 0x2b2c42a868b0d12 0x9f42e085f7158a) (w 0x9c2086c39504fe 0x12c433f81bd0bde 0xfe4080884507c2 0x18441f142fb842a)) (q (w 0x41455c83170cda 0x5bc11980b70006 0x854086862700ae 0x18e42eb89830e82) (w 0x17dc09f8395158a 0x9f42b784df0b82 0x1b12082c57304fe 0xec41148227058e))))))) (q (q (q (q (q (q (w 0x66c362410d8a92 0xe5417d810482df 0x114c071810b1036 0x260c26c88291046) (w 0x1e3c3b08595105a 0x1ca439587910ebe 0x15bc267802f0f82 0xbe3ac81d50826)) (q (w 0x1522071c10107c1 0x17a082c22708b6 0xffc1cf83e90636 0x293c567868285f7) (w 0xc5e3c7872904fa 0x293c21e83870d05 0x1e3c39480670276 0x17b2033c82d01be))) (q (q (w 0xc5c02f826f064a 0x1e3c3c88729042a 0x9ec42f43178f02 0x1a5c0338316876f) (w 0x1bb44e586e70c1e 0x37c1cf83ff13ca 0x1ba43118781128a 0xf743e0825f0b2a)) (q (w 0x19e0ea802f11ce 0x133c269810b1051 0xc5e1cf83ff13ca 0x85451e898f045d) (w 0x1bb44e586e90c46 0xcc419b868289e3 0x2e439c4331953e 0x27941e783b5021a)))) (q (q (q (w 0x2664087843c8b83 0x1e44f645d78712 0xbec05c82c708ae 0xed41d8810d07d2) (w 0xffc4f283cf0b82 0x1a0a2e0c791073e 0x148c10183370bae 0x20141c489990a56)) (q (w 0xf7441683170b82 0xc5e3c787290f82 0xf2219bc3cf158d 0x13c4198843d022e) (w 0x272c37586bd120e 0x1ba431187810dda 0xcdc402838905b2 0xf743748623042a))) (q (q (w 0x1e3c3af8729073e 0x228c1d843378f56 0x6a423845c1879e 0x20141c482d90a56) (w 0x208c26c83370b82 0x1ba44c88697062e 0x1bb44e586eb0d7a 0x19c3d583ff073e)) (q (w 0x239c3e08595105a 0x9aa0d4c1d5005e 0x13c41988acb09be 0x272c37586bd019e) (w 0x188c12987810dda 0x90411f81810dd2 0x6a43f3827b04a6 0x1e3c0338595105a))))) (q (q (q (q (w 0x239c3e087290ebe 0x1ba4317821503aa 0xba033c3dd005e 0x2b242cc41a991ce) (w 0xfdc21e85bb01c2 0x1ba43118a4f1426 0x1d7c39486ed1396 0x20b412f80df0f1e)) (q (w 0x5a40bd81aa81c3 0x3840358201064e 0xf0406280c90562 0x8541ca83c50c3a) (w 0x272c48386050dce 0x1e3c3af87290dda 0x188c12f8781128a 0x206c233882d0dd2))) (q (q (w 0xe1c295406b8f82 0x3842cc82010b76 0x314064844f089a 0x1b9c1ca83c50c3a) (w 0x1bac35e86e9120e 0x20b43c7875f0e52 0x25143c0882d09b2 0x854374862304be)) (q (w 0x7542ca806b1046 0x29aa035c81b0f82 0x10e408b813f070e 0x1a450140e18876) (w 0x1bb44e586e9120e 0xe2408e843c82d3 0x17cc3288169058a 0x13c407083f710aa)))) (q (q (q (w 0x1bb44e586230f02 0x241c1ca83c1078a 0x5bc12640e18dd2 0x4762a383a30742) (w 0x2a8a086c3cf0219 0x1714068827d0002 0x4fc2f885f30bba 0x175c16a843d022e)) (q (w 0x281408688050712 0x38412987e7023a 0xf141e080c10562 0x272c30786e9120e) (w 0x1e4439587290dda 0x119c3d5878f0ebe 0x8541ca861d0882 0xfe407140018dce))) (q (q (w 0x20b4000881a81a3 0x7542ca806b0f82 0x1b9c1ca8a608003 0x206c0008823042a) (w 0x104c01780670352 0x447388108003 0xcac1f44001805e 0x7542c98000805f)) (q (w 0x19e09d88568003 0x2662035c43d10a2 0x17e434340e187ea 0x43615882c481c7) (w 0x2a1a08ec3950c39 0xf240b4c6710cba 0x2a0c4ec843c82df 0x6a61cb83c082f7)))))) (q (q (q (q (q (w 0x13b416b86691111 0x9ae1cf8a528357 0xac61cf83ff0769 0x6a216bc0011531) (w 0xcd4291431785a6 0x164c16b4327870e 0x43c0bd42d783aa 0x10f413f827d09be)) (q (w 0x1f5a0bdc5730ade 0xee2195c2d70826 0xffc198c3ed15ae 0xcac0bd43358f9a) (w 0x1b3c456873f0fae 0xb5c2a686d91396 0x5ec209899c82f7 0x113e0b88a18866f))) (q (q (w 0xfe41fb8855098a 0x192405682fb0f9a 0x137c3e8883d0f9e 0x9fc13e84cf09b2) (w 0x15cc2b789830f8a 0x1dbc38287070e82 0x1f4c3eb876d0e7e 0xb5c0ea87af0b2a)) (q (w 0x1b3c45686d111ae 0x2b616b87d70826 0x192417dc44f10a9 0x2b141c3851f027a) (w 0x15cc2b784390876 0x22b437786d111ae 0x104c36c89cb0d9e 0x1c143eb80df015a)))) (q (q (q (w 0x16543e9876d0e7e 0x2b616b81d50f5e 0xcbc28f83f905f5 0x42c0bd86490f9a) (w 0x137c3e8883d0f9e 0x9fc13e84cf09b2 0x15cc2b789830f8a 0x1c14383832b0e82)) (q (w 0x1f4c3eb876d0e7e 0x7543ea87af0b2a 0x1b3c45686d111ae 0x3420bdc2d7015a) (w 0x10ec3e689d9072a 0x137c3e887cf0216 0x9fc13e84cf09b2 0x15cc2b789830f8a))) (q (q (w 0x1db439f87070e82 0x2b40bd84130fae 0x1b6430888ad1396 0x1f4c3eb86d10d9e) (w 0x153416b81d50b2a 0xb2a056c2d70faa 0x1f3a085c2b50676 0x133c26c87d11206)) (q (w 0xcd20bdc56f1306 0x5ec203840d04d6 0x2a6c17a82bf05a2 0xe243eb80df0082) (w 0x1f4c2508389066e 0xbb43eb81d50b2a 0x1b3c45686d70cba 0x1f543d780ad0a9a))))) (q (q (q (q (w 0x164c16b87cb05ae 0x80c29640ad83aa 0x11ac29d83c082f7 0x16ca17dc2d904d7) (w 0x5cc042432b888a 0xcbe2708570810b 0x224295433584fa 0x1af429143378116)) (q (w 0x113e43085ca8677 0x2554278c5e51305 0x17060b989168a3f 0x177615c836b05cd) (w 0x17022f2c87b0b65 0xb5448445ed8d2e 0x219c11745ef89be 0x17de1cb861c8be3))) (q (q (w 0xeea2fcc2bf0761 0xe2302c0270056 0x268a313c00f0022 0x112c42946698a8a) (w 0x1a0e0cc81b68cff 0x1ace12081e30485 0x1ac2366c1231079 0x1872377c45508ae)) (q (w 0x35a39cc449042e 0x5e4124824d052a 0x113c22f473f88de 0x1d8619480428eb3) (w 0x188c230853d0459 0x113c2e047818d2e 0x235c35c444f888a 0x1e060b9878090a7)))) (q (q (q (w 0x219e29188a70a9d 0x20fa441c41112cd 0xbd2446c2dd05be 0x2784237489791ea) (w 0x255a46ec3c71147 0x2a3c33348f582ea 0x17442d683950d92 0x1c06582410c66)) (q (w 0x240e37d800b0012 0x940a080d501e9 0xdb41f84909804e 0x151c4f28716922f) (w 0x268e146822a92af 0x1cbc4f2c5850afe 0x1c5a501c4070826 0x15f41ba842f07fe))) (q (q (w 0x255c4f285851346 0xf344ea8712940b 0x199c202839513ee 0x17433c8a050856) (w 0x255c4f28a030a8e 0x16144d1857d099e 0x101600380090016 0x8ac2ad8479049d)) (q (w 0x101428780810266 0x16144d1857d06ea 0x140c2be440593ca 0x64227867693ab) (w 0x240038487091e 0x1a0c00049e58016 0x1c3c334872313ca 0xdac1b9822b0d0a)))))))) (q (q (q (q (q (q (q (w 0xa417382e900fe 0x10143978211004a 0x255c1ff8667072a 0xba6003800b0012) (w 0x164426787370031 0x24003855b08fa 0xdae50185450016 0xb0c06481e714b1)) (q (w 0xf7c476856f1306 0x22b454d8965078a 0x1a1c32d89070c22 0x17bc020868b0d12) (w 0x6433b83891332 0x1c1b58487091e 0x1be4379800b0012 0x12ba1b5c3951406))) (q (q (w 0x138c3588373898e 0x26642b78727099e 0x15140058009000e 0x1a2c37483df061a) (w 0x24d433689070c22 0xe54174836b0cf2 0xf4433387130cfa 0x255c1fa83ff079a)) (q (w 0x1c004800b1406 0x22d438b84050e5e 0xdae4e6872e85d3 0x199a1efc20d0375) (w 0x1c1dc83ff081a 0xac013800b0012 0x5cc4bc44058a8e 0xba42a686c48b23)))) (q (q (q (w 0x17be0058009000e 0xf7e012802907bd 0x2272344c44512f1 0xe5433e85b304c6) (w 0x10ac099866701ea 0x204391844b0252 0x140427f84f70cf2 0x942be857f09f2)) (q (w 0xba436286850422 0x9c003800b0012 0x75438747279346 0x9d409b82a5041a) (w 0x22b44e585730876 0x10142a686cf0db2 0x9c2a383b907ea 0x1cbc17486c50056))) (q (q (w 0x2c00386c90e4e 0x4f421f41d58012 0x1cde1ca883a8e4f 0x8aa0eac59503a9) (w 0x95c383422b846e 0x654144824e913b 0xdb41f2832092cb 0x16821f2c00b00ba)) (q (w 0x105c2b7497982da 0x140c38f49e589be 0x1c22284430d62 0x28224fbc00b0012) (w 0x268c2be4a0384fe 0x12443484a058b12 0x1c7c20288ef1332 0x1cbc05684d90d92))))) (q (q (q (q (w 0x75400c8545140a 0x1c11586c70e1e 0x1b644e5800b0012 0x133c4ab83f50bde) (w 0x22b44af872e880b 0x281620285ef0d9e 0x72c25d84b50d61 0x159c0fd820b0a4a)) (q (w 0x75400c8545054a 0x162420286d70d7a 0x10ec09b83e51346 0x1b1c50289cd080e) (w 0x1c00580090456 0x1b644e5895707ea 0x7b410741d58bde 0x75454a86768457))) (q (q (w 0xba436286850e1e 0x7560058009000e 0xba6268844b132d 0x1c0c29281fb0365) (w 0xa42e682e90d76 0xba625d844b004a 0xfcc1f2c3950ccd 0xe4c0058009000e)) (q (w 0x1c3c41a821b05d2 0xdd4267870b0df6 0x1c33c801906de 0x2c00487230346) (w 0x142427f805d0a1a 0x86c339405d8102 0xfce0058009000e 0x1522202c2530e0d)))) (q (q (q (w 0x1bee0ea85ef8726 0x19e400c82e90e15 0x133c00580070012 0x2422e86fb07e6) (w 0x7dc005850b0e46 0x1c2c02e85010a1e 0xba62d986ce80bb 0x24003842b07c9)) (q (w 0xa4433543e58016 0x3d21f2c05d07ca 0x1c8a07ac027004a 0x13e42818019089e) (w 0x1a1410981850e3e 0xfce00480070016 0x11ac335c2d90e25 0x6dc33c849913ee))) (q (q (w 0x5e41f987031192 0x1a1410982550486 0x2c00480070052 0x32c2c684cf004a) (w 0x19c433a88630c6a 0x4a407a867d0b5a 0x16342bf84070266 0xa440058009000e)) (q (w 0x16d402280e887e7 0x61444685c50166 0x90c1e3841105da 0x32c2d683db0d66) (w 0x1be4379801b01be 0x1c36282570426 0x241442780090016 0x1bce36c85e90d9e)))))) (q (q (q (q (q (w 0x11ac238844d10c9 0xbec16c8411078e 0x1bcc37f83cf0e26 0x218c37c801b131a) (w 0x154c36789050dae 0x2400386c504ae 0x110430e401b8016 0x1b4410981d50a92)) (q (w 0x1c36282570aa6 0x62379c00b0012 0x1c4c27c84b912d6 0xeac1e7871f0ad2) (w 0x50407b85890036 0x16b41e286ff0182 0x1bcc1cf86670812 0x44c2678027004a))) (q (q (w 0x1b3c48286d70d7a 0xfcc36282570aa6 0x1c5c0058009000e 0x1c1c385805d07ca) (w 0x17606783c48037 0x3d207bc01b0ac5 0x9d448186ff052e 0x84c2c484070afa)) (q (w 0x24003800b0d0a 0x6c07b80070de2 0x111441d43ab8e16 0x68c14d81b287cb) (w 0x23240128029051e 0x3d42c484050e06 0x2c34282550dfe 0xeac44e872b0012)))) (q (q (q (w 0x3dc00386f10e16 0x6e00d85890afa 0xc5207ac58d0af9 0x50406e40f78552) (w 0x9400380fd01f2 0x104c4814315804e 0xeae387827b0436 0x1c5a1f9c44313cd)) (q (w 0xc5637f831507a2 0x1a1418a82550755 0x6c397870b0b26 0xc5600380090016) (w 0x95c397827b03d5 0x24003800b0d0a 0x1c004800b0d8a 0x1c2c00d870f062a))) (q (q (w 0x7ae1cf83b88037 0xac013831587fe 0x1b3c42789428757 0x4842b944058aa2) (w 0x1212090c2830482 0x12541ef46f1833e 0x1be620485ac8de7 0x24d237dc4430cf1)) (q (w 0xb541e04707927e 0xd7c235470b884a 0x20d626784828e47 0x53e0a781470459) (w 0x94244ec58f1295 0xf9c190490382f2 0x24fe0fa81a087cf 0x250e08c811b0ae5))))) (q (q (q (q (w 0x255e1f48375095d 0x9d414688ed0e5d 0x1a0a4cbc01b131b 0x6c0128029091e) (w 0x268e1ba80808d07 0x1cfa4fbc5931511 0x1364338872f10c6 0xe5420489cf0782)) (q (w 0x1c4c16c83ab0cce 0x6c0ea88b5079a 0x27dc00480070016 0x1bcc33c80190886) (w 0x97c38186838d06 0x1c34289f70cfa 0x6da379c00b0012 0x1c4c24d82d913ba))) (q (q (w 0x119c0128029079e 0x2474397473f8886 0xfd421d84070826 0x9407e8605026e) (w 0x98c37f801b004e 0x1b2437986c50d0a 0x273e003800b0012 0x1cfc389820d1291)) (q (w 0x218c4e589cf079e 0x110c2a686d70db2 0x98438180250052 0x1b1434282630dfe) (w 0x2400386c90de6 0x239c4cb49498016 0x1c0c00d81d5142e 0x1bcc362868504c2)))) (q (q (q (w 0x2c00480070d92 0xa8c39f80fc939f 0x1cfe0138025041a 0xb6421f8a210d21) (w 0x3f4302813707ea 0x1b644e5802b004e 0x6cc0bc846f05a2 0x98c37f89490e7e)) (q (w 0x1c0c22180250052 0x1b5c431868504c2 0x1b144e786790a9a 0x2400386c90de6) (w 0xf3c33540278016 0x6cc0bc846f004e 0x252436b88630e7e 0x273c33c84430a9a))) (q (q (w 0x98438180250052 0x1b1434282630dfe 0x2400386c90de6 0x10241e240278016) (w 0x161c2bf402b872a 0x19ae20e83c48c0b 0x2400389e30ce5 0x2c00486850016)) (q (w 0x111c23146f3800e 0x5cc37946ff8582 0x2c00480070d0a 0x9c2aa86d111b2) (w 0x19e416c86088de7 0x1c0c0db819902f2 0x2400380290de6 0x9c00d80250016))))))) (q (q (q (q (q (w 0x227c39546f38e26 0x1c34146f38de6 0x35a341c00b0012 0x1c0e124824d0516) (w 0x1cfe00d81d5000e 0x6841528487041d 0x35c123807b024e 0x49e00d8009000e)) (q (w 0x92c387828d05ad 0x155c341873f024e 0x1a1436489f7116a 0x7540058009000e) (w 0x92a093c6f30036 0x6c0ea81a1931a 0x9c2aa86cf115a 0x2400381270d8a))) (q (q (w 0xe5433542478016 0x19ac1d586668cd7 0x1a0e0058009000e 0x126a1b5c01b06d6) (w 0x15fc2c1858f08f2 0x304399836a8e7f 0x15543678905048e 0x1c09386c5004e)) (q (w 0x1cfa123c00b0012 0x1c7a1b5c01b051a 0x10a45068081033a 0x1c4c1b5801b080e) (w 0x2c00480070d8a 0xa34124802b0cce 0x24140ea86830e5e 0x9c37985550d9e)))) (q (q (q (w 0x2400381270d8a 0x91c00d89090016 0x20406081a08103 0x1b3c456801b03aa) (w 0x1c09386c50aaa 0x1c5c013800b0012 0x199c1d586c88103 0x265c12580c10cd6)) (q (w 0x2c00d81d50e5e 0x268a093c009000e 0x1624124857d03ee 0x6c0ea828d139a) (w 0x6c48481270343 0x1c06b824a824f 0x92a123c01b03aa 0xa344e681a10266))) (q (q (w 0x1c5a0d0c01b03aa 0xa2c12580c10d06 0x684397801b03aa 0x64458867883ab) (w 0x1c3c05684970922 0x49c0ea824704ea 0x155436788ad120a 0x1c0058081004e)) (q (w 0x49e0d0872f0012 0x1cac24c80ad0ce5 0x1c0058081024e 0x19e2040c1a10012) (w 0x6640bc801911e2 0x1c01481b707be 0x6c012800b0012 0x1b5c431870f015a))))) (w 0x20444f86c50aa2 0x2400381a10e5e 0x3c0270016 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144006672852148277),(2,15089733908562725355524),(3,133),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(14,145138219417609),(21,22951976982),(22,106663500726279),(23,990912328639266975),(27,106663500726409),(28,873787398286360708),(29,873790147803627652),(30,896322989347455108),(33,1459208065542299714),(34,145140367032329),(36,92369178460297),(37,109961364504713),(44,15089778950057228369924),(46,1540282755110592543),(51,12961514535936590303646308439838212100),(53,32154084280180270561156870592750759830465087062020),(54,14942214005766452543494),(58,873787398823231620),(59,873794545850138756),(60,932351786366419076),(66,1333096279584350225),(78,1270064574820999191),(79,103373414390132628451999768),(81,126033542186047456325828627),(86,17047027771),(87,128658296758419),(91,1243008891927830546),(93,10201768082),(94,14228299922),(95,14228324501),(104,12765570287405265018909),(107,86871620378770),(108,100065759912082),(109,1810577),(110,100066162565266),(112,1585388572453355593),(113,2892123),(114,1677910021),(122,140204444598462),(123,12175256455500821782597),(129,15121652085187000624538223610226065412),(130,129206710624419),(131,1080990368634232943),(133,13624737989),(134,12027736557651680100423),(138,140197464318009),(142,229254751805490),(144,115463853326510728799469599),(146,129660762420795607546544150),(159,1297054836638056472),(161,10805821592),(167,1387139475112779811),(169,130869835760325128897200163),(171,1400997),(178,8338730055519884828711),(180,188579666862087),(183,7379206587923457818631),(187,1351842),(189,13577312604387119833129),(191,17115392637100354808231985657279463428),(198,10846928735012546469922),(199,10847144907794660253730),(207,819750800968704162),(209,1035927981531652258),(212,188022797156419),(213,4685936919366223913033),(216,3219739),(244,13577312605486631477289),(245,990912328840544404),(254,762636956265178801441199169572),(258,1369121227842879528),(259,1369155862660497452),(260,1369155862660481064),(263,131953275027624),(274,120894722026998438381764626),(277,131957435801768),(282,128657424294033),(309,13209409048328652177478),(322,193137688850243785514731831302),(342,1878046129221296178),(344,120411020501140),(354,12027736546106405347394),(357,112163609419970),(358,116561655931074),(359,116561924366530),(363,139649251500085),(368,9408915964909761839248),(371,113263121064130),(372,207264519176242),(373,126457663250626),(375,128657424261157),(381,13209409048328652177481),(394,120410819035284),(395,188022797180995),(403,1657386792661917765),(405,227056332455986),(407,1720444884227702831),(408,67103500542409781875867800),(410,1720444884227678255),(411,202317723713553),(412,114912791191752),(413,1914091971422290000),(424,1153038616017846344),(430,1153050711518478468),(435,8560293671679284551816),(436,9445818463007429746864),(441,1085498367852429514),(453,1153061708111864030),(455,114912791199944),(456,131955422773452),(468,119860996235427),(470,14610172612439680614406),(471,106664910282897),(475,93696436758871651297673241),(491,140203907711196),(498,544994384287301682),(499,8228198229659224727746),(505,463922444169166898),(514,4464364297656769757209),(534,17047478490),(536,1144046262788341983),(551,4169446090902021226537),(552,1878059874593038386),(562,1603340845535633449),(570,3615985221895981555737),(596,7343049350197241128486661276581930),(607,131405062922434),(632,1607854893543809118),(653,210019539738718),(655,572019282264440900),(672,235302065684530),(688,1153058408301666473),(689,17114710238),(712,4464598508477295796265),(716,14351864145614343290884),(717,66527702040644),(718,14499438098204019703812),(719,14967087249),(720,14647012050793696116740),(721,14794586003383372529668),(722,14794631044877875544068),(723,15089787958356128956422),(724,140203907702929),(725,197370860912734),(726,1540282755110592537),(727,3514697),(728,3547433),(729,227055728476210),(731,3252489),(732,3350793),(733,14315015698961427202052),(734,188181697009966716149051817988),(735,14610163604140780027908),(736,1603343596931948585),(737,124824616366432827151122451),(738,14351918195407746891782),(739,122058072793214),(740,12013781147),(741,233103042428978),(742,231453774987314),(743,210015244394575),(744,3514711),(745,3514715),(747,1585329197550215197),(748,3252501),(749,1153057858343862378),(750,13624737991),(751,21103076649220553042591711637287256068),(752,3252503),(753,1582161660512826952449269436645382),(754,124836090385375056439066628),(755,3449113),(756,3514649),(757,3449209),(758,1896077572711030825),(759,15168061523),(760,1697887849401434132),(763,229254751608882),(764,990910679573217349),(765,3186983),(767,3252519),(770,140203907596478),(771,3481897),(772,544992184458739750),(773,3186987),(775,3416379),(776,3416411),(778,1616854396015837257),(781,3350833),(782,229254751731762),(784,792726454156722215),(785,3449141),(787,62266099888742817472839812),(788,3547445),(789,153826075057111709574152350216366183202820),(791,3449143),(792,2941239),(794,3547447),(795,3252537),(796,3219787),(798,3318091),(799,495455339551440964),(801,106663500726277),(802,106663500726289),(804,3219781),(805,3252549),(807,2679109),(809,12013756561),(810,228706942304350),(813,3449161),(814,3481929),(815,19932323896),(816,1878054926186668085),(817,106663500726417),(818,4685954936513512489010),(819,981891382267494490),(820,8781708636060866953378),(821,188025011920918),(823,13135135742100748836977),(825,106663500726330),(827,873790697559441448),(828,1035934577795940454),(830,873787398353469464),(831,1612350796187099174),(834,106663500726324),(836,544994935720837156),(839,11437553315291949621270),(840,900826588974825544),(842,229255422992420),(843,3449189),(844,486442641329111076),(847,1153044112905470111),(849,1720444884228038750),(850,207266465562718),(852,3383659),(853,3416427),(855,3481963),(856,1053948976305422442),(857,11437233557518980341782),(862,3481969),(863,1144020968852832382),(865,2810167),(866,1116999371088609400),(867,873798394140835894),(868,116561252991122),(869,136904701550793),(870,118478235554923072574324742),(873,1022396838529867887),(874,93694813499436360385576998),(878,71939609680752668994322564),(879,7158192482945669939332),(880,981884784526180375),(881,3137905),(882,1071984270166769859),(887,1053969321632612458),(888,589329282504743889796995547298),(890,65289853509026811628535944),(892,1540281105843150873),(893,1035934577795940451),(894,123875410563966681466545386598760192196612),(895,195717969240100),(897,824256599484989586),(899,1697913690676412489),(901,1540300897052647497),(902,8117540287063797637321),(904,132507057127556),(909,4058765638007387734089),(913,13208364209366475989071),(915,1585317651738239001),(922,129206912049330),(923,544989437088956466),(924,229253677752355),(926,12101573059248231096345),(928,1720444882952609847),(929,195720318378052),(930,14966546578),(932,109411956125732189210689610),(934,115461271264294843655635003),(936,1612358492768493606),(938,126458804101314),(940,486442641329258546),(942,8781708649257959547042),(944,1459207515786485826),(946,89464975092337560468619289),(960,1896074820509409321),(961,4665206772184756009858194104090628),(1049,13691478165),(1050,1044962120431878255),(1051,8560329690579088072873),(1052,1071986469458452675),(1053,544989436484976690),(1054,14462598659850004201478),(1055,1582191371073917402547305542893572),(1056,2089281327771555914135819929124868),(1057,1720444884026351671),(1058,130307899654276),(1059,136904902910097),(1060,3375225),(1061,2941049),(1062,2809977),(1063,3383607),(1064,1585318751988457545),(1065,3023205),(1066,14499483139698522718212),(1067,1582216129875072045039775274549252),(1068,121510732890244),(1069,1040432130579267729),(1070,129208120131762),(1071,11437260579666835947545),(1072,3481957),(1073,3481959),(1074,255039224581488759049312927748),(1075,4464621033075992297528),(1076,3088741),(1077,140203907596495),(1078,17181548747),(1079,1630363545428901930),(1080,1076469725167599760),(1081,1630365194897940522),(1082,1040435979809480854),(1083,2711877),(1084,1342104578082299938),(1085,1769969080590188548),(1086,195720318345252),(1087,3383655),(1088,255045269358160792482652389396),(1089,1540274507968077849),(1090,1148550411701772433),(1091,188023401308239),(1092,1720444883556876367),(1093,3252551),(1094,2089263990565602016948735816286212),(1095,16712081640),(1096,11990734953972924284934),(1097,3137879),(1098,13209409044480025837647),(1099,1616836251590639624),(1100,17114693852),(1101,17114562669),(1102,140203907727543),(1103,2040040),(1104,17248166000),(1105,1544791303614152742),(1106,66527366152197),(1107,3088753),(1108,23958855736),(1109,3088743),(1110,3383679),(1111,3137913),(1112,4686017992406457630776),(1113,2924853),(1114,2040024),(1115,100063678734341),(1116,572023680512278584),(1117,544966344794587172),(1118,210015244476478),(1119,4058747620859293802546),(1120,17114800360),(1121,11400340061674174447624),(1122,132505446514820),(1123,1153061708514517182),(1124,140754200354985),(1125,1724940787072729136),(1126,1153054008510062752),(1127,227057674731582),(1128,1720444884227965007),(1129,1720563082667376719),(1130,23891599365),(1131,3416421),(1132,3416373),(1133,27505239355246035083657239),(1134,3800470677032324612118),(1135,1612398075388420194),(1136,3088737),(1137,927846537807249552),(1138,13577375657532561645641),(1139,3137657),(1140,23892639749),(1141,1153061707843354831),(1142,25636626494),(1143,8781695141208057634985),(1144,1612358493171146790),(1145,196819494158374),(1146,1603340848152879149),(1147,196819964190790),(1148,1612358493171146822),(1149,1585329197550215200),(1150,25637150847),(1151,1612349146651181129),(1152,1612350796187099209),(1153,855784546460942375),(1154,3383639),(1155,3449175),(1157,210015244214327),(1158,3448953),(1159,69827109306430),(1160,12818833529),(1161,12654745688531666354198),(1162,2924665),(1163,8228238769203099328666),(1164,8892402627248079315110),(1165,8781695141208057831625),(1166,140754602934455),(1167,1153051261676945540),(1168,132505849168004),(1169,121510263562434),(1170,8560329682332281020552),(1171,1117025214779031651),(1172,999920078253891738),(1173,14228742341),(1174,4686017981958144327735),(1175,140204444147857),(1176,140754602025055),(1177,9445881463366983557173),(1178,1540287703718445129),(1179,70428452293617451054604313),(1180,8560329661437868187673),(1181,206716306628633),(1182,25234964625),(1183,1035932928931324066),(1184,9731219507),(1185,210015244001311),(1186,11363460092572981239833),(1187,1612380482732572745),(1189,140754603065527),(1190,1603343596932317252),(1191,11437260579666835972118),(1192,188029843685398),(1193,762619426877958140727797415986),(1194,195720653922372),(1195,584378731273521082861757259978),(1196,1148554810352263313),(1197,136903761928337),(1198,9731121189),(1199,25636626542),(1200,990912328639266911),(1201,14351940706808008589316),(1202,100617059377302),(1203,1540282754305286169),(1204,127554691563665),(1205,1657386792662171721),(1206,210015244656747),(1207,11363446580124630458388),(1208,1387141124581662761),(1209,13208440772759500111942),(1210,13135230329793323671697),(1211,120410684506267),(1212,119988322805680797674160132),(1213,196819964190793),(1214,66527702040612),(1215,1585318751249883161),(1216,7969714098256009560088),(1217,1720444884228071518),(1218,1121523313090568337),(1219,8560325194677250179217),(1220,15705358435),(1221,196819964190758),(1223,1585318752055173141),(1224,3449191),(1225,3137895),(1226,3137847),(1228,1585329197550370889),(1229,2891897),(1230,544997683627786313),(1231,195728975347780),(1232,1477242807097303108),(1234,230905965559902),(1235,69827109437534),(1236,7969930299079226622021),(1237,1603340847884443689),(1238,1612350796187099206),(1239,17114259601),(1240,140204444598494),(1241,1121524415823224872),(1242,572023680713678942),(1243,17114800344),(1244,128657827389637),(1245,5152326321881675633144491138433198),(1246,1724940787072729168),(1247,1153050711921131652),(1248,2892119),(1249,188029844250718),(1250,188574767890526),(1251,1603343596932317220),(1252,972885281383178311),(1253,3514721),(1254,17114579127),(1256,4685896365526550503446),(1257,4058747620860099182665),(1258,1153061708111863998),(1259,572019282264440905),(1260,193132549993065123368197554182),(1261,4685981958111276785714),(1263,8560325196877078798481),(1264,2941271),(1265,1387141124581662756),(1266,210015244656719),(1267,441404446032314418),(1268,132507057168528),(1269,8043757814362546061384),(1270,128656686538949),(1271,1607815856854024228),(1272,3984960621472765067305),(1273,12214247475),(1274,140754200436905),(1275,16711852185),(1276,140754603065519),(1277,100617260621977),(1278,1148554810352271576),(1279,141299526549670),(1280,1540282755110805583),(1281,210015244214303),(1283,38387564232380472663433271),(1285,210015244181535),(1288,197368914526258),(1290,1414200105942573082),(1291,1040435979809603753),(1293,13134568223120315195431),(1294,14631469139),(1295,196828621234214),(1297,69827109437531),(1298,1720444883825385566),(1299,1720444883825385563),(1300,8523817070),(1301,1148547113099706558),(1302,188029843783702),(1303,128657088454765),(1304,1387190602604912690),(1305,572019282465882185),(1306,9445818464106941358256),(1307,188022797328454),(1308,188025011920966),(1309,846844682090460359467689254934),(1311,1071985919434211494),(1312,11437481256048577101871),(1313,11363446580124630523949),(1314,7969898756287098986644),(1315,11437260579116945915929),(1316,1062978720179642575),(1317,9445818460807802511536),(1318,7969898756287098986646),(1320,11437260581316170539046),(1321,17047437407),(1322,100066833408057),(1323,188022797328406),(1325,113261375897652),(1326,14631469151),(1327,14630510644),(1328,229255087276082),(1330,15436775523),(1331,1878127502678442034),(1332,252562438029986288850331385860),(1334,188180185373013794954013704196),(1335,17181671533),(1336,9445750894717556015299),(1337,119989245278008415965200388),(1338,981897980142665818),(1339,38387010757986372278476850),(1340,8486326531056171548839),(1342,1153050711988240516),(1343,14093884491596093153335),(1344,1153061156878794858),(1345,23623090193),(1346,1153058409308397769),(1348,140754200207513),(1350,17115818597420148480787023611411087364),(1351,140752186941584),(1352,14966546581),(1353,8228238769203099287701),(1355,202317723713613),(1357,12101424440460393652249),(1358,62266099929281262238433412),(1362,136355146301539),(1363,11678343335),(1364,210015244656743),(1365,1540292101764956239),(1366,1080992561953103924),(1367,1080990362929848372),(1368,15704285236),(1370,945892586112053204432405626904),(1371,188022796804115),(1372,188022796754963),(1373,1585318751183118368),(1374,9150620958301275152491),(1375,614080526323379183558149144696),(1376,510089935508051612032952303656),(1377,180325209153544),(1378,118479416146543790858043398),(1385,141299458900022),(1387,10403119253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2168563,get4 s2168563 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2168563 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2222004c64d0085 0x15ac056400b884a 0x96481846c8037 0x9e1ca84090781) (w 0x122c477402985b2 0x49e2c3857c8103 0x8c20d0c28d049d 0x19ca0eac16d042e)) (q (w 0x46c0734247842a 0xee2073c0c9078a 0xdae1ff839f1462 0x63a1d5c4130871) (w 0x9ce13983df829a 0x133c26c86dd0cf1 0x114c28184848d07 0x1b361aa86cc8de7))) (q (q (w 0x1c3e12b82131175 0x1a0a389c41d0d49 0xa6436f4683800e 0x17a38bc569000e) (w 0x1c7e201805f800e 0x153238bc7170cc6 0x159c38b472b85d2 0xee41e780ba8acf)) (q (w 0x151c26682c90762 0x1c5c331835d0e5f 0x1cce003851d0ace 0xbf422f84810df5) (w 0x151401d803d057e 0x111439546fb800e 0xcfe19f83228e7f 0xe4245dc41d0add)))) (q (q (q (w 0x1c38b80790a5e 0x1cbe422872e8a5f 0xec41a482cb0e22 0x159c38b85470cc6) (w 0xcec36b4903800e 0x12142a684cf1213 0xf400c849b0712 0x1a4436285450076)) (q (w 0xb2c1dc4949800e 0x26362a384cb13d2 0xee24cbc3490595 0x26344a449a38176) (w 0x159c38b84b90cc6 0xee44f4872e9293 0x151c331894905fa 0x1c48185670e2e))) (q (q (w 0xf444cb89a28e5f 0x1c5c2a3872f079a 0x2402397c9030ace 0xf44362884b9096) (w 0x6442280bb0d62 0x19e44818663131a 0xf42a2872f0902 0x265c1dc86910076)) (q (w 0x1c2a385670e2e 0xc141a2852e9293 0x153436888d70df6 0x1c5c25c80370e66) (w 0x240c4a483cd0d8a 0x14be003803d0e5e 0x235c37d89e90771 0x14bc00c854d0da2))))) (q (q (q (q (w 0x240c4a483cd0d8a 0x198c38b84b90ace 0x194c1f8452f8a8e 0x1bc0398547085e) (w 0x21122b3c2b90b3e 0x1c42c459f800e 0x1b1600389208ca7 0x1c4237dc0071189)) (q (w 0x1c36e4711800e 0xf6003803c8dbb 0x1e201dc0070075 0x1c36f4079800e) (w 0xe600380388dbf 0x1da03ac00700e9 0x1c53e4077800e 0x1cbe0038a9c8e2f))) (q (q (w 0x26fa399c007123d 0x1c1ae4845800e 0x1e003862686bb 0xe7c1e0840914e9) (w 0x1c403780730726 0x6a615381a88c4f 0x5cc0bc81b30ed5 0x27cc4f1823f02ce)) (q (w 0x23414687750ee6 0x6ca42cc2750122 0x11b2462c091011a 0x12e422184cf0c2a) (w 0x12dc1f385488c2b 0x5c0af845b02ba 0x26c42be828d0346 0x1334247807100e6)))) (q (q (q (w 0x18542ab849500b6 0x12643bc84950f1a 0xf9e0bc848f0f0a 0x1c0a30ac4d10fa1) (w 0x84c1f947038a8e 0x44006867c87e7 0x24a233ec767001e 0x2552481c39f122e)) (q (w 0x14e248bc54f10d2 0x1b1a48fc595041a 0x1dcc007800d0022 0x25262c688c89243) (w 0x1624287c50f13f1 0x265e0cb847e931b 0x17a1cdc39b14e5 0x241413549bf8696))) (q (q (w 0x774197426b90fe 0xf041b082c4865f 0x1ad21b0c4130ade 0x24fc12545a78b4e) (w 0x14fc36a46b5849a 0x24fe25d84a48dab 0x1e32298c20d0a61 0x218c3bc88f1092e)) (q (w 0x153c30486d705b2 0x118c29e82308c13 0x288c0f3888c939f 0x3240628145117a) (w 0x189c1e2866314ea 0xe4c1d1839f0742 0x1c403786f700e6 0x241445687310106)))))) (q (q (q (q (q (w 0xed44eec54d0d9e 0x3140a5888c93d3 0x18741e081e70192 0xe5445e866b1446) (w 0x110c39880830dee 0x1b3c48288ad0da2 0x20cc494414b8a9a 0x118c0a58a7500b6)) (q (w 0x110c038806f00e6 0x17e42a686d111ae 0x10cc3be89dd13d2 0x17e62b5806f00e6) (w 0x27241e480c101f5 0x2414047808d057e 0x24a608f83ac9067 0x79427688ed0b42))) (q (q (w 0x11bc1358399072e 0x20c37b83c10792 0x9ae48288ad0e62 0x125c3c6862111e1) (w 0x9ac16c877913be 0x2340b681730ed6 0x59c22184670122 0x110c41984630ede)) (q (w 0x235c2fc87670efa 0x1b3c36b88630da2 0x9ae06d84130a9a 0x17e607d89390ecd) (w 0x296c0dc82610ed5 0x29406e86630336 0x24e43b380fb01fa 0x234038806f00e6)))) (q (q (q (w 0x3ea310c091011e 0x20f2419c08f011a 0x14cc2ce878d09be 0x117c23184b902d6) (w 0xebc12881990ed6 0x20cc3b389670ee6 0x133c13a81e7023e 0xe5c060856f0ae6)) (q (w 0xf041e4853b0732 0x1b3c46b88ad120a 0xafc31085510da2 0xc2418582d10566) (w 0x24404680830dee 0x104c3c287310126 0x257423149c984d6 0x137c41e887b13bb))) (q (q (w 0x1cc404186f709c2 0x12443b582bf0ade 0x9424f4c4890f1a 0x11ec17183af0a36) (w 0x11ec4f4830288f7 0x32c06480c50ee6 0x1e142098093011a 0x20cc3b3447b8182)) (q (w 0x1b4446b80c108f6 0x27242a686cf115a 0x5ac2ce447b84d6 0xb1415f865108c6) (w 0xe641cb84df0606 0xf1435282d10a76 0x235c482847b0792 0x1dac3c686d10d9e))))) (q (q (q (q (w 0x272424884890a9a 0x23437b82ed0826 0x9ac3c287310126 0x11ee15f89dc82d7) (w 0xec228dc26112dd 0x36c36888d708f6 0x267c41c447b8a9a 0x1e241d882bf0596)) (q (w 0x1dac245878d09a6 0xe4c29d877d08f6 0x133c46b8905078a 0x153435286d10d9e) (w 0x1e1402d80db0826 0x1882328c16b04d6 0x11ec3b546e58dca 0x5e436a87730332))) (q (q (w 0x213c26786e5106a 0xb442a686cf0d4a 0xf141e483930a76 0x9ac3c28413109a) (w 0x29406e447b8ca2 0x1df206ec0fd01f6 0x2342fc447b88f6 0xacc1d845f9811e)) (q (w 0x133c23e82e70742 0x36c209877d0ade 0x154436788ad00e6 0x1e1423d80c10bf2) (w 0x1df22fcc16b04d6 0x115406d82cb0762 0x16c2fc86518a86 0x17e60b5826b0f0a)))) (q (q (q (w 0x1942112c5a30449 0x5ac135878500b6 0x33411e85e48b47 0x8c211ec7310dee) (w 0x9840b980970432 0x66439c876b0b42 0x8f43b9848514b6 0x20f41d682d105a6)) (q (w 0x1bdc039870b0782 0x1cc4041807100de 0x79c267811f11b2 0x11ec48285730ade) (w 0x5ac36885a30ef2 0x153436788ad0826 0xeca11ec26b0f0a 0x98c15f81d50162))) (q (q (w 0x17840b6809f08c6 0x1bdc41e83ad0b3a 0x146a04fc7310106 0x122c1d9876b0162) (w 0x137c178878d057e 0x1cc52d809f06ae 0x47c46c807100de 0x1df42b9856f03ce)) (q (w 0x1de436b865d120a 0x104c0b586d111ae 0x153436788ad01b6 0xe4c13587850bf2) (w 0xe5c1cc853f0a76 0x27e23d823d077e 0x23404f80cb1301 0x27e23d80c1011e))))))) (q (q (q (q (q (q (w 0x217a0b5c8ad11a1 0xb2a11ec61d0c5a 0x1b4c2b7426b856e 0xf4c1e680be86af) (w 0x104462876a817f 0xe2423782f502f2 0x1df41e8876705b2 0x1e140bb80bf0ef2)) (q (w 0x110411a845308b6 0x16bc349887f116a 0x9ac1dc40bf8d36 0x1df41d9c543079a) (w 0x22d406d805b017e 0x1dac53789aa817f 0xf344c384990aae 0xefe3c288b501b6))) (q (q (w 0x29d437588bd0f29 0xfc443183e704ea 0x29423789690496 0xee40bc81a315ae) (w 0x1dac3be88c507a2 0x1cc25c84ab1356 0x150c220807100de 0x5dc45a80db0a8a)) (q (w 0xb6422d84590cc6 0x104c2d5447b8f0a 0x1e5436988f90a37 0x11ec06d85690b0a) (w 0xefc3bc826b05b2 0x1e1405f805b08b2 0x1e2417789c6877f 0x168c22983be8b47)))) (q (q (q (w 0x2fe45a8441017e 0xefe45a8453108d 0x22d2256c4ad07d1 0x2fc3b745af92b6) (w 0x11ac28d8794817f 0x24429984cf09ee 0x2414013451b8126 0x11ec1f8869314ea)) (q (w 0xb6413585430956 0xefc3c283cd0ef2 0x11643318a5b014e 0x22d41d9823508b6) (w 0x1bc3be805b01b6 0x1dca23dc07300e2 0x1dac35a81731102 0x296c23d851b092a))) (q (q (w 0x116c22c8663014a 0x1de4058823505b2 0x1e143be83cd0766 0x16c05f878d077e) (w 0x1104038806f00e6 0x29645a80db0a8a 0x1e4205fc7070a99 0x151412543b3813e)) (q (w 0x125c0bf876a877f 0x221c16e877901ce 0x11ac23682d9072a 0x110439880830dee) (w 0x23644a0836a88f7 0x296c131854d0da2 0x1e44039807100de 0x198c05c8767014a))))) (q (q (q (q (w 0xec411a845b08b2 0xdae06d85430772 0xdac0378073085d 0x1e341ab85c68957) (w 0x1e442a686cf115a 0x13bc3ca451b814a 0x223428d85a908f6 0x102406583c10ee6)) (q (w 0x12ac1ca80e70056 0x25439880830dee 0x1b3c48286d710c6 0x23640ea86d90bd2) (w 0x114c3c2854d0da2 0x2943c882630162 0x198c52d80b90ece 0xec411a845b08b2))) (q (q (w 0x29d406d85430772 0x1bc038807306d6 0x75642c857c81cf 0x198c05c80a507b5) (w 0xec411a845b08b2 0xdae06d85430772 0x39c1b582eb0609 0xec411a845308b2)) (q (w 0x24c04680730772 0x117a073c0db0a86 0x153436888d71136 0x1e4407382bf0882) (w 0x14ca182c0db014a 0x52c3c68a75095a 0x1e54219841306ae 0x117c23184b9060a)))) (q (q (q (w 0x1b4436788d7115a 0x1cc22987850a9a 0x24c048807100de 0xafc06d85430882) (w 0x9ac1e7876705fa 0x2943c8805b01ce 0x153443484628297 0x1e44220814b05de)) (q (w 0x52e07382bf014a 0x221431089170f19 0x9ac15b82bf13be 0x27c3ca805b01ce) (w 0xc1605287910296 0x1b443c688d712a9 0x9ac15f854d0912 0x2943c8805b01ce))) (q (q (w 0x6cc24e426b860a 0xd5e0528091011a 0xd5c1eb84b90b35 0x9ac22e815b02c2) (w 0x110404f8795060a 0xafc052879101b6 0x1e240a580e7056e 0x23644a0822e813f)) (q (w 0x296c131854f0da2 0x116c33180b90ece 0x52c1da80b1013e 0x1bc03980e7056e) (w 0x1e4406d854300e2 0x26bc3ca409f814a 0x2e625d897c814b 0x148a04fc09f0ef9)))))) (q (q (q (q (q (w 0x234a073c35506c6 0x2aaa0a5c905115a 0xa042b8415b86c6 0x2b43ba426b89c2) (w 0x93a15bc56b130a 0xf12182c24b14f2 0x24e21aac573023e 0x2a42a44357926e)) (q (w 0xdae26385688153 0x6e41ebc15502ed 0x2340dc44598376 0x13142dd445d8122) (w 0x11ee20b8aba88c7 0x2ea255c3cd1169 0x84c52344ad802a 0x279c1ca8a748a37))) (q (q (w 0xad4084894107d6 0x296c05d83b90596 0x10cc06d807100b6 0x1de416c856b00e6) (w 0xf4403787850826 0x17444a0854087d7 0x296c1f583930c4e 0xb64038806f00e6)) (q (w 0xee21f5c7850ef2 0x541d182cb0152 0x1e1422188b507d6 0x1df406d809f00b6) (w 0x187c11640a98b5e 0x84c1528275119e 0x5cc12f82b70ee6 0x296c2c988c90ed6)))) (q (q (q (w 0x23c038806f00e6 0xf443b380a90122 0x2a645a877d0826 0x1b4422188d708bd) (w 0xece05483b2856f 0x24f211ac2350771 0x3044a943eb8152 0x1dac0d981790486)) (q (w 0x84c387816702e6 0x1e44048808f011a 0x1c40378a5b0152 0x213c36888d900e6) (w 0x18222cdc3eb0d9e 0x6ec0d9878502f2 0x1e44048808d10b6 0x59c11645af8152))) (q (q (w 0x1cc038806f14b6 0xb5e16b87748b8f 0x296c2b585c70b5e 0x2364039807100de) (w 0x24a22d7c3eb0da2 0x52c1e285a103ce 0x86410b88ed0ade 0x1cc404186f70a7e)) (q (w 0x52e2098905115a 0x52c2cd85af0ee5 0x24141e78779062e 0xfac36783b30826) (w 0x1cc038806f14b6 0x20c5628774842f 0x7456188ed0e62 0x1bdc2cc859d0b6a))))) (q (q (q (q (w 0x22b436b865d0e62 0xf3c3bc831701be 0x104c1f586cf120a 0x296c10b82610766) (w 0x1e44039807100de 0x5640bb401d8152 0x3040cc885b049a 0x2adc49a85c30f0a)) (q (w 0x56648283991572 0x216c0d989470f09 0x740a2844902ee 0x9843b9876b02b2) (w 0xc5c0a5821704ae 0xecc1e787790826 0x2a43c88091011a 0x1cc038806f14b6))) (q (q (w 0x1b3c48286d710c6 0x219a00ec77d07d6 0x1e320a5c38109be 0x1dcc26f89250916) (w 0x22243a0856f0f0a 0x566048808d082e 0x51419a80b3107d 0x1de43c682310dfe)) (q (w 0x1244245816702ee 0x20c37b892510b6 0x235c3988091011a 0x1d9c13186d111b2) (w 0x1bc52d8215003a 0x564501807300e2 0xfac36788ad0eea 0x9ca0a2c0a90f22)))) (q (q (q (w 0xeb40d885ff013a 0x29442068a41107a 0x9ec3a088430482 0x20c3c281450ee6) (w 0x694427860f0e62 0x98c4a28a03042a 0x1cc038806f14b6 0x743b386d111b2)) (q (w 0x1b3c456877502b2 0x76054879107d6 0x9d426c88a10549 0x23c20985730ade) (w 0x1b3c456801d0122 0x296c2b582d707d6 0x76039807100de 0x246204ec53f0459))) (q (q (w 0x111405c40a989f2 0x101c16889668173 0x5162818583090a 0xf34246858d0ab1) (w 0xec20acc01d0f2a 0xafc18182d10c4e 0x2343c4866f122e 0x1b4446b80db0126)) (q (w 0x5142aa86cf120a 0x1e442aa86cf120a 0x1e34120827502b2 0x27c00e87950152) (w 0x6c630e866c828b 0x5160bc81450ef9 0x9743b589490f21 0xafc185421784b2)))))))) (q (q (q (q (q (q (q (w 0x19b446b85a308be 0xb443c483c70976 0x123423f84810a06 0x2a43c68093011a) (w 0x9ce04f801d0f2a 0x1e2433789a9122d 0x24144a884850a06 0x155436886cf11ae)) (q (w 0x14f429f82730f22 0x1e34049808d028a 0x85c04f81790152 0x25820a2c01d0f2a) (w 0x29d44b383230726 0x140c16882e312a2 0x123423f84810056 0x174436d85510f22))) (q (q (w 0x32c0a286330c6a 0x1bc039805b042e 0x1e540bc80db00e2 0x1e5202dc09f003a) (w 0x25420a2c01d125e 0x27c17183af0bde 0x19bc4d4895484e7 0x23424285030f12)) (q (w 0x1e54054878d0126 0x942054c09f003a 0x9cc1d780c1051a 0x235c48280a905c6) (w 0x1e442a886d10d9e 0xd5c00e8795028a 0x1dcc054c1450f22 0x1dba02dc17900b6)))) (q (q (q (w 0xa34124414584c6 0x5e400e879504e7 0x89c0bb81b285af 0x244046876b05ae) (w 0xacc242432382f2 0xed41dc886112ea 0x2ec4b8877d0c4a 0xebc1148a5b0eea)) (q (w 0x51419182d70a8e 0x27c038806f00e6 0x36c00e879501be 0x24bc3c842d782f2) (w 0xb5e00e879505ae 0x3a453a80b103d5 0x1df415f80cb0056 0x179c32d89071536))) (q (q (w 0xe24038806f00e6 0x123c22e43238082 0xc8c2a8876b0f22 0x12ec29186bb0bd6) (w 0x140c3c687890712 0x5e406d84cf09f2 0x1dcc10b805b0ef2 0xc8e00e879505ae)) (q (w 0x154402089b30f21 0x85c32d85eb05ea 0xb4423f82d70ee6 0x743ca8323090a) (w 0x1de41c48179013e 0x286c296435780b6 0x235c3c484450976 0xe2402082f50cb2))))) (q (q (q (q (w 0x159c39a43b38f1a 0x16343be857b05ce 0x5e404f848500e6 0x1dac1d9801d0f2a) (w 0x1214168847f091e 0x1de40bc809f0646 0x1e341ab86bb00b6 0xf1e2d384f28767)) (q (w 0xc8c21e84070ac5 0xe241ab868b0f2a 0x7402d87790f1a 0x1cc404183c687d7) (w 0x11240a3846088bb 0x4ec441845c8893 0x119c43381e507d6 0x1e442a886cf120a))) (q (q (w 0xb5c3b982170766 0x27c191848505a2 0x1de43c6838902f2 0x743ca84a300b6) (w 0x12bc15c82e687d7 0x121403983eb0972 0x16c0bc809f0646 0x17ec309820487d7)) (q (w 0x7440f2845d831e 0x2e4433852d0892 0x235c1f587890976 0x12842a881a50da2) (w 0xd5c35d83b30f22 0x1de4233878d0712 0xb5c3b9821700b6 0x743ca832308fe)))) (q (q (q (w 0xa1a0f2c179013e 0x9040e6809904e2 0x30c10f876501d2 0x21542ce864102e2) (w 0x4ec09e883d00da 0x7439880830dee 0x181c368860f0082 0x17a4367884f0dae)) (q (w 0x20fa04cc5530db2 0x20c37b80c70186 0x26407540838e62 0xdf41c182c10106) (w 0x19742f482f505e6 0x1042a986d70db2 0x1dac3c8817d0302 0xb440f2848b090e))) (q (q (w 0x27c191848508fe 0x85c02d877902f2 0x743ca82d70ee6 0x20e42e82ee80b7) (w 0x1b5c303895d0359 0x20c1d840998aa6 0x16c04c408381b6 0x15ea04cc04104ca)) (q (w 0x1cc041839f085e 0x20e00e879500de 0x14dc24580990ed5 0x1e4427c80930122) (w 0x163c00e879512b2 0x275204cc01d0f2a 0x45425d878910b2 0x743ca858914b6)))))) (q (q (q (q (q (w 0x30e039807100de 0xa343b98a510ee9 0x148c267857d04ea 0x236435e884f0186) (w 0x155436886d70d9e 0x743ca81150b12 0x2643c6838900b6 0x5cc46189708133)) (q (w 0x252452d876b0082 0x16c038806f00e6 0x1e444978773042e 0x1dd400e87950132) (w 0x30e11a83b08133 0x31e04c81590ef1 0xebc3b982170809 0x10bc2b141598422))) (q (q (w 0x1cc0ac885d073e 0x31c3c8805b00de 0x56600e87950a06 0x541d082c71345) (w 0x1de406d80df02b2 0x84c12141598132 0x1e5410b855082e3 0xac53a41e5803a)) (q (w 0x90c1088549073e 0x794367884f120a 0x1cc3b982170196 0x1e5404f807100de) (w 0x31c3c8805b003a 0xe8416380c280b7 0x13e42448532813f 0x1704230878d0972)))) (q (q (q (w 0x743ca80930122 0x296c4548173088a 0x2a40a281990ed6 0x1e440ac878900b6) (w 0x1c40378073018e 0x16e3be80990ef2 0x743ca80db1135 0x193430d82048133)) (q (w 0xe240ed80430153 0x148c2928175054e 0x2644d5887d08be 0x110c4c5846b152e) (w 0x153436b88630d7a 0x75204cc05b0f0a 0x31e00e87950b12 0x1b3c42786d111b2))) (q (q (w 0x296c04c84cf0a9a 0x454039807100de 0x296a04cc01d0f2a 0x1cc497877304aa) (w 0x6ca08ac07100de 0x2342ad855d07ce 0x5163b581670122 0x1cc52d89ab10fa)) (q (w 0x743ca807100de 0x15a425c805b0f0a 0x36c04c87910b0a 0xc0a04cc01d0f2a) (w 0x117c17782bf05d6 0x24c046807310fa 0x15a425c87850886 0x1e542d4809f0b0e))))) (q (q (q (q (w 0x274a04fc0db003a 0x10bc204857b099e 0x30c1c9839f14ea 0x27c3bc845f057e) (w 0x16a42c385690972 0x1c4037807301b6 0x1e14221801d0f2a 0x1df404c878d00b6)) (q (w 0x171416f88828133 0x15342c6879082b3 0x218436b801d0f2a 0x27c40a241d58132) (w 0x296c3ba89f313c6 0x1c40378073125e 0x1a74314805b0f0a 0x15a408a84b90132))) (q (q (w 0x743ca81d501b6 0x218436b854d0f22 0xb64313405b8132 0x117c15f877d0186) (w 0x111406d85690972 0x241436888d70f12 0x1e542d4854d0d9e 0x27c3be4099803a)) (q (w 0x1b4446b80990ef2 0x154a04cc4670a9a 0x1bc0398a5b1266 0x151c041409f80e2) (w 0xafc3be82ef0762 0x1b4446b845f08c2 0x1e2422280db013e 0x13e429a84b90b52)))) (q (q (q (w 0x743ca80910126 0x31a041c0990f0a 0x1af44278523099e 0x1b4436b86cf11b2) (w 0x1cc52d89330aaa 0x1e341c4807100de 0x1e4404185690972 0x20e00e879501b6)) (q (w 0x1df2048c01d0149 0x23c04680fd079e 0x153a046c05b0ece 0x1dcc109808f8be2) (w 0x1cc038806f14b6 0x64412440938162 0x23404880928133 0x1c40378a5b1266))) (q (q (w 0x1de400e879500e6 0xed2037c7910106 0x237c1814071879e 0x1e542c4806e80e7) (w 0x22cc4f1406f803a 0x1614544877c8107 0x1e54037805b0ece 0xae4334401d803a)) (q (w 0x1be2c68a8880b7 0x23b2046c0130175 0x2942048c3c91126 0x3c397409384f6) (w 0x29600e88e2813f 0x30e3e081991045 0x34008800f0db9 0x36e48d80c7803a))))))) (q (q (q (q (q (q (w 0x3c00680110cf1 0x114c3774115803a 0x58e0b181ca828b 0x1d820eac1ef154d) (w 0x22c36641e58552 0x8d62258972842f 0x29a2138c3750eb9 0x111449f4287855e)) (q (w 0xae638e87828553 0x1642043c08713b1 0x134438d42d784c2 0x5fe019817e85d7) (w 0x144a000c56b0001 0x23d2177c51100fe 0x69400d42f38982 0x27e00e809e8037))) (q (q (w 0x11c0dc42f583ee 0xd5e02381ba8647 0x14521bec13110e1 0x142c2be438383f2) (w 0xece28589f8875f 0x26b21d7c293075d 0x7ec0da43e79422 0x1f3a0dac16702f2)) (q (w 0x117a1f5c7d30c2a 0x3400344058886 0x2ac0844007803a 0x12260b987b28157) (w 0x13063e3821b0f89 0x9ec30e86e70aed 0x14460ca824889e7 0x144e13d821b1225)))) (q (q (q (w 0xbc219cc3650671 0xba2178c3850586 0x9743e242e9888a 0xc8e24b832286cb) (w 0x35a055c12b0155 0x1fc173812b802a 0x27841e4438580f6 0x2aa229bc2d91202)) (q (w 0x72a2acc8630dd6 0x12bc259845b03e2 0x12bc0f981ca83e3 0xff41f84567896a) (w 0x15de4c9898a87fb 0x934240837d08fd 0x44560437d803a 0x167c2584583803a))) (q (q (w 0x18c4120458f803a 0xbd41284591935a 0x4455f42518afa 0x131c259459b803a) (w 0xb9617284828b47 0x167a2d3c1750459 0x7402f459f803a 0x16a600e887080bf)) (q (w 0x122025c01d0095 0x741704049803a 0x16be00e865285c3 0x1bea2dac01d0d89) (w 0x7438845c3803a 0x178600e871e8b8f 0x32008c01d0021 0x74007400d803a))))) (q (q (q (q (w 0x179600e8716801f 0x1cca2f3c01d151d 0x7442245ef803a 0xd7600e835c8bf3) (w 0x285200ec01d137d 0x279a2fdc6e70c1e 0xc3c42b460985b2 0x7260e4800e8c2b)) (q (w 0x12fe23f84bf0901 0x1d4230dc59306b9 0x23ba2d5c4e30b56 0x3542a2883705c2) (w 0x66414681a10492 0xf3424989fc85c3 0x1c0c0c8803a8c43 0x12641e6855e8c4b))) (q (q (w 0x189e0cc824c8abf 0x1a318c2910af9 0x1afa320c5070a0a 0x285a328c00d0022) (w 0x354127437d86fa 0xb9232cc2950ca7 0x20da172c4910a1a 0xec2331c49105c6)) (q (w 0x49a077c3b901de 0x235c2e041278a02 0x14ba337c5550da2 0x67a297c229044e) (w 0x40437e41f583ea 0xee4058808e8203 0x240c4f683f0811f 0x122c0dc46bf873e)))) (q (q (q (w 0x112c1f346c5841a 0x1946007865087cf 0x9de13b82791079 0x19e2366c841047d) (w 0x1a0c26c84d3028a 0x19e62698a32828b 0xdda341c4570a91 0x22bc4b642ef85de)) (q (w 0xb6440143778a9a 0x104c41746d39042 0x1b762a688228dab 0x15a2372cabd1051) (w 0x112c23646ef8532 0x12140af85488def 0x1f4448087c88df7 0xbf41da46fd8f9e))) (q (q (w 0x1f4c2ac86fc8dff 0xfba37ec7cf0fae 0x245a381c135025a 0x20ac41787e904ae) (w 0x14de06585368e0f 0x1f5a053c0a70211 0x10ca383c8310e0e 0x2554417471180fe)) (q (w 0x20c448a87179056 0x20a44a6882c8e37 0x1ba434b85eb0a9a 0x1fb238ec71b0ae6) (w 0x164c2b4471f815a 0x1cc600680188e5f 0x1fd2378c48f0de1 0x1cce3f987f7122e)))))) (q (q (q (q (q (w 0x1f5a173c2b305cd 0x147a39ac7e904ae 0x1d763f987f50826 0x1f5a244c4890f8d) (w 0x6c3e04761955a 0x153a3b2c7f71062 0x17c23b3c8310e6a 0x1fe43eb854f042a)) (q (w 0x42c05386fe8be3 0x1bfe1cf83e907da 0x422377c5af0ddd 0x664242476b815e) (w 0x1dce05687f88edf 0xb3e1a383ff059d 0x1dd641084e3104d 0x1dd426c84d3103d))) (q (q (w 0x1bfc03e89ec8eeb 0x34084477987d2 0xb2c1a383e88efb 0x1de449543478216) (w 0x2a44158478387d2 0x9ec3ee42b18d7e 0x13064f984c08f0b 0x22e23c4ca9307d1)) (q (w 0x1c440e5478d8826 0x2b43ae47118966 0x1afc54883b48f23 0x7242b347798ef2) (w 0x248c49584b5005e 0x31a3cac4531492 0x15e437984b103de 0x114c52489d50856)))) (q (q (q (w 0x4bc3be40c79456 0xd1c25783fd0a0e 0x114c3ca810b0596 0x28a2165c4911492) (w 0x95c117434789b2 0x72a2bcc7e50fa6 0x1c42259c4b300fe 0xbc3a280130862)) (q (w 0x1c46491892b07e2 0x1df63f887410fc1 0x1f94419c7410fe9 0x1e6a3bec77d09b2) (w 0x12d241ac25704c6 0xfba0f9c4af03e6 0x72608481c906ea 0x1c6a41bc2cf1131))) (q (q (w 0xb3424887918f22 0x20e641b85b5057e 0x21063f1851f0fc9 0x21043ae85fb0e99) (w 0x17242508a170e0e 0x1de435f82fd01fe 0x1bbc15f88371072 0xb3c3c184070b6a)) (q (w 0x210401286dc81ff 0x1ba413d89910bd6 0x1c743ba856f0eba 0xfc22e4c9890e36) (w 0xbf4158892b0ed6 0x1e0c2da80ff0936 0x147c3fa40ff859e 0x1c74420827b0fe6))))) (q (q (q (q (w 0x31c21942b18e36 0xb2c25086ff05f2 0x16d43778a490f2a 0x1c42063c0ff059e) (w 0xb3c49583e91132 0xbe6164805e8597 0x16d4063849b0596 0xc6c02f40c781fe)) (q (w 0x31c03e802f13da 0x262415840c7859e 0x2f452286250922 0xafc41b82a10f22) (w 0xb3417e85690b6a 0xe9c08483ef080e 0x31c1cf892b059e 0x12d40e4856681ff))) (q (q (w 0x150c16780ff095e 0x31c1cf892b074e 0x36420985c881ff 0x1e4424886250e0e) (w 0x151c15080bd01fa 0x1bbc15f88990ad2 0xb3417e82ff0b6a 0xb3c06383a7073e)) (q (w 0x1464248871e817b 0x1ec05e84af106e 0xb3449580ff00fa 0x16d40638543073e) (w 0x202c49a87fa817b 0x14ac0e98522818f 0x3f62d687a681b3 0x3fe01c803b049d)))) (q (q (q (w 0x1fd20e4c31d12ad 0x1df42b741d39306 0xb2e20988308563 0xb363f980010fa1) (w 0xbf63fa80010fa5 0x74e3a681d30fe5 0xbfe04f8007049d 0x1fca18ec52f0a91)) (q (w 0x1fd43ce87d90a6e 0x26ea297c7eb0fe2 0x29a0e4c1f30392 0x1afc4f680a780fa) (w 0x92229bc39f0f12 0x12cc05745c9833a 0x10c43a284330026 0x2be1f483f1005e))) (q (q (w 0x2f605e82cf0e5d 0x7ce25781f30a31 0x1ec2167c4451019 0x10c610987e50b82) (w 0x12ce1b883750909 0x14664c184d31195 0x1ef43f181730e1d 0x15ba2fdc8290fa2)) (q (w 0x1dd435246258eea 0x20b427887428d4b 0x1a942a644f19052 0x20b425d84f08d4b) (w 0x11943de44f19052 0x1d0c3e844658e86 0xbc084446588ca 0x541d282b507e2))))))))) (q (q (q (q (q (q (q (q (w 0x164c2f7402f817a 0xbe2d7802e817b 0x4262e28613040d 0x15c2103c00d0b35) (w 0xe2419d42b58eea 0x98413287988677 0x1f2c12b87dc84cb 0x1f2412b87da8b37)) (q (w 0x1aec4c882348bdf 0x11aa1afc0e706be 0x34c01c46bf889a 0x34e35786ea8073) (w 0x1b764108751104d 0xba377c35b01ed 0xd3237fc2bf133e 0xcc23747078636))) (q (q (w 0x13bc4c54711806a 0x266c54141838306 0xd4e1a9846a8e37 0xec22c1c00d0b05) (w 0x89c04c471d873e 0x1cbe4bd87fa8133 0xfba3a1c3ff1021 0x16ca3a2c3e912ee)) (q (w 0x98c3d6474d842a 0x1d762e188128ea3 0x253a04dc09b016d 0xe44181476b84ae) (w 0x74e20981d28ef3 0x110c26c86ff00e5 0x1c2039c52306f2 0x1af40394071873e)))) (q (q (q (w 0x1ba437586971322 0x1df61e783b080e7 0x29123c1c3cf101d 0x150c2b487890542) (w 0xd34180838d03e6 0x167c200831b005e 0x1b54512430180be 0x209c2a686cf115a)) (q (w 0x16d424e849b0602 0xffc4054301868e 0x1e4638e880a869b 0xd343c8859f005d) (w 0x1e441e7880a8f23 0x260c18689608f23 0x1b3c35588ad0552 0x104c35247958da2))) (q (q (w 0x126c18087910d4b 0x198432a43018b6a 0x1d0c38e88108cab 0x20de1e788108f23) (w 0x16d424d802f0f22 0x11c039856e8f23 0x126c209882d09b2 0x1e4425c85b5093a)) (q (w 0x126c41b83011046 0x68a039c3010b6a 0x203a180c1ef02ba 0x153436788ad1552) (w 0x2ba3c8c5b507fe 0x1c1c1c681f30a86 0x1e44057c05f0636 0x7ce01785b50936))))) (q (q (q (q (w 0x126c0f9834d015d 0x16d4352802f0b6a 0x1a140de8164815f 0xe941d3887311e2) (w 0x1aac43185430a8e 0x59c36886d70f2a 0x1f4425d897d0a9a 0x1b5445c41658fa6)) (q (w 0x6f63ba87a904c6 0x1af4193894510a9 0x52c4588ac511b2 0x1fb436886d7122e) (w 0x1c54406893b04c6 0x203c3d0874b0ef6 0x220a5c7750f96 0x23e40ba8059054e))) (q (q (w 0x21f42028337064e 0x235c35e886311aa 0x7ce26c86d10dae 0x592193c59f015d) (w 0x1dd40de81658886 0x7cc029814a837b 0x16e4326414b8a9a 0xa9c0768043008a)) (q (w 0x23e4131813d016a 0x17a402a87a7080a 0x7cc3ca88d710c6 0x153436886d70db2) (w 0x5940de814b073e 0x12e40d283270eea 0xbb403980af0b5e 0x52e2da849d0936)))) (q (q (q (w 0xcbc07b8639042d 0x260c2b8832d0b9e 0x117c43385250552 0xc9c4c48775103e) (w 0x235c35586bd115a 0x153c36886d70d9e 0x20843e787a504c6 0x2bc25c814b0ea6)) (q (w 0x2be03985b507ba 0xc6c3c4414b9022 0xe7c1ff81eb00be 0x167c017814b02cb) (w 0x6f631e86188297 0x2b5c154830d07e1 0xafc37381eb0d56 0xe7c20984f1144a))) (q (q (w 0x52c41487431022 0x2bc411882d09b2 0x204c039c5b500e6 0x1492057c02f02ca) (w 0x1af426e898b03b6 0x167c057414b90c6 0x2c43a885f0815f 0xbc38e83b9079e)) (q (w 0xffc1cf88310936 0x1cc3eb85b51026 0x1c429b83b083d7 0xcfa038c39f079e) (w 0x2ec48183f1002a 0x245c15f83b915ae 0x7ac03887ad04c6 0x204c1cf83ff0fae)))))) (q (q (q (q (q (w 0x20c424d80af1056 0x562da8073105e 0x1c63e3870f0fb1 0x1b22039c72f1015) (w 0x2be0068011001e 0x1daa05dc5010af9 0x6f410241eb819e 0x7ce14880ae837b)) (q (w 0x145210bc44b0e91 0x52193c07d00f6 0x7cc2bf43378ac6 0x142c0f9c5890bce) (w 0xcde00a83370a12 0x16bc1c1836f0e89 0x16242bd857f064e 0xcde2da8337002a))) (q (q (w 0x1f5219fc85f0f4d 0x138c409434d84a6 0x1e143f643a5901a 0x104c17d43a79026) (w 0x11aa17dc991120e 0x3c3984405912e 0x1dd4268882a89c7 0xf403c877889e3)) (q (w 0xb642ac88f88a03 0x150e12a85908a17 0x1646129825f0f35 0x17e22dcc7030e89) (w 0x156403945cf8b26 0x164c2fc84f11026 0x1254405880f0a3a 0x125619b871f0932)))) (q (q (q (w 0x16bc2c285b90afd 0x26c42fc838306de 0x125419b85850afe 0x12ec3e8436f8b6a) (w 0xbc2cf85368707 0xffc2ab83b50762 0xcdc1b7839f0bce 0xd2c1a18538805f)) (q (w 0xd2e25c8522866f 0x258a17dc4d905f5 0x1d3430f436f8732 0xda41c74495845e) (w 0xbc2ad43698a72 0x62c37b402f8b26 0x61c236438f89ce 0x16ec41e859909ba))) (q (q (w 0xca407b418790aa 0xca619486ee81ef 0xff2236c3ff0e39 0x119c27843fd873e) (w 0x13c622b86fa89cf 0x5aa084c0890211 0xdc280416b884a 0x3e61e780f8884b)) (q (w 0x90406780cd0d99 0x139e28e84e68483 0x21f207cc04701f1 0xa92280c4c502ea) (w 0xbc40845378282 0x8be133822e805f 0x99e1cb82dd13cd 0x1a422abc4d11019))))) (q (q (q (q (w 0x15660068011001e 0x2bc147858b0175 0x2b205dc4290856 0x1fb405d859713ea) (w 0x1a840b386948177 0x3cc039849f0366 0x50c44f89b707a6 0x7b405e84b9054a)) (q (w 0xa3c2be84cf05ea 0x10a405d858d015e 0x12640da40738856 0x1c7c23088f10a32) (w 0x173c05e880d0972 0x15bc37489910d2e 0x1fec409880f09b2 0x13642b786e905f6))) (q (q (w 0x2ec203880f1026 0xbe405802f00e6 0xba039c6c30a35 0x35a017c81114ca) (w 0x86c53b40bb8452 0xb7402140bd8886 0x110c47f846b152e 0xc401988dc81e7)) (q (w 0x4f421d4143806a 0x20f408c843c827b 0x1cf208cc1dd0a42 0xb7435f41b585b2) (w 0x7b610f85a083bb 0xba10fc4130c49 0x165c4fa42fb8a96 0x1f8c25d87e4893f)))) (q (q (q (w 0xe0e1c187d28a43 0xc2418383410721 0x6560ca81b8860f 0x1c843ab878710ad) (w 0xd061d2880a8613 0xfca1c8c44b094d 0xbd423e43a585b2 0x134c40642f58902)) (q (w 0x200c4b6880087e7 0x162e2c988c88ab7 0x120601d803d0901 0xbd405285a908fd) (w 0xbd622787b4814b 0x11fe40184d31001 0x1eb21f9c3f3101d 0x165e3eb87e90a36))) (q (q (w 0x16a61b8837508f9 0x120424184530a2d 0xee01e803b00ee 0xc12240c507132d) (w 0x214c29145af851a 0x15822dcc3890b82 0x24242a64561879a 0x16242f345cf8976)) (q (w 0xade15b854c8be3 0x99a2fcc58906b9 0xe7c1984267889a 0x97435981588663) (w 0xb8c15e41598196 0xccc196843884bb 0x79443b80f6857b 0xe7c3be833085c7))))))) (q (q (q (q (q (q (w 0x20d41b287988663 0x1db4042876886cb 0x1a1616b87b0889b 0x203c3fd89011015) (w 0x1a56222874c8d23 0x1eaa359c44508e9 0x69c05446bf88ea 0x149433f80f303a2)) (q (w 0x235c35e886312aa 0x12ec05c86d10dae 0x202c054c4d10a9a 0x75c2f8880d101e) (w 0x20441478127131a 0x163428740f38be2 0x3ce2f880f305f6 0x3ce07985890765))) (q (q (w 0x2ba0ebc0310bc5 0x3cc057450f8be2 0x10a62f884290856 0x172215c44513cd) (w 0x13542e7405d882a 0x7a626b81e88b9f 0x15fc47582910a1d 0x143e07984290b12)) (q (w 0x218c3ee838f0151 0x202c406854d0dae 0x143c21489cd005e 0x16d4407402f8be2) (w 0x1f4a017c5f1005e 0x68a054c7e504ae 0x7ca0aac35702aa 0x158a079c42901e6)))) (q (q (q (w 0x10a401780f30a12 0x3ce0ae819e805f 0x1ac20aec28f0afd 0x68e008800d001e) (w 0x7aa0f9c01109c5 0x134c15441eb8506 0x10a61ca86f8851f 0xf02271c5450edd)) (q (w 0x1b41cb841105b6 0x63c2fe86010b3a 0x76c0e8845c85b7 0xac40c4147828e) (w 0x65c10581b883b7 0x6561058194832f 0x10ca00ac02f0029 0x6e2105c42f005e))) (q (q (w 0x23ca0aac04702aa 0x5da208c54d1156 0x1b141ab842f8326 0x6da1abc047041a) (w 0x4cc105417782ee 0x13140ff852c8867 0x21c09f85f310aa 0xe242eb843d022e)) (q (w 0x4fe1fc813c822f 0x195c0ffc9050051 0x118e261846288bb 0x2872262c4bb0a45) (w 0x9b2287c813005e 0x11740da45638386 0x117626c88ba836b 0x10243f4802f0fbd))))) (q (q (q (q (w 0xbc3c945f18826 0x139425245f38efe 0x12f40bd44e58622 0x11bc26e8a8c82f7) (w 0x11c6066886508e2 0x2ba25ec4090c11 0x174401440af8b86 0x296a26ec8f30d4e)) (q (w 0xfea300c61d048e 0x45c2d2866b0d02 0x36454b85d70872 0x1bb448386bd1396) (w 0x190c01686e90dd6 0x2bc00c83890c8a 0x15bc007800d0022 0x340578019028a))) (q (q (w 0x45e209800f0022 0x175c23d80d914d9 0x1a1c35b865705e2 0x45c034816b05aa) (w 0x1bc3288413028a 0xe2432286430cfa 0x3436480af0032 0x2b0a034c00f0022)) (q (w 0x46208bc16b0cae 0x2a5c295852310aa 0x1aec2ba85d701b2 0x197432d88ad0d1a) (w 0x46620983890cae 0x175c21e820100cd 0x1af44e580d90a56 0xb0c4af86eb0dda)))) (q (q (q (w 0x51408b81191536 0x1914321802d0826 0x4405780190712 0x1a4020800f001a) (w 0x45e2e08a5a80cf 0x4405780190d2e 0x18aa08cc00f001a 0x148c0bd81e90276)) (q (w 0x1aec068843d10a2 0x19cc08c867b0d16 0x68c1ca84090976 0x194401786f314ea) (w 0xb404f806900ce 0xf41c486450c86 0x3400880af0032 0x252401d402d801e))) (q (q (w 0x2bc0168677091e 0xb6007800d0022 0x26c42b484cf0695 0x1a2c21c83f50b0a) (w 0xa433889070d7a 0x82c0178a750812 0x6401681150712 0x3c0068011015e)) (q (w 0x19c285865080cf 0x2bc00c802d022a 0xb6007800d0022 0x1b9c033c4430c01) (w 0x3c00680110ade 0x1bfc23640698826 0x1b2433383cd060e 0xf401b853b072a)))))) (q (q (q (q (q (w 0x2bc0078011001a 0x15bc374869700d2 0x1944209802d0ab2 0xee246803a80d3) (w 0x156401d80690229 0x3c00880af005a 0xec08a84d9001a 0x4405780190ca2)) (q (w 0xb42ac800f001a 0x13241a185688077 0xf401b84250606 0x17941ae892280d3) (w 0x16144d8851500d2 0x119c01d820b015e 0x3c006802d0ab2 0x11d449040698022))) (q (q (w 0xf4c33e86730b5e 0x3424c844300d2 0x15640038011001e 0x29d42048395005a) (w 0x1a6233803b005e 0x1a418383cd0d91 0x44006803d006e 0xb42ac80af001e)) (q (w 0x45424688c080d3 0xb42ac803b00d2 0x19ac20e89c4805b 0x1bcc22281a28077) (w 0x44006803d013e 0xa453a4069801e 0x4663678905005e 0x3c00680f90d91)))) (q (q (q (w 0x29d207cc0070022 0x2414490802f0852 0x3e42ac417b8d9e 0x287c2c040f98232) (w 0xa6c15182dd10ca 0x6cc013802b110e 0x2c411881670416 0x296c123825701f2)) (q (w 0xdc321817b0cfa 0x44007800d0c8a 0xbc53a802d040e 0x1c04f81a11242) (w 0x1b5c43186d111b2 0x1b2201bc6cf120a 0x3c0068a4d079e 0x19f207cc0070022))) (q (q (w 0xbc53a80f90852 0x1c04f81a11242 0x4642ac86cf120a 0x91c08e4037806e) (w 0xdc08a806914b6 0x3c008800d0da2 0x81c2a6802f14ea 0x1d043394037805a)) (q (w 0x22f413a80ff1242 0x44007800d081a 0x19442a886cf115a 0x1a60168207006e) (w 0x3c00688fd01fd 0x3e601b86510022 0x3c008800d0289 0x7ca07fc0370ca2))))) (q (q (q (q (w 0x1a433380ff0b6a 0x1a6008800d001e 0x1944016878d040d 0x3e201bc069006e) (w 0x95c36786c7115a 0x3452d80370a9a 0xb41038011001e 0x96c0d086c6806f)) (q (w 0x3c006806680d3 0x3403440678022 0x1c008800f013e 0xdc2c1802d040e) (w 0x1b441ca8066800f 0xbc53a80070aa6 0x19ca033c02d040e 0x19c32880698036))) (q (q (w 0x3400780370b06 0x3403440678022 0xdc2c18011001e 0x1b4446b811680d3) (w 0xb410380070aa6 0x1bcc0d180af0032 0x45404f80690ca2 0x44006803d00ce)) (q (w 0x1e01b8583001e 0xc1a006c4bb1001 0x155c407400f86ce 0x6614a80068023) (w 0x15ca01bc395117d 0x12da01ec56f03ce 0x224c335406783aa 0x13ec0034069917a)))) (q (q (q (w 0x1dc003409f89fa 0x206203ac07500f2 0x20b203bc8170172 0x141c003407989a6) (w 0x19c37940af8a0a 0x1e8a033c4530a06 0x1e9a07cc7ad0076 0x1a0a07fc7ad09a6)) (q (w 0x126444f41158752 0x136c1a98522822f 0x5c22b84be8233 0x5ee3618428828b) (w 0xc9c0d1c3750415 0x7562bf857d0367 0x4d410541e98b0a 0x4560af811483e7))) (q (q (w 0x32c12c85130b59 0x104c01787d682bf 0x134c503420794be 0x13fc21983048463) (w 0x1eca123c89d09f2 0xa343e182958002 0xa542be87c28537 0x8ae152829b0456)) (q (w 0x27ec14ac1a30af9 0x8aa151c589139a 0x15f41ba820b0282 0x2b414d8589139a) (w 0x23ea115c7af0f66 0x295214dc54d11c2 0x1ebc13187970456 0x273409382468457)))))))) (q (q (q (q (q (q (w 0x8ac3d980ad051a 0xa44003412794aa 0x108c194422b8afe 0x71c306863d00da) (w 0x8543eb41c786b6 0x8543d742478ff2 0xe5435942f18f66 0x42617981088607)) (q (w 0x2072193c3950749 0xe543ef4329872a 0x16d42e18a1c8697 0x354145830486a7) (w 0x228c49a4305800e 0x8542a0435b85b2 0x1fb410a84bc874b 0x202440587cb0886))) (q (q (w 0x223c24984870ff6 0xd4e2e183530b6a 0xcfa1fdc3110c29 0x179a0bdc7a702f6) (w 0x232438f433f8b26 0xcfc17d802f0b26 0x103c1ce80d0867f 0x17142cc805910f2)) (q (w 0x166323864d0c16 0x1a62052c1350149 0xbfa211c21302e6 0x15f423c850d0cb2) (w 0x2a2440742ff851a 0xe542228422884b 0x10962c9842488f7 0x22d2002c0050011)))) (q (q (q (w 0xbc40c400987a6 0x219408f85e287a7 0x22b423788ed007a 0x153436b86cf10c6) (w 0xf2429d83990356 0x20bc36a8935062e 0x24140148819005e 0x1c9408fc54d0d9e)) (q (w 0x208406f878b0eb6 0x200c3698425105a 0xb8617f82e08357 0x154440c839505d1) (w 0x1f4c3f282570426 0x16242fc82e1104e 0xbc212882d131a 0xba62a6882c85c3))) (q (q (w 0x2ad2170c2e10355 0x17542ec85c50bea 0x4444c740b7816e 0x15e401e8ab9016e) (w 0x20b406f878b0eb6 0xba205bc1eb084a 0x1fd448586e90bd6 0x446170882f084a)) (q (w 0x133c4828a2d09c5 0x20b42a689a70d9e 0x285c0f5c24f0182 0x1f94174c1991222) (w 0xb8441786d50222 0x10941ea882d0356 0x1624538805e8223 0x15142a382290dbe))))) (q (q (q (q (w 0x30416888750496 0xa3440c81db004e 0x1b3c4178905005e 0x1094416854d05fa) (w 0x1b4c08f41db8fca 0x1d6c39281db1042 0x109441680df0f16 0xe5439f411f9006)) (q (w 0x209c017881903b7 0x1b5405b42ff8426 0x1f4c10982ff105e 0x22b436888d9046e) (w 0x272c3678905109e 0x20b412d85550db2 0x2de1ae87bf084a 0x162441786d51065))) (q (q (w 0x155436788ad016e 0x1efc212882d04b6 0x10941ea8111023e 0x9340b086b4816f) (w 0x1e0c05b41118a8a 0x10241e986d4816f 0x1f4c10a87f482c3 0x1c28280da84b7)) (q (w 0xbfe0608a4c81b7 0xb206dc48101b5 0x15ec2bf85090522 0x1ea2016c58d0766) (w 0x4c06b43d3884a 0x25604a80748027 0x1d206bc22900e9 0x89c06b40758746)))) (q (q (q (w 0x1d61d0807481af 0x1392114c66301ad 0x86c1db43a18896 0x72601781c88747) (w 0x7a2048c4130121 0x110c08c43b786a6 0xf5606784708233 0xd6a0c3c711030d)) (q (w 0xe5423a435b8886 0xa8e14682a288df 0x159a238c4bb0d11 0x77c2e243198632) (w 0xf342ae436386c6 0x1fcc25d896b0fd6 0x1bac35e859306ba 0x13643f6840d0ade))) (q (q (w 0x12063fc87f10fea 0xd4c240833f0fdd 0x133c44e87d88903 0x10241ad89d3030a) (w 0xbc3f78443072a 0xd6e3d986210fd6 0x1ecc01781b50fdd 0xd6c3fa806f0f3a)) (q (w 0xd6e3f887ed0902 0xd6c3f583cd136d 0x14ba1adc4810fda 0x127c2b084090bf2) (w 0x1fbc3f6858d00de 0x121e1ad8481005e 0x10244e984cf1295 0xbc3f78443072a)))))) (q (q (q (q (q (w 0x121c2c6855f0fd6 0x1fc43f6848106b6 0x12064e0802886b7 0x8b2009c1310025) (w 0x4c63e3825f0982 0x684219837501e9 0x23943fc89cd051a 0x1ae40d681790262)) (q (w 0x1a7446b85b10c52 0x97c24484bb0b82 0x1fcc3f587b30082 0xd743fa8a851192) (w 0x1f1c1ad83530b26 0x4c63f689f70f3a 0x122c10683390a65 0x2224276872286b7))) (q (q (w 0x12f61ca83e4890f 0x12fe144828b000d 0x4c21aac42706a9 0x265448544db815a) (w 0x13b6389855489cb 0xe5420f80c90789 0x13ee37188ba883f 0x16443cc82590f89)) (q (w 0x10c410987e289fb 0x10e2218c6970b9a 0xdee20583f706f6 0x102e26f84211171) (w 0x3ac05a813b07f5 0x77c2de40b581d2 0x3a6291852d03a2 0x9cc13a88bd105d)))) (q (q (q (w 0x2fc4108199142e 0x200c1ca890d0dd2 0x20bc48881ea81d7 0x20840cc80eb05c2) (w 0x20b44018395017e 0x2fe11b811f084a 0x6aa075c237023d 0xbc41780eb05d2)) (q (w 0x109441680bf1032 0x3ae14680f4817f 0x47e3ff84d11001 0x1aa09dc4e71049) (w 0x6bc10184090bae 0x1a6c34e89cb0b62 0x1f5c2e0817304be 0x1e4c39687630082))) (q (q (w 0xe243e184d709aa 0x204c4fb87ad105e 0x201c247833f103a 0x20ac417813b091a) (w 0x3ae26780eb00d7 0x1f1421486c310bd 0x170209dc7cd0f32 0x130409d817313de)) (q (w 0x13f426780f504ea 0x84c11e413b867e 0x1e5c3d8839504aa 0x111409d87af0f72) (w 0x133c07a8275067e 0x94c109817a8277 0x1f443de88170fc6 0x3d413a833f0276))))) (q (q (q (q (w 0x1ac075848f099e 0x108c03787ca8277 0x5ee22284bb072a 0x11841d680cd12f1) (w 0x1a4c160805d078a 0x15042d987590ba2 0x1da439d87af0426 0x12ec222817b0e02)) (q (w 0x133c4d8840709ae 0x3842b4417b872a 0x108c21884b90d16 0x1ac4d884070b0a) (w 0xea2070c0eb099e 0x110437884f100de 0x5ec3de87d101c2 0xe5419f813b06e2))) (q (q (w 0x123c105807f069e 0x161431889b101d6 0x1f7203fc06b099e 0x3ac09d807f00de) (w 0x2a24287407f80d6 0x1f3425d84450846 0x1fc40b87b90fbe 0x1614075848f067e)) (q (w 0x1f2203fc13b00d6 0x1ed400687db08f6 0x3640187fd1002 0x1ce3f280730851) (w 0x1fc1e988190fa6 0x3d413a833f001a 0x123c07584cf00d6 0x47c401407f891a)))) (q (q (q (w 0x46008880a81c3 0x1ce1e980731031 0x11a443183d50489 0xa44f382670ce2) (w 0x1e9c00480e105b2 0x3d413a84070a36 0x18c44d8820b069e 0x1c843ab84cf0b0a)) (q (w 0xcfc40b83950f0e 0x3ac26887e30436 0x386035807f0262 0x10a440080090f4d) (w 0xcfc40b8395126a 0x134431987e30ba2 0xcfc1f5807301c2 0x3d413a89b1080e))) (w 0x1fc07584cf00d6 0xe7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92367500042293),(2,188188649182078803550041849860),(3,13825851550),(4,16711753881),(5,210015244574799),(6,72544183234998928697262152),(7,72544109470549429364244616),(8,1080992568866144367),(9,105014300442775),(10,136355080093915),(12,1148531167496429742),(13,8523309097),(14,1941725),(18,886422498857074025895694229602),(19,22951977030),(20,188023401308233),(21,22951976982),(22,140204444573918),(23,2089179),(27,4058747620859897782322),(28,873798943896707223),(29,69826371084310),(30,210015244501039),(33,1459208065542299714),(34,145140367032329),(36,11275534473),(37,13423018121),(44,258937625823242484991772593896565196514078413247528964),(45,71939757133108619628626082),(46,188021991727135),(47,204),(51,1148547113099542726),(52,69825095778326),(53,76775977105070229017313391),(54,14942214005766452543494),(55,140204444393625),(56,100063678775332),(57,75264487762136461076193383),(58,14295916706),(59,8855491117548277809188),(60,9150665994297548857451),(63,75264487762136468122746991),(64,8892402627248079167657),(65,1607817506322817060),(66,1333096279584350225),(67,23575750731575332442406918),(70,10939990165),(71,544758000333977082968356069426),(72,69823686492182),(73,11437553315291949621286),(74,13020446739),(76,104465886945443),(77,1243039128766054421),(78,1387154318721196068),(79,132507192058014),(81,126033542186047456325828627),(82,8560329705974935437503),(83,13892804757),(84,1080963974248136761),(85,1269911),(86,17047027771),(87,131407411994782),(90,209530649534743893315836431346626687194454929226907652),(91,131955959210096),(92,66528037658660),(93,824257148703932567),(94,4685936917166395187255),(95,72543408390673691807973470),(97,9150409311109021220904),(99,12618608890893283606610),(104,12765570287405265018909),(105,3137899),(107,13020618931),(108,1657386792661942317),(109,71032952232065437472727198),(110,7969813182946242404488),(113,2892123),(114,1677910021),(115,1657386792527847503),(116,61146779985810572598452726305787084804),(117,75264487762136464901521519),(119,8117526774614708134039),(121,819750801170038951),(122,140204444598462),(123,1486237360290619461),(124,9371927857733484871702),(126,103371791337882714293026871),(127,9371999915327724838936),(128,15121510078609214046209153087049875460),(129,15121652085187000624538223610226065412),(130,129206710624419),(131,1080990368634232943),(132,7220815149810438201591349347860486),(133,13624737989),(134,12027736557651680100423),(136,1035952721147265174),(138,1040451374918459555),(139,16711753897),(140,13578415989046484197455),(142,229254751805490),(144,115463853326510728799469599),(146,129660762420795607546544150),(147,92367097372712),(149,107212988154007),(152,2039866),(158,1585318752055173145),(159,1585318751988064281),(161,56631426170887),(162,1044962120566096035),(163,459394102711345189),(165,1914091971288031279),(167,1387139475112779811),(169,130869835760325128897200163),(170,574473698879455158262861996185),(171,1400997),(172,529536193713646644055971642487116828639238),(173,188023938105423),(174,140754602934447),(175,38386863129977942421348377),(176,16107044959),(177,12013912235),(178,129207314849988),(180,188579666862087),(181,227057674887247),(183,7379206587923457818631),(184,11437233557519181594646),(187,1044928033423900808),(191,2089281327771039405301756061679620),(193,1612358492499599401),(195,32702359267595289571606092986163790208524798263300),(198,10846928735012546469922),(199,10847144907794660253730),(202,1044935730609332360),(203,1044962118888398984),(207,819750800968704162),(208,140200014823574),(209,16040845470),(212,188022797148227),(213,1080990367829139568),(216,188572821504050),(217,1080995317913796831),(218,4169428081452656173081),(222,1490718417781882920),(227,172879228499638258845803380607088704225286),(228,4868362683607822023804939866357962),(233,1720507014755827839),(234,9445881515601370595518),(235,193134968324319696343904960528),(237,66527634874418),(238,196819964190787),(242,178125917454405),(244,9408961005856187269310),(246,119988322814695694584037380),(248,1071986469458493631),(249,14966964415),(250,860287595661549730),(254,762636956265178801441199169572),(255,227056064094281),(258,1369121227842879528),(259,778292),(260,1369155862660481064),(261,14966964382),(263,131953275027624),(267,13355951675504417628234),(271,1720507014756221055),(274,1338782651207984607975840436764676),(276,1040442027123564713),(277,1153061707239243950),(279,6328874403673288042037986860400660),(280,38387564223372723652878391),(282,1612358492768493638),(288,51509674117993261889267651377434329092),(291,17046683699),(296,633902376736029476273035395222),(301,16107044915),(302,69823804956933137469309123),(306,83571004350505),(309,1720444884227645487),(312,1058470172212977826),(315,118477608298068373619736582),(322,193137688850243785514731831302),(323,30830375736082308503060484),(327,1630372891680661578),(330,1153061707306221726),(333,544997683627630624),(337,140200014921881),(340,1630365194897940554),(342,1878046129221296178),(344,14094393462680718401630),(346,14094393464882962882622),(347,66527702081604),(348,569483248557709473859642834972),(350,193520355352645),(354,12027736546106405347394),(357,139654620708959),(358,128654135779434),(359,15705210979),(363,544994935116832809),(365,465523226537879964454676911387775179210756),(369,405366852450582597),(370,9408879922918737649830),(371,113263121064133),(373,4169446102449645043785),(375,5152326321277028219857746899058886),(376,11274706984),(377,195720250826797),(378,495226794768022015288283668530),(380,14295834821),(381,136904634491092),(382,131952670662768),(383,7969898756287098986519),(384,126456052408487),(385,3948026620170555809817),(386,8486430116046624325785),(387,72544109439018734414512264),(388,579387977797812130688010534940),(394,120410819035284),(395,188022797180995),(396,8707921672961913282722),(398,1017930627868541111),(401,8892235963821471350937),(403,3800452667581818921013),(404,139652607492179),(405,227056332455986),(407,1720444884227596335),(408,8191345281055881502916),(410,1720444884227678255),(411,9445818460807668277424),(412,14027415752),(413,1914091971422289993),(415,2040027),(416,1144042963649331311),(419,69827109462119),(421,119858981920822),(422,1116958682111205417),(424,1153038616017846344),(425,2040049),(426,1720563082667376671),(427,8892375605648637108377),(429,72846562344937012799799465),(430,17181794517),(431,38387564223372725196677199),(432,945889565199456730109268525122),(433,117572131562575955409108998),(434,100065759666233),(435,8560293671679284551816),(436,77380144848956864285180080),(437,140753663516892),(439,1751945887061426180),(441,1085498367852429514),(443,69827109462123),(445,193520154042445),(446,70126220951324678992240806),(449,131957099700276),(450,900829338626359447),(453,1153061708111864030),(455,1612347497383387183),(456,13355938164705535516714),(461,14647124667723489001476),(464,13355929156956256428111),(465,11437553315291949621273),(466,1927594522087743541),(467,139652205297727),(469,193522570068048),(470,14610172612439680614406),(471,1153061708111470767),(473,140754603040943),(475,1148554809882493118),(479,124807321936022),(483,2555858464789129534723152861593606),(489,136905304703000),(491,1368229),(495,10847144907794861588519),(498,544994384287301682),(499,4169446102448839639090),(501,1080992568865316916),(505,1080992567657488495),(509,17780270328602092265278209970992627716),(510,986405430141468826),(514,33249260510078235318992904),(517,4686017992405652463672),(520,66527366266918),(527,188022595510297),(532,188022595706905),(533,481936842678648882),(534,17047478490),(535,127004935774373),(537,14966964375),(548,195720317820963),(550,162738995658769),(551,4169446090902021226537),(552,1878059874593038386),(556,127555161366664),(558,1720444884228038747),(561,14315182367881767813124),(562,1603410121479520324),(566,120411020501188),(567,3615985226843783880729),(568,544997684499906596),(570,3615985221895981555737),(573,3984978655112862277673),(575,8855491107653075984456),(576,194070715261001),(579,14094924830806597451855),(580,11274764325),(586,29621708112329671044382740),(591,16712081577),(596,7343049350197241128486661276581930),(597,16711852233),(598,13087473813),(601,1040455773703495846),(606,544994384891281458),(607,13825990839),(608,1490995),(610,1657386792662163536),(621,17047691432),(622,463920794297745446),(625,8781690619463602692265),(626,170982581428279),(630,572023680512254008),(633,314470019054511214022663528498),(637,202868419051611),(638,100065759141929),(640,1603343596663513133),(645,69826572509257),(647,14228111443),(648,855784546461147305),(652,4685981960860928294960),(653,1396149973036736537),(655,572019282264440900),(656,1080992565644075062),(664,9445818464107210014889),(667,1153025970023948441),(673,18777515913326334015777221982027980822),(685,14094393464880949616712),(687,136903493492905),(688,1153058408100339881),(689,11585037197538547351599),(699,210563859537958),(709,16711999657),(711,130857656139946),(715,11438125340071033815102),(716,14351864145614343290884),(717,116560447348793),(718,14499438098204019703812),(719,1941739),(720,14647012050793696116740),(721,1085498367852232874),(723,1387139475112869933),(724,1044962122311393487),(725,572015983461122086),(726,1540282755110592537),(727,9408875406123158798486),(728,3547433),(729,227055728476210),(731,3252489),(732,34156213174257078814285865),(733,14315015698961427202052),(734,188181697009966716149051817988),(735,14610163604140780027908),(736,1603343596931948585),(737,1974485),(738,14351918195407746891782),(739,1974509),(740,1040435979809603759),(741,233103042428978),(742,231453774987314),(743,544997684500103247),(744,3514711),(745,3514715),(747,1585329197550215197),(749,1153057858343862378),(750,13624737991),(751,21103076649220553042591711637287256068),(752,1810645),(754,17181794524),(756,3514649),(758,1896077572711030825),(759,900819989152989241),(760,12214591542),(761,8456454161),(763,229254751608882),(764,17114685653),(765,1117021362663522410),(767,3252519),(770,140203907596478),(771,3481897),(775,3416379),(776,3416411),(781,16712032469),(782,229254751731762),(785,3449141),(786,14094393464882962882654),(787,1040432131183288470),(788,3547445),(791,3449143),(792,140754603065503),(794,3547447),(795,3252537),(796,3219787),(799,495455339551440964),(800,1076489519061254295),(804,3219781),(805,3252549),(807,2679109),(809,855784545655709849),(810,38387453497865138430500917),(814,3481929),(815,19932323896),(816,1878054926186668085),(818,4685954936513512489010),(820,8781708636060866953378),(821,188025011920918),(823,4464621031423234973737),(828,572019282331656265),(834,55012323443469328975314997),(839,11437553315291949621270),(840,13208949747144673788011),(842,1860045475479511093),(843,3449189),(847,1153044112905470111),(849,1720444884228038750),(850,1080992568865448057),(852,3383659),(853,3416427),(855,3481963),(862,3481969),(863,614064203094353954394929061943),(869,136904701550793),(878,108207716346633456886612006),(880,981884784526180375),(882,9150639029325103300719),(889,1148547113099509926),(890,65289853509026811628535944),(894,9372026982013318266932),(901,1540300897052647497),(902,8117540287063797637321),(907,13135225826743652696132),(909,8120942609),(911,17047388328),(915,1585317651738239001),(917,66527030820914),(921,9150666053117930848312),(922,1144014369366941753),(923,544989437088956466),(924,229253677752355),(927,66527634800690),(928,1720444882952609847),(934,1860040527677186101),(938,126458804101314),(940,486442641329258546),(942,17047625854),(944,1144046262451822644),(946,139654621102200),(947,1693493114512523390),(949,11437526295343385714710),(953,17047027838),(954,1080992568865448047),(960,1896074820509409321),(966,69827109437496),(1053,544989436484976690),(1054,14462598659850004201478),(1055,1582191371073917402547305542893572),(1057,1720444884026351671),(1060,3375225),(1061,544997684500291657),(1062,2809977),(1063,3383607),(1064,1585318751988457545),(1070,129208120131762),(1071,11437260579666835947545),(1072,3481957),(1073,3481959),(1075,4464621033075992297528),(1077,140203907596495),(1078,17181548747),(1079,1630363545428901930),(1081,1630365194897940522),(1082,1040435979809480854),(1085,1769969080590188548),(1093,3252551),(1095,16712081640),(1096,11990734953972924284934),(1098,13209409044480025837647),(1100,17114693852),(1102,140203907727543),(1103,2040040),(1106,66527366152197),(1107,3088753),(1110,3383679),(1112,4686017992406457630776),(1114,2040024),(1115,100063678734341),(1116,572023680512278584),(1117,210015244632155),(1118,210015244476478),(1119,4058747620859293802546),(1120,17114800360),(1123,1153061708514517182),(1126,1153054008510062752),(1131,3416421),(1132,3416373),(1133,27505239355246035083657239),(1134,3800470677032324612118),(1139,3137657),(1140,23892639749),(1141,1153061707843354831),(1142,25636626494),(1144,1612358493171146790),(1145,196819494158374),(1147,196819964190790),(1148,1612358493171146822),(1149,1585329197550215200),(1152,1612350796187099209),(1154,3383639),(1155,3449175),(1157,210015244214327),(1159,69827109306430),(1163,544997684500004920),(1166,140754602934455),(1167,1085497268139327657),(1171,1117025214779031651),(1174,4686017981958144327735),(1176,140754602025055),(1181,206716306628633),(1185,210015244001311),(1186,11363460092572981239833),(1188,140204444541097),(1194,195720653922372),(1202,100617059377302),(1203,1540282754305286169),(1205,1657386792662171721),(1206,210015244656747),(1214,66527702040612),(1215,1585318751249883161),(1217,1720444884228071518),(1220,15705358435),(1221,196819964190758),(1222,17114652847),(1224,3449191),(1228,1585329197550370889),(1230,544997683627786313),(1232,1477242807097303108),(1234,230905965559902),(1235,69827109437534),(1238,1612350796187099206),(1242,572023680713678942),(1244,128657827389637),(1246,1724940787072729168),(1249,188029844250718),(1253,3514721),(1254,17114579127),(1255,107605761446326966176481300),(1256,4685896365526550503446),(1257,4058747620860099182665),(1258,1153061708111863998),(1259,572019282264440905),(1261,4685981958111276785714),(1266,210015244656719),(1267,441404446032314418),(1269,8043757814362546061384),(1270,128656686538949),(1272,3984960621472765067305),(1273,12214247475),(1275,16711852185),(1279,141299526549670),(1280,1540282755110805583),(1281,210015244214303),(1285,210015244181535),(1291,1040435979809603753),(1294,14631469139),(1297,69827109437531),(1298,1720444883825385566),(1299,1720444883825385563),(1300,8523817070),(1303,128657088454765),(1306,9445818464106941358256),(1307,188022797328454),(1308,188025011920966),(1309,846844682090460359467689254934),(1311,1071985919434211494),(1312,11437481256048577101871),(1313,11363446580124630523949),(1317,9445818460807802511536),(1318,7969898756287098986646),(1321,17047437407),(1322,100066833408057),(1323,188022797328406),(1326,14631469151),(1328,229255087276082),(1330,15436775523),(1331,1878127502678442034),(1334,188180185373013794954013704196),(1343,14093884491596093153335),(1344,1153061156878794858),(1345,23623090193),(1348,140754200207513),(1352,14966546581),(1355,202317723713613),(1362,136355146301539),(1364,210015244656743),(1367,1080990362929848372),(1368,15704285236),(1371,188022796804115),(1372,188022796754963),(1378,118479416146543790858043398),(1385,141299458900022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2168563 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a43d28a890021 0x1a42008c33f102a 0x146c3d280091512 0x19c433a88630c6a) (w 0x3d413a83eb0022 0x1ac40f84cf0b0a 0x1fc03980eb0fc2 0x205a035c3f30023)) (q (w 0xe54039c81909a6 0x42203fc33f0022 0x19b434981af083e 0x4c4330874d0c06) (w 0x1d6c3b0817304be 0x209c22284e909d6 0x1fc24787bf0082 0x11fc2b5833f00e6))) (q (q (w 0x1ce0088775091a 0x123c03984d30599 0xf4a039c0110eea 0x164c544807301fe) (w 0x227c008856b00d6 0x1ae16883ca8023 0x1f5a039c4290fd1 0x1f0c41786970b82)) (q (w 0x324062883e80ff 0x2d40d6814d0193 0x1a6c34e85e90b62 0x1f5c12f85c102e6) (w 0xc4c18882010406 0x1aec43982a90a4e 0x1eb4020807f0d5a 0xe2425d85931512)))) (q (q (q (w 0x123c24687c3100e 0x20ac4178011113e 0x204c3c9872d0ec6 0x201a020c33f103a) (w 0x204c41781b50956 0x104412833f103a 0x294c4e9407f8f5a 0x2d608b88070652)) (q (w 0x112c05a807f0f85 0x2094008833f1056 0x10640989f70082 0xf0203fc4fb0a55) (w 0x10205aca530652 0x106409861b06a6 0x1fba070c40d1031 0x173a075c7b90036))) (q (q (w 0x193c02140ff8702 0x229c2964109858a 0x10dc0d4411f8a9a 0xc5405a40ed81da) (w 0x241413180ec8277 0x153436c85e90d9e 0xf3c23680b481db 0x4ec05880ed0f5a)) (q (w 0x1b3c4828043054e 0x16fc32582bf0a9a 0xe24403872d0f26 0xe242db80451026) (w 0x5cc0ba80e90b7e 0x1af43c9872d0fae 0x235c22f84610dae 0x20c4417854d0da2))))) (q (q (q (q (w 0x81416b87d6808b 0x77c05ac06d0c32 0x10fc08f80e70236 0xccc1968a97057a) (w 0x1e4c3b1804500ae 0x1b644e586d70d7a 0x153436888d708be 0x2d2022c82f1062)) (q (w 0x10fc21c813901ce 0x1b644e587930ec6 0x148c08f81df00a6 0x2d62a686d70d7a) (w 0x814309841506c5 0x43c21e87d702e6 0x47c29181df016a 0x1b5c35e87930ec6))) (q (q (w 0x235c23086d91396 0x20c4417854d0da2 0x25400240b580a6 0x12b4046816d0352) (w 0xc5423683cf0fae 0x10d41fc881d1026 0x1b3c482872d0ec6 0x15415f88310a9a)) (q (w 0x164178389100e 0xf3c203813d0f59 0x20741ff846d0662 0x4e40a58890811b) (w 0x6a421d81090086 0x1e4c3b18a53004e 0x272c36789050dae 0xf7402a854d0db2)))) (q (q (q (w 0x1b644e58813011a 0x20c440382bf0a9a 0x2d41c48381000a 0x235c230845f008a) (w 0x20c4417854d0da2 0x4fc0628186800b 0x664114837c808b 0x98441840558922)) (q (w 0xab2046c0410f86 0xbc3a740b58556 0x3b6245853081d3 0x10ca08dc25513a1) (w 0x4e62be85af0a12 0x812052c5a90149 0x181c226413b865e 0x4f60d2854f0dae))) (q (q (w 0x5ee3c7861b0ef5 0x9843b6413d827a 0x21209ec17b027a 0x2163c782610cbe) (w 0x22404584bb0a51 0x184184851d0022 0x1940288063009a 0x17b435d417b809e)) (q (w 0x134030830902f6 0x13c032805100c6 0xd4c3c5813d0eda 0x1fa042c76d010a) (w 0x1fe26c80890116 0x35a044c40d0c49 0x104c3c9405b80b6 0x1dc438d8407139a)))))) (q (q (q (q (q (w 0x22e2a8876d04ae 0x2a0c20484130be5 0x22e04586d91396 0xc8a09ec4091505) (w 0x162c3c7417b841a 0x61e04287690116 0x1440c3807f0571 0x18c0278065009a)) (q (w 0x1e3c1a9878b00c2 0x120409e407f8116 0x1e4c2c285610eee 0x1e3c042876900fe) (w 0x1440c382b90116 0x18c0278065009a 0x1dfa026c77b00c2 0x22c3c7804d067e))) (q (q (w 0x6e421781ba809b 0x206a028c29f009f 0x14c2030c81906a6 0xd744084063892e) (w 0x7b2032c3530b2a 0x110c46e407f843a 0xe540198031006a 0x152c00a80858e9e)) (q (w 0x2aa43b1408b88ce 0x50c1ca874f005e 0x23cc43186eb0886 0x137209ec0350066) (w 0x124c3a380350066 0x22c3af813d0eb6 0x1d8c20983c88117 0x1744045874f005e)))) (q (q (q (w 0xc401a88f30d4e 0xd41e4408b8066 0xbc3b184130062 0x1a8c447875a827b) (w 0x104c09e89070dd2 0x22e01787630116 0x1d7c01980350821 0x1d8a019c0850116)) (q (w 0xd4c3ad408581d2 0x10240b483c28117 0xd4017874f072a 0x3a604582ed0062) (w 0xc401a841302dd 0x3a43b1808b05da 0xac20980848117 0xc601880350792))) (q (q (w 0x1d4c04586cb0e8d 0xc2019c74b0066 0xc6019875f109a 0xce33582391179) (w 0xd6248845301b5 0x1641284430009 0x1fdc41180bd0fcd 0x4bc0d140859062)) (q (w 0x93400982488117 0x2f601882248027 0x16ea06dc04d02fd 0x1342df40e9809a) (w 0xc4026806c825f 0x13401885c480db 0xc402683ac827b 0xc4026883c8287))))) (q (q (q (q (w 0x5be018859882d3 0x40a0bfc0310b41 0x1672081c031009a 0xc404341878062) (w 0x13401885de810f 0xc40268ac48353 0x6be018887a835b 0x4020dcc0310735)) (q (w 0x9da080c031009a 0x16f20e8c04d0062 0xc41b741eb809a 0x75e02681d683db) (w 0x562100c04d0481 0xb6a0acc04d0062 0xf1a101c031009a 0x118a10ec04d0062))) (q (q (w 0x1340e34225809a 0x13414241c78062 0xc41fd423d8062 0x13402c4241809a) (w 0x13406440598062 0x13453640c98062 0x116026804484a7 0x3a2018c03100fd)) (q (w 0xd343f3404d82de 0x206a03fca550f82 0x3a61658409005e 0x1f8a03cc0791051) (w 0x99e41487d104ae 0x85a03cc01100f1 0x2644355846b06b2 0xd7c2b786e90dce)))) (q (q (q (w 0x2262139c44b09b2 0xa4c00c42778bc2 0x1d40c981448033 0x97622a825c828b) (w 0x576105815d000d 0x50a009c2270025 0x70412042279116 0x38c09f42418386)) (q (w 0x17fc0c640e381a2 0x12ec2dc418d8286 0x75614681d4850b 0x2944ea429386a6) (w 0xecc1468138814b 0x296052838a8273 0x150a155c5770ae1 0x9d44f987df0dc2))) (q (q (w 0xd741db88170526 0x1f3416c850b0082 0x127c40c8a890f46 0x20242c985610ffa) (w 0xab644f848f102a 0x12ec2ae867913d5 0x152c2c9861b102e 0x5a215cc8090082)) (q (w 0x152c03042c589be 0x27dc0fe40618572 0x170434e86291012 0x5cc0988819102e) (w 0xab43dc83530f9a 0x7f42fc880883fb 0x153440d406180c2 0x4a407d41fd80c2))))))) (q (q (q (q (q (q (w 0x4a61b384330416 0x17c164838d0615 0x35452642ad808e 0xab40ca800681ab) (w 0x1640f24195808e 0x85c1c88a970a4a 0xe412642ad89a2 0x20ac48b882e8073)) (q (w 0x15340ff86ce8573 0x20c4403881d104a 0x20120ffc5f90c36 0xb2e30d850b068e) (w 0x269c2708943010d 0x1b3c08788ad02d6 0x104c2a6899d0536 0x186c16588230ffe))) (q (q (w 0x59440e416b81be 0x24144d08029057e 0x153436b86cf0cba 0x5ac4188807104a) (w 0x17e430d85c30356 0xa7c22c877282cb 0x186c2fc835d002a 0x5ae0b2804b03fe)) (q (w 0x11620d5c4d91445 0x44403841ff853e 0x2ac05687650912 0xc6c1fe81ff0392) (w 0x186c2e1839f002a 0x15942cf805f0bf2 0x184c09d401586ba 0x9f409e80d90a56)))) (q (q (q (w 0x106420b86bd115a 0x22e436b86cf1162 0x136449d82630036 0x1f343d187ef0712) (w 0x6e3fe88151036 0x560b2804b0029 0x7ec24d84590ec9 0x15bc37586bd0a56)) (q (w 0x206c206838909b2 0x12c41688051046 0x2ae0d587f080e3 0x2b4025849b03fd) (w 0x54038801b0156 0x186c0b585c302ca 0x6a200dc35d0bf2 0x4fc42882150b4e))) (q (q (w 0x206445e800b04c6 0x1ea441080e10fea 0x272c00d87251006 0x1b3c36c88d9115a) (w 0x54038854d0da2 0x186c2fc816502d6 0x288c3e6401b8b86 0x54038801b155e)) (q (w 0x5942fc861b0b86 0xa4429b401582d6 0x10401780608037 0x7a2038c4130812) (w 0x4e401640ab851a 0x124c24c858d0156 0x7bc079402d891a 0x386043843c8157))))) (q (q (q (q (w 0x132079c4e50d1d 0x884189830f0382 0x1aa42d984a5094e 0x1f6c17587e0809b) (w 0x40405e41118fc6 0x45608a81f4817b 0x186209cc8ad1175 0x103c102806d80da)) (q (w 0xfdc08f843903be 0xdec54b84c3070e 0x84c1f2405780ae 0x59614a891c827f) (w 0x85c1d083130559 0x1f8c008828482d7 0x7064fb87dc8357 0x164c1ae855f0221))) (q (q (w 0xd2c3ee83530fca 0x4462c585f1067e 0x1f6c2c9835d0355 0x1f143f281110f62) (w 0x6ae3ee86cb06a6 0xd743f185210cf1 0xf3428e87db0b26 0x1f741a987e5116a)) (q (w 0x1e6c0da87da8393 0x1f8408887b10382 0x1fa401787df0356 0x12ac1a987e50392) (w 0x114c05241118fba 0x1874111804c814b 0xd2c260832a809b 0xec20d5c7e3005e)))) (q (q (q (w 0x219a0dac07505f2 0x1af40ad80e71402 0x39e36789050dae 0x706302886b0031) (w 0x3520e4c6d103f9 0x3561e781950282 0x1f7c3d186e11475 0x7a62e18808832b)) (q (w 0x7e409a8375000d 0x52c0de80f683df 0x245c25285250232 0x1af435585c10976) (w 0x235c28086d710c6 0x205a08cc54f0da2 0x9843e641bd8b82 0x5920fac0611036))) (q (q (w 0xa342c481a10266 0x1ee40d0c1990267 0x231a0fac9cd03ea 0x17043dc41f98b0e) (w 0x1b4446b81330332 0x205c40c87cd0aa2 0xa342c489d5118e 0x18440d89cd03ea)) (q (w 0x6d61e781b483eb 0x1fbc10a8a1d0e55 0x110c030881b0f9a 0x2064268811883ff) (w 0x18440d87cd0b86 0xb8c4aa41198886 0x206426880ff0552 0x1ee43d180d5092e)))))) (q (q (q (q (q (w 0x95c13082630fbe 0x72446b86ab0232 0x18440d87cd03fe 0x294c4da40ff8ffa) (w 0x206440e80611036 0x3fc40b85f90b86 0x184395881a81ff 0x85422180ff143a)) (q (w 0x131207fc7cd0fde 0x170c40c838909a2 0x205c0fe86d70d7a 0x3fc1768809002a) (w 0x23ac11540ff88ce 0x9b208cc589131a 0x46452941c987be 0x7f607f8815080e))) (q (q (w 0x46440e892d0fdd 0x95c07f881503fa 0x1f7c3e680611036 0x28fc4e1824e83ff) (w 0x23b40cc84cf04ea 0x3fc40a80eb0ade 0x20644c18817120a 0x7f40f480eb915a)) (q (w 0x1b3c0ff8119103a 0x206c07f88150aa2 0x3ac42441e980c2 0x9d450b85450102) (w 0x206c2b788ed099e 0x239c07f881500c2 0x7fc0f482610f72 0x206c3e68119103a)))) (q (q (q (w 0x7f407f881500c2 0x23ec15e82528103 0x20644aa82f30bae 0x1bcc3fe848b102e) (w 0x82c1b882e50906 0x235c38c829103de 0x146c36c89cb0da2 0x8fc0bc876b019e)) (q (w 0x1544367884f0426 0x18440d87cd04ae 0x205421681f50fbe 0x158c10140eb81fe) (w 0x275440b814f0fde 0x7f438c87b901d6 0x1b4430788d90b12 0x33c109823f120a))) (q (q (w 0x1b3c427876b019a 0x18440d82570aa2 0x10b40fa87cd0fbe 0x3ae07f88150102) (w 0x231c4ea81bd1031 0x154436888d70b12 0x10b40fa87df04ae 0x1f3407f88150102)) (q (w 0x53e07580611036 0x5a422085f7030d 0xa44105834f0966 0x3ac0c0817d029e) (w 0x8fc06780cd02f2 0x1b4410987190ed6 0x95c2a886cf109e 0x20421681f50fbe))))) (q (q (q (q (w 0x206c3e680ff102a 0x95c33740eb80c2 0x206c3e681f50fbe 0x205c463881900c2) (w 0x2054075827513aa 0x204216858901fe 0x51c00d8194829f 0x7d43ef825703f6)) (q (w 0x18440d80ff102a 0x1dc25d85250f9a 0x133c0d18817029e 0x231c2be89d51032) (w 0x213c48280eb04ea 0x154436b86cf0d7a 0x16240fa87df04ae 0x18440d87cd085a))) (q (q (w 0x2040fe80ff102a 0x8342458a4a8037 0x1de15e804280c3 0x20c2040c1730459) (w 0x4c43fb40eb8082 0xe540d883c481ff 0x209c23d87be829f 0x1994020417d8fa6)) (q (w 0x1a606080688303 0x65625382410949 0x279a0d1c02f0035 0x3aa0d8c2d914ca) (w 0x186c2c58275076e 0x19d431a851b0746 0x6f612a81310a96 0x7a601780f30081)))) (q (q (q (w 0x9540de84290036 0x1e7c3e480cb0262 0x7a409841bd8abe 0x27541a9800c83d3) (w 0x90c13a81850ffe 0x3ac31a858d10be 0xe54015815f0cea 0x32c12c81e90036)) (q (w 0x1c42a587b50f3e 0x4440de81310436 0xbd2006c9f70956 0xe541a988030b16) (w 0x1f2410a833f0036 0xa4c0c0415f8262 0x1f2410a815f0ffe 0x164c1a8801b072a))) (q (q (w 0x1c4098833f0c36 0x11d2006c4ab001a 0x287409887a114ca 0x45c26d415f85f6) (w 0x24038815e822f 0x26006889f091a 0x24088802d1181 0x2600687fb022e)) (q (w 0x4c44c483950ca9 0x1bf4008801b081a 0xbb42b583530c36 0x11bc3d2400d8012) (w 0x1bc00d813100e2 0x186c14981111312 0x152c00680eb0b1a 0x444c484c1006e)))))))) (q (q (q (q (q (q (q (w 0x16341a9861b0526 0x242a5800d01d6 0x29740d8400d8036 0x8544058009143a) (w 0xcfc00687cb0262 0x1e641038302801b 0x44400d81310fa2 0x272c4bf8194805b)) (q (w 0x25ac35c86c10d56 0xe5425d844501c6 0x186c00d80110f7a 0x1c43cb8389067e) (w 0xf4400481310e02 0x25ac3c086ba806f 0x2426d82770972 0x3d423c813280df))) (q (q (w 0x1c644f828d0232 0x34037802d09b6 0xcfc45a803707a2 0x1a1a016c61b0022) (w 0xa92037c0110272 0x236c07c40e3841e 0xe0c10a825f04de 0x1bac30786bd12d6)) (q (w 0x8dc09885750dce 0x1bc21e801109fa 0x186c19f801b0082 0x4600489f70712) (w 0x6742e480bb049d 0x4413a80e300f6 0x294c037843d026e 0xdc27e80710082)))) (q (q (q (w 0x164c4fb88b50036 0x341c4833f0c36 0x442004c02d0012 0x9dc25c807102fa) (w 0x3ac017801b0c36 0x342a5800905fa 0x26006858b06a6 0x32008c1a7028d)) (q (w 0x113c406402d80e2 0x57201bc7cb0f6e 0x275431881150966 0xbc00484530a06) (w 0x46401689490b1a 0x28744078037001a 0x252401783530012 0x2601684c1001a))) (q (q (w 0x34004858b09b5 0xc4c18780bc8013 0x11c094400d8142 0x201419387d4805b) (w 0x1304530402f8012 0x1afc3fb40378da2 0x7c2020c0090fce 0xdac02f857d067a)) (q (w 0x1be27b8587098e 0x1282038c0090939 0x2424d40a18012 0x2f600488228177) (w 0x1f52071c0090f55 0x2440840f58012 0x44600483da81f3 0x20b208ac0091009))))) (q (q (q (q (w 0x243f341178012 0x4ce00488288263 0x1ca209bc00907b1 0x243e041398012) (w 0x5760048926828f 0x30a0afc0090bb5 0x243b240c38012 0x606004873282fb)) (q (w 0x17ea0c2c0090ecd 0x2455241958012 0x160048004833b 0x3a2042c0090109) (w 0x2403f40e98012 0x69e004826680ff 0x21ca004c0090dc9 0x2f40998a2501a6))) (q (q (w 0x6a069c775022e 0xfa400d41b187de 0x49e0938146837b 0x3aa0f4c8a50271) (w 0x166c07c41ef8e6a 0x7d62f7811483e3 0x14420fec8b70271 0x12441ab41ff8512)) (q (w 0x32607280c88407 0xe2072c2a70211 0x64128403981ae 0x42614681648033) (w 0x6a02cc1cd00b1 0xc6c00d4165873e 0x83e18f801a8417 0x6a10bc4010035)))) (q (q (q (w 0xfb400d422187fe 0x6e1f8801a8457 0xc82116c3dd0859 0x4ec104423f87ba) (w 0x1660ec80588277 0x4720ecc2150929 0xd743e5411d9562 0x1b440d1811d0b12)) (q (w 0x44c0608018823b 0x5fc0878143024a 0x88c02682690386 0xc4c00683e10f8e) (w 0x11840a881cf0622 0x68c25d84a70552 0x235c36c86cf0e0a 0x84436886ab0c22))) (q (q (w 0x101c11b853f0a7a 0xa342be8375099e 0x1f3a006c9cd0b12 0x1f444ea8433004a) (w 0x15f42678375001a 0x1b5c431828d139a 0x130429e82110b12 0x3607a854d023a)) (q (w 0x343e985c30f95 0x7940a48058801b 0xe8454b85250626 0x1aec23084a510e6) (w 0x264446b86110d56 0x664d6863f0d42 0x5c264836d047d 0x2ac0cf84b1096e)))))) (q (q (q (q (q (w 0x96517880e802f 0x13609984bb022d 0x13402cc5c301f1 0x2ae1e7870c809b) (w 0x26e44f680a70455 0x6f4548801a814f 0x5b40c48152823b 0x3b2092c445038a)) (q (w 0x85c02f41498b2a 0xabc11a41518ad2 0x18e4222886f0952 0x954071415382d2) (w 0x70e0cc824e833f 0x1eb43d283470f51 0x98409341cf84c6 0x11620480448413))) (q (q (w 0xd541b0815b044d 0x8461ca88bb007a 0x247a01ac0350fc1 0x52c0b542178b8e) (w 0x184435586bd0297 0x1b4436b816d02ea 0x5ae2a680b9056e 0x4c438481190fc2)) (q (w 0x12443f042238346 0x1484111812902d6 0x1f741e785f9034e 0x11c17687090f8a) (w 0xd9405481a300fe 0xf5c0dd41298262 0x83424b817b02d7 0xd9403f80470252)))) (q (q (q (w 0x80c0aa41298262 0x5ec24b820d03ee 0x11c106816a82ab 0x4c41b2849702f6) (w 0x17c44d3416b80fe 0x37403e83068377 0x5ac02381f1079e 0x4c41b2807f0922)) (q (w 0x7de1e782fe81bb 0x37416887dd0792 0x17c42a686cf120a 0x376098836500fe) (w 0x3743f084d90375 0x5ac054812903de 0x26d409840dd8262 0x22b44b681a7006a))) (q (q (w 0x7bc03f854d0d9e 0x5040b580a90252 0x4c41b285f101ba 0x14ac267858e806b) (w 0x148435e845301bb 0x15341c4811f0dae 0x2a401a81f50396 0x1af406e41298262)) (q (w 0xe2405c86d7034e 0x2a401a81f50a9a 0x6dc0b381570262 0x834094819308ae) (w 0x1fc0cb804f03f6 0xee407883b0809f 0x1f740a2856501bb 0x2a41c482f7057e))))) (q (q (q (q (w 0x153436b865d0b2a 0x4c401f836500fe 0x372078c03503ea 0xafc3ee81450806) (w 0x1b5c32e82f700be 0x1fc054854d0712 0x7d4098803f06ca 0x15c40f740dd806a)) (q (w 0x83451a84cf09f2 0x1b3c456805f00fe 0x233413a81310a9a 0x13c03f80f101ba) (w 0x27c2e380ec81e3 0x3c40a082a101ba 0x4c41b2807f009e 0xfc16c8404809f))) (q (q (w 0xde451a8459099e 0x834569821700be 0xd40fa807f0a3a 0xfe02787e10886) (w 0x1f7400a884b034d 0x1f8401a81f50262 0x4c4027803f0152 0x280c19a8086807f)) (q (w 0xc34033404f93ca 0x1cfc16883e3034e 0xe54013802b11b6 0x175c02787e90346) (w 0x184413185f111f6 0x1b3c48288ad0da2 0x1f142a686d91396 0x1304098803503ea)))) (q (q (q (w 0xd428e80bb0fb2 0x170c0f84035807e 0x4ea01ac0350fca 0x14ac06c832f00da) (w 0xfe20c84170ada 0x19e2a688a712d5 0x260a036c05d01c1 0x343eb88e7040e)) (q (w 0x167c0d3803504ae 0x5b40e340a98152 0xbcc253828f065e 0x14944c1884308c2) (w 0x1ae437386930d5e 0x18742d985cb0eb2 0x2ac02f40bb8426 0xe4c07c822101bb))) (q (q (w 0x1e40ce80bb072a 0x12e401a859f034e 0x7bc054811701ea 0x2ec2fc81f08177) (w 0xd1403586f481c3 0xf3c526805f0182 0x68c1ca804701f2 0x12443aa857e80d7)) (q (w 0x1bd405584590576 0x7414b829d068a 0x162402383cf00be 0x1874336806b03e2) (w 0x3d410980e9072a 0x2a40ce807f006a 0x1ae05d81a301c2 0x9bc203823914ad))))))) (q (q (q (q (q (q (w 0x5b405e81010232 0x3fc17984611202 0x218c16182c10cda 0x1d6430e863b0d26) (w 0x6742e685b30b96 0x16240f885f902be 0x84c08b81390972 0x1ac08a803501ea)) (q (w 0x2ee0d180a9072a 0x1ac08a8389022d 0x167c0ce40e18152 0x14b40ba813a81e3) (w 0x218435e86e908c2 0x8ca080c5cb0b9a 0x14b409d80530136 0x235c45686290d72))) (q (q (w 0x5b423086930d3a 0x4041cb8399030e 0x175430980e101e2 0x37c25c813d02d2) (w 0x3d410981170272 0x7bc03f81a5006a 0x1baa029c0a90176 0x12e4270826b0676)) (q (w 0x137c4de89e48137 0x38429140f186fe 0x40605481170972 0x11841198ab9035d) (w 0x17f4070852d0022 0x112408084d9031e 0x18bc48386bd048a 0x1ba437586970c46)))) (q (q (q (w 0xa0c2138a0b019e 0x12e404d80f100a6 0x45410981170272 0x69401a80f500d6) (w 0x2a405d81ef00fe 0xd940cf80f48023 0x171c0084053806a 0x554031401180a6)) (q (w 0x22b448587c680d7 0x343eb854d0d9e 0x15ba04dc03504ae 0x2a61358a0b058a) (w 0x2ee008827703e1 0x45408b850b0179 0x33e05d81ef0136 0x1a1c48388ad0065))) (q (q (w 0xfd411083ab0d16 0xe2405d81ef006a 0x26c07c8117022a 0x1b40df82528067) (w 0x1c2c21e885104da 0x37c2eb839500ba 0xe2407a82130272 0x1ba4483827b022a)) (q (w 0x1bb44e586e70c1e 0x1b608b840d0e82 0x14a070c04d0461 0x26c07f803500da) (w 0x382078c0bb03de 0x6f2070c0ff0946 0x82c257801b0116 0x384099801b88a6))))) (q (q (q (q (w 0xcc078816500be 0x4401a838901f2 0x7bc04d8115022e 0x15a2019c0cf0176) (w 0x100c0f8408b8022 0x3e2045c08b0177 0x162404283930156 0x2ec04580530066)) (q (w 0x21604d80e90136 0x1244045804700a1 0x14c019807f010a 0x62c155403380be) (w 0x672028c28109de 0x13cc0f7408580ca 0x52426784f901fe 0xe5401a80f50426))) (q (q (w 0x1fc0088033010a 0x2f2042c09b01d2 0x3a401a8085005e 0x14c2ca806b0136) (w 0xbe03f80330022 0x12ba042c23b08e5 0x110c0ae80bd06b6 0x26c008807f033a)) (q (w 0x4ca045c4410066 0x2f418086650962 0x1104101815502f6 0x14c03f808b0a76) (w 0xd407a82130022 0xbc0d181ef0066 0xca045c09b01d2 0xf22032c09b00ca)))) (q (q (q (w 0x26944838991010a 0x2f4004808585b2 0xd403f80650292 0x68c0f780330022) (w 0x45404580e9005e 0x21401a40098136 0x133c08a808b01d2 0x68c0f7809b0012)) (q (w 0x4b40d84065805e 0xda44668343026a 0x16540a0820d0a72 0x1b9c35584a5061a) (w 0x2f4245809f0ade 0x14c0d3804d00ca 0x7bc03f80330022 0x26c074802f0346))) (q (q (w 0x19600484cf0116 0x19427a80850179 0xd408a8009099e 0xbc0d181ef0066) (w 0x26045809b01d2 0x14c004859500d5 0x2603f80330022 0xbba008c2c704b9)) (q (w 0x66c1ae886d071a 0x92c1268299097e 0x100c0558547036a 0x24141aa402f80be) (w 0x13a40f3823d115a 0x8ba01ac90f0d9e 0x18dc0bf8097019a 0x1184068812f02da)))))) (q (q (q (q (q (w 0x187c2e982d305e6 0x10ac227814f0d26 0x3fc10a874d074a 0x128c02681170272) (w 0xc940ce8053872a 0x37c07480f50946 0x195407f40658b86 0x1ae25180eb00f2)) (q (w 0xa8c01981d901fd 0xeec0ce80b100d6 0xf3c1c9854701d2 0x19408a80ab0592) (w 0x128c2e1840301ea 0x26418c803880cb 0x69422984670186 0x3cc0fb806c8073))) (q (q (w 0x3fc01c80330262 0xa6415080eb02fa 0x4cc0af859f0bf2 0x6a019c5c300ca) (w 0x3a44eb401b8b3e 0x45400d80398266 0x68c0b280eb0156 0x170c08b84030066)) (q (w 0x19651380ea8067 0x1ae3d489550f4d 0x3ac1c982470e7d 0x1fe11b800880db) (w 0x472042c1910025 0x275c075408b8416 0x47405383b0812f 0x52c3df409982ca)))) (q (q (q (w 0x1e7204dc6bd0f76 0x2641da409f8852 0x106c51b409982ca 0x2414205880705aa) (w 0x20ba053c5550d9e 0x22c1da40ab8dba 0x22e20181650132 0x1aa036c06d1055)) (q (w 0x56c16987390192 0x28e41ca803d08fe 0x1c5c20e88bb0cd6 0xe408b406b91ae) (w 0x1ce40644039822a 0x42c08e40b1862e 0x41402d85488177 0x35c107801080b7))) (q (q (w 0xfe4393401190ba 0x64c050847c8187 0x3f2050c6f30a06 0x24140d582130e7e) (w 0x1fd434a88268193 0x16e02d84e2819f 0x152070c9891075 0x43e740f188a6)) (q (w 0x81c45c40f38fe2 0x3dc14740fd8ec2 0x3de35588d712aa 0x1c12080c1fd0e09) (w 0x8c00f8021139e 0x86520821c803f 0x2034222874d0fd9 0x91c25e4023801a))))) (q (q (q (q (w 0x42e39f880c820b 0x1cac0d780cd0cd5 0x4a609f87d6819b 0x9d411e8a170001) (w 0x10741aa88bd007a 0x1d343fc4001846e 0x49a096c4450d9e 0x9ec3fa412784ca)) (q (w 0x22b409ac7e511da 0x2409dc5510d9e 0x22f42b68998827f 0x5061fa822109da) (w 0x5941d880bb0769 0x27e496809e8177 0x1f6c1ca80b10055 0x15b404f87c50f36))) (q (q (w 0x22ec45e80a703ce 0x88405d409f8012 0x44409d809f0163 0x1b3c48288ad0da2) (w 0x117a04fc0090aa2 0x111c395413b835e 0x13642b683950422 0x241445688bb117a)) (q (w 0x22b409a85510d9e 0x2426085510d9e 0x17a04fc09f05da 0x4d6158801b8036) (w 0x154436788ad02ca 0x27c20982210012 0x27c47381d2813f 0x27c1d3890e813f)))) (q (q (q (w 0x86c13d81c8813f 0x27a049ca7f0126 0x2364040409f8826 0x28e06280a28103) (w 0x103405483950199 0x434043829a8153 0x50c39580d11116 0x1f6450183951472)) (q (w 0x103401e89b50152 0x7c48286110982 0x279436888d711b2 0x242a786cf115a) (w 0x8842098134810f 0x1b3c456808702ca 0x27c06f80090a9e 0x17fc04987ec810f))) (q (q (w 0x279413581210286 0x1b3c42788ad0c1e 0x21c0d2854f0da2 0x21c38f80090982) (w 0x22b40e980870fba 0x4fc004854f0d9e 0x6342618448810f 0x23c424381a904fe)) (q (w 0x235c28084431162 0xcd436b88630da2 0x24e2a786cf115a 0x4ac01e81130479) (w 0x285c0e1841301ae 0x8f204fc275046e 0x26d40f180a98832 0x8dc04f87f111e2))))))))) (q (q (q (q (q (q (q (w 0x114c02d409f93ca 0x13b4058405b8a8e 0x4ac03d805b099e 0x285c0e1811101ae) (w 0x4741dc40c581e2 0x59411082c7041e 0x2cc55b80a2819b 0x235c22f813b0a76)) (q (w 0x28c05a80768147 0x2abc10a8945044a 0x235c46c801f0ada 0x272c482878d0c92) (w 0x4f40d686d10db2 0x22b419a89e51406 0x1e9200fc54f0d9e 0x218c04f801f068e))) (q (q (w 0x153c36788ad0dae 0x21c062801505da 0x1b3c45688ed04ea 0x443f5401f8a9e) (w 0x250c20f829b02ca 0x8dc209803d047a 0x464f288ed010e 0x3cc0c180a91369)) (q (w 0x2b43d9879d0022 0x241447689e5003e 0x1b5c3678863115a 0x4604382370a9e) (w 0x16c2678a230161 0x9d40e1812b00f6 0x217418e88ad11da 0x153408880750d9e)))) (q (q (q (w 0x66422980f10026 0x81c4da4013810e 0x4c00fc1cf0f9e 0x1aa008c011024e) (w 0x50404c83b1057e 0x8a407e855b0222 0x1b440438a170a8e 0x9d436c89cb120a)) (q (w 0x153c36788ad11da 0x1b3c456821f0022 0xec2035c0110a9e 0x10e427183f505ce) (w 0x1ec1c48517007e 0x4ac2ad811100fa 0x285c0e180d70452 0x22b44e588ed04ea))) (q (q (w 0x1b5c36786d90d7a 0x44042854d00ea 0x1ac00f8087034a 0x2b42448470803f) (w 0x4400f8127059a 0x17741c286688023 0x9d42428a170386 0x6642b78573099e)) (q (w 0x104c04280f108a6 0x202c4a28092803f 0x8dc3f687a10f96 0x7c47481a511b2) (w 0x1b3c45686d111ae 0x7e04380110a9a 0x1ae3d082630f95 0x4438f8011003e))))) (q (q (q (q (w 0xfcc27680f6803f 0x5a431c86d1101a 0x22b450189e5066a 0x1fb4035854d0d9e) (w 0x138a008c011003e 0x28e400084cf05a2 0x6a000c3951176 0x6000822102ca)) (q (w 0x27200fc3bd0cc1 0x41aa82090912 0x26d401e87f1047a 0x236411b87c70826) (w 0x21c4f289050da2 0x153436788ad11da 0xacc2f080ee8003 0x35c329864109c6))) (q (q (w 0x285c0cc81c30a8e 0x84400181d6807b 0x288c20684d90056 0x15343678905115a) (w 0x1ae045805e8007 0x5417683cf0006 0x2b419a8a03007a 0x279447682750002)) (q (w 0x8dc2a686cf115a 0x6043801101be 0x175c02740038fda 0x272c3fd841311f6) (w 0x153436786d9115a 0x23e203bc0df01e2 0x202c532856f003e 0x1b5c43186d1020e)))) (q (q (q (w 0x15343e586cf115a 0x400180ad00ee 0x1fca000c011010e 0x13a001c00106ee) (w 0xfc14d899d021e 0x285c114855b0712 0x1b5c35e81a504ea 0x23b42a686cf115a)) (q (w 0x37c2a686cf115a 0x21c00180ad0d4a 0x203a000c0010022 0x23a001c0010026) (w 0x884008c05f0592 0xe541c98263002a 0x2084221872b101e 0x96c3d487d30006))) (q (q (w 0x5340c640038002 0x2c0f1812302a6 0x2ac04482b50c4a 0x1b4435587751042) (w 0x1b3c45686d710c6 0x8a4088400b904e 0x88413a8099142e 0x5844078573072a)) (q (w 0x209c22285b30016 0x8dc0d2825b0006 0x24ec36788ad010e 0xbf400087a90fa6) (w 0x2c2a640038002 0x3c405f880e8017 0x203c1ca806a8027 0x4c41084430e56)))))) (q (q (q (q (q (w 0xc12d8161016e 0x352009c001010e 0x58440780bf0922 0x8dc0d280130016) (w 0xbf400080870006 0x241403940018002 0x43d681850d9e 0x88408880ba8007)) (q (w 0x140ac82248017 0x165c13c801b104a 0x84c39681650442 0x1b3c482884f0fd2) (w 0x1eb400187f9128a 0x61436888d90012 0x204c00087d7105e 0x36412940038002))) (q (q (w 0x175c47d88510042 0x201c05383890052 0xe5402e84090e5a 0x11c15080fa8027) (w 0xac0608013079e 0x84c004882f1502 0x213c36b86bd0fd2 0x1b644e586cf120a)) (q (w 0x128c00087d7030a 0x4e000881301be 0x240c280810da1 0x1fa410980130f86) (w 0x52009c0010fae 0x37411081650036 0x204c00981650442 0x10a001c0010006)))) (q (q (q (w 0x4bc32380c30712 0x1cfc1ce81b902de 0x23a009c45100ae 0x4e009801b8442) (w 0x6c00fc21303b5 0x20ac03682bf0426 0x2400182b91026 0xe00087d70fd2)) (q (w 0x138c0e1828b015d 0xb74022401b8c4e 0x209422185a7112a 0xac16880c10036) (w 0x15c1ca841f004e 0x2364131872d034a 0x1b5c43186bd0da2 0x1b644e586cf120a))) (q (q (w 0x863eb87ad1276 0x8840b280110015 0x20bc3b982470042 0x1f5c3d682630006) (w 0x14fc00940118002 0x2e415f816d025a 0xae403685c105e6 0x20bc39680111056)) (q (w 0x1af436888d704c6 0x24ec36c89cb0dae 0x204c00087d70f5a 0xbc00a40118002) (w 0xb4406087730036 0xc11680270056 0x442a686cf120a 0x2bc02d40138002))))) (q (q (q (q (w 0xf442e828b0512 0x8406e80148043 0x4c11081650ee6 0x4e00880030002) (w 0x1606a84910009 0x4b410281ed0c25 0x47c26b816d02ea 0x15341c480670172)) (q (w 0xb5c3e18005100e 0x4c41584450976 0x441787d70e5a 0x440980110006) (w 0x68c1ca80c88003 0x15443678119080e 0x24000800d0bf2 0x7ac2608a428007))) (q (q (w 0x214408f83f903be 0x4041c4899900ce 0x1b644e586d111b2 0x1f6a002c0090aa2) (w 0x68c0028351003e 0x3413b84b90b12 0xf3c01640118002 0x101c00180110922)) (q (w 0xe00081a50232 0x68c03389310009 0x68a002c00d0b12 0x13044c480090e6e) (w 0xe00085f90006 0x1c1b880a104e1 0x29422986310922 0x4644c685890a06)))) (q (q (q (w 0x1f74109810a8023 0x342b5850f0022 0x299a009c0030002 0x1b442b5850f0982) (w 0x7e00080090a9e 0x209a001c0030026 0x240d18011097a 0x3400187e50426)) (q (w 0x143c41d40138002 0x9e000856b0bf2 0x61c08181d104dd 0x4941d0839d071e) (w 0x1aac30e845110c6 0x1b4436b86db0c1e 0x1fd42a984430426 0x1c940d182770972))) (q (q (w 0x20842218027104e 0x343f282130026 0x203c00180090002 0x6844e640038006) (w 0x12d419e805e8027 0x7412583bf02c6 0xdd41d785e50866 0x162414689cd0afa)) (q (w 0xa342be80130366 0xc009c9cd0b12 0x12cc00340038002 0x140c2298631002e) (w 0x4644c685890346 0x5e39f8194800f 0x5c29e82130d09 0x9dc0124017872a))))))) (q (q (q (q (q (q (w 0x68c00380170972 0x1e000800d0006 0x1c00085f9003d 0x1ef4002809a802f) (w 0x119416b817502da 0x12e44c481a312fa 0x184436b801f04ee 0x235c00388e90d56)) (q (w 0x3410485530da2 0x1600180170002 0x208413b84b913e1 0x1f943df880f0426) (w 0xc1048007000a 0x602002c001001a 0xd24072808f042a 0x219c2f084cd070e))) (q (q (w 0x1d425c806701ce 0x10cc43a84cf04ee 0x68c1ca84070782 0x8242a986cf120a) (w 0x119c00189d5001a 0x1624146857d06ea 0x8c0008005139a 0xa344ea81a3072a)) (q (w 0x154c36780050b12 0x400680030412 0x1c1ca80ce800f 0x68c4ea85530d9e) (w 0xa3400680030412 0x1e00080050b12 0x23dc168800f018d 0x4dc0248071080e)))) (q (q (q (w 0x1b3c43189051016 0x143c18285530dae 0x8242b585f9075e 0x15f41ba84cf001a) (w 0x144e68589051a 0xe00180070002 0x162400381d50009 0xa3a000c0030002)) (q (w 0x131c07640038d56 0x542002c59509ea 0x407c40078b8e 0x3d408d80fe801f) (w 0x38c06580e9002f 0x44000813101d6 0x76019805e8023 0x460008011001e))) (q (q (w 0x53c16180cb00a5 0x341ca82130eb2 0x4cc0ce80970346 0x45c08a8011009a) (w 0x7e000813101d2 0x1fc0a6817101e9 0x16b44b38399050e 0x119c09c80e30196)) (q (w 0xa3c253801d01d2 0x1b9c31789070d56 0x45c03c896d0dd2 0x67400782ed0262) (w 0x7c008804d0266 0xcc020401d8002 0x3ac0d1839500be 0x440ce800f003a))))) (q (q (q (q (w 0x16a008c00101d2 0x6e4b2801b08ee 0xec03d84cf00b5 0x5dc00d80c10256) (w 0x2c03a831d10ba 0x114c0cc804b010a 0x1a4313400b81e2 0xf42a3816504ea)) (q (w 0x3ac007800b0042 0x2e00880130002 0x129c04881c5050d 0x25413a80c1051e) (w 0x115412486270d56 0x15411486e708ae 0xe403c896d05da 0x2c0268133033a))) (q (q (w 0x4c0cc80eb01fe 0x4e408b84670022 0x5407c400b8002 0x32c00b40118002) (w 0x56074813101c6 0x3d410989db00d5 0x3c0748015079e 0x4409880bd022e)) (q (w 0x3e200ac0010016 0x5407580178bf2 0xc433240158002 0x774309861703da) (w 0x6240e68991040a 0x14428c80d30dd2 0x694074896d0b56 0x134402681310272)))) (q (q (q (w 0x2c05e80150266 0x79200dc001022e 0x80415481d10c92 0xb7431686af01fe) (w 0x18742e5875905be 0x2410983e7117e 0x3ac0d1839501ea 0x13409984d10036)) (q (w 0x4e408b8131002a 0x400580bd0886 0x3d410a80fe802b 0xe5422e86e70c3a) (w 0x2c08b80bd0886 0x27fc1ae401b8002 0x262c0bc80cd01ae 0x6c2b786e91322))) (q (q (w 0x136400a801101d2 0x408b800b017a 0xb8c001400f801e 0x25b428f82730dce) (w 0x408b80e90a16 0x1aac35e82ac8007 0x7840e682dd0c22 0x146437386eb029a)) (q (w 0x34c00c851f04e6 0x4e4032850b0b56 0x2f426c856b0886 0x1074099804d022e) (w 0x13400580bd0006 0xe000800f0266 0x54001801301d5 0x2e2e180038002)))))) (q (q (q (q (w 0x46511800f81f2 0x151422d81ff0395 0x18c19c83730b46 0x131c10685950a6a) (w 0x133c00881508027 0xc2ca84c70026 0x1e2ca80068023 0x17c26583370ad1)) (q (w 0x4e106848b0b2a 0x4c2b583411451 0xc007800b0022 0x4601b854c8017) (w 0x42009c0070005 0x2c0078013072a 0xc2e180051016 0x1f8c49687f2800b))) (q (q (w 0x141ca841d07ca 0x2400780130982 0x1bc40940058016 0x1a7c084400b8b86) (w 0x1d742ca81c1051a 0x460028003041a 0xe543f481291055 0xc00280130016)) (q (w 0x5600780110012 0x4640fc806103e5 0x3c00a84c101c2 0x2c1ca85950012) (w 0xc00280110026 0x4002c17d0007 0xe543a680fe8017 0x67423086930346)))) (q (q (q (w 0x3d40b98017009a 0x400181470016 0x1c7a007c0590017 0x170c03780118006) (w 0x1c00540138016 0xe5401a84ec802b 0x1f1c3f982090aaa 0x5e0018409015a)) (q (w 0x20ac3eb808d0209 0x36a00bc003002e 0x8640ee898b112a 0x1874431890505e2) (w 0x1b4436b86cf03d2 0x44c4c485531016 0x231c1ca84cf0412 0x170c44e800d0212))) (q (q (w 0x8dc0018017051a 0x4c007800b0b2a 0xb3c30e400b802a 0x1bc26085530da2) (w 0x2c00483950022 0x170c00080070002 0x1e07c80018002 0x1702002c0010009)) (w 0x45c07f81730106 0x142c485c302be 0x40a380f5000e 0x580030012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1481 94)
  have u93 := (R u126 (R u96 (R u94 Z1511 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1520 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1522 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1523 94) 96) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2168563 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4108,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1170,(R u126 Z2363 126),Z3505⟩,⟨(R u71 (R Z314 u69 69) 71),Z1552,(R Z2644 u123 123),Z3746⟩,⟨Z590,Z1842,Z2841,Z3905⟩,⟨Z903,(R u48 Z2019 48),(R Z3261 u125 125),Z3998⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4154,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1234 57),Z2396,Z3564⟩,⟨(R u1 Z385 1),(R u96 (R u94 Z1629 94) 96),(R Z2699 u114 114),Z3786⟩,⟨(R u7 Z704 7),(R Z1900 u69 69),Z2875,Z3929⟩,⟨Z947,(R u121 Z2098 121),Z3321,(R Z4021 u42 42)⟩⟩,⟨⟨Z161,(R Z1345 u59 59),Z2488,Z3611⟩,⟨Z474,(R u50 Z1696 50),(R u50 Z2760 50),Z3831⟩,⟨(R u96 Z771 96),(R u70 Z1944 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3948 u90 90)⟩,⟨Z1013,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3376,Z4045⟩⟩,⟨⟨(R u7 Z285 7),Z1390,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨Z528,Z1769,Z2815,Z3875⟩,⟨(R u65 Z834 65),(R u7 Z1977 7),(R (R Z3103 u92 92) u123 123),Z3974⟩,⟨(R u7 Z1122 7),(R Z2299 u61 61),Z3425,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4114 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1189 u32 32),(R u48 (R u43 Z2383 43) 48),Z3515⟩,⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1565 96),Z2679,Z3759⟩,⟨(R (R (R Z627 u69 69) u78 78) u93 93),Z1850,Z2846,Z3909⟩,⟨Z913,(R u48 Z2028 48),(R u126 (R u96 Z3294 96) 126),Z4006⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4159,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1258 121),Z2422,Z3570⟩,⟨(R u65 Z402 65),(R u1 Z1647 1),(R Z2726 u61 61),Z3801⟩,⟨(R u71 Z721 71),(R u6 Z1912 6),(R Z2883 u64 64),Z3933⟩,⟨Z956,(R Z2112 u107 107),Z3331,Z4028⟩⟩,⟨⟨Z188,(R (R Z1370 u92 92) u123 123),(R u57 (R u50 Z2497 50) 57),Z3633⟩,⟨(R u43 Z481 43),Z1730,(R u126 Z2787 126),Z3839⟩,⟨(R u1 Z798 1),(R u70 Z1950 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3956⟩,⟨Z1043,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3385,(R Z4051 u90 90)⟩⟩,⟨⟨(R u7 Z296 7),Z1439,Z2607,Z3689⟩,⟨(R Z551 u44 44),(R Z1796 u107 107),Z2820,Z3883⟩,⟨Z847,(R u71 Z1994 71),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3981⟩,⟨Z1132,(R Z2323 u125 125),Z3437,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4120 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1216,(R u48 (R u43 Z2387 43) 48),Z3540⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1570 96),Z2683,Z3763⟩,⟨(R u6 Z651 6),Z1866,Z2853,Z3915⟩,⟨Z926,(R Z2061 u112 112),(R u126 Z3301 126),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4166,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1293 u58 58),(R (R Z2431 u107 107) u112 112),Z3577⟩,⟨Z421,(R u1 Z1656 1),(R Z2748 u125 125),Z3823⟩,⟨(R u71 Z729 71),(R u6 Z1921 6),Z2907,Z3940⟩,⟨Z984,(R Z2164 u122 122),Z3339,Z4033⟩⟩,⟨⟨(R u6 Z257 6),(R Z1374 u123 123),(R u57 Z2505 57),Z3644⟩,⟨Z495,Z1746,Z2807,Z3859⟩,⟨(R u1 Z809 1),(R u7 Z1962 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3962⟩,⟨(R u6 Z1069 6),Z2265,Z3401,(R Z4058 u90 90)⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1453 u30 30) u61 61),(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨Z568,(R (R Z1820 u44 44) u52 52),Z2829,Z3896⟩,⟨(R u50 Z858 50),(R u71 Z2002 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3985⟩,⟨(R u71 Z1150 71),(R Z2327 u125 125),Z3469,(R Z4084 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4136,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1226 57),(R u48 Z2392 48),Z3550⟩,⟨(R u1 Z373 1),(R u96 (R u94 Z1617 94) 96),Z2693,Z3780⟩,⟨(R u7 Z694 7),Z1884,Z2857,Z3921⟩,⟨Z933,(R u57 (R u43 Z2080 43) 57),Z3317,(R Z4016 u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1328,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3591⟩,⟨Z451,(R u65 Z1679 65),Z2753,Z3827⟩,⟨(R u48 Z743 48),(R u70 Z1935 70),Z2911,Z3944⟩,⟨(R Z1002 u92 92),(R Z2168 u122 122),Z3359,Z4039⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1383,(R u121 Z2531 121),Z3653⟩,⟨(R Z524 u107 107),(R u43 Z1754 43),Z2811,Z3863⟩,⟨(R u65 Z826 65),(R u7 Z1971 7),(R (R Z3099 u122 122) u123 123),Z3970⟩,⟨(R u7 Z1113 7),(R (R Z2272 u107 107) u112 112),Z3415,(R Z4063 u93 93)⟩⟩,⟨⟨(R u71 Z310 71),Z1546,Z2627,Z3735⟩,⟨(R Z577 u92 92),Z1828,Z2837,Z3901⟩,⟨Z898,Z2011,Z3245,Z3992⟩,⟨(R u71 Z1156 71),(R u48 Z2333 48),Z3486,(R Z4089 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4109,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1176,(R u126 Z2372 126),Z3509⟩,⟨Z315,Z1553,(R Z2645 u123 123),Z3749⟩,⟨Z596,Z1847,Z2843,Z3906⟩,⟨Z905,(R u48 Z2022 48),(R (R Z3263 u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4155,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1235 57),Z2398,Z3566⟩,⟨Z391,(R u96 Z1633 96),Z2700,Z3787⟩,⟨(R u7 Z706 7),(R Z1901 u69 69),(R (R Z2880 u52 52) u64 64),Z3930⟩,⟨Z950,(R u121 Z2100 121),Z3323,Z4023⟩⟩,⟨⟨Z162,(R Z1346 u59 59),(R u57 (R u50 Z2490 50) 57),Z3613⟩,⟨Z477,(R u50 Z1705 50),(R u50 Z2765 50),Z3833⟩,⟨(R (R Z787 u78 78) u112 112),(R u70 Z1946 70),(R u121 Z2942 121),Z3950⟩,⟨Z1019,(R (R u43 Z2192 43) u44 44),Z3380,Z4047⟩⟩,⟨⟨(R u7 Z286 7),Z1391,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩,⟨Z532,Z1775,Z2817,Z3880⟩,⟨(R u65 Z835 65),(R u7 Z1978 7),(R u126 Z3198 126),Z3977⟩,⟨(R u7 Z1127 7),(R Z2302 u61 61),Z3427,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4117 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1194 96),(R u48 Z2384 48),Z3517⟩,⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1566 96),Z2680,Z3760⟩,⟨(R u6 Z635 6),Z1851,Z2847,Z3910⟩,⟨Z916,Z2034,Z3295,Z4007⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4161,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1263 u90 90) u93 93),Z2424,Z3572⟩,⟨(R u65 Z405 65),(R u1 Z1649 1),Z2732,Z3803⟩,⟨(R u71 Z723 71),(R u6 Z1915 6),(R (R Z2884 u52 52) u64 64),Z3934⟩,⟨(R Z973 u52 52),Z2144,Z3333,Z4029⟩⟩,⟨⟨Z189,(R (R Z1371 u92 92) u123 123),(R u57 Z2499 57),Z3635⟩,⟨(R u43 Z484 43),(R Z1742 u114 114),(R u126 Z2793 126),Z3840⟩,⟨(R u1 Z800 1),(R u70 Z1951 70),Z3052,(R Z3957 u42 42)⟩,⟨(R (R (R Z1051 u69 69) u86 86) u93 93),(R (R u43 Z2196 43) u59 59),Z3386,(R (R Z4052 u42 42) u90 90)⟩⟩,⟨⟨(R u7 Z297 7),Z1440,(R (R Z2615 u52 52) u59 59),Z3716⟩,⟨(R Z552 u44 44),(R Z1798 u107 107),Z2821,Z3884⟩,⟨(R u50 Z849 50),(R u71 Z1997 71),Z3211,Z3982⟩,⟨(R u71 Z1142 71),Z2324,Z3443,(R Z4078 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4122 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1220 57),(R u48 (R u43 Z2388 43) 48),Z3545⟩,⟨(R u71 (R u70 Z345 70) 71),Z1578,Z2690,Z3775⟩,⟨Z686,Z1869,Z2854,Z3916⟩,⟨Z928,Z2064,(R u126 (R u96 Z3303 96) 126),Z4013⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1294 u30 30) u58 58),(R (R Z2433 u107 107) u112 112),Z3578⟩,⟨Z424,(R u65 Z1670 65),(R Z2750 u125 125),Z3824⟩,⟨(R u71 Z730 71),(R u6 Z1923 6),Z2908,Z3941⟩,⟨(R Z998 u92 92),Z2165,Z3341,(R Z4034 u93 93)⟩⟩,⟨⟨(R u6 Z261 6),Z1377,(R u121 Z2525 121),Z3645⟩,⟨Z503,(R u43 Z1748 43),Z2808,Z3860⟩,⟨Z814,(R u7 Z1965 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3967⟩,⟨(R u6 Z1073 6),Z2269,Z3403,(R Z4059 u90 90)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1454 u61 61),(R Z2620 u59 59),Z3722⟩,⟨Z571,(R (R Z1823 u44 44) u52 52),Z2832,Z3897⟩,⟨(R u50 Z860 50),(R u71 Z2003 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3986⟩,⟨(R u71 Z1152 71),(R Z2328 u125 125),Z3470,(R Z4085 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4137,Z35,Z35⟩,(R u57 Z1229 57),(R u43 Z2393 43),Z3551⟩,⟨(R u1 Z377 1),(R u96 Z1621 96),(R Z2694 u114 114),Z3782⟩,⟨(R u7 Z695 7),Z1886,Z2858,Z3922⟩,⟨Z939,(R u57 Z2081 57),Z3318,Z4017⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1330,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3593⟩,⟨(R (R Z468 u78 78) u90 90),(R u65 Z1681 65),(R u50 Z2754 50),Z3828⟩,⟨(R u48 Z746 48),(R u70 Z1938 70),(R u57 Z2926 57),Z3945⟩,⟨(R Z1003 u92 92),(R Z2169 u122 122),Z3372,Z4042⟩⟩,⟨⟨(R u70 Z273 70),Z1384,(R u121 Z2532 121),Z3654⟩,⟨(R Z525 u107 107),(R u43 Z1757 43),Z2812,Z3864⟩,⟨(R u65 Z828 65),(R u7 Z1973 7),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3971⟩,⟨(R u7 Z1116 7),(R (R Z2274 u107 107) u112 112),Z3417,Z4065⟩⟩,⟨⟨(R u71 Z311 71),Z1547,Z2630,Z3737⟩,⟨(R Z578 u92 92),Z1833,Z2838,Z3902⟩,⟨Z899,(R u48 Z2013 48),(R (R Z3258 u123 123) u125 125),(R Z3993 u42 42)⟩,⟨Z1163,(R (R Z2354 u42 42) u62 62),Z3498,(R Z4102 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1184 u32 32),(R (R Z2377 u78 78) u112 112),Z3510⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1555 u32 32),(R Z2646 u123 123),Z3756⟩,⟨Z599,Z1848,Z2844,(R Z3907 u90 90)⟩,⟨Z907,Z2023,(R u126 Z3291 126),Z4004⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4157,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1237,(R u43 Z2399 43),Z3568⟩,⟨(R u65 Z396 65),(R u96 (R Z1638 u92 92) 96),(R Z2721 u61 61),Z3789⟩,⟨Z709,Z1905,(R (R Z2881 u52 52) u64 64),Z3931⟩,⟨Z951,(R u121 Z2107 121),Z3327,Z4026⟩⟩,⟨⟨Z164,(R Z1348 u59 59),(R u57 (R u50 Z2493 50) 57),Z3620⟩,⟨(R u43 Z478 43),(R Z1715 u42 42),(R u50 Z2766 50),Z3835⟩,⟨Z792,(R u70 Z1947 70),(R u121 Z2943 121),(R Z3952 u93 93)⟩,⟨Z1022,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3382,(R Z4048 u90 90)⟩⟩,⟨⟨(R u7 Z287 7),Z1395,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3665⟩,⟨Z533,Z1778,Z2818,Z3881⟩,⟨Z840,(R u71 Z1988 71),(R u126 (R u94 Z3200 94) 126),Z3978⟩,⟨(R u7 Z1129 7),Z2304,Z3433,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4118 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1207 96),(R u48 Z2385 48),Z3524⟩,⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1567 96),Z2681,Z3761⟩,⟨(R u6 Z644 6),Z1852,Z2849,(R Z3911 u93 93)⟩,⟨Z919,Z2038,(R u96 Z3297 96),Z4008⟩⟩,⟨⟨⟨Z88,Z4162,Z88,Z88⟩,(R (R Z1291 u30 30) u58 58),(R (R Z2429 u107 107) u112 112),Z3574⟩,⟨(R u65 Z411 65),(R u1 Z1650 1),Z2738,Z3805⟩,⟨(R u71 Z726 71),(R u6 Z1918 6),(R (R Z2885 u52 52) u64 64),Z3937⟩,⟨(R Z975 u52 52),Z2156,Z3335,Z4031⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1372 u92 92) u123 123),(R u57 Z2502 57),Z3641⟩,⟨(R u43 Z490 43),(R Z1743 u114 114),(R (R Z2802 u86 86) u114 114),Z3854⟩,⟨(R u1 Z804 1),Z1952,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3958 u42 42)⟩,⟨(R u6 Z1060 6),Z2263,Z3388,(R Z4054 u90 90)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1450 u30 30) u61 61),(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨(R Z553 u44 44),Z1799,Z2823,Z3885⟩,⟨(R u50 Z854 50),(R u71 Z1999 71),Z3231,(R Z3983 u90 90)⟩,⟨(R u71 Z1146 71),(R Z2325 u125 125),Z3446,(R (R Z4079 u42 42) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1223 57),(R u48 (R u43 Z2389 43) 48),Z3546⟩,⟨Z368,Z1579,Z2691,Z3776⟩,⟨(R u7 Z688 7),(R Z1874 u5 5),Z2855,(R Z3917 u42 42)⟩,⟨Z929,(R u57 (R u43 Z2076 43) 57),(R u126 (R u96 Z3305 96) 126),Z4014⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1295 u30 30) u58 58),(R u48 Z2437 48),Z3579⟩,⟨Z433,(R u65 Z1673 65),(R Z2751 u125 125),Z3825⟩,⟨(R u71 Z732 71),(R u6 Z1924 6),Z2909,Z3942⟩,⟨(R Z999 u92 92),(R Z2166 u122 122),Z3351,Z4036⟩⟩,⟨⟨(R u6 Z262 6),Z1378,(R u121 Z2528 121),Z3651⟩,⟨Z506,(R u43 Z1751 43),Z2809,Z3861⟩,⟨(R u65 Z821 65),(R u7 Z1967 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3968⟩,⟨(R Z1079 u30 30),(R (R Z2270 u107 107) u112 112),Z3412,(R Z4060 u90 90)⟩⟩,⟨⟨(R u71 Z308 71),Z1534,Z2624,Z3724⟩,⟨(R Z574 u92 92),(R (R Z1824 u44 44) u52 52),Z2833,Z3898⟩,⟨(R u50 Z863 50),(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64),(R Z3988 u93 93)⟩,⟨(R u71 Z1153 71),Z2329,Z3471,(R Z4086 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4139,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1231 57),(R u43 Z2394 43),Z3559⟩,⟨(R u1 Z379 1),(R u96 (R u94 Z1627 94) 96),(R Z2695 u114 114),Z3783⟩,⟨(R u7 Z697 7),Z1892,Z2859,Z3927⟩,⟨Z942,(R u57 Z2083 57),Z3319,(R Z4018 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1334,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3596⟩,⟨(R (R Z472 u78 78) u90 90),Z1687,Z2757,Z3829⟩,⟨(R u48 Z752 48),(R u70 Z1940 70),(R u57 Z2927 57),Z3946⟩,⟨Z1004,(R u43 Z2181 43),Z3373,Z4043⟩⟩,⟨⟨(R u70 Z276 70),Z1385,(R Z2537 u114 114),Z3656⟩,⟨(R Z526 u107 107),(R u43 Z1760 43),Z2813,Z3866⟩,⟨(R u65 Z830 65),(R u7 Z1974 7),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3972⟩,⟨(R u7 Z1118 7),Z2276,Z3422,(R Z4066 u42 42)⟩⟩,⟨⟨(R u71 Z312 71),Z1549,(R Z2641 u123 123),Z3739⟩,⟨(R Z579 u92 92),Z1839,Z2839,Z3903⟩,⟨Z900,(R u48 Z2016 48),(R (R Z3259 u123 123) u125 125),(R Z3994 u42 42)⟩,⟨Z1164,Z2360,Z3500,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1187 u32 32),Z2382,Z3512⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1558 u32 32),Z2678,Z3758⟩,⟨(R Z602 u5 5),Z1849,Z2845,(R Z3908 u90 90)⟩,⟨Z911,(R u48 Z2025 48),(R u126 Z3292 126),Z4005⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1257 121),(R u43 Z2401 43),Z3569⟩,⟨(R u65 Z399 65),(R u1 Z1644 1),(R Z2722 u61 61),Z3791⟩,⟨(R u71 Z717 71),(R u6 Z1909 6),(R Z2882 u52 52),Z3932⟩,⟨Z952,(R u121 Z2109 121),Z3328,Z4027⟩⟩,⟨⟨Z187,Z1365,(R u57 (R u50 Z2496 50) 57),Z3632⟩,⟨Z480,Z1721,(R u126 Z2781 126),Z3837⟩,⟨(R u1 Z795 1),(R u70 Z1949 70),(R u121 Z2944 121),Z3955⟩,⟨(R Z1025 u5 5),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3384,(R (R Z4049 u90 90) u93 93)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1400 u32 32),Z2594,Z3668⟩,⟨(R Z550 u44 44),(R Z1794 u107 107),Z2819,Z3882⟩,⟨Z845,(R u71 Z1993 71),(R u126 (R u94 Z3204 94) 126),Z3980⟩,⟨(R u7 Z1130 7),Z2313,Z3434,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4119 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1212 u86 86),(R u48 Z2386 48),Z3531⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1569 96),Z2682,Z3762⟩,⟨(R u6 Z648 6),Z1860,Z2850,(R Z3912 u93 93)⟩,⟨Z921,(R Z2059 u112 112),(R u96 Z3299 96),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4164,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1292 u30 30) u58 58),(R (R Z2430 u107 107) u112 112),Z3575⟩,⟨(R u65 Z412 65),(R u1 Z1653 1),(R Z2747 u125 125),Z3806⟩,⟨(R u71 Z727 71),(R u6 Z1920 6),Z2899,Z3938⟩,⟨(R Z977 u52 52),Z2161,Z3337,(R Z4032 u90 90)⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1373 u92 92) u123 123),(R u57 Z2503 57),Z3642⟩,⟨(R u43 Z493 43),(R Z1744 u114 114),Z2806,Z3858⟩,⟨(R u1 Z806 1),Z1958,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3961⟩,⟨(R u6 Z1063 6),Z2264,Z3390,(R Z4057 u90 90)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1451 u30 30) u61 61),(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨Z557,Z1800,Z2824,Z3886⟩,⟨Z856,(R u71 Z2000 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z3984 u90 90)⟩,⟨(R u71 Z1148 71),(R Z2326 u125 125),Z3465,(R Z4081 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1225 57),(R u48 Z2390 48),Z3547⟩,⟨(R u1 Z370 1),(R u96 (R u94 Z1616 94) 96),Z2692,Z3778⟩,⟨(R u7 Z691 7),(R Z1875 u5 5),Z2856,(R Z3918 u42 42)⟩,⟨Z931,(R u57 (R u43 Z2078 43) 57),(R u96 Z3308 96),Z4015⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1322,(R u48 Z2444 48),Z3583⟩,⟨(R Z443 u42 42),(R u65 Z1676 65),(R Z2752 u125 125),Z3826⟩,⟨Z739,(R u6 Z1925 6),Z2910,Z3943⟩,⟨(R Z1001 u92 92),(R Z2167 u122 122),Z3353,(R Z4037 u42 42)⟩⟩,⟨⟨(R u6 Z263 6),Z1379,(R u121 Z2529 121),Z3652⟩,⟨(R Z522 u107 107),Z1752,Z2810,Z3862⟩,⟨(R u65 Z824 65),(R u7 Z1968 7),Z3095,Z3969⟩,⟨Z1110,(R (R Z2271 u107 107) u112 112),Z3413,(R Z4062 u90 90)⟩⟩,⟨⟨(R u71 Z309 71),Z1545,Z2626,Z3733⟩,⟨Z575,(R (R Z1825 u44 44) u52 52),Z2834,Z3900⟩,⟨(R (R (R Z896 u86 86) u90 90) u114 114),Z2005,(R (R Z3237 u59 59) u61 61),Z3991⟩,⟨(R u71 Z1155 71),(R u48 Z2331 48),Z3472,(R Z4087 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4153,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1232 57),(R u43 Z2395 43),Z3563⟩,⟨(R u1 Z383 1),(R u96 (R u94 Z1628 94) 96),(R Z2696 u114 114),Z3784⟩,⟨(R u7 Z703 7),Z1895,Z2862,Z3928⟩,⟨Z945,(R u121 Z2096 121),Z3320,Z4020⟩⟩,⟨⟨Z141,(R Z1344 u59 59),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3610⟩,⟨(R (R Z473 u78 78) u90 90),Z1693,(R u50 Z2759 50),Z3830⟩,⟨(R Z760 u32 32),(R u70 Z1941 70),(R u57 Z2928 57),(R Z3947 u90 90)⟩,⟨Z1006,(R u43 Z2185 43),Z3375,Z4044⟩⟩,⟨⟨(R (R (R u70 (R Z280 u69 69) 70) u78 78) u86 86),Z1389,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3658⟩,⟨Z527,(R u43 Z1763 43),Z2814,Z3868⟩,⟨(R u65 Z832 65),(R u7 Z1976 7),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3973⟩,⟨(R u7 Z1120 7),(R Z2297 u61 61),Z3424,Z4068⟩⟩,⟨⟨(R u71 Z313 71),Z1550,(R Z2642 u123 123),Z3741⟩,⟨Z580,Z1841,Z2840,Z3904⟩,⟨Z902,Z2017,(R (R Z3260 u123 123) u125 125),Z3997⟩,⟨Z1167,(R u126 Z2361 126),Z3501,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
