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
private def s2170241 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (lf 10994520702001000833058) (lf 129206375243971) (lf 69826572574799)) (node (node (lf 1433759) (lf 1187975) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 1728595) (lf 3080313)) (node (node (lf 14563877015) (lf 139648178307096) (lf 14563877015) (lf 14563877015)) (lf 105016045559963) (lf 121510733455517) (lf 3260685)) (node (node (lf 10805813401) (lf 136355548954736) (lf 10805813401) (lf 10805813401)) (lf 5033730115) (lf 13208364209366475784230) (lf 3195197))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (lf 3288703013) (lf 7315497029) (lf 132507192058063)) (node (node (lf 5570207763) (lf 14630838362) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 121510599237781) (lf 140753327849660)) (node (node (lf 837756402579759250) (lf 119858847760436) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107381) (lf 6376087631) (lf 3424537)) (node (lf 2751766563) (lf 5167980613) (lf 132506789159081) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 1089543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 6376005711) (lf 1974385)) (node (node (lf 10182728842672787832836) (lf 12080783412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396149973036613654) (lf 136903762026697) (lf 17249067257)) (node (node (lf 10805813397) (lf 14228602938) (lf 10805813397) (lf 10805813397)) (lf 69823216705591) (lf 193520355475488) (lf 3227943)) (node (lf 30239724216359) (lf 6912860231) (lf 130307900137643) (lf 3473751))) (node (node (node (lf 1679517) (lf 1736709) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 3691192343) (lf 16107315312) (lf 3691192343) (lf 3691192343)) (lf 12148088985) (lf 122610379350219) (lf 3260675)) (node (node (lf 86441664369572614550798358) (lf 15705210986) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866527) (lf 15772442819) (lf 3375413)) (node (lf 8486322024707295297670) (lf 128107668906183) (lf 16175177963) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 129207314800843) (lf 61030076833839)) (node (node (lf 1187857) (lf 11275395112) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 6107586627) (lf 3080313)) (node (node (lf 50031738724379) (lf 109962437656616) (lf 50031738724379) (lf 50031738724379)) (lf 105015911276699) (lf 14832803997) (lf 3211535)) (node (lf 2885984291) (lf 6644359235) (lf 8781695141208057757862) (lf 3277119))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 14832738507) (lf 140203773485287)) (node (node (lf 82814444134824463330082835) (lf 15704580202) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464594523139899412) (lf 8117540287063797563540) (lf 210015244632126)) (node (node (lf 1946378261) (lf 136351522422836) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 69825364451359) (lf 3277083)) (node (lf 3557105701) (lf 918844288368394372) (lf 1080992019110232232) (lf 3457353))) (node (node (node (lf 630801) (lf 1187973) (lf 630801) (lf 630801)) (lf 7449600047) (lf 6375989319) (lf 1657386792662171728)) (node (node (lf 117110136283283) (lf 12483436602) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 136354006204616) (lf 17249067257)) (node (node (lf 14832607389) (lf 131953878499386) (lf 14832607389) (lf 14832607389)) (lf 69823216672799) (lf 1859683) (lf 3424553)) (node (lf 56628540203047) (lf 127007486173379) (lf 1071986469458690218) (lf 3391835))) (node (node (node (lf 385041) (lf 15435874309) (lf 385041) (lf 385041)) (lf 11216124826914795126800) (lf 7583965263) (lf 9445818464106941382832)) (node (node (lf 84022336846697872777953286) (lf 17046839422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 2039977) (lf 121510733373595) (lf 3416479)) (node (node (lf 12819095707) (lf 126458467762266) (lf 12819095707) (lf 12819095707)) (lf 1564861) (lf 195720318304324) (lf 3506485)) (node (lf 26940786647049) (lf 8560226109437932765320) (lf 15906726061) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1679437) (lf 69826438291503)) (node (node (lf 663569) (lf 12214919222) (lf 663569) (lf 663569)) (lf 12148170915) (lf 14295916691) (lf 140754200363224)) (node (node (lf 10404368998033204142098) (lf 128654135607336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844221082) (lf 6376087631) (lf 3326223)) (node (lf 87650737709102135901454371) (lf 14161584323) (lf 136905372803303) (lf 3178821))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (lf 15906250925) (lf 15906513101) (lf 140203773485231)) (node (node (lf 14161191059) (lf 16644104312) (lf 14161191059) (lf 14161191059)) (lf 103915996995733) (lf 990910679573102740) (lf 141304358887647)) (node (node (lf 6241394717) (lf 14228570166) (lf 6241394717) (lf 6241394717)) (lf 1548469) (lf 140202699612319) (lf 3244321)) (node (lf 99517413499043) (lf 1630279) (lf 13355938164705535475754) (lf 3244363))) (node (node (node (lf 9887797121271134814212) (lf 11275378728) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 14966989007) (lf 1657386792527724592)) (node (node (lf 6641530511650192507012) (lf 1736849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499305) (lf 1117012018828214424) (lf 2105585)) (node (node (lf 4228128799) (lf 119860189937736) (lf 4228128799) (lf 4228128799)) (lf 12819325103) (lf 811043) (lf 3195179)) (node (lf 127005338443943) (lf 44535120453701) (lf 1941613) (lf 3178845))) (node (node (node (lf 647215) (lf 16107044869) (lf 647215) (lf 647215)) (lf 16174686381) (lf 7583965257) (lf 679987)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (lf 34638710399019) (lf 990912328639266970) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 139652607492186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2105535) (lf 1892455) (lf 3424567)) (node (lf 1333091880732491784) (lf 1663051) (lf 1957999) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 5436448837) (lf 140203907735787)) (node (node (lf 1712273) (lf 13422878792) (lf 1712273) (lf 1712273)) (lf 12282388627) (lf 121510599237843) (lf 17181802684)) (node (node (lf 120409073885339) (lf 100067638165556) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 1040479) (lf 3227925)) (node (lf 12013854883) (lf 8338874188302428700867) (lf 136904835915945) (lf 3342661))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 8707854109071898132676) (lf 9372026984762366017710)) (node (node (lf 7748434236364146507923) (lf 10201735192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307680279) (lf 1540282755110715414) (lf 140754603065534)) (node (node (lf 10805813403) (lf 131953610063926) (lf 10805813403) (lf 10805813403)) (lf 12685058205) (lf 139652943691934) (lf 3522851)) (node (lf 1368103) (lf 56630151028807) (lf 131407546245323) (lf 3342673))) (node (node (node (lf 1286277) (lf 12214902838) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 14966972615) (lf 132507192074417)) (node (node (lf 30238247673875) (lf 15436226662) (lf 30238247673875) (lf 30238247673875)) (lf 16711606441) (lf 12765570287955625000986) (lf 3195139)) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (lf 17114325167) (lf 7181459523) (lf 3244337)) (node (lf 127005875298467) (lf 1477224663142154248) (lf 7315742797) (lf 3408225))) (node (node (node (lf 1695889) (lf 17046683653) (lf 1695889) (lf 1695889)) (lf 3691421747) (lf 132505178579145) (lf 1728691)) (node (node (lf 1261025489527685140) (lf 126454038577176) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11584834534455804051498) (lf 6241869853) (lf 3326217)) (node (node (lf 2214830105) (lf 139653412798566) (lf 2214830105) (lf 2214830105)) (lf 2105505) (lf 1612349146651181094) (lf 3391803)) (node (lf 1400875) (lf 58829979607107) (lf 62129856929839) (lf 3359083))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 129207314784459) (lf 69826572574767)) (node (node (lf 1695903) (lf 10200743943) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 745555) (lf 3080313)) (node (node (lf 14563877013) (lf 98967321215016) (lf 14563877013) (lf 14563877013)) (lf 103916399648923) (lf 14832853197) (lf 3293453)) (node (node (lf 725166411895472272) (lf 139654083887216) (lf 725166411895472272) (lf 725166411895472272)) (lf 5570601027) (lf 128108608413863) (lf 3244349))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (lf 4094042157) (lf 7315628109) (lf 132507192058031)) (node (node (lf 1812127763) (lf 15435874311) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125476) (lf 119311307415701) (lf 2089087)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107373) (lf 8523604059) (lf 3490073)) (node (lf 3557072931) (lf 11953832472922519257092) (lf 136904835670185) (lf 3375433))) (node (node (node (lf 6198790635083801870468) (lf 1106053) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 7449747535) (lf 62129856946257)) (node (node (lf 10182836931262867980292) (lf 12214255633) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11437260579116744491030) (lf 119311307448473) (lf 17249067249)) (node (node (lf 14832378013) (lf 119859250413626) (lf 14832378013) (lf 14832378013)) (lf 69823216705583) (lf 1585318752055590944) (lf 3309863)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 131407411962059) (lf 3490135))) (node (node (node (lf 1679533) (lf 1736837) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 5436465229) (lf 9445818464107210014896)) (node (node (lf 2080563219) (lf 16643981329) (lf 2080563219) (lf 2080563219)) (lf 16711590057) (lf 122610379350171) (lf 3293443)) (node (node (lf 10805829787) (lf 16107864176) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 15772442787) (lf 3391797)) (node (lf 1384489) (lf 128107132035269) (lf 132507057873101) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 139273) (lf 12080021511) (lf 139273) (lf 139273)) (lf 92484965266054652776169490) (lf 6107586579) (lf 141303956185305)) (node (node (lf 50031738740763) (lf 14228455464) (lf 50031738740763) (lf 50031738740763)) (lf 105015911211163) (lf 995415378645057692) (lf 3244303)) (node (lf 3422855203) (lf 6644392003) (lf 1044962122311188646) (lf 3309887))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 11611234469) (lf 15906480331) (lf 131407411994831)) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (lf 1387141674136010772) (lf 990910679573217428) (lf 210015244501054)) (node (node (lf 6241361947) (lf 139650057355316) (lf 6241361947) (lf 6241361947)) (lf 12685107381) (lf 8523604047) (lf 3490079)) (node (lf 3557138469) (lf 954873085387358340) (lf 1117024664621220008) (lf 3490121))) (node (node (node (lf 368669) (lf 10200743941) (lf 368669) (lf 368669)) (lf 91277957943850287122169894) (lf 7449731143) (lf 1657386792662171696)) (node (node (lf 117108525703317) (lf 13422362641) (lf 117108525703317) (lf 117108525703317)) (lf 1499317) (lf 119311240331416) (lf 17249067249)) (node (node (lf 8117414157133615939732) (lf 136351925076026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11732412989545260630046) (lf 843875) (lf 3457321)) (node (lf 88858040197222780681601030) (lf 927851487757353094) (lf 1071986469458493610) (lf 3440987))) (node (node (node (lf 647185) (lf 15436128358) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 5436448841) (lf 9445818463007429755056)) (node (node (lf 711652314142883974) (lf 92369177608216) (lf 711652314142883974) (lf 711652314142883974)) (lf 2039961) (lf 999920078253867210) (lf 3449251)) (node (node (lf 14966579355) (lf 128657491050586) (lf 14966579355) (lf 14966579355)) (lf 17248542909) (lf 195720318304292) (lf 3522869)) (node (lf 1333091880732508196) (lf 8560262138234951729288) (lf 16175177933) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 5436448843) (lf 110620845065368920025317422)) (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 14698569923) (lf 17248919773)) (node (node (lf 87421711769747) (lf 131952670539816) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844155546) (lf 8523604059) (lf 3391763)) (node (lf 11208532131) (lf 15235326147) (lf 132506789404873) (lf 3195205))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (lf 15906218149) (lf 14832738501) (lf 140203773452495)) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 6376022087) (lf 141304358756543)) (node (node (lf 4093878293) (lf 119858981978166) (lf 4093878293) (lf 4093878293)) (lf 1548461) (lf 139652943790286) (lf 3277089)) (node (lf 774711505958748292) (lf 4899528771) (lf 13355938164705535279146) (lf 3293515))) (node (node (node (lf 1286289) (lf 12080021509) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 16040730831) (lf 132507192107241)) (node (node (lf 7822122132367603810436) (lf 14630469649) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499289) (lf 1794139) (lf 17249018097)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 12819325087) (lf 7181492323) (lf 3440943)) (node (lf 127005875314855) (lf 44535120437257) (lf 7584194667) (lf 3342685))) (node (node (node (lf 9961593105864873607174) (lf 16107217008) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686377) (lf 101553901283135817486237712) (lf 203416228479026)) (node (node (lf 18143619768341) (lf 109961363914776) (lf 18143619768341) (lf 18143619768341)) (lf 34638710399003) (lf 999919527894007962) (lf 3383707)) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (lf 1548465) (lf 61029808365639) (lf 3473719)) (node (lf 128104447402149) (lf 50032947060803) (lf 62129856929895) (lf 3424615)))) (node (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 1417261) (lf 6241787981) (lf 132507192090831)) (node (node (lf 1204243) (lf 1736711) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 119311307530389) (lf 17181671612)) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504365) (lf 778271) (lf 3277077)) (node (lf 8338730055520019054755) (lf 1613893) (lf 128108608430249) (lf 3162439))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 1695823) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 11274616849) (lf 1220629) (lf 1220629)) (lf 1396149973036711974) (lf 188022797254678) (lf 140754602934462)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 6376104017) (lf 3227941)) (node (lf 25841275035683) (lf 6912811079) (lf 131407546245291) (lf 3359063))) (node (node (node (lf 1417349) (lf 12482723845) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 16040714439) (lf 141303419347177)) (node (node (lf 1677910035) (lf 15704342545) (lf 1677910035) (lf 1677910035)) (lf 1482921) (lf 12765570287955624935450) (lf 3219847)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (lf 17114325151) (lf 15772475619) (lf 3309873)) (node (lf 127005875364007) (lf 1477224663142137864) (lf 7315742765) (lf 3440993))) (node (node (node (lf 1302663) (lf 17046741118) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 941365585509941392) (lf 15168323762)) (node (node (lf 1261021641035644936) (lf 128653061865496) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584834534455804051482) (lf 1567303803656044572) (lf 3178765)) (node (node (lf 10625473221738958618640) (lf 131957099724906) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1153025970829394080) (lf 13208364209366475784230) (lf 3440955)) (node (lf 58827831877675) (lf 12175256455500821782594) (lf 69826572574823) (lf 3391851))))) (node (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 120410416439491) (lf 69826438324327)) (node (node (lf 1695919) (lf 10201653272) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 680003) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 100066832859176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 14832853149) (lf 3326221)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 5033746499) (lf 1071984270166999238) (lf 3277117))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (lf 7315267629) (lf 14027432139) (lf 140203907735759)) (node (node (lf 5570224147) (lf 15436144742) (lf 5570224147) (lf 5570224147)) (lf 1387141674136125460) (lf 121510330671253) (lf 69826438225983)) (node (node (lf 1286173) (lf 128654940913716) (lf 1286173) (lf 1286173)) (lf 1548475) (lf 6376087583) (lf 3162395)) (node (lf 29140078370853) (lf 117111478853827) (lf 1117024664621465800) (lf 3408201))) (node (node (node (lf 237585) (lf 1187845) (lf 237585) (lf 237585)) (lf 4228243495) (lf 5302214727) (lf 62129856946225)) (node (node (lf 117108257235091) (lf 12215001142) (lf 117108257235091) (lf 117108257235091)) (lf 12819292339) (lf 136903762026649) (lf 2105599)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 69823216705567) (lf 193520355377184) (lf 3375401)) (node (lf 56628540153895) (lf 127007083520195) (lf 129207851638955) (lf 3539287))) (node (node (node (lf 918828892453732484) (lf 14630469637) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695672361) (lf 5436465225) (lf 8892402629997261095088)) (node (node (lf 3691175955) (lf 16644186232) (lf 3691175955) (lf 3691175955)) (lf 16711590041) (lf 121510733439179) (lf 3326211)) (node (node (lf 14966595743) (lf 16644735096) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 1053968771877191842) (lf 3424565)) (node (lf 26940786663461) (lf 128107668906181) (lf 132507057873069) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 981897982156300482) (lf 69826438324271)) (node (node (lf 270353) (lf 12080701492) (lf 270353) (lf 270353)) (lf 12282405043) (lf 14698586323) (lf 17249018073)) (node (node (lf 50031738707987) (lf 119858042454056) (lf 50031738707987) (lf 50031738707987)) (lf 102816351084699) (lf 1826911) (lf 3260687)) (node (lf 2886000675) (lf 13356277955) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 12684992683) (lf 14027432133) (lf 131407411994799)) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (lf 12685058227) (lf 972894631594852500) (lf 1720444884026638398)) (node (node (lf 2214830101) (lf 102266795671606) (lf 2214830101) (lf 2214830101)) (lf 12685107373) (lf 8523603999) (lf 3178785)) (node (lf 88253503491431971867082756) (lf 954875284410613892) (lf 1925227) (lf 3162443))) (node (node (node (lf 630813) (lf 10201636888) (lf 630813) (lf 630813)) (lf 11879702699) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 117110136316053) (lf 13422960712) (lf 117110136316053) (lf 117110136316053)) (lf 12282405017) (lf 136354006204568) (lf 17249018097)) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (lf 11732696719070832476190) (lf 876643) (lf 3522857)) (node (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 1062978719843958954) (lf 3490139))) (node (node (node (lf 385055) (lf 15704342533) (lf 385055) (lf 385055)) (lf 16174686383) (lf 62127843418185) (lf 811091)) (node (node (lf 819738705199775878) (lf 98966247473176) (lf 819738705199775878) (lf 819738705199775878)) (lf 1116992775226982552) (lf 999920078253867162) (lf 3482023)) (node (node (lf 14966579351) (lf 131956025983066) (lf 14966579351) (lf 14966579351)) (lf 1564849) (lf 195719646969892) (lf 3359031)) (node (lf 1333088032240467976) (lf 8560262142083443769480) (lf 16175177901) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 5167996997) (lf 110621361574202983892762670)) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (lf 12550856883) (lf 14698569875) (lf 15906611389)) (node (node (lf 102815008792731) (lf 136350717116456) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 6376087583) (lf 3178773)) (node (lf 11476967587) (lf 13624729795) (lf 132506789404841) (lf 3227973))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 15906480325) (lf 140203773452463)) (node (node (lf 12013756563) (lf 17046757502) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 5570617367) (lf 140203773386943)) (node (node (lf 6241361941) (lf 126456051843126) (lf 6241361941) (lf 6241361941)) (lf 1548445) (lf 122610177917086) (lf 3293473)) (node (lf 810740302977712260) (lf 56629748359235) (lf 13355929156955920744490) (lf 3342667))) (node (node (node (lf 1417361) (lf 12080685108) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 14966972619) (lf 132507192107185)) (node (node (lf 7822230220957885309060) (lf 14630920282) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 2039991) (lf 51133398278219) (lf 3162371)) (node (node (lf 2080595991) (lf 128656283091016) (lf 2080595991) (lf 2080595991)) (lf 17114325179) (lf 6913024067) (lf 3178801)) (node (lf 100617059360931) (lf 1477224663142154308) (lf 62129722712141) (lf 3318163))) (node (node (node (lf 1302673) (lf 16643981317) (lf 1302673) (lf 1302673)) (lf 8855234388183685070992) (lf 114912858317001) (lf 1859795)) (node (node (lf 13745439023113) (lf 14228324376) (lf 13745439023113) (lf 13745439023113)) (lf 34638576115755) (lf 1810525) (lf 3178761)) (node (node (lf 2214846493) (lf 131956831289446) (lf 2214846493) (lf 2214846493)) (lf 2105533) (lf 61029808136231) (lf 3506487)) (node (lf 15637749927) (lf 58829979623499) (lf 69826572574827) (lf 3457383)))) (node (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (lf 3288703019) (lf 7315529805) (lf 132507192090799)) (node (node (lf 1543675923) (lf 1736839) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 121510330785941) (lf 140753327849660)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 8523604047) (lf 3162391)) (node (lf 1351717) (lf 4899512387) (lf 136905372803273) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 5436465227) (lf 9372026984762365821102)) (node (node (lf 29138736029715) (lf 11275477032) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973036711958) (lf 188021991850006) (lf 1153061708313116862)) (node (node (lf 12684861595) (lf 139650191573046) (lf 12684861595) (lf 12684861595)) (lf 34638576148527) (lf 6376005665) (lf 3162407)) (node (lf 30239321546787) (lf 5302181955) (lf 130307900334283) (lf 3408215))) (node (node (node (lf 1679493) (lf 12483338298) (lf 1679493) (lf 1679493)) (lf 16040583343) (lf 16040845519) (lf 141303419347153)) (node (node (lf 30238650343447) (lf 15704662122) (lf 30238650343447) (lf 30238650343447)) (lf 1482905) (lf 12765561280206010400794) (lf 3227907)) (node (node (lf 6375596055) (lf 14631469146) (lf 6375596055) (lf 6375596055)) (lf 140200551866551) (lf 15504007363) (lf 3326257)) (node (lf 6715398561535624495238) (lf 128106595147973) (lf 7584194637) (lf 3473761))) (node (node (node (lf 1433735) (lf 1187847) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 1080978823360118928) (lf 2039929)) (node (node (lf 1261025489527685128) (lf 131951596797976) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11584825526706189451290) (lf 121510733455565) (lf 3195149)) (node (node (lf 10805829789) (lf 136355146301546) (lf 10805829789) (lf 10805829789)) (lf 1597507) (lf 1612345298024710182) (lf 3522875)) (node (lf 58827831894059) (lf 12175328513094859710530) (lf 62129856897103) (lf 3441003))))) (node (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 129206509461699) (lf 61030076833871)) (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 679955) (lf 3080313)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 105015911276715) (lf 14832804045) (lf 3162383)) (node (lf 2617548835) (lf 5570617411) (lf 1071984270166999206) (lf 3309885))) (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (lf 4094009381) (lf 13758980293) (lf 140203907735727)) (node (node (lf 3422773267) (lf 15704342535) (lf 3422773267) (lf 3422773267)) (lf 1387137825643986964) (lf 990910679573217476) (lf 210015244632158)) (node (node (lf 2214830107) (lf 131953475846196) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 69825364451407) (lf 3195163)) (node (lf 3020234789) (lf 117111747322053) (lf 1117024664621465768) (lf 3424585))) (node (node (node (lf 368657) (lf 1089553) (lf 368657) (lf 368657)) (lf 7449468967) (lf 7449731147) (lf 62129722499121)) (node (node (lf 117108525670547) (lf 12482723857) (lf 117108525670547) (lf 117108525670547)) (lf 12282388647) (lf 136903761928345) (lf 141304358969585)) (node (node (lf 14832345237) (lf 128655343566906) (lf 14832345237) (lf 14832345237)) (lf 69823216672815) (lf 193520221159456) (lf 3408169)) (node (lf 56628540137507) (lf 127007486189767) (lf 1071986469458690250) (lf 3359067))) (node (node (node (lf 253969) (lf 14630821978) (lf 253969) (lf 253969)) (lf 11215841098488869093392) (lf 62127843434569) (lf 9445818464107209818288)) (node (node (lf 3691241495) (lf 17046683665) (lf 3691241495) (lf 3691241495)) (lf 1384601) (lf 121510733439131) (lf 3350935)) (node (node (lf 10671579287) (lf 17047388286) (lf 10671579287) (lf 10671579287)) (lf 9371806279240076607646) (lf 7315431461) (lf 3473717)) (node (lf 22542605918217) (lf 7969930299079227113608) (lf 15906726093) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 1053955576194228418) (lf 69826438291535)) (node (node (lf 401425) (lf 12214255623) (lf 401425) (lf 401425)) (lf 12550840499) (lf 14295916739) (lf 16712016089)) (node (node (lf 10404224882845128286226) (lf 126455112319016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221098) (lf 778331) (lf 3293455)) (node (lf 3422904355) (lf 13624713411) (lf 1071983720075411622) (lf 3547567))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (lf 15906218155) (lf 14832771277) (lf 140203773485263)) (node (node (lf 12013707411) (lf 16643981319) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 990909030104334484) (lf 1720444884026638398)) (node (node (lf 4093911069) (lf 109963377180726) (lf 4093911069) (lf 4093911069)) (lf 12685107357) (lf 140202699612367) (lf 3211553)) (node (lf 99517145063587) (lf 954875284611965060) (lf 13355938164705535475786) (lf 3195211))) (node (node (node (lf 630829) (lf 11274616837) (lf 630829) (lf 630829)) (lf 12819243183) (lf 14027448519) (lf 1657386792661942320)) (node (node (lf 117110136348821) (lf 1736721) (lf 117110136348821) (lf 117110136348821)) (lf 16711606453) (lf 136354006106264) (lf 2105593)) (node (node (lf 2214846487) (lf 14228717640) (lf 2214846487) (lf 2214846487)) (lf 12819325111) (lf 811075) (lf 3162411)) (node (lf 127004935774371) (lf 1646665) (lf 1071985919098699946) (lf 3539291))) (node (node (node (lf 647199) (lf 15704563818) (lf 647199) (lf 647199)) (lf 11879686313) (lf 7583965261) (lf 811059)) (node (node (lf 819742003734659206) (lf 100065759117336) (lf 819742003734659206) (lf 819742003734659206)) (lf 1531963) (lf 999920078253801626) (lf 3514795)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (lf 1564833) (lf 195720318058532) (lf 3408183)) (node (lf 1333091880732508168) (lf 8560262142083443753096) (lf 1080994218401956012) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 7315497035) (lf 132507192090855)) (node (node (lf 1450129) (lf 13422362631) (lf 1450129) (lf 1450129)) (lf 12282388643) (lf 981901281160872082) (lf 17181802716)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 855786745484361882) (lf 778319) (lf 3195157)) (node (lf 11476983971) (lf 14161600707) (lf 136904835915977) (lf 3293509))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 15906611405) (lf 9372026984762366017742)) (node (node (lf 14161240211) (lf 10200743953) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 188022797254726) (lf 140754603065566)) (node (node (lf 6241624093) (lf 128655075131446) (lf 6241624093) (lf 6241624093)) (lf 12685058221) (lf 139652943790238) (lf 3457315)) (node (lf 810742502000967812) (lf 5302198343) (lf 13355938164155175485482) (lf 3178833))) (node (node (node (lf 1679505) (lf 12214255621) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 16040714443) (lf 141303419363561)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 12282306713) (lf 12765570287955625001034) (lf 3187075)) (node (node (lf 4228112411) (lf 131954818023496) (lf 4228112411) (lf 4228112411)) (lf 17114325175) (lf 6913024035) (lf 3211569)) (node (lf 127005338427555) (lf 1477220814650114056) (lf 62129722712109) (lf 3375457))) (node (node (node (lf 1433745) (lf 16644087928) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 132505178595529) (lf 1859763)) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (lf 34638576115739) (lf 6241869901) (lf 3227913)) (node (node (lf 2214846489) (lf 136354877866086) (lf 2214846489) (lf 2214846489)) (lf 2105521) (lf 1612349146651181126) (lf 3522871)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 62129856929871) (lf 3506535)))) (node (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (lf 3020251173) (lf 6241755205) (lf 140203907735783)) (node (node (lf 1812111379) (lf 14630469639) (lf 1812111379) (lf 1812111379)) (lf 6863008549520194945170) (lf 117112149942421) (lf 15839494332)) (node (node (lf 120409073868947) (lf 14228553780) (lf 120409073868947) (lf 120409073868947)) (lf 1423171021246398492) (lf 8523603999) (lf 3277079)) (node (lf 29139809902627) (lf 5167947843) (lf 136905372803241) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 1105925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 5436465223) (lf 9372026984762097385646)) (node (node (lf 29139004497941) (lf 12080021521) (lf 29139004497941) (lf 29139004497941)) (lf 1396146124410372118) (lf 188022797156374) (lf 140203706269886)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 34638576148511) (lf 193520355475536) (lf 3211559)) (node (lf 56627600613411) (lf 6912794691) (lf 130307900334251) (lf 3424599))) (node (node (node (lf 1417373) (lf 13422862408) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 141303419314353)) (node (node (lf 2080579607) (lf 16107044881) (lf 2080579607) (lf 2080579607)) (lf 2039989) (lf 12765570287405265141786) (lf 3252619)) (node (node (lf 6375858207) (lf 15436775526) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 15504007331) (lf 3277107)) (node (lf 8486285992611741450374) (lf 119311039013063) (lf 7584194605) (lf 3490145))) (node (node (node (lf 1695879) (lf 1105937) (lf 1695879) (lf 1695879)) (lf 3557187603) (lf 1080978823225868432) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 136349643374616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11584834533905444192282) (lf 14832853205) (lf 3244301)) (node (node (lf 10805829785) (lf 139653681234026) (lf 10805829785) (lf 10805829785)) (lf 4765294659) (lf 1612349146650951718) (lf 3178813)) (node (lf 58827831861283) (lf 129206509478091) (lf 62129856897071) (lf 3457387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec090807500c9 0x1924c3c025015a 0x171a4c4c121000a 0x20724c5c393071e) (w 0x19cc34088111066 0x263e3848072931b 0x1cc36c882d0e11 0x71c0e489918006)) (q (w 0x26561a086a89327 0x265e14783210621 0x26662f485e700c9 0xeec4cdc7ef0aed) (w 0x207433f499d8de6 0x1eec4d0c6f3133f 0x26960ce856a9347 0x20744d3c8330ed9))) (q (q (w 0x1b5441586fa9353 0x26b600189ab80a2 0x26be2b0840b0b99 0x15e24d8c6d50005) (w 0x1b6c37e49b38be6 0x1c244dac0510dfb 0x8d42158064936f 0x5a4dcc5c90b9e)) (q (w 0x26624ddc29b053a 0x140c03249bd865e 0xc0d589aa937f 0x266e379899a9357) (w 0x21a4e0c55b0cf5 0x1a624e1c5310a5e 0xaea358c5bb0d62 0x38415e49c5838a)))) (q (q (q (w 0x272637687e8938f 0x13b24e5c3530621 0x5bc27649cd823e 0x203c3fa49cf8622) (w 0x39c072899293a3 0x2756417881e93a7 0x1b0c35b49d78fca 0xc0c27649d98c4a)) (q (w 0x10ac34b49db8cf2 0x66e0dc819a93bb 0x277e215822f00c9 0x21a4f0c6c70d6d) (w 0x20cc3fc49e384ba 0x15342e985b08ff3 0x279e10985ce93cb 0x1e424f1c45b13c5))) (q (q (w 0x8023d6c7ad1056 0x153c001423b8476 0x27724f4c6db0db2 0x152c2b549dd8852) (w 0x27b6219806493d7 0x1a624f7c8330fdd 0x1d8a4f8c6c50662 0x27ce34289d593aa)) (q (w 0x12da4fac61f0cd1 0x27de24185210782 0x1c2c4fcc81b0f3d 0x27f6411883693f7) (w 0x12dc35789ff8f7e 0x12dc22685769403 0x20943444a038782 0x1bbc3d54a058dda))))) (q (q (q (q (w 0x2816502874a8f57 0x281e00f801d054d 0x1b1434b4a0984f6 0x19ca506c5d11417) (w 0x206c3a04a0f84ee 0xa6414b80169423 0x285640788249427 0x152c2b64a178f52)) (q (w 0x207c37487e51433 0x286e010801f0d0a 0x202a50ec3b90aed 0x1a1250fc8211046) (w 0x20cc4184a2193ae 0x1aa4512c81d1447 0x28a62fd8a278d12 0xa9a515c9c90ecd))) (q (q (w 0x1a1440f882f0ec6 0x28be5128682945b 0x1a0a518c33300c9 0x1bc43b54a33903e) (w 0x28d64f982a28ed7 0x7b250aca150e95 0x7c00d8a37940a 0x28ee28986aa9473)) (q (w 0x15e43f8c6e90fe1 0x1d140f64a3d8fca 0x7b23a2c76d0de6 0x28fe3b186e90e8e) (w 0x1ae2520c5070d2d 0x1bb43a54a438c3e 0x20944e885788e97 0x1bcc403864a948b)))) (q (q (q (w 0x18043534a479062 0x12dc22586a69493 0x1a0c51286aa9497 0x293e1928310949b) (w 0x2932528c40b09e1 0xa545274a538a32 0x1c9e4168726949f 0x1c9252ac28f0621)) (q (w 0x1bac41047259056 0x29661d384a694af 0x1a422c0c6050b01 0x27f43544a5b8b3a) (w 0x297e3f0872294bb 0x1f92530c5ed00c9 0x28bc3534a63905e 0x299e417876294cb))) (q (q (w 0x1514534c4430d4d 0x16443484a6b8a3a 0x29be37587da94db 0x1f5a538c259010d) (w 0x1ada539c6a71446 0x116c3344a758c66 0x1d1e531874694ef 0x161a53cc5190d55)) (q (w 0x17ec2bc4a7b83a6 0x152c2be4a7d8a96 0x2a062a5857694ff 0xb5442b4a838bf6) (w 0x17ac5304a8581c2 0x8400f8a18950f 0x1bcc3f1856c9433 0x288c3f14a899062)))))) (q (q (q (q (q (w 0x1d2641187489517 0x1d32546c60f0d4d 0xcc434d46f18de2 0x1bcc3f78a7e8e9b) (w 0x9e41534a7f933e 0x2a4650c8868951f 0x1362549c6770b91 0x151254ac4830a1e)) (q (w 0xcec53c4a9788e2 0x1cc37387109533 0x1c462208a688dcf 0x7c00e82791459) (w 0x213c0dc8a38945b 0x9dc1a782d10592 0x28e650482a710b6 0x154c534c3bb0aed))) (q (q (w 0xb2c51c88529537 0x1a0c40f86e90ec6 0x1e023b1c01f003a 0x35c3b14781905a) (w 0x38442b8a8510ea 0x1c3440087888ec7 0x28e6039834b0f13 0x1efa542c8330f75)) (q (w 0x27fc25b4a9d9046 0x2a8641987e2953f 0x21d43b182eb1095 0x2a962ad85849547) (w 0x2a9e2a481b90b0d 0x163a554c34114f1 0x203c3d44aab8372 0x2ab652b867e8f53)))) (q (q (q (w 0x2982557c6e91465 0x1a9a530c143086e 0x164c2c34ab18be2 0x2ad61e385849567) (w 0x26fa55bc3570d75 0x1a6419989bf8a0a 0xcd434d4ab98d2e 0x17ac4df80651577)) (q (w 0xeb255ecab90bda 0xd6c4f14abf8866 0x28c2560c6b70d76 0x14245434a31866a) (w 0x2902561c69b0d32 0x1b445618a310bd6 0x2b1624684ec9483 0x2b1e1c784270759))) (q (q (w 0x4341fc83f51359 0x7fc26c84d70212 0x19ac4704ac983f6 0x2b361dd84b69597) (w 0xc3a4d8c6d71361 0x28842b44acf8676 0x2b4e33f88e495a3 0x14256ac2e71179)) (q (w 0x166c2c246fb8df6 0x25c36189f495af 0x1b0c47049f58132 0x2b662f885f30d72) (w 0xf3256dc27b1191 0x2b7616c81e1002a 0x1bcc40e868511ca 0x6e41d8857b0fde))))) (q (q (q (q (w 0x19a40fb83e90be2 0x1e403b88810b42 0x15c404c80970126 0x1bb43b982be95bf) (w 0x23043fa827901c2 0xb64171857b118a 0x7dc1dd85f10372 0x13142cf88b90cd2)) (q (w 0x15ee04c80970126 0x22406c80dd1325 0x23a23b9c87d108a 0xaf256cc60515b2) (w 0x230445c82790ee6 0x2b6419d82db05ce 0x2b6630382d1118a 0x29a456c83bb0af9))) (q (q (w 0x1bcc3f7876d073a 0x15ec4728685103a 0xe6c56f88cd11a2 0x15ee46e854d033a) (w 0x1fba56cc3570d71 0x15ec2b449a19342 0x15ee3f288dd0a9a 0x207256fc0bf0549)) (q (w 0x23342a68685133a 0x17c42cf85a111ca 0x15ec2e886670cd6 0x15ee46e8099012e) (w 0x16dc2d8841707f5 0xd0433982010916 0x1d0400181cb04fe 0x1b7c36c87510f5e)))) (q (q (q (w 0x1cc384870b0db6 0x1a9c354824502be 0x168446683b50772 0x15e42bb81b903ee) (w 0x211404b80930112 0x78c40987fb10fa 0x6ac36588e90c0a 0x20c416d88c10346)) (q (w 0x19fc40e86f30fde 0x15342bd868d11ca 0xaf20e5c19d11ba 0x1d5c13343b584f2) (w 0xe8a2bdc23d0112 0xf442bd86db0f26 0x1924325837f0832 0x1fbc40585790aee))) (q (q (w 0x207441086f30dd6 0x15ee0f188450cfe 0x168c0fb8add07d1 0x24c03c80771102) (w 0x201a2dbc099012e 0xeec23886491336 0xe6c2b885b7119a 0x192c110857a8b6f)) (q (w 0x19fc41086eb1016 0x6742b485b711ca 0x13fc29a457b8fca 0x1b6e35b86970b6f) (w 0x23842e985f30af5 0x72e46e854d0396 0x30a2bdc0e1057d 0x38425e40c38e2a))))))) (q (q (q (q (q (q (w 0x1d061d884bc8dbf 0xafc2cd83e90ce2 0x26404980f1099e 0x19c415f499b8cfa) (w 0xafc13c88c0933b 0xb864cd88b905c2 0x22e24cdc9b700e5 0xb8407089b785ce)) (q (w 0x2074379876d0f76 0x133a170c39b0cfe 0x6e40fb859b05ce 0x67404b809305c2) (w 0x266a170c67d11b2 0x20b436c4add8bee 0x2b8616888c48db3 0x2382170c1cb05c2))) (q (q (w 0x15342ca85690ba6 0x2b962e9856895c7 0x1b443354ae78a9a 0x15a404c80970ba2) (w 0x2b9c4708ae30a9a 0x236417088dd0fca 0x29743b841cb8396 0xba447242e18576)) (q (w 0xa0433941cb8396 0x2b8e16f88c094bb 0x72c574c8bd0352 0x2bb6366869695d7) (w 0x2342577c59113e9 0x174c5654af18982 0x2b2e04c80970ba2 0x2bce1488293002d)))) (q (q (q (w 0x26a634289a90579 0x15f257ac2cb1189 0xcc415a4af7838a 0x2bee2e8869e95f3) (w 0x23a257ec39b095d 0x12ec1bd85190d8a 0xafc16086710676 0x3ec0f382cb118a)) (q (w 0x13aa57fc097012a 0x12144d84b018a1a 0x2c161d085689607 0x2ec57f80e115e9) (w 0x1eec3b681a91182 0x1bbc391881d0de6 0x72c45e8685104e 0x30a57acaeb11ca))) (q (q (w 0x1b5407e86d7025a 0xafc0018aff03ce 0x2314242848701c2 0xad413b828d141e) (w 0x153443e884515ea 0x684409819d11ba 0x1eec3b681a91182 0x1bbc391881d0de6)) (q (w 0x72c45e8685104e 0x22e2061caeb11ca 0x6a446080c305ba 0x230419881cb117a) (w 0x30e0e588bd0352 0x23220e5c6050af1 0xd041bd86d7864a 0x2abc06146ef8676))))) (q (q (q (q (w 0x283e23886508187 0x22e2557c4710c91 0x14643534aeb81c2 0x238257fc5f515eb) (w 0x1b244748aff0da6 0x23941748ae8960f 0x2bfc4744ae98186 0xaac4604b0991c2)) (q (w 0xace18c80bb0566 0xeec585c6050aed 0x1bb43b382b2961b 0x23742a6856b0fd2) (w 0x1f8c2b542b395d2 0x1fa641886f30ddb 0x4c05885650cf5 0x35406982b10022))) (q (q (w 0x19ac57685910942 0x17442e988e10d9a 0x25c02988490566 0xace07888dd0132) (w 0xcc446089f30555 0x239418c80bb15d2 0x1b0c34b42b38566 0x2c3e361869895db)) (q (w 0xacc588c5d10d31 0x2c5620784f29627 0x174c47086d11625 0x15342b54b1391ba) (w 0x2c4c57488dd162f 0x1b3c4724b139442 0x1f942b54b139626 0x2c66341881f0dd2)))) (q (q (q (w 0x1a9a58dc4a10a15 0x13ca58ec5f50fd2 0x2c4056840f0a72 0x1a6c25080d30026) (w 0x1d402b80531092 0x3c41598b1300f2 0x15c0298b1a963f 0x2c4c1598b1f0d36)) (q (w 0x164458688d89627 0x19ec5778564961b 0x4400980b10526 0x17bc25080d501a6) (w 0x212436086990d36 0x2c6e02b805500a6 0x15944fa859309a1 0x4c05882930cf6))) (q (q (w 0x128406a80d30022 0x212434c869b0bde 0x2c6c02b805500a6 0x1b1407882b31626) (w 0x29a446c40b19626 0x13460bb85448567 0x17c4589c6d10ccd 0x2bb447485190d4e)) (q (w 0x15ac2e885d311c2 0x1bcc37488310fca 0x239433f881d103e 0x26404b84c50942) (w 0x2c445c88d10a9a 0x2312058cae911ba 0x27d41594b1b85aa 0x1fbc4188af511d2)))))) (q (q (q (q (q (w 0x15ac2f887e30de6 0x1a343478acb0cd2 0x23742a68099012e 0x17c435b42b395d2) (w 0xcec355468d8a1a 0x2c1c2f886da9597 0x174c03c80750c92 0x20c44048b0911ba)) (q (w 0x1f8c3f286f30dd2 0x17bc2e984710ad6 0x15c02a82b311c2 0x237457488d10a9a) (w 0x1ba627f84ae8db7 0x2c7236dc6db1199 0x482583c54d0ba6 0x17d43534b09892a))) (q (q (w 0x1b6e57886da963b 0x199a58fc3190545 0x26404b86190bc2 0x2c8e07084ba9643) (w 0x2072592c5d10ad5 0x6a41534b27950a 0xaae0d482aa9653 0xdea537ca6f1041)) (q (w 0xeb41f44b2b8d2a 0x220402b8849079a 0x2cb604c809300f2 0x204a597c1c51179) (w 0x1592598c7bd105e 0x19ca599c0110026 0x2e2379c6f31022 0x1dd205cc1030202)))) (q (q (q (w 0x2cd63e188118fc2 0x2cde2a581c70af1 0x1fca59cc12d0a81 0x2cf641b8b3b9046) (w 0x20dc59fc8230ee1 0x1fc63f888129683 0x2d0e0e286730af2 0x15e25a2c4710a7d)) (q (w 0x22f42a58b47838a 0x29bc33f4b498b46 0x1ca5a6cb451697 0x17442b449fb93f6) (w 0x2d4614b8214969f 0x173c33d82950429 0x1dc02a80150ac2 0x1bac41b86a696a7))) (q (q (w 0x17ec35346eb8fe6 0x2d5655885c68fe7 0x25c36685910cd1 0x1a4c3324b578132) (w 0x2d6604c80970cd2 0x1db25adc39b07cd 0x6a44f54b5d9542 0x2cce599867a96bf)) (q (w 0x1ae25b0c39b0959 0x15e419d8b638be2 0x1fbe3b687ef0576 0x2d7a5b0c0bb16c1) (w 0x9e42e887ef1542 0xda44628699038a 0x1fbe2a586c105aa 0x15da4f3c56313cd))))) (q (q (q (q (w 0xf9a550c5f30aa6 0x166445e4b65894a 0x2da62fd8a6496cf 0x20cc4034b6b91b2) (w 0x2db632488319062 0x2dbe03c80750a71 0x234403c80750b6d 0x23642a988dc8b6f)) (q (w 0x1f5a5b8c61f0c32 0x2d940824b73950a 0xbac57582bc96cb 0x2dd60d488bc95d7) (w 0x102c4d7830d09e5 0x13fc468430d8cf2 0x2de62e9856a96ef 0x23325bdc39b0ad1))) (q (q (w 0x47c58a4b7d87ce 0x6742b64b158026 0x2e063f087de96ff 0x23145c1c6c5156d) (w 0x1aac5a082bc970b 0x29925c3c3410502 0xa3433d4b898c0a 0x2cae59586669717)) (q (w 0x5ea5c6c2d511c9 0x1cc38688010e66 0x11cc58e83fc971f 0x135c25b8413070a) (w 0x20bc41987c90f76 0x1edc344881f103a 0x1c1c416882b0f5e 0x5dc38880730e12)))) (q (q (q (w 0x21f404485410a7e 0x144c35382490906 0x208433f470994f2 0x1f6c41b87088f6f) (w 0x133c1e787b71046 0x2caa384c67d1172 0x23842f8833b0da2 0x20dc5a286a70d56)) (q (w 0x25c04a84f50fb6 0x1c223dbcaad0132 0x2c8c5c2470989ea 0x20cc3dd84830a1e) (w 0x16dc33f8b2b903a 0x1c2638488e91172 0x2e1640787f50aed 0xeec5c8c4b70f82))) (q (q (w 0x187c5b888d91727 0x20445754b718be2 0x232459182810f86 0xcec16a8355118a) (w 0x2d42408c6c10d76 0x2d4c33d85cf1376 0x17c446e88d90ab6 0x2c7446283bb07e2)) (q (w 0x2c8c25b84d70d4e 0x1f843df87c91076 0x1f643ef8823105e 0x2384238853f0fb6) (w 0x1dc02a88491102 0x1efe474850f0906 0xace5ab86170565 0x2c323efcab111d1)))))))) (q (q (q (q (q (q (q (w 0x199c2f088dd0a96 0x1fd441d87df16b2 0x1f043e1880f0fc2 0x25c46c83bb096e) (w 0xacc36688e90132 0x120c28788110f7e 0x1c2447284c1119a 0x12642db84f51172)) (q (w 0x1784061856e8567 0xf442f886670ba2 0x1eec29f86a7096e 0x20cc3f287db106e) (w 0x208440e882f1046 0x26404b8687103e 0x13d4241850f0da2 0xf445a688e087a3))) (q (q (w 0x143c26188cd09ea 0x1ada1e8c4c511ca 0x2d1447086c316e2 0x1a2441088230fb6) (w 0x120c28783d111d2 0x130c26288cd11ca 0x15c27a850b0566 0xace46a85b700a6)) (q (w 0xaea1e8c70b00e5 0x2c5a343c2bd13a6 0x30e46e85d30186 0x1c260088015092d) (w 0x1a9a3dfcb350579 0x174c58b47df953e 0x238446e8ae90fcb 0x2a02408c61f0c52)))) (q (q (q (w 0x11c41ea49bb8776 0x203c4064b0d8776 0x17d45b68b1c901b 0x2d4e0e7858696a3) (w 0x2d5e5418b3d0d55 0x19cc35389fd1029 0x120c2a585fb13fb 0x25c04a86ee96e3)) (q (w 0x208c3b88aea8ddf 0x9e437786ab106e 0xb7c46082d5118a 0x2c6a3b8c8d50a26) (w 0x1b3c3b846ef8dde 0x2bae1b486988ee3 0x15402b86290bde 0x2e5617485a89637))) (q (q (w 0x22f416f87ef1181 0x23643488b950b46 0x1fbe35b86bb1636 0x1fbc329c65315d5) (w 0x23a435d86910d6e 0xacc2db86cf0ee2 0x1aec32986b68ee3 0x178446e46538b6e)) (q (w 0x1a9c2f886050cce 0x1a044108823106e 0x25c32988e90a26 0x1dc447288d50132) (w 0x1fbe14f867a8ca7 0x1a9a329c65311b1 0x1b443294aeb944a 0xfbc1d283cc8ca7))))) (q (q (q (q (w 0x24c440807907da 0x27443e04b1b8132 0x2c6c5c988cc972b 0x2d642f884830a1e) (w 0x235446c854b0ca6 0x299447446538566 0x194c5ac89f50be2 0x1dc447288d50a1e)) (q (w 0x1b0c30f86b693eb 0x164c3db88cc96b3 0x23a446a850f13ea 0x23942db865316b2) (w 0xe141e146538ee2 0x206c3cf84b709ae 0x1aac0a880730e16 0x1f6c41b87bb0a82))) (q (q (w 0x20bc41188330f92 0x180440f8821103a 0x224532867f0c06 0x120c2898b4d10fa) (w 0x1c2e2898b6b0ae2 0xa9a3cfc6c50d6d 0x35c5b247b796ea 0x1eec25b84bb0762)) (q (w 0x233440e88b91066 0x143c5a6867f1656 0x238438588e90906 0x13d43b888e50ca6) (w 0x16dc04c80950126 0x15c28582b311aa 0x2cc18842b380a6 0x1c2e31486b68ca7)))) (q (q (q (w 0x1dc642488811425 0x4824facb8311d1 0x284e03a8053016a 0x2372595c6c50d75) (w 0x17ec2fa88d90ab6 0x1dde3c7877696b3 0x1ada3d3c8230f4d 0x1b4c5364b658d92)) (q (w 0x2dae36486ba94db 0x1c825bacb851071 0x2ddc15947219046 0x1f8441d86a68567) (w 0x208c3f34b778f86 0x2e1614a867a8fcf 0x2bce424888115e5 0x24c1d883bb16f9))) (q (q (w 0x167458d4b7d8132 0x2e661ae82c8972f 0x1c7a5cdc27b0545 0x1cc074870d1002) (w 0x9401484ae8e3f 0x19cc59884b6973b 0x940a28a86973f 0x2e8e1c7840e9743)) (q (w 0x1c1a5d2ca2b0545 0x1fc42bb47079056 0x7b23f8c3bb0ce6 0x2cc45914ba78e8e) (w 0x4f42784a5d94ba 0x152c2a689729663 0x6a45d28b5e9753 0x2eae192869a974b)))))) (q (q (q (q (q (w 0x2eb613d82791259 0x2ebe01280290959 0x29c25d8c3590d71 0x204c3394a718072) (w 0x11ee218847a9767 0x12da363c6c70d21 0x145c2a28bb5887e 0x14242838064976f)) (q (w 0x2eee29686aa9773 0x2c9c25f4bbd8692 0x2f061dd8bbf8d06 0x8d409e89dd00c9) (w 0x1a6c5628bc389d6 0x17ba5e2c48d09fe 0xb225e3c06100be 0x153c1d14bc983b2))) (q (q (w 0x15aa5e5c56b0ade 0x20ac3cd4bcd83ca 0x1cc38387548f37 0x2dc5994bcf84ce) (w 0xc3c09e89b8816f 0x152c2bc49b9862e 0x2f46241895c9667 0x4e60b181390305)) (q (w 0xc3a329c29d0ca5 0x14345324bd3851e 0x2f5e109830e97ab 0x1a9a5ecc51314c9) (w 0x4e41884bdb8c0a 0x1cc3c4834c97bb 0x2f7e28c8a648f13 0x18a435f4be192ca)))) (q (q (q (w 0x2f96368896297c7 0x15025f3c58d12bd 0xec42c24be989ea 0x12fc1d8858897d7) (w 0x2f8428c85f10b13 0x19fc40e88330f76 0x1a942c44bed92ca 0x174c4b045898be2)) (q (w 0x2fc6192869897df 0xa923c9c82d0f25 0x19ca5f9c3190176 0x2a0c2fd8aeb0966) (w 0x258c2a586c512ce 0x9e42cd85a112be 0x1fd440f882f1026 0x247c3408825101e))) (q (q (w 0x2594168893105b6 0x8f415d481385d2 0x206c3ca4bf5847e 0x2a4e549830e8f2b) (w 0x12fc1d8857517cd 0x17c436289670d4a 0x1d5a2bac1b901c2 0x1bf613380510dfa)) (q (w 0x15d43628be112cd 0x204c07082bf057a 0x1db413c82e711ea 0x1a0440e88330f76) (w 0xb4449882db123e 0x1022bac2e912ca 0x54441580fd0dea 0xf0400189930daa))))) (q (q (q (q (w 0x270c31a895f166e 0x1214243848312ba 0x1aec2868b23097e 0x218444d88d10d72) (w 0x1b56070889d119e 0xdea3cbc7d50f2d 0x1b64001481397ba 0xafc36a82bc8db3)) (q (w 0x1fd43b687bb0e46 0x209c40788330fc2 0x3843428825103a 0x198a36ac27916c6) (w 0x258c13985a10bc2 0x17c430285fb12c2 0x166c2ad85888e47 0x1c8c2fa895f12c2))) (q (q (w 0x19dc409458994ca 0x1c8c4af832517da 0x258c2d0827311a2 0xafc0dc85190b12) (w 0x20cc3dd876d057a 0x259c0708685103a 0x15d40f183cf0daa 0x247c168893104f2)) (q (w 0x259417388f505b6 0x1a1428c8aeb05d2 0x247c2ba86d512ce 0xb9c16d896511ea) (w 0x24c40f183cf05d2 0x2cd425f457585a2 0x162613c80e1057e 0x1b562388b6d15e9)))) (q (q (q (w 0x148c391c483096d 0x1443ea87028feb 0x204e4ce8b228e07 0x1e224cec1350549) (w 0x151425f8177076e 0x146c28b87889387 0xaf415f82451386 0x233c44d847101c2)) (q (w 0x208c3ed827905de 0x20cc3dd876d1042 0xb6c48f8683103a 0xb9c47a82d11262) (w 0xba44b28575129e 0x1e262ad858e8aeb 0x12fc4af89610762 0x14642f885fb0bea))) (q (q (w 0xafc0dc80e117c2 0x1db43dd857501c2 0x9e4341881d1066 0xb9c16d88f5123e) (w 0xb4449882e912ca 0x92412382ba8aeb 0x1eee2ba8be48edb 0x1ca4e1c22f042d)) (q (w 0x83418747078e0e 0x2f7611082a296c7 0x17940324be18446 0x298434d45e58bc6) (w 0x9cc192837b0d32 0x2344431857512c6 0x4fc18845758f76 0x1fee41787fa8f77))))))) (q (q (q (q (q (q (w 0x2c723b2c8230ec9 0x1ffa530c81d1446 0x2a644b347ff901e 0x208c41b857506aa) (w 0x15d64b2867f1042 0x208622e84510cd1 0x15d254cc5e10d31 0xa4563457585d2)) (q (w 0x2e8e2138ba2958f 0x6d209cc0950271 0x9c0d941b5804e 0x6de01381b68367) (w 0xea21d7c029075d 0xa41d643a98052 0x77e01c81de875b 0x3520f0c03903c1))) (q (q (w 0xdc07740d5804a 0x77601c81dc81df 0x3aa076c03701d9 0xec4f140eb806e) (w 0x60e04a818293c7 0x10a11dc21d0475 0x25c13a4043806a 0x34e01280d284eb)) (q (w 0x11f2068c02501a1 0x26423f447d8132 0xeae01483aa88ff 0xf321e5c03b0795) (w 0xa455f43cd8076 0x2c863618b20957f 0x2fc223dc09908f5 0x6c0204be58d9e)))) (q (q (q (w 0x11ce04884728083 0xe8a01fc01b007d 0xcc1e143a38042 0x73601881cc8787) (w 0x6b2074c02f01d1 0x23c13341ad803e 0x30600e80c084cf 0x9a20bdc08d02f5)) (q (w 0xa5c5e44269811e 0x16062a985809793 0x2e5a54dc5f31535 0x1b4455e4b978982) (w 0x2b0601d8ac0957b 0x2da58ac4951629 0xc44c940b7816a 0x274e01789d29327))) (q (q (w 0xa36ec6dd0005 0x1b8c00146e18dc2 0xe37280028dc7 0x142372c70100a1) (w 0x1c1402846ff8dfe 0x1c06386807280a3 0x2a2039c70f00e5 0x1cac0b040a98e26)) (q (w 0x1c1639c819082c3 0x92a0c8c7370321 0x1d7c145424b8ea6 0x1c3640b86728517) (w 0x19ca387c8150ce5 0x203c0c846739032 0x1c4e3f087c28323 0x582395c7e10f99))))) (q (q (q (q (w 0x1e3c3be41618fc2 0x1c163c787048e6f 0x1de239cc8330f8d 0x20bc3e44753905e) (w 0x2a641780a88ebf 0x1c3a3bcc82f1765 0x20ac38e470f9046 0x1cf6415873c8e3b)) (q (w 0x1c5a3a7c82b0e9d 0x20b43a84717905a 0x1df641687ae8ea3 0x1c6237bc81b0ded) (w 0x206c39d47199036 0x1b7640d86dc8e77 0x1b92370c8010dc1 0x200438046e59002))) (q (q (w 0x1cd63ea87348e03 0x1b8a3c7c7d50f65 0x1f5403946e38faa 0x1be63c686f880e7) (w 0xa3aec78d0eb9 0x1e3402840038f1a 0xde01b801680a3 0x5a03fc07f002d)) (q (w 0xac00b478d907e 0xd601a80168057 0x5a01cc039002d 0x1ec00b403b8076) (w 0x1f603e801680f7 0x5a3d7c87f002d 0x228400b47b39102 0x1f1e44a80168f87)))) (q (q (q (w 0x5a3e4c889002d 0x221400b47cd914a 0x1f8644680168fab 0x5a400c899002d) (w 0x22d400b480f9152 0x205e4588016902b 0x5a40cc891002d 0x22b400b481b913a)) (q (w 0x2e0058086802f 0x21a006c00d010d 0x210c043400f801e 0x1060168040810f) (w 0x10201fc02d007d 0x22c01f40418116 0x10e0118042807f 0xaa3c6c0190f19))) (q (q (w 0x8c01a402b9082 0x1ebe42387ae806b 0x21a3d9c8490f65 0xd3c52740879092) (w 0x1f0e43387c29047 0x1f223e3c85d0f8d 0x21ac3e647c990a2 0x1f5642687d48f9b)) (q (w 0x20023f0c8550fc1 0x21bc407480190be 0x205643d8814901f 0x206240bc877102d) (w 0x218c40d481990b2 0x5e43980169037 0x20ae2e3822f0b9d 0x192416c3a9094d)))))) (q (q (q (q (q (w 0x10cc27085011056 0x20be24684ad0956 0x20bc1cd85490ad1 0x214445e848d095a) (w 0x20ce25a82be895b 0x163a41fc7790afa 0x16aa421c03b0072 0xf862c3858f07c2)) (q (w 0x21fe14984910cf5 0x220647b80e11265 0x22160028007053d 0x19ea077c16d01dd) (w 0x171a444c48f0ac2 0x14e2446c6570cb6 0x14ca448c07f00f6 0x19ea299c5370106))) (q (q (w 0x14e229bc5630522 0x225622e863f0102 0x15a244cc3410d55 0x2286407889d8a9a) (w 0x22962af855d1121 0x16ba454c16b0241 0x2c7449b48ad8be6 0x72a458c8991272)) (q (w 0x1fc29a41cb8aa6 0x164c2c248b580f6 0x173c4158214949f 0x26125d9c08508aa) (w 0x2f9e49d894b1132 0x60a0ebc1d70b1d 0xf40f84bed82ca 0x2fe607084be97ef)))) (q (q (q (w 0x2fee23784691335 0x150429f817902ee 0x22bc471898111fe 0x84c4dc4bfd90ea) (w 0x114422c83ec9373 0x81e10385ca88a3 0x25c25ffc2810575 0x24c2600c5190a1e)) (q (w 0x2642601ca2f1132 0x1c9c4c74c058aa2 0x3026396817a980f 0x3012605c31b1359) (w 0x1de422580bd0a9e 0x6a424184b7054e 0x233c44d895d11ea 0x282448586a714ce))) (q (q (w 0xd141a1891f04f6 0x299c5428a230d56 0xb4c341881f103a 0x25044b38c011806) (w 0x143c4ae4c0392ca 0x30362878920980b 0x1de2601c6bb1805 0x304640f8c0f8a96)) (q (w 0x257a609c6dd0f61 0x305e3bc8c158a96 0x11141e180030f41 0x1b943994c198066) (w 0x30762e886969837 0x24c260fc3430e3d 0x20d444c8c2185aa 0x309619a89989847))))) (q (q (q (q (w 0x15ba613c6970d36 0x30641fe83a1082e 0x111c4c74417888a 0x20ec35586a70686) (w 0x1ec420b84b70e26 0x42c08686d90dba 0x309c27a84d909ae 0x153c2a8854d12c2)) (q (w 0x298c3af87790a96 0x218443188d11846 0x2574241889b119e 0x30044b3890b0352) (w 0x154460c444584f6 0x111448f4c238a96 0x301e603810e888b 0x300c35d84451281))) (q (q (w 0x1ec420b84b6888b 0x136426b810d0dba 0x15344b08c2709ea 0x1d7c2a5854f0aa2) (w 0x20d43f38a9d0e1e 0x6a4241827b106e 0x226c4ae891f0d56 0x259c431890b10c2)) (q (w 0x1de23d8cc0111a2 0x1ec44a04c0384f6 0x257c31489608f63 0x23d2614c54b0a9a) (w 0xd5c4988b2305d6 0x2d9461486730e26 0x257448f848304f6 0x1de461486b69857)))) (q (q (q (w 0x120c13d8683103e 0x30ac4ae891f12ca 0x2c00687c29857 0x30aa616c8d5001e) (w 0xcec3d88941180a 0x28c434c4445888a 0x141c615c9990f63 0x1512617cc270a12)) (q (w 0xf0a618c091011a 0xd0c353844b13f6 0x165c3484c338066 0x30ba61bc4c1186b) (w 0x184a61cc859118a 0x30cc0398b451006 0x30ee01983430d4e 0x21ec4748c2f12fd))) (q (q (w 0x30fe1798b9a987b 0xb541a08c39126d 0x11c41ec4c398a9a 0x30fe61f84d89883) (w 0x30e62a68c391879 0x13dc37d831b1735 0x1c1c61f8c4389f2 0xcc1a186a70896)) (q (w 0x15aa622c15b1862 0x311e0d484f5183a 0x311c0d48483187d 0x19cc3f187610e56) (w 0x9ec2418c390de6 0x22e44268c2e9873 0xc645cd4c3f91f6 0x29e441b87650d36))))))))) (q (q (q (q (q (q (q (q (w 0x31262a68c3d0352 0x302e06d8c0b1735 0x311a624c4f51891 0x120c62486f30fc6) (w 0x304c20b4c4784f6 0x135c0198aa3021a 0x1d7c25b84bb09b2 0x20dc41a87e7153a)) (q (w 0x15442a7854b0906 0x1aac61e44178a9a 0x6a433e854d082e 0x1db40dd824a9827) (w 0x98438389b1127a 0xc6c1bd86fb05aa 0x30f456482f90632 0x2a8c084810d070a))) (q (q (w 0x10fc2098173029e 0x12ec26c84d70d56 0xcc618853f0a82 0x1cac3b788350ef6) (w 0x1c3c5cf87d70e26 0x304c37986730ef2 0x311c13d84830cfa 0x30bc488424b9872)) (q (w 0x214445e854d05f3 0x290458e89128827 0x1de441a8c2f1222 0x245c45e88510826) (w 0x92e241827b0496 0x2492609c10d1359 0x230442a854d185e 0x311e16a89189873)))) (q (q (q (w 0xa046234c498682 0x29e4623c8370e1e 0x92c4958c391892 0xbac61f424b8906) (w 0xcc5518c0b0a9a 0x13dc25b84bb1862 0x1d9454e8b8109f2 0x29e441b883b082e)) (q (w 0x153c19d84830cfa 0x153461e81a90aa2 0x2c9435044138826 0x105e0d48b9b0632) (w 0x1b744c781bb0321 0x42408689b50dfe 0xfdc1c283f5029e 0x150426c8ac90436))) (q (q (w 0x105c27a8bb909ae 0x23a448b81a9187a 0x12ec3558aa310f6 0x1cac41a80331862) (w 0x1f8c3eb87610e26 0x19cc3bc870d173e 0x19f413d84130de6 0x311a0c8c33b0906)) (q (w 0x6444958a791872 0x646125833b0906 0x92e44c82d51265 0x104e06086e10e35) (w 0xa9c0de80e1063a 0xd0415d82bd1736 0x121424382d51266 0x20dc3b28b3f0e1e))))) (q (q (q (q (w 0x30bc4b5854d0496 0x235449081a904f6 0x219444f8867121a 0x646600819112e2) (w 0x12ea125c54d0ef1 0x2e0425b8417988a 0x299c3af86a1950a 0x1a0440f881d104e)) (q (w 0x2c96355897d10da 0x1a5c43b88e51849 0x30ec27a867f0d36 0x207c25b8c310896) (w 0x152c33687bd0fb2 0xd14353854d0a9e 0x1a844134c0b8d56 0x6443b8681103a))) (q (q (w 0x2c7c1bd46a18d56 0x1a846178095012e 0x2c946058a670ebe 0x6a42a6866d04f6) (w 0x25f2350c6ab0676 0x2c7e43b88e5185e 0x2c7c3408a250d41 0x214417c46a18a9a)) (q (w 0xbe62a686a1117a 0x219c46a8c2f12d5 0x30042a68c3d05f2 0x1f5c20b8b9e85f3) (w 0x1cac38986f30ec2 0x1de441a86ab0ce6 0x1a0443a827b0906 0x120c379881d0352)))) (q (q (q (w 0x19fc48a441784f6 0x120c379881d082e 0x1a044c2441784f6 0x1bcc40e84170d43) (w 0x266a20bc27b0906 0xc743ebc3450686 0x1a9c30585d90bb6 0x25ac2b582a30d56)) (q (w 0x30bc5318a671446 0x6a4340881f103a 0x219c48688d512de 0x25c4432889f11a6) (w 0x300413d82f9082e 0x137c1c286dc85f3 0x56c1a182f707a2 0x12dc25d86ab0896))) (q (q (w 0x2a1451182870512 0x207c40e875f0ef2 0x120c61c867f17b2 0x222c45f89291242) (w 0x300417c892b10a6 0x263c2ec89b485ef 0x64417b42f98ad6 0x64629982ef088a)) (q (w 0x1bea17bc2630c9d 0x13e427b8c43034a 0x26c43d083c3168a 0x17d45ec44178006) (w 0x219e22d83ca888b 0x27f246ac8350d4d 0xaf24fec5530c0a 0x29cc5a24b258682)))))) (q (q (q (q (q (w 0x2c744b14a738bf6 0x11c44aa4c0b92c2 0x42c4c84c2592f6 0x72a61cc48b0912) (w 0x1e6c3c84c3b838a 0xc6c0d282a2987b 0x2986530867e987f 0x310e27b846b0a7d)) (q (w 0x2642622c7070f21 0x1de20dfc1c3037e 0xa9a623c5590912 0x298c533856d16c2) (w 0x235c451899a96c3 0x1a0451288989893 0x174c2388b50944b 0x13d433684d896a3))) (q (q (w 0x2ec3af84ab16c2 0x26d2625ca67054e 0x31362b6898f0842 0x1de4627c48b0db9) (w 0x9ec61f4c51988e 0x20f639b883c987f 0x2cc2629c5f51329 0x10d41d48065071e)) (q (w 0x2e7425584af0982 0x2cc611a848d09fe 0x13c462ac0ad1151 0x2cc40a2806513ba) (w 0x8d42468b9d178a 0x2cc627f869b0d2e 0x41c53c883d05f5 0xc645b78ac50dde)))) (q (q (q (w 0x2e8a41ec4ff0d36 0x20f45984b6f88aa 0x1a6241ec27b05de 0x14146154c579332) (w 0x2584615cc270a06 0x6a455e8963160e 0x13b2583c86311a2 0x2f0e34d86971786)) (q (w 0x2c1e4858519160d 0x2cc44b3483d907a 0x20f6177883d11d2 0x1f4e02887d309f5) (w 0x12ba41ec83d0321 0x277421a84f118aa 0x27765e183351462 0x12345ce82ef117a))) (q (q (w 0x2f0e27f869b0d2e 0x20dc3b281a91735 0x315627f869b0632 0x15ba62cc1a90add) (w 0x31762e88c5b8736 0x2c7c55e8b1d1301 0x123427f8b9d11ca 0x6a44f98b9a98bf)) (q (w 0x1a6c18c8c5f18c3 0x239262fcbc309fe 0x317c2868bc518c2 0xc642468b9d18aa) (w 0x2f0c27f869b0d2e 0x153430682f89787 0x2d7c3088c4c85f3 0x19225e2c1a90a96))))) (q (q (q (q (w 0x2c1a626c5dd08de 0xc646304b079786 0x261427f869b1787 0x2c1e583891712ce) (w 0xe21edc03d07b5 0xdea62ac00f0016 0x20f45834c5f82ca 0x98c5fd483d8322)) (q (w 0x30d2583c64b0c92 0x141455d4c63898e 0x319e388853e98cb 0x7c2634c54d12f9) (w 0x1bb2635c08b011e 0xd1460f46ed8de6 0x31b628c87f2983f 0x12da4f4c55113d1))) (q (q (w 0x17d44934c6f8896 0x17ec4914c71924a 0x15344924c73924e 0x31de5fd853e98eb) (w 0x1a5c34d848d13b9 0x230448f89dd89fe 0xbbc0c8883d10aa 0x20f628e8c668323)) (q (w 0x2a7e2958a9f1519 0x1c32525c52b1495 0x5ec5db4c6793a2 0x1c440bd854498f3) (w 0x30fa63ec51d18f7 0x31ec4c74c7f93e6 0x31ee41b87db0e5e 0x1b9404f87290221)))) (q (q (q (w 0x1ca613d8c3f054a 0x26d44c7851d18f5 0x1a0c40f8a67187e 0x30fc0cf89ac98f7) (w 0x2efc4574c819736 0x31ea5dfc033005e 0x3ea63dc343068a 0x12ea641c76914be)) (q (w 0x3ea050c0a1013a 0x321600e801b0ec6 0x263c0bd84650a89 0x2940744c878e5e) (w 0xbea074c4bf096e 0x28b442b4c898e52 0x322e0068816945b 0xf62646c00d0f91))) (q (q (w 0x442647c465076e 0x258a051c1550146 0x3022088c95f0bf6 0x20f42a08707025a) (w 0x53c0bd41559862 0x3c00687e09813 0x2c92648c8c10016 0x107460d4b258502)) (q (w 0x10762a0853f02f6 0x324e1a28343131d 0x2ca264ac6d110e5 0x7e42e44c978176) (w 0xc74093899905fa 0x1f6c2a0817b024a 0x1cb42ad827b0ef6 0x1a04383895f14ae))))))) (q (q (q (q (q (q (w 0x258c60586010bf6 0x233c44d89650da2 0xd0c2f888d110c6 0x146435586a7068a) (w 0x299c594477b8322 0x313437d4c0b903e 0x9ec18e8ade9933 0x326e0cf82a695bf)) (q (w 0x299c5c08adf18ed 0x1b4440f882712c6 0x226c4b2868318fe 0xd0c1a28861119e) (w 0x1dec28c890b0d56 0xf64465477b8322 0x11c461948cb8762 0x2e0425b85450712))) (q (q (w 0x1da454286f318ef 0x17ec35583450ec2 0x2fec2a247698d4e 0xc744ce4c9d82f6) (w 0x2e0461f8c9d133b 0x207c413873314ce 0x258c30086810e02 0x233c44d89650da2)) (q (w 0xd14353827b10c2 0x316264fc6ab0686 0x26d4650c423083e 0x180456f898f1947) (w 0x207c4b18a6314ce 0x25943418c7f0da2 0x327c43088cf1136 0x1aac1a183450d4e)))) (q (q (q (w 0x1de45428c76993f 0xd1440f881d104e 0x31de35385fb0d56 0x1dec28c8c9f1215) (w 0xc74152477b8322 0x1ccc13d8c9d02aa 0xd1435386010e02 0x1a0264fc6ab0686)) (q (w 0x9ec4ce4c0b9816 0x329664b84aa933b 0xcc0168c41112d 0x329e36888aa9883) (w 0x3272654ca310d3d 0x327c380899d0e66 0x26740aa82a4993f 0xd0c1a2827b063a))) (q (q (w 0xd1464f41558d56 0x1a9c30086ab0686 0x4ec05680d0993f 0x2f1417c86129957) (w 0xbe603988030352 0x29ac25f80f31651 0x1a9c13d82f90896 0x298c63f8343068a)) (q (w 0x2b7c504881d150a 0x2e04618881f14ce 0x329c3558683104e 0x324c651853e85f3) (w 0x30c41a1834517f6 0x30fc6188c9e9007 0x209c5338b811412 0x2ca65df8681103e))))) (q (q (q (q (w 0xb401881a903d9 0x1a9c35586011006 0x20943a58a6318fe 0x2b7c50488271702) (w 0xb6341881f14ce 0xbe2401c41f0a7d 0x1c74074402d805a 0x112c535817b0e5a)) (q (w 0x106c2a040e98d4e 0x1c04399817b0a8a 0x5546188c7b01d2 0x299c5428b811412) (w 0x207c40e882714ae 0xd0c1a288990d02 0x1cca074c6ab194e 0xb407441558e02))) (q (q (w 0xb459481910a32 0xf82016c5190322 0x32ac10a84ad03b6 0x13c42e7882b0ba2) (w 0xa5c3e4840b0b8e 0x123427f867b0532 0x3a636885330ab6 0x102c05a82970f91)) (q (w 0x13fc2758ac50cf6 0x36c4f440b5891a 0x324c24187790976 0x207c35586a70c02) (w 0x213c45d881d150a 0x3a405a890d110e 0x3c4341881f14c6 0x24142f8827b05de)))) (q (q (q (w 0x17ec487855b1132 0x244c58e89110d4e 0x13c2074c1910da2 0x102c29c82f982d6) (w 0xa5c3e484ad9766 0x123427f867b0532 0x136238ec5330ab6 0x1d7c0bd812709f2)) (q (w 0x1aac1a2881f18ee 0x2d4486867f0906 0x1ccc2ad80e90e3a 0x17ec4888701121e) (w 0x1b444898b1d0c02 0xb445d8887120a 0x1dec13d819105de 0x1aac1a183451132))) (q (q (w 0xb628c86a70be2 0x32ac0ed83e1105d 0x173c41584f1042a 0xa6414b88430816) (w 0x156c24684ff0cf6 0x3a63688533016b 0xa6414b840b1085 0x123427f867b09d6)) (q (w 0x10541ed41db8ab6 0x12dc26b83891866 0x1e9c54e870f0ebe 0x13dc5fe87db0fb2) (w 0xd0c1a28bfb136a 0x180464985fb10ea 0x22bc47186a71302 0x1c7624180f10d56)))))) (q (q (q (q (q (w 0x9ec0bc876915bd 0x12ec07b81f09057 0x1d843b4874b150a 0x6941328c3f0ece) (w 0x9ec241882b0e3a 0x76c4b7898111c6 0x24542f880f101d2 0x2c744be88e510ee)) (q (w 0x1b444c085fb12ee 0xbbc5f386a70322 0xa5c256884281ef 0x13fc0ed867b0532) (w 0x307a256c55b091a 0x1d7c26c84bb021a 0x1f6c3ec84f7153a 0x1ccc6498c9d136a))) (q (q (w 0x120c1a283430e02 0x7e439b82fc8e3b 0x266426c85c90f9e 0x49427c831d0212) (w 0x1d7c26f473784f6 0x43405083fd0f7a 0x69415480c10002 0x1c743b4804f0636)) (q (w 0x1c5c58e889904f6 0x5ec2418c930efa 0x1a9c30087010e66 0xaa635583450686) (w 0xa6414b83a5102d 0xaa21fec67b094e 0x12b44b784830e6e 0x25f44bb855b01ee)))) (q (q (q (w 0x1b444c08b1d0bf6 0x239445788e317ce 0xb448a887510ee 0xbbc28c86a70be2) (w 0x1362016c77b0322 0xc6457d40f78212 0x32a2154cc6118b2 0x13ac0ed84030b72)) (q (w 0x1f4a0edc4ff091a 0x21d41a18bfd1942 0x2d44be45b991c6 0x13fc5ce85f10bea) (w 0x1c064c088e5091a 0x14e440b816b14a1 0x19ec3158299052e 0x13fc5ce855b016a))) (q (q (w 0x322205ac8e5091a 0x17442ea869f0632 0x20d43a9827b160e 0x1d9461f8839101a) (w 0x11bc3e9471d906e 0x1b40bb8bfd0a8a 0x260407888e310ea 0x2d438e897c80db)) (q (w 0x13fc26982ef0e02 0x238c4578875122a 0x17d438e40b59302 0x16e405a81db12fa) (w 0x2e7441d8b810fce 0x239443a848d09fe 0x1d9461f88e3115e 0x26042698915106e))))) (q (q (q (q (w 0xbec2088728816b 0x174434f83191462 0x9ec2fd85b9160e 0x238c45788e510ea) (w 0x271a2dcc981187e 0x2d449d87018682 0x9ec03685b912ee 0x20d43a98b3f0fce)) (q (w 0x20ec5c08839101a 0x3c424684ff173a 0x20dc3b28c3f15be 0x28bc26989150da2) (w 0x25f2036c191005a 0x2e742f885f5095a 0xa9205ac48d09fe 0x9ec18e899d1672))) (q (q (w 0x20ec5c088370eca 0x107421187d28b73 0x314452441d960e 0x2e7426184ab07fa) (w 0x2d1409885448e3b 0x1fc5d1472988e2 0x76c06283a50abe 0x12ac25383fd09d6)) (q (w 0x13fc5ce84c30e3a 0x1f4a1fec8e5091a 0x192413284230e52 0x25642388b450c9e) (w 0x134c4c080b507fa 0x2d64718875122a 0x12fa1fec4c31949 0x16e420e8545029e)))) (q (q (q (w 0x2e0441c880d153a 0x20dc3b28c3f1076 0xff44ac84710776 0x134c41b876504f6) (w 0x238c4578875091a 0x2d44bb85fb11fe 0x2e0441c880d05de 0x1b447f84ff1076)) (q (w 0x28bc48a86d11302 0x55205ac191005a 0x16e420e8c9d0c02 0x2e0441c880d01ce) (w 0x20dc3b28c3f1076 0xd0415e82bb0382 0x1b444c080b51276 0x21d445788e300da))) (q (q (w 0x9ec0c88a2f122a 0x134c0168837167e 0x2d6517802c80db 0x5560798bb7082d) (w 0x1bec0798c9b1361 0x2ff45fd84f70a8a 0x20ec5c088370eca 0x3c447188af10ea)) (q (w 0x6ec0f543fd9302 0x1c41318417033e 0x36c06f838907fa 0x120c25d8779096e) (w 0x2a743a4883504f6 0x22bc43a883b1702 0x1d9461f8adf11c6 0x25bc2b88981106e)))))))) (q (q (q (q (q (q (q (w 0x11bc3274071922a 0xff44d882630df6 0x36c06f85570aaa 0x20d424184bb0ef2) (w 0x20e44068837153a 0x260447188af10ea 0x2b7c61f89810bf6 0x25dc13d88370eca)) (q (w 0x24540c886d100e2 0x11bc60d407192de 0x150429f814f02f6 0x2a740378c78833f) (w 0x1be41d8b81106e 0xf0c2388c090a89 0x26d4397879d00de 0x30fc2dc819f09ee))) (q (q (w 0x12ec41d8b810eca 0x20dc54e8483096e 0x20dc54e84b70712 0x1de42b888e310ea) (w 0x1be41a827b0906 0x25ba07bc4f901ed 0x1c448a898100de 0x303a037c1910da2)) (q (w 0x25dc13d88350906 0x1b405a896f00de 0x2592036c519005a 0xb4036806f945e) (w 0x1b636c8c92805b 0xea2038c2f909d5 0xb205ac38d07ba 0x266a016c1910d9e)))) (q (q (q (w 0x151462181bb82ee 0xe2627a8b4485f3 0x2d5a1fec4830ef1 0x1ea462044178762) (w 0x108e25f841d8f82 0x155e6188b8f0a89 0x2fea2dcca850f45 0x121425b471d8122)) (q (w 0xee45ba8a8c8e5f 0x123460047338c1e 0x123427f84aa8e6f 0x13642408c4a8ecb) (w 0xa9c05d876512e2 0x1d963af8a670352 0x13fc154cafd0551 0x152c0aa4769891a))) (q (q (w 0x1bcc25d854f0aa2 0x2a1413d8483096e 0x298c1544155817a 0x9ec0d482a70176) (w 0xaa6340881f14ce 0x2ec3b4815512e1 0x21e413d81a9054e 0x298c40e88e71166)) (q (w 0x207c53388271702 0x245c4c289830d02 0x2842094155805a 0x1204379854f0aa2) (w 0x1dee54288b310f2 0x4342a785510825 0x256c261876516c2 0x1dec15484f5169a))))) (q (q (q (q (w 0xc7405d876912e2 0x24040d48c61054e 0x22cc43c827b02aa 0x207c5338a63103a) (w 0x261448b89830d02 0x13fc6004155805a 0x26140aa87370552 0x1cba0aac02d122e)) (q (w 0x1b440aa42a98766 0x108432441558322 0x5544b3441388de 0x5560c886cf005a) (w 0xd0c30081310aad 0x1aac3538545068a 0x55428c892a8ecb 0x13b465584ae8ed3))) (q (q (w 0x1f3e49084ff0ef7 0x222c49587690ec9 0x209c5c0881d1446 0x2d323b2c1550cfe) (w 0x2f2a3e9c7650a32 0x26d42ef882b834e 0x76c49084f909ee 0x263c491879301d2)) (q (w 0x17c42fd8601124a 0x2c7448c83450686 0xbbc44c86ab0d4e 0x222c460885310aa) (w 0x1b44493892b117e 0x298c0aa81911206 0x146440e8a23103e 0x26d2074c1551256)))) (q (q (q (w 0x5e43c981db9056 0x1504649846f0c86 0x298c35586a70a7e 0x2074511883d103e) (w 0x3a428c88271702 0x222c429892b01e2 0x240c3688927117e 0x76a074c1550322)) (q (w 0x248420d864309f2 0x248c25687650f26 0x17ec3008925131e 0x24641a283430be2) (w 0x226435586a7163a 0x214c42a82ef0ed2 0x249c49588bf1116 0x64449489030da2))) (q (q (w 0x2074511881f14c6 0x3da0edc15501d2 0x15044908b8f0906 0x18044928923095a) (w 0xd141a185f10bf6 0x1aac3538b1d1232 0x222c42a82ef1132 0x76c28c892b117e)) (q (w 0x1d7c5118b8101d2 0x24ac40f881d104e 0x5540c886d1124e 0x3a60aa89290cfe) (w 0x76e1c784270751 0x2a94491441b894e 0x2c742f885fb124a 0x1cdc3e744278d4e)))))) (q (q (q (q (q (w 0xec4213850d0a26 0xf41ed83d90736 0x1f4c238892b01e2 0x1b4449385ab08e2) (w 0x1ea41e7892b0322 0x19fc40e8a23104a 0x554494890301d2 0x6443678155123e)) (q (w 0x109e132865081d3 0x12b62bb866d096d 0x154c3bc47658776 0x1f3e2fa86a88ed3) (w 0x31aa3e9c54d0de5 0x180c354482b8352 0x193a427c343105f 0x1922443c091011e))) (q (q (w 0x272438648a5901a 0x28265458b1c933b 0x6a43f24a5195ce 0x29ae4f486f28fcb) (w 0x212a552c7e70fc9 0x6c5518a071906 0xedc3ef4a07803a 0x87c10147df8c02)) (q (w 0x27541524aa38312 0x2bf6242877893ab 0x2a32594c39b094d 0xedc0364b578a4e) (w 0x3c01b4b618766 0x154c4d94b75801a 0x2f413f82a49367 0xaf412282be976f)))) (q (q (q (w 0x2efe0af898e848b 0x2f162ae855f101d 0x2f9e2a8827d0ef1 0x15a24d5c1a31355) (w 0x10541d14bfd933a 0x306e33782a29813 0x26743f24c1f8ad6 0x298c404499d8a9a)) (q (w 0x19d459485689013 0x9544e14c338a92 0x28f2620ca55062a 0x287c3404a3d838a) (w 0x8b418b4c4b8c92 0x4fc18a4c618622 0x31e63bc876e98ef 0x13c263dc51717f1))) (q (q (w 0xce44f64c7f8232 0x27b634c8697066e 0x320e19b833900c9 0x32261df83c11321) (w 0x12f45cacb950af9 0x32760d58b169937 0x120c40d8b310f85 0xaf43ba87131646)) (q (w 0x24003800501c2 0xc9414f4c9f9092 0x328600380050662 0x13c2651c28f0f8d) (w 0x2e744314ca588aa 0x2162654c679194f 0xd545b54cad8b12 0xd5c16f888496d7))))) (q (q (q (q (w 0x21ec36086bb06aa 0x162a657c50d0a32 0x19dc1638cb18d1e 0x32d631486b89967) (w 0x206443583b11965 0x145918acd096e 0x216265bc009000e 0x162c65981b90af6)) (q (w 0x32ce34782770cee 0x161c0dc82c71959 0x32cc1d883cb0c56 0x152c2a6886b101e) (w 0x1ef43e287790eee 0x120c16f87e1196e 0x1f0c347885f0faa 0x13fc5d784c1098a))) (q (q (w 0x9dc33c867710c6 0x1c0048caf1952 0x1aec43d42c7800a 0x32be5c1887a995b) (w 0x32ce2a785511361 0x205c13b80e11351 0x240038005058e 0x13fc28987c29353)) (q (w 0x240038005095e 0x32de33c8029004a 0x32e60b7816b0625 0x205a65dc1a91631) (w 0x1c00282c70cfe 0xd5c4424cbd8012 0x32dc355488586aa 0xb440c84cbf8676)))) (q (q (q (w 0x2fc41568ca110ba 0x15aa0c8c6a30d32 0x9cc36c87c90342 0x5cc0a8837b131e) (w 0x311c5c0848b0a82 0x207c41386f314c6 0x21bc341854d0c16 0x6442e886950bc2)) (q (w 0x1f0c35586a70492 0x288c65f84ff196e 0x9dc42388410032 0x1c00282c7102e) (w 0x151a0c8c4f50012 0x64443142ad82f2 0x19e46538cbd103a 0xb744d487d48323))) (q (q (w 0xcec162888510b2 0x2400380050d72 0x26a6241898c858b 0x1aec2988ca78f86) (w 0x21c437855306b6 0x189c31286190f9a 0x64443d82c50c3e 0x14163881704ee)) (q (w 0xfea0c8c009000e 0x1ba440d4c5198a2 0x1c00284830f86 0x19e401480250012) (w 0x13d45ce881a8dd3 0xd1c3b686a8997f 0x64636881909983 0x122c661c0e50975))))))) (q (q (q (q (q (w 0x12bc65b84ff0f86 0x32f440e8a851036 0x1433c8029004a 0x21ea662c009000e) (w 0x32b2662ccc50d8a 0x121c25d850d0a32 0x269c54282bd0676 0x9dc6628cbd103a)) (q (w 0x18d40434cad81ca 0x331e1688818998b 0x140048007195a 0xa5442e887b005a) (w 0x32b440c828d0fc2 0x33260028009000e 0x36c665c2d31099 0x2e0c28684870976))) (q (q (w 0x2a1465688191992 0xb1c40b8689103a 0x32b60048007000a 0x1f7a664c0e101f1) (w 0x32fc2a047df8a56 0x19e40048007000a 0x3336650837a997f 0x333434d817317d1)) (q (w 0x17c432582611942 0xadc0c880170d72 0x2e04412880d0a1a 0x1c0028cbd104e) (w 0xb125f4c6c50012 0xb163628be90d6a 0x1ad665086c50d31 0x2fa622a84e10819)))) (q (q (q (w 0x2fa235ac2b70d69 0x1ad25f4c00900ba 0x1a62162c2c50ba2 0x32f235ac2b71942) (w 0xb1443d850d15d6 0xe0c0d186dc9943 0x27a4379856b0ad2 0x3284300898f07a2)) (q (w 0xd243e3828f0fc2 0x210400c83470682 0x298c6568277108e 0x21ec35a85d1103e) (w 0x5c65e881d058a 0x2400380050322 0x288c162887b0d56 0x1ad62868cbd103a))) (q (q (w 0x32a43498be916a9 0x21ec58e880f0d6a 0x5c33b850d058a 0x32f440e8a230322) (w 0xb160048007000a 0x1ad6300851d0d4d 0x130c3ea86e91645 0x2ebc65b8b451002)) (q (w 0x19e465484f51036 0x20745428191002e 0x1465e88271702 0x2caa374c009000e) (w 0x1ba443d82c50676 0x215417d8ca28dd3 0x1c0028277054a 0x299c09681270012))))) (q (q (q (q (w 0x32f4374881f0ea6 0x1f0c2878cbe824f 0xa401284af09fe 0x32f44138b810cf2) (w 0x218c0048007000a 0x2eba093c127175f 0x1aea093c127025e 0x1ab25f4c6c5110a)) (q (w 0x2142650c6010a56 0x21045c781c105ce 0x32845d7884d108e 0x213416e8be910f6) (w 0x64400b80e701c2 0xaf415d82c51446 0x32f440e89a70dd2 0x1c004800504ee))) (q (q (w 0x2fd43274127824e 0xd161a28bba858b 0x1ba636288850d71 0x29ec5a2859b1001) (w 0x17ec40d886b196e 0x19dc374887b01d2 0xa5442e8191002e 0x140938819051a)) (q (w 0x209c5c08009000e 0x17c465484f5197a 0x288c57a887a94f7 0x29ee53d8cbd103a) (w 0x240038127198d 0x94413a4baf800a 0x2eec5e1837a9777 0x15040b98baf0f92)))) (q (w 0x2e0c44286e90a1a 0x64402d8a7b0d8a 0xa343f0829510ba 0xb1c40b81271032) (w 0x2e040048007000a 0x32a427a8cbd104e 0x24f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(21,106663500726279),(22,9371756729744878952501),(26,106663500726409),(27,873787398286360708),(28,873790147803627652),(29,896322989347455108),(31,145140366901257),(32,145140367032329),(33,92369178460297),(40,15089778950057228369924),(54,21103076624461752256839064645472927748),(55,25704726740),(56,990912328639266975),(57,14942214005766452543494),(61,873787398823231620),(62,873794545850138756),(63,932351786366419076),(67,113261375897733),(80,188022796754963),(81,1270064574820999191),(84,126033542186047456325828627),(88,128657424294033),(90,128106796474565),(91,128658296758419),(92,8006832781778564096147),(96,1243008891927830546),(97,13135135742100748836977),(104,810733705035423890),(105,954848893111279762),(106,954862087519273109),(116,139650057699387),(117,86871620378770),(118,100065759912082),(119,122607761547410),(123,12765570287405265018909),(136,1080990368634232943),(147,1466501),(156,10805797016),(170,1144013272673378357),(176,129660762420795607546544150),(189,1297054836638056472),(193,88521290514584),(205,8338730055519884828711),(207,58488323959582045349467637315474161668),(214,10773132750418941878306),(217,94569275629730),(218,98967322140834),(219,98967590576290),(221,12961514535936590303646308439838212100),(223,17115392637100354808231985657279463428),(229,1612358492768493606),(230,10847144907794660253730),(235,8781690634857772081315),(237,13624737989),(238,819750800968704162),(239,1035923583082487970),(240,1035927981531652258),(259,8781713157803979694253),(285,1342104578082299938),(290,1396146124410445846),(293,229255355711538),(307,1369121227842879528),(308,1369155862660497452),(314,1080961229026328744),(325,120894722026998438381764626),(340,188022797180995),(341,1387141674136051732),(342,1585317651738239001),(345,1810577),(354,911217564834519616688321085487),(368,4685968424769788723238),(379,13577312605486631477289),(380,32154084280180270561156870592750759830465087062020),(390,71335294326897291684176051),(418,210015244214303),(452,1585388572453355593),(465,1459208065542299714),(468,112163609419970),(469,116561655931074),(470,116561924366530),(471,116561924391109),(474,1396149973036736534),(481,12027736546106405347394),(485,113263121064130),(486,126457663250626),(488,14610172612439680614406),(493,12101424440460393652249),(496,614090803816416128959495078054),(510,229254751805490),(521,1657386792661917765),(523,7342376160618397548606),(525,8117540287063797620936),(526,188579666862087),(529,7379206587923457818631),(531,13577312604387119833129),(546,572023680713711707),(552,8560293671679284551816),(569,12396716465226540220488),(573,130306155331784),(574,131955422773452),(575,131955422757064),(598,13209409048328652177478),(616,1585318751249883161),(665,17047478490),(667,129206710608035),(683,7139640937394167932271273084911622),(698,14228611241),(701,1396146124410372121),(704,13208440772759499882534),(708,3468303168071438483481),(731,14967087249),(732,2810185),(754,8892398125842777112708),(809,855787295843999891),(825,235302065684530),(835,51509674117993261889263145026746105860),(838,140754602025055),(848,206725233705086),(856,9408915967110395953323),(858,210015244656719),(867,1148554810352271576),(874,572019282465882185),(875,12684763194),(876,14499438098204019703812),(877,136904902910097),(878,14647012050793696116740),(879,1540276157235519513),(880,14794586003383372529668),(881,14942159955973048942596),(882,14794631044877875544068),(883,15089787958356128956422),(885,197370860912734),(886,486442641329111076),(887,1153058403536330815),(888,3547433),(889,227055728476210),(891,3252489),(892,3350793),(893,14315015698961427202052),(894,188181697009966716149051817988),(895,14610163604140780027908),(896,11437553315291882471449),(897,14942204997467551956996),(898,130869835760325128897200163),(899,14351918195407746891782),(900,119860996235427),(901,1153061708111864030),(902,233103042428978),(903,231453774987314),(904,210015244394575),(905,3514711),(907,3219733),(908,3252501),(910,279798931323641768027426439172),(911,1582161660512826952449269436645382),(912,3449113),(913,188022797328454),(914,3186971),(915,3219739),(916,1585329197550215197),(917,3514715),(919,188022797156419),(921,4685936919366223913033),(922,3318049),(923,139652272644191),(924,3383643),(925,3252517),(926,3186983),(928,188029843685398),(930,1400642026651025416),(931,2924841),(932,3449129),(933,3481897),(934,17181671605),(935,3186987),(936,3219755),(937,3416379),(942,3350833),(943,3416411),(945,1677910021),(946,13209409048328652177481),(948,1878059875398467634),(949,3547445),(950,1396176911071592495),(952,106664910282897),(953,359033744110604699735278428183),(955,3547447),(956,229254751731762),(957,549711876443420933127109247128),(958,3219787),(960,3219773),(964,1071985919434211494),(966,106663500726277),(967,3318091),(969,3219781),(970,3252549),(971,3318085),(973,3187015),(975,17114710238),(979,3449161),(980,3481929),(981,3514697),(982,2711877),(983,106663500726289),(984,1153051260670312580),(985,106663500726417),(987,11363951033860632231956),(989,8154316667875466035357),(991,1544768760739938326),(993,981891382267494490),(995,873800593164091450),(996,873790697559441448),(998,1035934577795940454),(999,1720444884228071486),(1001,227056332455986),(1002,873787398353469464),(1003,21103076649220553042591711637287256068),(1007,572019280586596425),(1008,873797294629208116),(1010,1603343596931948585),(1011,3449189),(1012,210563725279268),(1015,68312057278507104712540306),(1016,4058747620859293802546),(1017,1720444884228038750),(1018,188025011920966),(1020,3383659),(1021,3416427),(1023,3481963),(1024,900826588974825544),(1025,1585318751250260037),(1028,3023205),(1030,3481969),(1031,1053948976305422442),(1032,13135230329793323671697),(1033,103374594981745098452312086),(1034,1144020968852832382),(1035,1116999371088609400),(1036,873798394140835894),(1037,116561252991122),(1040,9445818460807802511536),(1041,12550856858),(1045,162731278016529),(1046,66498890031626630177816770),(1047,1720444884227702831),(1048,3137905),(1049,11437355163505347936294),(1054,1720568580225597519),(1055,1032550203062307908918308126758),(1057,71939609680752668994322564),(1063,1720444884227678255),(1075,131405062922434),(1087,124259109609619),(1088,981884784526180375),(1091,202317723713553),(1092,129206912049330),(1094,9482711950605160300746),(1096,9371950398824856567940),(1098,1144046262788341983),(1100,1720444882952609847),(1102,195720318378052),(1104,107603031895715890569510980),(1106,1914091971422290000),(1108,1004404981955256466),(1110,109411956125732189210689610),(1112,115461271264294843655635003),(1114,8228229748256727515268),(1125,12101964941685715771400),(1130,228706942304350),(1219,918836590108958869),(1220,61662079763847515659788432),(1221,1071986469458452675),(1222,66527030820914),(1223,14462598659850004201478),(1224,1582191371073917402547305542893572),(1225,2089281327771555914135819929124868),(1226,1720444884026351671),(1227,104466155479194),(1228,1067482314773233796),(1229,1582216129875072045039775274549252),(1230,4169446090902021226537),(1231,3375225),(1232,2941049),(1233,2809977),(1234,195724143591522),(1235,3383607),(1236,66527030894642),(1237,1541626553982344917482255098626052),(1238,1541626551262151142884897198227460),(1239,1062978719374139562),(1240,14351864145614343290884),(1241,1612350796187099174),(1242,14499483139698522718212),(1243,11342585880),(1244,4827795385798881102874204188049540),(1245,196819964190793),(1246,8744815140767158894724),(1247,995415925716025476),(1248,129208120131762),(1249,1067481766225600674),(1250,11437445230550093021225),(1251,1396149973036711961),(1252,3481957),(1253,846779546229530778),(1254,8191345281055680061587),(1255,544759813722670512407171031194),(1256,3481959),(1257,255039224581488759049312927748),(1258,1697890048424689684),(1259,3088741),(1260,140203907596495),(1261,8191345281054270775475),(1262,9445719371168156352644),(1263,8744671015681398014084),(1264,1148554810352320734),(1265,1076469725167599760),(1266,1630365194897940522),(1267,1071985917487964323),(1268,1769969080590188548),(1269,195720318345252),(1270,9445795923565393084548),(1271,3383655),(1272,17114693813),(1273,2531449),(1274,122058072793214),(1275,188023401308239),(1276,3252551),(1277,12064521930267762491398),(1278,4685954936513512489010),(1279,3137879),(1280,4685968442363786870846),(1281,13209409044480025837647),(1282,2433145),(1283,684613117615161349),(1284,1607854893543809118),(1285,17114693852),(1286,17114562669),(1287,1657386792527667248),(1288,3252519),(1289,102266595139729),(1290,3088681),(1291,3088713),(1292,23891599365),(1293,8121016325),(1294,13208364209366475857993),(1295,3088753),(1296,2924665),(1297,3383679),(1298,572023679438250039),(1299,69827109437502),(1300,572023680713678910),(1301,2924853),(1302,100063678734341),(1303,3137657),(1304,112162870788228),(1305,3407993),(1306,544968543817842724),(1307,544958097450631176),(1308,193137688850243785514731831302),(1309,210015244476478),(1310,13171470721219056558121),(1311,1391634827396284424),(1312,132505446514820),(1313,1153061708514517182),(1314,1697917539571220518),(1315,1724940787072729136),(1316,1720444884227965007),(1317,1720563082667376719),(1318,69827109306430),(1319,8892402627248079315142),(1320,572019282264440900),(1321,8523817022),(1322,855787295844245658),(1323,3449209),(1324,8117540287063797637321),(1325,1153058409979510985),(1326,3615985221895981555737),(1327,3514649),(1328,572023680713711710),(1329,3416421),(1330,69827109437534),(1331,3416373),(1332,1612349146651181129),(1333,124836090385375056439066628),(1334,136905372786904),(1335,3088737),(1336,927846537807249552),(1337,4685981958111276793929),(1338,1153061707843354831),(1339,77380144830929271837483184),(1340,25636626494),(1342,1612358493171146790),(1343,66527366266918),(1344,196819964190790),(1345,1612358493171146822),(1346,3383639),(1347,1085497812794343556),(1348,210563053944868),(1349,3137893),(1350,1720444883556876367),(1351,1387138925356941332),(1352,23892639749),(1353,71939794188723605458084010),(1354,190221686366234),(1355,1585329197550215200),(1356,140753663516860),(1357,1612350796187099209),(1358,3449175),(1359,572013783028457542),(1360,1612350796187099206),(1361,1342130966160039973),(1362,1896077572711030825),(1363,1071984270165958695),(1364,210015244214327),(1365,1071983720075411495),(1366,3448953),(1367,1657386792662171721),(1368,210022760964190),(1369,8892402627248079315110),(1370,8781695141208057831625),(1371,140754602934455),(1372,1153051261676945540),(1373,17181671581),(1374,132505849168004),(1375,121510263562434),(1376,1153061707239186576),(1377,9445818450360092721284),(1378,999920078253891738),(1379,14228742341),(1380,470968576149796767899684002923542193684484),(1381,210019539738718),(1382,1540287703718445129),(1383,846779546229620799),(1384,66527702040644),(1385,25234964625),(1386,10268844072),(1387,8781690634857973596329),(1388,140754603065527),(1389,102264312602675),(1390,153826075057111709574152350216366183202820),(1391,1387141124380139545),(1392,11342585910),(1393,16711295028),(1394,1603343596932317252),(1395,195720653922372),(1396,128657424261157),(1397,207266465562718),(1398,140203907711196),(1399,1148554810352263313),(1400,136903761928337),(1401,106664776065169),(1402,25636626542),(1403,13208332681418425950249),(1404,99517749035156),(1405,14765490285),(1406,229254751608882),(1407,210015244656747),(1408,990912328639266911),(1409,14351940706808008589316),(1410,1603340847549096009),(1411,500914421684394344904658361086213282119684),(1412,8080624266071344644251),(1413,13208440772759500111942),(1414,1477242807097303108),(1415,140203907711164),(1416,17181409389),(1417,1085498367919390896),(1418,70730351788226115544768659),(1419,195720318378020),(1420,66527702040612),(1421,8560325196877078798481),(1422,1720444884228071518),(1423,1153057858343862378),(1424,140203907702929),(1425,1540282755110592537),(1426,1396185707433091094),(1427,3088727),(1428,990910679573217349),(1429,17114579134),(1430,8560325194677250179217),(1431,756684458903920679),(1432,9445854482457324634256),(1433,196819964190758),(1434,2810167),(1435,1612349146650828835),(1436,1585318752055173141),(1437,3449191),(1438,3137895),(1439,3449143),(1440,3137847),(1441,33249260510079333622497321),(1442,1585329197550370889),(1443,13208364209366475661353),(1444,886440332357691329089626759223),(1445,2891897),(1446,544997683627786313),(1447,195728975347780),(1448,572019282264440905),(1449,8781695141208057520291),(1450,115461123694870047895838814),(1451,1720444883556851791),(1452,1022396838529867887),(1453,7969930299079226622021),(1454,2924855),(1455,1603340847884443689),(1456,21102975224793134391340747658207739908),(1457,8670825501939333480621),(1458,140204444598494),(1459,1121524415823224872),(1460,572023680713678942),(1461,140204444467387),(1462,1724940787072729168),(1463,128657827389637),(1464,4685981958111276785714),(1465,2892119),(1466,62266099888742817472839812),(1467,188574767890526),(1468,1603343596932317220),(1469,195726291075170),(1470,972885281383178311),(1471,195724143509572),(1472,3514721),(1473,17114579127),(1474,124258908332215),(1475,572008833682432022),(1476,572023680311025758),(1477,124258908299445),(1478,12282110072),(1479,193132549993065123368197554182),(1480,4058747620860099182662),(1481,4058747620860099182665),(1482,1544791303614152742),(1483,9187564042675686023313),(1484,9408681751339450286230),(1485,1387141674538803236),(1486,120960574963845),(1487,441404446032314418),(1488,1085497815008977040),(1489,128656686538949),(1490,3984960623671788322857),(1491,1607807609510068232),(1492,15705358435),(1493,17181671611),(1494,102266795630643),(1496,140754603065519),(1497,71939757254721204609564834),(1498,1540282755110805583),(1499,1387141674135920659),(1500,995412627181142148),(1502,210015244181535),(1503,118478235554923072574324742),(1504,544992186069491734),(1506,1053969321632612458),(1507,131957302050973),(1508,1040435979809480854),(1509,107606351922292306368299012),(1510,13134568223120315195431),(1511,193133457167108237248782532614),(1512,14631469139),(1513,855787295844245674),(1514,122604070314094),(1515,8670825501939333480611),(1516,69827109437531),(1517,1720444883825385566),(1518,11363464594523140005933),(1519,8523817070),(1520,1387137825644093485),(1521,1148547113099706558),(1522,16712040635),(1523,229253677752355),(1525,1071984270166999111),(1526,122606352302232),(1527,128657088454765),(1528,17181802683),(1529,1387212599078592562),(1530,1396146124410462255),(1531,10920801280799883427865),(1532,1540282754305286169),(1533,2292112845403273363680678060802052),(1534,486442641329258546),(1535,1396149973305188390),(1536,17047437407),(1537,1878054926186668085),(1538,14631469151),(1539,1582171564033141253508066162376710),(1540,1459207515786485826),(1541,544964695325745172),(1542,119858847801396),(1543,229255087276082),(1544,207264854720562),(1545,123875410563966681466545386598760192196612),(1546,15436775523),(1547,1878127502678442034),(1548,252562438029986288850331385860),(1549,1387163115082653732),(1550,17181671533),(1551,13135468948544085729316),(1552,16711843894),(1553,29923681371371338769514500),(1554,1080992566852010065),(1555,1153050711988240516),(1556,140203773296739),(1557,1153050711921131652),(1558,981897980142665818),(1559,1153050711518478468),(1560,23623090193),(1561,13135104218557390168172),(1562,1153058409308422345),(1563,1153058409308397769),(1564,15121652085187000624538223610226065412),(1565,13208440772759499759657),(1566,2679109),(1567,1387141124380270633),(1568,586854307718535750471763902618),(1569,1585318751988457545),(1570,11990734953972924284934),(1571,1878059874593038386),(1572,4665206772184756009858194104090628),(1573,544997684701659216),(1574,202317723713613),(1575,119989245278008415965200388),(1576,38094813570049070382328808590549919552698088210436),(1577,14093884491596361588791),(1578,62266099929281262238433412),(1579,9445791415016285667460),(1580,1603340845535633449),(1581,195726291075108),(1582,195728976158756),(1583,9445737372922416595103),(1584,855786745484386458),(1585,1153058409308299417),(1586,17181663389),(1587,197368914526258),(1588,136355146301539),(1589,162730472669201),(1590,210015244656743),(1591,1540292101764956239),(1592,8855491096657959706676),(1593,8855473082259450224692),(1594,128654940856372),(1595,8154307660125851435165),(1596,170980635459634),(1597,1540274507968077849),(1598,945892586112053204432405626904),(1599,8117553796212875288733),(1600,3434418217380607984984112947094243016936833028),(1601,918838239980290180),(1602,18790686725),(1603,65139311434396155139370812214536699910),(1604,2089263990565602016948735816286212),(1605,614080526323379183558149144696),(1606,510089935508051612032952303656),(1607,180325209153544),(1608,927840490963058740),(1609,118479416146543790858043398),(1610,17248067696),(1611,1387190602403561513),(1612,960752695830319220014297776132),(1613,3800470677032324612118),(1614,1603340848152879149),(1615,5192913408894349617283712982335513),(1618,8228238769203099328666),(1619,65893615235361301431337010),(1621,98966449619093),(1623,122058072694910),(1624,9187519004480657473702),(1625,1751954682080706564),(1626,1153061708111863998),(1628,1004406083547381919),(1629,544994935116832809),(1632,14094708658021262049327),(1633,1540282755110592531),(1634,9408915964910231601285),(1636,1261038134381191188),(1637,12282011672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2170241,get4 s2170241 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2170241 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6462f985531685 0x1f0a163c5531319 0x1427986e98906 0x22162408009000e) (w 0x21744c48281058e 0x2164424805906aa 0x143e6845708ba 0x18cc004800710de)) (q (w 0x21c317805d00b6 0x2154190830e80b7 0x1414082790f8e 0x1760938009000e) (w 0x21c22e805b1655 0x2126174885080b7 0x217414081918322 0x214636486bb06aa))) (q (q (w 0x1aec44283550241 0x16c43b86c910a2 0x115c22e885900b2 0x143e68625002e) (w 0x21bc00386330012 0x1f1a02dc0870c5e 0x14140805d06aa 0x2be202ec009000e)) (q (w 0x18960938025004e 0xd54428c325061d 0x7145228680910b 0x2916240867a9313) (w 0x64443b4a7b824e 0x1f3400b8859058e 0x1740048005000e 0x21bc003856514f6)))) (q (q (q (w 0x95c31a80090c62 0x16e42c805b0c4e 0x1ba202ec6f31039 0x2400380050a62) (w 0xb1e1ad8b2a8323 0x21ba0c8c05b0322 0x187c3148017133a 0x1f8413c81c510d6)) (q (w 0x1c002800905be 0x1f8413c82bf1092 0x24003800505be 0x2c8c3e2877701c2) (w 0x1aec28682eb0faa 0x2400380050d92 0x10407d456586b6 0x322438380bd0dea))) (q (q (w 0x12f428b83cf038a 0x2c8c2678245057e 0x210400c80f101c2 0x2a144d38279108e) (w 0x21264138a5f103a 0x15dc2bf855513a5 0x1d941dd8517097a 0x212442684c310be)) (q (w 0x27444238019166e 0x1a1440e8a85104a 0x240038005102e 0x19ec2a487788ecb) (w 0x1a1440f8279024e 0x240038005102e 0x174455780169093 0x21ac34b885f0c3e))))) (q (q (q (q (w 0x1b143b284990986 0x213406b817f020a 0x1f0c2878b230976 0x940118849091a) (w 0x2094406814d0be2 0x205c342881d150a 0x2400380050aca 0x216402d819110c6)) (q (w 0x9c1ba82b482ff 0x1d9642a8127004a 0x1f543418b271645 0x24003800505ba) (w 0xd6c3b286bb0a1a 0x1c0028565102e 0x6440bf88550012 0x12ea02dc85900b6))) (q (q (w 0x16c3cf417f81ce 0x21c2978ca68323 0x1ae42a4835906b6 0x9e436281270cf6) (w 0x1400486250fc2 0x21640c8805b000e 0x1d96175884c8acb 0x1ae419d8355193e)) (q (w 0x1f8413c86c50a1a 0x1c00280090c4a 0x12641b781049093 0x9401183690d36) (w 0x3843df8b228047 0x14bc24b80230faa 0xcec1ac835b010e 0x205c2b284810d72)))) (q (q (q (w 0x18943f082791092 0x1b142868009000e 0x16c0c8800501de 0x15344c6402390b2) (w 0x21e36486b880b7 0x327a077c38107f5 0x21741a082810a32 0xdbe2a58b9e8323)) (q (w 0x216436781910ec9 0x294a0c8c02310f6 0x2440b887b0682 0x21740c88005000e) (w 0x1e120c8c8590046 0x1021fdc31f0dca 0x125e2a380ff08e2 0x12045ce84ff0dd1))) (q (q (w 0x12660048007000a 0x136419d81070621 0x189628986ab0acb 0x13fc372c48d095d) (w 0xa601480250dd3 0xa43e185131645 0x2074542881b0932 0x1400380090d02)) (q (w 0x1c00282e70faa 0x2164011887b0012 0x20744d3857a8933 0x37415e457b8d06) (w 0x27c08747658692 0xaf40ae86aa821f 0x1b4434c415d8692 0x1e1c38185dd10e6)))))) (q (q (q (q (q (w 0x642e88229063e 0x137a3c2c133108e 0x1f0c28986a7088e 0x206c12280290e0e) (w 0x153c4d8809f013a 0x1e1465d866d0aa2 0x269c15382a302ba 0x2074533875f1446)) (q (w 0x210400c8681103e 0x240d48279108e 0xe8a223c005000e 0x144c27d47858f22) (w 0xf4c0bd85470a8a 0x153c0ae878517ee 0x8a40f88cbb18b2 0x4cc18f804f0446))) (q (q (w 0x269c5c082a70546 0x298c533874b1446 0x207c412881d104e 0x1cb40d482790d02) (w 0xc9422387d10efe 0x1424c87c905de 0x8c43d8009000e 0x163a0bdc19110b2)) (q (w 0xc8415a444783ba 0x9c0bd88550933 0x960c88127004a 0x1ddc15e875f0ac9) (w 0x120c25d87bd0f8a 0x38440d80290f86 0x49c0048007000a 0xbac3ea851904f2)))) (q (q (q (w 0x1f84011887b10b2 0x1b3c34d84f505be 0x24192802510ee 0x8e0c88005000e) (w 0x1f32012c50f1645 0xedc25b40278a96 0x18cc662417b8a56 0x159622485768323)) (q (w 0x1632396c4710c9d 0x1b2c56c47858be2 0x21360dc82c89093 0x1aea42cc25b03bd) (w 0x1aaa42ec6bf0cae 0x171a42fc15102a6 0x21be275886388ba 0x646003819110b1))) (q (q (w 0x2166241850f0975 0x12ea43bc6c30d75 0x1b140744a538a46 0x29ee18c831f0d32) (w 0x206a529c48314a5 0x2d0e3e18b278052 0x2a325cec7990745 0x1a8c0744baf8a56)) (q (w 0x1c0028b269777 0x148c5a14b278012 0x2d0e0048007000a 0x12dc06f80db1911) (w 0x1f0c2418a5317ce 0x1aac3538249164e 0x211c42080191686 0xb2c3f082d30faa))))) (q (q (q (q (w 0x20745428a23103e 0x8c16a88170cfe 0x2d0e0048007000a 0x3224164823903bd) (w 0x6425d84b701ae 0x49c4238841000e 0x12ec06f85710046 0x2f9c3bc827f0a1e)) (q (w 0x8c1ab854b0906 0x1914365887283bf 0x6442bc81eb0d72 0x49c07582c90372) (w 0x1c00287c90a96 0x64601183570012 0x8c0c885311705 0x6440ef87c28323))) (q (q (w 0xb4c3ea8b4310f6 0x2a1441289d10e96 0x6a433f881f103a 0x1f8416887c91976) (w 0xb5440b854b0596 0x2400380050046 0x77e42685788323 0x1916241850f096d)) (q (w 0x189443d484d8776 0x1f0c34f86c509ea 0x140938b270d32 0x1744439c0070012) (w 0x19c413d856b0f8e 0x1d7c53181a90cde 0x1a2440e8a23103e 0xb5440b82d10f92)))) (q (q (q (w 0x2400380050046 0x28ec657487b8632 0x137426b82f30a1a 0x1bfc18f841f082a) (w 0x153c37186dd0f0e 0x6462c856b0aa2 0x6a401188471082 0x2400380290f86)) (q (w 0x1e1c53d4b27800a 0x642a8854f0dc6 0x2c9c2e887791082 0x207c3af8a630542) (w 0x1f24344881d1446 0x8c16a881705a2 0x1b8e0048007000a 0x9a43f289c1101d))) (q (q (w 0xf45fb81ed047a 0x1bfc3ab87950746 0x15b42108383136a 0x1b8c240866d0ad6) (w 0x21ec15380bf017a 0x21ac09388470032 0x298c0d4881b0322 0x20943a5881f14ce)) (q (w 0x205c16887c90d12 0x1c002802305aa 0xc9443940198012 0x19c43e3856b0ba2) (w 0x641518b9b0cde 0x298c533875f1446 0x6a4344881f103a 0xb5416888170f92))))))) (q (q (q (q (q (q (w 0x1400480070046 0x6462918b1c8033 0xdea134c16701d5 0x7ac1308265192a) (w 0x59c0b182c90372 0xa419288230246 0xd3c0938059000a 0x1d2c61f87c70046)) (q (w 0x1a2440f882514ce 0xb5416888170f92 0x8c0048007000a 0x1440d80190356) (w 0x1ae2002c009000e 0xb2c42a40078d86 0x8c6658023000a 0x68c13e82a6800b))) (q (q (w 0x20645cc87c68013 0xdc13b827904f6 0x26b200cc0050072 0x3e2011c1a70342) (w 0xa606f84bb02a6 0x16625e84490975 0x123434f8bf3095d 0x146429f40f989fe)) (q (w 0xbfc0c681cc824f 0x270c56786a882cf 0x265a130c00500fa 0x51c09d869b06e2) (w 0xa3c16d81b3056a 0x1e243e6427d8672 0x1f1c4ca85f10bf6 0xec40e8a2304fa)))) (q (q (q (w 0x206213ec0050072 0x19fc13e84218596 0x9f416f881684fb 0xb8c0d9427d902a) (w 0x142440d46e3856a 0x143d989990eaf 0x17ec42187cc9083 0x1b1413e48478be2)) (q (w 0x5c2f488410d36 0x1ecc4cc83390bc2 0x18a42c7427d800a 0x1ed462848418ab6) (w 0x1f1c37383d105ea 0x624121838102be 0x1aa413087110832 0x15ac4f285af163a))) (q (q (w 0x298c3fd8a231142 0x1a04625881f103a 0x2a1c00b854d0bea 0xac3d7878d0eae) (w 0x9f440785d10f66 0x289a130c0050d2a 0x1ecc54380170bea 0xd043ab8005101e)) (q (w 0xa3c14687c71032 0x2efa130c27d04c2 0x9e451a47578882 0x215609f81228f6b) (w 0x1ecc435cbb91035 0x1b44198869b000a 0x21cc2f6869890e7 0x60a439c3310da2))))) (q (q (q (q (w 0x1a6a43dc00500f6 0xdec16e887b0286 0x21ac3a6487b8662 0x21ae00287b300be) (w 0x192c36e85f707a1 0x6840e080dd014a 0xe0c5ff82bd03ca 0x20344d3856b0ad2)) (q (w 0x209440e8a630ef2 0xa042a68681103e 0x98440a83550f8e 0x1f5440c86990ba2) (w 0xb7416588170f92 0x1ebc3c682df05b6 0xcec43980170056 0x21ac62b880f10f6))) (q (q (w 0x1a6c00283310f66 0x10dc2f740a58662 0x1d3434c827d0462 0x29605288730662) (w 0x144c4cb88990f8d 0x34c27f87c30246 0x986002807b028e 0x17d43e68789101d)) (q (w 0xd044ca8a290be2 0x21ae00280390076 0xc3c4df822b0569 0x1ecc130813f0246) (w 0x14147899700f6 0x1a7c13e89c284c3 0x1f1c1478261061e 0x1a2440e8a2310d6)))) (q (q (q (w 0xb7416583711032 0x21cc00b833100fa 0x1b1440a86cf102e 0x211a052c005014a) (w 0x12841f34261800a 0x12860a3850b094a 0x12963e685f10b1d 0x290209ec13d0241)) (q (w 0x1a7a423c0050f66 0x21ce34b886b86ea 0x141c00286cf0f61 0x4123d8c8730f66) (w 0x213c40a487b8986 0x206414a8b830f8e 0x1f540bc8b2317f6 0x5cc0a784a110f6))) (q (q (w 0x2d142a0853f1002 0x120c28788b510b2 0xd401587af0f1a 0x86c27a80370076) (w 0x13fc3e187b31772 0x288c03f850708fa 0x209c5c0881d150a 0x211c00b88730cfe)) (q (w 0xde00287b1102e 0x203456684a50c91 0x14fc3ed87dd153a 0x11c433b80390076) (w 0x1744241850f000a 0x5c27f87c309ea 0x1ecc34986951586 0x1f820a7c005006e)))))) (q (q (q (q (q (w 0x168c3e4899d014a 0x203c13b84c10d22 0x1f0c241850918ae 0x5c27f814f1002) (w 0x1a4c3d986951586 0x205a0a7c005006e 0x1534241814f131a 0x142462b87c3101e)) (q (w 0x1ecc349869509fe 0x53e002803704ee 0x130c0b9c2b101a1 0x2f1c1d384a7095e) (w 0x128611a86790bde 0xdc3d9869b185e 0x12960028641029e 0xf942b4858b004d))) (q (q (w 0x19dc01c803b0736 0x17fc64c4027800a 0x1f341df8c891362 0x21642cd84b701b6) (w 0x6ac3e187c90a1e 0x2415384ed0352 0xfa405d813b0052 0x2a1452f8027095e)) (q (w 0x209c5318a67101a 0x11f440f8825103a 0x1e34261867f0faa 0xd403f802b0f5e) (w 0x19040a785d104ee 0x1f842f386790076 0xdc4cc812504fa 0x162a3d8c0050f66)))) (q (q (q (w 0x152c3e487cd0b36 0x207c531856918b2 0x1ec4253839b0d06 0x19dc01c827d0fc2) (w 0xec0a780370ba2 0x203a13ec0050cf2 0x9f613b827d00b6 0x203a3d8c42b081d)) (q (w 0x1a9a125c2770496 0x32c26748478a46 0xea425784a70cfa 0x207c12589990bce) (w 0xdc3d9827d0cfe 0x92e0028679029e 0x12ac1d48a21004d 0x103c4cc813b095e))) (q (q (w 0x1f0c27684eb0856 0x1fc3d9824b0906 0x19e40a780370ba2 0x197423e424b800a) (w 0x9f6002803700fe 0x152c3e4859b0f99 0x205a450c56918b2 0x209433f89ad8d9e)) (q (w 0x9f41f688a11392 0x33c0a287e10d36 0x12ac2e8803b006a 0x129c21a83a90736) (w 0x1401b8679029e 0x289e5108ae69143 0x203c34d86cf102e 0x2a1c4cc80170942))))) (q (q (q (q (w 0xe6c21a83a91142 0xdc33c87b3094e 0x2242450c005029e 0x196c00b824b0d8a) (w 0x92e0028817006e 0x19fc2f888a51049 0x5c2d284710b1e 0x205c33b80390076)) (q (w 0x12ba51ac0051002 0x19e42f58ba10752 0x2b3e21a83a894f7 0x5ce257814502e5) (w 0x17443d98a7b1469 0x53c125869b006e 0x5144cc84a0946b 0x28d41f284af1742))) (q (q (w 0x19e43d9824b0d36 0x14450814f006e 0x2b3c0b9869a8497 0x92c26084c50d16) (w 0x22840a780370cf2 0x205c4d08a9a82e7 0x2664068880f098a 0x29ec0a282b1002e)) (q (w 0x162c3e688a10f66 0xe401d867702e6 0xdc56784af1002 0x92e0028679029e) (w 0x5c40785f3155d 0x17443d98a871332 0x20944068801006e 0x5cc2c587cd0cfe)))) (q (q (q (w 0x1401c803b0cee 0x1f241bb81f68563 0xac406787e116be 0x207c53189eb033a) (w 0x1f342e880350cfe 0xec33b81730b16 0xdc56784af0072 0x53c125869b0cf2)) (q (w 0x92c34d89ad000a 0x10c413e424b829e 0x207c531802707d2 0x174401a84a50cfe) (w 0x92c2608817006e 0x1401d81731142 0x2e8432e869a84fb 0x298c01384af07d2))) (q (q (w 0x9f400b867f103e 0x5cc12584c1102e 0xdc2e8814f1142 0x19e401d80350f66) (w 0x4fc1894027800a 0x40c06840378292 0x19e446884af094e 0x1a6a081c28f00a6)) (q (w 0x40c509414f8d8a 0x1e433c853509e2 0xe3400985b700ea 0x144de4103872a) (w 0x92e002899882e7 0x277a032c00500c9 0x144df427d800a 0xdde0028abc8563)))))))) (q (q (q (q (q (q (q (w 0x2902218c0051461 0x1454344a1800a 0x16de0028ac2894b 0x2ee22f2c0050bc9) (w 0x14421465d800a 0xee002803a902f 0x1fa01cc0050071 0x1403d407f800a)) (q (w 0x210e002889080f7 0x1f2448c0051169 0x144dc407d800a 0x22d60028c269143) (w 0x31524ccc00513b9 0x1455c49ad800a 0x26f60028c2a9373 0x315a4dfc005185d))) (q (q (w 0x145ba49dd800a 0x284e0028c8293bf 0x30b2002c00513d9 0x120424684b70a1e) (w 0x27b603b807500f2 0x7da397c37f0e5d 0x28c604b80930d1e 0xaf40e280e111f1)) (q (w 0x17cc4924a358576 0xdbe13c836e9483 0x34007800b0fa9 0x329456247d59172) (w 0x17c45554a7b891a 0x2a1e1a089950576 0x2aae010801f0add 0x34005800f1031)))) (q (q (q (w 0x18d45d84ab9918a 0x161a561c6c5157b 0xce434d41d183a2 0xcbc2524b278496) (w 0x301a5a1c69b0d2e 0x137c26b81570256 0x55e2448c4e8257 0x2dd621b814900c9)) (q (w 0x12b64f78a850959 0x2062417c23f105d 0xf0a5ccc29b053a 0x146435384b70896) (w 0x2e8637388048897 0xc9e193832900c9 0x251a194c2130b99 0x2ee6496894d1876))) (q (q (w 0x1b9c0d0823f03d5 0xf0c3ce87a10db2 0x1e86338883283d7 0x2f4a419c5d30b5d) (w 0xcd41254bbf8656 0x2f0e1398662866b 0x2f4e2b6866f054d 0x2fa646080cd0955)) (q (w 0x28ec5ec82491911 0x30b406f80db030a 0x123c4f684bb0f66 0x1e42408491091a) (w 0x22403b8075108a 0x20745428a2310fa 0x301e2558bf38cfe 0x37c06d818b1911))))) (q (q (q (q (w 0x2f643bc84b70492 0x21142418a3b14a6 0x207c2a5887d0112 0x19fc40e8a851446) (w 0x261c1958caa984f 0x15402b869f158a 0x15b42e88c27185a 0x1dc03a80790ad2)) (q (w 0x19fc40f8a630a96 0x2fcc6038b2901e2 0x1d403c853911a2 0xb4c46249878d46) (w 0x15f4256860f13a6 0xe6c3978b7d097e 0x2ca65428089108a 0x2fa456ac1a915a9))) (q (q (w 0x2ca62a58b290ada 0x233406b849f10f5 0x27b456684bb16fa 0x2ca404a80930902) (w 0x298c4c388b911a2 0x2a1441289d1103e 0xacc28c867f103a 0x324456a82a6893f)) (q (w 0x1e408280bb019a 0x254049807700ea 0x2384300898e90f7 0x17440d086650db2) (w 0x74c45e85690ada 0x2fe446287710592 0x9240ad887b1172 0x1a9c35585f10676)))) (q (q (q (w 0x19c4243848501ae 0x2a1425b84bf0cda 0x20745318a671446 0xe6c1d68683103e) (w 0xfb41f783b1071a 0x24c044884500ae 0x236443e8099012e 0x264243dc49f0a32)) (q (w 0x15b430186010342 0x211433684850d4e 0x23024c3c87d0112 0x1ecc2b681a910fe) (w 0x163c4c781d913d2 0x21142f886030c02 0x1a9c2ad887d0112 0x22f41cd83a507ba))) (q (q (w 0x238458e88dd0b36 0x2b2c1644ad58b26 0x160e2c183c50ee2 0x18042c781b903d5) (w 0x211435386ab0be2 0x23742ad887d0112 0x12dc1be88d9163a 0xe6c56a8987075a)) (q (w 0x36c462858307ce 0x24c02b80e101be 0x22f428c83cf0132 0x23642c988e10b36) (w 0x6a45e941eb81ae 0xf9c648839b130f 0x1d403c8583059a 0x166c45e809900ee)))))) (q (q (q (q (q (w 0x24c04a81050176 0x3344c38c90859b 0x1dc03a807911a2 0x2436c45838176) (w 0x1804066898f1922 0x1cbc35388d10c06 0x231407380e50b06 0x22e408280bb059a)) (q (w 0x1d4422807903d6 0x254049808900ee 0x166c45e851910fa 0x35c46c859311c2) (w 0x1d2c40f8a6714c6 0x20745428a23104a 0x7ae24f887b0cfe 0x1e742b681a10db1))) (q (q (w 0x18041f383c30736 0xec43368487090a 0x7ac25f84bb15d6 0x207c40e8a63150a) (w 0x164c33f88bd11c2 0xf3c28c887b0b36 0x21f404c8093108a 0x19ea0f5c49f11b2)) (q (w 0x23045b088c9051e 0x15b41c981a90342 0x211402b839b0752 0x129c466887d0112) (w 0x1464355881f14c6 0x19fc40e8a230566 0xea45a7898a859b 0x17d446e84a70736)))) (q (q (q (w 0xb3445e859511c2 0x1204336848711a2 0x298c54284bf0976 0x2bac40f881d0be2) (w 0x15c15985190cfe 0x160e0f5849f11b2 0x23140e982cd1179 0x269c3c281b90f42)) (q (w 0xec433f881d15d6 0x12fc240866d090e 0x236428c89a30976 0x23442c181eb093e) (w 0x123c1c684a6859b 0x1a9c2f885850796 0x1e4159851911a2 0x2364341881d1446))) (q (q (w 0x23422c1c1eb093e 0xacc1d4887b894e 0x160c4c3c6750aba 0x7ac24f88d900ae) (w 0xa2e370828a8b07 0x127c46c8057130d 0xae4535498783d6 0xae643e884501ca)) (q (w 0x6a404e827f054d 0x74c5f388bd0dba 0x2314165858f1922 0xf441d883b30572) (w 0x1e40bd84b7131e 0x22403b8075108a 0x17c40ad8a6710fa 0x2a1435586a70492))))) (q (q (q (q (w 0x207c4c388cd059a 0x2074511851903d6 0xae624f88d90cfe 0xe6c00480bb0951) (w 0x263c36c81a30ada 0x261e43e8089108a 0x16542548c971179 0x18041ea88e10736)) (q (w 0xb2c64889870886 0x1dc03a8079118a 0x1a9c124815b14ce 0x20943d488d10d56) (w 0x7ac40f8a63119a 0x207451182b30a32 0x127c46c85830cfe 0x121c338866d0902))) (q (q (w 0xb3415c84b5090a 0x2ec3db8c9083d7 0x22e408282dd05ce 0xae433881eb01c2) (w 0x1e433f881f14ce 0x254049807700ea 0x2922082c2cd01ae 0x180c35641eb9446)) (q (w 0x1dbc4e342b9868e 0xe4c56742cd8ef2 0x110e1c983a887ab 0x19d402b859d10f6) (w 0x22f224fc6910566 0x1fb42d1876b0556 0x12ac61983a90176 0xb7c64888d1094e)))) (q (q (q (w 0xc642e885ef0ac2 0x15c24f869b0d2e 0x1dc03a805500f2 0xaae34882b30cea) (w 0x1a9a24fc11f09e1 0xe4c1d644a996b2 0xaae36782aa896b 0x35626384c101a9)) (q (w 0x6e401e8a311179 0xeec238857d07b2 0x233446884c51172 0x158c46c81b701aa) (w 0x15402980b10ab6 0x27bc15082ab0a92 0x3563f587ab0fc6 0x19d42608443095d))) (q (q (w 0x15c06a88d10b07 0x2d7a06ac2ab0566 0x168c34588bd183a 0xaac15984c1165a) (w 0xb640f047ab91b2 0x17445af88bd1462 0xa840db82ab00ee 0x1ede46c856300aa)) (q (w 0x2a0c43dc5190dd5 0x1a5c36088e916b2 0x23341dd87b70566 0x236406a85610f56) (w 0x23745748b788f57 0x261c2ad87aa930f 0x356155854901aa 0x1eae155855b0db5))))))) (q (q (q (q (q (q (w 0xaaa2e1c5c309d5 0x15843d949ef95e2 0x12bc05880c90ac6 0x23044f7844311a2) (w 0xacc33a805701aa 0x21ec47440d58556 0x19942f886190aee 0x191243dc099012e)) (q (w 0x13c43f18c2d150a 0xeec33a85bd0f6e 0x1eac46c84c1119a 0x1ecc0648c91015a) (w 0x160c05885630ac2 0x234402b82b30556 0x1ede03c807700ea 0xeec3db868f10f5))) (q (q (w 0x13042c188cd0162 0x23843d588d911a2 0xacc2a4805701aa 0x41447240d58556) (w 0x16840df88bc8557 0x27dc1df88cd0052 0x15dc2bc83bb0906 0x152443e8089108a)) (q (w 0x1eae08f83148b07 0x3e434f827b0dad 0x299c05684f10b7a 0x324648867f103e) (w 0x239403c807700ea 0x158c2b087b301aa 0x19d425784a70162 0x1e429a40f98566)))) (q (q (q (w 0x27d22dec0f900ea 0x207451188e10952 0x1b5e06a88e50cfe 0x2c842c1861111d1) (w 0x12dc4628c890dae 0xa442c850f01c2 0x22442285bd0906 0x20944e8809b10fa)) (q (w 0x209c52f881d150a 0x19fc40f8a670012 0x239405d855b11b2 0x324406288b901aa) (w 0x158c2b087b30192 0x19d425784a70162 0x1e407c8c2d0566 0x1ae2014c07500ee))) (q (q (w 0x35426740f986d2 0x158c2b087b3018a 0x19d425784a70162 0xf341f440c58566) (w 0x156c2b08029018a 0x1e425784a70162 0xacc33a80990126 0x298c50685688053)) (q (w 0xe6c2a4867f103e 0xacc06a88e50052 0x30b42e18664818b 0x14642548c2711c2) (w 0x174406288e90a72 0x298c51185690ada 0x236433f881f103a 0x1dc03a80790ab6))))) (q (q (q (q (w 0x19d42a48099012e 0x22e41f2839b0566 0x15c01484430986 0x15b2062c0d511ca) (w 0x2ba41f2c67f13ae 0x3544728549018a 0x2382062c0290736 0x12a606a88e5144e)) (q (w 0x12a457685d115a1 0xacc2a4810511d2 0xa41cd80d511ca 0x7da254c8dd018a) (w 0xec41ee8a7f0372 0x15c22180970126 0x6a445e8055036e 0x1a0440f8a630ada))) (q (q (w 0x23942ad88d90736 0x324648854901aa 0xe4c25485630f66 0xacc06284ab0052) (w 0x1e403b80750cea 0xd740fa82c88b07 0x160c1f6810511d2 0x9ec13c88c9118a)) (q (w 0x1a7c45e8319054a 0x15a42b685d10352 0x1a0440f8a6314ce 0x1ecc05580c91922) (w 0x12ac05d84a90ac6 0xe6c1c98443018a 0x1d403c80570052 0x152404c809300ee)))) (q (q (q (w 0x239415986770cea 0x1b443a6402981aa 0x3160bb85408157 0x234206ac5d31631) (w 0x113432440298052 0x12544e641058882 0x2a145118a4a8883 0x12a62268c6e8887)) (q (w 0x160e06f852d0975 0x16f630183470d51 0x1aac2e1c15b0975 0x10344f387b28daf) (w 0x15c2468491091e 0x148c56647b780f2 0x2bc33d487b8906 0x27362f08696815f))) (q (q (w 0x1540fb82e3036d 0x1bea171c0970126 0x1b3c61a49d78bbe 0x27d646889ef8982) (w 0x14645a48b3d0d59 0x231446c84c11636 0x17ec36786ef05aa 0x27d446c8b9711c2)) (q (w 0x4c06846ef91a2 0x4c248882c93eb 0xbac16f80d0905b 0x2b8a524c4b113ef) (w 0x13ac616848306de 0x29241d4848f071e 0x15c16a88c5105a 0x14e4159807700a6)))))) (q (q (q (q (q (w 0x1464351807900ea 0x1bbc46688d10776 0x292613c89c686df 0x7842c48a31165d) (w 0xb5446c8077118a 0x12bc1d48015036e 0x14c02b8c9101a2 0x1e4159807700aa)) (q (w 0x146446683bb1172 0x6de262807511b2 0x17c433989e715b5 0x2e443d9840d0e26) (w 0x1204246848f13da 0x15c16f8c91036e 0xeec03b807500f2 0x6de46c8519119a))) (q (q (w 0x12441d480af095d 0xdbc36d81b70026 0xa402b88d90a96 0x2be37788d10566) (w 0x25c2c886170cd1 0x16e45fc41b78132 0xb5423888c507b2 0xf436d81b711c2)) (q (w 0x1bbc46682e9117a 0x146426288b9015e 0xafa0dbc6cf11a2 0x6e4658436f8e8a) (w 0x2314070827906de 0x22f40d4803d05aa 0x32440db83b105d2 0xa403b807500f2)))) (q (q (q (w 0x22e405786ef119a 0x2be16f88d1098a 0x12c4255848f0751 0x2bc41689f7036f) (w 0x2344159805300ae 0xacc57d40af8dde 0x152c531856886df 0x2bc15545b9903e)) (q (w 0x23241c68a868557 0xb2c1478af3118a 0xcc401484a3056a 0x12ba251c9a71446) (w 0xabe2478889055e 0x2bcc29b849b0569 0xa443f82af0f66 0x67446c84a30937))) (q (q (w 0x15a42b7866f0a96 0x17bc155833106de 0x207c531805500ae 0xacc055867f103a) (w 0x1d6a251c0af11ca 0x99c23883a30f2e 0xdfc11e822103ca 0x15e43258649189a)) (q (w 0x152c2fd89eb1506 0xf8439b8ab08db7 0x1ecc0d781930a6e 0x236443f82af0936) (w 0x288c251839b0db6 0x2074531880d13a2 0x17bc33f881f104a 0x15402b80ab11c2))))) (q (q (q (q (w 0xdbc15986a30052 0xaac05788e50662 0x2c605884ae8157 0xcc415980ab0d3d) (w 0x2bc56940ab91a2 0xd1c1a48c868327 0x1c5c4d881bd0576 0x4cc05080c10e2a)) (q (w 0x6a413c87b5054e 0xb9c16988bd118a 0x324443e8089108a 0x1e403b80750156) (w 0x2e044d3881f14ce 0x233415480f1104e 0x64c40e8a850986 0xaac28c80af11ca))) (q (q (w 0xdc434d41af91a2 0x180462542ab8566 0x2fd45e742af88d2 0x125a1f0c87d0112) (w 0xf4409781370dee 0x192c328876d17f6 0x6ac1b782af07c2 0x22442282a7054a)) (q (w 0x203440f8a6710fa 0x209c5c08a5f104a 0x23940d788b90eca 0x2ac6488279015e) (w 0x269c03c807700ea 0x2dea24bc193103a 0x1edc4c784af13d2 0x22442285f10eda)))) (q (q (q (w 0x1d9440f8a6310fa 0x324413c81af1172 0x1e403b80750156 0x126e0c9881d134e) (w 0x126c3258be107c1 0xdbc34f82af0bde 0x125c05d80bd11a2 0xaac1bd86d111c2)) (q (w 0xb4446282790eca 0x15402b82b3064a 0x207c5338097012a 0x20744d38825101a) (w 0x23940d788b90326 0x1d40558c91015e 0x23240f1807900ee 0x147444c8ae080ab))) (q (q (w 0x28440518166812b 0x1db44c783d10e4e 0x265415e8bff0a26 0xb4446283411132) (w 0x269c3a9887d0112 0x2b7c1a2827b03c6 0x1dc03a80ab1922 0x22e440f8a6700f2)) (q (w 0x288c02a8095035e 0xbfa0b3c193103a 0x1d441f280a31546 0x1dcc4c783830e4e) (w 0x2ffc289876d0c0a 0xd0444c8995057a 0x269c3a9887d0112 0x22e45338adf068a))))))))) (q (q (q (q (q (q (q (q (w 0x20745118095035e 0x9ec0b3854b0ef2 0x1dc03a80ab1922 0x1540c9881f00f2) (w 0x15657080af11ca 0xacc04ac3250d3d 0x207c5318b5f0ba2 0x55446488bd0326)) (q (w 0x2ac64886a300aa 0x28e03c807700ea 0x22f4337836f1975 0x1540aa88c9064a) (w 0x1d40558c910d46 0x2bc472807900ee 0x133c1e7844a82cf 0x12c42a789e90f3a))) (q (q (w 0xdbc34f8cbb18ba 0xa9c05d80bd11a2 0x21f4422832502ce 0x288c40f8a6714c6) (w 0x22e40c9881d150a 0x232445e81a9035e 0x3244351805502aa 0x1e403b80750156)) (q (w 0x28c15980af11ca 0xa8c18c836e8147 0x28c33686711976 0x239402a88bd0352) (w 0x1d40558c91015e 0x207c533807900ee 0x187c55940558326 0x2ae2a680d48147)))) (q (q (q (w 0x163c28683b117f1 0x1a42057c6290d7e 0x13042cb80d58d92 0x129a0aac05511d2) (w 0xe6c1f383b113da 0x24c46e80c3144e 0x207c53182b30132 0x2bc344881d150a)) (q (w 0x2394344881d150a 0x238415e833b02aa 0xa402a88e90146 0x59e3bc87bc815f) (w 0x2be0dc80af11a1 0x261c2b4839b07dd 0x12f42e987bd14c6 0x162c31483b111ba))) (q (q (w 0x26404985970b0e 0x15447480a311c2 0x2d6c51341938052 0x163c31488dd0186) (w 0x298c54287410187 0x2394344881f103a 0x2bc33786710326 0x28c47080990126)) (q (w 0x15447480290372 0x103c2408b00815f 0xf143a08c2d17f2 0x162c42c86290762) (w 0x1a0c47285970b0e 0x1dd43bb87131052 0x1e402b80e1015e 0x6e4159807700ea))))) (q (q (q (q (w 0x2be014805511d2 0xf143b88a450e81 0x24c06141938052 0x23a405188e10132) (w 0xb22051c02900aa 0x64c3b880d706ae 0x298c54280a3078a 0x2394341881f103a)) (q (w 0x28e02a88e905aa 0x2be0dc80af118a 0x53a061c2d11179 0x1544748b9b0632) (w 0x194c07541938352 0x23a41ab82c900ea 0x64c464832500aa 0x324415980f114ce))) (q (q (w 0x1dc03a81b90596 0x3ae51980c300f2 0x2724408838d0b1d 0x23443b384ab095e) (w 0x324446480d10326 0xa343b882950532 0x1e406180eb0cf2 0xa403b807500a6)) (q (w 0xacc02a88e901e2 0x1b92061cb8d0372 0x216407d8c2d0176 0xf6c468839b01c2) (w 0x1e439087a7153a 0xf4238807700ea 0xb8c00a83ca81d7 0x22f447285990b16)))) (q (q (q (w 0x202c52b80eb0d06 0x237423885d30c92 0x17c430f862911c2 0x6e4159802900f2) (w 0x30c46280af119a 0x2392075c05511d2 0xf64341803d16ce 0xec42c387a714ae)) (q (w 0x6e401480eb0b1e 0x6be05788cd08e2 0x15342e98bcd0ca1 0xf643d28a6311ba) (w 0xaae4708471007a 0x1adc1e581031111 0x163c03c86c911a2 0x15447481b90052))) (q (q (w 0x161c2cc88bd0556 0xa4075858f0762 0x202c05788cd0372 0x1852081c8e1035e) (w 0x14343cf42ab9742 0x1f6c47480eb0a8a 0x23344708471035e 0xaaa171c055015e)) (q (w 0x15aa17fc87d0112 0xbfa1b7c551030e 0x91c171817718f6 0x207454285711896) (w 0x231408188e50d06 0x3ac2c783b10186 0x238423881b90052 0x1542d680af119a)))))) (q (q (q (q (q (w 0x171c1ca83ca85c7 0x163c03c82e30ba2 0x2bc0dc802901d6 0xbfe3aa826685c7) (w 0x91c1f0c1cd0e7a 0x312c328836f0442 0xb8c46e85d30156 0x1a0c0f1881f14c6)) (q (w 0x202c08188e50b56 0x15c44708471035e 0x3ac2c380af119a 0x3f2081c1b90052) (w 0x6be0708bf90a7a 0x87404f82fd0699 0x2fdc07d82bd0446 0x1e2c0d380d9050a))) (q (q (w 0x263c03989b50db2 0x224422817702f2 0x1d4c01e805510fa 0x269c412874b103e) (w 0x1a144138a5f103a 0x37406c8990813f 0x22643e8089108a 0xe74044809f01f9)) (q (w 0xf641eb846508d6 0x209441387a914be 0x6f40e0803d0d0a 0x16542c888bd11ca) (w 0x163c2c383b10206 0x23340dc802901d6 0x22606188c5015e 0xf6204fc9c115d1)))) (q (q (q (w 0x1ea45428a5f035e 0x1a14412881d104e 0x2302057c3b1007a 0x7b44f681a91716) (w 0x209440e874b150a 0x129a061c0290d0a 0x234204fc2b3013e 0x2bc46283b10186)) (q (w 0x32d2057c03d0112 0x23a42a688dd06ae 0x224435b40c380aa 0x27c2468491091e) (w 0xe6c46888c1051a 0x30c2b585690352 0x22f433385d103b2 0x23a430f86690b2a))) (q (q (w 0x30e04b809900aa 0x27c24685350d6d 0x154474807500f2 0x20943a581ed11a2) (w 0x540cc86850752 0x163c51080c303ba 0x165445e803d015e 0x25c03b80570cd2)) (q (w 0xf3c04480290132 0x23a457788e50c3e 0x15447486cb00aa 0x23741b48cb4813f) (w 0x1b142e885d30d3a 0x2be02a88e90566 0xd544628bff1191 0x17c435c833b06ae))))) (q (q (q (q (w 0x20344d380af0c92 0x1b143448825103a 0x11c4044805511d2 0x64a057c09f11c2) (w 0x22f401e81a9147e 0x1e416f82e91922 0x224159807700ea 0xd5446480af11ca)) (q (w 0x1f92061c05511d2 0xb7c64881a9174e 0x1d403c8cb511ba 0x15447486c900ee) (w 0xf406182e9117a 0x238404482e9117a 0x27e05788e5013e 0x352057c0b1094d))) (q (q (w 0x55446640b18982 0x15ec46240c3813e 0x1e7a06ac2770ee2 0x3544e0848d0a6a) (w 0x2394044807500f2 0x15447486290186 0x166c14681dc81ab 0x12bc2c2878901a2)) (q (w 0x123c1d283c51112 0x14c06a8013002a 0xacc078802900ee 0x23a4314809f119a) (w 0x1d7c26b40d580aa 0x40e13c82be81d7 0x19ec24688591859 0x269c54282bf04ee)))) (q (q (q (w 0x23140708683103a 0xa403b807500f2 0x22606188e50112 0x55624783a5015d) (w 0xa40aa887f0f65 0x187c2c986648327 0x1f942b588e10ba2 0x1544748099012e)) (q (w 0x324451081a90a9a 0x7640e988bd0326 0x35446e80890146 0x1d403c80c311ca) (w 0x27c46682b300ee 0xacc506408991a2 0x53a04fc05511d2 0x1d7413340a38662))) (q (q (w 0x3561d180c38f32 0x6ac1bf8471047a 0x27ac2b486490c96 0x15dc626809f16be) (w 0x2744406854b1666 0x22446c867f104a 0x1b1407c869a813f 0x17c402a88e90566)) (q (w 0x1dc03a8c91013e 0x23a415980a300f2 0xeec466409f80aa 0xf3407083e91936) (w 0x540cc867b0902 0x1e40dc81e103ea 0xa404c809300ee 0xe6c04488d90a96))))))) (q (q (q (q (q (q (w 0x20b40684029918a 0x28c42d188d1036e 0x24c029805703ee 0xb640144053812e) (w 0x15a445e819d00a6 0x1e46488b5f13d6 0x152c078807700ea 0x28c2e8808911b2)) (q (w 0x27c47286c10d2e 0xa602a88e90566 0x2ba41cd83cd07cd 0x24c03c89eb0ad2) (w 0x174446c854b0132 0x2c840aa86c30d2e 0x14e159805511d2 0x143c35b85f11725))) (q (q (w 0x12042468c2d0a6a 0x23342b4839b015e 0x1b0c34b85d100a6 0x1d403c82b31642) (w 0x152c02a88e900ee 0xa4470808911b2 0xd5435c402991a2 0x15e30c86cb00a7)) (q (w 0x24e38383c118f5 0x23a433f86c911c9 0xa44e4882500aa 0x2e9417488bc812f) (w 0xc9416a8c91175a 0x1dc03a80790662 0xc642e8808911b2 0x25c15986970d36)))) (q (q (q (w 0x2724412867f11ca 0x299c60f40298052 0x6a4344881f14c6 0x23a415980a28113) (w 0xa44db409780aa 0x174418c80888133 0x22f415986970d36 0x1d404b8c910132)) (q (w 0x1d6472807900ee 0x1d203bc4c30955 0x15602a88e90d8a 0x6ca03ac32b0d3d) (w 0x28ac5cd4079832a 0xa417588b88113 0x6640ee402980aa 0x25e00880d080ab))) (q (q (w 0x29c204cc00d1359 0x3440b409f8052 0x2be014800b001e 0x2ba059c0b304d1) (w 0x3c3e640f9956a 0x53e014800d0016 0x30220aac55b1789 0x158c19441938702)) (q (w 0x6de2af81d6835f 0x2c2a0ebc0910ead 0x11745d941e18aa6 0x7de1c58c2283eb) (w 0x20ca123c3851831 0x21a462442698a9a 0xb660468b8e8567 0xb20dfc031037d))))) (q (q (q (q (w 0xcc644402d8d46 0x8e00f802285c7 0x18e20cfcc31033d 0x192194c637010a) (w 0x32721a6c0290276 0xa8401643818bb6 0xe2e0f18bba805b 0x2621cec281150d)) (q (w 0xf3612d80998052 0x2ec21ebc25d0c75 0x319c55043ef8c62 0x249c520892288cb) (w 0x125e2a5856888d7 0x126e014800b13bd 0x2462251c1a9120d 0x1aba25ec91b0502))) (q (q (w 0xb0a29bc779106a 0x1efa161c3410502 0x43a2bdc3410502 0x43e26e84d702b2) (w 0x16a02ec54d00b9 0x46418a41598502 0x176e31a86be89bb 0x185600a8407042d)) (q (w 0x18de4e8883918d9 0x18e60148b270d2d 0x172c2b182550429 0x95c10a46538b8e) (w 0x13c2332c5cd0b8e 0x2cf4599466789fa 0x772365c6ad0d3b 0x3c64646db84b6)))) (q (q (q (w 0x100c27746ef8052 0xcb418080650562 0x1722180c029065e 0xc9a38bc0290496) (w 0xf3416443278052 0x3c64547218d72 0x8cc15a47278052 0x1cf60148a130d32)) (q (w 0xa428084fd00c9 0xf1e1e3858c8a03 0x6ac4f582290545 0xc3c0b488548e83) (w 0xa40b94745862a 0x92e014824a82e7 0x278a032c02900c9 0xa402147578052))) (q (q (w 0x9f6014827c8087 0xdda158c0290561 0xa421843778052 0x1d760148ac08863) (w 0x1292250c0290941 0xa42db44a58052 0x179601485e48b6f 0x3a32ec0290cb9)) (q (w 0xa4005400f8052 0x36014800c8017 0x22d23b3c0291141 0xa44cc47718052) (w 0x1e2601489b88ee7 0x2cc23cbc0291379 0xa44df479d8052 0x1ece01489dc8f4b)))))) (q (q (q (q (q (w 0x123dbc0291425 0xa45a140058052 0x20460148b748f7f 0x2e7a014c0290669) (w 0x1b0c3df43358776 0x20ce196865c905b 0x192422c3f51335 0x48a42ac32f065a)) (q (w 0x1ae243ec31502d2 0xcdc15a46358c6a 0xf2a0d8c6790362 0x83c00643378b36) (w 0x21fe2e88aae841f 0x219e2c388670b15 0x1a5c448c5eb0f6d 0x1b3c3d248a18d36))) (q (q (w 0x181437581ca916b 0x1a5c28387b68397 0x167436346eb8d32 0x224437546c78982) (w 0xcb45b146eb8b6e 0x1c3c2aa86869123 0x100c0324687967e 0x2b1445cc4eb0232)) (q (w 0x22e427648bd891a 0x197c32d82369173 0x197e1ad86b88cb7 0xa6c13a85e1042d) (w 0x4fc01b8311049a 0xde21b823100ca 0x19411781390625 0xdc1bd814305d6)))) (q (q (q (w 0x205201bc4370d9e 0xf2a126c2930522 0xf451b4275889e 0x1c1c37a8040889f) (w 0x1cee39d86fe9183 0x2316005800f1029 0x3a1e3c633078d 0x1a464c36306ca)) (q (w 0x298c3f240078c4e 0x9a466c689103e 0x1baa468c299052e 0x9640ee46eb8d86) (w 0x4260848c1291b3 0x2ec46ec9f30549 0x93415a48e1895e 0x29ec5d184f0849b))) (q (q (w 0xa3c24c48e5891a 0xdec16981828933 0x1414411834f023a 0x1192474c2b10666) (w 0x3446244658aa6 0xcf419f898e918b 0x26664d08b32930f 0x26862e9854d17f9)) (q (w 0x178c2f2832709b9 0xaea26ec28f0b92 0x5543e645e59326 0x98613085fb0bea) (w 0x242a3e6c32f00c9 0x15341f249938fca 0x1b562fa86d487cb 0x2bfa4d6c55f0cf5))))) (q (q (q (q (w 0xeec4ab49b79516 0x14644c149b992ea 0x26fe33f8964937b 0x1a7a1b5c36b0d2d) (w 0x154c4c449dd8862 0x154c2bc49898be6 0x249454d891c93bf 0x24ac49386371246)) (q (w 0x4ec09049e39246 0x5bc0b484ee93cf 0x27ce54486aa93db 0x27de12e82550b91) (w 0x27cc4bf83e51309 0x25fc513898293e7 0xf741c683aa941b 0xf8c21683ae8757))) (q (q (w 0xf8e05689e687bb 0x14e24f3ca0d1309 0x260a508c081010a 0x2602509c97f15ce) (w 0x295c33f897d15ca 0x279c35588370fce 0x2502515cba913cf 0x125403f4a3181d2)) (q (w 0x26844a44a338926 0x3a4336866f128e 0x28aa4d0c33b13ce 0x268619d89a10b36) (w 0x111a4f3c00b002d 0x289c4a444478b32 0x27ca515c9471296 0x128c48d49f3833a)))) (q (q (q (w 0xdae1b5869e946f 0x212a51fc6050d5d 0x31c4495484b990a 0x26141c589149483) (w 0x18f40574a459296 0x25145dc89069497 0x127e24a849e94d7 0x194a538c00b08aa)) (q (w 0x2752103c25d040e 0x2534495868104f6 0x4fc0b4812093ab 0x2a2624984f2950f) (w 0x2b1c55f8013150e 0x272441289be9517 0x1a643db87ee937f 0x4c359852f1192))) (q (q (w 0x8da359c493002a 0x95419d843113e6 0x9642c78ba9049e 0x93e158850d04ba) (w 0x26823f7c2711625 0xd9c22e87ef1716 0xac4249824f001e 0x93e359816f0a1a)) (q (w 0x14e404282d506cd 0x13cc0b786b3049e 0xebc0098493150e 0xeac1ee8abf096a) (w 0xdac219839b158e 0xd9e510889c849f 0x93e1b584ff049d 0xeae1b584ff1515)))))))) (q (q (q (q (q (q (w 0x12d400a81f5001d 0x5bc27f8433157e 0xdac1d584e1040e 0x11740074207849e) (w 0x51c0a482b4849f 0xeae074894c8293 0xdaa359c2cb1461 0xa6c0da47ef957e)) (q (w 0xdac27f87ee836b 0x232622f800e8fdf 0x25824d0c20d0b99 0x27ce4df896315ce) (w 0x2a2e1bb8a218736 0xc2c279816f049d 0x124c2e689f71316 0x2a2a127c393071e))) (q (q (w 0x1fbc127836b09fe 0xa3c0da424f840e 0x10cc27f83ac836b 0x81c5f2824e8617) (w 0x25d4302897a840f 0x17ec2fa8972849f 0x1e842be424f849e 0x1fbe0b583e286d7)) (q (w 0x72a4fbc3411261 0x2eb425e4a8b8a32 0x13ac3f784f0897b 0x158c10585cc9537) (w 0x2a8614889ac8417 0x249a551c5fb17bd 0x21410a4ab1854a 0x226449a42158b96)))) (q (q (q (w 0x22644a445cb928a 0x2ace2e585fb1272 0x2ad62e382570b99 0x2be05781b7102d) (w 0x21ca0dbc2811275 0x1cec0d648178616 0x257c566894e835b 0x24bc56689348e77)) (q (w 0xbec121820290e7 0x894324420385fa 0x2c8c47d42258c9e 0x2b0659188f885fb) (w 0x21ba431c40910c5 0x2c744a4486f8812 0x2ace55986a69597 0x2492568c5191309))) (q (q (w 0x249a569c947005a 0x251a56ac949005a 0xf6a565c8b11596 0x6fc2be4a17942e) (w 0x2346468867a95b7 0x2b861698bed156d 0x2b8e15a82e501a5 0x2e8c1f1c08307c5)) (q (w 0x23962468a9b11ca 0x14e40088215016d 0x13c403888951152 0x2ad431f421589d6) (w 0x15344b048958b8e 0x1fc03d8a4a9153 0x7cc12f4ae580fa 0x116422e858e83e7))))) (q (q (q (q (w 0x157c14d867a84bf 0x2c742fa8a4695d3 0x19fc50f8a0e948f 0x24dc0d487b4941f) (w 0x2bb64be89251222 0x1a9a577c29d0cf5 0x93c5754af1849e 0x173618285cc95d7)) (q (w 0x3a579c29b17ad 0x124c038886f156a 0x2c2e0ee825e90df 0x7ce10281f3046d) (w 0x25f44c08a091139 0x196c0da830e9413 0x2bae575867e836b 0x25f44c085d31411))) (q (q (w 0x247c0d4890a9413 0x9b6136837a9627 0x2c6e44e8c591221 0x2c6e58d889d1249) (w 0x4f2590c45d0c79 0x13c4038867b0606 0x124c1c783930d3e 0xdea038c8170026)) (q (w 0x13fc038413d911a 0x1be03786a68607 0xc0c298850d12ce 0x218c55a85f1001e) (w 0xe4c03884e11316 0x2154189438f902e 0xddc1c78a2089c3 0x1b3c3c4438f8606)))) (q (q (q (w 0xeba1c7c38f0f13 0x81446448638b2e 0x242c0e28930840b 0x2326238894e911b) (w 0x6d632b82050369 0x2ea44df8b130ad9 0xe6c2d081b5000a 0xebc1ee80b5040e)) (q (w 0x12d415889a1065a 0x124c1c784f3023a 0x2b1c0388433075a 0x9ac0f941b58606) (w 0x169c194845f001e 0xcb44d0811d036a 0xf7425a80b5040e 0x124c1c784f30562))) (q (q (w 0x2b1c0388433075a 0x2dfc32d40b58606 0x26fc51880050f6e 0x541cd8ba90432) (w 0x161d785a1075a 0x26bc32c822d0279 0x12d410380051316 0x4840b180810562)) (q (w 0x13cc0098505016a 0x10cc1d68493071e 0x161818ac700e2 0x20c002889513e5) (w 0x12d41cd80b50242 0xe3c27985050026 0x1c421983ad0926 0x81c5958303158e)))))) (w 0x24c2002c789071e 0x207451189a7073a 0x5ac9410d02 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725355524),(2,1062977620600905925),(3,140203907334319),(4,169328347734036),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,9408713264989821378611),(17,188186834760201105790816354310),(18,1540281105843150873),(19,959373385271623826),(20,15906726077),(21,106663500726279),(22,92367500042293),(26,106663500726409),(27,75264377023101588324442280),(28,106663836401810),(29,109414427410578),(31,145140366901257),(32,145140367032329),(33,11275534473),(40,15089778950057228369924),(41,140754603065531),(42,819753550150434983),(43,140203907702971),(44,188021991923734),(45,66527634800690),(46,207265123156018),(50,13691617436),(54,21103076624461752256839064645472927748),(55,1117009264344154206),(56,129757137821893),(57,14942214005766452543494),(58,129757137559733),(59,8117526774615043678356),(60,94569476980901),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,140204444598462),(68,1607818056279957540),(73,7890704117939240199130398261903366),(74,15839494331),(75,810737553594581141),(76,113261375971486),(79,113262516822174),(80,188022796754963),(81,17114562741),(82,106664775925906),(84,126033542186047456325828627),(85,66528037658660),(87,589329282504779927391449628818),(88,1148554809748136137),(89,10403119255),(90,571996610280965215797631770745),(91,128658296758419),(92,8006832781778564096147),(96,1243008891927830546),(97,1463696820017659944),(98,1585318752055189529),(104,810733705035423890),(105,954848893111279762),(106,188188649182078811798258417704),(116,139650057699387),(117,15385007946422381330506),(118,100065759912082),(119,12175256455500821782597),(123,12765570287405265018909),(124,71939646596776409353797790),(129,1396146124611698710),(130,1657386792527847503),(132,15121510078609214046209153087049875460),(135,7018411948854286449054533474811925),(136,1080990368634232943),(147,193522570068048),(149,3858156880637391879129872562009310750438457350),(156,10805797016),(164,995395035397914781),(167,1035941175671111782),(170,127008827916394),(171,14647124667723489001476),(172,544994384287326263),(174,14094708658021262049311),(176,129660762420795607546544150),(179,188572821504050),(185,130307900022971),(189,1540300897052647497),(191,1540282755110592543),(193,88521290514584),(200,1720444884228071515),(201,178125917454405),(205,8338730055519884828711),(207,7139687983347417645198686195736580),(214,1541591888941272553707278082113540),(215,1062978718233223331),(216,950359038788657300),(217,94569275629730),(219,1116992771199557683),(221,12961514535936590303646308439838212100),(223,2089281327771039405301756061679620),(229,572015983461122086),(230,10847144907794660253730),(232,8781695141208057569449),(235,14462675240287337824262),(237,13624737989),(238,819750800968704162),(239,886422498857074025895694229602),(240,1612358492768493638),(245,1860056472676450383),(250,8670987650768714547362),(251,3652793136153727483908),(257,6369414459848786694579663816376346),(259,1062977619862528191),(261,1062978718233108643),(263,1058459173606678686),(266,345766766418765211733841908916364112134300),(274,1657386792661942317),(285,1342104578082299938),(290,1396146124410445846),(291,30830375736082308503060484),(293,15906726044),(294,76773947729005798654902398),(295,1080992568865448047),(303,1040455773703495846),(304,7158066364011812626543),(307,1369121227842879528),(308,1630365194897940554),(310,9445818437715709255840),(314,114912388505794),(318,130305752391836),(325,1338782651207984607975840436764676),(340,188022797180995),(341,2555858464789129534723152861593606),(342,1585317651738239001),(343,572023680713719887),(344,14832853164),(345,569483248557709473859642834972),(348,14093884491595489140783),(353,11437553315291882373142),(354,911217564834519616688321085487),(355,17114579103),(358,3615931167705068355609),(364,23575750731575332442406918),(368,4685968424769788723238),(369,255037108223340089959562477572),(379,13577312605486631477289),(380,32154084280180270561156870592750759830465087062020),(382,103371791337882714293026871),(383,1747423596542001192),(384,8670969634170108092603),(389,121510733324482),(390,71335294326897291684176051),(403,112162871140533),(410,3800470683630199971890),(411,8597223183125627551913),(418,210015244214303),(422,112161730027669),(435,66527702114372),(437,108210298300759654317613094),(439,195720317820963),(443,1974491),(448,195720250826797),(452,1585388572453355593),(453,98964569808937),(455,129757339148485),(462,945879890288464348213743673399),(465,1459208065542299714),(468,112163609419970),(469,1144016572014461054),(471,116561924391109),(474,1396149973036736534),(481,12027736546106405347394),(483,9408884439712907468966),(485,113263121064130),(486,131405465313438),(488,14610172612439680614406),(490,130307363242181),(491,8855513644349823500479),(493,12101424440460393652249),(496,30829416388282042290593826),(497,113811936993429),(498,66527634685988),(503,140754603040943),(509,22971841336687916407193604),(510,229254751805490),(521,1657386792661917765),(523,7342376160618397548606),(525,8117540287063797620936),(526,188579666862087),(528,873797844385022006),(529,7379206587923457818631),(531,13577312604387119833129),(536,1671357),(544,999920078253678739),(545,227057674633295),(546,572023680713711707),(547,5050909321196418182810300444950690),(549,945889565199456730109268525122),(551,4464440851153048338457),(552,8560293671679284551816),(562,4169446102448839639090),(565,8855491124149307170868),(569,12396716465226540220488),(573,130306155331784),(574,131955422773452),(575,131955422757064),(587,195720318345284),(588,102816485245076),(589,113261375897751),(591,990912328102273171),(592,1974485),(593,837761893560393765),(594,16175177884),(596,188023938105423),(598,1860047126156525638),(602,124808798503109),(606,102266796671027),(616,1585318751249883161),(622,596759038692808011505621967018),(624,918838790138970266),(640,121510733455532),(665,17047478490),(667,38387453497865138430525490),(683,7139640937394167932271273084911622),(690,13208364209366475989071),(698,14228611241),(701,1544804495136317462),(704,13208440772759499882534),(705,1540300897052254233),(708,3468303168071438483481),(731,140753663336636),(732,207265190436932),(734,1720444884227645487),(737,1540282755110658079),(741,115460902113240587350884446),(742,71335294344902343942168731),(749,1148544913472209071),(754,421967250374600801396843684066801486004228),(778,7637866384454172639403),(786,7748737179928536990979777603788882),(794,1153061707843092655),(795,197370860937319),(796,140753260740789),(802,22951977030),(809,71939794188730202729169068),(814,14832804012),(815,140754603065503),(818,71335294344902343740719266),(819,8080633286467893411994),(825,235302065684530),(835,69952712569416116717545354074852999172),(838,140754602025055),(846,210563859537958),(848,206725233705086),(856,9408915967110395953323),(857,1144030866068398248),(858,210015244656719),(867,1148554810352115913),(869,4685968447312394436646),(874,572019282331656265),(875,14094852773211955413023),(876,14499438098204019703812),(877,1076460377775333538),(878,14647012050793696116740),(879,1540276157235519513),(880,14794586003383372529668),(881,75262569062031781549850772),(882,990912328840544404),(883,15089787958356128956422),(884,120410819035284),(885,140203907522741),(886,486442641329111076),(887,7600842277073078861864),(888,3547433),(889,227055728476210),(891,3252489),(892,3350793),(893,14315015698961427202052),(894,188181697009966716149051817988),(895,14610163604140780027908),(896,11437553315291882471449),(897,14942204997467551956996),(898,130869835760325128897200163),(899,14351918195407746891782),(900,119860996235427),(901,1153061708111864030),(902,233103042428978),(903,231453774987314),(904,210015244394575),(905,3514711),(907,1071985919098437788),(908,3252501),(910,279798931323641768027426439172),(911,1582161660512826952449269436645382),(912,633902376736029476273035395222),(913,188022797328454),(914,3186971),(915,9150512897751291936888),(916,1585329197550215197),(917,3514715),(918,1657386792661884976),(919,188022797148227),(921,4685936919366223913033),(922,3318049),(923,139652272644191),(924,3383643),(925,12618608890893283606610),(926,9445651799581023117460),(928,13135468945794836873261),(930,66801195160903945496641682),(931,2924841),(932,3449129),(933,3481897),(934,17181671605),(935,3186987),(936,3219755),(937,3416379),(939,131404995747998),(942,140754602934471),(943,3416411),(945,1677910021),(946,11437553313092523515929),(947,71939757254703061325463715),(948,1878059875398467634),(949,3547445),(950,1396176911071592495),(952,17181794524),(953,140752186941626),(955,3547447),(956,229254751731762),(957,549711876443420933127109247128),(958,3219787),(960,3219773),(962,1044962120431878255),(964,16712040667),(966,106663500726277),(967,3318091),(969,3219781),(970,3252549),(971,17181794523),(973,3187015),(974,1153058408503091386),(975,17114710238),(976,1396161518982586406),(978,17181794517),(979,3449161),(980,3481929),(981,8080520683831013228691),(982,2711877),(983,106663500726289),(984,1067481768373346498),(985,140753260478620),(986,544968543952085028),(987,13691756725),(989,8154316667875466035357),(991,140753663393979),(993,981891382267494490),(995,873800593164091450),(996,873790697559441448),(998,112162871140524),(999,1720444884228071486),(1001,227056332455986),(1002,927837191354384408),(1003,21103076649220553042591711637287256068),(1007,572019280586596425),(1008,873797294629208116),(1010,1603343596931948585),(1011,3449189),(1012,210563725279268),(1015,122608030015637),(1016,4058747620859293802546),(1017,1720444884228038750),(1018,188025011920966),(1020,3383659),(1021,3416427),(1023,3481963),(1024,900826588974825544),(1025,1585318751250260037),(1028,3023205),(1030,3481969),(1031,1053948976305422442),(1032,130306960498860),(1033,103374594981745098452312086),(1034,1144020968852832382),(1035,129757070532802),(1036,873798394140835894),(1037,116561252991122),(1040,9445818460807802511536),(1041,12550856858),(1045,162731278016529),(1046,140203907580091),(1047,1720444884227596335),(1048,3137905),(1049,121510330605755),(1054,1720568580225597519),(1055,1032550203062307908918308126758),(1056,1148547113099509926),(1057,1144036913919049874),(1058,145655974592827369775372087065332959723524),(1059,210015244632155),(1060,140203907727543),(1061,18791727109),(1062,188023401308233),(1063,1720444884227678255),(1064,104466155454634),(1066,13691756731),(1068,22951976982),(1070,1148550411768807614),(1071,210015244001311),(1073,9187528014428355788997),(1075,8560329705973391835302),(1077,17248911580),(1079,71335294344912241560207555),(1081,103371643980144688172253238),(1083,140203907596478),(1085,1540300898462031945),(1086,539799590273130441112164728978),(1087,1657454962584436809),(1088,981884784526180375),(1090,140200283357354),(1091,202317723713553),(1092,129206912049330),(1094,954863187835805735),(1096,1058450378587521197),(1098,628946084214071732561583390922),(1100,1720444882952609847),(1102,195720318378052),(1104,140753663393973),(1106,1914091971422290000),(1108,15705210979),(1110,109411956125732189210689610),(1112,115461271264294843655635003),(1114,16712032469),(1116,71032583247640519694049452),(1118,71032583247640519895376044),(1120,193140408490553001469529890822),(1122,1144027566728003710),(1124,116561655242833),(1125,12101964941685715771400),(1126,544997684499882025),(1128,1017930627868541111),(1130,228706942304350),(1132,860287595661549730),(1134,544968543817842708),(1136,544758000333977082968624504882),(1138,70730278001253668527489173),(1140,9445728381666013405360),(1219,118477608298068373619736582),(1220,4464621031426389106729),(1221,1071986469458452675),(1222,66527030820914),(1223,14462598659850004201478),(1224,1582191371073917402547305542893572),(1225,13135036635968764207157),(1226,1720444884026351671),(1227,104466155479194),(1228,66527836299302),(1229,1582216129875072045039775274549252),(1230,4169446090902021226537),(1231,3375225),(1232,8707921672961711890605),(1233,2809977),(1234,195724143591522),(1235,3383607),(1236,66527030894642),(1237,1541626553982344917482255098626052),(1238,127007687327907),(1239,1062978719374139562),(1240,14351864145614343290884),(1241,1612350796187099174),(1242,14499483139698522718212),(1243,196271349309547),(1244,1080990367828803655),(1245,196819964190793),(1246,139654083772511),(1248,129208120131762),(1249,1067481766225600674),(1250,11437445230550093021225),(1251,1396149973036711961),(1252,3481957),(1253,846779546229530778),(1254,140753663516892),(1255,544759813722670512407171031194),(1256,3481959),(1257,255039224581488759049312927748),(1258,76773652545041582826946580),(1259,117269973957713831009583108),(1260,140203907596495),(1261,8191345281054270775475),(1262,15839494348),(1263,1612349146919657510),(1264,1148554810352320734),(1265,76775645036653103243755572),(1266,1630365194897940522),(1267,72543150109230114912059504),(1268,1769969080590188548),(1269,195720318345252),(1270,990912328102305951),(1271,136904701550793),(1272,17114693813),(1273,1117024664688427076),(1274,878300893853974677),(1275,954863185084014651),(1276,3252551),(1277,12064521930267762491398),(1278,4685954936513512489010),(1279,3137879),(1280,4685968442363786870846),(1281,13209409044480025837647),(1282,2433145),(1283,684613117615161349),(1284,74962256307174529263452228),(1285,17114693852),(1286,9372026982006338297924),(1287,544997684567154736),(1288,17047478447),(1289,13135225826743652696132),(1290,3088681),(1291,13909205359683929710617),(1292,23891599365),(1293,8121016325),(1294,13208364209366475857993),(1295,3088753),(1297,3383679),(1298,572023679438250039),(1299,66528037658692),(1300,572023680713678910),(1301,9150666053125849776186),(1302,100063678734341),(1303,3137657),(1304,1144030866068373672),(1305,120410684907682),(1306,93700237206988899345645609),(1307,837768498012176421),(1308,193137688850243785514731831302),(1309,210015244476478),(1310,13171470721219056558121),(1311,14093884488297558556734),(1312,9372026982009962094644),(1313,1153061708514517182),(1314,9372062984418702459000),(1315,4685981960860928294960),(1316,1396149973036736537),(1317,628946084140266739667870007454),(1318,69827109306430),(1319,8892402627248079315142),(1320,572019282264440900),(1321,188025011920918),(1322,855787295844245658),(1323,3449209),(1324,8117540287063797637321),(1325,1153058409979510985),(1326,3615985221895981555737),(1327,3514649),(1328,572023680713711710),(1329,3416421),(1330,69827109437534),(1331,3416373),(1332,1612349146651181129),(1333,886441843551989962457528729658),(1334,136905372786904),(1335,3088737),(1336,67405731997299143102152851),(1337,4685981958111276793929),(1338,1153061707843354831),(1339,77380144830929271837483184),(1340,25636626494),(1341,990912328840634522),(1342,1612358493171146790),(1343,66527366266918),(1344,196819964190790),(1345,1612358493171146822),(1346,3383639),(1347,995400533492850834),(1348,999919527357079706),(1349,69826169856038),(1350,1720444883556876367),(1351,1387138925356941332),(1352,23892639749),(1353,71939794188723605458084010),(1354,190221686366234),(1355,1585329197550215200),(1356,140753663516860),(1357,8117553796212875280533),(1358,3449175),(1359,572013783028457542),(1360,127007687352483),(1361,69827109462119),(1362,1896077572711030825),(1363,1071984270165958695),(1364,210015244214327),(1365,23891640325),(1366,3448953),(1367,1657386792662171721),(1368,93096143358191336641937428),(1369,115461271246282647860666462),(1370,1062978719843958959),(1371,140754602934455),(1372,927841590474686518),(1373,17181671581),(1374,140754603008175),(1375,121510263562434),(1376,103371643763927925593358391),(1377,17114652847),(1378,999920078253891738),(1379,14228742341),(1380,470968576149796767899684002923542193684484),(1381,115461271264297046370148446),(1382,1540287703718445129),(1383,130305551278274),(1384,139654620708959),(1385,8633913994994082898026),(1386,8855274923878597517424),(1387,8781690634857973596329),(1388,140754603065527),(1389,487301465229098891434045293365726900518916),(1390,153826075057111709574152350216366183202820),(1391,1387141124380139545),(1392,1153061704621629596),(1393,616558219569349973360910762130),(1394,628946084140266739667064602770),(1395,195720653922372),(1396,127007687401635),(1397,8855491124145750483038),(1398,74962034712087604405026876),(1399,124258908332179),(1400,14094393464882962882654),(1401,1058450378654703779),(1402,25636626542),(1403,13208332681418425950249),(1404,99517749035156),(1405,14765490285),(1406,229254751608882),(1407,210015244656747),(1408,990912328639266911),(1409,14351940706808008589316),(1410,1603340847549096009),(1411,500914421684394344904658361086213282119684),(1412,8080624266071344644251),(1413,571996610686834115616328450210),(1414,1477242807097303108),(1415,140203907711164),(1416,17181409389),(1417,116560313516069),(1418,70730351788226115544768659),(1419,195720318378020),(1420,66527702040612),(1421,13135135721761327120452),(1422,1720444884228071518),(1423,1153057858343862378),(1424,9372026984762365960366),(1425,1540282755110592537),(1426,1396185707433091094),(1433,196819964190758),(1434,2810167),(1435,1612349146650828835),(1436,1585318752055173141),(1437,3449191),(1439,3449143),(1440,3137847),(1442,1585329197550370889),(1443,13208364209366475661353),(1445,2891897),(1446,544997683627786313),(1447,195728975347780),(1448,572019282264440905),(1449,8781695141208057520291),(1450,115461123694870047895838814),(1451,1720444883556851791),(1454,2924855),(1455,1603340847884443689),(1458,140204444598494),(1460,572023680713678942),(1461,140204444467387),(1462,1724940787072729168),(1463,128657827389637),(1464,4685981958111276785714),(1465,2892119),(1467,188574767890526),(1472,3514721),(1473,17114579127),(1474,124258908332215),(1475,572008833682432022),(1476,572023680311025758),(1481,4058747620860099182665),(1482,1544791303614152742),(1484,873801144262352950),(1485,1387141674538803236),(1486,1837510434241421378),(1487,441404446032314418),(1489,128656686538949),(1490,3984960623671788322857),(1492,15705358435),(1493,17181671611),(1495,210015244574799),(1498,1540282755110805583),(1499,1387141674135920659),(1501,98967321829435),(1502,210015244181535),(1503,104466155479210),(1504,544992186069491734),(1505,9445818464107210014889),(1507,131957302050973),(1508,1040435979809480854),(1509,107606351922292306368299012),(1511,193133457167108237248782532614),(1512,14631469139),(1513,13135468926553383272468),(1514,122604070314094),(1516,69827109437531),(1517,1720444883825385566),(1518,11363464594523140005933),(1519,8523817070),(1520,1387137825644093485),(1521,1148547113099706558),(1522,16712040635),(1523,229253677752355),(1525,1071984270166999111),(1527,128657088454765),(1528,17181802683),(1530,1396146124410462255),(1532,1540282754305286169),(1534,486442641329258546),(1535,1396149973305188390),(1536,17047437407),(1537,1878054926186668085),(1538,14631469151),(1541,544964695325745172),(1542,119858847801396),(1543,229255087276082),(1544,207264854720562),(1546,15436775523),(1547,1878127502678442034),(1549,1387163115082653732),(1552,16711843894),(1554,1080992566852010065),(1556,140203773296739),(1558,981897980142665818),(1560,23623090193),(1563,1153058409308397769),(1564,15121652085187000624538223610226065412),(1566,2679109),(1567,1387141124380270633),(1568,586854307718535750471763902618),(1569,1585318751988457545),(1570,11990734953972924284934),(1571,1878059874593038386),(1573,544997684701659216),(1574,202317723713613),(1577,14093884491596361588791),(1580,1603340845535633449),(1581,195726291075108),(1583,9445737372922416595103),(1584,855786745484386458),(1585,1153058409308299417),(1586,17181663389),(1588,136355146301539),(1589,162730472669201),(1590,210015244656743),(1593,8855473082259450224692),(1594,128654940856372),(1595,8154307660125851435165),(1596,170980635459634),(1598,945892586112053204432405626904),(1599,8117553796212875288733),(1600,3434418217380607984984112947094243016936833028),(1607,180325209153544),(1608,927840490963058740),(1609,118479416146543790858043398),(1613,3800470677032324612118),(1621,98966449619093),(1625,1751954682080706564),(1626,1153061708111863998),(1628,1004406083547381919),(1629,544994935116832809),(1632,14094708658021262049327),(1633,1540282755110592531),(1636,1261038134381191188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2170241 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc4d0859313e5 0x10cc1cd8ac7096a 0x1c427f82b1000a 0x1bc05a8ad0827b) (w 0x262c2f886b312ce 0xe341c9839b13e6 0x166c2c9813d102e 0x1c427f8433075e)) (q (w 0x13fc4f9406f800a 0xe6c0378be310ba 0x141c78071040e 0x10cc27f886280df) (w 0x1be002806f00e2 0x295418a8255042d 0x12bc06684ce80e3 0xd4413640b5894e))) (q (q (w 0x58e14a8b98827b 0x1eaa0dac00b0e4d 0x101427941f3853a 0x29c422042058612) (w 0xc8c117830e840f 0x8b623888a48433 0x20e2135c5550aed 0x8ac03c426d8ffe)) (q (w 0xe6c5a7800480f3 0xc0e2018438800b 0x192191c2b11171 0x18445994329841a) (w 0x4bc2a341c38386 0xc3c08c8328865b 0xc9c14783298622 0xca444887cc871f)))) (q (q (q (w 0xe4e21f85768653 0x151a1d6c00b0ddd 0x10e21d7c091011a 0x100c23c83a709fa) (w 0xd4c0da43dd8bc6 0x11cc268443386a2 0xf042bb4439931e 0x1ee421c443f8c1e)) (q (w 0x1d9a21cc051136a 0x6ba239c5630536 0x123425344798806 0xa541a7832889a3) (w 0x15b64dd894e8aab 0x257a2d0c4ff12c9 0xd441bd46578942 0x2c24277465990aa))) (q (q (w 0x9ec379465b89d6 0x1bbe12a83108d67 0x317a219c4330621 0x1154219472782de) (w 0xc52219c11909e2 0x178c23c47678536 0xd4c280820688f3 0x7cc1888255041a)) (q (w 0xf9a103c29d023e 0x1464565425588fa 0xddc16d85a68f57 0x1de24680768f73) (w 0x258a3e6c4c3094d 0xb9c2d348178986 0x13fc4af485d86ee 0x2c741f88b0090c7))))) (q (q (q (q (w 0x20743fd8a2304d2 0x146457548a5903e 0x235660188d49173 0x258a4c5c20d03e5) (w 0x19fc40e8a2318da 0x27744ddc37709fe 0x19d404a8214937f 0x100c1818475112a)) (q (w 0x26fc10ac06100c6 0x1bc1bb85a51376 0x218c10a89dc8607 0x1bc1bb85a50606) (w 0x66a10ac3771172 0x279453e87e103f2 0x19d433c8493092a 0x209445287fb13a2))) (q (q (w 0x2c6433f819d103e 0x66e49389250ba6 0xc0e12789bd14c9 0x20342098adf1369) (w 0xabc5148c9314ce 0x250440f8825144e 0x21844b085750d06 0x258c47a889b119e)) (q (w 0x218c23ac24f123e 0x13fc158821b0bd2 0xdbc0d647e18ba2 0x192c6268a7d0442) (w 0x2094531880d13a2 0x214c33f8b19103e 0x152c4938c73117e 0x29e4243806c835b)))) (q (q (q (w 0x170465c89491806 0x13c4397843f0a72 0x5144de8ac514f6 0x258c24686e51956) (w 0x2a140d18005092e 0x2c6453189d11446 0x1a0c40f8825103a 0x1f8446f88711156)) (q (w 0x92c09281ad0a96 0x1ee442e82150ba2 0x1b61bb85a703c6 0x6ac028837f1739) (w 0x125c44384131506 0x20344e88a1913d6 0x17ec40f882514c6 0x6b4036867f0827))) (q (q (w 0x17440f1824b024a 0x16941e787b9042a 0x66a036c3770b4e 0x12c23a419b8a96) (w 0x1e620d6c67f0826 0x3fc1d180410df2 0x2a0c0bc80bf06fe 0x297c02688fb092e)) (q (w 0x104c4528a6313a2 0x19fc40f8825104e 0x66c18181ad091a 0x17440f1806d049e) (w 0x1ee442e82150fc2 0xddc2d385a5079e 0x1c7440182b280db 0x2b1453d8539029a)))))) (q (q (q (q (q (w 0x6ac37285191956 0x228c58c80050ad2 0x2e0440f8a6310d2 0x248c1578681104e) (w 0x112c2c189fa8337 0x180c0cd866d0a9e 0x49454288a311ae 0x1744157895f0496)) (q (w 0x1a0440e8a2312ea 0x1ee442e87e111f2 0x8542d385a5079e 0x288c57a806d06ee) (w 0x75a0cdc681103a 0x1c4441780ef0efa 0x9a458e86a90832 0x25cc2b48c4b0c96))) (q (q (w 0x288c0cd8ba9049e 0x207453187fb101a 0x25d4340881f104a 0x8542e8806d1146) (w 0x2594036c37709a6 0x6b62018a9a8337 0x13fc372809513ba 0x1bc0cd81d7891a)) (q (w 0xa6c20580268337 0x464103843309e2 0x81e2468505117a 0x20344f58c4d1355) (w 0x121441b88390fce 0x146446a86a7090e 0xa44b282071296 0x174412585e9024a)))) (q (q (q (w 0x238c45788750336 0x17ec2a587b91252 0x1b44bb83771302 0x66e3c7875a8053) (w 0xfc4278420781de 0x1b943fd8cab04d2 0x28245ed839b106a 0x16844b2848d0a32)) (q (w 0x26042fd802912fa 0x1ee442e806d12ee 0x8845cd402986ee 0x2ab43fe406d8636) (w 0x26bc40a421584d2 0x259a181c20d1316 0x75e03781d70052 0x17fc599823d0c95))) (q (q (w 0x1da209c9d1101a 0x17f45e740778196 0x53438e8c4b0ca2 0x32ac5628a7b0a72) (w 0x20342098005095e 0x207c41281ab14c6 0x123403b86831632 0x92c092850512ce)) (q (w 0x1ee449581d70ba2 0x239c2d285a703c6 0x260c4c288b310f2 0xa44bc854b06ee) (w 0xc6405d89d480ef 0x1bc34f8095095e 0x259c27f848d130a 0x28320ebc0290f72))))) (q (q (q (q (w 0x123426184a70736 0x13c400987b08867 0x12bc65580d114f6 0x2f1c2198a270736) (w 0x123427f87b903ae 0x169403b897f12ce 0xddc0148983130a 0x1584205886e8053)) (q (w 0x3462b6895e80ef 0x207c0e28281107d 0x20744d3882513a2 0x3c006881a83af) (w 0x10dc32d44338016 0x5a435f443f80c2 0x11d607383b482d3 0x10ca0cdc19b04cd))) (q (q (w 0x154c456456d86b6 0x20c040863a8b07 0x16962a589228b43 0x1aea2ffc79f0051) (w 0x18c436287730ada 0x15b601485ff0c5e 0x4c202812109e5 0x81c13341218106)) (q (w 0x192420a843d03fa 0x258c2d785b10c96 0x207c3fd8ba912c2 0x2c4433f8825101a) (w 0x86c2f884d31282 0x78c15889f30666 0x196a103c6c50ee6 0x168410383d708ae)))) (q (q (q (w 0x1b1463286b70d76 0xddc2d3856d0052 0x10164e388fa840f 0x6d2207c457081d) (w 0x82a21ec35906b6 0x82e15884e50bd2 0xa4362877312c9 0x27dc4a04029840e)) (q (w 0x2ada272c967040f 0x344f3456d8d92 0x93c2f9897e8bff 0xec03f82548c63) (w 0xeec31b8a8284ab 0x1afe16f80288d6f 0x28c232dc9ed0cb5 0x26dc3f246bf8d7e))) (q (q (w 0x1be636787968dcb 0x18c44b3863701a1 0x258c32086cf0f2e 0x1afc2d1859f12be) (w 0x2f1c32d40d18052 0x168e36086bb0d2e 0x4c24a840f09e5 0x2afc2498120881f)) (q (w 0x1a3c175804307ce 0xf5c22b84530b46 0x2d943ae8c650f2e 0x34401486c10d76) (w 0x103a068c3770b52 0x174c49240b7816e 0xa417480d08243 0x1bc12588e481a3))))))) (q (q (q (q (q (q (w 0x12ac56284a70276 0x12343ce84ff0d16 0x19aa014c02901a2 0x34a037c437085e) (w 0x1922068c0ad0276 0x121c58140d38ba2 0xa943598760881f 0x2a1c544830a8b47)) (q (w 0x132c34d83e9016e 0x114c22b843f0086 0xba4175875d06d2 0x2d941eb85a10f12) (w 0x1b0434883770d76 0x28c2014c6f90052 0xb7c01480b785d2 0xc2e21585ee8053))) (q (q (w 0x277a1ebcac11269 0x2042215c6090392 0x1054077443f846a 0x1056042861481df) (w 0x199a229c4ff09a1 0x15c43184457891a 0xe2e150838a89a3 0x1cf22d4c28f1881)) (q (w 0x1a5401b460980c6 0x18561bc8ae0806f 0x2a7a038c28f00e1 0x14ac0f546318782) (w 0x95601a825483d7 0x2c1a295caab1795 0x30c421c4637910e 0x39c07285e48873)))) (q (q (q (w 0x190426845e5857a 0xde01b8be489a3 0x196e2ef81ab13d5 0xa7a014c02912c9) (w 0x258214fc013002a 0x3440046678be6 0x24f2335c00b001e 0x242a347c9011646)) (q (w 0xdec1748319174a 0x1a5417581828d2b 0x9443c48c650ba2 0x10cc13d83590d72) (w 0x14c429786c91282 0x94415080b684a3 0x198a014c95f0052 0x292205bc66908f6))) (q (q (w 0xa44b24251966a 0x11ee16a84bc8053 0x259401482df123d 0xcec2f884728053) (w 0x1a62331c6ab0d4e 0x140c2828855094a 0xe8a34ac6cd0f7e 0x29a42bb8c4d077e)) (q (w 0x5e42a046bf8a96 0x263c0a885448e23 0x24f211fc23f0c8e 0x6940f8464784f2) (w 0xfe37a86fb007e 0x85a0d2c3bf04d5 0x13a4189426b98c2 0x127e24f88148deb))))) (q (q (q (q (w 0x187630e821109b9 0x47418a8479064d 0x187426e861b001a 0xc9e14785630426) (w 0x132a23cc2850db9 0x186e34884dd85d6 0x25844b3888d1515 0x23a437c895f0aea)) (q (w 0x2eac3c482b10462 0x187633e80290d9e 0x1b245d582e9006d 0xa430e873d86aa) (w 0x1bd44d0461d8cfa 0x24dc2e989388deb 0xfac216847c8ebb 0x1bbc18a43eb87da))) (q (q (w 0x1b3c01b8baa87db 0x229c46d899a885b 0xd5435d447d90da 0x1e3e2a985b08ddf) (w 0xf362c583cd0b09 0x206a186c24b0619 0x1a7a3cbc55f0aba 0x19ec19189db0bd2)) (q (w 0x1a7c2e684ee8647 0x19e419485e70806 0x83437a43238646 0x215415885050496) (w 0x18f422344ef8a06 0x187422087968b9b 0x161412d863c8bd3 0x1b3c5d546f58b16)))) (q (q (q (w 0x255c57f89548f73 0x1ff6174842c8fc3 0x4741e683950075 0x162a400c4eb09da) (w 0x1bd2401c0390076 0x1414279830d072a 0x124c33d88010612 0x1254577430d9006)) (q (w 0x97412c858e8deb 0x1be457283950b9a 0x19ec5c2830909e6 0x2b9212cc6f5061a) (w 0x1bd412c84930df2 0xc5408c824a84b3 0xc0410582130d3e 0x97431e420b8536))) (q (q (w 0x161c1a9809e8603 0xa6c4d6820b0602 0xc263fe861d04b2 0x165c1e58353015d) (w 0x26b410583010612 0x1bd412c80150536 0x1e5a105c7fd0c3a 0x156c2f48503162a)) (q (w 0x161a105c61d0416 0x27e1e6809f0eae 0x1bd433d820500fd 0x8163fe820b1466) (w 0xac442a82090629 0x139c104c29b0a06 0x81414d867b0f72 0x7cc4e18be4840b)))))) (q (q (q (q (q (w 0x10a42ad808510aa 0x1fc08f84f30882 0x19d430e855f0aba 0x81634a820b040a) (w 0x24ac49e8a491201 0x96613583168417 0x9ae22c845d0b09 0x2c841048459088e)) (q (w 0xd3c1a884e31496 0x81430e87fd0f72 0x5bc3fe42098df2 0x82634a82050412) (w 0x1e2419289c303e5 0x15741028a111086 0x1874104855b0abe 0x8161af85da83e7))) (q (q (w 0x2dac31a852f0865 0x7cc30e86c906aa 0x8242988b6a8413 0x156c31e420983e6) (w 0xe403e88030b1a 0x18b42e740398076 0x74631681d08603 0x11c43f288090c91)) (q (w 0xc363628baa8613 0x312a013c29b004d 0x13fc18643178ba6 0xc343628772861b) (w 0xe56256899e861b 0x1a7a1e6c5b90cfd 0x5a213ec30504fa 0x1ca42ab41698b42)))) (q (q (q (w 0x110636287a4860b 0x8f437d83b90e0d 0x152c4cc8c4d0aee 0xee623882250e5a) (w 0x24a223c48d0ef5 0x1de2049c0e1048a 0xf141cc44ad890e 0x107c20c853e8733)) (q (w 0xf0c01784be89c7 0x3ba273c79b081e 0x111a279c1930f5a 0x22ea223c48d0f9a) (w 0xb222abc8bf1056 0x7561b181d5052e 0x258a2bbccbb1209 0x153435945b99192))) (q (q (w 0x176e2a68a5c8b9b 0x30a2f4ca5d11fd 0x26cc35f822103ca 0x20344e88ae70c96) (w 0x2ac40f882514c6 0x30e2f9867f0ba6 0xc344b0896312be 0xd640038ac30472)) (q (w 0x2af2003c30d12ca 0xc34003861d0d92 0x1c36283ee800f 0x8e61868432800f) (w 0x14bc29880070865 0x15345cf43ef861a 0x5fe28d817e8a5f 0x162298c5f7062d))))) (q (q (q (q (w 0x16638389b101ca 0x8e217bc5f905ed 0x1b1435d8a7506b6 0x85a11cc00707de) (w 0x1b14377422b8456 0x24c421580c28c5b 0x258433f882513a2 0x2e0c316802912be)) (q (w 0xa6186823907de 0xc34014837712c5 0x16407282448053 0x16637f86fb0dba) (w 0x7ba061c4ef0645 0xb1c2194239838a 0x1e1f78007061a 0xa4003862f0f3d))) (q (q (w 0x65c0ee400787de 0x9160a48ae28053 0xaea163c3590d75 0x203a186c779154e) (w 0xc8e007800b001a 0xdea1f7c00f0bfd 0x194211ac231046a 0x13be23887290dfa)) (q (w 0x130c3c884e70d1d 0x17dc277895b0746 0x24f447388790eda 0x352273c72f09c6) (w 0xc5c325847117ea 0x9e43f281a309ce 0x2ac2e9893d0702 0x356573872f09c6)))) (q (q (q (w 0x3ec3d081e7122d 0x1a3c16d80e117f2 0x24ac49e82dd1202 0x209440680ab01aa) (w 0x209c5c08a5f134e 0x2074542881f14c6 0xe6c22986e90176 0x19fc40f8a6315ce)) (q (w 0x1c4bf80d5800e 0xd2423a41e78a1a 0x1f84612830488eb 0xc1645380f10986) (w 0xf3c24283c317f1 0xc1426782fd11f6 0xae445383d113f2 0x330c4f4430591b6))) (q (q (w 0x114c1cd85690cda 0x21b415c898f060a 0x2ef458e88db114e 0x2b2c04a85d1055e) (w 0x298c5118a851702 0x1a0440f881d104e 0x298449b42af89fe 0x15c40f382af855e)) (q (w 0x87c10041e78a1a 0x1df407785b50312 0x263c2b5889d0ea2 0x254305860d0ba2) (w 0x2b2c45886a7177a 0x207453187fb1446 0x1534269867f103e 0x260c27f850d0313)))))))) (q (q (q (q (q (q (q (w 0x22ac46f897b000e 0x25820f3c1e71272 0x20745118967163a 0x258c003850d0cfe) (w 0x103c25d41e783ce 0x2cdc35f89d30f22 0x27445428a131666 0xf041df8a63101a)) (q (w 0xe5440f8825103a 0x239c45988790cfe 0x25e449e820189a2 0x2f52182c50d000e) (w 0x25d2182c305049e 0xc144c1897b1712 0x79e0f3850d000e 0x11a423884f314a1))) (q (q (w 0x20e440685d30c92 0x2c7441a87fb04d2 0x260428684d30bea 0x79c4be8007130a) (w 0xc160dc858c83cf 0x3521cac5f504d1 0x356003897f0402 0x24ac3838cbb05fd)) (q (w 0x239c45980b50a36 0xc5c32885f90442 0x1534246895b08e2 0x203408284ff0156) (w 0x25fc2e9867f104a 0x7a446040b5800e 0x14f418b86510bf2 0x146c0708cc901f6)))) (q (q (q (w 0x2d41e784c31202 0x1ba405d80d5020a 0x297c509839b08a6 0x20944138a63101a) (w 0x174c33f80ab103e 0x1c45988e712fe 0x3562fa8214816b 0x2d428c8b69055d)) (q (w 0x24f406a8936816b 0x13ac1f88007016a 0x2d624681e709fe 0x22ac46f89bd0311) (w 0x260c4bd84ff1272 0x250a05ac0b5000e 0x9206ac4ff0a26 0xef425b40258906))) (q (q (w 0x1b6403984850a2e 0x6260e6873f0e86 0x61c11e822107c1 0x7365b984ba830f) (w 0x79e13f80bd054d 0x14e2100c4370a15 0x5b410ac535000e 0xabe27c871082db)) (q (w 0xa9a17fc6d314b5 0x1dac08181ed01ea 0x1f8c3f689a70de2 0xa7401340f584f2) (w 0xc5e542884c804f 0x25221dec5dd13ad 0xc421f0c93f168a 0x24ca013c855004e))))) (q (q (q (q (w 0x153420244e78a26 0x145e2a6893689df 0x14d64b3800717a1 0x24d449e85fb108d) (w 0x24f400389328a73 0x239a2dac5190a1e 0x127a2ffc8d3000e 0x181c2d7449f80ee)) (q (w 0x1b6c2c5460787ee 0x175e2eb84268c1b 0x156624285590ef1 0x1c5a316c6d11531) (w 0x267231ac05f041a 0x143c19a463d8906 0xbfe26082fe866b 0x2132219c4a10865))) (q (q (w 0x324234ac7f70e26 0xc8a00cc7790032 0x1c4208c2d0c7a 0xec21980170132) (w 0x9e4007800d0016 0x1b4e17587d48d7f 0x1b6e0f587a3191d 0x193c32489b5047d)) (q (w 0x1ab43948225189a 0x1e9c51187dd1016 0x146423887a30f52 0x151413181ba847f) (w 0x2e04112864f0e52 0x2bd441c883b101a 0x1b6c11f83db0742 0x1e34015851904c2)))) (q (q (q (w 0x10cc00b84710f5e 0xf4006800b001e 0x108464841bb8da6 0x1f9c54e87e5004a) (w 0x2c0078433002e 0x8fe0038c2d001a 0x175c17b817715b9 0x3dc2a28c430c92)) (q (w 0x8fc3e587db1016 0x174c36486ef0f8e 0x30b419184830a1e 0x6ec46280071082) (w 0x1e3401580990da6 0xec23882150f5e 0x2c0078433002e 0xba43e441bb801a))) (q (q (w 0x34005800f0376 0x1a5c2f880d28377 0x14fc27a86c116ca 0x1f0454e880d0fb6) (w 0x1c616850f109a 0x6ec0a78471042a 0x2c0078433002e 0x1adc46240d3801a)) (q (w 0x5c0dd814f01a6 0x34005800f0866 0x9dc1a782c881a7 0x324460187790f8e) (w 0x15e44e98819059e 0x20d454e84bb0a96 0x2643538631106e 0x3c3d7878d0936)))))) (q (q (q (q (q (w 0x69428c800d0016 0xfac00284528377 0x120c40d87c30982 0x2c01d80350cda) (w 0x16219800d001e 0x1f9c0028b3b0375 0x19ac2b886a7106e 0x16462851901a6)) (q (w 0x53a01cc5970071 0x34c3358039000a 0x2c006800f0866 0x231401c814f0bf6) (w 0x2c0078433002e 0x16069866b001a 0xf9c2f3842f0d2d 0xe601d803504aa))) (q (q (w 0xe43b887a5157d 0x10cc3608b650c76 0x19ac2b88005042a 0x3c006800b01a6) (w 0xb5452e8ab88073 0x1a2c3ea86ef0f8e 0x2c2a58039098e 0x19ac10a800f001a)) (q (w 0x30b4287848301a6 0x206a01cc005000e 0xd401c83eb0982 0x34007800b0076) (w 0xd6069866b0866 0x2ae464886bf0759 0x53c2b682df05d2 0x1610a8005006a)))) (q (q (q (w 0xd6529852316ed 0x2ae400380251859 0x1f5201cc81d150a 0xb4401c80d385ce) (w 0xe600281b50cfe 0x1a0c40e8a850049 0x34c00281b50377 0x1a7a069c2d11572)) (q (w 0x2c130423f8496 0xe4462800d001e 0x9541bb83ee84ab 0x2c00680d30f86) (w 0x2f7c0da40d3801e 0x34c01c88c5000a 0xec2ad80ae8073 0x2be007800d0016))) (q (q (w 0x292069c1630591 0x64007800d0016 0x3c006800b0a96 0x30b4342881f0906) (w 0x6600281b5000e 0x23145ed84b303c1 0x56c0df41638032 0x7861dd8bc10afa)) (q (w 0x20641a582cb01d1 0x1cc0df878b06d6 0x1a9c30889a70056 0x2ebc24384850d56) (w 0x2744336881d1446 0xe41d6867f104a 0x6d4462878d0f5e 0x340058019000a))))) (q (q (q (q (w 0x155440c4255801e 0x9541a28bbd0f8e 0xfbc0f0866b07ba 0x1ebc3c68b690d56) (w 0x27440b183230cda 0x20745118baf104a 0x231401c83ad0cfe 0x1f0c2428487036a)) (q (w 0x2c006800f0906 0x2b6a0b1c019000a 0x12140b1852d0966 0x1ebc3c68baf090e) (w 0x2744007800d0016 0x19fc40e8a23104a 0xe41d68019118a 0x58e3368005036a))) (q (q (w 0x1f1a069c34f01a5 0x324406981e18716 0x231424d80990596 0x206401c83ad0032) (w 0x34e007800b001a 0x2a3430784490afd 0x19fc0b18c1084ab 0x15f20b1c005036a)) (q (w 0x20944e8866f077e 0xe41d681c50cfe 0x34c0b18005036a 0xd2406e82c084c3) (w 0x1f5413086dd07a2 0x2d1c648861105ba 0x19bc13c82850506 0x34c0e2825502c6)))) (q (q (q (w 0x2c3d7878d0056 0x20944e8800f001a 0x19fc40e89a71446 0xe41d68019118a) (w 0x2c40d8005036a 0x30b200cc00f001a 0x128440d402b97b2 0x2bc0a740d387de)) (q (w 0x34a057c5f10032 0x3405783230bea 0x34a057c00b001e 0x1a0440f8a630fca) (w 0x3c00680a51922 0xeb400281b50016 0x8a41fd40d38072 0x37615382a30266))) (q (q (w 0x140da80c30055 0x1aa4353833b0a1a 0x2bc340881d1446 0x53c06981550646) (w 0x2c00281b50032 0x2c0528c9103c2 0xe41d6800f001a 0x1f940528c908057)) (q (w 0x6d4342881f14c6 0xc8c2198017000a 0x26401588c51082 0x2c01d8019029e) (w 0xe41d6800d001e 0x362e989548017 0x3e43383970b15 0x2efa00bc45107d5))))))) (q (q (q (q (q (q (w 0xae147832b10fa 0x9140a381950dc5 0x1d14117865d00ca 0x1a6434d8437051e) (w 0x51c37140398656 0x2b4304403b80be 0xec3d980650b52 0x1a6c21b828f0022)) (q (w 0x7ca008c32b0d32 0x4401c800709fe 0x46367832b0d36 0x129c25584350699) (w 0x8bc28580748073 0xc54038805f00c6 0x129a01dc28f0656 0x12740d8405f886a))) (q (q (w 0x199c4b140718cba 0x2661b2800a80eb 0x1aaa052c4830fe1 0x294a057c6a70492) (w 0x2a061ca3b13fe 0xdea069c6230c42 0x12c20a3c85506a6 0x1f4005414f899e)) (q (w 0x25b203dc07b00fe 0x260203ec96b0156 0x124c03d407f8bea 0xd4c0054155892a) (w 0x6c62dc853e82c7 0x2a0dac51312b5 0x17d447d41e19616 0xd6400c42299202)))) (q (q (q (w 0xd0c354401986b6 0x84c3b342458c22 0x9864f5895e84ab 0x1a62063c0c700f5) (w 0x1c244d64263978e 0xbde3588cb88583 0xc8e1408c7917fd 0x27121a5c28f0629)) (q (w 0xd3613c8b5f16ba 0xd6636c839f1369 0xd962fe83930c91 0x9d61e5827514ed) (w 0x921b5c29d00f5 0x117410a4393966a 0xf2e35c85a1075b 0xf7636083db8d76))) (q (q (w 0xa46148829300f5 0xb02149c16f0429 0x15ec59141998332 0x1c49542c181c2) (w 0x98a1f3cc0d0a32 0x80434c42638672 0x18342c242018d36 0xfae1d686b88673)) (q (w 0xfbe33f8a6f152d 0xfee35d835b0015 0xc54056813b0055 0xae147832b0932) (w 0x1ba029c6c900a5 0x1a6421886cd06e6 0x25a2037c6cd0d2e 0xd0451f40ad8a46))))) (q (q (q (q (w 0x25041eb82fd12ce 0x20dc38982eb1262 0x2ea425e870f0ce6 0x161412d80548277) (w 0x19dc14f827510ce 0x19ec384833880ab 0x157c05c807a84b7 0x2e613a825b0cea)) (q (w 0x157433d83970671 0x259a05cc0b9002a 0x14cc0b8833b1402 0x17c430f80d31802) (w 0x1ec1d883c9016e 0x154574829d0672 0x2f4405c86770cf2 0x1563488c630202))) (q (q (w 0x20dc59f84ef1261 0x12f44b386af0a6e 0x187c0698c0106a6 0x2de5e8833b0be2) (w 0x293c2c6855f11b1 0x132c05b866907be 0x178421f805506f6 0x4fc2f6865d0562)) (q (w 0x1a4403784a50286 0x24aa02ac2df0d9a 0x15205bc94d04f6 0xe4433d405585aa) (w 0xfa413b84b5157e 0x19a42f8845b0a6e 0x51c19d800b08ee 0x10c09d837b0cb2)))) (q (q (q (w 0x131c5e88c0112ce 0x50c158843f0bd6 0x1a442f6865d094a 0x186c2f08ba90d9a) (w 0x1b342f6865d05aa 0x156037805505be 0xdea05cc82113b1 0x12940a1843f06b6)) (q (w 0x85431389e081a7 0x15405c80d30016 0x15617486cd00de 0x14bc19183b10609) (w 0x23c447d83410a9a 0x1ddc103830c8173 0x2e459187bd0f8a 0x10b46108967097a))) (q (q (w 0x2f4416a836d05d6 0x15432a82df1802 0x17842f682b10cba 0xdb418840b980de) (w 0x982069c277097a 0x2f4438689c91626 0xb5416f80d31752 0x4fc21f85d10172)) (q (w 0xac432e8055094a 0x9cc03785e10bda 0xdb435c40b980aa 0x1b3402a86550172) (w 0x9ec481405580de 0x15455d40b9920e 0x156366806f094a 0x24dc4a382c111f5)))))) (q (q (q (q (q (w 0x34e24185da80df 0x24ca080c48312e1 0x12845e8413b8906 0x164432b414386ee) (w 0x1a5457b414780aa 0x242c498854b0776 0x167c250894f12ba 0x51c1bb80550b3a)) (q (w 0xeec5ca8acc828f 0x96e13d8672840f 0x1b341a780370f7d 0xde0a380550b3e) (w 0x152c4a0827b0669 0x253c4ae895f123e 0xddc02a859d0b22 0x128401b82df0286))) (q (q (w 0x1561fb8844806f 0x50e47d83930809 0x1e720a3c4ff0f71 0x245a0a3c1470d9e) (w 0x25fc4958983133a 0x1c0f98a3084c3 0x51e16f814705d2 0x8ec28a848b01ed)) (q (w 0x1d3c38389b100a2 0x27a028c7910f32 0x6a4376409f82de 0x120c2a681f384f2) (w 0x1a6c28487b28477 0xa760018b9c84eb 0x1c7a14fc00712d9 0x29e405789d302b6)))) (q (q (q (w 0x20744e88a230afa 0x121c399867f104a 0x2b3415484bf0cda 0x25b40038983137a) (w 0x19fc40e8a85109a 0x3c446f88ab10e2 0x26e4175898112ea 0x120c02e42b192ae)) (q (w 0x31f202ec68312da 0x1c5438c87070e62 0x4d459c43058182 0x4d605780a1060a) (w 0xc1609781370a81 0x1e1c383873518f9 0x89c182831f0efe 0x2bc09a8ab1054e))) (q (q (w 0x249c07888df1156 0xb4c49c413588ea 0xc8e241805a861b 0x9e44bd800700b9) (w 0x26f4074813480bb 0x249c13c805d1306 0x269c511881f14ce 0x209c5c0881d150a)) (q (w 0xb7417589810d12 0x9e409a405d8f4a 0x26f444c82dd124e 0x299c02e86c51306) (w 0x2a144d38a23103e 0x1a244138b81103a 0xb9c18682eb1302 0x1ab202ec2eb0992))))) (q (q (q (q (w 0x17209ac3470eda 0x10dc34c405d902e 0xa7c4de430d8146 0x18ac07c429f8a1e) (w 0xa6c1b543358016 0x7460e883348673 0x243219ac51311ed 0x38447943538a26)) (q (w 0xf5c43984bb159a 0xdb617588fc86d7 0x25441b9c5fb155d 0xdde4b8896d12d2) (w 0x48a076c01301d9 0x26c03d40138026 0x48e14c807a8137 0x1ea14cc49100f5))) (q (q (w 0x46c03d411f823e 0x44e089807a8237 0x1ea08bc11700f5 0xa5c091407b8192) (w 0x48e24782988193 0x1c0214bc5530c0d 0x5ac0b442998502 0xc0e003830282d3)) (q (w 0xf721cbc007093d 0x152c1b243c9806e 0x81e2a5820686cb 0xd621eec48314b9) (w 0x27a42b585690346 0x31628f80c486b3 0xf7e22682410e0d 0x27721f4ca231779)))) (q (q (q (w 0xba4535440589fe 0x2cec36787a505aa 0x250428986a7106e 0x25344a289490bf6) (w 0x10840a389428843 0x21244964421806e 0x81c5c981c50be2 0x250c2a584830a1e)) (q (w 0x241c363893f000e 0x24b40e280f4840f 0x11044a382d50fca 0x252416f891b146e) (w 0x250417588f1040e 0xba44a289070842 0x81e2898a7281eb 0x251c49f85d30da9))) (q (q (w 0x30dc36784f50ee2 0x10864a080f50d9e 0x1fb43b5847b0545 0x241c4a384a30fca) (w 0x28c17484411236 0x13d4360869b0632 0x10844a6442f9282 0xdc4a44421885e)) (q (w 0xfcc08744218842 0x1c944d8870302ae 0xc7c3bf87870f06 0xa8c15380bf017a) (w 0x224c49684bd037a 0xb5448d885b118e 0x1dac0f681f104ca 0x1f8c3f687390de2))))))))) (q (q (q (q (q (q (q (q (w 0x241c01e8a370fca 0xba44a18947127e 0x51c3d28949186e 0x108407a80370d9e) (w 0xbac47882df1236 0x183c50e40f59282 0x7b613c815c821f 0xfce546860f0ac9)) (q (w 0x3d2210c52d0dad 0x2d04554442f81d2 0x10fe54e80248867 0x120c29280df0975) (w 0x113641888468893 0xce2228cbbb01e9 0x118c29f40138026 0x26222dc51109ee))) (q (q (w 0x118e2c782c90c66 0x13f42788077023d 0xe3c19384030bc6 0x149c5324077891a) (w 0x90437e43278c02 0x88632486510442 0x2a1c7c11d139d 0xfb427684f108aa)) (q (w 0xd5c043438f871e 0x11de268897888eb 0xbe223dc025125d 0x175c17cc50f0e52) (w 0x1f0454e880d0fb6 0x290417289010d1e 0x11c4600810103e6 0x25c447388791166)))) (q (q (q (w 0x245c2fc85f7028e 0x174c2cb895b0b32 0x25fc4c184770a9a 0x11d4172c2d5127a) (w 0x2cd44e344918be2 0x23b448c8493804a 0xe2434d44959242 0x1dac5c082a30632)) (q (w 0x6a43f287eb0fda 0x143436084bd092a 0x17c4043833b16ca 0xe262f8814700a6) (w 0x241424182790599 0xe24481890d11d6 0x21c19d81470a9a 0x9e40a142cd8be2))) (q (q (w 0xe26492896b126e 0x21c19d8147059a 0x166416f82cd8be2 0x126e17582e50922) (w 0x34497823b1239 0x255c4a889551212 0x24e41288024801b 0xdb44b6892704a3)) (q (w 0xb7c006849b093b 0xb94043833b028e 0x165c2cc84910be2 0x127e03a895e8937) (w 0x9461b6825112d9 0x2924259c2eb11f5 0x24dc2f880870676 0x12d617284910be6))))) (q (q (q (q (w 0x51c4b580250965 0x17cc3ba89370e26 0xb7c2358251096a 0xb94043833b028e) (w 0x12ce24d84910be2 0x9425ac2eb11f1 0x12d2260c14712d2 0x13043e287771492)) (q (w 0x21c19d82df08d6 0x124449a82e50be2 0x25aa172c49b0966 0x120c235c96d0bea) (w 0x942248c14705ca 0x443fe8a410676 0x144c49c82c11292 0x1a8c0a3846b0922))) (q (q (w 0xe2224dc2d505ca 0x1bc00887fd0676 0x148c16a82eb028e 0x51c235849b0bea) (w 0xdb2248c2e50922 0x1a8c17584910452 0x10b403742e585ca 0x30040a184830676)) (q (w 0xbac174814708d6 0x1a8c16f8a4104f2 0x1be2fa82d5126e 0x1ee2ae855f00f5) (w 0x29244a4833b0ff9 0x1ddc16f8a41164a 0x148c24184bb0f8a 0x11ac16a893901c2)))) (q (q (q (w 0x1a8c037836d028e 0x249c1ab825080df 0xb7c043833b000e 0x94603789830be2) (w 0x12f448783931469 0x14c16a82e9126a 0x25a4043833b05be 0x11dc2f888f9000e)) (q (w 0x127a1b6c06f04a2 0x1b04348836d098a 0x1bc128847705ca 0xb7c16a838886db) (w 0x17c4043833b000e 0xdb42f9806f08ee 0x9421b6c2eb04a2 0x9e413042cd859a))) (q (q (w 0xb3449e82618202 0xb54150806f028e 0x24641f383dc8713 0x11d407a8c751242) (w 0x17c4003805305be 0x11ae16f892a8727 0xe2603783890726 0x1c16f84750019)) (q (w 0xe4e03785f112b6 0xb3616f84750599 0x24021c4c3890725 0x1bc2f88389059a) (w 0x11645b242cd8726 0xba417582cc8713 0x2d9404f8086859b 0x174c0f9846a8727)))))) (q (q (q (q (q (w 0x24f417489170a9a 0x946128806f12fe 0xf1c2af82e903b9 0x5bc10a808504d6) (w 0xb341288b65010e 0x5be2f882e506da 0x5bc08080b10a69 0xb54166806f05ca)) (q (w 0x854102406f828e 0x24aa040c0850102 0xba416f893d04c2 0x24f2042c14705aa) (w 0x36c4c840b1804a 0x113432740df81be 0xe5c4d0850082df 0x300408084b6840b))) (q (q (w 0x22d401b80848203 0x144c4b6408592ce 0x986131820084a3 0x250a131c4ff0d3d) (w 0xb3648689210716 0xb96097813301fd 0xdb634b81730d35 0xf1e1b6883304e9)) (q (w 0x1bca226c4690a61 0xe8a235c551050e 0x19421e1c3c3187a 0xca223ac67f143e) (w 0xca61a88ab50806 0xafc1d181e5141d 0x1bfc14280d90f2a 0x245c48081a70046)))) (q (q (q (w 0x21e445982db05ba 0x19fc40e89a711ce 0x2402011c2cb127a 0xe0c1bf82dd0dbe) (w 0x24ac165893d0046 0x15ac2b4881d150a 0x261433f881f14c6 0x14f439740239306)) (q (w 0x1ba408041a781fe 0x207454281a68707 0x69e33f882714be 0x240426184530201) (w 0xdfc1c180bb034e 0x19fc40e8a850746 0x239c37f87950736 0x259c238895b10f2))) (q (q (w 0x1bfc23886f70082 0x8c0d481ab0442 0x209440688e710f2 0x207c53185690ad6) (w 0x8e4c289830cfe 0x24f414280d9057d 0x79449586dd0596 0x1d6c1338cbb0342)) (q (w 0x90416c83d100e6 0x151c23a810502a6 0xe7c20c8c4d09c6 0x22cc011804f083e) (w 0x209440688e710f2 0x209c5c0881d134e 0x207c531856b0ad2 0x8e4c189850cfe))))) (q (q (q (q (w 0x99c65d82dd1255 0x41448080730eb6 0x151c29f817902ea 0x209c5c088e71166) (w 0x192423a82410096 0x10633f8825101a 0xcc4165823f0169 0x1d5428d83de816b)) (q (w 0x2d449581a904ce 0x13e42a2897112ce 0x90402084f50262 0x239c45984750c92) (w 0x209c5c08825101a 0x19fc40f8a630ad6 0x49402589851306 0x1cbc04d829c8083))) (q (q (w 0x24ac4fa80970346 0x1ba422980b50986 0x14ec27c897112ce 0x2a1443c88b309ea) (w 0xe6c4c2867f103a 0x11c44ad8125009a 0x1c44480404b9306 0x114c22384c30a1a)) (q (w 0x311204bc97109fe 0xf0c1d181750826 0x3004322872f0a82 0x2a1441288e71166) (w 0x19fc4138b81103a 0x259c04b84d3009a 0xe6c33f88271702 0x1364c282a112b6)))) (q (q (q (w 0x259c60084ff0169 0xb7448081790a82 0x11a4025804d1256 0x8c092804108e2) (w 0x207c531856b0ad2 0x260c33f88271702 0x4744e54023930a 0x12e16b80b28083)) (q (w 0x32cc17282230df5 0x15bc2b583a11836 0x25e003889e809b 0x27a04dc5951785) (w 0x21d44c8409f84d6 0x285c34440b5915e 0x54e20583388203 0x8120bac1af072d))) (q (q (w 0x5e619c829b0816 0x2a0d3c1af0409 0x100c20488550082 0x1060bc8329034e) (w 0x171420188550629 0x15842b1811f0cee 0x140442a830282f3 0x47c0bc817508ae)) (q (w 0x10602085610ac6 0x233a0bac82f04cd 0xb7445b40cd819a 0x1a144138a5f01fe) (w 0x5e605d808b011a 0x297c07f80cd116d 0x155c0468685104e 0x33605d808b03c6))))))) (q (q (q (q (q (q (w 0x185c2c988cb0b1d 0x3fe2ad808b0122 0xf14420839d11cd 0x156c1478291118e) (w 0x269c07f85ab15f2 0x209440e87a91446 0x6e40ce80cd0d0a 0x22c2ab81ef18d6)) (q (w 0x33633e81e3011e 0x3fe19881790569 0x3340ce88c3051a 0x20943a5855718d6) (w 0x233a066c1e30d02 0x3340bcc8e3116a 0x238c502882a819b 0x1094218862c834f))) (q (q (w 0x185c2f085c70cc2 0x33606686d10ab6 0xcc434f84f5075d 0x2e0432885570ba2) (w 0x2094413880d0e96 0x78c04780910d02 0x3360bc80cd11be 0x5e63408a1518d5)) (q (w 0x193207ec0e101f9 0x23c04881af8ba6 0x19c23e864100de 0x1ac0248069008a) (w 0xb7c47141e5808e 0x2a9440540ff81fe 0x114033847d03ca 0x11c035804900d2)))) (q (q (q (w 0x237c06680ff117e 0x1d1c3f241e5806e 0x69a0f7c8df1056 0x3fe07f88bf03ca) (w 0xdc46f806f035d 0x24463587491016 0x114033847d011e 0x11c035804900d2)) (q (w 0x6be06680ff033a 0x238c07f819d02f1 0x23407e40ff835e 0x297c14688c30116) (w 0x238c07f8681104e 0x129a07ec2df116e 0xb7407e40ff874a 0x11f401b81ee81fb))) (q (q (w 0x1a40228067019a 0x22fc023806b0092 0x3f445f81a701fa 0x23c0458238819b) (w 0x11402480cd0566 0x19c034804700d6 0x3f62e88be48117 0x22fc0168b5f118e)) (q (w 0x152c5a388c3059e 0x202c59d87e703c6 0xdc46f85fb110e 0x11402480cd0566) (w 0x19c034804700d6 0x2d1c16a88c282f3 0x221c4058b3b0a96 0x334159803711be))))) (q (q (q (q (w 0x11c03580450092 0x1ba022c06700d2 0x239c02280370882 0x230a022c8cf02f2) (w 0x193c04585f115b2 0x1a04412880d0e96 0x238c04780910d8a 0x233a023c8e7008a)) (q (w 0x11e02388df0942 0x24428c8b4b0a89 0x1144718047011a 0x143c28c85fe808b) (w 0x1a0c4138b811862 0x12602582c8808f 0x3a025c11700c9 0xc94316400f8cea))) (q (q (w 0x11c17488e280cf 0xe4a022c0451176 0x25ba023c5850712 0x2592034c96d006e) (w 0xdc368806b8f4a 0x45420080648117 0x236109820d0236 0x326a047c28308f1)) (q (w 0xc401780330a96 0x12fa048c89f0906 0x22cc28c802f0066 0x1dc07a40cd800e) (w 0xcc2c482c31116 0x1c4598031005e 0x1dc16a888e80ef 0xbac4418a790676)))) (q (q (q (w 0x160445387f31156 0x2a744e88777106e 0x146406687c10f8a 0x1c45980310066) (w 0x29fa03bc5710c3a 0x1dc45780310066 0x25c45940778122 0x25e01b88aa8123)) (q (w 0x120c287841d0971 0xbc0198007113e 0x108a066c097079e 0xf3c01780330a32) (w 0x25e06688b3012e 0x12fc42c85190121 0x223a017c02f0066 0xbac16a88830b12))) (q (q (w 0x22cc28c80310066 0xc416f888a8063 0x1b2461b889a8063 0x228c04b88970062) (w 0x1e424c403180ee 0x268c0174033977e 0x52a017c031115e 0xc60be80c70226)) (q (w 0x2f6427389951285 0x74203bca2f0d4e 0x982048c59b0ab6 0x25e00383310d8a) (w 0x17ec0e283410d95 0x25dc48a89851276 0x152c01140cd9302 0x6dc4a5402392f2)))))) (q (q (q (q (q (w 0xcac63b82008227 0x5e6017828a8237 0x5f648c84bd1339 0x69e01780451591) (w 0x1bea0d7c045037d 0x1144da41b7808a 0x74602286fe837f 0x1ce017804500e5)) (q (w 0x79601780450dcd 0x7be022802f0e0d 0x816017804507a1 0x8e60178045131d) (w 0x1b72130c02f1361 0x11461c426b805e 0xbc36c4283805e 0xa2e01786e0850b))) (q (q (w 0x1c72001c02f0005 0xbc16c428d805e 0x11401787d68523 0xbc0228c928537) (w 0xace0178636853b 0xb0e022802f1901 0xb8a167c02f13d1 0xbc0ab42d7808a)) (q (w 0xbc022812a82af 0xbc02286868257 0xb8e0178cb285b3 0x42601780450211) (w 0xb96022802f130d 0xfa181c02f0871 0x11437e403f808a 0xe0e017840e8653)))) (q (q (q (w 0x1621c4c0450bc9 0xee202cc02f008a 0x24a1c9c045005e 0x372049c045005e) (w 0x1140c440dd808a 0xbc1554189805e 0x1141de42ab808a 0xbc0228a38872f)) (q (w 0x1140178358873b 0x114017805486b3 0xbc022805080ab 0xbc02282f880a3) (w 0x886022822085f3 0x37e017804501bd 0x136022802f0099 0x23a022c0450169))) (q (q (w 0x7bc0db402f805e 0x2d613081b6811f 0x8121cfc54b12e9 0x12341c743af84d6) (w 0x55c27c81d0871f 0x25ba1dcc4df09b6 0xef6568850f000e 0x37203fc07f12f9)) (q (w 0x181443640dd8bb2 0x1fa1e8c87910d2 0x20bc325407f80de 0x209440e880d1446) (w 0x38c13043df8bf6 0x32c0a540e383de 0x1a6428384308803 0xd8c04c440f9416))))) (q (q (q (q (w 0x48c0ec800e8133 0xd8e2ae8398801f 0xb1e10a82c70015 0x1972007c00f11a1) (w 0x48a11bc69f046e 0x27e4102407180e2 0x10663c982388733 0xa6614c8b4118a5)) (q (w 0x4a035c6c500d5 0x1c270830f02d2 0x168439386bc8027 0x245451e8b5e82d3) (w 0x24ec0b4818305ce 0x17bc11882350c2a 0x17cc2a985d1178e 0x10dc4be898112ee))) (q (q (w 0x1c4c01241698d8a 0x24ec48a8b470fee 0xb7416582db11fe 0x1c4b781691252) (w 0x26044bb85f30aa6 0x1dbc1c4416992fa 0xcec2328769077e 0x10ec1ab81131276)) (q (w 0x1c4b784830032 0x25f44bb83551302 0x1a6c34c806b02d2 0x1aea00cc8750d8a) (w 0x1520b4ca75087a 0x13642d8810b0bf2 0x1ffc26b80f7034e 0x24a412d870d0e56)))) (q (q (q (w 0x297449d410b90ea 0x174408582dd11fe 0x25bc24183bd09ea 0xeb435c8357000e) (w 0x252c08986c502d2 0xeb435c835706aa 0x17bc10d82310e4e 0x1a6421b898118d2)) (q (w 0x5a4035897d0d36 0x257200cc6c50032 0x292447b406b916a 0x20dc59f896f05d6) (w 0x24cc035896b0f9e 0x2143fe833b069e 0x1a4008873d1242 0x174c184406992de))) (q (q (w 0x42e1ab83da80d7 0x27c65a4169806e 0x1a74354409f8e16 0x1a633e80688307) (w 0x3d416f82e901d1 0x8e2184c069034f 0x2f1c10043db8c02 0x2924499441d8d32)) (q (w 0x23dc5cd82f105aa 0x269c3b589e505d6 0x1f943f187ed0ff2 0x3d44b6896b00de) (w 0xb7c49081a900d2 0x1a6174890d006e 0x1a420fc44112b9 0x1440c940698612)))))))) (q (q (q (q (q (q (w 0x160c3c78c4d0c96 0xc3cc40518be6 0xc2663988468007 0x26044b68bd91305) (w 0x25bc10389768847 0x17ec056420792b2 0x19fc18b881c815b 0x26144ad897112f2)) (q (w 0x256218bc441116a 0x109645a86b71546 0x2994301885f0521 0x20740988a2303d6) (w 0x146433f8b4d07de 0x22d4212897712a6 0x6b420241eb81e2 0x13fc065824b0082))) (q (q (w 0xe6c4b886e9091a 0x1ea45428b0d109a 0x25e433f8825103a 0xac40f5898512b6) (w 0x10622088b50942 0x8c2e8837504c5 0x22d422087a50942 0x2d7c1a941ad862e)) (q (w 0x1320f5c4d316d2 0x6a401e847503ce 0x7ac4a9890f08e2 0x2aac4138a5f14ce) (w 0x13633f881f14c6 0x88411187b50739 0xfbc621832902ee 0x144c51d84750c06)))) (q (q (q (w 0x20344a98471155e 0x2e0440e8a23104a 0x5de193867f104e 0x11b40f7865b036d) (w 0x2da43248529036a 0x78c0bb85fb07be 0x20944068327009a 0x19fc40f8a631556)) (q (w 0xcd45b488f882ef 0x31cc55741b589a6 0xb442e541eb923a 0x288c5ec85fb0a26) (w 0x2f62110c67f103a 0x882158c9530bf6 0x5de026817705de 0x35627a80d507c1))) (q (q (w 0xa9c13b86710c49 0x3541068237033a 0x8fc27a865d04de 0x49405f8adf0496) (w 0x6d4026837502ee 0x1d7c53380410882 0x2e0440e8a23103e 0x209440681eb104e)) (q (w 0x12843d281ad0cfe 0x23dc23882ac809b 0x25413184f512a2 0x2b7c4a140bf864a) (w 0xdd43d240d591ee 0x193c3aa817482ef 0x288c1a181ef044a 0x28a428f851d101a))))) (q (q (q (q (w 0xe2c5328825103a 0x250c23885fb0d06 0x25444b4896f1242 0x1b60368174836b) (w 0x19442fd847112a5 0x7bc3aa806d0c96 0xe2c42783450d6a 0x7bc1d081b680db)) (q (w 0x2ebc12283cd0e82 0x1b44ab8975068a 0x20944068a6704f6 0x298c555881d1446) (w 0x2512036c67f103e 0x5d649f894906e6 0x5d403681eb124d 0x1b633f8825101a))) (q (q (w 0x43c35483a10535 0x2cec511865b092e 0x2abc40588070fce 0x25dc4a585fb0a96) (w 0x21d44c089591252 0x1a7c09285d100da 0x128427f8177047e 0x21aa036c1ad116a)) (q (w 0x20e44068aaf0ba2 0x17ec53986a709ea 0x25644bb896f0a26 0x144c5a6410f9302) (w 0xdd434f84f502eb 0x6d4158804d0ba2 0x6b4250806d021e 0xa6a0bbc7a5116a)))) (q (q (q (w 0xabc621827b0e82 0x25244b68a3b175e 0x255c47e897504a2 0x288c5c0817710e2) (w 0x20744138a6314ce 0x1b4087867f103e 0x22d43d28041035a 0x2f6449041778942)) (q (w 0x1b4087817718e6 0x6b43d288b50942 0x31fc0a9838e80db 0x123427f823f0232) (w 0x255c43d8974821f 0x2542e88377009a 0x2074542810f0882 0xc9433f8825101a))) (q (q (w 0x13625081ad00da 0x2d5c1578611011d 0x25b42118c43018a 0x255c47e897504a2) (w 0x5d4158408f90e2 0x17ec062839282a7 0x25a447b8865017e 0x20344e8815312a2)) (q (w 0x86c0478693104a 0x2e0402684f50cba 0x19fc40e8a23104e 0x6b40368325021e) (w 0x22d422087a50082 0x21fc04a40418942 0x29cc41c84f5101a 0x25bc2fd85130d4e)))))) (q (q (q (q (q (w 0x1044c0895912ee 0x6b40368325021e 0xca020c8b50942 0x92c06782db06e2) (w 0xdc444840338f4a 0xcc04a865d009b 0x2602019c7a5051e 0x1b627a8077040e)) (q (w 0x245c49e81c5089d 0x26144ad89791202 0x23e056825080ef 0x295c34480cd1295) (w 0x402056cab3106e 0x245c03b84710ace 0x256c4c189010046 0x23c0364077930a))) (q (q (w 0xb7416d8077015a 0x1284131869f0596 0xcc1988441116a 0x133c255406d8082) (w 0x33c0a783a9091e 0x1a4c12585e705ba 0x22d43d2804100da 0xe8c07187908083)) (q (w 0x20941e6841309c6 0x1b633f88271702 0x1a203bc59701f1 0x14642878085000e) (w 0xa61298028811f 0x109a056c2910a89 0x20343ed82f90bbe 0x2c9205fc7c1153a)))) (q (q (q (w 0x70417040c58866 0x28417140cd8c06 0xfd40fd80b481c7 0x16bc2d8828707f2) (w 0x2b3a07cc7f90de6 0x4240bc410193ea 0x54e0cc88d8821f 0x1d6a0bac28b0e35)) (q (w 0x90428a826700e6 0x11bc27b84750a7e 0x13c22d8c4d0bba 0x5de13c805a80e7) (w 0x6e00d801f03e1 0x5e64868007122d 0x52409f81950075 0xcac14782010236))) (q (q (w 0x46e419882c8077 0x1420ccc3eb156d 0x1462c1829707f2 0x1e9449b806f00d5) (w 0xba4482892f0d9e 0xdc16f89191272 0x24620d6c93113de 0x22d416f89370fca)) (q (w 0x1f9c49882e9120a 0x51c4998539106e 0x6b401b89390d46 0x1cf40be8936835b) (w 0x241409d844105be 0xdc49c800705d2 0x5f60d6893d1262 0x16da04fc55b013d))))) (q (q (q (w 0x1bac36184bd0236 0x1de414480f88237 0x4ec08d87d281f3 0x1b41e1411b800e) (w 0x2e04573837f09c6 0x62c40f882714c6 0x1d74055844d0cfe 0x24dc42b85170de6)) (q (w 0x2a143228859079e 0x5f449d80071266 0x1b6003813b1272 0x46e2da89370236) (w 0x12ac1d380c700c9 0x312a063c123094e 0x20342548105176a 0x4ee40e8a85104a))) (q (q (w 0x62e0ce8c5b095d 0x24cc47b88811025 0x58e1a88162835b 0x12a0dac4a112b9) (w 0x23400583ff082a 0x3302025c211041a 0x1174005408d84f2 0x104c0cd80ee836f)) (w 0x289c2d7864b06ca 0x20343fd87e50ba6 0x298c32d882513a2 0xcdc681103e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1463706165060976644),(2,136903023509662),(3,2089179),(4,169328347734036),(5,13825851550),(6,594281949061111223888777642056),(7,70126220951341173143257271),(8,16711639221),(9,42374010723374528997023776586421584028),(11,72544109470549429364244616),(12,1148554260528988280),(13,162730942472197),(17,9372063014108871508076),(18,188022595706905),(19,7859231816389632680090),(20,100067035119783),(21,981887535252062372),(22,92367500042293),(23,1787965339641208836),(24,66498779265581697553653917),(25,129206911983797),(26,69826371084310),(27,2040049),(28,71636972352453842398707867),(29,77379886526978141896270005),(31,64473561576999749321982063056982835204),(32,129208053047496),(33,11275534473),(34,614054530138126393590352691218),(35,9408961004756541432034),(36,7010587004609316044955),(37,8670884048183659610267),(38,1157554309401297069),(40,275403362832066760837184323448684918588784994058256388),(41,140204444598459),(42,264946674236686412472698241028),(43,140203907702971),(44,3813849392709847104247277393914809455183364100),(45,66527634800690),(46,131955959210096),(47,8744747601617900683469),(50,13691617436),(51,16175161531),(52,16711893082),(53,4169459615446140887081),(54,1022615550326215647883086774326),(55,136905305702511),(56,121510330785973),(57,111234162457371459023642664),(58,1080992567657357415),(59,75264413961645524098859166),(60,11476992165),(61,1040456322788008085),(62,8855491117548277809188),(63,1080992561953177711),(64,140203236221103),(66,17047691390),(67,140204444598462),(68,1607818056279957540),(69,16175161464),(70,14094708658021262073903),(71,2039903),(72,1058472919515340958),(73,963220725159048131367422640153),(74,15839494331),(75,1148549862080020661),(76,140201558532279),(77,9445818464107210006697),(79,1153061708111872231),(80,188022796754963),(81,17114562741),(82,4058747620859897782322),(84,126033542186047456325828627),(85,66528037658660),(86,871538200365499015169833140248),(87,210015244501039),(88,12618716960786700001305),(89,10403119255),(90,22972025741072761161400324),(91,1144016572014116915),(92,837768498012119080),(95,56992942456892749233860999927057031172),(96,1243008891927830546),(97,69825095778326),(98,69822948237334),(99,66498890031621681704173730),(100,13020618931),(102,38387564016178551478149161),(104,116558635663509),(105,3948026620170555809817),(106,93095331728495683431735325),(110,762604011376243217675516674052),(111,23576488659887274802208772),(113,14353107174850725847044),(116,139650057699387),(117,15385007946422381330506),(118,107214598766743),(119,1486237360290619461),(122,16711630906),(123,12765570287405265018909),(124,567659611650740237131398539411679724404740),(126,16711639149),(127,8117540287063797604547),(128,71636234397104355530702997),(129,1396146124611698710),(130,1657386792527847503),(132,225328059175747842285173432324),(133,9445881515601370595511),(135,123875410563954304484631433385218742042628),(136,1080990368634232943),(137,1116994974384062515),(139,873801142919995547),(141,124830999768647478443163702),(143,986394983572717723),(144,1053941276435390516),(145,14295916706),(147,193522570068048),(149,57491017589530227767376192838092308498),(154,115463853326531619520397359),(156,10805797016),(157,13909390029261569146959),(158,9445818436616130519200),(161,70727768735085806865539122),(163,2040027),(164,995395035397914781),(167,74961518342876125981769876),(169,69823509818029108781973671),(170,14698569890),(171,1787979085415464964),(172,544994384287326263),(174,14094708658021262049311),(176,129660762420795607546544150),(177,13825990843),(179,188572821504050),(180,9445881520549172920503),(182,14966964375),(183,4685981961959366066224),(185,130307900022971),(186,1247533382947192836),(187,544994384287293493),(188,92367433187368),(189,1540300897052647497),(190,16711598134),(191,188021991727135),(193,572017632728301606),(195,459394102711345189),(196,6936836638121008343319250812944388),(197,107602515472476609176567916),(200,1720444884228071515),(201,178125917454405),(204,1153061705091571870),(205,299615645720231777807429746741),(207,7139687983347417645198686195736580),(210,196819964190787),(211,17047691450),(214,846844686665820396630779314214),(215,255039224581425708654999519236),(216,12987588808363748343900),(217,94569275629730),(218,16175022170),(219,131406606221470),(221,66526560837657),(223,1769956437951479812),(225,1612358492499599401),(229,572015983461122086),(230,194070111207446),(232,1783467236833591300),(234,1148518522038804630),(235,13909308956218650714153),(237,13624737989),(238,819750800968704162),(239,886422498857074025895694229602),(240,571996610686721521227194974366),(242,224855362748446),(243,1387137824704372755),(246,14094708658021262073887),(247,213860246470686),(249,3984938117768413618217),(250,8670987650768714547362),(251,3652793136153727483908),(256,1153041365602893980),(257,6369414459848786694579663816376346),(258,217708537167902),(260,136903896236219),(261,93701122785877303921459262),(263,1058459173606678686),(266,14966964382),(268,1067457577842262189),(276,9371999915327724838936),(277,1053937981793280162),(278,1914091971422289993),(282,1153051809486839968),(284,215509513912350),(285,3984978655112862277673),(287,129207381754012),(291,30830375736082308503060484),(293,15906726044),(294,76773947729005798654902398),(295,1080992568865448047),(298,1058449279075770522),(300,70729171052474814881349786),(301,1927594522087743541),(303,1040455773703495846),(304,1751936541212688388),(307,1369121227842879528),(308,1630365194897940554),(309,1787965338231652356),(310,3137899),(314,140753260683452),(318,8117481725972373012635),(321,225330175238654026754770034692),(322,1769950939722170372),(326,34155142983842989261160452),(328,2877899259225504448536),(329,14966964415),(331,13355929156956256428111),(332,4685981960307950936089),(333,314460346836157933512206548996),(334,1765480878152605755),(335,16107044959),(340,188022797180995),(341,38085258972482823352860702),(342,1585317651738239001),(343,1585318751988064281),(345,7464206541842137946257864849063940),(348,14093884491595489140783),(352,4685896378171135549465),(353,51176819464275359883667721556041285636),(354,911217564834519616688321085487),(355,140754602803358),(358,8043618184635377246298),(359,216060678782980),(363,31132459499919444575141892),(364,1042376645943762611114164502532),(368,4685968424769788723238),(369,213861655527428),(370,1765453939111059511),(379,77077839602568363649753247),(382,103371791337882714293026871),(383,136905372639433),(384,8671010170415783207082),(385,479136183723361989740284750751041939775492),(386,193520355221533),(388,115461271246279345634500660),(389,1080994218401947820),(390,1153061706098245813),(401,66527634874418),(403,572023680713580623),(404,22971398560786952654913540),(406,1585317651738501149),(411,8597223183125627551913),(412,13020651699),(418,210015244214303),(421,846779546430947482),(422,3984960624771434192937),(428,973128469260990032959909281796),(433,8523341629039725543619),(435,66527702114372),(437,103371643980144692064665682),(438,140753260740795),(439,195720317820963),(448,195720250826797),(449,213860581916676),(452,767553957074780194301354065924),(458,1630372891680661578),(459,1747458785141817348),(460,179775386009630),(462,2877975834164675854366),(463,131956831289443),(465,1459208065542299714),(469,1144016572014461054),(470,16040845470),(471,23576488659887275137712132),(474,1396149973036736534),(476,7017946483096730252800011519868932),(478,16643981407),(481,30830486434561701509111874),(483,140753260683451),(484,1148554809882493118),(485,77380661375806427918753982),(486,66527702081604),(488,1144042963648503813),(490,130307363242181),(491,103371643899063402742136914),(493,14462819373070820950046),(494,3615985226843783880729),(497,113811936993429),(498,66527634685988),(499,12080373812),(500,227057674412063),(502,846779546229661850),(503,544997683627630624),(505,14094924830806597451855),(509,1153061707239243950),(510,229254751805490),(512,66498779238544706291056793),(519,140754603049173),(521,1914091971288031279),(523,7342376160618397548606),(524,178675874381854),(525,8117540287063797620936),(526,9445813958307351265468),(527,140203504910426),(528,1720563082667376671),(533,1612347497383387183),(534,136901949874344),(535,1144051207033487528),(536,1671357),(543,231453305004057),(544,17114685653),(545,227057674633295),(546,572023680713711707),(548,188022595510297),(549,945889565199456730109268525122),(550,66528037658703),(552,1121498573877608575),(561,5172586445540940346929889848639638),(562,4169446102448839639090),(565,227054654545955),(569,1071985916682657955),(570,544997684567212080),(573,12618473766404473028633),(574,579387977797812130688010534940),(575,131955422757064),(585,409861654642573337),(586,65893172594571620269850674),(587,195720318345284),(590,75264487690050833115643966),(592,1974485),(593,837761893560393765),(594,16175177884),(596,188023938105423),(598,229254751469587),(606,102266796671027),(622,136903762018504),(624,918838790138970266),(625,193520355352645),(626,1144030866068389951),(633,405366852450582597),(661,13135541006139197554724),(663,481936842678648882),(665,17047478490),(666,14228111443),(667,38387453497865138430525490),(684,229255355588658),(698,14228611241),(699,55012323443469328975314997),(721,29621708116834919939194900),(722,126455917600820),(730,12214591542),(734,1720444884227645487),(737,1540282755110658079),(742,1860045475479511093),(749,3948026615222753484825),(756,614064203094353954394929061943),(782,136904634491092),(790,16175161532),(794,1071985919098577069),(796,140753260740789),(798,4169446095849823551529),(802,22951977030),(803,1144014369366384691),(809,71939794188730202729169068),(814,14832804012),(815,140754603065503),(817,14094370921041806483550),(818,71335294344902343740719266),(838,140754602025055),(848,206725233705086),(857,1860040527677186101),(858,210015244656719),(882,572019282264105001),(885,140203907522741),(887,140754602934459),(889,227055728476210),(898,130869835760325128897200163),(902,233103042428978),(903,231453774987314),(912,633902376736029476273035395222),(913,188022797328454),(915,1153044112771252383),(916,1585329197550215197),(917,3514715),(919,188022797148227),(923,139652272644191),(925,12618608890893283606610),(926,17114800315),(928,13135468945794836873261),(933,3481897),(934,17181671605),(936,3219755),(937,3416379),(943,3416411),(945,1677910021),(946,11437553313092523515929),(950,1396176911071592495),(952,17181794524),(955,3547447),(956,229254751731762),(958,3219787),(960,3219773),(962,1044962120431878255),(969,3219781),(976,1396161518982586406),(978,17181794517),(980,3481929),(981,14094393464880010543231),(984,1067481768373346498),(985,140753260478620),(986,544968543952085028),(987,13691756725),(988,16711909563),(989,8154316667875466035357),(999,1720444884228071486),(1007,572019280586596425),(1008,14094393464880949616712),(1010,1603343596931948585),(1011,3449189),(1012,210563725279268),(1015,122608030015637),(1016,4058747620859293802546),(1018,188025011920966),(1020,3383659),(1021,3416427),(1023,3481963),(1030,3481969),(1040,9445818460807802511536),(1041,12550856858),(1054,1720568580225597519),(1056,1148547113099509926),(1059,210015244632155),(1060,140203907727543),(1061,18791727109),(1063,1720444884227678255),(1064,104466155454634),(1068,22951976982),(1071,210015244001311),(1083,140203907596478),(1088,981884784526180375),(1090,140200283357354),(1092,129206912049330),(1096,1058450378587521197),(1100,1720444882952609847),(1102,195720318378052),(1104,140753663393973),(1108,15705210979),(1114,16712032469),(1126,544997684499882025),(1130,38387453497865138430500917),(1134,544968543817842708),(1136,544758000333977082968624504882),(1220,4464621031426389106729),(1222,66527030820914),(1225,13135036635968764207157),(1227,104466155479194),(1230,4169446090902021226537),(1232,8707921672961711890605),(1233,2809977),(1234,195724143591522),(1235,3383607),(1236,66527030894642),(1248,129208120131762),(1251,1396149973036711961),(1254,140753663516892),(1256,3481959),(1265,76775645036653103243755572),(1266,1630365194897940522),(1271,136904701550793),(1272,17114693813),(1274,878300893853974677),(1276,3252551),(1278,4685954936513512489010),(1281,13209409044480025837647),(1283,684613117615161349),(1286,9372026982006338297924),(1289,13135225826743652696132),(1293,8121016325),(1295,3088753),(1297,3383679),(1298,572023679438250039),(1299,66528037658692),(1301,9150666053125849776186),(1302,100063678734341),(1303,3137657),(1304,1144030866068373672),(1307,837768498012176421),(1309,210015244476478),(1312,9372026982009962094644),(1313,1153061708514517182),(1314,9372062984418702459000),(1315,4685981960860928294960),(1318,69827109306430),(1321,188025011920918),(1324,8117540287063797637321),(1326,3615985221895981555737),(1327,3514649),(1329,3416421),(1330,69827109437534),(1331,3416373),(1334,136905372786904),(1338,1153061707843354831),(1340,25636626494),(1344,196819964190790),(1346,3383639),(1351,1387138925356941332),(1352,23892639749),(1353,71939794188723605458084010),(1354,190221686366234),(1355,1585329197550215200),(1358,3449175),(1360,127007687352483),(1364,210015244214327),(1365,23891640325),(1367,1657386792662171721),(1369,115461271246282647860666462),(1373,17181671581),(1377,17114652847),(1381,115461271264297046370148446),(1383,130305551278274),(1385,8633913994994082898026),(1386,8855274923878597517424),(1387,8781690634857973596329),(1391,1387141124380139545),(1395,195720653922372),(1398,74962034712087604405026876),(1400,14094393464882962882654),(1401,1058450378654703779),(1404,99517749035156),(1405,14765490285),(1406,229254751608882),(1407,210015244656747),(1410,1603340847549096009),(1415,140203907711164),(1417,116560313516069),(1419,195720318378020),(1420,66527702040612),(1421,13135135721761327120452),(1422,1720444884228071518),(1423,1153057858343862378),(1425,1540282755110592537),(1433,196819964190758),(1437,3449191),(1439,3449143),(1442,1585329197550370889),(1446,544997683627786313),(1448,572019282264440905),(1449,8781695141208057520291),(1450,115461123694870047895838814),(1455,1603340847884443689),(1460,572023680713678942),(1462,1724940787072729168),(1463,128657827389637),(1464,4685981958111276785714),(1472,3514721),(1473,17114579127),(1474,124258908332215),(1475,572008833682432022),(1485,1387141674538803236),(1487,441404446032314418),(1489,128656686538949),(1490,3984960623671788322857),(1492,15705358435),(1493,17181671611),(1499,1387141674135920659),(1502,210015244181535),(1503,104466155479210),(1507,131957302050973),(1508,1040435979809480854),(1512,14631469139),(1513,13135468926553383272468),(1516,69827109437531),(1517,1720444883825385566),(1518,11363464594523140005933),(1520,1387137825644093485),(1522,16712040635),(1523,229253677752355),(1525,1071984270166999111),(1527,128657088454765),(1528,17181802683),(1532,1540282754305286169),(1534,486442641329258546),(1536,17047437407),(1538,14631469151),(1541,544964695325745172),(1543,229255087276082),(1546,15436775523),(1547,1878127502678442034),(1556,140203773296739),(1563,1153058409308397769),(1567,1387141124380270633),(1569,1585318751988457545),(1571,1878059874593038386),(1573,544997684701659216),(1580,1603340845535633449),(1588,136355146301539),(1594,128654940856372),(1607,180325209153544),(1621,98966449619093),(1626,1153061708111863998),(1629,544994935116832809),(1636,1261038134381191188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2170241 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c2c7825f066d 0x19d4091848f039e 0x48c07f80c683d7 0x3fe3f2896a818f) (w 0xb0a0fdc6c31485 0x175434c8319176e 0x35461f82b30ba2 0xb44169890d11ee)) (q (w 0x1ae42f8814d10ca 0x9ec40f855914ce 0x20340b588231286 0xb2c4908683104a) (w 0x25bc36283570332 0x290c4b5896d00d2 0x2e0c1ab86c5196a 0x25bc0ac894281ab))) (q (q (w 0x2f22103c96b00d2 0xcc4316422181ae 0x2eac250803a844b 0xa14172403b8da2) (w 0x26343758bd0846f 0x250c554828112e2 0x288c2a685ad0076 0x1a44b7867f103a)) (q (w 0x121c11b82bc8077 0x81c0d08281090a 0xb6c015890d1286 0x197416e822f1102) (w 0x28c36280970d32 0x2bfc226819d12e2 0x24cc01d896d00fa 0x269c51185ad10ca)))) (q (q (q (w 0x1a44b7867f103a 0x25aa015c2cb0662 0x257201dc02b083e 0x288c55489430066) (w 0x25bc499867f103a 0x25c4015896b00d2 0x6ca015c2cb0076 0xc8414782b505b6)) (q (w 0x9ec5e8898c8077 0x25bc01589211286 0x66a0cec54b00d2 0x2484250896d0be6) (w 0x152c034896f0056 0x30045b4419b833a 0x6764b8806912de 0x25ac22084a112da))) (q (q (w 0x26344b7419b8336 0x152c0cd8bd100d2 0xac490894304f6 0x142411780128337) (w 0x2eac34c865d0a0e 0xc9422086c506aa 0x15c40ce80138942 0x25740cd84a112da)) (q (w 0x1ae417b83ac8337 0xc9436283550dde 0xd541e586ee833b 0x1c9c32a8bf08343) (w 0xd5443b86b9075a 0xfea0d9c6d1064a 0x81e3628ac314ea 0x66c4b4850d1802))))) (q (q (q (q (w 0xc1409682a4845f 0xe5c0d5852a846f 0x7bc3c98237051a 0x150423784690472) (w 0x299c5318b4d024e 0x209c5c083e9103e 0x207451189a7026a 0x1f42093c2790d06)) (q (w 0x13ec153856b01c6 0x2c8a071c04f0356 0x8e41488359090e 0xa342a28c4b0c02) (w 0x8fc2e8812501c6 0x25ac09384f50d3e 0xc94432896d163a 0x299c5318a251286))) (q (q (w 0x2e041f48a85103e 0x25c44d38135104e 0x2074511822f040e 0x9e40cd89690d06) (w 0xac490806912de 0xb32071c933036a 0x8e2093c02b05a2 0x10ec16780af0842)) (q (w 0x32ec00580a10cda 0x174412581151816 0x8444118a8510ca 0xd3c14a8325061e) (w 0x24345118b1d12d6 0x1a0c40e812705a2 0x81c4b8802b1242 0x66c4b480e3045e)))) (q (q (q (w 0x1a44b781b512da 0xc3c579804b16aa 0xc941a782951046 0x2c744b5855b024e) (w 0x25c411781b512da 0x207451180e3040e 0x25bc0cd89690d06 0x110c1ce411580d2)) (q (w 0x9ec53c80af0842 0x288c54281150ce2 0xac4908683103a 0x25c4117806912de) (w 0xadc0cd8969040e 0xb9c48640e381c6 0x20744d383b51102 0x24cc034896f0d06))) (q (q (w 0x14cc06a802b1242 0x4560cd896901c6 0x290c65a80ff12d9 0x1a0c40f8a630d8a) (w 0x66c4b480e30a66 0x1a44b7802b1242 0x2bf414240ff822a 0x10ec12f82390a92)) (q (w 0x6f407f835b042a 0x3940dc81150382 0x21941da82bb01ce 0x20744d3881f04f2) (w 0x14cc06a89330d06 0x24840cd896901c6 0x3fe034896f0056 0x25bc01588cd1241)))))) (q (q (q (q (q (w 0x25ac521896d00d2 0x25a407f833b196a 0x38c29986c50336 0x61c17381ac8057) (w 0x24340cd896901aa 0xac03e85d30c96 0x32d44b685f112d6 0x3fc19d8a430d72)) (q (w 0x207440689a7150a 0x14cc3628683104a 0x66c4b4806912de 0x2082015c0e3045e) (w 0x1972034c2730b2a 0x1a7c03eca93041a 0xf1c349807c81ab 0x1a7c18c88e080fb))) (q (q (w 0xb5c13f84ac81c7 0xa8c099839681ff 0x4560d48cbb1816 0x2d2063c65d018d) (w 0x261205ac3f907ea 0x3d44a54127810a 0xac28981b0826b 0x45c18a4187810a)) (q (w 0x8020cdc5610b7e 0x18a402341ad8f76 0xa544e040478ab6 0x6d622f800a8363) (w 0x120e0c66315e1 0x12ea002c36106be 0x17a0b3c48302ce 0x4fc3dc405f886e)))) (q (q (q (w 0x2f940b9824b04aa 0x66e33b819a8403 0xc1c0b184070b9d 0x5cc0cd8339085a) (w 0x92c45a85750402 0x163178004842b 0x20dc50382d912bd 0x10ec29b86af0b4a)) (q (w 0x5f433e863f05d6 0x17c4008803705aa 0x8246008bd1010a 0x8bc3158162845f) (w 0x1412e833b04ee 0x4fc0b985bb0626 0x85412586cf06da 0x105c22f4005916a))) (q (q (w 0x14fc03b846112be 0x1aac41d8b81030e 0x14cc19d849d0106 0xb540b180851802) (w 0x16ec2e080530412 0x140d683ed062a 0x66c27a813f0412 0x4410081730496)) (q (w 0x22d4367836d006e 0xdc4b1400597ca 0x258448f8279133a 0x2f442ba890b000a) (w 0x4416a817d0412 0x1de01288ec80a7 0x244a041c02511d5 0x5ce493897b0476))))) (q (q (q (q (w 0x27bc015800d155e 0x30043538839101a 0x14c16a817d010a 0x51c037801105d2) (w 0x3f401b873d000a 0x1436481a080a7 0x65411540fd80a6 0x20dc21f88ec830f)) (q (w 0x44015884705d6 0x5f407e8085028e 0xdc002806f05aa 0x120c5d485368023) (w 0xac0428c010676 0x51c39e842d00de 0x9e40298005006e 0xba416a817d0022))) (q (q (w 0x460de83ae800b 0x136a029c005085d 0xaa07ec3b909ee 0x42407e4195800e) (w 0xeec60a8b9e8213 0x6b61e481268343 0x3d400380c50109 0xb7c0064085800a)) (q (w 0x7144a98cb5006e 0x1b244e382bf0676 0xb043e281270eee 0x214015848310b2) (w 0x19f448488f301c2 0x1407a8281011e 0x23aa006c17d05d2 0x12540a184930c7a)))) (q (q (q (w 0x1407a8281093a 0x6b2042c02b02fa 0x30dc042833b0682 0x51c45a86cf05be) (w 0x19f4174800d05fe 0xbac0be800501ea 0x305452e400d85aa 0x2f4400280f511ea)) (q (w 0x140d340858c3a 0x11e0238084834f 0x21c47a8c2914b9 0xdc023841d06d2) (w 0x1407a86c9000e 0xbac04786a30a6a 0xbac0478084808f 0x340d380470b2e))) (q (q (w 0x11c16a817c808f 0x2352006c00d129e 0x1407a8ba90906 0x278c037802b0a26) (w 0xf3c3518037116a 0xf7447c4047801a 0xac00280f5011e 0x5a40be8ba905d6)) (q (w 0x11c09386c9116a 0x2ea425e80a50cfa 0xdc45a816900de 0x19f402381270d92) (w 0x11e015800d000a 0x345e88c050341 0x1407a827b12be 0x11e0a38047123e))))))) (q (q (q (q (q (q (w 0x249447683e701a5 0x5f4015800501ea 0x2fc3d48c8e810b 0xcf4012803d0f82) (w 0x1ac503814311f6 0x5f425e8471010a 0xbac16a802b00de 0x3d433e8147116a)) (q (w 0x5f2035c00d000a 0xb5448888eb0bb6 0x1407a88b505d6 0x11440bc406f8906) (w 0x1ac002808f00de 0xb540b9817c80d7 0x1b2445a840f0ba2 0x2b5409380070056))) (q (q (w 0xdc002867d00d6 0x1374536403785d2 0x11c01b800d079e 0x242c4ce8960801b) (w 0x97c163406b923e 0x18a465a865f02a6 0x1b2400380370ab6 0x11c10382d505d2)) (q (w 0xdc5e8896300d6 0x12f41748007001a 0x14a002c00505aa 0x1616f800505d2) (w 0x29c1fc83f5021d 0x360f28804800f 0x16c44888cbb1249 0x2ea4340881f0ff6)))) (q (q (q (w 0x207c25e8c0e806f 0x24ec2f4894a808f 0x154402c4053800a 0x10a432940598a9e) (w 0x2c3c19984310d72 0x15c36185e1139a 0xce418840578c32 0x1be00285a680d7)) (q (w 0x25da042c0050b55 0x1447f4087800a 0x2960028928811f 0x133a053c00512c9) (w 0x144ac40d3800a 0x43e002898081eb 0xbb20a3c0051275 0x144be4153800a))) (q (q (w 0x5e600284cc82d3 0x24520bec00510e9 0x1458f41a1800a 0x6b60028a44834f) (w 0x1a820e2c0051455 0x1457641e5800a 0x8260028c688403 0x112011c0050045)) (q (w 0x140894045800a 0x53e002814e8227 0xef200cc0050031 0x9b44f24005800a) (w 0x43c043816917b6 0x13ac0154215849e 0x8be50d817c8457 0x12a11bca2d02f9))))) (q (q (q (q (w 0x156c180404b8426 0x8ee198830c8427 0xf0a06fc76301bd 0x264390424586fe) (w 0x6661ab81988133 0x332128caab06b1 0x6c01f40cd868e 0xfe33780588037)) (q (w 0xaa02cc48d0055 0x100c015415582aa 0x976205802a84a7 0xaa131c4090055) (w 0x13fc015426d8a06 0x47608e802a84df 0xaa08cc1190055 0x1414015427389d2))) (q (q (w 0x47e08f802a850f 0xaa145c4ed0055 0x134c299402b89e2 0xac6269840c851b) (w 0x8ea159c4d30a15 0x1b14207423b8d8a 0xfe336803e8577 0xff215ec27b0b45)) (q (w 0x207c0ca82c198ea 0x1bcc08681f68587 0x136426b8b4d0e46 0x1e9427a853507ce) (w 0x214c35182c30ee2 0x2a1440f875f014a 0x12f40ca86c5103a 0x247a086c3551236)))) (q (q (q (w 0x65416086c50f4a 0x35c04c41f7903e 0x4c41028161029a 0x3e417a81fd04d6) (w 0x221426c891b0512 0x87c1fb83f9000e 0x9a42b581f9031e 0x214c0ca85d30b62)) (q (w 0x1d7c5318827103a 0x19bc13b881f0ff6 0x17c428682b70ce2 0x1b141ab86b908ba) (w 0x77c49140079706 0x1c4928cb502da 0x2e0c35c85f108ba 0x1b1441289d106ae))) (q (q (w 0x6da003c66f04ee 0x1ae435d825702d6 0x12f442883250622 0x1b1413b8007021a) (w 0x1e052867f03ee 0x1c49384a1123d 0x179c22a82b0800f 0x7742e485cf002a)) (q (w 0x2fbc4b140298052 0x5a42e9810e8133 0x43625080a681f3 0x130c52c40f981f2) (w 0x2e8c1f1828a8263 0x1fbc015416196de 0x71c382418f8456 0x6de2a681ff0346)))))) (q (q (q (q (q (w 0x1a6434b826d0861 0xd2c1f6818683bb 0x77e1368064830f 0x77a0fbc3f10455) (w 0x7e45df41df850e 0x64c121841883fb 0x15a41ca89e5020a 0x2c740af854d0ba6)) (q (w 0x298c1e785f50d52 0x2094406881f0ff6 0x1942082c81d1446 0x332407d853d03d2) (w 0x38413784af0176 0x209440687370a1e 0x2fe207dc82714be 0x24f407d84e3048a))) (q (q (w 0xe6c16e82cb1202 0x284c2e980ab089a 0x298c1e781051256 0x2e0440e8a85103e) (w 0xe6207dc5ad104e 0x2bc210844b0952 0xaa082c483108e 0x104c02841e98232)) (q (w 0x1d7c3fd880d00a3 0x207c41281a30356 0x7fe33f80ab079a 0xa2a10fc2530455) (w 0x98c2e342438232 0x19fc50f8aae84af 0x2b60bf80ac8513 0x73600281cd0a89)))) (q (q (q (w 0x92c07281250522 0x5f43368209059e 0x20e2158c0f10472 0x174430185bd045a) (w 0x18045b686b4845b 0x39402242c188ce 0x83c109404581ce 0x94c032420f8016)) (q (w 0x18ac12b42138b8e 0xf6c35342578ab6 0xf6a161c5bd177a 0x9cc27042c78c06) (w 0x83610689a102c6 0xac115816b041d 0x83e12b82530cca 0x15aa129c55f16a5))) (q (q (w 0x7240c142738356 0x9a0c1c3470c22 0x7a422a825d02c6 0x16411f85e70232) (w 0xd8a013c26f0d3e 0x2a1421041c9874a 0x182c124839d1446 0xa92166ca4d103a)) (q (w 0x7440d1826b013a 0xecc1c0856b01ee 0x59c3f187610e56 0x9ec359825b0a5e) (w 0x6418c8325026a 0x43c0be8b51024e 0x27624185ad01f2 0x2942d684110412))))) (q (q (q (q (w 0x51a0b3c4a1000a 0x1f9413c81a105a2 0x2bfc41b87e70e1e 0x4d212dc10f024e) (w 0x6418c8325057a 0x12c410480bb04b6 0x4c41d384c30902 0x141c052816701ea)) (q (w 0x8fa05dc5ad0942 0x2ec0b481a706ea 0x2ee16e850700c2 0x92c2ad8325041d) (w 0x1860318061047e 0x1840b4800516a1 0x164093813101ea 0x43c28380bb032a))) (q (q (w 0x145411c40638942 0x4b40a8847c8177 0x288c5c08a790a86 0x207441386030c86) (w 0x1774340832714ca 0x4b6289897b01f2 0x4b40d48a8f0739 0x2bc321854302a2)) (q (w 0x288c5c08a6514f2 0x209c289821b14ce 0x1974193881f103a 0x25434084f504de) (w 0x17440168ad31222 0x4c607c897b0542 0x150c161812f037d 0x209c3218a231702)))) (q (q (q (w 0x1a0446e8a65103a 0x144c10d82790bba 0x13d4137865d126e 0x21b42e8809505a2) (w 0x4be09880f912f6 0xd1442786b503dd 0x207418e8a23072e 0x59e13d868111ba)) (q (w 0xa6c3a881290405 0x9ec0b3829d0346 0xc644a38b9b0d6a 0x21b42e8869f012a) (w 0x1d4c53385dd0bbe 0x20745118a79103e 0x4a607c897b0d02 0x4b40978167128d))) (q (q (w 0x177c09484f504de 0x128407c897b10da 0x4b60af85c28253 0x120402d82d10c8d) (w 0x260c2e98cbb122e 0x4be2a681270942 0x57e1ea807b095d 0x53c2558391159d)) (q (w 0x80e5a8812682cf 0x129a0b3c0d302cd 0x58602c818f02c2 0x203448780511225) (w 0x83e01288f080a3 0x256c1db85210e45 0x1a2440e8a85064e 0x153413c89a884b7)))))))) (q (q (q (q (q (q (q (w 0x4065e3810084d7 0xa6e02c841b0455 0x24ac4928191124d 0x4be097897e857b) (w 0x294c19d82210381 0xaf40978a3b0a46 0x24aa0e0c0590246 0x8440da42218612)) (q (w 0x51413a41b58b76 0x37a0a2c1010496 0x63a15ec2a917ce 0x464188418f83b6) (w 0x41c2812a85ab 0xf445f380fe8003 0x422585710ae6 0x4b4221820513f2))) (q (q (w 0x288c3af84830fea 0x612486a5150a 0x1a9c19d85f101a9 0x9740e440ff8d56) (w 0x4b64e080c90257 0xab2102c5dd1609 0x2142c242ad89f2 0x73e4208629039e)) (q (w 0xbf20ecc1d908c5 0x2a1408d827900b6 0x25242e6897a8237 0x35c0ea81d885af) (w 0x65432288590762 0x5600a80c90abe 0x24b2064cba91319 0x25144a389071312)))) (q (q (q (w 0x36006861281af 0x84a0eac11904a9 0xb449141d98496 0xf9c532402d928a) (w 0xcac34c42139482 0x6460c8892484ab 0x298c57380ef0729 0x1edc3d940ef8ff6)) (q (w 0xb6631c828704da 0x214a11bc23710a5 0x8400e801f17a6 0x7e0888bd8803b) (w 0x18d40ec832f05a9 0x446136821e8043 0x61a075c3f101d5 0x9542528149027e))) (q (q (w 0x4fe450832b051e 0xaaa05dc5110175 0x5412c41878eda 0xd740e980810092) (w 0x2ac13b89411626 0x25842a6805b0d66 0x7fa00aca85000e 0x258c43089610132)) (q (w 0x20605b83228093 0x207451185231595 0x86418540b78cfe 0x1f3c286833b0456) (w 0x16c4b041d3963a 0x7fe0728a5283b3 0x7da0bbc1771255 0x7de58e83950a1a))))) (q (q (q (q (w 0x298c3f282d1122d 0x15d44c94219903e 0x303a10fc961123e 0x24e4493897504f2) (w 0x32ac4fa806a84ab 0x2f1c44e839b029e 0x1ae19280950ba2 0x8e41578c43037d)) (q (w 0x13d4137883d0a26 0xcec1a0894900d6 0x7b41c0808d14f2 0x25ec49388fd12ae) (w 0x207c53182371272 0x2e0440e89a71446 0x12aa035c683104e 0x40604a84a70202))) (q (q (w 0x2f6451d86a51689 0x5820a7c4f504de 0x34c2558101016e 0x209c5c087e1029e) (w 0x1ac341881d1446 0x2bc06f8228816f 0x5ec5ec81850552 0x16409187370976)) (q (w 0x2a143f080b70902 0x1a0c035881d1446 0x9c14d406b85b6 0x6d205bc32504de) (w 0x11fc1c680ed02e2 0x2b3c18981db0282 0x129c255823f00be 0x1f406a81230072)))) (q (q (q (w 0x17c419d84730c6a 0x2dc4238a3b051a 0x34c020855b064a 0xa7c51289488073) (w 0x63c255405f9272 0x83a05bc059094e 0xaf442c40ed944a 0x2464477892f0906)) (q (w 0x96c12486a501da 0x2da076c8471476 0xe402f80ed04de 0x2a14511881f01a6) (w 0x15a2076c683103a 0x2aa44a44101859e 0xb6c07641419272 0xf1456b406b80d6))) (q (q (w 0x72408b40ed8672 0x3b442883110096 0x1f411f819b0246 0x3b619280d508e6) (w 0xc0a0a7c48307ad 0xfcc3a088fd09c6 0x9dc2fd854b092e 0x3b4110867b029e)) (q (w 0x8fc2e881250336 0x11cc03e80d50246 0x17c4124833b0d4a 0x1ac1e788471476) (w 0x299c5318237064a 0x288c41289d1103e 0x209c5c0881d150a 0x90c11f414f8d06)))))) (q (q (q (q (q (w 0x53c1378059004e 0x41094027864a 0xbbc1e788471476 0x1a0c40e8a23103e) (w 0xe944fa84ae8003 0xe1c2438284829f 0x2c8c53282c706de 0x384081851917f2)) (q (w 0x24dc47d827902ba 0x288c40f8a6303a6 0x1a0c40e8a85134e 0x166c3c241618ba2) (w 0x2bc435381b90762 0xa7c070810317f2 0x288c0b0893911fa 0x1a0c40e8a85134e))) (q (q (w 0x2f1c109814f0672 0x41378059012a 0xb6c0358237004e 0x4142a7898c8003) (w 0x28ec2fd86a50906 0x20745428a23108e 0x207451181410d06 0x1ac1e784bd0d06)) (q (w 0x4aa013c2db0002 0xc4048412b80b2 0x8fc095859b04a6 0x1a9c03085f10862) (w 0x207451180591566 0x1ac28c826f0d06 0x1eaa013c0270002 0x60008027145e)))) (q (q (q (w 0x2142013c4e51475 0x98c2e0833902c6 0x1a7c11f81e904ba 0x7540aa4031864a) (w 0xc61928031047e 0x19fc40e8a23004d 0x1ae0008574804f 0x403584e51499)) (q (w 0x138c29540018a32 0x1dc035c1a918b2 0x1de16180830f26 0x1dc47784490739) (w 0x3fc2e88039079e 0xbbc19386ab015e 0x288c40f8a63064a 0x209c5c0881d150a))) (q (q (w 0xe601980010d02 0x23f203bc26f0061 0x1dc01c8939004a 0x96340881d150a) (w 0x7bc01cc2cf0229 0xd2413c81e70107 0x242c47a8b130586 0x207c5338931123e)) (q (w 0x1aac4138a5f1096 0x19fc40e8a23015e 0x34401d4091864e 0xee14789971122) (w 0xcec01d809112c5 0x207451186630d56 0xee00080250cfe 0x57435a80830585))))) (q (q (q (q (w 0x23d4589827903ce 0x207c533891f1216 0x209c52f884b134e 0x19fc40e8a230572) (w 0x20e01280011262 0xa1c136804d00c9 0xc614782d90062 0xec018808312c5)) (q (w 0x54a012c519004a 0xa2427940318002 0x289c2e986b50a26 0x244458e85f5072a) (w 0x2074511881f0ff6 0x6f4142403b8d02 0x121c3d082c3009b 0x23ec17e8bf9090a))) (q (q (w 0x269c5118b1d10da 0x8aa041c81d150a 0x144c39b826f04fa 0x2be406780830a1a) (w 0xcec4cb8bbf00f2 0xa3c012803b14f2 0x1a0440e8a230062 0x7f44f240798002)) (q (w 0x20e3e785f50676 0x1fec511807912c2 0x94340881f103a 0x1fec04140798062) (w 0x24dc340881f145e 0xc6018802500f2 0x1e8424284870021 0x29945fc8b230c16)))) (q (q (q (w 0x21c453c8347053e 0x288c5de8a85134e 0x23f4489867f103a 0x94018893912f6) (w 0xe411c40118002 0x79c35a85bd03de 0x299c51189a70eca 0x24b448388f10946)) (q (w 0x207c40e885b1236 0x9634084bd01d2 0x1e8424284870099 0x23c428c8bf91646) (w 0xd0411c885b120e 0x16f453c86b5177a 0x2a144d38a230022 0xc60008681103a))) (q (q (w 0x36c06f872f0201 0x120c42c839708d6 0x2a201cca85055e 0x19b433780a101b6) (w 0x52c2b48101020e 0x33c25783790736 0x16434f823f0ba2 0x9d42da803904de)) (q (w 0x207c53180250662 0x215c4138b81150a 0x213c11c81ef11de 0x4449686b5068a) (w 0x4340881d1446 0x17c01889310062 0x1df414e40018022 0x24dc49687cf01de))))))) (q (q (q (q (q (q (w 0x2b2c35a85130062 0x1a0440f881d1446 0x4402f80110002 0x4603b85748003) (w 0x2162012c2e70001 0x28ec057839d02b6 0xf4c00d40318a26 0x13c0f8865118b2)) (q (w 0x1dfc18f8223072e 0x302c0f787b50266 0x298c13c81ed0352 0x20943a5880d103e) (w 0x207451185bd134e 0x2a5c082401b8d02 0x100408b829106fa 0x1f412581250302))) (q (q (w 0x198c19280f101fe 0xe651d833b0a26 0x136485801b123d 0x2ef42f885fb0072) (w 0x3c41938bd90b7a 0x20745428a2305de 0x298c00e88271702 0xe6340881f14ce)) (q (w 0x299c531801d0099 0x192026c681103e 0x25412b826d041a 0x13203cc24b0ab6) (w 0x1a0440e8a230d6a 0xbbc078803900ee 0xc201cc001004a 0x20745428a23064e)))) (q (q (q (w 0x1dc49840318d02 0x416e80390062 0x6c49b403185de 0xe60c883270fca) (w 0x24dc49286b50035 0xe4137805903ee 0x288c3fd82ef0076 0x298c533801d103a)) (q (w 0x298c10f8681103e 0x9416e8681103e 0x96018800101e2 0x110c2b8808d0019) (w 0x95451189a707d2 0x1a0c241881f103a 0x16b4493893917b2 0x3403b8962801b))) (q (q (w 0xcc4b1400d804a 0x129a006c025001a 0xc602c826f00ba 0x1744018839b06cd) (w 0x25ec135826f0d3e 0xc940008963124e 0xb74012800d1272 0x6c48d400d8002)) (q (w 0xb9c074892d120e 0x3400080f10d6a 0x299c00e881d1446 0x6e340881f14c6) (w 0x17c00d82dd0001 0xe9408b4001801a 0x6c411f84af0082 0x2bcc44881230cba))))) (q (q (q (q (w 0xa54411834f064a 0x11140988cba801b 0x157c2ae811f0322 0x288c4118b850a92) (w 0x6e01d8681103a 0xdc4f281290241 0x7e40e0801b049e 0x41a7829510a2)) (q (w 0x2a14511881f0ff6 0x341688681103a 0x6e00088231956 0x200ec51f0739) (w 0x4b449f402585a2 0x217c22483ef00b2 0xadc28c80af073a 0xc635a8a790002))) (q (q (w 0xb40e1801d16d1 0x3a448388f10062 0x2a1453c86b5004a 0x209440e89d11446) (w 0x6c00082b70d02 0x3a451b80aa803b 0x6c00e802515a6 0x208c655800c8037)) (q (w 0xe742248020803b 0x1a9c35580af0be2 0x1ad42ad8a85056e 0xd3c14a881d1446) (w 0xb608c80788043 0xb4289802111e9 0x117408840219046 0x92c03285610b8e)))) (q (q (q (w 0x46408f81550016 0x844025801f023a 0x2bcc44888510042 0xc941a78823052a) (w 0x401280e91462 0x28c200fc01b0cfe 0x298c00f8025043e 0x6e00d867f103e)) (q (w 0x6e00d82d30001 0x8fa00fc34f10a1 0x8619880cf04de 0x6e00082cb0035) (w 0x9ba006c00d12c5 0x70425784f5152a 0x25ec1f2839b12c6 0x208c0838cab001a))) (q (q (w 0x944898ad50352 0x20743af8a23150a 0x44938683103e 0xb4c00082cb0036) (w 0x2f8419440018002 0x9e414484750eda 0x2a14058400d88e2 0x448081e5103a)) (q (w 0x4406980b68037 0xbcc054402584de 0x299c24380bd176e 0x10c457d836e805b) (w 0x298c2b880610312 0xc640e8a85103e 0x25e40118093072d 0xcf415f802d0062)))))) (q (q (q (q (q (w 0x9bc10580e1067e 0x24f413c887900b2 0x78c40e8a85134e 0x6c008894d15be) (w 0x79440f8a671202 0x259c000892b1306 0x1dc4b340118002 0x400d80110756)) (q (w 0x3042a781748023 0x120c050898d17ce 0x207454288790a1e 0x6a4151813301e2) (w 0x302c0f2881f14ce 0x24f413c82e7122e 0xeaa00dc0011256 0x6c000807705ce))) (q (q (w 0x4ec0c3864a8037 0x20744d38825101a 0x4400d8966805b 0x11c41d140118002) (w 0x9840e88791055a 0x1cc02d848b02ae 0x11543d8401b988e 0x32ac4fa828b0056)) (q (w 0x9bc07184af178e 0x9e443c812f0036 0x2e04412880d127a 0xe6c1c087e5104e) (w 0x174c58b81a3141a 0x260c0f2881f14c6 0x2404495801112fe 0x6e00089670002)))) (q (q (q (w 0xe8400681370659 0x2384261895b08e2 0x21e4135826f094e 0x1f942e98a6704f2) (w 0x25fc097839b14c6 0x44506801b12ce 0x207441389a71702 0x24ac49e81e5103e)) (q (w 0xeaa006c0011306 0x4006801d05a2 0x4410c897e8023 0x24ac341800d1306) (w 0x4600089670002 0x3600882d30019 0x6ec49e401185b6 0xb74480401b8002))) (q (q (w 0x6e000800d0036 0x17c401e8beb07b1 0x2140af84710512 0x8c48b898312b6) (w 0x62c126402b8ba2 0x3ec4bf80210256 0x15c416e89010056 0x16434f85d10046)) (q (w 0xcc4150801b04de 0x207c5318983001a 0x245c34088250f52 0x44b380010022) (w 0x23ca000c00d0596 0x514253400d88f6 0x13d42f8816703d6 0x34c0068b450512))))) (q (q (q (q (w 0x143415d85d10d8a 0x2e0440e8a85040e 0x40ca8683104e 0x654241811a801b) (w 0x2074103850d001a 0x400384410d06 0x12f418c8bdc801b 0x9045d5869b0652)) (q (w 0x310c23a84f509f2 0x8dc2388b450512 0x209c5c0881f14ce 0xb9c00640118d06) (w 0xa243468010801b 0x4600386c5032a 0x12f45d489a90329 0x4220800d0026))) (q (q (w 0x11640e781f4801b 0x67432f859b0016 0x1b14314809f0ab6 0x76200dc2071586) (w 0x14d400d893104f2 0x3400080070d46 0x67425e8c168043 0xa22011c6a30a6a)) (q (w 0x257c04c804900ea 0x207c0118007032a 0x84011c0010d02 0xc8c4bd400d801a) (w 0x24e413c81950036 0x860008007001a 0x1a8c22085351319 0xc7405a402b8002)))) (q (q (q (w 0xb9405d80fd05f6 0x122c21582850506 0x27440db8741052e 0x1d7c3fd8779188e) (w 0x20a45318a670ea6 0x152c13c881f104a 0x4c2e889490d0a 0x25ec43881950576)) (q (w 0x844ba854b0056 0x4003893904f2 0xb440068963001a 0xa412f800a801b) (w 0x654314855b0cbe 0x861038ac30d8a 0x4cc01f82650059 0x8046058cbb02fe))) (q (q (w 0x16c27189371222 0x207454289a71636 0x298c55588271702 0x9e42bb4029903e) (w 0xa624180290cde 0x1a1401481731271 0x174415d80988053 0x81c28680210052)) (q (w 0x340ca86a30ae2 0xaa014c001000e 0x67401184bd073e 0xae01480010882) (w 0x68c488801100a1 0x2c6458d8cbb0356 0xaec2e88ba9032a 0x1fec3af88250046))))))))) (q (q (q (q (q (q (q (w 0x207c53180291522 0xac00080070d0a 0x17c42d94011801a 0x1f8c35c80550ff2) (w 0xcec19e833f05e2 0xd345af831d0636 0x4c2e88949174a 0x21c436281950576)) (q (w 0x25ec4b1827912ea 0xac00889391226 0x4003800d0052 0x238413d81c48023) (w 0x1a6c21a82450632 0x312c32e85ef08de 0x174411a82890276 0x5942f882bb0246))) (q (q (w 0x5b40b588231792 0x654241850d096e 0x1c342881d150a 0x2b0c0058571196a) (w 0x1b141ab86b908ba 0x5400080111706 0xd5c65a81950906 0x1a1440e80110d8a)) (q (w 0x120c16b40158002 0x1a14411881d002a 0x2b0c65a800b02d6 0x1ae422e8007032a) (w 0x445c186c506ae 0x5c39d400b8002 0x1bc2868a810762 0x2a144af81790086)))) (q (q (q (w 0x1a14412881d13a2 0x1a8c220853505a6 0x1b141ab86b90be2 0x2c00080111706) (w 0x42c008400d801a 0x3400086c50016 0xad2006c2db0017 0x1c9c0f0867700f6)) (q (w 0x1b1456182071542 0x8cc11880710662 0xb2c4f880a30cba 0x1b4070819e8023) (w 0x143c1b5885901ee 0x2e0455580d70906 0x209c531875f150a 0x654342881f103a))) (q (q (w 0x25240eb8688802b 0x5448989751272 0xb2c00880131752 0x110416e865d0436) (w 0x27c42e880a309ea 0x4600680010016 0x9dc33789a50291 0x1a1440f8a63182e)) (q (w 0xb2c4f885d10042 0x4415986a30a6a 0x4051823b032a 0x4404b800b001a) (w 0xa9a000c00b0002 0xb3c0df80bd0356 0x1d941638aae801b 0x20dc41c8b3f101a))))) (q (q (q (q (w 0x13c18f40118586 0x1e04167800d176e 0x8fc2e881250022 0x5f41778325012a) (w 0x9e40008127021e 0xb3c1cb8010801b 0x2e1c07b80d905c6 0x1d7c3bc800d026a)) (q (w 0x9e4087817d14ce 0x3600081270a26 0x494008827304a1 0xc9404a823f0ba2) (w 0x9e40008127021e 0x2411381088023 0x3cc26a82a5054e 0x20ec5c085450a7e))) (q (q (w 0x4409a8899170e 0x19b42458489040a 0x11c413c817d001a 0x40938513021e) (w 0x263af8a6714c6 0x1b4430b85e10135 0x12940ef8aba801b 0x29a008c1dd0bda)) (q (w 0x1f400440158002 0x1ef42f8833b064a 0x216401a80c3026a 0x140528025170e) (w 0x49c04780e1002a 0xb6c000814701ea 0x180c16240098036 0x20e40228b3f101a)))) (q (q (q (w 0x5e55480c5106e 0x180c0b7823d05c1 0xac406a4021868e 0x7342f8833b02a2) (w 0x4d402280350186 0x1f7c2a8854f002e 0x29413c80210906 0x3d4238801505b6)) (q (w 0x2b200bc001021e 0x1de43de87d90e52 0x120c3ef8021002e 0x43c07a8471000a) (w 0x3c416d80a504f2 0x40411c40178002 0x39c072839b0fce 0x31416084af106e))) (q (q (w 0x174411680cb1552 0x1dc34f823f026a 0x10c400b826f00b2 0x49c004801500c6) (w 0x51c0be810f0036 0x272004c00101ea 0x120c13c8bfd0742 0x80c0ca82db000e)) (q (w 0x2407c81690412 0x51c002810f01ea 0x3b409a40098002 0x30c2f8833b0682) (w 0x31409a4017806a 0x23c070801700ee 0x6c093801505ce 0x5e0048001028e)))))) (q (q (q (q (q (w 0xb6c0c681030149 0x2c8c5fc8487048e 0x15c40be808f01c2 0xe542d882e7000a) (w 0x20d459f8a9d0ff6 0x43c03f8aff106e 0x5a410483cf028e 0x4004801701f2)) (q (w 0xc9403180528013 0x65400c84830862 0x82400a8009024e 0xb440008005002e) (w 0x402080a68013 0x1dc5c38134802f 0x51c04780e1006a 0x17ec00a82e7000a))) (q (q (w 0x40048087021e 0x8622080a68037 0x6e000801b024e 0x1d641c1802f13f9) (w 0x2cec13381a50eaa 0x85441b81c7043a 0x2bfc0e58183148e 0x51c0be81e3000a)) (q (w 0x6c0b485f301f2 0x40878009010e 0x419880188047 0xb943c98192804b) (w 0x1ffc09a838904d2 0x4c1e083bf0ede 0x1fc43bc870d17fa 0x29413c801508ca)))) (q (q (q (w 0x49c0ca8483004a 0x3e40b485f30046 0x5f408781470036 0x400480870a96) (w 0x29c250800985a2 0x4636880108027 0x2200ac0470cfd 0x15d400a401b8022)) (q (w 0xb44009801b0906 0x257c00484a1044a 0x3600484a1001a 0x251a00ac4a10ae9) (w 0x148c02d8937144a 0x6c25e800d0906 0x5416882db0026 0x15c4b3400d8012))) (q (q (w 0x5dc4bf40158942 0x6c00a8483127a 0x4c1688009001a 0x7ec03482928047) (w 0x6cc25e80c9040e 0x120c36880130046 0x34168801b002a 0x31a004c2db0012)) (q (w 0xa54448801d0986 0x29c192834f15e6 0x360008009035a 0x156c0538889001d) (w 0xa540068085002e 0x360008009035a 0x43c00686e502d1 0x29409380090342))))) (q (q (q (q (w 0x2bfa006c2cb0002 0x208c09a400f8fd2 0x120c0cc86b302d6 0x8242b587e3032a) (w 0x2940d4802101f2 0x343628b83004a 0x3600080090342 0x245184013821a)) (q (w 0x128402b8067002b 0x440064017801a 0x120c1668bd88037 0x143c07489470d12) (w 0x2044bf401d8012 0x280c0d7401d803a 0x2e413f81a51666 0x8bc3bc89d1150a))) (q (q (w 0x257c40f8825103a 0x17c40a68ba90d0a 0x1c0cc8a430906 0x741ab84a11092) (w 0x3436882b70012 0x1e00d80170026 0xdec0cb8271042d 0x2cc09c82c9027a)) (q (w 0x208c14a801f05a6 0x5c0038325069e 0x1e165800d0da2 0x9e458980dd1975) (w 0x247c48589311152 0x207c53382370012 0xc9431689610d06 0x2c003801505de)))) (q (q (q (w 0x15c25e81d8801b 0x1c241800d0366 0x128400580110016 0x36053800b8016) (w 0x4e19281b30031 0x824250800f021d 0x49c00680f902d2 0x29400481a10352)) (q (w 0x20dc07f400f8016 0x9e40f9870f0ba2 0x1f6c3944015864a 0x2a7405f83490522) (w 0x11452980c3039a 0x5f407a84710fbe 0x1aa00bc483000a 0x2a745c081ff0006))) (q (q (w 0xe41b883b0fce 0x2a7453187db00d5 0x1e4c16781ff0f7a 0x153c2a880030586) (w 0x20d407589a08007 0x1a7c07f84f50cba 0xa00dc077064a 0x140be8017079e)) (q (w 0x6c2e8854f0aa2 0x21c066855b002a 0x1403b8b710906 0x3c045810f035a) (w 0x51c13c80090342 0x49c00680a5000e 0xc6404440038016 0x6409a81a90fca))))))) (q (q (q (q (w 0x128400981a7021e 0x29400680030d8a 0xe004800b0342 0x2611286d1027d) (w 0x24008802712cd 0x2e00380030002 0x50a006c9a3041d 0x3240fd833b02b2)) (q (w 0xb74498800d0502 0x2400586a30a6a 0xc0008011044a 0x2004c0a7000e) (w 0x22005c0090942 0x10fc047400d8942 0x43c58e82dd106e 0xc0938513001a))) (q (q (w 0x2c0b48007028e 0x3625080248017 0x1fec1b881fd0b61 0x17d414781d3106a) (w 0x5a414c8134801f 0x49c16e808f001e 0x51c07c81690412 0x4087874d0d3e)) (q (w 0x2c008826f00b2 0x240068331000e 0x44c4e3400b8006 0x226441b8b3f0682) (w 0xcc09a8007028e 0x2c2508001024e 0x140018009001a 0x128400082dd011e)))) (w 0x30012 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h64 h92 h96 h107 h112 h114 h122 h123 h125 h126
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2170241 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1025 u5 5),Z1884,Z2814⟩,⟨⟨(R u71 Z311 71),Z3942,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),Z2064,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u92 Z563 92),Z4031,(R u92 Z563 92),(R u92 Z563 92)⟩,Z1457,Z2362,Z3376⟩,⟨⟨(R u96 Z777 96),Z4162,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u1 Z1647 1),(R Z2620 u59 59),Z3599⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3860,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),(R u6 Z1924 6),Z2838⟩,⟨⟨(R u1 Z377 1),Z3962,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1269,Z2156,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R Z627 u69 69),Z4054,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1508 96),(R u43 Z2393 43),Z3434⟩,⟨(R u50 Z849 50),(R u50 Z1705 50),Z2692,Z3651⟩⟩,⟨⟨⟨Z164,Z3897,Z164,Z164⟩,(R u7 Z1120 7),(R u7 Z1967 7),Z2859⟩,⟨⟨(R Z443 u42 42),Z3984,(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R Z1347 u28 28) u59 59),Z2263,(R u126 Z3291 126)⟩,⟨⟨(R u70 Z670 70),(R Z4079 u42 42),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1547,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3501⟩,⟨Z903,(R u43 Z1763 43),Z2736,Z3721⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3917 u42 42),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z2011,Z2906⟩,⟨⟨(R u43 Z484 43),Z4008,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u92 Z1415 92),Z2304,Z3323⟩,⟨⟨Z709,(R Z4118 u42 42),Z709,Z709⟩,Z1576,(R u121 Z2531 121),Z3563⟩,⟨Z950,Z1833,(R u126 Z2781 126),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1035,Z1892,Z2819⟩,⟨⟨Z315,Z3946,Z315,Z315⟩,(R u57 Z1235 57),(R u57 Z2081 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z590,Z4036,Z590,Z590⟩,Z1466,(R u126 Z2374 126),Z3384⟩,⟨(R u1 Z798 1),(R u1 Z1656 1),Z2643,Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3864,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),(R u70 Z1940 70),Z2843⟩,⟨⟨Z391,Z3970,Z391,Z391⟩,(R Z1294 u58 58),Z2165,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4060,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,Z2398,Z3446⟩,⟨(R u50 Z860 50),(R Z1742 u114 114),(R Z2696 u114 114),Z3656⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3902,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1130 7),(R u7 Z1976 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z457,Z3988,Z457,Z457⟩,(R Z1374 u123 123),(R (R Z2270 u107 107) u112 112),(R u96 Z3297 96)⟩,⟨⟨(R u70 Z679 70),Z4086,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1553,Z2488,Z3510⟩,⟨Z916,Z1784,(R Z2748 u125 125),Z3735⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3927,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1187 u32 32),(R u48 Z2019 48),Z2910⟩,⟨⟨Z495,Z4014,Z495,Z495⟩,(R u96 (R u92 Z1419 92) 96),Z2311,Z3331⟩,⟨⟨(R u71 Z726 71),Z4134,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 (R u92 Z1614 92) 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3569⟩,⟨Z963,Z1848,(R u126 Z2788 126),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1905,Z2824⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3950,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1251 121),(R u121 Z2100 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4043,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1477 u125 125),(R u48 Z2384 48),Z3390⟩,⟨Z814,(R u65 Z1675 65),Z2678,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2847⟩,⟨⟨(R u65 Z403 65),Z3974,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1301,(R Z2169 u122 122),Z3245⟩,⟨⟨(R u6 Z648 6),(R Z4066 u42 42),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u126 (R u96 Z1520 96) 126),Z2424,Z3471⟩,⟨Z876,Z1746,(R Z2722 u61 61),Z3665⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3906,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u71 Z1993 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z468,(R Z3994 u42 42),Z468,Z468⟩,(R u96 (R u92 Z1406 92) 96),(R Z2275 u112 112),(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u7 Z694 7),Z4104,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1562 96),(R u57 (R u50 Z2497 50) 57),Z3519⟩,⟨Z931,Z1800,Z2753,Z3742⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3931,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 Z1204 96),(R u48 Z2028 48),(R u57 Z2928 57)⟩,⟨⟨Z527,Z4018,Z527,Z527⟩,Z1430,(R Z2327 u125 125),Z3339⟩,⟨⟨Z735,Z4139,Z735,Z735⟩,(R u96 (R u92 Z1620 92) 96),Z2594,Z3575⟩,⟨(R (R Z977 u28 28) u52 52),Z1852,Z2806,Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,(R Z1056 u69 69),(R u6 Z1918 6),Z2834⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3956,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1258 121),Z2144,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z616,Z4048,Z616,Z616⟩,Z1481,(R u48 (R u43 Z2388 43) 48),Z3415⟩,⟨(R u65 Z832 65),Z1687,Z2682,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,Z1952,Z2854⟩,⟨⟨Z417,Z3980,Z417,Z417⟩,Z1334,(R (R u43 Z2192 43) u44 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4073,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u126 Z1526 126),(R (R Z2433 u107 107) u112 112),Z3486⟩,⟨Z898,Z1752,Z2729,Z3696⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3910,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),(R u71 Z2002 71),Z2892⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,(R u92 Z1410 92),(R Z2299 u61 61),Z3319⟩,⟨⟨(R u7 Z701 7),Z4110,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1569 96),(R u57 Z2505 57),Z3547⟩,⟨Z939,(R (R Z1824 u44 44) u52 52),(R u50 Z2759 50),Z3759⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3937,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1220 57),Z2049,(R u121 Z2944 121)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4026,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1450 u61 61),(R u48 Z2333 48),Z3359⟩,⟨⟨(R u48 Z752 48),Z4157,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 (R u92 Z1632 92) 96),(R (R Z2616 u52 52) u59 59),Z3591⟩,⟨Z1004,Z1869,Z2810,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1027 u5 5),Z1886,Z2815⟩,⟨⟨(R u71 Z312 71),Z3943,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),(R u57 (R u43 Z2076 43) 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u92 Z569 92),Z4032,(R u92 Z569 92),(R u92 Z569 92)⟩,Z1460,(R u126 Z2363 126),Z3378⟩,⟨⟨(R Z787 u112 112),Z4164,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u1 Z1649 1),Z2630,Z3601⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1071 6),(R u6 Z1925 6),Z2839⟩,⟨⟨(R u1 Z379 1),Z3967,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1291 u28 28) u58 58),Z2158,Z3211⟩,⟨⟨(R Z628 u69 69),Z4057,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1509 96),(R u43 Z2394 43),Z3437⟩,⟨(R u50 Z854 50),(R Z1715 u42 42),Z2693,Z3652⟩⟩,⟨⟨⟨Z188,Z3898,Z188,Z188⟩,(R u7 Z1124 7),(R u7 Z1968 7),Z2862⟩,⟨⟨(R Z446 u42 42),Z3985,(R Z446 u42 42),(R Z446 u42 42)⟩,(R Z1348 u59 59),Z2264,(R u126 Z3292 126)⟩,⟨⟨(R u70 Z674 70),Z4081,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1549,(R (R u48 Z2459 48) u64 64),Z3505⟩,⟨Z905,Z1769,Z2738,Z3722⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3918 u42 42),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,(R u48 Z2013 48),Z2907⟩,⟨⟨(R u43 Z487 43),Z4009,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u92 Z1416 92),Z2306,Z3325⟩,⟨⟨(R u71 Z714 71),(R Z4119 u42 42),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1578,(R u121 Z2532 121),Z3564⟩,⟨Z951,Z1837,Z2782,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1895,Z2820⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3947,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1237,(R u57 Z2083 57),Z3095⟩,⟨⟨Z596,(R Z4037 u42 42),Z596,Z596⟩,Z1468,(R Z2377 u112 112),Z3385⟩,⟨(R u1 Z800 1),(R u1 Z1659 1),(R Z2644 u123 123),Z3611⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,(R u70 Z1089 70),(R u70 Z1941 70),Z2844⟩,⟨⟨(R u65 Z396 65),Z3971,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1295 u28 28) u58 58),(R Z2166 u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4062,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u126 Z1514 126),(R u43 Z2399 43),Z3465⟩,⟨(R u50 Z863 50),(R Z1743 u114 114),(R Z2699 u114 114),Z3658⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3903,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1132,(R u7 Z1977 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z460,Z3991,Z460,Z460⟩,(R u96 (R u92 Z1402 92) 96),(R (R Z2271 u107 107) u112 112),(R u96 Z3299 96)⟩,⟨⟨Z682,Z4087,Z682,Z682⟩,(R Z1555 u32 32),(R u57 (R u50 Z2490 50) 57),Z3512⟩,⟨Z919,(R Z1794 u107 107),(R Z2750 u125 125),Z3737⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3928,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1190,(R u48 Z2022 48),Z2911⟩,⟨⟨(R Z522 u107 107),Z4015,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u96 (R u92 Z1420 92) 96),(R Z2323 u125 125),Z3333⟩,⟨⟨(R u71 Z727 71),Z4135,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1617 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3570⟩,⟨(R (R Z973 u28 28) u52 52),Z1849,(R u126 Z2793 126),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R u6 Z1909 6),Z2829⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1252 121),(R u121 Z2107 121),(R u126 Z3198 126)⟩,⟨⟨Z607,Z4044,Z607,Z607⟩,(R Z1478 u125 125),(R u48 Z2385 48),Z3403⟩,⟨(R u65 Z821 65),(R u65 Z1676 65),Z2679,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),(R u70 Z1949 70),Z2849⟩,⟨⟨(R u65 Z405 65),Z3977,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u92 Z1307 92),(R u43 Z2181 43),Z3247⟩,⟨⟨(R u6 Z650 6),Z4068,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u126 (R u96 Z1522 96) 126),(R (R Z2429 u107 107) u112 112),Z3472⟩,⟨(R Z894 u114 114),(R u43 Z1748 43),(R Z2724 u61 61),Z3668⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3907,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2886⟩,⟨⟨Z469,Z3997,Z469,Z469⟩,(R u96 (R u92 Z1407 92) 96),Z2276,(R u96 Z3308 96)⟩,⟨⟨(R u7 Z695 7),Z4107,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1563 96),(R u57 Z2499 57),Z3539⟩,⟨Z933,Z1812,(R u50 Z2754 50),Z3749⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3932,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1207 96),Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z528,Z4020,Z528,Z528⟩,Z1431,(R Z2328 u125 125),Z3341⟩,⟨⟨Z739,Z4153,Z739,Z739⟩,(R u96 (R u92 Z1624 92) 96),Z2606,Z3577⟩,⟨Z981,Z1857,Z2807,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R u6 Z1920 6),Z2835⟩,⟨⟨Z368,(R Z3957 u42 42),Z368,Z368⟩,(R u121 Z1260 121),Z2147,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,Z1486,(R u48 (R u43 Z2389 43) 48),Z3417⟩,⟨Z840,Z1693,Z2683,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1113 7),Z1958,Z2855⟩,⟨⟨Z421,Z3981,Z421,Z421⟩,(R (R Z1344 u28 28) u59 59),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,(R u48 Z2437 48),Z3491⟩,⟨Z899,(R u43 Z1754 43),Z2730,Z3716⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3911,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),(R u71 Z2003 71),Z2896⟩,⟨⟨(R u43 Z478 43),Z4005,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u96 (R u92 Z1412 92) 96),(R Z2300 u61 61),Z3320⟩,⟨⟨(R u7 Z703 7),Z4112,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1570 96),(R u121 Z2525 121),Z3550⟩,⟨Z942,(R (R Z1825 u44 44) u52 52),(R u50 Z2760 50),Z3760⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3938,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1223 57),(R Z2059 u112 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4027,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1451 u61 61),(R (R Z2354 u42 42) u62 62),Z3372⟩,⟨⟨(R Z760 u32 32),Z4158,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1637 96),(R Z2617 u52 52),Z3593⟩,⟨Z1013,(R Z1874 u5 5),Z2811,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,Z1889,Z2817⟩,⟨⟨(R u71 Z313 71),Z3944,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),(R u57 (R u43 Z2078 43) 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z575,Z4033,Z575,Z575⟩,Z1462,(R u126 Z2365 126),Z3380⟩,⟨⟨Z792,Z4166,Z792,Z792⟩,(R u1 Z1653 1),(R Z2641 u123 123),Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1073 6),(R u70 Z1935 70),Z2840⟩,⟨⟨(R u1 Z383 1),Z3968,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1292 u28 28) u58 58),Z2161,Z3231⟩,⟨⟨Z633,Z4058,Z633,Z633⟩,(R u126 (R u96 Z1511 96) 126),(R u43 Z2395 43),Z3441⟩,⟨Z856,Z1721,(R Z2694 u114 114),Z3653⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3900,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z2863⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,(R u92 Z1349 92),Z2265,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1550,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3508⟩,⟨Z907,Z1775,Z2745,Z3724⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3921,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1176,(R u48 Z2016 48),Z2908⟩,⟨⟨(R u43 Z490 43),Z4010,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u92 Z1417 92),Z2307,Z3327⟩,⟨⟨(R u71 Z721 71),(R Z4120 u42 42),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1579,(R Z2537 u114 114),Z3566⟩,⟨Z952,Z1839,Z2783,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R Z1900 u69 69),Z2821⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3948,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1246 121),(R u121 Z2096 121),(R u92 Z3097 92)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,Z1471,Z2382,Z3386⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),(R Z2645 u123 123),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),(R u70 Z1944 70),Z2845⟩,⟨⟨(R u65 Z399 65),Z3972,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u92 Z1296 92),(R Z2167 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4063,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u126 Z1516 126),(R u43 Z2401 43),Z3469⟩,⟨Z866,(R Z1744 u114 114),Z2700,Z3661⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3904,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),(R u7 Z1978 7),(R Z2883 u64 64)⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,(R u92 Z1404 92),(R (R Z2272 u107 107) u112 112),(R u126 Z3301 126)⟩,⟨⟨Z686,Z4089,Z686,Z686⟩,(R Z1558 u32 32),(R u57 (R u50 Z2493 50) 57),Z3515⟩,⟨Z921,(R Z1798 u107 107),(R Z2751 u125 125),Z3739⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3929,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1198 96),Z2023,(R u57 Z2926 57)⟩,⟨⟨(R Z524 u107 107),Z4016,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u92 Z1425 92),(R Z2325 u125 125),Z3335⟩,⟨⟨(R u71 Z730 71),Z4136,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 (R u92 Z1618 92) 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3572⟩,⟨(R (R Z975 u28 28) u52 52),Z1850,(R u126 Z2794 126),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R u6 Z1912 6),Z2832⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3952,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1255 121),(R u121 Z2109 121),(R u126 Z3204 126)⟩,⟨⟨Z609,Z4045,Z609,Z609⟩,(R Z1479 u125 125),(R u48 Z2386 48),Z3412⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),Z2680,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2850⟩,⟨⟨(R u65 Z411 65),Z3978,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1320 u122 122),(R u43 Z2185 43),Z3257⟩,⟨⟨(R u6 Z651 6),Z4071,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u126 (R u96 Z1523 96) 126),(R (R Z2430 u107 107) u112 112),Z3473⟩,⟨(R Z895 u114 114),Z1749,(R Z2725 u61 61),Z3670⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3908,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),(R u71 Z1999 71),Z2889⟩,⟨⟨Z473,Z3998,Z473,Z473⟩,(R u96 (R u92 Z1408 92) 96),Z2281,Z3317⟩,⟨⟨(R u7 Z697 7),Z4108,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1564 96),(R u57 Z2502 57),Z3545⟩,⟨Z935,(R (R Z1820 u44 44) u52 52),Z2756,Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3933,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1212,Z2038,(R u121 Z2942 121)⟩,⟨⟨Z529,(R Z4021 u42 42),Z529,Z529⟩,Z1439,Z2329,Z3351⟩,⟨⟨(R u48 Z743 48),Z4154,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 (R u92 Z1626 92) 96),Z2613,Z3578⟩,⟨(R u92 Z986 92),Z1860,Z2808,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3858,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1060 6),(R u6 Z1921 6),Z2836⟩,⟨⟨(R u1 Z370 1),(R Z3958 u42 42),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1261 121),Z2150,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,Z1487,(R u48 Z2390 48),Z3422⟩,⟨Z845,(R u50 Z1696 50),Z2690,Z3644⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,(R u7 Z1116 7),(R u7 Z1962 7),Z2856⟩,⟨⟨Z424,Z3982,Z424,Z424⟩,(R (R Z1345 u28 28) u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4076,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1545,(R u48 Z2444 48),Z3498⟩,⟨Z900,(R u43 Z1757 43),Z2732,Z3718⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3912,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z2899⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,(R u96 (R u92 Z1413 92) 96),(R Z2301 u61 61),Z3321⟩,⟨⟨(R u7 Z704 7),(R Z4114 u42 42),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1573,(R u121 Z2528 121),Z3551⟩,⟨Z945,Z1828,(R u50 Z2765 50),Z3761⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3940,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1225 57),(R Z2061 u112 112),Z3052⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4028,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1453 u61 61),Z2360,Z3373⟩,⟨⟨(R u96 Z768 96),Z4159,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1640,(R (R Z2618 u52 52) u59 59),Z3596⟩,⟨Z1019,(R Z1875 u5 5),Z2812,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z1890,Z2818⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3945,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,Z1465,(R u126 Z2372 126),Z3382⟩,⟨(R u1 Z795 1),(R u1 Z1655 1),(R Z2642 u123 123),Z3603⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1074 6),(R u70 Z1938 70),Z2841⟩,⟨⟨(R u1 Z385 1),Z3969,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1293 u28 28) u58 58),(R Z2164 u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4059,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,Z2396,Z3443⟩,⟨(R u50 Z858 50),Z1730,(R Z2695 u114 114),Z3654⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3901,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1129 7),(R u7 Z1974 7),Z2875⟩,⟨⟨Z454,Z3987,Z454,Z454⟩,(R u92 Z1350 92),Z2269,Z3295⟩,⟨⟨(R u70 Z677 70),Z4085,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1552,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3509⟩,⟨Z913,Z1778,(R Z2747 u125 125),Z3733⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3922,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1184 u32 32),Z2017,Z2909⟩,⟨⟨(R u43 Z493 43),Z4013,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u96 (R u92 Z1418 92) 96),Z2309,Z3328⟩,⟨⟨(R u71 Z723 71),(R Z4122 u42 42),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1586,(R u50 Z2560 50),Z3568⟩,⟨Z954,Z1847,(R u126 Z2787 126),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R Z1901 u69 69),Z2823⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3949,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u121 Z2098 121),(R u92 Z3098 92)⟩,⟨⟨(R Z601 u5 5),Z4042,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1476 u125 125),(R u48 (R u43 Z2383 43) 48),Z3388⟩,⟨(R u1 Z809 1),(R u65 Z1673 65),(R Z2646 u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),(R u70 Z1946 70),Z2846⟩,⟨⟨(R u65 Z402 65),Z3973,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u92 Z1298 92),(R Z2168 u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z647 6),Z4065,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u126 Z1517 126),Z2422,Z3470⟩,⟨Z873,(R Z1745 u114 114),(R Z2721 u61 61),Z3663⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3905,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),(R u71 Z1991 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z466,(R Z3993 u42 42),Z466,Z466⟩,(R u92 Z1405 92),(R (R Z2274 u107 107) u112 112),(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z691 7),(R Z4102 u42 42),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1561 96),(R u57 (R u50 Z2496 50) 57),Z3517⟩,⟨Z928,Z1799,(R Z2752 u125 125),Z3741⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3930,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1200 96),(R u48 Z2025 48),(R u57 Z2927 57)⟩,⟨⟨(R Z526 u107 107),Z4017,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1428,(R Z2326 u125 125),Z3337⟩,⟨⟨(R u71 Z732 71),Z4137,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 (R u92 Z1619 92) 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3574⟩,⟨(R (R Z976 u28 28) u52 52),Z1851,(R Z2802 u114 114),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),(R u6 Z1915 6),Z2833⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3955,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1257 121),(R Z2112 u107 107),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z612,Z4047,Z612,Z612⟩,(R Z1480 u125 125),(R u48 (R u43 Z2387 43) 48),Z3413⟩,⟨(R u65 Z830 65),(R u65 Z1681 65),Z2681,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u70 Z1951 70),Z2853⟩,⟨⟨(R u65 Z412 65),Z3979,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1322,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4072,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u126 Z1525 126),(R (R Z2431 u107 107) u112 112),Z3483⟩,⟨(R Z896 u114 114),(R u43 Z1751 43),(R Z2726 u61 61),Z3689⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3909,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),(R u71 Z2000 71),Z2890⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,(R u92 Z1409 92),(R Z2297 u61 61),Z3318⟩,⟨⟨(R u7 Z700 7),Z4109,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1567 96),(R u57 Z2503 57),Z3546⟩,⟨Z937,(R (R Z1823 u44 44) u52 52),Z2757,Z3758⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3934,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1216,Z2043,(R u121 Z2943 121)⟩,⟨⟨Z532,Z4023,Z532,Z532⟩,Z1440,(R u48 Z2331 48),Z3353⟩,⟨⟨(R u48 Z746 48),Z4155,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 (R u92 Z1631 92) 96),(R (R Z2615 u52 52) u59 59),Z3579⟩,⟨Z1000,Z1866,Z2809,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),(R u6 Z1923 6),Z2837⟩,⟨⟨(R u1 Z373 1),Z3961,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1263,Z2152,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z625,(R Z4052 u42 42),Z625,Z625⟩,(R (R Z1505 u32 32) u62 62),(R u48 Z2392 48),Z3427⟩,⟨Z847,(R u50 Z1699 50),Z2691,Z3645⟩⟩,⟨⟨⟨Z163,Z3896,Z163,Z163⟩,(R u7 Z1118 7),(R u7 Z1965 7),Z2857⟩,⟨⟨Z433,Z3983,Z433,Z433⟩,(R (R Z1346 u28 28) u59 59),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1546,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3500⟩,⟨Z902,(R u43 Z1760 43),Z2733,Z3719⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3916,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,Z2005,Z2903⟩,⟨⟨(R u43 Z481 43),Z4007,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u96 (R u92 Z1414 92) 96),(R Z2302 u61 61),Z3322⟩,⟨⟨(R u7 Z706 7),(R Z4117 u42 42),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1575,(R u121 Z2529 121),Z3559⟩,⟨Z947,Z1830,(R u50 Z2766 50),Z3762⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3941,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1226 57),(R Z2063 u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4029,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1454 u61 61),(R u126 Z2361 126),Z3375⟩,⟨⟨(R u96 Z771 96),Z4161,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59),Z3598⟩,⟨Z1022,Z1881,Z2813,Z3806⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
