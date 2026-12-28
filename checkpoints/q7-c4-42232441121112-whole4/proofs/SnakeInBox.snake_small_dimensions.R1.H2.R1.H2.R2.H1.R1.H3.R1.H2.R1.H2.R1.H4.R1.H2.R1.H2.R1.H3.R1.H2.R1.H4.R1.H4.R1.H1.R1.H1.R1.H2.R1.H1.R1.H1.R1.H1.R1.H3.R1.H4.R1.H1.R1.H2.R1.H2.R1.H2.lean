import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2194786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131956831289446) (lf 286739) (lf 286739)) (lf 7449468971) (lf 68725987057755) (lf 3326221)) (node (lf 139273) (lf 8120639543) (lf 15772475619) (lf 3490135)) (node (lf 120407194820755) (lf 1548465) (lf 139104396091597) (lf 1105925)) (node (lf 94569275629700) (lf 14832738501) (lf 2007251) (lf 15435874321))) (node (node (lf 303109) (lf 132503030849705) (lf 139103322218653) (lf 3178785)) (node (lf 10403111059) (lf 136901614182553) (lf 128108608643239) (lf 3457381)) (node (lf 12684861595) (lf 112163408068740) (lf 69826438324303) (lf 15436128358)) (node (lf 8486322024707295297670) (lf 14966972619) (lf 136905641107641) (lf 123155503644696))) (node (node (lf 79790579942186610048679940) (lf 12550856883) (lf 6376087583) (lf 3522869)) (node (lf 84022336846697872777953286) (lf 4094124077) (lf 1925227) (lf 3441009)) (node (lf 1319071) (lf 180325276237832) (lf 131407411994799) (lf 11275395112)) (node (lf 58827831894059) (lf 119860928987282) (lf 139104597410012) (lf 139649252048936))) (node (node (lf 918828892453732484) (lf 1387139474911428628) (lf 1585320401457348688) (lf 3408201)) (node (lf 119307817394313) (lf 1532087) (lf 8389501035) (lf 3187075)) (node (lf 8264866511433774596240) (lf 129207314800843) (lf 1657386792527724592) (lf 16912449543)) (node (lf 4094009381) (lf 1558297154291458074) (lf 3219847) (lf 138550948364346)))) (node (node (node (node (lf 1335429) (lf 131957099724906) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 8389402717) (lf 3260687)) (node (lf 1187977) (lf 3825541145) (lf 15772442787) (lf 3440987)) (node (lf 1286173) (lf 12685090993) (lf 1080994218401956012) (lf 1089553)) (node (lf 56628540153895) (lf 1695823) (lf 1728691) (lf 16107044881))) (node (node (lf 1613957) (lf 16174686381) (lf 1135028616763637916) (lf 3408169)) (node (lf 1220629) (lf 1414163272303001642) (lf 8781695141208057757862) (lf 3408231)) (node (lf 14832378013) (lf 6912794691) (lf 110620845065368920025317422) (lf 16107217008)) (node (lf 10920688686960707141640) (lf 16040845519) (lf 136905573990584) (lf 136349643374616))) (node (node (lf 368657) (lf 12550824083) (lf 123710025195727) (lf 3506487)) (node (lf 819742003801809030) (lf 68723570860061) (lf 131407546245347) (lf 3391859)) (node (lf 1302679) (lf 1663051) (lf 140203773452463) (lf 12483354682)) (node (lf 129204361732267) (lf 22817767444) (lf 1139544861982818492) (lf 126456051843126))) (node (node (lf 9961593105864873607174) (lf 1396146674501828646) (lf 1585320401323032608) (lf 3162443)) (node (lf 7969822186296669536392) (lf 1499311) (lf 7584194637) (lf 3416479)) (node (lf 11476983971) (lf 1679437) (lf 132507057856721) (lf 10200743953)) (node (lf 12684992683) (lf 122610379350171) (lf 3449251) (lf 128657491050586)))) (node (node (node (node (lf 1597575) (lf 136355548954736) (lf 1597575) (lf 1597575)) (lf 1433767) (lf 8389369885) (lf 3277079)) (node (lf 1812111379) (lf 12416639129) (lf 2916388) (lf 3375457)) (node (lf 4093911069) (lf 13624713411) (lf 62129856929895) (lf 12214902838)) (node (lf 100616656707747) (lf 6375989323) (lf 2039929) (lf 16912449553))) (node (node (lf 319495) (lf 450611) (lf 69825498701915) (lf 3522857)) (node (lf 86321931657363) (lf 12685107355) (lf 136905372803303) (lf 3391851)) (node (lf 8117414157133615939732) (lf 6912794691) (lf 132507192090799) (lf 16912523388)) (node (lf 6789194545579406164104) (lf 123709085573325) (lf 68726792364093) (lf 102265856147496))) (node (node (lf 1417361) (lf 4094058533) (lf 140202833862815) (lf 3440955)) (node (lf 13745439023113) (lf 12685107373) (lf 1071986469458690250) (lf 3539315)) (node (lf 10625473221738958618640) (lf 12175328513094859710530) (lf 9372022478413690945710) (lf 15435874311)) (node (lf 102816082649251) (lf 188022797156374) (lf 25636626526) (lf 138550679928886))) (node (node (lf 1302663) (lf 12416639143) (lf 123709890961617) (lf 3424597)) (node (lf 50031738724379) (lf 2089119) (lf 8389501005) (lf 3539325)) (node (lf 1351717) (lf 7315628109) (lf 1085498367919587536) (lf 12214255633)) (node (lf 15906250925) (lf 122610245001371) (lf 3383707) (lf 139652607492186)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695688749) (lf 123709890977949) (lf 3162395)) (node (lf 10109040946669330530323) (lf 136901614297241) (lf 196819964190790) (lf 3514795)) (node (lf 6241624093) (lf 14161633475) (lf 69826572574799) (lf 14630821978)) (node (lf 127005338427555) (lf 14027448519) (lf 25233924152) (lf 92369177608216))) (node (node (lf 1368199) (lf 3959873587) (lf 69825498701903) (lf 3391797)) (node (lf 2080579607) (lf 12550758555) (lf 136355549880550) (lf 3285391)) (node (lf 2080595991) (lf 126457193447558) (lf 140203907735759) (lf 1187847)) (node (lf 8560118009301034123400) (lf 1080978823360118928) (lf 1711436585126035516) (lf 128654135607336))) (node (node (lf 1679493) (lf 4094107669) (lf 1144037465621381278) (lf 3547567)) (node (lf 10330428896601853558792) (lf 139100906021021) (lf 1071985919098699946) (lf 3424633)) (node (lf 10805813401) (lf 120410282221763) (lf 1657386792662171696) (lf 16107044871)) (node (lf 837765199746654370) (lf 16644776088) (lf 17114710238) (lf 126456320278586))) (node (node (lf 1695903) (lf 828762948696850582) (lf 1013431976714764448) (lf 3359063)) (node (lf 10404368998033204142098) (lf 17114259631) (lf 132507057873101) (lf 3441023)) (node (lf 368677) (lf 15906480331) (lf 1085498367650955440) (lf 14630469649)) (node (lf 8707709976289488486564) (lf 990912328639266970) (lf 3178765) (lf 136354475212896))))) (node (node (node (node (node (lf 548899) (lf 136354877866086) (lf 548899) (lf 548899)) (lf 7449468967) (lf 6241869901) (lf 3162383)) (node (lf 270353) (lf 31339772715033) (lf 15504007363) (lf 3539287)) (node (lf 120409073901723) (lf 1548449) (lf 139104396091565) (lf 1089543)) (node (lf 1368103) (lf 15906480325) (lf 2007219) (lf 15436226662))) (node (node (lf 1122437) (lf 16174686383) (lf 1135030266232520908) (lf 3211553)) (node (lf 14161207443) (lf 1531963) (lf 131407143297191) (lf 3506533)) (node (lf 14832345243) (lf 13691822212) (lf 69826438324271) (lf 15704342533)) (node (lf 1384489) (lf 16040714443) (lf 136904835801273) (lf 126454038577176))) (node (node (lf 684626317392527492) (lf 12282388643) (lf 69825364451407) (lf 3359031)) (node (lf 100615582834835) (lf 4094124061) (lf 61030211084331) (lf 3457393)) (node (lf 10671579287) (lf 22012280840) (lf 140203773485263) (lf 12214255623)) (node (lf 58827831861283) (lf 2785372) (lf 139104597409980) (lf 102266795671606))) (node (node (lf 253969) (lf 1499191) (lf 1585320401457348640) (lf 3424585)) (node (lf 6789122479188201341064) (lf 1532079) (lf 7315742797) (lf 3219847)) (node (lf 2617548835) (lf 129207314768067) (lf 132507192107241) (lf 16912539772)) (node (lf 7315234853) (lf 1558296054712582170) (lf 3227907) (lf 139650460008506)))) (node (node (node (node (lf 1597573) (lf 136355146301546) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 6510321693) (lf 3293455)) (node (lf 1319057) (lf 8120639529) (lf 1053968771877191842) (lf 3490139)) (node (lf 1946378261) (lf 12416589985) (lf 1135037413930401964) (lf 1187973)) (node (lf 56628540137507) (lf 5436465227) (lf 134155586912434) (lf 16107315312))) (node (node (lf 1105927) (lf 16174686377) (lf 1135030266232406172) (lf 3424553)) (node (lf 172051) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3424615)) (node (lf 12684861589) (lf 647239) (lf 132507192090855) (lf 16643981317)) (node (lf 10920724719606218129416) (lf 8781650092566125297862) (lf 1121530463204868280) (lf 138548666662936))) (node (node (lf 630801) (lf 837769598262853778) (lf 140202833862875) (lf 3522871)) (node (lf 819742003734659206) (lf 8389107757) (lf 131407546245323) (lf 3424627)) (node (lf 14966579351) (lf 58829979623499) (lf 8855513644349823500462) (lf 14630838362)) (node (lf 102815948431523) (lf 22952001606) (lf 2089087) (lf 128655075131446))) (node (node (lf 1302673) (lf 1396146674501828630) (lf 123710025212121) (lf 3342667)) (node (lf 7969822190145161576584) (lf 1499295) (lf 7584194605) (lf 3441021)) (node (lf 12013854883) (lf 5436448843) (lf 132507057856689) (lf 10201735192)) (node (lf 15906218155) (lf 121510733439179) (lf 3482023) (lf 131956025983066)))) (node (node (node (node (lf 1335443) (lf 138554572243056) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 105181121531399715726917660) (lf 3375385)) (node (lf 3422724115) (lf 16711622839) (lf 23891640356) (lf 3408225)) (node (lf 6241394717) (lf 15235326147) (lf 69826572574827) (lf 12482723845)) (node (lf 127004935774371) (lf 7449731143) (lf 3080313) (lf 16912621692))) (node (node (lf 581639) (lf 483379) (lf 6510338127) (lf 3162411)) (node (lf 85771907383428) (lf 103916399583387) (lf 132506789404841) (lf 3441003)) (node (lf 1302559) (lf 6912860231) (lf 140203907735783) (lf 17046683653)) (node (lf 8560118009301034123428) (lf 132506252353743) (lf 208915598770268) (lf 119858042454056))) (node (node (lf 1679505) (lf 4094058517) (lf 140202699612367) (lf 3522875)) (node (lf 31337759301641) (lf 12685107357) (lf 1071986469458690218) (lf 3252619)) (node (lf 10805829785) (lf 12175328519692063703115) (lf 1974385) (lf 15436144742)) (node (lf 129204361715875) (lf 136904298930329) (lf 210015244632158) (lf 139650191573046))) (node (node (lf 1433735) (lf 12416639127) (lf 123709890961569) (lf 3473749)) (node (lf 50031738740763) (lf 17114292407) (lf 8389500973) (lf 3359103)) (node (lf 303139) (lf 14027432139) (lf 1085498367919587504) (lf 12215001142)) (node (lf 12684992677) (lf 999920078253867210) (lf 3178761) (lf 126458870415456)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 62125695688745) (lf 139103053766861) (lf 3195163)) (node (lf 10134659219) (lf 12416524441) (lf 196819964190758) (lf 3375461)) (node (lf 85837127663781805736280084) (lf 8338874188302428700867) (lf 69826572574767) (lf 15033171973)) (node (lf 127005875298467) (lf 14966989007) (lf 25233924152) (lf 100065759117336))) (node (node (lf 1630343) (lf 3691405347) (lf 69825498701855) (lf 3424565)) (node (lf 3691192343) (lf 102816351084699) (lf 131957033582760) (lf 3309935)) (node (lf 6375596059) (lf 126457663250566) (lf 140203907735727) (lf 1105937)) (node (lf 8560118009301034107016) (lf 1080987069898670224) (lf 1711436585126035516) (lf 131952670539816))) (node (node (lf 1417373) (lf 3825508373) (lf 1144036915530023070) (lf 3359043)) (node (lf 10330428900450345582600) (lf 16980091053) (lf 1941613) (lf 3449251)) (node (lf 123705863938201) (lf 129206375243971) (lf 13577312605488510795824) (lf 16107233392)) (node (lf 1053937981860438178) (lf 1794139) (lf 3162371) (lf 128655343566906))) (node (node (lf 1695919) (lf 1515577) (lf 1013431976714698912) (lf 3408215)) (node (lf 120407194837147) (lf 17114259615) (lf 132507057873069) (lf 3473791)) (node (lf 95119098552483) (lf 14027432133) (lf 1085497268139327664) (lf 14630920282)) (node (lf 1433647) (lf 999919527894007962) (lf 3195149) (lf 138553498501216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553901154406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 8389369947) (lf 3211535)) (node (lf 401425) (lf 66524279136297) (lf 15504007331) (lf 3359067)) (node (lf 120409073868947) (lf 1515697) (lf 1135039063399416012) (lf 1106053)) (node (lf 30239321546787) (lf 15906611405) (lf 1859795) (lf 15704342545))) (node (node (lf 1220741) (lf 11879686313) (lf 1008927827197264028) (lf 3277089)) (node (lf 12013756563) (lf 33539064487979) (lf 1071984270166999238) (lf 3539301)) (node (lf 10805813397) (lf 1630279) (lf 69826438291535) (lf 15704563818)) (node (lf 26940786663461) (lf 14966972615) (lf 136905574121688) (lf 128653061865496))) (node (node (lf 756683911430455428) (lf 12282388627) (lf 8523604047) (lf 3408183)) (node (lf 100615985504407) (lf 8389107771) (lf 1630363545496281162) (lf 3482023)) (node (lf 1302683) (lf 180325276237832) (lf 140203773485231) (lf 12214919222)) (node (lf 10994520702001000833058) (lf 22817767444) (lf 139104597278908) (lf 119858981978166))) (node (node (lf 385041) (lf 31339772698647) (lf 12986944728738600452128) (lf 3457353)) (node (lf 7969714099905612644488) (lf 1532063) (lf 7315742765) (lf 3375485)) (node (lf 11208532131) (lf 981897982156300482) (lf 132507192107217) (lf 17046683655)) (node (lf 7315365933) (lf 122610379350227) (lf 3326211) (lf 123159932829786)))) (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 1433771) (lf 68725987057693) (lf 3358995)) (node (lf 1450129) (lf 8120639513) (lf 2916460) (lf 3342685)) (node (lf 4093878299) (lf 103366442483872) (lf 1135039063399170220) (lf 10201636888)) (node (lf 56628540203047) (lf 6376005711) (lf 16980582645) (lf 16643981329))) (node (node (lf 73735) (lf 8855234388183685070992) (lf 1826911) (lf 3457321)) (node (lf 204821) (lf 1414162721943142426) (lf 1071984270166769830) (lf 3457383)) (node (lf 14832345237) (lf 6912860231) (lf 140203907735787) (lf 16644087928)) (node (lf 97318121824421) (lf 1712209) (lf 136904768684216) (lf 139648178307096))) (node (node (lf 9887797121271134814212) (lf 3825623077) (lf 123710025195679) (lf 3359035)) (node (lf 1253401) (lf 8389107741) (lf 130307900137643) (lf 3473779)) (node (lf 1826975) (lf 58829979607107) (lf 9372026984762365821102) (lf 15033171975)) (node (lf 129204227498147) (lf 22952001558) (lf 210015244632158) (lf 131953610063926))) (node (node (lf 1433745) (lf 11437233557518980268054) (lf 123710025212113) (lf 3375445)) (node (lf 7969822190145161560200) (lf 2089143) (lf 68727060930637) (lf 3473789)) (node (lf 12013887651) (lf 6241755211) (lf 132507057660081) (lf 11274616849)) (node (lf 11879686309) (lf 121510733439131) (lf 3514795) (lf 136354072559706)))) (node (node (node (node (lf 1597587) (lf 139654083887216) (lf 1597587) (lf 1597587)) (lf 1958063) (lf 123709890977997) (lf 3408153)) (node (lf 1812127763) (lf 101717107875993) (lf 23891640356) (lf 3440993)) (node (lf 4093878293) (lf 13624729795) (lf 69826572574823) (lf 12483338298)) (node (lf 127005338443943) (lf 7449862223) (lf 25233924152) (lf 17046683665))) (node (node (lf 1122439) (lf 417827) (lf 8523620447) (lf 3211569)) (node (lf 85772108734596) (lf 12550824107) (lf 136904835915945) (lf 3457387)) (node (lf 2214846487) (lf 127007486173379) (lf 132507192058063) (lf 17046741118)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 208915598770236) (lf 123156577386536))) (node (node (lf 1286277) (lf 3422855189) (lf 140202699612319) (lf 3277117)) (node (lf 31338296188937) (lf 16980091067) (lf 1071986469458493610) (lf 3375481)) (node (lf 123705863954585) (lf 120410416455883) (lf 62129856946257) (lf 15704342535)) (node (lf 129205167055019) (lf 16644833497) (lf 210015244632158) (lf 119859250413626))) (node (node (lf 1695879) (lf 12282388647) (lf 123709622460577) (lf 3490133)) (node (lf 50031738707987) (lf 17114292399) (lf 110016824881924623630434348) (lf 3383707)) (node (lf 3020234789) (lf 13758980293) (lf 8892402629997261095088) (lf 12482723857)) (node (lf 15906218149) (lf 999920078253867162) (lf 3211529) (lf 128657893703776)))) (node (node (node (lf 73733) (lf 11215841098488869093392) (lf 139103053766813) (lf 3277083)) (node (lf 10403094675) (lf 16711622825) (lf 196819494158374) (lf 3391845)) (node (lf 10805813403) (lf 112163408068740) (lf 69826438324327) (lf 15033475168)) (node (lf 127005875364007) (lf 16040730831) (lf 136905641238745) (lf 102264782405656))) (node (node (lf 1122313) (lf 3691405331) (lf 6376087631) (lf 3473717)) (node (lf 3691175955) (lf 846779546229620890) (lf 136355080093864) (lf 3375473)) (node (lf 6375596055) (lf 22012362822) (lf 140203773485287) (lf 1187975)) (node (lf 1400875) (lf 14698569923) (lf 139104664527069) (lf 136350717116456))) (node (node (lf 1679517) (lf 1387141674337452068) (lf 1843297) (lf 3391811)) (node (lf 119307817394327) (lf 16980091037) (lf 7584194667) (lf 3473785)) (node (lf 15100813469) (lf 129207314784459) (lf 13577312605488510795824) (lf 16643981319)) (node (lf 7315234859) (lf 52233044189211) (lf 3187075) (lf 131953878499386))) (node (node (lf 927837191354318982) (lf 3825655849) (lf 1013431976446263456) (lf 3424599)) (node (lf 120407060603027) (lf 1144016572148727966) (lf 139104127639757) (lf 3506559)) (node (lf 92370051022980) (lf 14832771277) (lf 3031090) (lf 15033171985)) (node (lf 3288719399) (lf 1810525) (lf 3244301) (lf 139653010145376))))) (node (node (node (node (node (lf 1204357) (lf 139653412798566) (lf 1204357) (lf 1204357)) (lf 1450159) (lf 6510321741) (lf 3244303)) (node (lf 663569) (lf 66524279136281) (lf 15772442819) (lf 3391835)) (node (lf 837756402579759250) (lf 1450145) (lf 1135039063399415980) (lf 1187845)) (node (lf 30239724216359) (lf 8707854109071898132676) (lf 1859763) (lf 15704662122))) (node (node (lf 1351813) (lf 132503030833321) (lf 1135030266232520860) (lf 3227943)) (node (lf 7748434236364146507923) (lf 33539064487963) (lf 1071984270166999206) (lf 3359079)) (node (lf 12684894365) (lf 581699) (lf 69826438291503) (lf 16107044869)) (node (lf 10920724719606218145828) (lf 16040714439) (lf 136905574121656) (lf 131951596797976))) (node (node (lf 237585) (lf 12550824099) (lf 8523603999) (lf 3424567)) (node (lf 711652314142883974) (lf 68723570860077) (lf 1630363545496281130) (lf 3359091)) (node (lf 14966579355) (lf 22012362760) (lf 140203773452495) (lf 12482723847)) (node (lf 102816082665643) (lf 2785300) (lf 139104060407996) (lf 123157516910646))) (node (node (lf 647185) (lf 30239992635415) (lf 1585320401457250336) (lf 3490121)) (node (lf 7969822190145161576596) (lf 2089147) (lf 8389533805) (lf 3391869)) (node (lf 12013838499) (lf 1053955576194228418) (lf 132507192074449) (lf 17046757502)) (node (lf 11879686315) (lf 122610379350219) (lf 3416479) (lf 126458467762266)))) (node (node (node (node (lf 1335431) (lf 139653681234026) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 8389369933) (lf 3162391)) (node (lf 1712273) (lf 12416639145) (lf 23891640356) (lf 3318163)) (node (lf 6241361947) (lf 177026338701379) (lf 1957999) (lf 11275378728)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 16913465589) (lf 16644186232))) (node (node (lf 188423) (lf 1466419) (lf 6510338139) (lf 3506473)) (node (lf 237589) (lf 12685107371) (lf 1071983720075411622) (lf 3359083)) (node (lf 14832607389) (lf 843847) (lf 132507192090831) (lf 16912449541)) (node (lf 128105521160359) (lf 7584096337) (lf 2072701) (lf 100066832859176))) (node (node (lf 1286289) (lf 3825623061) (lf 140202833862863) (lf 3391803)) (node (lf 18143619768341) (lf 11658900734477227884572) (lf 131407411962059) (lf 3506547)) (node (lf 1318945) (lf 12175256455500821782594) (lf 9372026984762097385646) (lf 15033491552)) (node (lf 129205167038635) (lf 22951804950) (lf 25636626542) (lf 136351656640566))) (node (node (lf 1695889) (lf 1396146674501730326) (lf 123710025179345) (lf 3391829)) (node (lf 1269787) (lf 2089135) (lf 68727060930605) (lf 3506557)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 132506789224625) (lf 11275477032)) (node (lf 12685025453) (lf 122610245066955) (lf 3547567) (lf 138553095848026)))) (node (node (node (node (lf 1597603) (lf 138555109113976) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 139103322218715) (lf 3490073)) (node (lf 3422740499) (lf 136901614297257) (lf 1892455) (lf 3490145)) (node (lf 6241361941) (lf 15235342531) (lf 62129856897071) (lf 14630469637)) (node (lf 127005875314855) (lf 14027448523) (lf 25233924152) (lf 17046839422))) (node (node (lf 1237127) (lf 417811) (lf 6510338079) (lf 3375413)) (node (lf 1237015) (lf 12550824091) (lf 136905372803241) (lf 3342701)) (node (lf 6375612447) (lf 113263053914246) (lf 132507192058031) (lf 139271)) (node (lf 8560118005452542083208) (lf 1008921229322190992) (lf 208915598639164) (lf 126455112319016))) (node (node (lf 1417349) (lf 4094107685) (lf 1008928926708908190) (lf 3350935)) (node (lf 10330428900450345598996) (lf 139100906021037) (lf 1062978719843958954) (lf 3408249)) (node (lf 15100813471) (lf 129206509478091) (lf 1657386792662171728) (lf 15704580202)) (node (lf 129205167022243) (lf 15034163352) (lf 17114718431) (lf 123157785346106))) (node (node (lf 1433759) (lf 12282290327) (lf 1013431976714764496) (lf 3539285)) (node (lf 10404224882845128286226) (lf 17114292383) (lf 139104396091627) (lf 3408255)) (node (lf 335909) (lf 14832738507) (lf 1085498367919390896) (lf 12483436602)) (node (lf 15906349229) (lf 999920078253801626) (lf 3227913) (lf 131956428636256)))) (node (node (node (lf 172037) (lf 11879702697) (lf 139103322218701) (lf 3440925)) (node (lf 14161191059) (lf 16711622809) (lf 1612349146650951718) (lf 3424613)) (node (lf 10537361557) (lf 13222035588) (lf 61030076833871) (lf 15435874309)) (node (lf 6715398561535624495238) (lf 13893198023) (lf 136905641238713) (lf 119856968712216))) (node (node (lf 2751668233) (lf 3959840803) (lf 8523604059) (lf 3506485)) (node (lf 3691241495) (lf 1548349) (lf 136355549880488) (lf 3408241)) (node (lf 10805829787) (lf 180325276237832) (lf 131407411994831) (lf 10201653272)) (node (lf 58827831877675) (lf 14698569875) (lf 139104664527037) (lf 138549740404776))) (node (node (lf 1679533) (lf 1387141674337452052) (lf 53332690051153) (lf 3375433)) (node (lf 119307280507017) (lf 1135011022429847708) (lf 68727060930667) (lf 3506553)) (node (lf 15100813465) (lf 120410416439491) (lf 1657386792661942320) (lf 16644104312)) (node (lf 3288703013) (lf 1558297154291458122) (lf 3195139) (lf 136351925076026))) (node (node (lf 1187857) (lf 3825655833) (lf 1013430876934635680) (lf 3473751)) (node (lf 120409073885339) (lf 1548473) (lf 139104127639725) (lf 3539327)) (node (lf 94569074278532) (lf 15906513101) (lf 2007267) (lf 15033573472)) (node (lf 7449485359) (lf 6510321755) (lf 3260685) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2076189831109a1 0x1b1c40fc6f50da9 0x1baa410c57d0b2a 0x20962d988238bd2) (w 0x1812413c60500d1 0x1403485df0dc6 0x62e0c5818d0bbf 0x182414c35f0635)) (q (w 0x126227ec4ff09fa 0x20ae2f8832f0d4e 0x17c4416c6d50b25 0x190a418c679105f) (w 0x9a436a88338dea 0x1b842fc48358b32 0x20de002804d0bb6 0x20e6243836309ad))) (q (q (w 0x126a2edc5db0009 0x17842fd483b8a22 0x18142fdc04d0bc3 0x20fe108816e907b) (w 0x13640fb837900c1 0xb6427e484189a6 0x211620d80609087 0xf0c423c5f10cd9)) (q (w 0x212e240858a9093 0x21362f3863904bd 0xf14427c8470cf1 0x214e0568851879a) (w 0x9aa42ac18904d1 0x17ac35048578176 0xfd242dc48d10b3 0x1b14356485d820a)))) (q (q (q (w 0x2fc05e818a90bf 0x218e37486d690c3 0x14e42ec48658d3a 0x21a61bc85c090cf) (w 0x1fca435c37907f1 0x121400c486d8a22 0x21c610a807c90df 0x1312357c6f50d5d)) (q (w 0x14ac26c487389c2 0x64c25a84aa90eb 0x21e626e84c690ef 0x1f243dc1d709b1) (w 0x21c243ec549074e 0xddc4344871874e 0x21fe1e985a890d3 0x18dc440c6f50d4d))) (q (q (w 0x8cc162825c9107 0x221e25885a4910b 0x218e2cc88630c71 0x15f2444c5330af1) (w 0x18dc445c5f10d8e 0x10f419983ca911b 0x223e36d86f8887b 0xe5424c48918cfa)) (q (w 0x199a449c3330796 0xa4c2d446678bda 0x225e36a859a912b 0xaa4326c5f10c99) (w 0x226e14985a69133 0x1b4c313489d8b1a 0x179c34e84908c4f 0x22861968498913f))))) (q (q (q (q (w 0x1662451c4010b6d 0x220436a48a590ca 0x1bd437948a78932 0x173c455c6d51153) (w 0x1454457c59b115b 0x18f642c863c9163 0x1984459c6e90cdd 0x22de34c863e916b)) (q (w 0x22e61e382610cea 0x22ee35086c50ce5 0x17b433a48bd878e 0x23064558596917f) (w 0x165a461c2db00c1 0x19bc2f388c58dae 0xa7411581b8918f 0x19062f786409193))) (q (q (w 0x1aa2465c36307f5 0x10b42e848cd8bce 0x234600f83c6919f 0x1b5c469c6e90dcd) (w 0x235e2cd85b711ab 0x12d446cc29d0b4d 0x18b62f5862c91b7 0xe4e1e583930b99)) (q (w 0x165c455c8ab0ba1 0x237e273848e91bb 0x181430dc6e30c35 0x173a302c06901f2) (w 0x1862371c5d1072a 0x10b446e46198dc2 0x238e2f486d891c3 0x185a447c88f0b9d)))) (q (q (q (w 0x140c03046178d32 0x239e374869c91cb 0x165a31cc6e90c71 0x1732474c5ed0dbe) (w 0x17a434a48eb871e 0x23be108807c91db 0x1bca478c8a90d21 0x23d62e788f3905e)) (q (w 0x174247bc5470bb1 0x65c25348f9886a 0x23f628a849a91f7 0x126247fc32f0939) (w 0x8cc2be49018a2a 0x24162f886c71207 0x18ea483c8230ce1 0x140447249099046))) (q (q (w 0x8601084909217 0x18aa486c8bd0921 0x14942e6462b8db6 0x17be2f78630921f) (w 0x225c2f886a70939 0x244627385b28c63 0x244e33786e90d25 0xaaa48ac6a10041)) (q (w 0xe344754917858a 0x183c3708620871b 0x188627385b48c1f 0xe1a475c32f0931) (w 0x220434d49198762 0x19c447684609237 0x1bd433c48ed875e 0x19cc2f58914923b)))))) (q (q (q (q (q (w 0x1b6c33e491591a2 0x224644883ca923f 0x24862f886f311f1 0x2092491c6eb0b65) (w 0x14b42ec49258812 0x24a645486e4924f 0x19e41e5492b8b66 0x1a84248492d8be2)) (q (w 0x1b5a497c6730bd6 0x138439149319166 0x24d60c184ae9267 0x199249bc15f01d5) (w 0x238c2c946658d8a 0x24ee47985d09273 0x179c49ec6d70b25 0x25061e3866f127f))) (q (q (w 0x23924a1c8650b25 0x1732472c129070a 0xa6c49b49458a1e 0x251e44586e4926f) (w 0xe5c2bc49498b72 0x1074422494b8746 0x17042e182db108b 0x253e16e85c4929b)) (q (w 0x140c280884500c2 0x142c2bd4951929a 0x254e0288053011e 0xe1403084210a15) (w 0x14dc0cc84a692ab 0x230e16e88c292af 0xc324acc1970371 0xdd4190495b857e)))) (q (q (q (w 0x1b8433443118622 0xd341a588368643 0xf841ef80f101ea 0x1aea0dfc1bf0386) (w 0x1a4294860b0d1e 0xd2e45d83c28387 0x24fc373434d891a 0x1a7a305c5b30a53)) (q (w 0x1384334c48d104a 0x1aee056825e8d1f 0xf124aec68f0f0d 0x15ec3c5495f917e) (w 0x258e176877292c3 0x25963c983fd12b9 0x1b9c4b3c4e10b65 0x25a62c986d70bce))) (q (q (w 0x15da4b5c32f0795 0x143c289878b0a16 0x1b542f886f30b9a 0x1dec22587970b26) (w 0x14c0288969080a 0x10b43c38793011a 0x2594047808b08f6 0x176e2ee85da92cb)) (q (w 0x2b42eec8bd0919 0xf4c3b584e112d3 0x1e4c3c389650f1e 0x25b61f9877a92cb) (w 0xf124b7c9430919 0x10244ae4971815a 0x25764b2877f0f26 0x165a412c8250db1))))) (q (q (q (q (w 0x164c3c74965851a 0x10b4218896c92e7 0xb9c481877692db 0x1b1c2e787971207) (w 0x1a7424649758de6 0x15dc2f384db12ef 0x144c2cb878b0dae 0x23413d89030f2e)) (q (w 0x25d4186850f011e 0x1e3c046808b0d8e 0x16343c78593103e 0x240e0bb8490903f) (w 0x25724bac42d08f5 0x1dba40fc787103e 0x1b242be49798536 0x25f62f3823312f7))) (q (q (w 0x26062c9897f8dae 0x1b522fcc5f90099 0x26043bb49839116 0x16343c7881f05aa) (w 0x1374246481f92ba 0x23c046888892bb 0x126c41786a69113 0x261605683c6905f)) (q (w 0x16644c3c82b0da9 0x258a4c4c78f04f6 0x60c417498b8502 0x12dc3c789890362) (w 0x136c2bb857b0a1e 0x23c046808912ee 0x8c4135482f82e2 0x1e2c26e89769313)))) (q (q (q (w 0xf3a417c787105e 0x8c413649778176 0x20f641e8068931b 0x12cc24684dd0f15) (w 0x23426d857a931f 0x1e2c4c7848d011e 0x1e0c3c3869d12ba 0x8e42be482f905e)) (q (w 0x136c26e8960931f 0x184a4b0c08f011a 0x1dba309c6430dea 0x20be417864382ee) (w 0x12724c8c4e30919 0x9ec2cd49938312 0x265e1938342932b 0x20ba4ccc51d0935))) (q (q (w 0x208c34f493f927e 0x1e2c41d87829047 0x6ec0c184b7096a 0x266e04680890362) (w 0x190a4cec0bb0ed5 0x1aa449f878f1336 0x1e1c0b8882f0bce 0x266e21a85cc905f)) (q (w 0xa74321499f8a26 0x190e49f878f105e 0x15f41e388470d8d 0x211e48385b8905f) (w 0x24fe2f4869f091d 0x267c3cb49a18dd6 0x147424c499f8f16 0x1a6c24749a3865e))))))) (q (q (q (q (q (q (w 0x269e37985f1134b 0x123a4d4c36707f5 0x173234ec5e70d3a 0x17124d3c513134e) (w 0x66c25749ab882e 0x12c44d18782935b 0x26c64a1848e935f 0x143c4d9c8eb0f05)) (q (w 0x254c2bb84b1136b 0x144285808f011a 0x249434f450b80a6 0x17a433883c4924b) (w 0x26de26d85c092a7 0x250c24849b987fa 0x26ee054890c9287 0xa4c3b949bd8c86))) (q (q (w 0x270628785d8937f 0x1a9c1e58499085a 0x269a4e1c32f0cf2 0x190c48649a789ba) (w 0x27161df8106921b 0x18da4e3c5130b99 0xa5c4ac49c9923a 0xd2a4e5c08d0112)) (q (w 0x10bc23049cd87fa 0x14244e685c0939f 0x273640f805100a6 0x273425889c30f05) (w 0x190c248869b0be2 0x1dec225847a939b 0xff420484050efe 0x19cc047808b0786)))) (q (q (q (w 0x138424786a10bd6 0x1e1c32189cd0f26 0x10b41fe847a939b 0x1dfc28985cd0b66) (w 0x1bac285899f0f16 0x17c42f486a70de6 0x1384247869b0d3e 0x190c047808b0f26)) (q (w 0x142e4e687970f0e 0xf0c28483fd0b81 0x17ac3538673135e 0x124434d86a10be2) (w 0x1e1c40f805300a2 0x142c4e687970c86 0x17a6287899a8a17 0x1a6c2f886f30af2))) (q (q (w 0x269c3c58961091e 0x190c047808d086a 0x17ae3cb87870a16 0x1dfc1e980ad0ed5) (w 0x23aa2f5c90d0bd6 0x26d42bc490d8a1e 0x17ac047808d1112 0x123c34d85f10d4e)) (q (w 0x1e1c321850b12c2 0x14b427b857692c3 0x16a24cfc08f011a 0x272412f49af85fe) (w 0x8c405683cd136b 0xbb43b982870176 0x19e41e649c9857e 0x273633680bb0be2))))) (q (q (q (q (w 0x27264e489af0f1d 0x13c385809f0165 0x9cc05180ca813f 0x1ac39e80e501da) (w 0x1dac04f808b0112 0x9ce2c0842d1392 0xf34474c8e90d01 0x272613d82990f1e)) (q (w 0x1ac39e80a3018d 0x274e197878293a3 0x25c24eac0bb0799 0x275e33c85f10cda) (w 0x1ac037827308b5 0x14c027842508d6 0x231c1e2427387ca 0x234045830c918f))) (q (q (w 0x9c425789d293b3 0xf2c05d83250ee6 0x10b42eb8585079a 0x276433685f10cf2) (w 0x274e26d848e84e3 0x392138c27112e1 0x224138876b013e 0x247436a42718116)) (q (w 0x27c4e480ec93b3 0x32c4e8808b0112 0x9cc13880b70146 0xf9422d842508d6) (w 0x1ac39e8053009e 0x9c621683fd00de 0x3b2139c99501d9 0x1cf4065809b053e)))) (q (q (q (w 0xf96045808900d6 0x30c14c80b301d9 0x224027870b07ca 0x214c3b543e58116) (w 0xff421680b707ca 0x1dac36a827287cb 0x19e405480ad0be2 0xf943c783cd10a2)) (q (w 0x10b41fe808b0112 0x2ec4df4273816e 0x19b42f88679079a 0x9821f2c0ad078a) (w 0x17b431f885182ee 0x1dbc1e282310cea 0xa6415080a90ee6 0x2241f2876b01ca))) (q (q (w 0x118a1f2c27b0116 0x17b633c85f10d22 0x9cc21683fd07c9 0x9844af863e87cb) (w 0x17c437985d08c7f 0xf143cb88538cda 0x10ac21480ad0896 0x14c02785a90b1a)) (q (w 0x3ac3b5842d07fa 0x224139808b07ca 0x9ec05488c687cb 0x22c04480eb01ca) (w 0xa1e143896281cb 0x1b5c2f3866f12e1 0x1dac1438597118f 0x1bc035845901ca)))))) (q (q (q (q (q (w 0xf943c7827307fa 0x231e463859292bf 0x9cc1fe80e50ed6 0x39623583e50f1e) (w 0x1cf4385848310dd 0xf2c42783c284e7 0x1b22235c32f07cb 0x263c427c67b0dd2)) (q (w 0xb9c3b98777079a 0x26f405380b705da 0x9ce2c5884b04e6 0x11aa437c2311115) (w 0x9cc3c1842d07fa 0x39422b83e9085a 0x9c6138806b00de 0x9ce34086990c91))) (q (q (w 0x12ac4cac46b0f05 0x1cf400b816b066e 0x24b24dec58700de 0x12ac33689bf864a) (w 0x67c23587830786 0xf5c14c82a1137a 0x161c036873d0b46 0x136415a81d88b47)) (q (w 0xad62c3806d00a2 0x142c15a853d1329 0xf5a15ac5a707fa 0x2cc065899581c6) (w 0x168c15a80130486 0x1ac39e804f0e16 0xad61fe808b0112 0x168e2f3866f0785)))) (q (q (q (w 0x27262cb89bd8dae 0x17c62f886c7131d 0x27462cb86c78daa 0x276e4de898b0b2d) (w 0xad43c789dd87fa 0xf9c4af842d04e2 0x1ac03780e508ae 0x257c2c683d484e3)) (q (w 0x10a2138c27101ca 0x13c138842b0896 0x39422c427180a6 0x396037806b04e2) (w 0x1252138c2810b29 0x18f424842b58696 0x1aaa1eac17704ba 0x10a637c83e78db6))) (q (q (w 0x1b22323c6db0c8d 0x15f424d86c9919a 0xa743b748cd8312 0x277e1d7846092bf) (w 0x17324f0c0ad04c1 0x14542e649e38df2 0x234258857893cb 0x2342bc49e7811e)) (q (w 0x2342bd49e9811e 0x123a4f5c4f7011e 0x122443d49ed82ee 0x27be288849890f7) (w 0x1dda4f8c8d30d25 0x20942ca49f385c2 0x27de49485cc93eb 0x1af2494c9290b6d))))) (q (q (q (q (w 0x155c35ec6f30dea 0x2096273882493f3 0x1b9c2d949fb8b2a 0x14b42bb45e78bce) (w 0xb142db46e78f0e 0xa7c4ce826a93fb 0x139c246499d84f6 0x20e415d83fa93ff)) (q (w 0x123a15dc58906c6 0x4144d44a0189ba 0x137c2d94a03802a 0x1a5e34c8696940b) (w 0x542478c8f108c5 0x1a430486b90c4a 0xa1e143859a940f 0x1ab636286ad0931))) (q (q (w 0xcbc504c3cb0cfe 0x28361fe89c89417 0x1e5a507c6f90ba1 0x164a4eec9dd1276) (w 0x164a453c32f114e 0x181c0344825904a 0x9ac43082688c0f 0x10fc4ed87969423)) (q (w 0x26f42c949db8ef6 0xff44ed89dc9427 0x2776419866c93b7 0xf0600980170781) (w 0x173250ac27304d5 0x14541978a179122 0x1e1c3218a009433 0x26cc299853d0f16)))) (q (q (q (w 0x27b24d9c5d90a1e 0x12d43b784d109b6 0x25142f58481094a 0x11ac19283490f06) (w 0x1e5c21f83cb07be 0x1a9c37986a11366 0x1bd436286790d0a 0x1e3c1e1866d0ce6)) (q (w 0x1dec07283fd13b6 0x19d445b825e9367 0x276e1d7833c916f 0x1b143614a1b865e) (w 0x144c4fc89c68d87 0x287e28785ce943b 0x1e1a510c193094d 0x136c27085750a56))) (q (q (w 0x1e1a511c08f011a 0x279c27b87830a3a 0x23c046850f0aee 0x289614e84ba93cf) (w 0x14742bb84f70f0d 0x289e047808d0a1e 0x1762514c85f0cfd 0x11f42124a2b8a66)) (q (w 0x22c02780531366 0x134a4d9c0e5011e 0x14f42ec4a2d8a1e 0x2960528106945f) (w 0x144c3c184810f0d 0x139c2ab4a318a2a 0x192e32c864a9467 0x1bea331c6db0cc5)))))))) (q (q (q (q (q (q (q (w 0x137415a46ad8d5a 0xff43c587870c86 0x222644485ea856b 0x1a7a15ac50b056a) (w 0x16342d2450b8db6 0x14c23e842a8d3f 0x394047808b009e 0x28de120858a946b)) (q (w 0xad615a869f1469 0x1e2c51ac4dd0699 0xff43c382b50962 0x1e5c21a89de856b) (w 0x1ba43498a2f0f16 0x105c3bf83c30cde 0xad44d980e507fa 0x179c35f4a398962))) (q (q (w 0x139c3344a3b8aae 0x1e2c51c8793147b 0x143251cc3fd0962 0xcdc1b184d10af2) (w 0x19c251fc481094a 0x28f43c546718db6 0x14c1fe8a3f0a56 0x234028873d00de)) (q (w 0x105c3c98a39011e 0x10aa39ec2b51366 0x28fe39e804f00a6 0x2ec37a8679079d) (w 0x1bd434889de8cf3 0x1e2c379c5d10de6 0xff43cb843513d6 0x28fc39e877f1472)))) (q (q (q (w 0xad40728a2f056a 0x1cf61f5858a856b 0x1e2c3b784b70af1 0xd0c4ff850f007e) (w 0x1a9c33086a10932 0x19cc37a86e90d8a 0x2341e1866d0cde 0xf4c3b5832f011e)) (q (w 0x14c1fe842b08fa 0x394047808b009e 0x19be3c982b50f06 0x1a8616286eb0b71) (w 0x1e0c1fe88491385 0x10d423546a7856a 0x1e0c1fe87971093 0x19bc20b877f056a))) (q (q (w 0xf1215ac6a71366 0x22d41e140cf819e 0x1a9e197866f867a 0x24bc1e148b5875e) (w 0x270e119825c925f 0xff44f5ca130f1d 0x1ae43084a39856a 0x182603480c10c12)) (q (w 0x18462be884f0795 0x28fe012812b1215 0x126448dc91b0919 0x290e31e825c9483) (w 0x180a42dc85b0d99 0x1b2424c46038dc2 0x8cc364c32f0afa 0x263c42789d4948b))))) (q (q (q (q (w 0xfdc18c8366909f 0x1d7c03e431987ea 0x5dc52189ec931f 0x291e16a85c49487) (w 0x15f2524c37d0aed 0x8c43e1485b90b6 0x12dc46c4a4b8466 0x29360bb892e91b3)) (q (w 0x19d42be86990d9d 0x23ba527c3c30ceb 0x1ba44bd48ef8072 0x29461bf83b692f7) (w 0xebc28884df0aad 0x107c210806094a7 0xe641d3857494ab 0x223c3554a57866e))) (q (q (w 0x223e22385d08d57 0x7dc090886900c1 0x16c2844a5987e6 0x8e41554a5b80ba) (w 0x141402f850694bb 0x141e28e85cc8a0b 0x2ca52fc4010b65 0xf32530c09d023e)) (q (w 0x170a33ec6db0cfa 0x178431a4a6385aa 0x266a10ec21d009a 0x15ea2f0c3af13f2) (w 0x137c2da447588ea 0x27e608b825e8c6b 0x9a2532c43b0ba1 0xb342db4a678406)))) (q (q (q (w 0x7ac0ed4a69881a 0x1a6301806894d7 0x180e27c84fb00c1 0x23962e188e50b89) (w 0x1ac2536c3b508f5 0x1b6c31d46b18dd2 0x1ad636286b48c77 0xeaa362c27f10ad)) (q (w 0x14fc2684a6f86c2 0x298a538c3610902 0xe742bd4a638b1a 0xe6c2bc4a738ae6) (w 0x5641864a758752 0x11dc0af83d894ef 0x10fc2e84a7988f6 0x1b6c53ec6f914f7))) (q (q (w 0x29fe2ca86d98db2 0x135a540c2d51355 0xd841f94a8386c2 0xc460148310950b) (w 0x5f2530c02514c1 0x9c0bf417d804e 0xc8e014832282ff 0x68218ec0290639)) (q (w 0x9c0c041a18072 0x2d601280b48303 0x67a065c0370195 0xdc064419f8072) (w 0x31e01b80c68193 0x582438c03b10e1 0xd402141618116 0x8b6046822c8087)))))) (q (q (q (q (q (w 0xee2059c0250165 0x23c1db43b9811e 0x11601a8044876f 0xcea014c029063d) (w 0xec19c431f8076 0xcde01d83368673 0x272a19dc08f0775 0x23c52843bb896a)) (q (w 0x7600e80409397 0x63a020c48510ed 0xbc060418f8062 0x54604181508183) (w 0x21f243ac48110e9 0x12144ab48778076 0x255e28888ea90fb 0x280a528c58d0b81))) (q (q (w 0xec52b4a03877e 0x239604588e494af 0x21820c5c0310315 0x178c0024861805e) (w 0x162f280048bc7 0x1322f2c5ff0099 0x180402645fd8bfa 0x2663068098809b)) (q (w 0xc3a08dc61f0235 0x197418745ff8cb6 0x1806366857c861f 0x15f2306c6cb0af9) (w 0x1b442be461f8d9e 0x196e34c86808afb 0x194a32ec6990d15 0x1bd434246538cb2)))) (q (q (q (w 0x26637a80988cb3 0x193a2ffc6f50bfd 0x1ba4343464f8dd2 0xc3e374830e8d03) (w 0x18ca306c6db0c19 0x1b4c2fb46338dc2 0x178e36985e28bef 0x122f2c6b90bc9)) (q (w 0x195c02640058cae 0xde01b8018809b 0x6203ac0750031 0xac00c46578e02) (w 0xd601a80188057 0x6201cc0390031 0x1c400c403b8076 0x1ce039801880e3))) (q (q (w 0x62342c73b0031 0x1d2400c46878e96 0x1a663a080188d17 0x6235cc7530031) (w 0x1d5c00c46cb8e7e 0x1b3e3b380188d9b 0x62368c75f0031 0x1d8c00c46d38e9e)) (q (w 0x1b863a280188db7 0x1f200cc75b0031 0x3c03e400d801a 0x46008807c801f) (w 0x7203ec70500f9 0x10a00ec081005a 0x8c02240438046 0x195e00d8656808b))))) (q (q (q (q (w 0xd2015c7030055 0x1c2434240358046 0x1f6385807c8d0b 0x1a2a343c7190d0d) (w 0x1c3c34c468b8e2a 0x1ae639086b88d33 0x1b32365c70d0d95 0x1cd436746cd8e4a)) (q (w 0x1b4639686d08d9f 0x1b6a369c71d0da5 0x1c4437046db8e62 0x6639480188dc3) (w 0x1ba626881eb09b1 0x221237ac3630635 0x1ba4286470182ee 0xe4257470589a2))) (q (q (w 0x174083470b8076 0x1cc648485b48e33 0x1cee16284e70e02 0x1cfe34384010da5) (w 0x7c43a0c1e709a5 0x2ec3e24745845a 0x1e3c03047498f3e 0x224022474b8e5a)) (q (w 0x1d3e43687f4808b 0x32a3a9c4830949 0x1c422c47578296 0x1dc22c475b80ea) (w 0x201c4c987d28ebf 0x138440447638f82 0x1384246476789ce 0x2a1e270880e90db)))) (q (q (q (w 0x10043f44a89891a 0x1ba40ec4a8b8fea 0x2a3603d83a109b2 0x5ba547c199095d) (w 0x1f2a548c20f0426 0x72426a4a9389c2 0x2a5611c82688393 0x2a5e3fe842f0fe1)) (q (w 0x2a5c21a843f0fc9 0xa2c14087ae952f 0x2a6e4bf85969533 0x1a5254ec9830b25) (w 0x183437c4a9f8c1a 0x2a8e4c087e29543 0x2142552c3ff0789 0x2b431f4851815a))) (q (q (w 0x2a9e14588208c7f 0x8e44bd4aa98466 0x2ab620383c29557 0x26e624a89b90785) (w 0xb040a885e50c49 0x270c078836b015a 0x19041f083df078a 0x187c2be8689117e)) (q (w 0x21c0bb82330c1a 0x54430780c086d7 0x30609a80f101ea 0x3041f0860d0d11) (w 0x4d41b5827d0512 0xf342308463122a 0xffc4be867b0d26 0xff41e1436b8466))))))) (q (q (q (q (q (q (w 0x270c15f85c50c1f 0x2abe55085d08c4b 0x17042e282dd09f9 0x2ace14c85a69563) (w 0x174255ac6710785 0x2ade1ff85a30dee 0x2ae63eb87e30faa 0x1f0255dc2331541)) (q (w 0x2aec2e887fd06d6 0x2afe55d85d0957b 0x2af654b8abd0fe2 0x165255cca971571) (w 0x2af455c4ac18516 0x1f1c13e86249573 0x15f445f864105da 0x16340bb82330c3e))) (q (q (w 0x293a312c7fb0f6a 0x18941ff8ac38466 0x1a6c33689b88c4b 0x8cc2c689b99116) (w 0x18943d987ef02ee 0x2b1655487f88c4b 0xa040604ac78f6a 0x16544b283cd07c2)) (q (w 0x1b5432d865d08c6 0x1ef4445861f0d22 0x30611983ff06d6 0xdae3d98aa90fd9) (w 0x3063128ac70182 0x44006800f0d0d 0x5dc4dc46258ef6 0x1fec3da865d8b1a)))) (q (q (q (w 0x19743f746918466 0x8cc348842f0f66 0xdac2178ac68cbb 0x293a060c0c10cba) (w 0x1f543eb836b87fe 0x19741768a4a8cbb 0x1a4613d85a88cbb 0x30655c80c10cb9)) (q (w 0x197627e88c30b85 0x16a207ac0f5106d 0x12c42d3477b8532 0x30615180c09373) (w 0xcda55cc9d50f99 0x2b45524ac7874e 0x2b260978424954b 0x194434481bf0551))) (q (q (w 0x165c4df86d4837f 0x244e48983c28d13 0x9724ccc1891331 0x15da0bac2c102ea) (w 0x1d4441e42c18452 0xebc50e47518f02 0x13435b49bf89ba 0x12c444d44f589ea)) (q (w 0x28761ff83c28d6f 0x5d2565c9df0f4d 0x101c2fd41758466 0x194c37f4acd8816) (w 0x2b3e29584a48dff 0x1972568c4fd0b85 0x1976558841b083a 0x17142e08a5907e9))))) (q (q (q (q (w 0x1816100860494b3 0x2b4e0bb88631385 0x3e256ac03f068d 0x3401c40918122) (w 0x2bc12f4ad78022 0x173256cc2330586 0x2bc1e24adb9576 0x134a56fc40b15bb)) (q (w 0x253a570c489039a 0xa4c3cd4ae3883a 0x12042694ae5853e 0x2ba634989de95cf) (w 0x1a6a575c0ab078d 0x274e4e98aed9116 0x2bbe37c8177127d 0x7fe0ff8203034d))) (q (q (w 0x23e2578c0ef07e9 0x2140d54af39576 0x25ec33d41ab8102 0x2bde4c087bc95eb) (w 0x2be60bb888b1349 0x1e5c39a894d09b6 0xf1257dc58d0f82 0x8cc57d4afd916e)) (q (w 0x2bcc3e08aa91032 0x8cc4174afb8182 0x2c0655088f895ff 0x2592581c16903b1) (w 0x10d44f2496592fe 0x2bec579881a93cb 0x1fdc28987f495e7 0x16344e9894c95f7)))) (q (q (q (w 0x1c741198177158a 0x14743fa49d38efe 0x1fec4e987b4958b 0xf32060c0c115e6) (w 0x2b341e149d3886a 0x1baa582c82715e7 0x2c1e4fe8ab5956a 0x14a44fe4b098812)) (q (w 0x2c2e31d87008a53 0x22462228891121d 0x27f21c9c4450725 0xcac4484b0d928e) (w 0x2c4642f8600961f 0x8cc56c809104bd 0x2c4e49086e48123 0x2b4a58ac40913fa))) (q (q (w 0xb143fc8ad38516 0x226431b4b178f6a 0x17e244cc17503ba 0xaac20780910c32) (w 0x193c56c817513fa 0x1be437b863b11a6 0x5d611989468123 0x103c20884f30bf1)) (q (w 0x1a40ba89fd0b6a 0x1c6c3be82c50dc6 0x1d361198aa10e9a 0x8041548b0b0ca1) (w 0x173a585c233058a 0x8cc1628b0b0122 0x15c2048c77d0e36 0xbac26d8ad70732)))))) (q (q (q (q (q (w 0x194c0cd86f10b6a 0x120425884a5094e 0x1fdc3fa87f30552 0x146c29185270402) (w 0x1c7411982c50a1e 0x173a585c1fb0efe 0x1f1c5858b199542 0x8cc3a6809104fa)) (q (w 0x24658b87b507b6 0x2c540488447155d 0x2c32048c2330182 0x30404887fd0812) (w 0x1a5c23140918466 0x8cc44c40c18dde 0x1d3600786d08ddf 0x3e244cc00f0d31))) (q (q (w 0x1204ac139012a 0xd44335804d0e6e 0xaac1ee85d0800b 0x1b5c36a864f1152) (w 0x2460488abc86a3 0x16d21eec1891069 0x1cde163866b89e6 0xb1c2da81dd0551)) (q (w 0x20d6566882683bb 0x1812161c2c313f1 0xaac15480ab0276 0xb0a302c23304be) (w 0x51c1fc42c38466 0x90c244858a957b 0x277c08984669617 0x2b0440b4113875e)))) (q (q (q (w 0xefc122858a961b 0x2af655e83f2962f 0x188258dc3fd13bd 0x247432f4b1d858a) (w 0xcb4356890e963f 0x242412f46ad8a4a 0x243e14486ba9213 0xcf258fcb1f0679)) (q (w 0xb145694b21865e 0x30606089fc95a7 0x1184591c9f10b65 0x19c406783cc964b) (w 0x13bc2da40cf923e 0x123a163c2c709df 0x1292593c17709d2 0xd741dc4b29897e))) (q (q (w 0x25fc5864b2b86c2 0x2c362408b2892ff 0x240a594caa91021 0x2cb62ca86d711ce) (w 0x144c2e74b2f8516 0xcc01783ce9663 0x22c047847c9667 0x2b4416d8a54966b)) (q (w 0x39423f4b379562 0x39659a808b011e 0x200c58683250c21 0x8cc2e6850f0a2a) (w 0x2cbc119880b1542 0x6aa4d3c177134e 0x146c2e741ab82ee 0x21c042855e961b))))) (q (q (q (q (w 0x160459583f2966b 0x1b0c2ab4b2b9562 0x202c28984dd0c02 0x105c53c83ad1656) (w 0x1cb4216843f0fda 0x2444d38aa90f1e 0x25fe594897f0466 0x269e5588421166d)) (q (w 0x12424bfc97f15ed 0x5dc57bc88b0d36 0x1ffa595c2331653 0x2cde2e689c70a2a) (w 0x280259cc50b0921 0x2cee5768a0182ee 0xf1259ec50b1401 0xfc1a14b3f87fa))) (q (q (w 0x2d0e1cb83b89683 0x271a348c69104d5 0x8cc4d387b91542 0x1eec2c6870f0ede) (w 0x105c0af8478968b 0x10fc05d87b30f32 0x163444a87af085a 0x173c37c86470d22)) (q (w 0x22543dc87af0a26 0x1c3c3b78233134e 0x2b441746918b1a 0x1a441e98799168f) (w 0x2cac3df87bb168a 0x1a46119809112fe 0x1bc24bfcad31021 0x2541e646f18ca6)))) (q (q (q (w 0x2d2626185ce968b 0x5d458e4b4b8552 0x25fe348897f169b 0x179430e84051689) (w 0x774155810f06e2 0x234c32789fd0b6a 0x174437c86f7123e 0xb1411987270f12)) (q (w 0x142c0bb88de821f 0x43c0eecb1d0dd6 0x1876446890e821f 0x223632886f91695) (w 0x1b8c09d8201104d 0x22a415482ab0b9e 0x17ec38086370c9a 0x16d420784110dde))) (q (q (w 0x251c162823313fa 0xff458342018466 0xa243d3815f08f2 0x1c9c3ac842d0402) (w 0xa2410046ef8f12 0x1e2437783d30f4e 0x43e08787590e4e 0x43a100c9a10b69)) (q (w 0x1a44048897f03ba 0x14641958a16821f 0x43c5a687ba83bb 0x10fc3f746918d22) (w 0x57c14880ec8ddf 0x22e60bb88b88e4f 0x237e0438081068d 0x129a487c8b3078d))))))))) (q (q (q (q (q (q (q (q (w 0x57c076497f8a56 0x3c00880369343 0x65c14b81b6942f 0x120c24286cc968b) (w 0x2d3e285848c9697 0x2d4e2738b518df2 0x14545aac32f1481 0xb2c3354b5789ce)) (q (w 0x2b3e2408ace8cd7 0x1dfc007800d0da5 0x2d6e47386be96b3 0x2d7634d883304d1) (w 0x2d7e11889ed0312 0x9ac426c84d0c89 0x2d8e05d87ac96c3 0x1baa5b2c97b0c89))) (q (q (w 0x22dc1e34b67969e 0x27741e348b7815a 0xccc2ef4b6984da 0x28a424e4b6b8662) (w 0x2db60bc848e9453 0x2dbe324865b13a9 0xd325b8c0bb04d6 0x275c4ea4b7387fe)) (q (w 0x2dd6273801893af 0x1c25b83d50d31 0x625bbc00b0012 0xf0c25888b315d2) (w 0x24003846b0e42 0x22fc4b84ae98016 0x26d44ea4b798c3e 0x2bb44ff49b5815a)))) (q (q (q (w 0x12d45ab86b895db 0x2df61e989a096f7 0x2dfe30f865b12ed 0x97a5bdcb7b0d21) (w 0xa842d447318e62 0x12dc48186989703 0x2e0e0058009000e 0x6ea5c2c2ed0e69)) (q (w 0x113c4334b878456 0x8c0138b869713 0x2e2e20783c2970f 0x173a5c6c1d509a5) (w 0x4f44134a6794ce 0xb142da4b8f8bf6 0x57c5a1847a9723 0x77622281dc9687))) (q (q (w 0xf125c9c2810da1 0x1c725cac119022a 0x137442d4b9791f2 0x1c545cdc2391733) (w 0x14e400c871105ce 0x1c94004800b000e 0x625cec07d0a86 0x2c00380091732)) (q (w 0x14ec2a287250462 0x38a2a2c711173a 0x1c960128023053e 0x15125cec32f12ed) (w 0x2fc1e6454585e2 0x21fe14f887e973f 0x20825d0c5450bb1 0x2e963888ba38462))))) (q (q (q (q (w 0x1c9421283030b89 0x114c2278b710e1a 0x16417782f100fa 0x156118842d00aa) (w 0x2402a8ba50da1 0x2e8400387570016 0x2e8c36840558e22 0x2400380550b1a)) (q (w 0x2e4a02ac7110016 0x2c00480070b1a 0x68418381b080b3 0x9ec011802705de) (w 0x1c9413e870f11b6 0x1cb4004827f0e1a 0x1c4402a80590502 0x1565d080070eae))) (q (q (w 0x1c0c00d860d037d 0x252200dc2390e12 0x6c36684d509b6 0x1c5411c842d058a) (w 0x1a1c227873f0742 0x1c005800908a6 0xbbc17881d900fa 0x2e8402a86db05ce)) (q (w 0x2c00480070a8a 0x1c7200dc71100ae 0x6c39a8715162a 0x1c345be872c80ab) (w 0x8c13d827f0502 0x8c4d04057804a 0x2dec00c4025804a 0x1cd40058009000e)))) (q (q (q (w 0x16616285ad16ee 0x9ac32286390e01 0x1a6402b82390176 0x1b2c0058009000e) (w 0x24003829d053e 0x15c11c80590016 0x2ec0568b6080b3 0x1c02c83d30d96)) (q (w 0xb1411c800b0012 0xb0c302405980ae 0x173c2e886e306a2 0x18e432788a913fa) (w 0x165c36b86d511a6 0xb1411c87090e06 0x1c02b80590da2 0x16639a800b0012))) (q (q (w 0x15203ec40f0b65 0x1c5400d871100b2 0xf4c45b86ca80ab 0x1660058009000e) (w 0x2dc2012c29f0049 0x1c1e986cb087e 0x1c5411c800b0012 0xafc59f85c4837f)) (q (w 0x222c45f863704be 0x9436580ad0c3e 0x1c005858d00ae 0xafc42642c38012) (w 0x2ec05689ab04d6 0xf4c0df86cb0d0e 0x1c5411c80570586 0x24003800b0b1a)))))) (q (q (q (q (q (w 0x169c21a8ae880af 0x6fe2c685c507fa 0x2c02161c32f0c21 0x15c38e87150472) (w 0x1b6c388801b0e6a 0x1c004800b00aa 0x15e21f8b6e80ab 0x27421a8c3270bbd)) (q (w 0x2c36885458502 0x1c5402a80070012 0x179432a40558e22 0xa045d142cf859e) (w 0xf3a2f2c7110bbf 0xdbc19e460593b2 0xb2e16584ee8cab 0x25ea277c8b31309))) (q (q (w 0x4f42e847038462 0x1484034470984d6 0x1d5e0cf84ae8e4b 0x2b413f82311171) (w 0x252625b8b86909b 0x1ca4426870f053a 0x2ec5b4472996ae 0xa7425a81b70306)) (q (w 0x9fc1188023004e 0x22e434c49a1815a 0x2b439487211342 0x8c400d873504fe) (w 0x1c00585e50e5a 0x92394c7110012 0x102438e802587a6 0x1c3c4a48019147a)))) (q (q (q (w 0x1ca4386829f1206 0x1c00585e50e5a 0x9438647298012 0x1c8420489a10e3a) (w 0x642738b570b66 0x24003829d1292 0x10241e147218016 0x1c34012871d1173)) (q (w 0x9f40bb8261015a 0x190437687210d32 0x1a8c3528859117e 0x1cd438882310e52) (w 0x2c2f2872d0036 0x275a390c009000e 0x184c1364729886a 0xa7c0df40d981b2))) (q (q (w 0x17141fe87290e1a 0x1c4438e82d50b1a 0x1794396801b0e6a 0x2400587210db6) (w 0x27320dfc055000e 0x1b2c309c971087e 0x6fc4d580250d0e 0xb542c685c507fa)) (q (w 0x179439687210db6 0x1c00d873500aa 0x6e388800b0012 0x16aa02ac42f13a9) (w 0x10b42ec41bf896a 0x1c464ec896a8bcb 0xcae222832b0795 0xf12390c50f0959))))) (q (q (q (q (w 0x10142db4729880a 0x25d60a789749343 0xafc16a89c30e29 0xfbe1f78364939b) (w 0x124209bc1370ba1 0x936473897b049a 0x2d124e8c5930dae 0x8c01389d9896a)) (q (w 0x14bc2684ae98036 0x16342d34b1586c2 0x2d16176801a967f 0x27443968025172d) (w 0x2d1439a824d0dee 0x2dbe28a85ce96c3 0x2ba44a486b90032 0x2d8436582890e1e))) (q (q (w 0x93437b8b450e6a 0x2400389d10e5a 0x72126c27b0016 0xecc2b845f38be6) (w 0x274621f83cc8e6b 0x173a5a2c24d1659 0xcbc3184b618a3a 0x6dc0cb81830d72)) (q (w 0x1c0138b450e1e 0x6c011800b0012 0x2d5c5c24023849a 0x642d3858d0db6) (w 0x1c57489490d72 0x9e00d800b0012 0x240a318c4091479 0x24ba387c67310b2)))) (q (q (q (w 0x9c34c81770812 0x240058b3f0db6 0x1c3c1e34b45800e 0x1b2c5bbc0ad16e3) (w 0x1a645a2871d004a 0x1c011872d004e 0x162011c00b0012 0x1c5411985c3057e)) (q (w 0x136c2c68a630b52 0x644ff848d0db6 0x2c00380091706 0x9436580ad117a) (w 0x9600480070016 0x9e35186671641 0x16342e083fd0d4d 0x27fc24686db09b6))) (q (q (w 0x1ae400c83af004e 0x1c0058ae91292 0x1712013c71d0012 0x102436d858d139a) (w 0x22fc32083c307fa 0x5dc48186a30d4a 0x1c00580270d32 0x31a013c71d0012)) (q (w 0x9a02cc27905d6 0x8e011824d004a 0x166c012c4ef0dad 0x31e170801a804f) (w 0x1b5406389050e29 0x2c368824d0b36 0xfd2063c009000e 0x8c063459b820e))))))) (q (q (q (q (q (q (w 0x31e5ab80188047 0x1762353c32f1681 0x10bc1e547158896 0x9c368471d865e) (w 0x2c00480070526 0x1e011824d0036 0x11ea004c4b311f5 0x15045c6400b8aca)) (q (w 0xa4438640278902 0x1e00d8023000e 0x1a2a00dc4b70b59 0x8c411986e105e6) (w 0xf344ba80d68047 0x120429584a881af 0x12a621a8460849b 0x1ae22b2c007134d))) (q (q (w 0x1c3628785150e16 0x1cb6240853d095d 0x1c320b0c12902c1 0x484083470d800e) (w 0x252621f85cc917b 0xf2a4bac27d16bd 0x262c34449a791d2 0x243c36b4689885a)) (q (w 0x1dac056898b0b32 0x14c028804f0e96 0x210e00388428e97 0x210227ec00709f9) (w 0x1c0304841800e 0x2116003884480c3 0x230a4a8c00712a1 0x1c48548c3800e)))) (q (q (q (w 0x255600389549217 0x2952301c0070c05 0x1c47249cd800e 0x1c2e003870a91cb) (w 0xe201dc0070075 0x1c03a4039800e 0xde003803680eb 0x1d6a038c00700e1)) (q (w 0x1c039475b800e 0x29560038ab080e7 0x2532558c00715ad 0x1c32e494d800e) (w 0x29660038a588cbb 0x285a568c00715a1 0x239c2464007800e 0x143c48d849a942f))) (q (q (w 0xfbc2c5491b89b6 0x5ac244816909b2 0x176417681a1002e 0x142425a806d00de) (w 0x167425b805100a6 0x60c25a87831236 0x62405d87a287df 0x16248dc26904d6)) (q (w 0x8c430840598b12 0x4400686ca95af 0x24d2574c76b001e 0x173c13489358a1e) (w 0x2d06115857a9643 0x3c00680110dc1 0x13c42464b458ee6 0x2dee0ca84a696bf))))) (q (q (q (q (w 0xb644854b838966 0x170a5c2c5c50b82 0x10844e6890b05ae 0x4bc0304b87970a) (w 0x1e42a64b93870a 0x2b925cbc21505fa 0x9544bd4ba192e2 0x13b416485f8974b)) (q (w 0x20fa5d3c5b30b6e 0x135a41fc48903ea 0x13742624ba983ae 0x12dc14b85a69757) (w 0x2ebe16e84fc975b 0x25e25d8c22b0ae5 0x26c065497982ee 0x2b3a5d9c0ed01d6))) (q (q (w 0x27cc3b94bb5864a 0x6e25dbc2310466 0x6243b7829d096e 0x2ee604680890306) (w 0x215a5ddc2e705bd 0x290a5dec97b0c8a 0x19ea5dfc2330512 0x9f45214bc191ce)) (q (w 0xad44d785c49787 0xb9c3bb49af8afe 0xc725e3c73b178b 0x2f1c4af4bc98626) (w 0x1e4c2bf85a904f6 0x1384373495f935e 0x1b9e047808d09b6 0x1b9c4d7c4090cd1)))) (q (q (q (w 0x10b448e896a978f 0x158c24685d90d36 0x2f1c3c985c109b6 0x257c3c588870f06) (w 0x1dfc2bf85a5056a 0x136c5aa495f81ca 0x1e0c15a85c113ce 0x257c3cb857f110e)) (q (w 0x1a6c454899a910f 0x136c2bb850f1206 0x1dbc4438793135e 0x1694047808d096e) (w 0x1e5c072877f0afe 0x2d6c4ae488792be 0x1e1c1d789e78aae 0x139c5ab87830902))) (q (q (w 0x1e2c51880e50efe 0x1e1e4af8797110e 0xebc2ab8b5b0919 0x28c4072877f178f) (w 0x170426d895f0f2e 0x1e2c15a87870f26 0xfe23c3c57f110e 0x16144b64887820a)) (q (w 0x25b605483c692bf 0x28c635188bf1309 0x1e0c24085090b81 0x102419e8793065e) (w 0xf4c3bf83c3075e 0x15fc0288a310ed6 0x1a8c33388bf0aa6 0x14e02982b50f0e)))))) (q (q (q (q (q (w 0x1702518c4db0919 0x1e4a5e5c2b50afe 0x28c45e58bcd93fe 0x27544b1405380a6) (w 0x12c444449638cf6 0x14c3c587870902 0x27a4264857a9113 0x1e1c047808d12c2)) (q (w 0x282a264c0530f16 0x23c045847b085a 0x102423549e9856a 0x27a43bf895f1797) (w 0x133c3cb85c10f26 0x15fc287852d0ac6 0x13244448783056a 0x1daa267c0530f16))) (q (q (w 0x199c3bf83d30d4e 0x12343c986a3135e 0x133c2bb84db09ee 0x22243c1808f011a) (w 0x132425b876f0f0e 0x1e1c4b080530f16 0x16ca029c0530f16 0x137c33444c9880a)) (q (w 0x112c2028624899f 0x1ac03784090efe 0x1c442c9406f80da 0x14c4a1878e8e23) (w 0x2226270848e8f0f 0x17024afc1050579 0x80c5c7496189ee 0x12741e78655022e)))) (q (q (q (w 0x78c1e183c70932 0x1244246832f12d6 0x199442f891d1126 0x1b7436a88e71166) (w 0x1fc38385930dae 0x14e029878f0e72 0x1e1a32ac4dd1361 0x14c3c184810c86)) (q (w 0x190e20b89b280a7 0x12bc25281af097d 0x25ac3c18945035f 0x2614054876b01c6) (w 0x14c0458089078e 0x22a436b88b30b22 0xf2c19283cd016e 0x10b42c986d5123a))) (q (q (w 0x23c045864308f6 0x1e1c4a285768f0f 0x2342c986d51152 0x23c045847b085a) (w 0x38a3c3c7970c86 0x1e0c054853d035e 0xf344b5890f016e 0x1b543a58689123a)) (q (w 0x267c4c585990dae 0x14c04485c1103e 0x190c23d842d01ca 0x1e1c2c8808f0116) (w 0x1a24528878e8d13 0x22a44a246898c86 0x1a2426d89688e97 0x1e1e07283d30ed6))))) (q (q (q (q (w 0x1a2426d8a170dad 0x1a263c3878f0b2e 0x38a487c1d909b1 0x24741e680b712da) (w 0x22436b86d51166 0xa343b585930116 0x1e1c3c7868904f6 0x23c045847b085a)) (q (w 0xd8c1f946438c86 0x1e1e1df885c8d13 0xe4e48e88a90725 0x2e605c84470799) (w 0x172c1dd869113e5 0x1a0c32588568777 0x275442ec23104fe 0x1e0c1dd8773128b))) (q (q (w 0xad423d842d1432 0x154c3b5808f0116 0x10b428d85cc8777 0x103c2fd847b104e) (w 0x25c416583fd0822 0x23c045807f0e0e 0x1b5c46988b30e72 0x247405c83931152)) (q (w 0xeec3c785930daa 0x2e63b586430f26 0x1e0c2588acf0bd5 0xf2c192897312d6) (w 0x39437c891f11c6 0x11ec21680b90f16 0x172c047808b1472 0xcbc496865e8777)))) (q (q (q (w 0x12c43b787830d4e 0x15e41ec876b096e 0x10b41dd85cd0a1e 0x2e43c58a3908f6) (w 0x394047808d0116 0x1e4c03789708173 0x2e43cb876b0c86 0xff44b843bb9166)) (q (w 0x23c04583bb08f6 0xeee36b88b30ed6 0x10b403785a312c5 0x23c04582b508f6) (w 0x1e5c3b586430f26 0xa1c3c745eb8172 0x1e5c3b583bb0bd6 0x1bc23d40b98172))) (q (q (w 0x1e4c047808b07fa 0xf4c4f5406f8c86 0x1be03780b901ca 0x2ca143c2990b55) (w 0x13c07680eb0136 0x16da04dc08b0112 0x179c33d43bb8822 0x23c4678a788bcf)) (q (w 0x1e5c2c986d51152 0x3941e9878f00de 0x22cc1e183fd0172 0xf4c3c785930dae) (w 0x25aa037c0b901ca 0x289c3c540b9887e 0x19f437c40e58a2a 0x1e2c2588a228bd7)))))))) (q (q (q (q (q (q (q (w 0x179c1e5464389ce 0x26ba2f3c4350812 0x1e2c3c9857709b6 0x234287851501ca) (w 0x23e037877f011e 0xafc072c9290b9d 0x19f6046808b061a 0x2ee44f088830935)) (q (w 0x1dbc3b5823102ee 0xa4c14e829f0ee6 0x1e2c33e873984f6 0x1bc3bf8b570812) (w 0x2ca43b7467d811e 0x2edc16a82fd175a 0x2340458739061a 0x1e4c2c6808f0b96))) (q (q (w 0x1b6036806b0cfa 0x23c15a89b7178d 0x1dfc33e87930b1a 0x1b6036878b00de) (w 0x278431b88331339 0xa7c3b9876b0462 0x23e0bb827b0526 0xc3416a86910eed)) (q (w 0x172c046808b011e 0x1b43c188db0ede 0x23c2d3467d8b1a 0x236c3b7867d0962) (w 0x23e03687830b1a 0x190c2048b130b65 0x1b43c1808f0f26 0x174a036c06f0efe)))) (q (q (q (w 0x8c4362408f8852 0x1b603689728853 0x5fa0f0c1e11079 0x23e43bf464382ce) (w 0x1b436a88a900de 0x19f629385ce80db 0xcda362caf5079d 0x13744f34739802e)) (q (w 0xc5419b4783875e 0x2296452848c9107 0x24a631b88331529 0x164a496c0bb1319) (w 0x9fc3b94025804a 0xfbc0d8496385da 0x23404485a70b52 0x25b651885c087df))) (q (q (w 0x28e4012878f0b1a 0x12324cecbcd12e7 0x1b43cb87930dce 0x25ce4b9899d0f16) (w 0x5c43b7829d07dd 0x1ddc52589c31486 0x1a9432082d505da 0x258c15f84db12e6)) (q (w 0x28e42c685c10b8a 0x164c3c7806d0f2e 0x258e4b988590dba 0x1e2a4cec4e712e9) (w 0x1b43cb84e70dce 0x1dfc49289728dcf 0x258c3c986e700de 0x239c51c896c8dcf))))) (q (q (q (q (w 0x12424b1c5930dae 0x258c40f809b12f2 0x1e5c4cf86e70ed6 0x164c36b88e700da) (w 0x7457985f48137 0x1234275849102ee 0x239c4598665068e 0x1c1c2c986d70dba)) (q (w 0x1e2c1d786e700fe 0x1e3c037877f0136 0x1fe00980b280df 0x26e03682ed0f2d) (w 0x1b43cb87011789 0x2eec18647078c72 0x2340458051009e 0x1dbc38388c4809f))) (q (q (w 0x1b9c3b5804f0536 0x1b43cb898b0f26 0x13a037c78f00de 0x1dac0368797053e) (w 0x270a027c06f0dce 0x9f40bb89ed0c7a 0x1dbc32183ee811b 0xa7c16a8777011a)) (q (w 0x17042e284db057e 0x1b9c3b58051009e 0x1b43cb806f056a 0x14604d87730b06) (w 0x38c05182ed0195 0x1dac045808900d6 0x144029858b0dce 0x1b43cb806f0b1a)))) (q (q (q (w 0x1bc373876b053e 0x144029858b013e 0x13e027806f0b1a 0x14619e845f12d5) (w 0x14e056827f04bd 0x20d2035c2c50e61 0x10cc1e5406d8a2e 0x2260078ab080df)) (q (w 0x1f3a045c04f11dd 0x1c2a046c7d10b1a 0x13c0068011001e 0x27e04584aa8137) (w 0x28e027854710ee 0x3c00680110d71 0x12045a542b5809e 0x117e1058b0287df))) (q (q (w 0x2a3a321c4891751 0x14dc5c146e7890a 0x1cc61d48a8c8e0f 0x281a3a8c71f0ea1) (w 0x9fc4da476b8106 0x1dce2e580908edf 0x43a3bbc03316d5 0x174213410f8b96)) (q (w 0x13945b644238846 0x1dbe118876e884f 0x43a348c5cb0d21 0x8e4590410f8346) (w 0x22602780888eff 0x524438478b8426 0x4400686da8f1f 0xbbc3c9c04f001e)))))) (q (q (q (q (q (w 0x1e5e2c6844f029a 0x196c1e283fd01ad 0x191432488b30c2e 0x2ec056827f10ae) (w 0x57c23e40d78462 0x35c3d583d30c2f 0x207e17687d08c93 0xbc43c9839d0c92)) (q (w 0x16343cb85d9042a 0x1e5e1188b988c93 0x23241ac2150a95 0x20342c882ed0f2e) (w 0x25aa3cbc58d1026 0x21de19783af163e 0xbc43c948c5885a 0x176410a854311df))) (q (q (w 0x150c2ec48c5918a 0x1e5c2c688c492c7 0x201432487fb1026 0x192c50847978b1a) (w 0x18442be83330662 0x1fbc1ff846a918b 0x534177879308a6 0x14e4477496d885a)) (q (w 0x1fec4b685d9042a 0x192440287970b1a 0x2c444f746498b1a 0x48c1c0842a8f2f) (w 0x25b618883fb07e6 0x25ce20484050fc9 0x1e027800d000d 0x1f724bcc0a1020d)))) (q (q (q (w 0x16c215498b89ce 0xfcc0918106933f 0x26ce2c089b187f6 0x1ec24dac7010f5d) (w 0x26743e149b782ee 0x26763ee87b10fb2 0xd9a4e1c9470b65 0x147452049e786ee)) (q (w 0x22a4f5c32f13d3 0x15fc25384a5074a 0xd2443949ef829a 0x27ce4fb896690e7) (w 0x27de4bd86f70ba9 0x129a4f9c50f13e5 0x167423b419d833a 0x284609f847a940f))) (q (q (w 0x2c9250ac2391429 0x15e42b983ad09b6 0x289e20488489447 0x28e626d83ad0ae1) (w 0x171a520c149014d 0x8a41da89cd1186 0x290e02785730ae2 0x13c2de82c11399)) (q (w 0x2a3e114830c951b 0x11ea558c14507e9 0x5345584af3823a 0x25e60a189789563) (w 0xfd257ac4b5094d 0xd74030841901f6 0xc541b24b03809e 0xa7400d4365873e))))) (q (q (q (q (w 0x217c37d89e48037 0x122410681d893cb 0x1a2a589c4d109aa 0x13c007800d0022) (w 0x134410781d8963f 0x23c47e4b2189ae 0x2d74248408f8a2a 0x23f613e818902ee)) (q (w 0x9e4255878f094d 0x4444c478f809e 0xd741fb4899809e 0xb5c1588061108a) (w 0x134a592c04f05b2 0x259a5a5c04f09fa 0x248436a4b5d8812 0xdf41dc49218b26))) (q (q (w 0x1fca5b5c47908fa 0x263a5c1c7c70312 0x263e027845308aa 0x1d3602780110e99) (w 0x12b25c7c1f302fd 0x34008800f0076 0x210a5d4c04f0112 0x13c27e4843809e)) (q (w 0x2106027884089fb 0x21c2030c04f00c1 0x13c0214871809e 0x211602788448087) (w 0x230a4a8c04f12a1 0x13c48548c3809e 0x255602789549217 0x180a51fc04f147d)))) (q (q (q (w 0x13c4e64603809e 0x460278010939b 0x3a006c04f0019 0x13c52a400f809e) (w 0x2536027894c94ab 0x296232ec04f0cb9 0x13c5684a59809e 0x1596027856495a3)) (q (w 0x2e1a5c2c04f1709 0x13c5c94b87809e 0x13e0278bae9727 0x2ebe3fc83ff0fd9) (w 0x70e2e786e30385 0x1825dbc43f1415 0x1825dcc2d905ae 0x3a5ddc2d305a2))) (q (q (w 0xa9426341d383a6 0x1be437b86b10c1a 0x129c56384aa854b 0x280431e8700898f) (w 0x2b1e2c6858a8c7b 0x2f161ff8913139d 0x16602c81910071 0x13645e6c6e908bd)) (q (w 0x2f461ae8060979f 0x2f4e1fa83f301fe 0x164a5eac19704f1 0x12cc5a046058c0a) (w 0x1c9629187249683 0x102c2038179059d 0x275c4f0876f0812 0x2c0e2268b02880f))))))) (q (q (q (q (q (q (w 0xda5ebc399066d 0x2c825ecc4850906 0x14dc0034bdb86c6 0x14fc0034bdd8a6a) (w 0x443674bdf8a82 0x81c2bb4be1801a 0x2f9646185c697c7 0x12aa5f3c28f17a9)) (q (w 0xb1431a478b8f16 0x3de30c80f697d3 0x2e445f5c6f10555 0x120c3704bed858a) (w 0x8440cf4bef890a 0x3d607880f497e3 0x2f82431c86304bd 0xef43444be1801e))) (q (q (w 0x17402f82de8d13 0xcf4333861e85bf 0x10143f34bf3865e 0x2840654bf5900a) (w 0xe1426840a18286 0x13c40f2883c8287 0x16dc3718a650cfa 0x1b5446988a90b66)) (q (w 0x1a1401585930dae 0x1e4c5ac874d0cae 0x2fde5f082b5001a 0x1ae20c5c18b04d1) (w 0x1c3428a851307de 0x2fe600b80288e1b 0x1fe22f0c5130bc1 0x22e43fe4bfb886a)))) (q (q (q (w 0x2ffe26e85e097fb 0x255a600c32f1001 0x20343fd880513ca 0x12142c549e59036) (w 0x205421a87f69807 0x301e21a87f2980b 0x10d43fd4c0996ae 0x8c447e4c0b9036)) (q (w 0x23f640287bf0fa2 0x20044048c0113d1 0x294a4f4c767102a 0x203c4038a8916b6) (w 0x2d4459b4a538ffa 0x2cde3b389e914a6 0x2a224f2c9e51025 0x206440d859310ca))) (q (q (w 0x2d6e182857696a3 0xcbc5448bc107a1 0x1ee2606c81b100e 0x12444368c0f82ee) (w 0x30345b187d29823 0x283c2858c1096c7 0x114c1fb4b6396c6 0x2e0e5c187b4981b)) (q (w 0x3a407581250165 0x304e4ae880c824b 0x123248bc233122d 0x304c4094c158ece) (w 0x23fc4034c13982a 0x47e08f810691ff 0xfda60acb570fb9 0x134a60bc14d028a))))) (q (q (q (q (w 0x3a60cc215041a 0xac41fc4c1b85c6 0x203426e8812983b 0x142c6094c1f8ece) (w 0x5ba609c5d10df2 0xdec19141d183a2 0xc8c00a871886f7 0x2a2440d4c218052)) (q (w 0x2a1c4d787fc9847 0x16d2613c81b184b 0x304c6134c298ece 0xef41df80729827) (w 0x27604e811e984f 0x1fe208fc95d1029 0x164c405881716ba 0x1be437b88e311a6))) (q (q (w 0x10b42248b510ba2 0x30b631887fc9857 0xc72617c81b102a 0x1c66008800d0e32) (w 0x30c61de83bf00e9 0xa2619c45307e6 0xc441fc8c35877a 0x30de1888c171842)) (q (w 0x255a61cc5810b81 0x308c403869b1102 0x30da611c80f102a 0x62441d4c3b85c6) (w 0x30fe0088028987b 0x30ce1888c171866 0x1b342c9886510d9 0xfcc1de86db0da2)))) (q (q (q (w 0x30fa432c3110f0e 0xc4460b88651856 0x38c5b148659866 0x2d6c0508a6111fa) (w 0x10b42bb830705c2 0x441fc83f30752 0x12c40148045077a 0xc4460b837b096e)) (q (w 0x30dc61d88651866 0x30d41f940a197f2 0x3400c437b8622 0x1d5e25a875690cb) (w 0xa400884491825 0x30cc050837b085a 0x30ec1888c1717f2 0x171c2c08c1c8143))) (q (q (w 0xc4461b80a10b82 0x203428e88048143 0x2d6e03587dc86f7 0x1f4a5b1cb55100d) (w 0x13844f54c138502 0x202c40b8803183b 0x206c52988149857 0x30ce4ea879c94a7)) (q (w 0x30d63ed84df0fb9 0x2fa64078be91029 0x1f7c40c810f0f79 0x30ee2a6809a986f) (w 0x2fa63f18be91035 0x221a5f6c23317d9 0x341d08887877e 0x8540e48b129883)))))) (q (q (q (q (q (w 0x161402f8b208393 0x1c6400883f9063a 0x17c589431d8622 0xfcc39883a91792) (w 0x305c0e4831d1862 0x7260508bf90622 0xc761df8a850019 0xfdc2c282b909ad)) (q (w 0x2074039471987e6 0xae41fc481d842a 0x2a1626884d50b0a 0x207454283a9187d) (w 0xc4460b88870e32 0x2860e480a117f2 0x72637c83e711d5 0x48e0918145020d))) (q (q (w 0xc8a188c23910b5 0x28605083818702 0xbf2091c12307f5 0x8545f1471980f6) (w 0x3c2448a82903b 0x2ec3ce4887839a 0x1c6603c87189507 0x2a164fe8c350b65)) (q (w 0x1f8a5e4c41900c1 0xd8c0914be38122 0xa141ee4123802a 0x48e1de812287bb) (w 0x134c26b83610a9d 0x1eaa5fccc19039e 0x206a61ac7d10852 0x81c0fc4c3f93fe)))) (q (q (q (w 0x2022622c20d1887 0x1ffa623c8010a3a 0x311e62385150a26 0x272624c00d020d) (w 0x25ac402409d828e 0x313657080709897 0x2761f9809d07f1 0x3ec0808c4d00c1)) (q (w 0x12240e684d6989b 0x12240e984d2989f 0x1bfe37f82a898a3 0x1f72629cb570f99) (w 0x5ec0b74c5593fa 0x31664c287aa98af 0xad400780c717c1 0x1e6a063c00d0f26))) (q (q (w 0x135a62dc281051a 0x1fca62ec4d1041e 0x30cc3e14c5f8812 0x26c373870a9867) (w 0x318e11c87ce98c3 0x31964a081171425 0x1e92633c32f1325 0x27543d14c6993aa)) (q (w 0xd8422483f298d7 0x31be08e80a498db 0xfda638c56708f5 0x2062508c44d1422) (w 0x10243eb4c7397f6 0x217c47f4c758fc2 0x31de34887da91ff 0x156263cc6910fb9))))) (q (q (q (q (w 0x14744c34c7b89be 0x62447f8600930f 0x201c3e087d30472 0xcbc02848ff8fc6) (w 0x247436e86651426 0x1fea028c5930daa 0x286e40288131436 0x16241fc8abd0149)) (q (w 0x317e62f8804814b 0x31f640984090fed 0x1cc03a8071018d 0x27a46048b3698ff) (w 0x1d7a4f2ca5313ca 0x31742a7475f80f6 0x2cde321807509a2 0x20f20e8c1d1001d))) (q (q (w 0x261c2c94c098cfa 0x32064c287ac930f 0x320e40985131035 0x1cc03a80711875) (w 0x321e1188b3a990b 0x2cbe3688b2f0d31 0x1eba644c1770f7d 0x322e11887cd1402)) (q (w 0x12140e88199001d 0xea42574199848e 0xb542e341d1874a 0x323e4b587fe991b) (w 0xace1fc82b309ad 0x1e92648c58d0b91 0x1e9a649c7cb0ede 0x325663e87cd13ae)))) (q (q (q (w 0x310a64bcbbb03f1 0x1f6a0e3c2d1038e 0x2ddc3d24c4389c2 0x10243fa4c998f72) (w 0x20342f087fa9937 0x327e20487c6993b 0x3286224844d0021 0x204a651c3a90a99)) (q (w 0x24ba64ecc1f193a 0x16344a64c0f981e 0x16ee5b385ba929b 0xfea64bc229192d) (w 0x32961de80110206 0x1ed43fa89990f8d 0x267e02f899e994f 0x24742e6851d191d))) (q (q (w 0x10545e44ca99152 0x2e362988b8c9793 0x1d32456c50f1159 0x234c31a474d801a) (w 0x3fc1ac80609957 0x32b61de83f507e6 0x257a495c92b0b9d 0x14e42bb495f8492)) (q (w 0xadc1af83fa995f 0x32ce22988669963 0x173a620cc410f0d 0x133415e4cb5988e) (w 0x13365e983f70b12 0x32de16282330551 0xaa42e781bd1459 0xfd2516c6510df2)))))))))) (q (q (q (q (q (w 0x136c5164cb981fa 0x238c1628b91145b 0xda471c6d711a6 0x103c2fc4cbb8186) (w 0x113418c4cbd8822 0x14743ed4cbf80f2 0xa946554cc18fb2 0x21cc1f942a58dee)) (q (w 0x1ac4469896707fa 0x21ce0bb88888d63 0x173437c850b10d9 0x259e5ca85b69113) (w 0x111c41385fb0822 0xeea655c6e3172b 0x21145e943bb859a 0xcc018849c9987))) (q (q (w 0x331e4738b5e998b 0x13e41ae8415070d 0x1bd624386f49993 0x332e27c80a11991) (w 0x22620ffc1ff0b9d 0x24945af4ccd801a 0x1494450492589e2 0x202c28e88888a4b)) (q (w 0xb145df48899006 0x3fc2c083f49143 0xed46644bbf970a 0x7e40b889429993) (w 0x89c668cbbb199f 0x134a669ccc9039e 0x2e5266ac1d7115a 0x19ac663867d0726)))) (q (q (q (w 0x331466a86850db6 0x234c42f88a90042 0x1b7436a88e71166 0x2f4c2c285930dae) (w 0x334c5e486890f0e 0x2e56050842d097a 0x164c36b88b30c1d 0x1ae40bd8c9699a7)) (q (w 0x73c41c8cd30f0e 0x161466a4c979992 0x1a243c38bd30d72 0x2e542c98c971792) (w 0x1ae6050842d097a 0x89c0e7805f19a1 0x325e07f83fa972b 0xd8c58a8b8d1949))) (q (q (w 0x1c45fb4cd1890e 0x161c1238b15171a 0x3fc09782bd12be 0x1b4a5c6c3fd0212) (w 0xfec08289219242 0xd7432184d70b0a 0x10b46688b8d0856 0x924520800c971b)) (q (w 0xfec1b089211483 0x24825fbc12d01fe 0x19ac5824921877e 0x1b6c21c843b0cfa) (w 0xfec08286d30d0a 0x24845fb842b06ba 0x33445c681d703aa 0x22a446988b3085a))))) (q (q (q (q (w 0x1b5c47380210daa 0x164c36e885f198a 0x161450f84d2960b 0x2fde20486d2971b) (w 0x2f4c5c681d71241 0x1b544548cd1160a 0x10b435c8593172a 0x1ae635c8c07097a)) (q (w 0x190a490ca691811 0x49c23d464386ba 0x3fc5e484cd024f 0x25be26d896e899b) (w 0x57c18646b98d72 0x25ea582c29b14d3 0x7340fc4b8d9496 0x292c445417b82f6))) (q (q (w 0x4040068b9585d2 0x33561df83f518da 0x3a66bc9050d15 0x159c298847b02ae) (w 0x335c2448ae1162a 0x1b5466a842d0d12 0x334c35c8593085a 0x2b8650f8ae099ab)) (q (w 0xfd40808b950639 0x1a245708cd7077e 0x164c36a88a9133e 0xc7635c842d19aa) (w 0x1d1c3ba89210fb1 0x2b864fe87d69243 0x10ec4fe87131241 0x16cc2788ae10872)))) (w 0x2b862988c509243 0x11dc23d815b07b1 0x2e561df8cb882b7 0x2f6e00b848717b5))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,113261375897751),(4,8892402627248079167657),(5,72846599242925462586622112),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,136905372663977),(14,145138219417609),(16,2916357),(17,1148524568480202803),(18,991257),(19,1062978720179380399),(20,1614018),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,1121523314097201315),(33,1245321),(34,1376393),(38,15089778950057228369924),(39,139104127639741),(40,8121016417),(41,1387141674270343193),(42,1540284404982013977),(43,1400689309207945241),(44,63777995150135236364533906),(48,13691617436),(52,14351918195407746891782),(53,4612172439626495442964),(54,153826074976034078847328476612522288398340),(55,188022998556742),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,208915598770253),(63,10940022933),(68,113261375971486),(69,13825794206),(70,1103481972586381366),(71,572019281996005414),(72,139653010489403),(74,1270064574820999191),(76,15237235799160585879571),(77,8781690634858308944030),(78,8117553796212875280533),(79,8560329705973794521246),(80,129758010237125),(81,9408915965461665693854),(82,8117553791813754970268),(89,10470203538),(90,10470228117),(92,188025012019291),(96,4612122919274463846432),(99,628949711139081997844359790750),(100,100066162573463),(101,100066162565266),(103,1896067126343770137),(107,123709017219097),(108,138665908974827849842021269512),(114,572025879535517756),(122,15121510078609214046209153087049875460),(123,14351828114618972332050),(135,131949918642217),(137,1585329197751713821),(141,126940605530679197676290068),(143,1603421121427783787),(145,8670969635271498817722),(146,7969822186296669520008),(147,8302034753246813724829),(155,210015244001311),(161,8781708649257825312970),(168,1297054836638056472),(173,9150598492536652300445),(176,1008927823371681944),(186,3121211),(189,71335294173751263377039523),(190,11275640994),(191,11544076450),(192,11544101029),(197,421967250374600799583454954644857723944964),(199,10846928735012546469922),(204,8523323606392395554974),(206,8781695141208057634991),(207,819750800968704162),(208,1035927981531652258),(213,162731479343121),(215,74962256325246109491970233),(223,9187577554024525136041),(225,7748194939218750706883370458152966),(227,1062952328142102692),(228,25703596135),(232,1040455773703495846),(233,1058459173606678686),(238,8523751503),(240,12961514573075396092700485439597887492),(255,115463336817676664395079716),(256,68726724984868),(270,188181697009966716149051817988),(278,1080961229026328744),(294,8892389116999288537254),(312,25233924151),(313,2810167),(323,9187577554574280941721),(338,115759259423086409147047995),(345,4787230566592684710803515138089147),(346,1035941175671111782),(349,71335294326897291684176051),(352,1085498367919390893),(353,6912983090),(355,1711436585461309485),(357,208915598811181),(359,307032101584110996091390001156),(367,138552223965370),(391,229253141020739),(392,7248240695),(396,70730351792736862132076698),(398,23204148724123254451173875274886014380837079818335),(399,15436726471),(400,3187019),(401,1671365),(405,22952271951),(411,13826056386),(412,15436669122),(413,131956429430990),(421,2924636),(422,884828),(424,1582203750474310256350054534135812),(434,119860459299015),(437,6510305330),(445,9298212981914779746415),(448,1810629),(454,210015244394575),(457,27717001295),(475,123159329751244),(476,131955422773452),(477,25502392349),(480,14631461027),(490,32989107339305),(494,544992183452057641),(498,6308986950),(499,3449191),(503,127008827916394),(515,51177245464201074195146660232680308740),(529,138553499295962),(531,23891632173),(532,20804198425),(542,188023401308239),(559,102266125508775),(565,6912983132),(570,72846488539943021856555169),(596,1585336894333091920),(611,1044962122311155878),(612,208915598770267),(614,4807512975894178713298999415505053),(615,68727060914268),(631,3416089),(634,2515296122368746694291070814126084),(638,139104127639708),(642,138554573168874),(643,1720444883825385566),(645,3449189),(658,196821105041487),(660,68727597662267),(674,8120655927),(690,139104597401825),(702,3538994),(717,549711876443407409131537268882),(721,3416156),(733,68726725247036),(749,14351864145614343290884),(750,884756),(751,991287),(752,572019282331656289),(753,14647012050793696116740),(754,17114710111),(755,572025879401340998),(756,210022760964193),(757,25703464982),(758,1544788004811014176),(759,3547433),(760,27716444215),(761,213307940339721),(763,3252489),(764,14315015698961427202052),(765,14499483139698522718212),(766,14610163604140780027908),(767,227054117765187),(768,3473458),(769,132507057873052),(770,8120746006),(771,14610172612439680614406),(772,1582161660512826952449269436645382),(773,68727597793372),(774,3448882),(775,2785501),(776,6308806706),(777,572007736318287897),(779,1013431976446263449),(780,3186971),(781,3219739),(782,32988704612377),(783,3506226),(784,208915598811196),(786,981897980142665818),(787,3252519),(789,3449129),(790,3481897),(792,8389533793),(793,3186987),(794,1711436585461702716),(796,3416373),(797,3449141),(798,4612194984013112737833),(799,414361955399401497),(800,3547445),(801,8707921669113622519971),(803,3449143),(804,1148554810620690556),(805,3547447),(806,3383611),(807,3416379),(809,3547451),(810,66528037658660),(811,106663500726277),(812,3383643),(813,3514711),(814,139104597401819),(817,3449161),(818,3481929),(819,3514697),(820,8389492828),(821,25502392365),(823,6174670918),(824,3449173),(826,2793522),(828,227053849206809),(830,210015244574767),(832,3416411),(834,106663500726289),(835,981891382267494490),(836,1058467972988494019),(837,873800593164091450),(839,8389484636),(840,131952670662715),(843,3514721),(844,873790697559441448),(846,27985281060),(847,139104932921560),(848,1891580570220855355),(851,180326819504153),(853,24093122670),(854,69825901346895),(855,3383659),(856,126038708035597594008600683),(858,3481963),(859,1121530463808970935),(860,2832537686050201956895326294430769679531188319),(861,1387141674337452057),(862,3137905),(865,3481969),(866,4698030102),(867,25300525111),(868,7382818866),(869,873787398353469464),(870,1053948976305422442),(871,1144020968852832382),(872,1116999371088609400),(873,1008912980031717472),(876,25301082203),(877,1135013769598091388),(880,873798394140835894),(881,25636626511),(883,1071983718196175011),(884,1071985919098699949),(887,1135026961388634207),(888,3121467),(889,572019281593352284),(890,8670956118423893475523),(895,1724911646591565866),(896,1387177408666730537),(897,3416119),(898,76171182144862937689981130),(899,1085494518957334697),(900,115463853326510728799469599),(901,8781690634857503539346),(902,7158066364011812626543),(903,2793513),(904,8121016414),(906,140203706294491),(908,139651869786294),(910,188023401357403),(912,1044962120431878255),(914,117572721930475793989894150),(915,8302007711304393064584),(916,186925366075412),(918,1148547113099509926),(920,8670987650768714547362),(922,8892402629997261234383),(923,208915598368813),(924,13826056355),(925,563012079788163113),(926,9003029042996780294322),(927,67707889552622769098694749),(928,8781713157805590323373),(930,72544330885527005354639528),(932,981884784526180375),(933,227065191194718),(934,1117005968963780728),(935,8634112177563251892320),(936,569483248557709473859642834972),(937,1071984270166769859),(939,5050909321196418182810300444950690),(941,9371954918369550155922),(943,139653010940079),(945,108208232837426736717086790),(947,131957099831405),(949,23575750731575332442406918),(951,51681073487897),(953,123156577640507),(955,255037108223340089959562477572),(957,1121530462130856089),(959,7748648061243099940566988172492855),(961,62129789821025),(963,999920078253678739),(965,72241878051680066983215262),(967,70126220951325229083672742),(969,1135020367473262716),(971,508965588677738546),(1038,132506990543023),(1039,140204644991030),(1040,8120631346),(1041,3121509),(1042,68727597834332),(1043,14462598659850004201478),(1044,68312389428000567644946627),(1045,27716862055),(1046,3375225),(1047,409620),(1048,2809977),(1049,3383607),(1050,1080995317913796814),(1051,1541626551262151142884897198227460),(1052,1062978719374139562),(1053,1612350796187099174),(1054,1582216129875072045039775274549252),(1055,71637525583618374641205411),(1056,8781708649255677542556),(1057,1139541013624758459),(1058,139103053766828),(1059,1535796199658586172),(1060,69825901371484),(1061,1099007517198532786),(1062,3691323417),(1063,51681006379033),(1064,1387139474911469593),(1065,22885163102),(1066,11437445227251558137897),(1067,1396146674501828633),(1068,3481957),(1069,884786),(1070,23018790937),(1071,3481959),(1072,255039224581488759049312927748),(1073,544968544019169300),(1074,72543150109230114912059504),(1075,140203907596495),(1076,139104597156043),(1077,8744747603266966757530),(1078,23891779691),(1079,3383351),(1080,16040648862),(1081,195721459228713),(1082,1085496718316355754),(1083,62129319977054),(1084,1630365194897940522),(1085,1071985917487964323),(1086,1085495069048692899),(1087,136905574064281),(1088,3383655),(1089,13826089159),(1090,1387177408666730532),(1091,71335294313361752313847966),(1092,74962034928231246575108190),(1093,3383346),(1094,126941897023481972852744242),(1095,25636626463),(1096,69825901224006),(1097,196835533447247),(1098,136905573990583),(1099,27649843256),(1100,7600842277073078861864),(1101,136905574121655),(1102,139104932921527),(1103,3416100),(1104,563009331008970777),(1105,1711436584387829820),(1106,8121057336),(1107,8121073767),(1108,3383679),(1109,25301082206),(1110,25301999743),(1111,69827109437496),(1112,572023680713678904),(1113,3416405),(1114,62129319977052),(1115,32989107339289),(1116,22818037857),(1117,2924885),(1118,851282594758877330),(1119,3514709),(1120,25703686200),(1121,16980213949),(1122,255044059915832342138664828932),(1123,8120926233),(1124,9187564043772244574344),(1125,8670969634171383210138),(1126,495452587550982185),(1127,25637412991),(1128,2785285),(1129,3416445),(1130,3121529),(1131,563016480049299512),(1132,136905574195369),(1133,136905574113449),(1134,69827109306424),(1135,2686993),(1136,122604070314040),(1137,113949929486276786368503858),(1138,1139544862318100641),(1139,3416421),(1140,23019331640),(1141,24025874535),(1142,1535789601850638428),(1143,1148556457270427772),(1144,1724931989905834016),(1145,3137657),(1146,8523817070),(1147,140203236507855),(1148,25636626529),(1149,8781695141208057634985),(1150,1135033562149748860),(1151,9371981919625544007806),(1152,1612358493171146822),(1153,2916393),(1154,3383355),(1155,3121493),(1156,1715904447135498260),(1157,139104396091548),(1158,24026931303),(1159,589330491430581521023703023778),(1160,208915598811228),(1161,2891868),(1162,5),(1163,172631714652186),(1164,71334925383002021839847620),(1165,93700237206985600810762281),(1166,3383639),(1167,3449175),(1168,63478344683899245345852054069737914412),(1169,230905831325788),(1170,8389402701),(1171,140203907703006),(1172,1391644724209049638),(1173,572025879535648860),(1174,1396146674501730329),(1175,753700),(1176,3088725),(1177,128651249950725),(1178,1040455772024987687),(1179,8302007703607811686536),(1180,3448953),(1181,8523817054),(1182,3407993),(1183,28253716516),(1184,991252),(1185,991268),(1186,6308683801),(1187,3121202),(1188,210015244632155),(1189,1085495067438309552),(1190,139104932954331),(1191,139104597278877),(1192,139104597450971),(1193,28253585428),(1194,1067481769648562348),(1195,196820165550183),(1196,70126220762173494508462216),(1197,101166882226237),(1198,23891681387),(1199,986391685037899923),(1200,1139544862318485724),(1201,140203504943311),(1202,8120655897),(1203,1711554783766872093),(1204,884761),(1205,22952075358),(1206,9298167941526634250437),(1207,1941625),(1208,22817767449),(1209,123159933067357),(1210,59380540563497),(1211,188021186420761),(1212,102265051635863),(1213,3416114),(1214,3416123),(1215,8892389116999288766630),(1216,991291),(1217,3088434),(1218,2785305),(1219,69827109412967),(1220,170428060852246),(1221,1080966173539803194),(1222,1396146674501730326),(1223,9408956492909703970936),(1224,23891632205),(1225,1612345296145539113),(1226,67707852614097526162882696),(1227,22012256264),(1228,13208440772759499759657),(1229,210015244632161),(1230,72544035516921254400467002),(1231,138553499295917),(1232,208915598630972),(1233,196821105074279),(1234,27649736740),(1235,66526762287160),(1236,579423041849166354041907200154),(1237,1139544861244612796),(1238,8781690634857772146851),(1239,8389492833),(1240,67103463608383188885553298),(1241,74054897792164145543757970),(1242,93094003481842737564024886),(1243,102265856147493),(1244,1121530463808970936),(1245,1220644),(1246,3088476),(1247,572019282264465502),(1248,17114579055),(1249,68726725247026),(1250,8080624266071344644251),(1251,1720444884228071518),(1252,8120926264),(1253,130307161989326),(1254,139103322218668),(1255,1585320401323122768),(1256,188025011920918),(1257,188025011970070),(1258,188022797033497),(1259,51683220971545),(1260,9187518980837935972488),(1261,180327491051590),(1262,2793783),(1263,1585329197751713884),(1264,1387139474911428633),(1265,230905965559902),(1266,9372081028507650277600),(1267,1053963822665654466),(1268,9372026982013317652592),(1269,69826236997735),(1270,23891640361),(1271,1103512766160625887),(1272,3121505),(1273,8818115693112499880028),(1274,563016481123303480),(1275,69826371108914),(1276,11363613217159536590877),(1277,563016481458847800),(1278,208915598639163),(1279,23891779697),(1280,195720653922345),(1281,70730351788226115544768659),(1282,1711436585461702748),(1283,75264672225069206941171920),(1284,60480052510790),(1285,7382818910),(1286,14832050232),(1287,28186763358),(1288,8302025745497803276447),(1289,991324),(1290,1544767111539646486),(1291,3416172),(1292,69826572509278),(1293,12102199151416395432060),(1294,22817808475),(1295,25637544063),(1296,8781695141208057520291),(1297,596759038581902315398909116508),(1298,1121528264248836281),(1299,69827377815649),(1300,188573156950054),(1301,140203907670238),(1302,1039940665730122128776082448434),(1303,140203505017054),(1304,2916589),(1305,1657393389933281360),(1306,7584178268),(1307,1099002567986733239),(1308,1085498367650144337),(1309,4612194985665668808784),(1310,8389533788),(1311,1139543212782231701),(1312,63476206430595198173216915),(1313,9335137999664952705249),(1314,7382818875),(1315,139104597278907),(1316,8892402629996522873008),(1317,12483739699),(1318,753705),(1319,753714),(1320,139104932954332),(1321,76776087785534671074099326),(1322,139104597401820),(1323,8892393620596768391344),(1324,9335151501666667946194),(1325,131957302050973),(1326,1414163272303042586),(1327,1711436585126076507),(1328,1269909),(1329,139104932954299),(1330,210015244525599),(1331,115463853326510728799469615),(1332,1013413282600845465),(1333,1067481766225600674),(1334,8892344075504718553248),(1335,71939757236704607144108230),(1336,1062978720179642575),(1337,1085497268139319472),(1338,1085495068512084144),(1339,846777896827855001),(1340,1117016417545978064),(1341,25636626523),(1342,28186763355),(1343,69827109281848),(1344,1139544861244612795),(1345,837753097467387927),(1346,14020606488585171869788),(1347,1144042956669296749),(1348,1603421121025130621),(1349,8634085152667758051421),(1350,76473598080719780161757392),(1351,1085470876638748832),(1352,8818561578617231671459),(1353,1053942376752324662),(1354,1396148323836420134),(1355,139653010899039),(1356,100066833408057),(1357,8120655928),(1358,991282),(1359,2891826),(1360,3137586),(1361,139650460008569),(1362,186923487027225),(1363,8120582185),(1364,8120655913),(1365,27984879671),(1366,22817808461),(1367,8523595826),(1368,120960977617055),(1369,1121530463204597913),(1370,3121244),(1371,69825498693723),(1372,12618653910390977314841),(1373,3137595),(1374,990912328639266975),(1375,8523595835),(1376,25233924137),(1377,753723),(1378,8634085102639039438944),(1379,1139547610090717362),(1380,1008927827197264061),(1381,106394327247843223942168600),(1382,14499577742229806120964),(1383,1085496718383702214),(1384,1139544861915447452),(1385,68727597391913),(1386,180325276000281),(1387,6308806711),(1388,169328750559261),(1389,69826371108923),(1390,22817767453),(1391,22817808413),(1392,72846488553443372559523998),(1393,139104597270685),(1394,136901613240344),(1395,1071986469458731178),(1396,927837191354384408),(1397,2785299),(1398,8389533746),(1399,25703579689),(1400,999920078253867035),(1401,8302034753246813462683),(1402,9187550532427431878822),(1403,409636),(1404,7248166953),(1405,8855491120847215517792),(1406,414364154825424916),(1407,483348),(1408,8523620402),(1409,71032693923596414051778719),(1410,1013413282063917209),(1411,8389361723),(1412,8389402683),(1413,1099007515789025443),(1414,210015244656687),(1415,8523669583),(1416,2940978),(1417,8781713157803979784364),(1418,8892393622247847977167),(1419,1099002568590680211),(1420,8523726898),(1421,1585388572453380190),(1422,208915598811195),(1423,927843789497942074),(1424,71335294344902343740719266),(1425,194072191795292),(1426,9335110969269954257083),(1427,195720653676585),(1428,409641),(1429,483369),(1430,8120631337),(1431,1116999371491393682),(1432,210015244656747),(1433,2801671),(1434,202317723713553),(1435,42207857228854686786719669206484738194),(1436,3448868),(1437,62129588027433),(1438,231454781825065),(1439,139104932921528),(1440,1085497268072218793),(1441,72543851211630997027774617),(1442,927841590474686518),(1443,409625),(1444,1720444883959636011),(1445,9335124487216131555484),(1446,8389533755),(1447,3448940),(1448,1144052860462121086),(1449,25703719025),(1450,7382859879),(1451,69827377897575),(1452,8265069193209423577184),(1453,594267438519785093171243270164),(1454,208915598762081),(1455,23891779661),(1456,210015244607591),(1457,1144040757645918316),(1458,2547762),(1459,3121260),(1460,2066283061725316169748),(1461,8855450587357031022752),(1462,23891640365),(1463,210015244656743),(1464,335892),(1465,7248552027),(1466,8855310942778535420013),(1467,335897),(1468,6174425113),(1469,8781695141208057569449),(1470,9187491959788853690504),(1471,38486598369305),(1472,1121530462130741401),(1473,8486511180289757937703),(1474,1139544862318362811),(1475,1139544862318403771),(1476,140203907621071),(1477,22818037837),(1478,27985920182),(1479,12684927138),(1480,208915598770235),(1481,130306960498860),(1482,999920078253432979),(1483,9372026984762365657270),(1484,7584178226),(1485,62129588101175),(1486,188023401013273),(1487,188022797033503),(1488,1531360774919520310),(1489,8120631351),(1490,27984699413),(1491,7870515798429806254981881165643780),(1492,8781695141206715383966),(1493,1630365194897940554),(1494,1121530463808577705),(1495,1117015867520909405),(1496,1085498367919587497),(1497,65288783480752204265234568),(1498,1085496718383702087),(1499,69826371182683),(1500,139101912670395),(1501,13691756731),(1502,30790016974873),(1503,76473450421188901557723293),(1504,2924887),(1505,486421748796244009),(1506,6510305360),(1507,62129789829217),(1508,123709890977964),(1509,68726389743710),(1510,71939757254709658328064167),(1511,8781708649256550088871),(1512,1058466322579816604),(1513,71032583247640519694049452),(1514,8523224525002509721750),(1515,14027382978),(1516,127008827957394),(1517,8707921669112951423148),(1518,1085498917339250839),(1519,1076489519061254295),(1520,1144027566728003710),(1521,1144037463138041982),(1522,139104060408012),(1523,1040432131183288470),(1524,114857324944418279247003774),(1525,1715904447336824858),(1526,68726724976666),(1527,1040456320707346486),(1528,100066833784994),(1529,6912868402),(1530,1135033564565127261),(1531,8265015132419829768285),(1532,5152326321881675633144492010725549),(1533,1117015861414002783),(1534,1531363526316114045),(1535,69826572542049),(1536,131956831289415),(1537,1099005316765728931),(1538,1144046261780742239),(1539,1035951068121186399),(1540,519972560238908388504983342362098741067780),(1541,1144052858850607199),(1542,9408830389920309264538),(1543,128654135607388),(1544,195728774594685),(1545,1144014369366941753),(1546,8855274894738653503546),(1547,120960977551519),(1548,129758144512175),(1549,113262248353950),(1550,69827377848423),(1551,138554573144173),(1552,108314378879131),(1553,9372081028507650277502),(1554,1144042963245973629),(1555,120410684645538),(1556,1711499815500619836),(1557,9298276034515498426488),(1558,1144037459111157873),(1559,1144052859925168254),(1560,120410684907682),(1561,12618410716013783662650),(1562,1396254435165012092),(1563,9372063014105919062136),(1564,139104060408019),(1565,628946084140266739667870007454),(1566,13208377722364716572713),(1567,1603421122233090161),(1568,8117553783566612283539),(1569,1053944575775580218),(1570,1062952877897916580),(1571,1080992568865448047),(1572,7600896323567142273179),(1573,1540369626461864030),(1574,589330793994154389098380648603),(1575,1062978718233108643),(1577,8855256880340144021558),(1578,14020606462192799055964),(1579,68310876628332994337489059),(1580,186933889400956),(1581,100065759666233),(1582,1062978719843958959),(1583,1135033564967780445),(1584,589329282504779927391449628818),(1585,1116992771199557683),(1586,991261),(1587,196819494035497),(1588,12618626872300136022071),(1589,12618608857901358104631),(1590,8670983145520625238223),(1591,837767947787419803),(1592,72846599224911064077140128),(1593,1144050659827318879),(1594,1135030263882686522),(1595,8855491099959246184554),(1596,1080966176425631856),(1597,13577366650333441122352),(1598,1135039062526001245),(1599,76776087785532469634416786),(1600,186934023618686),(1601,9372081028500267327595),(1602,628946084140266739667064602770),(1603,62129588068393),(1604,138549740404773),(1605,13135162744458602962995),(1606,139104060407995),(1607,1540359730857066590),(1608,1139547610761887932),(1609,8633895965198249607228),(1610,76171182081783400881848414),(1611,8191340772507713495197),(1612,128654135984234),(1613,1053965466496483421),(1614,9298240005718076809340),(1615,1008906380478488630),(1616,1013432526403297454),(1617,9372026984762365960366),(1618,67103463590368790980288686),(1619,886435798553740825156054212704),(1620,15238064573649255194718),(1621,4259959618611834842890099493707979842872459268),(1622,8191345281054673428652),(1623,9408924974858400030896),(1624,67103463608385938268840115),(1625,140203907571919),(1626,1720507014756221055),(1627,172631714652202),(1629,873798943896707223),(1630,14315236402282276978692),(1631,70730462473201304254800026),(1632,8634112156673470488634),(1633,76473229060259466683310252),(1634,24025817095),(1635,27985420365),(1636,8892389113150192591044),(1637,72846451650958474199302349),(1638,927837192025522216),(1639,8707709976289488486521),(1640,72846488553452171605598395),(1641,1810553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2194786,get4 s2194786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2194786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122458a8ae1001d 0xfcc07e8bd095c3 0x1a207ec3bf07ea 0x2b842fc81330dc6) (w 0x1a2c3358cc70cfa 0x1c4c3a387750fb2 0x1b5445486d711a6 0x2e5408486d5120a)) (q (w 0x10b46648bc900c2 0x24825cacbdb0142 0x24862db85b303ca 0x2fdc244823311c5) (w 0x24841fe8c7501fa 0x1b5446988a9172a 0xc745ed842d0dae 0x13d207ec5930d72))) (q (q (w 0x284c03083710212 0x1cbc26085531992 0xdc64a181e30f22 0x1fec5568c6509e9) (w 0x1cbc260855306e2 0x12340f188b30f22 0x250c2c986d711ce 0x3f618e80a101fa)) (q (w 0x3f20adcbc902b5 0x78c65540fd92de 0x1ffc33e8943091a 0x22cc3c287550e46) (w 0x2d7c36a88a911a6 0x239c43686d711ce 0x2d84406431d8dae 0x1b5418e88a9100a)))) (q (q (q (w 0xd4a07ec0fd0b26 0x176c19485ff0722 0x17e4190888b046e 0x1b4218ec3bb02e6) (w 0xb440e7895f02f6 0xdc666884bd044e 0x2b840a08c7109a5 0x1e1c2c286d103ae)) (q (w 0xe466688bc917a6 0x168c27ac6f70b9d 0xeec2fc80690a4e 0x24942048ab50cd6) (w 0xe4221cc4390876 0x56c301437186e2 0x1fe41b8856909f6 0x1d74395842d0872))) (q (q (w 0x3f440b88030f1a 0x4ec57580f882b7 0x19b430686510556 0x13043ae83db063a) (w 0x17e430c8233058a 0x2bdc3c683bb0e56 0x8cc16285b7081e 0x1f7c11989470fbe)) (q (w 0x19ac2798b6681f3 0x205c401815b01f2 0x13845aa40f981fa 0x109c411866a8277) (w 0x3f407c8c2a82b7 0x3f61da8cca81f3 0x250c4458255078d 0xc7636b86d51166))))) (q (q (q (q (w 0x247c4b543718b26 0xca418743918df2 0xd4c4bd82370bc6 0x5cc2fc85fd0642) (w 0x12445af866b0776 0x25aa187c8e711a6 0x205c356830f0cf6 0x1cac3ae878d1006)) (q (w 0x130407c83db06e2 0x204197834486a7 0x3e449d4345810e 0x10e444488168873) (w 0x333a07cc0f906a6 0x330c16b8227039e 0x20c234435389ee 0x8842bb4439810e))) (q (q (w 0x2b34509446996b2 0x123446f81e3104e 0x3134234843b1286 0x199428783950a4e) (w 0x331436b88e70042 0x1a242c986dd10be 0xd841db84f707ea 0x8621683f306ba)) (q (w 0x14c423d813f1891 0x1840f488410ace 0x2c541a983f50242 0x25842e3857f0b02) (w 0x48627b841701fa 0x1b7442f802111d5 0x8cc3eb40218b26 0x334c61c802083d3)))) (q (q (q (w 0x86216812109ee 0x3f620b80fd17c9 0x8627b8021180e 0xb042bf8b15076d) (w 0x8425e412192a2 0x13dc090402181f2 0x143c20b88450836 0xd7427b8be48243)) (q (w 0x8407e8bfa86a7 0x1732010c0f909ee 0x164c36a88a90242 0x13441b988c281fb) (w 0x8ac2bf85c70aee 0x22a42e6850f12a2 0x13dc07e85930daa 0x3f601080f9097a))) (q (q (w 0x1742090c22b0aed 0x3f440180210722 0x2efc4858c8c8043 0xe4607c8cd301fb) (w 0x4dc23383ad0241 0x1f6a090c40b0ea2 0xe442c986d712fa 0x1f6209bc9870042)) (q (w 0x4de1c881371302 0xe462168ca90da9 0x2ee411083b50aed 0x112422685c7056a) (w 0x88409087f28443 0x143c29185210b46 0x12342e684db09ca 0x1a5c1c887ff1322)))))) (q (q (q (q (q (w 0x1b5436f88e71152 0x334c2c9842d0dae 0x17344be8cc08243 0x164c36b86d51152) (w 0x12f409b8121085a 0x11aa090c02101f2 0x200c1fe841717f6 0x4dc07e80f8826f)) (q (w 0x2d8207cc0f90242 0x202c40182331542 0x8409080f90fbe 0x10b40e4850681f3) (w 0x202c401851d01f2 0x2d62010c0210242 0xeb45f940f98022 0x317416e8c4881fb))) (q (q (w 0x171c1fc8abd0566 0x15fc27b8b1506a6 0x9a2090c9510b02 0x158c1d541378c8a) (w 0xfcc4e283f68393 0xd540e483868443 0x105c57983f48393 0x105c2e385691216)) (q (w 0x15a4093890a8567 0xd4e12382bc824f 0x2b821c8c9391031 0xaf40a280ff0c06) (w 0x1a2436781d7048e 0x160415943ab8f0e 0x284c40c440b9356 0x15a61fe802108d3)))) (q (q (q (w 0x2eec36784f90c85 0x2d443c383ab0d12 0x14a21d5c0210ad2 0x1f8c40d881907fa) (w 0x29e227cc0210756 0x1f8c403823301fa 0x3f627c80210756 0x3f43fe840908d1)) (q (w 0x1eb207ec0211036 0xed423d815f12ca 0xacc16a88c30fc6 0x25442c08819082e) (w 0x1ff207ec02101fa 0x201c40c80fd00a2 0x15fc60c40518042 0x2064388880681fb))) (q (q (w 0x860108051085a 0x162028c2811311 0x104a02cc3bd077e 0x1fda026c04d0d1a) (w 0x8425c42b396ae 0x7cc0f781b08043 0xeae082807483df 0x25c2209c1cf12bd)) (q (w 0x7f42ac44698ce2 0x217c36185170936 0x13e61de86f483fb 0x134c268816d0e79) (w 0x57423d45298912 0x178e22584190ad3 0x26a22fec9c111d5 0x1f622ffcc490022))))) (q (q (q (q (w 0x326c406461992d6 0x1274133888a8c87 0xd161a2878084cf 0xbc458f8aab1689) (w 0x32cc36b82ed05de 0x8417380210b26 0x1f8436387d08d1b 0x1ae6659874c8d5b)) (q (w 0x2f0a363c6031629 0x1ae2368c239058a 0x8434682f105de 0x1ae61bb83fa8d1b) (w 0x11ec09f811d1891 0x244462a46f587ea 0x1cf64c585b28e23 0x182a3c0c2ef11dd))) (q (q (w 0x50a305cc1f07fa 0x2aac3e6414386ba 0x340078b749047 0x5040a480ea90db) (w 0x238e1b087049113 0x2d1208ec11d0441 0x8541788b1f0be2 0x12e634684b88be3)) (q (w 0xfca346c3610dd1 0x152a477cbc91606 0x1d22a5c07900ee 0x24861d383a30636) (w 0x541af810707f5 0xe8c41a410780f2 0xe8c1fb435f87e6 0x176420b835e924b)))) (q (q (q (w 0x22f4492883486bf 0xd7c2c083bf1356 0xd7e20b85d90a96 0x270a2a5c3a306cd) (w 0xbc43a649258812 0x50c382493985de 0x24920a1c58507d6 0x13fc62749658472)) (q (w 0x1e5a4c3c84507d6 0x2c444c947978466 0xc424d4c2391313 0x132188c7c909c2) (w 0x150c49c404d822e 0x4409d86cc822f 0x1e0415a800f001a 0xc44402413b85e2))) (q (q (w 0x4ea188c7d90ffe 0x176429d850f1966 0x27163478c0e8277 0x216437682530b69) (w 0x136c608885b0bba 0xff423d83070aee 0x12e41d984b7138a 0x1bec2e78a88938b)) (q (w 0x23ac354885f11ce 0x206c1bd8a449513 0x271609d89c50fc2 0x2b86270823310b5) (w 0x2bae3ec87ff100a 0x26a43e549c5938a 0x330428e832f0f72 0x26a435588ea9353))))))) (q (q (q (q (q (q (w 0x2b8436646ab91fe 0x1e4c007800d0022 0x26a617482eb163e 0xc464d486ab0621) (w 0x1361e1804d078d 0x2d5445984e309ca 0x1cbc3c888eb0d52 0x11741ed8a89101a)) (q (w 0x4ec18889c50a1e 0xc4657584b9096e 0x2122026c8b30099 0x309460e87f50c86) (w 0x26a609d83110d57 0x206c1bd8c0b1415 0x4ee188813b1352 0x1ffc40284e1135d))) (q (q (w 0x4ee188813b0fe6 0xc463eb8c751091 0x4ec49384b70122 0x106405949a98972) (w 0x3ac07684790186 0x12dc022815f07a6 0x2cac3cc49c58526 0x2b861198b469513)) (q (w 0x2bae4e284b71512 0xf4c07581491765 0x114579c29f02be 0x2d1c5444b15896e) (w 0x2bac5258b15096e 0xf4c0754a898972 0x1e7405b8ae502be 0x1aa435383cf1326)))) (q (q (q (w 0x224418786610cf6 0x1dd43d88747065e 0x1141ed8a890e26 0xc3e25c84c1096e) (w 0x28b2353c23916fd 0x15fc119885b0c1a 0x1dee1e9877a8e8f 0xc3e09d830f1351)) (q (w 0x2bda448c9c51629 0x12dc4c9cc890466 0xc3e18784b90fc2 0x1f8c25b8b2b0f81) (w 0x12e409d8927061e 0x187444887a2861f 0x12e425b87b70122 0x249c3ec82c50466))) (q (q (w 0x4ee18788050276 0x2d5c63e8c0508d5 0x78c036430f8b96 0x2204248848d11d6) (w 0x10dc330865f11ce 0x21dc50d866f0866 0x1d84397832f075e 0x1b63fd88130f22)) (q (w 0x8820f1cc150fc5 0x17c1ae841511de 0x27fc00c443380ba 0x44007800d0d36) (w 0x19ea448c2f10be2 0x1e9c3e689771046 0x26a63ee88ef9802 0x27166118b5713d1))))) (q (q (q (q (w 0x1aa427584e90099 0x1fda026c8eb16aa 0x26be5298b57135e 0xee24f4c0c9014d) (w 0x3c4324a1b86e6 0x311c288880e90cb 0x13e4083831e945b 0x2b9609d84ba9513)) (q (w 0xc3c575ca3d1029 0xe142864b4780da 0xff409d8b4696a3 0x2d864b887aa96b3) (w 0x193c5b0891703c5 0x3bc24d86a91166 0x29bc63f80a70a1e 0x221c0c1827504ee))) (q (q (w 0x7dc0f78339018e 0xba41868a8905d6 0x11cc0218059016a 0x8942d4877b08e2) (w 0x4ec5ac8bc90832 0x12e4572829707fa 0x6440e68c5684ef 0x16241df83bd18fe)) (q (w 0x145402641cd8b0a 0x1cbc3c888131036 0x6c4104854e88e3 0x14a40b584d70746) (w 0x270a0b3c16d02ce 0x134409416d9496 0x136c0b6872f0f22 0xfac63f850f189e)))) (q (q (q (w 0xf6c1df83bd0286 0x50e5e4845d07fa 0x7bc60c81670341 0x11cc021830d03ee) (w 0x8942c585a907a6 0x59e25c813b1792 0x5b640985151035 0xc340f782110341)) (q (w 0x16a41e984730086 0x8940a181670912 0x2d645e4813b0972 0x2b9414e8ae504ee) (w 0x26bc64e41438972 0x59e09d8c1f14a6 0x17fc2c581070915 0x7bc17582750322))) (q (q (w 0x16423982e9061a 0x8943bd88950086 0xa5c20c84151792 0x59c09d84b90976) (w 0x292c4e18470820f 0x307c0b3845d020e 0x4ec1ed83fd0286 0x31f41878c2c820f)) (q (w 0x1bd20a1cb4700da 0x10cc63683b905d2 0x50c14b877b00b2 0x11ea0b3c4b90276) (w 0x26a45f9815f075a 0x11742388a4b15da 0x64609d83db0286 0x50a0d0c97d026d)))))) (q (q (q (q (q (w 0xc8c08341b18276 0x2b940b38433020f 0x7345e441ef8362 0x2b9409d816703de) (w 0x271423841678362 0x4ec1ed8167039b 0x20520b3c1b108ba 0xb141198aed0e8e)) (q (w 0x73423881e303df 0x6c422e8167039b 0x41a0b3c13b07b6 0x4ec0a18191082a) (w 0x11740e6410782ce 0x4ec1ed81070286 0x50e52287dc820f 0x2d520b3c60d0d41))) (q (q (w 0x1764287814309ce 0x1320a1c1070276 0x204c036845d1382 0xf6c0a1872f0f22) (w 0x2eca083c1070276 0x57c14f8b6b00f2 0x34092414387a6 0x2d344004125800e)) (q (w 0x41c40287d90276 0xbb413e87c8820f 0x88209dc7b70e76 0x10d443b4191982e) (w 0x29620e6c7d70363 0x1f5a02cc77b00b2 0x9d65f180911092 0x282213bca4d0f81)))) (q (q (q (w 0x258419784351982 0x9d404883fd0fae 0x41c2c684bb17c6 0x49c52842758972) (w 0x12ec13a840b082e 0x2002093c1070972 0x41c2c6812712a2 0x300430841278972)) (q (w 0x1f741198275980a 0x16620b805887d7 0x49c25b829707d6 0x49e25c81070b1a) (w 0x19721f5c2331675 0x2443ec440b8b1a 0x49c2a984ba88e7 0x136c5168b548917))) (q (q (w 0x154c2c6894d0cba 0x153e25c81070a53 0x197426d8c47178d 0x1fcc2a9858d129a) (w 0x41c2a785ff900e 0xa5c02c84b9024e 0x12e4083858d0916 0x16344a884ba80b3)) (q (w 0x9d2093c4b9020e 0x9d42ff8a4b0a52 0x41c25c8127096e 0x88202cc0591496) (w 0x230c434837f1422 0x8864d5841715c6 0x16413ac41714a2 0x16625c81070b1a))))) (q (q (q (q (w 0x122e5288a5b0321 0x2542294c9950b51 0xff4527454f8b1a 0x20d41d1848b0bff) (w 0x1634176865d1496 0x12dc02c81070bb2 0x170202cc4b9024e 0x312a083c4170442)) (q (w 0x298407141279816 0x302c13e88c48443 0x1d843c887d10f7e 0x1e72245ca4b0e5e) (w 0x292c04889b70c7e 0x1a861be857a8cbb 0x1bd609781290619 0x10aa350c3850d41))) (q (q (w 0x197237ac6a10dea 0x21243e9473b853e 0x1d8618887e28e8f 0x1bd411584730122) (w 0xa74149873a906b 0xff402c883504f6 0x20d6605846a8e77 0x8cc1628beb13f9)) (q (w 0x1f8a188c31101de 0xc4641a83111586 0x184241ac23316f1 0x8cc19784091816) (w 0x16041fa831118ea 0xc4602c873b0b4e 0x25ec51186f70bd1 0x11cc60382330456)))) (q (q (q (w 0x1f64402880718be 0x28e2188c0590622 0x23ac5f9848d0a1e 0x1aa42f4c60110b2) (w 0x1f5c3f981e912fa 0x1972188c0590622 0x1c02245c48b0812 0x1ed43e38b831252)) (q (w 0x11cc24587fb0fae 0x9ec14e8293053e 0x8cc49243118622 0xc3c40a84e708e7) (w 0x2b4484430f83c6 0x1e9c62a82c504fe 0xc3a245ca4b0f9a 0x302c56d430f8622))) (q (q (w 0xc3c3f0816d1036 0x11cc3ec416d8622 0xc44402880109ce 0xacc3fe416d82da) (w 0x5b4159c7fb0fe6 0xddc2cd416d8622 0x444d9854b00ba 0xbc4187c581001a)) (q (w 0x14ec49383119966 0x2262239c16d0bb2 0x3458f86370e02 0xa743c082f10be2) (w 0x11cc2d3827b05da 0x1642ec8cb30a76 0x1b4402447382da 0xfec1d185f080db)))))))) (q (q (q (q (q (q (q (w 0xbb4326891701de 0x1642d385810bb2 0x16d42738c7c8b37 0xb142cd86e50b6e) (w 0x1f5a2cdc16d08e6 0x11cc2cd898b124a 0x166e0b682ed1496 0x6243cc82c50d75)) (q (w 0x191c09d89b5152a 0x122c48886eb0c76 0x1ed209dc99d1496 0x102464f84e70da2) (w 0xa7c4ce813b18fa 0x11cc2cd827b053a 0x11cc036816d05da 0x4ee58885e880db))) (q (q (w 0x1eb43e9832f0d4d 0xc340fa847482db 0x6ec0b28b8f02fe 0x4ea239c22b0372) (w 0x18743d144758466 0xb1423984750f6e 0x16b41e980430466 0x1ec2245c06d00b2)) (q (w 0x1e74239859b96ee 0x16b41e980430916 0x1e8a245c06d00b2 0x1e722f4c7b716ee) (w 0x17a22f8c7b116ee 0xa7414f8a4b0276 0x122e02c848b0526 0xff40b3ca4b02cd)))) (q (q (q (w 0xe8c1ce85e30322 0x5b42ec82ef1122 0xf4c4d48b5709ce 0x292c57689a882db) (w 0x1640b685ad053e 0x27120b6c06d0916 0x5b444d82ed03de 0x22da0b6c48b00b2)) (q (w 0xa7c2d641ef84fe 0x241c2da45e387a6 0x1e8c27382c5130a 0x178c245816d1002) (w 0x2d520b6c05900da 0x262c0f185d90a1e 0x5b6245816d0fb2 0xbb42878a4b0d91))) (q (q (w 0x11d423841e38bb2 0x117402c83db03c6 0x5b440287e100da 0x5b615085a680db) (w 0x16b20f1c4db0aad 0xf4c14344758542 0x122e1e98474850f 0x25c230ec6450851)) (q (w 0x2d942144647920e 0x1a9e14f83d68cbb 0x1aee2bd8a73076d 0x1b4640388b50ff9) (w 0x1c062d286a70b4d 0x1cee036858d00b2 0x1b439d858d04e9 0x9d6368881480db))))) (q (q (q (q (w 0x2ae2368cc6b0f91 0x141a39dc7a7180a 0xbb43e74849886a 0x29941e68819017e) (w 0x221e37b867b086e 0x31ba448c1f71725 0xe9419b413f827e 0x22de24289ac9133)) (q (w 0xb02091c1230d11 0x125c51649078a06 0x1ae119806a9253 0x21b24cac3ff139d) (w 0x75c41f486d8022 0x31e00880c6907f 0x13324cecb150bc5 0x41452044cd80b6))) (q (q (w 0x101e13f84069353 0x9ac05f80bd0315 0x30641bc83648317 0x12bc04d820d09b2) (w 0x1204227814d0116 0x26b629e85d90896 0x20fa494c5531251 0x8c40f7483f848e)) (q (w 0x26be1638ba683df 0x2042152c4df0549 0x1f3a4d9c2330276 0x206424d82ed031a) (w 0x2db228bcb0d0a2e 0x145c41349b589d6 0x19ec37b88871126 0x2b7228bc75d0f1a)))) (q (q (q (w 0x2ab44da85fb159a 0x25f43548517110f 0x241434d866d1366 0x1fe4401878d0e56) (w 0x145e03687df00b2 0x1a6c09d89ff1021 0x8cc40188171116 0x2eac35a86009367)) (q (w 0x200c1af880b1252 0x26143d446b59022 0xd2435a84331686 0x4ec083858107e6) (w 0x26cc20b89050cda 0x1f7c119880300b2 0xb0a02cc51700da 0x5c125413b8466))) (q (q (w 0x12dc0b6424b802a 0x136c528416d8b1a 0x19ec473848d07fa 0x1f8a28bc96b08d6) (w 0x10b409d41cd839a 0x11541778b1e8277 0x153c09d876108a6 0x1d8658487808d6b)) (q (w 0x1d863b082ef01f1 0x1d824d2c9051349 0x114c22a842d0a2e 0x1f7443b87d68a2f) (w 0x145e35a842d0a2e 0x1ad409d81cd0fb9 0x25720e6c0590a2e 0xad228bc9050d36)))))) (q (q (q (q (q (w 0x1ad6229845505de 0x1ad43b0cabf100d 0x16421681cd0fb2 0x15e44e58572839b) (w 0x29d40a684588d6b 0x11cc00d49b38456 0x10b41614473853a 0x27061198059136b)) (q (w 0xcbc30882e91495 0x113421689c1163e 0x270602c81cd0892 0x10b44e087610fb1) (w 0x73602c81cd0896 0x7343ef813b1005 0x136c2b9405980b2 0x1d864f889de8277))) (q (q (w 0x2aba08bc1170bb1 0xf4c5d949c18472 0x272e62987d0938b 0x1b1e1b08c970d8d) (w 0x10745dc890b0b85 0x2d424e7cb850836 0xd8c65249f1933e 0x239c459888693ff)) (q (w 0x28461988498910f 0x288e6348c3d0f31 0x14362868b5110d5 0x174e21a8c470ba5) (w 0x101a353c6a70b49 0x8c44ea867b0c72 0x302c43b8812880f 0x23e2435c2b3100a)))) (q (q (q (w 0x139c4924a2d8df2 0x289c40087c90462 0x164402c82e104ea 0x102c159886b0812) (w 0xace2c8805905ce 0x21ae21a88f10ba5 0xff416a830d029e 0x1cea478c58d148e)) (q (w 0xf9c0678ba11446 0x21ac37c8671123e 0xa7c14e84350ba6 0x1be448f86d0819f) (w 0x23c414f85d3019e 0x163452383fd086a 0xb841fe82b304ea 0x291c4a6884503e2))) (q (q (w 0x33e2c6859100b2 0x1df43fb874f0099 0x16bc06787f30e36 0xacc4f282b307b6) (w 0x1362c8805905ce 0x33e2c882e100b1 0x12dc287813b0919 0x23f450588e70456)) (q (w 0x49e60581270cf6 0x4ee5e5843504ed 0x153c093840911b2 0x9a213ac04d019e) (w 0x23643da8b8304fa 0x1f1c118897b0c8a 0x9d602680cf04ea 0x201c3e482311601))))) (q (q (q (q (w 0xedc2bd42b38fe6 0x1b1c5e9805f09f6 0x12dc14e89b30dea 0x4ea2bdc54f0456) (w 0x16042bd81270812 0x33c15982750afe 0x164402c804d0a9e 0x9f44bd81368277)) (q (w 0x1f1c3da8b830462 0x15fc2c0857b0276 0x13406782b304ea 0xd3209bc59100b2) (w 0x1aac3fd413b950e 0x1024513813a84eb 0x153c0678275024e 0x1f22067c137009a))) (q (q (w 0x1384492823105c2 0x33c3f987ff100a 0x153c2c88059026e 0x164402c82e7009a) (w 0x33e48485b6809b 0xde01b803904f1 0x602093c1f70a19 0x4ac05a413783e6)) (q (w 0x1f2c26e87cc8257 0xfec4f383f48277 0x1fdc4ae87f48303 0x1eac5bb87be83e7) (w 0xace65387f284eb 0x2782106c20d0579 0x1e1441e450d84fe 0x2c422bdc7230eaa)))) (q (q (q (w 0x174e3e987630462 0x27fa036c2e700d9 0x2012355c07700f2 0x272c3e4447188e2) (w 0x248418f471b8fa6 0x1054191870509f2 0x31fc24383630d12 0x13e65e48bd2863f)) (q (w 0xc7c007883f1831 0x1cee3c38c6d17a6 0x1d8e3d18b570f4d 0x1d8a029c23100a5) (w 0x2d8c23d815f01ae 0x21ec26d850f073a 0xb8c0638361166e 0x1224170871b05ca))) (q (q (w 0x11c43c3868918fe 0xf6c026845d1502 0x143c4958b62907b 0x20fe5fc88e309b6) (w 0x20fc2c28489063d 0x104c17282e3018e 0xff420a8bc91776 0xc7e1ed845d08e2)) (q (w 0x11c60268a81107a 0xa7c0af83d301cd 0xf4c5c084ba8913 0x8c442d483d8bc6) (w 0xb8438d8c1f107f 0x11c60268a8108e2 0x21ae0af83d308f1 0x23c65c084bb0b49))))))) (q (q (q (q (q (q (w 0x242614f815f1389 0x31a490c7030cf5 0x1134523892b85c6 0x271602684710892) (w 0x11344e284171255 0x73402684710892 0x2f2465644718b22 0x27160fa817e9257)) (q (w 0x272e5748b771999 0x10a266c4cd0c05 0x11ce25b84730916 0x2796224844d1395) (w 0xce40ae81c900c1 0x2845e48cad08f6 0x169a0e4c3b30582 0x8a45e4847b0616))) (q (q (w 0x201c19785d28617 0x147628e85e88673 0x17a4608882b0d35 0x8c40c480d88ba7) (w 0x2ec056827f007e 0xad45a28ccd01b3 0x2f2423d482b95d2 0x11242bc8229060e)) (q (w 0x35c3d249e78766 0xce42e9851d0f96 0x13340e489e681af 0x27941d980d70a5e) (w 0x11cc47e899d1396 0x2e1c17282e105c6 0x16440e68471009a 0x4ae095820c81af)))) (q (q (q (w 0x1ca0e4c2311541 0x11c6106895f048e 0x2f4a266c14108f9 0x32d24ffc05f082a) (w 0x143c0724a238df2 0x122e25b848a944f 0x288a18fc31f0e75 0xb9418f8c230c1a)) (q (w 0x11cc18fc71b0462 0x16342c0857f009a 0x13239dc0d705c2 0x16342c0857f063e) (w 0x326218fc0d705c2 0xce619c85d30a3a 0x13ec07e82e51055 0x267419c86c709f2))) (q (q (w 0x13439d88fd063e 0xb842c685810afe 0xcbc56b40d781ae 0xb8c15a8b4501fb) (w 0x35c2168449089a 0x16440e6804d05c2 0x134225806c81af 0xe4255406d81ae)) (q (w 0xe9c25540d7866e 0xe7c25241cd894e 0x10406b431f8746 0xaea020c4b5066e) (w 0x2ffc36940d789fa 0x120c1f786cf0032 0x2bec3fe42bb890a 0xe9e2a687568673))))) (q (q (q (q (w 0x147603687870575 0x3e43c986310031 0xcdc6308541001e 0x1b1e3c58c608ba7) (w 0x12ac25282130a99 0x1f045bb87ac8427 0x1e2e2c68a468e77 0x288e3fa85e71019)) (q (w 0x28e61de85d300d9 0x20a2520c2bb00d9 0x32144b68829866a 0x25b6520806d1862) (w 0xea4e7c58d139d 0xfd4081809f062a 0xec2554a4587e6 0x27cc2564a538072))) (q (q (w 0xec36d8409086a 0xfbc36786d30072 0x84a369c483090a 0x10741fd80d7062a) (w 0xef45638a45056e 0x92456340d794a6 0x84425749f3877e 0x321418a83a7042a)) (q (w 0x28dc15b83fb0816 0x27cc06b858d158e 0xef42058c8481af 0x13f206bc9f301ae) (w 0x75c2e482bd01fe 0x8461238b25130e 0x318215bc2150a99 0x84415b833705ca)))) (q (q (q (w 0x35c00b82471806 0x35e2c6806d13e6 0x147420d8a030575 0x35e03680d70902) (w 0x27c0458871094d 0xef41df8a528117 0x26a403885d28423 0x27c42158c19025a)) (q (w 0xfec1fa837706c6 0x20e215dc06d01ae 0xae42e9868913e2 0x35c15d8103020a) (w 0x1c451c42b980da 0x35c15c83bd077e 0xef41df8c8481af 0xb8c06b8c3a8573))) (q (q (w 0x306a06bc06d05ca 0x280a06bc0d705ca 0x147408282bb8d72 0x35c2c284811482) (w 0x32c403a40d780da 0x147661889f3158e 0x29c41b089f107e5 0x4144b645d380da)) (q (w 0x30c428e85d307f6 0xe7c3ab451d81ae 0x14741d1831f0ba7 0x35c03d806d05c2) (w 0x1ae60e582bc8a3b 0x91c20d88451772 0xe8c1cf88b69073 0x1e2c1f68838873f)))))) (q (q (q (q (q (w 0x25b628e8247158e 0xce24c3c53f10f5 0x22a42e785d1086a 0x30bc64e85b30dca) (w 0xd844c349f3983e 0x144c0e485ce930f 0x327463e8643193e 0x261c0e4cc2f13e6)) (q (w 0x14744b682e100da 0x29ac531451d81ae 0x120403d8bb912be 0x4141fd878706ee) (w 0x1b4242848300ea 0x25b606b851d0b0a 0x10ac0ed812f12bd 0xddc4b6899f025f))) (q (q (w 0x1d4082878707f6 0x161424184850902 0x1b406b807b0a3a 0x76e172808a81af) (w 0x10ae06b806d0962 0x12941fd83350755 0x8442158535063e 0xeae03680d70962)) (q (w 0x16b415e822107ad 0x15e418383050602 0x5a45eb80450196 0x73425281930336) (w 0x91c21580790a6a 0x12c41d58013002e 0x1e1a065c06d01ae 0x4ba110c1050576)))) (q (q (q (w 0xfec4cf807b06aa 0x1b4c08287870442 0x32c2c284850902 0x1b406b84b1139e) (w 0x35e2c68a808197 0x11f2097c1db00d9 0x26a40a080b507a6 0x16c03b86ab00e2)) (q (w 0xd8c38241db89f2 0x224401342bb8e16 0xeae3c38413001a 0x15045ef84891395) (w 0x76c1d580b30576 0x27fc27c83b900b6 0x4bc25a80cb01ae 0x24244e540b380da))) (q (q (w 0x139c57785ce83b7 0x1b6c36786990a1e 0xef41df870b0032 0x1b409784b50166) (w 0x3182059c0cb01ae 0xcdc172800f0a82 0x1b40598013002e 0x4be03b808a8167)) (q (w 0x88401d8315194a 0x2cc03682110426 0x2f2462283a68577 0x14141fd83f5062a) (w 0x321425a817d01ae 0x30ec08182e10442 0x321449581c705a2 0x141425a822102fa))))) (q (q (q (q (w 0x35c059806d0576 0x2cc03682b90196 0xa7402181b882fb 0x59415b84ae838f) (w 0x5c19b82e50332 0x2ce03680b302fa 0x5f60e784fb09a5 0x2b3c0be892b066d)) (q (w 0x4ba0bec4b10a56 0xb94008412f8962 0x8441108a53025e 0x32c059817d0962) (w 0xbfc15e412f80da 0x169c19b84ab02d2 0x3c08181810b02 0x4bc00b824710fa))) (q (q (w 0x1b405984b102fa 0x2f241f940b38196 0x14fc3468c31025f 0x18320bec98706c2) (w 0x666285849304aa 0x1d419a83230635 0xfcc1fd8415020a 0x956618806d063e)) (q (w 0xfec17083a30ba5 0x2844148c85020a 0x35c61882550a0a 0x32c059817d00f6) (w 0xe5c50340a180da 0x19a413a425587e6 0x64c1f983fd0573 0x307c0e6831f0bc6)))) (q (q (q (w 0x2cc06b817d0142 0x1eea15dc0cb00da 0xae2168c7a716ee 0x1e41fe82e11212) (w 0x2cc0be80d7183e 0xaec25a80450196 0x300c15d825500da 0x91c05980cb00da)) (q (w 0xd5448c42558142 0xfb45dd86b88573 0xaee12384151792 0x72c0fc81710929) (w 0x85c23d815d00c2 0x1b0c2ab8559075a 0x173c37c86fb0a16 0x144c64c41cb9776))) (q (q (w 0x307c168873b0396 0x242415d82b90a0a 0xa4282804505c2 0x5c12a858111b6) (w 0x5f403c80d70142 0x28603680cb0166 0x2f241f985810615 0xc7c2bc857103e2)) (q (w 0x28425885350766 0x286065806d0166 0x1140a180b513d1 0x4143c382e10832) (w 0x13d2059c07900ea 0x1b6c367870d0d62 0x2cc11083ef0032 0x161c2c2857f11b6))))))))) (q (q (q (q (q (q (q (q (w 0x28424084850906 0x2ce06580d700da 0x272a05ac53513cd 0x2d4110807300e2) (w 0x12c42d283d311b2 0x120c24284810166 0x32c050857f0b0a 0x83c25340a180da)) (q (w 0x81425340b38416 0x3452940b58412 0x11c2065c44d1942 0x13641f88363024e) (w 0x9e013854103aa 0x85406bc3370dcd 0xea42524127801e 0x1b40458143874a))) (q (q (w 0xb8c61d417d8142 0x1b405084490397 0x744170819e83f3 0x7e422c875f040b) (w 0x1b40be84b50142 0x11240cd81c882fb 0x2840be81cb03a2 0x1d5c0a1417d80da)) (q (w 0x30ec6518839074a 0x1e2c17082e307d2 0x5f6050806d02fa 0x24220e4c4490115) (w 0x9c02289cb05c2 0x102c22481c9096a 0x50c22c41c980da 0x9c25a82048397)))) (q (q (q (w 0xebc51d41f98816 0x143c204886d0032 0x26c3c98011001a 0x72c01381f901f2) (w 0x2840be840b0392 0x261c00741c980da 0x28403680270392 0x76a013c17d0816)) (q (w 0x49c46d8c27006a 0x1604036844905c2 0x1162093c3bf077a 0xefc093875b130e) (w 0x1b40be8027077a 0x9e050814d0142 0x50c171800f0195 0x9c258814308b2))) (q (q (w 0x2840a6806d0142 0x27545e0895c804f 0xfbc5f780190d96 0x29a065c4850906) (w 0x32c082800d0256 0x236c02289090192 0x284216844905c2 0x9c2c385850afe)) (q (w 0x29ac4af40a780da 0xff44f9894d05aa 0x2843af875b1882 0x9c24084850906) (w 0x2792053c06d014e 0x16941e988d905c6 0x12c4013857f0142 0x15fc380806d014e))))) (q (q (q (q (w 0x1b405384b1004e 0xb9c013c0a1029a 0x29e2998ba88143 0x294c25684810a99) (w 0xe601d803900e6 0x12aa064c54109b1 0x12d40cb8af510e2 0xc7c18a809e8197)) (q (w 0x65c14b878e824f 0x27e19b809e8257 0xfea0bec54116f5 0x29a0e4c143063e) (w 0x114c47b40a78962 0x114c22a80108397 0x7e6250827883b7 0x1d4a102c2431805))) (q (q (w 0x138440b420f862a 0x20a400842219016 0x121403842558906 0x319c3dc42b98906) (w 0x7d42ba42bb8ffe 0x1272113c2270376 0x121403942ff8306 0xb143ee430b8906)) (q (w 0x6ac3b643239026 0xd564b587f2866b 0x164a1d3c84f0f51 0x208c3ee43ab8d5a) (w 0x120425a817c8773 0xfa6017860882fb 0x2c7a1f6c2811041 0x2d1417383f18a8a)))) (q (q (q (w 0xfee22a8453131e 0xfea209caa91999 0x33321fdc2ef05da 0x642c688db07d6) (w 0x22439686cd014e 0xfec03680a1163e 0x3c0ed800d0076 0xfae22a845305de)) (q (w 0xfac3c98bf71479 0xfec03680a70032 0xbbc0ed800d001e 0x12ba0edc45308aa) (w 0xc544d843eb866e 0x2b7c10e43fb877a 0x26442ac81a503be 0x22cc473865509ba))) (q (q (w 0x1b743618b350dae 0x10dc5cf41a58b26 0x1b343c1801883bf 0x87607c8011001e) (w 0x106624281930399 0x84210ec00d0439 0x25743ed42119442 0x10de4828b1e8857)) (q (w 0x114e019802f0c09 0x11563eb8aab0f8d 0x24e41f8c3f11689 0xbb447b82e705e2) (w 0x209a238c2ef03b6 0x23440ef818d110e 0x224c41d86d71166 0x2cd436a891d10be)))))) (q (q (q (q (q (w 0x164c36e86c30a22 0x1be199806e831b 0xcce473895d0ffd 0x44662818d0d99) (w 0xad407c800f001a 0x7f40d2447d968a 0x1154468818d0276 0x22cc2a985111076)) (q (w 0x1b7442f8cc50dae 0xa040c5418d8b26 0x1c8c2ec850f1422 0xb9c3ed82390f0a) (w 0xccc0c682ed0f96 0xe2436a88330dae 0x164c36e885f08fa 0xbb417882e700b2))) (q (q (w 0x62e177847103b6 0x17620c6c3b91279 0x62c0c689510622 0x11c417682e700b2) (w 0x1f1a0c5c2ef03b6 0x2d7422a418d8bbe 0x8e43ed41a591a6 0x25ec0d281fd8f96)) (q (w 0x62c1d585930dae 0x1f3a0d2c2ed05ce 0x202c40884df12ca 0x1f7c51582ed102e) (w 0x6943fc82e700b2 0x17620c5c1db0316 0x284443041a583b6 0x14454a868500de)))) (q (q (q (w 0x3c07c82b50502 0x48c5a28b1f001a 0x20cc48e88d105e2 0x1b7436a88b310be) (w 0xb9c17785930dae 0x69429e850f03b6 0x62c4b182ed0316 0x32f44d7406f83b6)) (q (w 0x28bc02c4123858e 0x76c0c582e700de 0x267c5a88bda80b3 0x29c287821c80df) (w 0xbbc0ed88f70bb2 0x270a053c05900da 0xbc4053418b8472 0x1640ed806d145e))) (q (q (w 0x16044348cbe80b3 0x105c5588145182e 0x21a418c40a780b2 0xc3c4d588bd07ee) (w 0x112c0e582e7001a 0x16420b871505de 0xac44d541a5814e 0xe8c1f98c0d0b02)) (q (w 0x16422584170e2a 0x2e2421b882c83b7 0x112c0d282e706be 0x29e05382ef00b2) (w 0x29c17382ed0755 0x1f6276807c814f 0x44006800f0d99 0xb9c17883f0834b))))) (q (q (q (q (w 0x1e7210ec2ed05de 0x47423d42b180a6 0x1e402c844b181a 0x182c08ec39d0746) (w 0x29c2d785d91966 0xb9c02c844b043a 0x47608e85d8814f 0x24e2163c2390c19)) (q (w 0x76c1af4311814e 0x76e0e580590896 0x8e44e183fd0239 0x16422582e70fbe) (w 0x154c0ed881709be 0x1f3c05383111016 0x204208ec2ed014e 0xc44053811d1966))) (q (q (w 0x4760088864814f 0x76e27d87410ae5 0x16422589630439 0x45c053421d814e) (w 0x29e10e80590896 0xc3c46d887f1395 0xbbc4d680a105e2 0x112c2ec806d0396)) (q (w 0x2eaa02cc0a700b2 0x2e443ea40a78a26 0x72e14e85ac822f 0x24e0498115106d) (w 0x116210ec3850849 0x5fa187c45700b2 0xc460dc81b7044a 0x4aa18cc31f06cd)))) (q (q (q (w 0x160c2bf8333896a 0xd9e25a85a686bf 0x170c2e082d71399 0x1fea1d5c58d05af) (w 0xee64b987ef07fe 0x17ec27582190ac1 0x4d43b581510c46 0x44e1d7811308ce)) (q (w 0x54632f891d0e39 0x5dc3e0848b1901 0x866338850b0922 0xfc62e284ff1399) (w 0x203c225c58d0ac9 0x1fc222ac50b12ba 0x19c424b806d143a 0xafc029801c88af))) (q (q (w 0xff45668c910bea 0x136c273881b0786 0x18ec33887950e66 0x1f044ec87d3091a) (w 0x142c0b8817702f2 0xd1c4038491007a 0x142c33183af08ae 0x1ff422a8c3e88af)) (q (w 0x1156285881508ae 0x115222bc5e30e75 0x5b440d42198432 0xf0c05684090f5a) (w 0x2ce40bb87c1078e 0x19c422a82190ffa 0x1d8452f416d8722 0x13843f442198802))))))) (q (q (q (q (q (q (w 0x2a1c40d43918fde 0x119e54987d088ab 0xefc5298193098d 0x2ea2238c585077a) (w 0x121415c830b00ea 0x206c21887ee8573 0x1f4c02c87c488fb 0x25ea244c435085e)) (q (w 0x128646989a104a6 0x13b63bc80590f29 0x16a227ac2ed0f89 0x102440d44f98b1a) (w 0x16c0e78b4a89f7 0x173439082b480b7 0x11aa282c0890a0e 0x333228ec3ff085e))) (q (q (w 0x160c11788d91652 0x3c0068293006e 0x6240d040378022 0x333413e8231056a) (w 0x18da117c037168a 0xa7c57489e1086e 0x8bc25885a702ee 0x2d14666827d0462)) (q (w 0x44006868b006e 0x12c4363422f801e 0x20cc54a8189056a 0x1e4c0bb88850c6e) (w 0xec117857f0b1a 0x3c3458ccd04fa 0xdc5a28011001a 0x155e2588ace845f)))) (q (q (q (w 0x272c484836b01f1 0xdc5a28231006a 0xde0078011001a 0x8be11780270c4a) (w 0x8bc2bac4b71191 0x44007800d006a 0x15d401b422f8112 0x44007800d006a)) (q (w 0x8bc02c86250112 0x8be011897a806f 0x31fa2e9c92112ed 0x2a922fac0390d3e) (w 0x44c4e946058ce2 0x1b0c34b8aad15aa 0x1bf43388663123e 0x7742e686f90df6))) (q (q (w 0x1645f084350e1a 0x195c0158bc50d0e 0xdc00c83af0d0a 0x44e007800d0022) (w 0x2243968b3b0349 0x3401d80370032 0x7761188011001e 0x1a64020857f11b5)) (q (w 0x3c00680110226 0x294428781e28083 0xff439f86db0bb2 0x247c361869508c2) (w 0x1894217871d0cfe 0xebc22e830f00b2 0xdc00c8041056a 0x44e007800d0022))))) (q (q (q (q (w 0xad408981b117c1 0x4401b80190082 0x692020c00f001a 0xec044872d1732) (w 0x3400880370032 0xa741884113801e 0x22401181131056 0x44007800d006a)) (q (w 0x78e21f8a188227 0x6415a806d0c4a 0x3c008800d006e 0x345f0803908c3) (w 0xe601b8011001e 0xf4c01c82ed0225 0x272a01cc04101f2 0x10141e14113896a))) (q (q (w 0x6942b287930c13 0x19fc459885f12ae 0xad419789770cf6 0x18941768b450226) (w 0x2ba401b801900b2 0x3402080f907a6 0xe42ce800f0022 0x2f840898460834b)) (q (w 0x3e41e98039034a 0x49408940398082 0x3401a84f9018e 0x31e01b8011001e) (w 0x31c14e829f1395 0x4401b85f50072 0x31e01c800f001a 0x178c2d6829d1395)))) (q (q (q (w 0x496277867a8227 0xbb457485d31689 0x1c25d832f126e 0xad40898037006a) (w 0x1e008800f001a 0x33340ee82ed0dc1 0x31c0898007096a 0x44007800d0072)) (q (w 0xfc2003c04101f2 0x8c44f040379086 0xa6c0b88b4515d2 0x6e40da827b051e) (w 0x3c00680350112 0x2e7457440398022 0x6e4147829b168a 0x24745b7811d0456))) (q (q (w 0x842c986d51152 0x3c00680350112 0x1c3a685cb0022 0x20c405c4021856a) (w 0xad401080418c4a 0x29ea010c0070e9a 0x1b642c940c79152 0x696003874d0227)) (q (w 0x271c28284b30239 0x3c008800d0076 0x1c2c9874c823b 0xfc6540843683bb) (w 0x47428783ef18c1 0x3c008803b0b9a 0x125201dc8a9001a 0x21b458685b503c2)))))) (q (q (q (q (q (w 0x1a1432b802b0032 0xae008800f001a 0xaa08ec4b30499 0x6441281191716) (w 0x16d4008800f001a 0xae003874d10da 0xac259822b0071 0x18e446988b311ce)) (q (w 0x1e4c01d8447088a 0x1b5c36a88a907e2 0x840d2868703ba 0x860078011001a) (w 0x164c36a88a916dd 0x3400c80070e9a 0x6615a8011001e 0x1d3404d850f11e9))) (q (q (w 0x86010857f000e 0x8415a84b90081 0x1b52015c0070e9a 0x16645a28ae90cf2) (w 0x6e413d828f0536 0x64197822b0056 0xd40448021056a 0x1d34008800f001a)) (q (w 0x8c1f64019800e 0x645f082ed168a 0x1d34008800f001a 0x8bc36b4019800e) (w 0x164c0078011001a 0x18fa010c0070e9a 0x23e45f0402387fe 0x6600c80f90042)))) (q (q (q (w 0x62015c4fd0b91 0x1d342c986d51152 0x23d43a64019800e 0xdc16b4035800e) (w 0x3417086e0806f 0x1dda01cc011001e 0x8f411d8267027a 0xa140c483dd04de)) (q (w 0xd42e885270072 0x1b7442f86850cae 0x164c36a88331152 0x64666802117c2) (w 0x104a010c0070e9a 0xd6003874d0032 0x3401a80210d15 0x2cba010c00f0022))) (q (q (w 0x440078019000e 0x794167400d801a 0x3e130825d022a 0x2b42008c4e714bd) (w 0x3200cc5c50842 0x113c4b1403585f6 0xe617882ef001a 0xee25884b50d21)) (q (w 0xbc018898d0e85 0xc622f84d8805f 0x5c02f83831641 0x37c02140418626) (w 0x26e240897e8113 0xe840e88bcd10e9 0x120429a8a2f05ce 0x14dc29a800c81bf))))) (q (q (q (q (w 0x15c418a8bd681f3 0x2a1c2958acf09a2 0x136c14f85a70afe 0x12cc04d41158962) (w 0xdcc26841a5832e 0x78626584a483bb 0x1c403a80730019 0x12cc11581b280e3)) (q (w 0x1d6289881080e7 0x6ce3e283ff0f8d 0x8be1df83bd00e1 0xc340d68b97094d) (w 0x50438c808a835b 0xb9400641ad835a 0x1ca420288468477 0x78211ec8130fd6))) (q (q (w 0x786240837906ca 0x120403d853f121d 0x14f4018872c849b 0x144c3d240318902) (w 0xbbc01042618f5a 0x75c1a9402185e2 0x99e1de88ca83af 0x2fd2137c2310a19)) (q (w 0x1f9c30983fd0f16 0x10c4379428580da 0x1fcc3f388071002 0xad454b846a856b) (w 0x1094094830d0456 0xe1416a82e7053a 0x108c2c688db14c6 0x1e8215ac0a107fa)))) (q (q (q (w 0xf0460142cf93ae 0xc4e1188a4e85f7 0x205440784dd0bb9 0xe0e1ff87f086a7) (w 0x135a1c2c14d0019 0x6821e0c4d30746 0x14bc11d41a18472 0x18843f543dd8a62)) (q (w 0x39437b840511a6 0x16343bd40e58b9e 0xfc65818abc87df 0x104e29785310019) (w 0x108600b8485098d 0x10c113817f036d 0x121425680c317ae 0x5243c78bdd17b2))) (q (q (w 0x5260cb84b317aa 0x32113c24900e1 0x81c116424988a2 0x9cc02a422d861a) (w 0x926227824884e7 0x108e5288ac90b85 0xbea212c14d061d 0x28544ea416b82d6)) (q (w 0x170a141c0bb0506 0xaaa10ec5c5043a 0xb6c54742fb81e2 0x1ecc08987c0886f) (w 0xecc23d8449089e 0xbac006411382be 0x44e1748113089f 0xc043e08a270aed)))))))) (q (q (q (q (q (q (w 0xff415f889105da 0xbac00683b30226 0x11463df879905d2 0x27f43d980c70dc9) (w 0x8a43e087b11792 0x114418682ed05c2 0x57c08983fd0f7e 0x10dc4e644518f32)) (q (w 0x57c0898451086f 0x1a443d841138f32 0x44c17682e10f82 0x44e13d8a99051a) (w 0x2a62228c4e10f71 0xbb4048446185c2 0x44c54c84610f62 0x169c18486a08227))) (q (q (w 0x17042e188c30b1a 0x10fc3f343098b1a 0xa1614287a288c3 0x1f1a282c2330fc5) (w 0x1a9a286c7c90e8e 0x16342d3850312aa 0x1f0a293c30909ee 0x122430842b18562)) (q (w 0x14c63e487c7065e 0x1f5c3ea842f01f9 0x268c3dc40fd8fb2 0x17d611987b08a6f) (w 0x253a011c1770045 0x1634184890b0a4e 0x1ee414187a48613 0x1e7a293c7cb0fb6)))) (q (q (q (w 0x1ed2305c7b3109a 0x182c3e2462186d6 0x1ebc5bb879a8c47 0x1d440c387b68c4b) (w 0x2b6455688c5084e 0x216433683350576 0x3f431486a90c82 0x25ec2be86011116)) (q (w 0x13dc58940fd8462 0x245405f80fc884f 0xbc134826b1706 0x18843d9402f8462) (w 0x241c213802f04fa 0x219c5c4839b0742 0xbc400683890a72 0x12dc17382ef0462))) (q (q (w 0xbe2a783090962 0xba05fc96b0f6d 0x1912017c23116ca 0x136c42d40fd8e06) (w 0xd42310ca63084f 0xf2c0c38185017a 0x1c7c40381df0656 0x9f442a826904d6)) (q (w 0xd141aa80bf1666 0x25ec11886610cf6 0xbc07e84b70462 0x1eda05ec3090962) (w 0x216415d85071206 0x25ec30086a90dee 0x188405e856511fe 0xbc11884b70b1a))))) (q (q (q (q (w 0x14c4017c3090962 0x219c21684b11496 0xbbc178800d1712 0x2f6176830905ce) (w 0x2fe05b85eb0ba9 0x14a437c80a912a5 0x9dc05f83030baa 0x158c2e185c107fa)) (q (w 0xa4c25b80450a1e 0xc242a780bd152e 0xc0452440bf8b1a 0x16342e185c10846) (w 0x28fc18640fd8a9e 0x12dc022858d0a52 0x564184856b0526 0x163444a83d71216))) (q (q (w 0xc320c2c0bf01fa 0x3f4280856b1186 0xf5c05f818501ba 0xa4c2c688950612) (w 0x3f6472830c817f 0x616280856b1186 0x2fc0efc41f1185 0x16340c285c30b82)) (q (w 0xaca05fc2930612 0x1aa41fe83ff14aa 0x188c2c6897b149e 0x2f439d80bf0a9e) (w 0x8c418484b70962 0x2fc18484b70c4a 0xff4017850c8567 0xa7c54b81850b82)))) (q (q (q (w 0x2fc2a7858d0566 0xbe05e83090962 0x61601780bf1339 0x10fc29389990c49) (w 0x1e62159c5e90a6e 0xacc31142bb930a 0x25ec35481850e76 0xbc5c385651496)) (q (w 0x12dc2c680bd017e 0xbe2a783090962 0x2f61978a2912d5 0xcca05fc2330c3d) (w 0x2daa0c2c5890b0a 0x236c39d42b38282 0x1fdc1f787cc8613 0xbdc0064333805e))) (q (q (w 0xd9a1a8c8f705de 0xc2c09343558542 0xe8c2a6854b00ee 0x83c15c8318824f) (w 0x7dc2e24127824e 0xbc2c683790a12 0x121403841f7929a 0x2cec3e0420f8906)) (q (w 0x35a15cc80f102a 0x41c4f284491522 0x216a06bc58b077a 0xf5c44a81079496) (w 0x162c1de807101ae 0x296c2e280a5026e 0x83c4a688db09b6 0x164013858d03ee)))))) (q (q (q (q (q (w 0x226a06bc02f00da 0x4de083829303f2 0xfe405289790b16 0x296c2e288c310d2) (w 0x9c2c6894d09b6 0x296017806d00b2 0x1f4a06bc0d7077e 0x203c40a87e31736)) (q (w 0x253426d810683ef 0x2052083c059004e 0x2ffc3e341f99732 0x2ffc3ee430b8f9a) (w 0x7f418582390fae 0xcdc15b8c6083fb 0x7445718190856f 0x9e406282b7073e))) (q (q (w 0xef41df80710336 0x9c2c685850b12 0xa64017806d00b2 0x29605280d7020e) (w 0x1c6206bc587026d 0x1c415b816f0336 0x1642c583bd077e 0x90c12a8070820f)) (q (w 0x4de2c482e9162e 0x1c64125875f0301 0x162409f813705fa 0x3740a980d7020e) (w 0x7ac0fa81f1061a 0x13e4461838109b6 0x9c2c6829f129a 0x2114017806d00b2)))) (q (q (q (w 0x35e052841b082e 0x376186814102c1 0x24463b8b3b0f61 0x2de43d341078572) (w 0x4dc5258106826f 0x236c06e82931496 0x16344a688c303e2 0xbc0368059004e)) (q (w 0x106c20b884507fa 0x173a052c0d7014a 0x1b9445484350672 0x1f4206bcc0b0b6a) (w 0x30cc61487ab109e 0x1be437b891f11a6 0x35e60f80d70ba2 0x1f4c40d84fb0315))) (q (q (w 0x307c06b87fd0fc6 0x1641ac812681af 0x153410481c681bb 0x12d420c8193094e) (w 0x83c038805900da 0x31d45bc410780da 0x292c06b82c50f3a 0xa5c1af81be81af)) (q (w 0xf5c64e80d7024f 0x1640368027185e 0x1dc2a640d7814a 0x16406588fb00f2) (w 0x32e036820f096a 0x20a41c08c2107ed 0x9c650854d00f2 0x3741de820f00b2))))) (q (q (q (q (w 0x71a09bc06d096a 0x12d409b8195016a 0x1b408380d7041e 0x4fe5c781ac826f) (w 0x8940974141896a 0xef40a081bb025f 0x654650829d0086 0x83c09b8af5004e)) (q (w 0x16406b80170196 0x1b425a810701ba 0xc7c080809e802f 0x5425a812f07ea) (w 0x27e1128bc9077e 0x27c0a188990425 0x15fc25a801500b2 0x12d42d683d711b6))) (q (q (w 0x5614e801700da 0x27e25a82450255 0x15fc1af813f0375 0xa7425a88db0086) (w 0x1b402c8027002a 0x5fa009c0170026 0x564ec895903da 0x5e00d847307ad)) (q (w 0x51400640138026 0xfcc1fa87071296 0x1bd44d984710afe 0xa8402c88d90456) (w 0x32e03684b50bc6 0x144c06bc2a50b9d 0x288c4e18c7d18ea 0x23ec10981fd064a)))) (q (q (w 0x15346178c9d183e 0x1fd206ec07700f2 0xce43eb87f701ae 0x131a06bc1fd124a) (w 0x65c04f84ab07f6 0x307c06b409f896a 0x27a06bcc2f193a 0x65c06e81cd08b2)) (q (w 0x164052802701ae 0x2f9a04fc06d096a 0x27c2c3820f0186 0x178c02c802701ae) (w 0x4c065806d096a 0x13814a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,136903023509662),(4,8892402627248079167657),(5,72846599242925462586622112),(6,13825851550),(7,51177793126404014208789260781928710148),(8,1711436585461620827),(9,136904902926505),(10,616564265784881550393802506376),(11,136905372278936),(12,1139544861915750588),(13,136905372663977),(14,145138219417609),(16,17114447975),(17,3579078208655425085465),(18,991257),(19,139654688628923),(20,1614018),(21,9335151508813493272732),(23,16980582641),(24,77077692010589831262847148),(26,140201558466734),(27,1139544861915750587),(28,17114685665),(29,1121524415823077435),(32,8670893063630996660410),(33,1245321),(34,1376393),(38,136904634532059),(39,139104127639741),(40,170432422928406),(41,169328817659929),(42,1540284404982013977),(43,1400689309207945241),(44,2089179),(45,9335124487216131694765),(48,13691617436),(52,14351918195407746891782),(53,563009331009093652),(54,16711991515),(55,623994324019987178770394538170),(56,13020446866),(57,8892371076208338976932),(58,9150665994297548857451),(62,208915598811213),(63,10940022933),(68,14563860617),(69,1044962122311254174),(70,1103481972586381366),(71,572019281996005414),(72,139653010489403),(73,12629004750034642023317240070635831300),(74,1270064574820999191),(76,15237235799160585879571),(77,1085496718383702182),(78,8117553796212875280533),(80,16711901371),(81,9408915965461665693854),(82,139104932937947),(83,1630372891680661578),(89,1044962122311000235),(90,1044962122311016623),(92,188025012019291),(94,6912983078),(95,3506235),(96,4612122919274463846432),(99,27717001307),(100,8671010170415783207082),(101,9298280541962678640793),(103,4612100382582213328916),(108,56628540153881),(111,1148550411903099087),(114,8855419009926729416764),(122,15121510078609214046209153087049875460),(123,14351828114618972332050),(124,132507192058014),(126,9335151512109880639664),(135,131949918642217),(137,92367097372712),(138,628948804481615249477903294573),(139,14020507383000996872282),(141,126940605530679197676290068),(142,8892389116447317893286),(143,1603421121427783787),(144,1139543212648267995),(145,117279824591127128993562628),(146,2809881),(147,1121523315305275561),(149,75264192600716638376313001),(157,1080992565644075062),(161,1044962122311393487),(164,72846303901342956650905769),(168,180876575776859),(173,8389484589),(179,6863008519278859878459),(181,1099005317302509731),(182,28254912638),(186,3121211),(189,71335294173751263377039523),(190,1121525515335098537),(191,11544076450),(194,1121523314969731241),(198,123157517115488),(199,10846928735012546469922),(204,28253716501),(206,8781695141208057634991),(207,819750800968704162),(208,32439351566374),(210,1085496718316200105),(213,162731479343121),(215,74962256325246109491970233),(216,69826572509281),(217,1008926175512993846),(223,9187577554024525136041),(225,7748194939218750706883370458152966),(228,70126220951344472349335706),(229,136904768684201),(230,1044962122311262374),(232,1040455773703495846),(233,1058459173606678686),(235,1058449279075770522),(237,8892402629447505428653),(238,8781713157805590585549),(239,139103322218685),(240,8744815164409612288203),(241,69826572509275),(244,123157785346099),(247,4026982425),(249,1603413424444538976),(251,9372026982010365329534),(252,1144046255204032562),(255,115463336817676664395079716),(256,68726724984868),(258,1099005316765769891),(262,846779546229661850),(264,71939646596776410562060457),(268,4612194984565418999899),(270,9335151502766045102236),(272,1135043461243666541),(275,106665178718370),(278,8855283933277144285344),(279,14698569890),(285,13825958062),(286,76171182054723317257437204),(292,140202833862830),(294,71032915230477703850590370),(304,9371999915327724838936),(307,1058467972921188506),(311,169328481959961),(312,25233924151),(313,1400672816533528601),(314,138549740634236),(315,139649252048988),(321,423370804257169433),(322,75264118615541274244857911),(323,9187577554574884921497),(344,11364032119001533874234),(345,8855450587357031022751),(346,1121519467350155433),(349,186928252256296),(352,1085498367919390893),(353,6912983090),(355,28253315127),(357,208915598811181),(359,8264825944948106559543),(360,131952670867568),(363,1139544861982859451),(367,138552223965370),(381,11584965138844997795869),(383,196823789396038),(388,9372067519907589455998),(391,123160269275294),(392,8560118005452542066824),(393,753719),(398,3088505),(399,1044962122311262411),(400,3187019),(401,1135039059975864381),(405,22952271951),(409,9335173981724404875318),(410,162738995658769),(411,13826056386),(412,9372026982012914884704),(413,131956429430990),(418,22013591569),(421,2924636),(422,884828),(424,140203236507835),(425,1144046262451945492),(426,1121530463137374361),(431,1121531012893302953),(434,119860459299015),(435,1121530463137497257),(437,6510305330),(440,121),(445,9298212981914779746415),(448,1810629),(449,1144034160576045149),(450,14966964398),(454,210015244394575),(456,1135035763588440154),(457,27717001295),(467,9150269673680304300087),(469,1139547610761928891),(475,123159329751244),(476,138553499271261),(477,25502392349),(480,1062978719843999914),(490,32989107339305),(494,132507192090811),(498,6308986950),(499,3449191),(500,193134968324319696343904960528),(501,8781690634858309107878),(502,8120623154),(503,1139547610023387289),(504,71032693928104961951236255),(515,29319919374779631517433860),(517,139104932946139),(521,132507192090782),(528,127558852329635),(530,15034212558),(531,1941554),(532,20804198425),(533,1603410122687520826),(537,71032693937112161206247610),(539,9335137992517120098464),(540,193520556802065),(542,188023401308239),(549,139104932946145),(551,13825925294),(552,1053934680170930216),(553,991239),(554,1144052859521712237),(555,9372067513310117167230),(559,102266125508775),(560,1035947769586303071),(563,1135035761172521014),(564,28253585433),(565,6912983132),(569,136905372737705),(570,1121523865060974745),(574,9372081016405639307359),(580,100062068465718),(581,1121528813467279513),(592,229256563744789),(596,1585336894333091920),(604,136355080093915),(612,208915598770267),(614,1013431976446263455),(615,68727060914268),(630,8456454161),(631,3416089),(634,140202363011126),(636,139104932790456),(637,1144052852273717341),(638,139104127639708),(642,139650460008499),(643,1720444883825385566),(645,3449189),(651,7584178235),(654,6913007707),(658,196821105041487),(659,70729023455998728033091678),(674,8120655927),(683,1121528814138876102),(690,139104597401825),(692,1013431976714698909),(698,1121528809709158536),(701,579387977797812130688010534940),(702,3538994),(717,102265856147481),(721,3416156),(733,68726725247036),(745,4698071065),(749,14351864145614343290884),(750,884756),(751,991287),(752,572019282331656289),(753,136904768757913),(754,17114710111),(755,572025879401340998),(758,1544788004811014176),(759,3547433),(760,102265856917562),(761,213307940339721),(762,102265856090152),(763,3252489),(764,14315015698961427202052),(765,14499483139698522718212),(766,196829695950951),(767,1810482),(768,3473458),(769,132507057873052),(770,231453707952153),(771,14610172612439680614406),(772,22818037851),(773,981877087944785975),(774,3448882),(775,2785501),(776,6308806706),(777,572007736318287897),(779,1013431976446263449),(780,1540357528880922682),(781,3219739),(782,27917738009),(783,3506226),(786,100066833662006),(787,3252519),(789,3449129),(790,3481897),(792,8389533793),(793,3186987),(794,1711436585461702716),(796,3416373),(797,3449141),(798,4612194984013112737833),(800,3547445),(801,1135035763991068765),(803,25569230873),(804,1148554810620690556),(805,3547447),(806,3383611),(807,3416379),(809,3547451),(812,3383643),(813,3514711),(814,3691397145),(817,3449161),(818,3481929),(819,3514697),(821,25502392365),(823,6174670918),(824,3449173),(826,2793522),(830,210015244574767),(832,3416411),(836,1058467972988494019),(839,8389484636),(840,131952670662715),(843,3514721),(846,27985281060),(848,1085495068377850032),(855,3383659),(858,8892402627797700952240),(859,1121530463808970935),(861,8892393620598446194864),(862,3137905),(865,3481969),(866,4698030102),(868,7382818866),(872,12618608874397388030046),(881,25636626511),(884,1071985919098699949),(887,1135026961388634207),(888,3121467),(895,1724911646591565866),(896,136905574121696),(897,3416119),(898,76171182144862937689981130),(900,115463853326510728799469599),(903,2793513),(904,1711499812279394396),(908,139651869786294),(909,9372081028507381448758),(910,188023401357403),(914,117572721930475793989894150),(915,8302007711304393064584),(916,186925366075412),(918,1148547113099509926),(920,8670987650768714547362),(922,8892402629997261234383),(923,208915598368813),(924,13826056355),(925,139649252262014),(926,14020606462192798892090),(930,72544330885527005354639528),(932,981884784526180375),(933,227065191194718),(934,1117005968963780728),(935,8634112177563251892320),(936,569483248557709473859642834972),(939,5050909321196418182810300444950690),(945,8855473066866287550488),(947,131957099831405),(951,51681073487897),(953,123156577640507),(955,255037108223340089959562477572),(957,1121530462734835865),(959,7748648061243099940566988172492855),(960,140204645662844),(961,62129789821025),(965,139104932823227),(967,70126220951325229083672742),(971,508965588677738555),(1038,132506990543023),(1039,140204644991030),(1040,8120631346),(1043,14462598659850004201478),(1047,409620),(1049,3383607),(1050,6174498841),(1054,9187577558973267320985),(1055,884791),(1056,8781708649255677542556),(1057,1139541013624758459),(1058,139103053766828),(1060,1720444883825385569),(1061,1099007517198532786),(1063,51681006379033),(1064,1387139474911469593),(1065,22885163102),(1067,1396146674501828633),(1068,3481957),(1069,884786),(1070,23018790937),(1071,3481959),(1072,255039224581488759049312927748),(1073,544968544019169300),(1075,140203907596495),(1077,1121520017173348505),(1079,3383351),(1081,195721459228713),(1082,1085496718316355754),(1083,62129319977054),(1084,1630365194897940522),(1085,1071985917487964323),(1087,136905574064281),(1088,3383655),(1089,13826089159),(1092,972878685253345416),(1093,3383346),(1094,126941897023481972852744242),(1095,25636626463),(1096,15906611389),(1097,196835533447247),(1099,27649843256),(1101,136905574121655),(1102,139104932921527),(1103,3416100),(1104,563009331008970777),(1105,1711436584387829820),(1106,8121057336),(1107,8121073767),(1108,3383679),(1109,25301082206),(1110,25301999743),(1111,69827109437496),(1112,572023680713678904),(1113,3416405),(1114,62129319977052),(1115,1071983718196240547),(1116,22818037857),(1117,2924885),(1119,3514709),(1120,25703686200),(1121,16980213949),(1123,8120926233),(1126,495452587550982185),(1127,25637412991),(1129,3416445),(1130,3121529),(1131,563016480049299512),(1132,136905574195369),(1133,136905574113449),(1134,69827109306424),(1135,2686993),(1136,122604070314040),(1137,623994324130717185557332091084),(1139,3416421),(1140,23019331640),(1141,24025874535),(1142,1535789601850638428),(1143,8855473083360639582267),(1144,9187577558973267247257),(1145,3137657),(1146,8523817070),(1147,140203236507855),(1148,25636626529),(1149,8781695141208057634985),(1150,1135033562149748860),(1152,1612358493171146822),(1153,2916393),(1154,3383355),(1155,1139543212849496237),(1156,9187491958689677648008),(1157,139104396091548),(1158,24026931303),(1160,208915598811228),(1161,2891868),(1163,172631714652186),(1165,93700237206985600810762281),(1166,3383639),(1167,3449175),(1169,230905831325788),(1170,68726725287986),(1171,140203907703006),(1172,1144042955796766823),(1174,1396146674501730329),(1175,753700),(1176,3088725),(1177,128651249950725),(1178,1040455772024987687),(1180,140204377227384),(1181,8523817054),(1182,3407993),(1183,28253716516),(1184,991252),(1185,991268),(1186,6308683801),(1187,3121202),(1188,210015244632155),(1191,139104597278877),(1193,28253585428),(1195,196820165550183),(1197,101166882226237),(1198,23891681387),(1200,1139544862318485724),(1203,1711554783766872093),(1204,884761),(1205,22952075358),(1207,1941625),(1208,22817767449),(1209,123159933067357),(1210,59380540563497),(1211,188021186420761),(1213,3416114),(1214,3416123),(1216,991291),(1217,3088434),(1218,2785305),(1220,463909248217530409),(1221,1080966173539803194),(1225,138549740404795),(1226,193520556793936),(1227,22012256264),(1228,13208440772759499759657),(1229,210015244632161),(1231,138553499295917),(1234,7248240676),(1235,66526762287160),(1242,14966120498),(1243,102265856147493),(1244,1121530463808970936),(1245,1220644),(1246,3088476),(1247,572019282264465502),(1248,69825297080375),(1249,68726725247026),(1250,15906152610),(1252,8120926264),(1254,139103322218668),(1256,188025011920918),(1261,180327491051590),(1262,2793783),(1263,1585329197751713884),(1265,230905965559902),(1269,69826236997735),(1270,23891640361),(1271,1103512766160625887),(1272,1135039063399334109),(1274,563016481123303480),(1275,69826371108914),(1276,11363613217159536590877),(1277,563016481458847800),(1278,208915598639163),(1280,195720653922345),(1282,1711436585461702748),(1284,60480052510790),(1285,7382818910),(1286,14832050232),(1287,28186763358),(1289,991324),(1291,3416172),(1292,69826572509278),(1293,131955422773451),(1295,25637544063),(1298,1121528264248836281),(1301,140203907670238),(1302,28186763361),(1304,2916589),(1305,1657393389933281360),(1306,7584178268),(1310,8389533788),(1313,9335137999664952705249),(1315,139104597278907),(1317,12483739699),(1318,753705),(1319,753714),(1320,139104932954332),(1322,139104597401820),(1323,8892393620596768391344),(1325,131957302050973),(1326,1414163272303042586),(1329,139104932954299),(1331,115463853326510728799469615),(1332,1013413282600845465),(1334,8892344075504718553248),(1336,1062978720179642575),(1337,1085497268139319472),(1338,1085495068512084144),(1339,846777896827855001),(1340,1117016417545978064),(1342,28186763355),(1343,69827109281848),(1345,837753097467387927),(1346,14020606488585171869788),(1349,8634085152667758051421),(1350,76473598080719780161757392),(1354,1396148323836420134),(1355,139653010899039),(1356,100066833408057),(1357,8120655928),(1358,991282),(1359,2891826),(1361,139650460008569),(1362,186923487027225),(1363,8120582185),(1365,27984879671),(1369,1121530463204597913),(1370,3121244),(1371,69825498693723),(1373,3137595),(1375,8523595835),(1376,25233924137),(1378,8634085102639039438944),(1381,106394327247843223942168600),(1383,1085496718383702214),(1384,1139544861915447452),(1385,68727597391913),(1386,180325276000281),(1391,22817808413),(1392,483353),(1395,1071986469458731178),(1397,1144046255204180060),(1400,999920078253867035),(1401,1121520014488445064),(1403,409636),(1404,7248166953),(1406,414364154825424916),(1407,483348),(1410,1013413282063917209),(1411,8389361723),(1412,8389402683),(1413,1099007515789025443),(1414,210015244656687),(1415,8523669583),(1417,8781713157803979784364),(1419,1099002568590680211),(1420,8523726898),(1421,1585388572453380190),(1422,208915598811195),(1423,927843789497942074),(1424,71335294344902343740719266),(1425,194072191795292),(1427,195720653676585),(1428,409641),(1429,483369),(1430,8120631337),(1432,210015244656747),(1433,2801671),(1434,202317723713553),(1437,62129588027433),(1438,231454781825065),(1439,139104932921528),(1440,1085497268072218793),(1444,1720444883959636011),(1445,9335124487216131555484),(1447,3448940),(1449,25703719025),(1450,7382859879),(1451,69827377897575),(1453,594267438519785093171243270164),(1455,23891779661),(1457,1144040757645918316),(1459,3121260),(1460,2066283061725316169748),(1464,335892),(1465,7248552027),(1467,335897),(1470,9187491959788853690504),(1472,1121530462130741401),(1475,1139544862318403771),(1477,22818037837),(1478,27985920182),(1479,12684927138),(1480,208915598770235),(1486,188023401013273),(1489,8120631351),(1490,27984699413),(1494,1121530463808577705),(1495,1117015867520909405),(1496,1085498367919587497),(1497,65288783480752204265234568),(1498,1085496718383702087),(1499,69826371182683),(1500,139101912670395),(1501,13691756731),(1502,30790016974873),(1506,6510305360),(1508,123709890977964),(1511,8781708649256550088871),(1514,8523224525002509721750),(1519,1076489519061254295),(1522,139104060408012),(1523,1040432131183288470),(1524,114857324944418279247003774),(1526,68726724976666),(1528,100066833784994),(1530,1135033564565127261),(1534,1531363526316114045),(1537,1099005316765728931),(1538,1144046261780742239),(1540,519972560238908388504983342362098741067780),(1541,1144052858850607199),(1545,1144014369366941753),(1548,129758144512175),(1551,138554573144173),(1552,108314378879131),(1559,1144052859925168254),(1562,1396254435165012092),(1563,9372063014105919062136),(1569,1053944575775580218),(1571,1080992568865448047),(1573,1540369626461864030),(1580,186933889400956),(1581,100065759666233),(1582,1062978719843958959),(1585,1116992771199557683),(1593,1144050659827318879),(1594,1135030263882686522),(1595,8855491099959246184554),(1596,1080966176425631856),(1597,13577366650333441122352),(1601,9372081028500267327595),(1603,62129588068393),(1604,138549740404773),(1605,13135162744458602962995),(1606,139104060407995),(1607,1540359730857066590),(1609,8633895965198249607228),(1610,76171182081783400881848414),(1623,9408924974858400030896),(1627,172631714652202),(1629,873798943896707223),(1635,27985420365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2194786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5204fc4890f8d 0x1aea00ac4b5052e 0x17e4e2817f00be 0x1ff2061c4210621) (w 0x12ea06bc7f3158a 0x53404540dd8026 0x1141768bb28117 0x178c0af84b505e2)) (q (w 0x1d5a080c3d3053e 0x1cb426c84a502d2 0x41e240853d05de 0x293a097c23115f1) (w 0xbb43e681378472 0x4043ee87f707fe 0x4fe02c87eb05ce 0x506052836b0fd5))) (q (q (w 0xc941a48bcf095d 0x17541e583df0a1e 0x19b4454891d0cb2 0x102c1fe87eb0786) (w 0x8e40a0848114aa 0x27b20a9c58d0fba 0x136c1fe83c31176 0x5862c68a63148e)) (q (w 0xd543dd881502a6 0xf4c60287f70b1a 0x54e09f829f09f2 0x5be45c843510a5) (w 0x2dc20bfc8130fee 0x6060228b7d0152 0x5fc2f184b50f76 0x4fc40a829f02a6)))) (q (q (q (w 0xff449741538f9a 0x1f74119814114aa 0x98c199817702c2 0x54c2c683550f76) (w 0xd7c38787ba8283 0x204c0b787f70ef6 0x54c09f88150282 0x1fac0138c7882c3)) (q (w 0xd7c0b083c3080a 0x204c0b787f70ef6 0x4fc40a81530282 0x4fe02c87ea804f) (w 0x10140a0c4a10789 0x9c03687eb1026 0x17f440a41539166 0x1aa44b580b9085a))) (q (q (w 0x1fac40081530cf6 0x23c205cc02700da 0x2e605c858d004e 0x2e41e9851d0fed) (w 0x9c400806d0fd6 0x44408c8462804f 0x120437480308173 0x10bc09f8c048063)) (q (w 0x91c113411188ba 0x4fe5e483f08233 0x1f8c3d688a10f81 0x2c5c585807082a7) (w 0x5fe27d87fc82c3 0x62e3d084310f3d 0x3a20c8c96b0da1 0x1a074c0a9016e))))) (q (q (q (q (w 0xbbc2ec854305e2 0x6562028612800f 0x1f4461a80570f55 0x62c56540578fde) (w 0x9c3d3418b8f42 0x62e0c587ac8337 0x6b63f7842f0ff5 0x1c20e3c24500e1)) (q (w 0x2c40384105820a 0x2c612181c680e3 0x215a0e3c40b0149 0x37425c41eb8472) (w 0xc629e803081bb 0x204a049c01f0125 0x32da0f6c7fb075e 0x1f720facb910de2))) (q (q (w 0x1dd400741fd805e 0x18e44738b270e26 0xa2c11885950dae 0x68c4db858d0fbe) (w 0x1b5c473848f0fc2 0xa2c0d189b70b2a 0x3e3f0858d0fbe 0x22cc44f8ba5078d)) (q (w 0x83e1b887de8413 0x502109c7e10b1a 0x23e43f141419166 0x89e3e182ed0fae) (w 0x89c37c86711171 0x24ba109c7d70426 0x1f72113c48b136e 0x1f841098227147a)))) (q (q (q (w 0x5c2f842278b1a 0x19c4375873d002f 0x1f84113879d12e2 0xf4c2d642278b1a) (w 0x84c25885f10532 0x10143ea806d06be 0x9163e1858d0fc2 0x3b423f8a1b0139)) (q (w 0x21ac0af8449008a 0x17c404ec58107a6 0x1b41af82450526 0x89c1fe84050faa) (w 0x16343f082130f86 0x84e6638c0881db 0x1f0a113c40f1391 0xbb4122ca4b07da))) (q (q (w 0x92e454888e848f 0x2c7a12aca4b1539 0xa9612488f705e2 0x91e01782470fbd) (w 0x144415bc4dd16a9 0x1f6c3ec82470fba 0x1f82123c2ef054a 0x282c202851503fa)) (q (w 0x1f543f1843f08d6 0x249c216861883fb 0x138433687db123a 0x1f84202834d0786) (w 0xa9603687d5005e 0x1f5c15cc3ff1169 0x1b43ea87d9107a 0xd32185c2a50fba)))))) (q (q (q (q (q (w 0xcce4c58319880a 0x190415f82ed0561 0xf0c26d86770b86 0x112c12342b1869a) (w 0xc2c15883ff0fae 0xa9419987e10c92 0x1f62123c06d0faa 0x7f6036824703fa)) (q (w 0x1c72123c1c70fa9 0x17c2152c42f0bda 0xac62f185ad053a 0xc2e0fe88db0b35) (w 0x17c4061818316d1 0x9fc05d830b0b42 0x10c0fe87c31496 0x226a185c79d015a))) (q (q (w 0xf4c185826301da 0x116a158c7d70562 0x16a404e814b0736 0xa7c08080eb08fe) (w 0x2761e9886b02be 0x12c425a80450be2 0x1f5c1fe81fd0562 0xffc1238c748203)) (q (w 0x582080c10108ba 0xc4c07641618902 0x91e080829f0b4e 0x5e00b81fd0962) (w 0x25c4336883304d5 0x98c0808a4b04fe 0x91e123879d1506 0x10b400384350fc5)))) (q (q (q (w 0x22cc349810113be 0x1f7433988590856 0x3c2b242b1802e 0xac43eb8a3d0fc2) (w 0xf0c33988590856 0x1ec400b87dd0202 0x3e0fe8247096a 0x12a2123c3a10849)) (q (w 0xebc1e188b30d26 0x90c02180148563 0x12d41af812b050e 0x1f0c3bd85f08257) (w 0x1f0a121c12b001e 0x90a143c00f05da 0x7f451a87db0902 0x1f0c00b87dd0202))) (q (q (w 0x1f5a007c00f01da 0x1f74080800f0562 0x3e14387e3002e 0x15fc0cb828f0f1d) (w 0x292c41040ed8b06 0x7f62598bb08203 0x15fc04d81db08bd 0x27e446b41db8a56)) (q (w 0x90e1188281059a 0xa1e14082310e11 0xac62c988d50775 0x28aa107c00f041d) (w 0xc2e29985710736 0x11aa199c4e10f49 0xba422743598772 0xf1c127860086f3))))) (q (q (q (q (w 0x12443518859117e 0x1014526439f9912 0x88403683910747 0xef61cf84510516) (w 0x67425283990019 0x15fc17580f90ae2 0x8841de84b11372 0x136c13e828b08ce)) (q (w 0xe7c228827b183e 0x1e1410987fe833b 0xe4c44784e109e6 0xe4e27087f48427) (w 0x13cc2bd439f886a 0xe7c2e843bd89c2 0xdf41db439f91e6 0x34111857286fb))) (q (q (w 0x3e439a83bf81f2 0xf7e048800e878b 0xfb602c80a10026 0x1ffa1f8c4050281) (w 0x29cc2a843fb89c2 0x1014509440b8ae6 0x11445bb8332881f 0x143c47a82208833)) (q (w 0x16bc3b3853308aa 0xa640aa80ea8843 0x11420c80c507a6 0xa5c1af836682ab) (w 0x108407c81550833 0x5041c841558ece 0xe4c2d783ed0812 0x143c1c9899b0dee)))) (q (q (q (w 0x10842d7853308aa 0x12b20a0c1550ece 0x295a0aac4b3032e 0x2411581550906) (w 0x5dc0ff40098966 0x1b7436a862d1152 0xe6422741ff8b2a 0x226c2b8857f094a)) (q (w 0x5043b384db0962 0x10840ff82208843 0x1144176845503f6 0x1d9c0a08009033a) (w 0xef20ffc5af09b6 0x1b5448e832b0562 0xbb422a84f10b2a 0x1d9c0a08009033a))) (q (q (w 0x7fe0ff85af09b6 0x1b52158c2e90841 0x8842ca81ff0496 0x1154004819d0562) (w 0x136c2d7814105da 0x18e412140098ece 0x23720a0c5950dae 0x223c0a083bd088a)) (q (w 0x7ec004846709e2 0x6742ca86d51152 0x5062d787670966 0x260a0fdc7550385) (w 0xb9c08041ff9496 0x12cc0ce80090203 0x1152125c7670b5e 0x5062d7824b0282))))))) (q (q (q (q (q (q (w 0x9ac2d8813d07c1 0x193c34088330556 0x3cc11c86d70daa 0xbf402c83910b2a) (w 0x310c2d784670266 0x15ec16482fa8497 0xbc41c8800d0712 0x13cc27885af00b2)) (q (w 0x9ac0e1845484d7 0x1e141258a95030e 0x310c11c84e10eaa 0x2423384970aa6) (w 0x20cc45486d70c9e 0x6740a085950daa 0x1d9c25984510b5e 0x61e1188a668283))) (q (q (w 0x125c2a9878503f6 0x223c419800908ce 0x22a40a082e708aa 0x16bc0ce85950daa) (w 0x50627087670966 0x11520fdc30b077d 0x16bc1e281fb073e 0x7ee0a0876709b6)) (q (w 0xbc422a81870385 0x165436a88a91066 0x67427087550f0a 0x1d9c2a984db1762) (w 0x16bc0048467092e 0x4ce0fd81330282 0x2423388ad04e1 0x1d9c099853308aa)))) (q (q (q (w 0x9242ec41338b5e 0x240f784668283 0xcca0c3c5af058a 0x2c241c981870bc6) (w 0x16bc09982210962 0x12c42f141878ece 0x16bc09982210ece 0x7ee33a87288387)) (q (w 0x8c40e18333015a 0x2423380a10722 0x4cc1108187001e 0x2f141c841878b5e) (w 0xeb40c3839307da 0x88425884db0ae2 0x61e2d787670266 0x143c4bd86f71291))) (q (q (w 0x61c29984550387 0x119c3b383910462 0x3a125c5af0012 0x287c22a426b8142) (w 0x16bc3b381870a66 0x6744288450830f 0x1be431d824b0026 0x4cc1108231030e)) (q (w 0x262d7800908ce 0x2419985e307d9 0x4cc11084b10496 0x32ba004c5af0ece) (w 0x103c1c841338766 0x42410941878b5e 0x11ec1da806108a6 0x1b5c49987671792))))) (q (q (q (q (w 0x242c986d51152 0x61c02c85af08aa 0x102c10a85728213 0x16425c81090452) (w 0x164400484db030e 0x1b52084c15f0ece 0x88c2c985730e96 0x11342248455001a)) (q (w 0x136c2d780590972 0x10b43b385910012 0xcca084c109030e 0x119a0c3c109051a) (w 0x15dc1d9837910de 0x1b5445485cf0a1e 0x8ac2d7845509b6 0x61e0c385950ece))) (q (q (w 0x2b52109c00907f5 0x24342b84223875a 0x164426d84bd0446 0x114408483330ece) (w 0x1b7442f82130cca 0x242d7819d0b2a 0x10144634187830e 0x1641c881090666)) (q (w 0x3da084c5af030e 0x4d404b85f9054e 0x118c21c897b07c2 0x79434083cd0172) (w 0x234c48e86970b6e 0x25e36b86d50dbe 0x100449984f10b26 0xe4c2d780590722)))) (q (q (q (w 0x100404b40b98212 0x8542054097885e 0x115207bc22b1762 0x2e605c85af1276) (w 0x259a09ac8a70425 0x19f421d83bd081a 0x234c45984f108aa 0x164c36a88a90dae)) (q (w 0x84c2d781090726 0x2e605c8135072a 0x2e402c80970721 0x16bc08483930b26) (w 0x3da04bc93309e2 0x114205cc5cb096e 0x1d9c26d80b9149a 0x240368391080a))) (q (q (w 0x2e62d780970442 0x5a07bc2e7001d 0x2e422a82e7160e 0x1b41c884050ece) (w 0x16bc04b82210012 0x127410184988013 0x25e35e8948802f 0x1f2a05cc691001d)) (q (w 0x1a3a084c7a5173a 0x15542464135880a 0x217c19788eb067a 0x19ec33f88e70cca) (w 0x3442aa85dc830f 0x1aa419e834311d6 0xcbc1e78b8d0cc2 0x1aa42fe40d18f36)))))) (q (q (q (q (q (w 0x23bc0c38191085a 0x25ec173800f07a6 0x23bc0c380d10472 0x3461e982e7001e) (w 0x1e8c3e484ef0c39 0x4da068c3d301a2 0x3c02c87c917ea 0x25dc00e4137805e)) (q (w 0x7619782391312 0x17dc00e81350fa1 0x1d2409e86070686 0xf3c00b83451126) (w 0x4245998191065e 0x1aa40c8842d124e 0xbc02c86610cf6 0x34409b8aab003b))) (q (q (w 0x4261e982e7001e 0x4243e286090fa1 0xbc09b801d1166 0x3c1e9805901a2) (w 0x1eaa00ec2ed05ce 0x23dc00640d18cba 0xbbc124810985e2 0x219a00ec01d026b)) (q (w 0xbbc178800d0492 0x17641778248826f 0x322c11887ca827b 0x28920c3c50b0c1a) (w 0x169409e82490a76 0x16920cec01d0b52 0x79600e85a9144a 0x14e42b384cd0019)))) (q (q (q (w 0x16940ce821503ca 0xaca0cec13d003a 0x59c00741e580f2 0x11dc1fe82e705da) (w 0x342a1839d0012 0x7410a813703ca 0x175c0ce8649027a 0x7940064137827a)) (q (w 0x14cc2a485470492 0x7609e801d026e 0x15fc0ed852b09a5 0x14e1628052826f) (w 0x7da01bc58d006d 0x1cea0b3c0590142 0x24a440384b50ef6 0x2a41a9419d902a))) (q (q (w 0x6742ce873b0e4e 0x201c25a8045185e 0x2032054c8151252 0x67640288130a22) (w 0x3c11c8c1f10b5 0x1f34623881505ce 0x76e623881505da 0x1d3c0f2c4011479)) (q (w 0x7de40387e7003a 0x24a400e8a8b1479 0x311c06e81f70a22 0x201a06ec1db033a) (w 0x22fc30441db9252 0x47e3f8811f0d46 0x47c28983190fd5 0x2dcc3fb411f983e))))) (q (q (q (q (w 0x18f20fbc01d0fd6 0xb9c00781f70512 0x7431887e483ef 0xd2c0f9420383ca) (w 0x7dc0cd82030772 0x7ce08f801d183e 0x7cc3dd86310f69 0x37425a811f003a)) (q (w 0x745b987fa823f 0x307c08f87ef1906 0x7ce2028a3c823f 0x47c40688090fd2) (w 0x2d3c2238a0e823f 0x1d545b3812300d2 0x16440787850e46 0x146c28c80a1001e))) (q (q (w 0x307c404880d101e 0x24a091c11f00b2 0x2e2c4cb85b50e6e 0x8fc45f86670dda) (w 0x123442d86a310b2 0x144c3c487590bba 0x47c02c8c83183e 0x37425a87bb007e)) (q (w 0xfe09185130336 0x47c01f80a10fb9 0x59a01fc1230a26 0x47c02c803f0152) (w 0x1fc45b98338807f 0x205426e803f014a 0x321c40a4093901e 0x1f04054c7d3101e)))) (q (q (q (w 0x37640a81db096a 0x24c08fc3ef0e75 0x20540ed84b501ba 0xae43f44093807e) (w 0xbb404940dd8a22 0x1fd464387c68247 0x13745b941678f6a 0x1a5458d8a5083ef)) (q (w 0x10b4097818709b6 0xfc28780930bb2 0x59c0fb87b90246 0x24c09184b5003a) (w 0x61c09d8b72830f 0x7409184b502ce 0x321c3e2413b8126 0x29409d87e90f66))) (q (q (w 0x4ee01f8123096a 0x1fdc3e6885d00a9 0x4ec02ac19b0fd6 0xfc049801d014a) (w 0x26d42ec413b8246 0x14443e582390a1e 0x24c173800f0246 0x24c00e80a500aa)) (q (w 0x1f9a0c3c123007e 0xb9c52580a506d6 0x48c049801d0fe6 0x24e09d8187007e) (w 0x872091c02705a1 0xb542d48a5b07a6 0x2942c6829f14c6 0x1ee45bb87a5007e)))))))) (q (q (q (q (q (q (q (w 0x311c25a81230a26 0x12d463b403f8126 0xfc0498513188e 0x24c62384b50246) (w 0x1fac28987e8807f 0x149c1fe878a8127 0x9843e5843f0c26 0x2cfc44d88db053e)) (q (w 0x144c62385cb007e 0x48e05280930b1a 0x203209dc6431479 0x61e2898123147a) (w 0x4c03582890f71 0x1fa4050800f183e 0x20340568187080a 0x144c2e582610246))) (q (q (w 0x20341e9813a830f 0x4ee0c385130246 0x1fd2101c29f030d 0x129419285e70bc6) (w 0x80c2d5857f183e 0x311c01f850f0276 0x61c2898123101a 0x307c009823c8247)) (q (w 0x16bc1708c790646 0x4ee091819b015a 0x2d6c029863b1119 0x2b42d7800f0646) (w 0x14e0cd827f0462 0x14c05081fb0125 0x202409d87cd0462 0x14e091819b015a)))) (q (q (q (w 0x14c409803f1139 0x21741e6413b8246 0x4ec3e680bb087e 0x14c40980a50126) (w 0x152029c1230336 0x205400e805905da 0x14443f3405580a6 0x2963a78a8b0802)) (q (w 0x15402982e703b5 0x2a1452589468247 0x164052812305da 0x15402981db003a) (w 0x1edc139891a814b 0x227414e87c91496 0x1643f3827b05ce 0x169c00e874f0f46))) (q (q (w 0x294324803f033a 0x48e029805503b6 0x8c41ff8a9f13bd 0x1f9c0918ab30f92) (w 0xfc00e874f00b2 0x2942ec842d0c92 0x14c02a81db0a1e 0x1d3c02c80dc814b)) (q (w 0x14c02a81db003a 0x27bc2ec4055814a 0x2cfc61785a7014b 0x14c01f850f053a) (w 0x29438040dd80aa 0x30bc44e80a88247 0xfc02a81230f82 0x37606e80530a1e))))) (q (q (q (q (w 0x236a091cbc50fe1 0x1634184413b814a 0x169c076873a830f 0xfc3e982930bc6) (w 0x37400e805500a6 0x203c11881f880ab 0x14c06e801d00aa 0x1fc40508be880a7)) (q (w 0x137c2d785b3080a 0x2a202ac80f102a 0x2d8a054c7c1023e 0x14c26e80a9096a) (w 0x2d8a054c80f102a 0x2a42f184dd030e 0x206c407881500a6 0x1e0c3fe405580aa))) (q (q (w 0x154407881500a6 0x1540b686ea80ab 0x25e04b855e80ab 0x2a605081f30fe1) (w 0x1fc403680450139 0x2a451e83fd080a 0x139c05481530aa6 0x274225881a813b)) (q (w 0x9da04ec55300aa 0x206c03687f1080a 0x2a604e8815005e 0x205405484b108ad) (w 0xb14067409d813a 0xfc433d40a9801e 0x201c03687f10e3a 0x48a067c02f1036)))) (q (q (q (w 0x20541d78c2f038e 0x45449140dd8ffa 0x33c40d817f02da 0x2743fe80dd005e) (w 0x6543e6409d8e76 0x1fba067c19b0fd6 0x47e230843f16ae 0x43e3d9810f0fa9)) (q (w 0x48e2e088430b89 0x20620a9c9bd1581 0x61e04e87c10516 0x4f2095c4810255) (w 0x2c720cac2f10826 0x50c045419b91a6 0x2d439c819e8117 0x15cc25384a50766))) (q (q (w 0x224400540b58ae2 0xecc539857914ea 0x17a005c15f14d2 0x12dc2ba81bb02ca) (w 0x2bac02fc29d0456 0x10c0bf881b013a 0xf8c08d800482cb 0x3d406a80d30132)) (q (w 0xafc056817304be 0x13ac1a385c30a0a 0x1f8c49784db09d2 0xcb432c86650c82) (w 0xad41a6866f0652 0x19b433986770ce2 0xebc2608a55100e 0x205402a88db0786)))))) (q (q (q (q (q (w 0x71c01787f10706 0x1e543d681650b1a 0x1ff404e87330eca 0x16e4070895a800b) (w 0x201c375811500be 0x2a5c5fe846b0ce2 0x8ac065881b02fe 0x27414e80dd005e)) (q (w 0x27400d8005800a 0xa7427c881a80bf 0x5b43f886eb0022 0x1ff404e84b500da) (w 0x4602f8815000a 0x4400281cb0139 0x1eb42e987d2800b 0x4604e82a1052e))) (q (q (w 0x20f43f18ae10f59 0x7cc40d858d006e 0x1fc4002881500aa 0xbfc0db405f80da) (w 0x24bc33681711102 0x10c2028011130a 0x122c25b881b0f5a 0x274197805f005e)) (q (w 0x1b43f88807000a 0x12d42f180048023 0x24b202fc09d0022 0x12540b881b70306) (w 0x19b4339883310b2 0x12d413f80ad078e 0x154c02a812b0fa6 0x10c002809d0022)))) (q (q (q (w 0x206c273805f0f5a 0x154239881480ab 0x4425a8005167e 0x1604e829d013a) (w 0x4622684490019 0x9e202ac6e90499 0x17e24084af17be 0xcd4317866711bd)) (q (w 0x198c46f40998346 0x1e2427385610d82 0x27604280870962 0x26404e828b0f19) (w 0x2f143bc409d8f22 0x1df404e8087038e 0x26614580988197 0x2643c6844b0195))) (q (q (w 0xc9449a409d813a 0x1afc1a081a90ab6 0x1a9447386670bde 0x1e4427389ed0d46) (w 0x12c42c681770f12 0x32e0428081010e 0x26a069c0990f19 0x8c401140d58306)) (q (w 0x1df43bc87710ed2 0x71c44e827b053e 0x2643c68b3f0896 0x27404d4023813a) (w 0x21404081a88133 0x3fc0f040dd82ee 0xaf443a84d30c06 0x374314897d0eea))))) (q (q (q (q (w 0x14ac24080990306 0x25f43144099813a 0x60c08c80dd0eea 0x2b3c04d8875062a) (w 0xb4c42040e1813a 0x456314897d0eea 0x26408a80d501b9 0x14ac04e848101c2)) (q (w 0x25f417087748133 0x26c0c180dd0c52 0x2cc0b4819f013a 0x27424081a30136) (w 0x7341bc40998132 0x6a413e81830ee2 0x204360862b0356 0x5dc04e8481010a))) (q (q (w 0x2643c484e70ac2 0x8c3c88085010e 0x21c26e855c8047 0x15ec2a98053010a) (w 0x12c032804700c6 0x1de204cc04900ce 0x25f439487750142 0x2b406d86151166)) (q (w 0x20404185e30ed2 0x2c8c21c40818962 0x15fc065409b8812 0x26c3be85e30ef6) (w 0x9f414487710ed2 0x2ce59e86c0813b 0x2043c480530aba 0x138404e8085010e)))) (q (q (q (w 0x11c03180230af6 0x124033804b00ca 0x20404d877c8103 0x11c031857b09c2) (w 0x124033804b00ca 0x2cc04c40818046 0x19402380630af6 0x8c02480670096)) (q (w 0x2043c8802f0f12 0xe8c3bc402381a6 0x1de2040c02300da 0x21c04b409980da) (w 0x298a042c515010a 0x1a444f6877509b6 0x2cd4360850b0346 0x1e4401787890a2a))) (q (q (w 0x12c01187510102 0x1940248067008e 0x5441a2408180c6 0x11c02580230ea2) (w 0x18c032804900ce 0x8c04084ec8047 0x7404087948047 0x8e06980230efa)) (q (w 0x20617089810ee9 0x25e217843509d9 0x26e1d98a7508ed 0x20604085df0ee1) (w 0x14f43c484cf0af5 0x4ec3c883b90a66 0x11c024829d167e 0x19c03280630096))))))) (q (q (q (q (q (q (w 0x164011876d096a 0x1e54040878d003a 0x20414e878c813b 0x12d459f80230eda) (w 0x8c3b680810f1a 0x1df454f89948167 0x101430987690bc6 0x2043c684b5010e)) (q (w 0x1e4404e80230eda 0x1df2065c2310166 0x7bc47c87690bc6 0x1dd44be82c50dee) (w 0x12d406587790142 0x8c3b680810f1a 0x2760598791013a 0x1e3404e84190ee1))) (q (q (w 0x276011876d0102 0x1e52059cb570f11 0x2043c6801d010a 0x11c025809d0ea2) (w 0x18c032804900ce 0x21415c877c810b 0x19c023804b0ea2 0x1e2403180650092)) (q (w 0x2740368779005e 0x1df2042c0810f1a 0x1d44041801d054a 0x12403380470096) (w 0x1de4202806300ca 0x2043c6809d00da 0xa92065c0850f22 0x11c02587510106)))) (q (q (q (w 0x18c032804900ce 0x1de40428791080a 0x2043c6809d00da 0x1df424580b281a7) (w 0x1da4065879501a6 0x2043c680230eda 0x11c025809d0ea2 0x18c032804900ce)) (q (w 0x11aa011c0850f22 0x743ca843f080a 0x2743a880810f1a 0x12403380470096) (w 0x2143c8806300ca 0x11943028694808f 0x11c3be80970802 0x2143c88083010e))) (q (q (w 0x1e3404e80990046 0x2944dc40238102 0x12d429e813a808f 0x6ec0c98b8e8093) (w 0x784269404b8372 0xc440ec84a309b2 0xee41e140638902 0x19e51e87d080cb)) (q (w 0x173437c867100c9 0x2aec2e74081952e 0x163404080a1001e 0x19605080648103) (w 0x22cc032897d001d 0x19ec1e540658b1a 0x129419280650107 0x12400280810a1e))))) (q (q (q (q (w 0xcda032c481096a 0x2fb407782670392 0x301427380a1001e 0x1942168c0b152e) (w 0x12d4040850f094a 0x160402480050902 0x220c38240658b1a 0x20624084a511c6)) (q (w 0x8941868b8f0375 0x14fc0068157027e 0x30c0c984330102 0x15c16280e48103) (w 0xcdc18a86e880af 0x15c28784a500c6 0x10c06181930902 0x14fc18f805480af))) (q (q (w 0x5f4007808100ae 0x16342c080050902 0x30c0c9804906be 0x12d403285e30086) (w 0x261202ac42d053a 0x8c413f826d13ba 0x10fc3a487c50f3e 0xd7c00280550142)) (q (w 0x10c06181830092 0xa7425a80650bc6 0x1e7c09283cc80ab 0x15e06781f30e92) (w 0x15c3e889450f55 0x163400280a100af 0x1942f1804906be 0x202031c055096a)))) (q (q (q (w 0x15403180570022 0x16342c0800502fa 0x178c021804906be 0x4625a829d00ca) (w 0x11cc35a83990af1 0x442958acf0456 0xbc3f64011896a 0x106c09040498fd6)) (q (w 0x5e407a82aa80ab 0x126c248832902c6 0x1aa434d86530932 0x143c4be888b0afa) (w 0x200c395875d0aee 0x13dc1198369057e 0x154c46180550092 0x8c01782d50fbe))) (q (q (w 0xed45d78a4e80af 0x1f7c46180550466 0x240a02ac02f05aa 0x8ac44587bd0d36) (w 0x1f7c119805500ae 0x1f7a02ac02f05aa 0x8c411987cf05c2 0x13dc02a85c70bfe)) (q (w 0xd5c1f54055805e 0x230c16d845f06b6 0x120426884d305aa 0x117a02bc52b09ee) (w 0x1d341cb82c105c2 0x5a4105819f05d6 0x7f42698365095e 0x15c2e38377005e)))))) (q (q (q (q (q (w 0x120427b852b09a2 0x105c1db82c080c7 0xddc0318a71108a 0x14ac26880570b8e) (w 0x15602a84f70902 0x2cca02bc4b508e9 0xcc1a1865f123a 0x7c4116402d805a)) (q (w 0x318c3ef4033861a 0x196011886080c7 0x17ea040c0230bf1 0xb403440858046) (w 0x8c30340698046 0x8c4134087805a 0xb42ed4097805a 0x27601187768133))) (q (q (w 0xb601680230e49 0x101a059c02307d1 0x47c3f540238046 0x3643d540c3887e) (w 0x1a404040cb8f7e 0x30e0618a1881a7 0xca04cc0990101 0xce14f815f160a)) (q (w 0x2a643de827d0f9d 0x10bc02c87ec81ab 0x202a06cc7f918e6 0x242d9407580ea) (w 0x202c14087ca81b7 0x14e029807481bb 0xd203ac50f15ce 0xbbc006403585f2)))) (q (q (q (w 0x396174800c81c3 0x21e0438627031d 0xc3a07aca5b0439 0x182a03bc07b00ee) (w 0xad4094822d053e 0xbc2c68ad109fe 0x298c17087c505aa 0x17843f4407b8f16)) (q (w 0x298c00284db00f6 0x1fb402487e505ce 0x45612384d080f7 0x1bac46c89110fd5) (w 0x112c1eb411b8ce2 0x1fa414e80cd09f2 0x216446c87eb12ba 0x47e05683c90ce6))) (q (q (w 0xf2408f811b0fdd 0x191c2db411b815a 0x47e08d858d0fde 0x1fac25b83dd1761) (w 0x16cc06d84db09ce 0x3c23486eb0fde 0x16343f7811f058a 0x15c3f3411b8236)) (q (w 0x141e987ef16ae 0x1e7c24587eb003a 0x16345c040578236 0x46c3cf83d300ae) (w 0xd5445a87e680af 0x164402480570fca 0x46e08d879f0b1a 0x46c08fc16f0fdd))))) (q (q (q (q (w 0x3da02bc0570fca 0xf0c33886eb13fa 0x15c002811b0fde 0x2d5c23987ea80af) (w 0xee400e80050fde 0x11cc1dc411b80ae 0x25a43cf412180ae 0x4843f584e70bc6)) (q (w 0xee408d87e7096a 0x1f9a08dc0570fde 0xd9c3f4803f056e 0xff414e8b3f14aa) (w 0x16342c8804900ae 0x5201fc11b005e 0x43a02bc185040a 0xfc2c8802f00f6))) (q (q (w 0x47c002411b88ba 0x1ee2c8807a823f 0x46e002811b023d 0x1e7a08fc519012d) (w 0x7c43e2803304de 0x1e2c16a89cd05c2 0x5dc50086a50c82 0xbc16b80370fd2)) (q (w 0x1ecc2c880490b1a 0xce08d87e5007e 0xc840e28003069d 0x86c1c580810c66) (w 0x31ec519836d059a 0x21e40538a050c6a 0x239c35786ed0d7e 0x28040ad869b10b2)))) (q (q (q (w 0xfc3d987170a26 0xcc3f782a3000a 0x178c5bb879e8007 0xde01f87b30962) (w 0x1f9c4cc82e10f89 0x1a6c4408005006e 0x1f9400187eb10e6 0x1fbc01f87b30236)) (q (w 0x1912001c7e90066 0xde0bb84290d3a 0x1e7c02282e51211 0x1f1408d87e5006e) (w 0xfc3d987eb09ce 0xce17080330fde 0xde2bb83b30475 0x6240d3897b0c51))) (q (q (w 0x1f1413e823102ee 0x12601f87b305c2 0x1f9c25884810169 0x1f9401b82170092) (w 0xc01982e10236 0xf740014049807e 0xb8c02440038066 0x178c30540038006)) (q (w 0x136c4ba87e70962 0xcc17087c50006 0x46c3f2803f0f66 0xfc59487b28007) (w 0xe001800f0466 0xee401f8a4d0f65 0xce001801d005e 0x1faa018c3a10061))))))))) (q (q (q (q (q (q (q (q (w 0x16bc1dc8033147a 0x13d2024c003003a 0x8cc0bb825d04fa 0x190400e807b001e) (w 0x1ecc3f48a010d4a 0xfc00180490fde 0x170a03dc0330fd6 0x1ec15f80a781ea)) (q (w 0x1fbc2c68033003a 0x2932019c0030092 0x1ecc0198a5507fa 0x1243f7858d007e) (w 0xcc2c987ec8067 0x12647587f2807f 0x8203dc2650939 0xca010c5d90a72))) (q (q (w 0x10d4217800500b2 0x1d207ac7f5016b 0x1d64f8899f08be 0x2a5c2168af1122d) (w 0x2d43f9411b8b96 0x2ac0578098816b 0x2ae08887f68133 0x242037c06f0d11)) (q (w 0x9ac2e58a970026 0x3a088c5cb152e 0x143c10841218ee6 0x1bdc24085cf0236) (w 0x14050800f12fa 0x1c54b804d096a 0x6140b0411b885a 0x1d425341258022)))) (q (q (q (w 0x19342e7811b0a1e 0x48458e84b50dca 0x13424085910b5e 0x3c4be86f70156) (w 0x1c0028a970142 0x4446c4075885a 0x1d4090c0910237 0x2a5c02680a1001e)) (q (w 0x444026c42d000e 0x28ac01080b480eb 0x1340888005085a 0x25cc0ba8a048043) (w 0x13407a80ab00b2 0x1d400282e7001e 0xae440940218042 0x164019801d0ff6))) (q (q (w 0xb9c0188780809b 0x276c4068325000e 0x19cc42c866512ba 0xee402688050786) (w 0x204c00e87fb00b2 0x2f40c4881e8063 0x12dc25887bf100a 0x7402c81ad0062)) (q (w 0xa7c06587d0809b 0x201432485a71136 0x1e041828a7480eb 0x1d45158533008e) (w 0x342023c04d0062 0xd5403ac7d10462 0x13429980a5175a 0x30d2055c031008e))))) (q (q (q (q (w 0x2eb434182a10c96 0x2ac3248c4b0b4e 0x6b4018804d008e 0x277a018c01d00b2) (w 0x11e3fd83b908fa 0x262026c1a311f9 0x5e40b989010652 0x1a6c24584911026)) (q (w 0x222c35483b90806 0x8c4417897b149e 0xc402881b0e5e 0x1343df803100da) (w 0x11a026c0750fa2 0x16b2023c3b91226 0x206c14f800f0076 0xee02680750062))) (q (q (w 0x11c14f81a30301 0x28403a88130062 0x12c42d6403b8076 0x13403a829f0076) (w 0x257400d88128077 0x8c4406888b0d36 0x1efc15081bf0022 0x1f4403a804d0076)) (q (w 0x4c1dc8a4e8037 0xee3e882310236 0x1fbc05089c1001d 0x206c01d81ed178a) (w 0xc460587fb0fa2 0xd6201dc01b07a6 0x302c01d880500da 0x1d400d803107a6)))) (q (q (q (w 0xee02388128037 0x1f44644823115ed 0x22c037401b8036 0x12d40d284810256) (w 0x2840368013024a 0x11c6448af6808f 0x6c050800f0466 0x1be0d18992809b)) (q (w 0x312c62c83d3024d 0x293c33d866d0772 0x6c119897d120a 0x134377806f0f7e) (w 0x2eda037c0311036 0xc40d880506f6 0x5203ac031009a 0x6145ea8c030112))) (q (q (w 0xa5c03a835f024e 0x6c03787e10482 0x274407483c6802b 0xf4c037c91d117e) (w 0x12441dc869b0d46 0xc40d8c89149a 0x1efc0228031009a 0x9d400d8299002a)) (q (w 0xb843f04015802a 0x6c3d580ad15fe 0xee423e846a80eb 0x134018848b0ff6) (w 0x1bc351408980ea 0x1be1e984910d36 0x134001881b0076 0x6c03a82990062)))))) (q (q (q (q (q (w 0x1bc40d408b808a 0xa64018804d0006 0x155a001c01b00ea 0x11ac1f28805064a) (w 0x206c37780030772 0x22c00a804d0062 0x2012001c0451912 0x204c01d812b0186)) (q (w 0xc4026801b1036 0x2012018c003002a 0xc01881a50112 0x8a001c0150036) (w 0x163443f40158506 0x1e9428b87a68037 0x159400d802f15c2 0xc6001800f0b1a))) (q (q (w 0x1e6a01dc4270755 0x8c401d404d92d2 0xeac26d801b009a 0x6e001803105c2) (w 0x1a3a018c02108d5 0x7a442d403b92e6 0x1fd41c9803b0142 0x1fcc4b980308077)) (q (w 0x2d4c2e8403180da 0x1fdc02c80050042 0x1340f98032809b 0x2ed41f2404d8fee) (w 0xec01080310962 0x20a018c973009a 0x2b3c4be83250042 0x1b405084b1001e)))) (q (q (q (w 0xc601d804d0062 0xee29980a50b49 0x1c42026c61b012d 0x1bdc46980db0242) (w 0x3c03680310812 0x842e8406f8142 0x2ada037c06f000a 0x1bc01980050862)) (q (w 0x2a940c5406f8062 0x2c2401840758066 0x226170800e8107 0x244e140838106) (w 0xe941d08239020e 0xb9c070800f00ce 0xc420485af004e 0x22e037814d0106))) (q (q (w 0x22e045829f1371 0x36c03382c70dd5 0x3c5158027000e 0x10242d7808b06a2) (w 0x1e041806f0062 0x28a045c16b17e1 0x15fc051c0a505e2 0x53c06080f6814b)) (q (w 0x167c2ce88891766 0xc42048045014a 0x84003808300de 0x29425a80a2814b) (w 0x1e003857f00de 0x129429e80091249 0xf9403383250462 0x3252033c4090b5e))))) (q (q (q (q (w 0xc42d784b10c62 0x28e00380210106 0x169464a857f00cd 0xc42d783d70076) (w 0x84003808300de 0xc4c3e440078146 0xc4204846b0812 0x1e04180070042)) (q (w 0xcc00281f3019d 0x4a010c007003a 0xaea008c06d0022 0x1a6c33680139206) (w 0xc631282311116 0x8201dc00708e6 0x14348800f0142 0x8601d8007003a))) (q (q (w 0x101405481e30509 0x33c056827f0462 0x1b43b1871b0066 0x16bc01d802111b6) (w 0x21fc003801d000a 0x1c3bd8021800e 0x19e4fe80888077 0x2b41e386710dd6)) (q (w 0x15c0198763080a 0x7400285af008e 0xec0218021000e 0xec51e82d0808f) (w 0xee0198405008e 0x11c01d80a10171 0xee003801d000a 0xec01086b700d9)))) (q (q (q (w 0xcc20280668077 0x10140108ab5008f 0xf1a010c03b0066 0x4da01dc0ad0ce2) (w 0x31e426d80090962 0x740028b1d1722 0x3c0368021000e 0xec37540578142)) (q (w 0x240c3cc403b80ae 0x15c375850b0076 0x142c33880128077 0x1bac02380308027) (w 0x1e9a009c03b0026 0x4c00384e708e6 0x6643754031815a 0x4401980310992))) (q (q (w 0x293a018c0210026 0x10142db892f04a2 0xee01080110066 0x101401d89530dd5) (w 0xc401080110066 0x7cc01340138026 0x84008848b0066 0x2e2008c0070026)) (q (w 0x1c00e800505c2 0x2bcc003401d8022 0x740098011008a 0xc6c03f8cba803b) (w 0xe841d28381025a 0xecc484861708fe 0xa7c0758b7d00f2 0x2422018c3d302be))))))) (q (q (q (q (q (q (w 0xa7c018888901ca 0x44022801d07a6 0x842bf85810026 0x8ac5824007800e) (w 0x4e48389cc8023 0x1b5a00ec29b14ed 0x136c45240218336 0xee08a85d88063)) (q (w 0x170a023c4f70a5a 0xe842bf84d5055e 0x14e427b8867008e 0x11e17b82f5001a) (w 0x2843e987730f85 0xebc5e2803300b2 0xbc3e6801b0f8e 0x1f241aa80070fa2))) (q (q (w 0x1f1c3e6809f10ee 0x1f4400d808d005e 0x6a02bc591000e 0x1c3e84067800e) (w 0x23b44b8406f805e 0x71c0d9806f0f9a 0x15c3cd87c70fa2 0x15e003801b013e)) (q (w 0x1be24e8017010d 0x34a03cc0070005 0x8ac5344083844e 0x25f417087d48113) (w 0xcc3f682810f8a 0x23601987ed127a 0x1f544be86d7007d 0x123c12b85b4807f)))) (q (q (q (w 0xcc2ca87ec813f 0x11ec1fe81528147 0x1ecc18380330fda 0x22ac56040a58456) (w 0x1fc4054c0330fda 0x1ecc052842d0492 0x20a052c2070456 0x20cc16583bb0e12)) (q (w 0x165c36b86d511a6 0xcc3f68717161a 0x233c23d40838462 0x15fc3a28225139a) (w 0x22a459887e90032 0xcc3f685950daa 0x4f43f840ab8fd6 0xdbc06940ab8156))) (q (q (w 0xa1c118824314ce 0x1f143f889fb0596 0x158417082e7071e 0x22a441981170ab2) (w 0x1b5446986390d86 0x139c2ca86d70dba 0x2943f580ab0fde 0x85c01987ed0e2e)) (q (w 0x2961838301040e 0x120426981e71399 0x24c3f787e70b8e 0x157c26d84e70a2a) (w 0x165436e86c30ac2 0x85c01987ed0fd6 0x1fbc56987d48157 0x1ecc0068a4305ca))))) (q (q (q (q (w 0x8ac1d9856f0ada 0x81c01987ed0156 0x1fc405283ad0602 0x1342052c2070282) (w 0x1fa400c857f12de 0x165436a88a91662 0xe5c1d887eb1186 0x6601987ed0766)) (q (w 0x171a055c2e30475 0xcc3f68031141a 0x42c02680948063 0x1c2458686e300a2) (w 0x193c454883314ba 0x218c2ca86d70daa 0xafc46183b50fd6 0x8c405587d50062))) (q (q (w 0x1fb400c83790f8a 0x6609e87f10066 0xc0c20f88e108f5 0x230459840319186) (w 0x107c2e384fd0fd2 0x13601987ed00ba 0x171c23d815d09f9 0x1dfc0cb87c480bb)) (q (w 0x1f540878365095e 0x1744e6805b0dd2 0x17443f4842d0902 0x154c45488331662) (w 0x1fb445887e7009a 0xcc3f688970066 0x1fc401987ed0062 0x1f9a018c019027a)))) (q (q (q (w 0x1b5425988a90a0e 0x10b405485990f66 0x13dc48587e90ad2 0x1fac2bb85790026) (w 0xcc3f680190062 0x6609e87f1014a 0x11ec028815f0e91 0x1744170842d0f8a)) (q (w 0x234c4548833022e 0x16541fe86d70daa 0x2942bb84db13ea 0x4f43f880190fde) (w 0x1f12018c0330fda 0x1f5437182e10106 0x1fbc36a80211152 0x1fc401887eb0146))) (q (q (w 0x1c12018c13d0032 0x24c1cb83b10902 0x22a43ea85cf0156 0x1f9c05186d50042) (w 0x643f785531162 0xcc3f6813d0fe2 0x2a6c3ea40198062 0x643f583b30156)) (q (w 0x23401987ed0062 0x861bf81dc8033 0x1fb2018ca6d17c9 0x143c0468033115e) (w 0x1c0c3e240198032 0x1fc42ca86d705da 0x13601987ed0032 0x1fc4026828109e9)))))) (q (q (q (q (q (w 0x6601987ed0032 0x13603485f30685 0x173a028ca970ba1 0x1443f8402d805a) (w 0x1b54454803f05ce 0x6401987ed0b26 0xce17781088033 0x1f7a01fc0051031)) (q (w 0x163403c4051801e 0x19c434b80748107 0xb3c2e886f90dfa 0x2a5c02b822d053e) (w 0xb9c05082e1000a 0x13fc27e83fd0252 0x48c15a802f1086 0x19c03c8a630b1a))) (q (q (w 0x1416a80a6800b 0xbc2c6801b0142 0x1e2002c0070006 0x141ef4075805e) (w 0x24e02c8018811b 0x324c3b78b3b0f31 0xdac00c409584c6 0x286002800f0466)) (q (w 0x1e5c3fa85ff14a9 0x1fdc3f981e9065e 0x6c2c6802f0142 0x1400780070006) (w 0xdac0b3400380da 0x9c0028a4b0032 0x16a41eb82ed00b2 0xc03a808311b6)))) (q (q (q (w 0x22c07083a50e5a 0x20c46d805905e2 0x1e001803305da 0xbc404581d101c1) (w 0x20c46d80590902 0x3e001803305da 0x3c05382bf0129 0x10b4003829f05a2)) (q (w 0x236c02c80750066 0x292c02b80030106 0x1603c800505da 0x20c00288db0119) (w 0x32001c0670006 0xe9c3ef40058a76 0xc3a003c0030f9e 0x65451580df05e2))) (q (q (w 0x228c153897a801f 0x6e34083e111a6 0x1b5c00d87030fa1 0x100402c80190b26) (w 0x6e17680590032 0x6a013c5450fa1 0x16400c8027085e 0x6e176824505da)) (q (w 0x6c3e385450fad 0x6e173819505da 0xea013c3771625 0x13dc0ca852d0afe) (w 0xb6c01388c2805f 0x13dc01789610b86 0x9e0ca852d008e 0xbb417380630585))))) (q (q (q (q (w 0x3c401819501b2 0x3e00180270036 0x6e0da829b0085 0x200a013c003097d) (w 0xc3d4402f8006 0x10e00183d88077 0x163a023c003102d 0xc40840578006)) (q (w 0x19e00187ce80b3 0x1caa036c0031015 0xc3fc40758006 0x20e00187bc80f3) (w 0x30da045c003035d 0xc53c408d8006 0x2860018938812b 0x18a051c0030441))) (q (q (w 0xc06c40638006 0x29e00180d4814b 0x522001c00301b9 0x55447d83170b0e) (w 0xfdc00c40a98966 0x2e61f98018816b 0x20a05ec0f90151 0x304c01f40c18226)) (q (w 0x32624080c88187 0x262020c3750081 0x10d400a401f803e 0x2661178018802b) (w 0x62065c35d0031 0xd8400c40cf86c6 0x34e20a801881a3 0x6206ac4170031)))) (q (q (q (w 0x113400c40d98892 0x37620d801881b7 0x6206fc1030031 0x3ec00c40e181fe) (w 0x3a620e801881cb 0x62075c1050031 0xfe400c40f587ea 0x3de1ed845a8033)) (q (w 0x5c04380010165 0x137402c4001893a 0x12cc041408780da 0x341cd8571149a) (w 0x28ac2998077029a 0x1de03c809307fe 0x126c032803500cd 0x1aa429c850f00ea))) (q (q (w 0xf2c19883cd087a 0xbc04980a50cf6 0xffc2d180870a66 0xba01ac0790126) (w 0xffc26d807708d6 0xd42f280790126 0x18c4fb4035810e 0x1de4fb803e80cb)) (q (w 0x37446140f98986 0xab207dc5c30b82 0xf3404280970272 0x194445f865b15be) (w 0x1484291860d017e 0x1e403a80f900ee 0x8cc01f84e509c6 0xd6052806d006a)))))))) (q (q (q (q (q (q (w 0x2d042e3853506f9 0x323203bc2d503fa 0x136c445866d0c1e 0x2fe01a80510146) (w 0x19a07cc0dd00c1 0x14405f823105c2 0xbcc0334035806a 0x172205fc23100a2)) (q (w 0x3a407c40ff9772 0x8ac00d807281f3 0x1ce04c80b88037 0x1b12081c0a50585) (w 0x110c0344105865e 0x130c0e080810baa 0xaac15480f301e2 0x2d22078c6510df2))) (q (q (w 0xba083c60d0df2 0x41c01f813511d6 0x41e300885f0986 0x8a4050c1330141) (w 0xfa084c5c7139a 0xafc0408109005a 0xab4154810d01e6 0x138c03a84db020e)) (q (w 0x1be42be865309ca 0x10b407a402d8c1a 0x297426180ef13ee 0xafc2be86530552) (w 0x35401f85810b8e 0x136c016809301f6 0x18c028806700da 0xea016c035010e)))) (q (q (q (w 0xb4051406384fe 0x8a453980aa805b 0x3be16a85c7139a 0x8c417181c3006d) (w 0x27341738229007e 0x136c16a85c7010e 0x240238067006a 0x3546464009805a)) (q (w 0xb401a84db0146 0x36423d40098012 0xea41bc402d8766 0x4e2e3846d0026) (w 0xba41c280f101b1 0xb5402882330c1a 0x139401f8013057e 0x136c05182ed09c6))) (q (q (w 0xd4004806d00ea 0xde1bc80088027 0x25401a81df0145 0x4c01a80370766) (w 0x14441a803a8027 0x4c18682e10522 0x2734114800907fa 0x14201bc0350146)) (q (w 0x57c01d82e1106a 0xd400483fd006e 0x242e380a28013 0x3d2004c01309b6) (w 0x354039401381d6 0xde0048086806b 0x62039c28b0181 0x230c00e408781c2))))) (q (q (q (q (w 0x11fa00ec5011216 0x250c03340a3939a 0x3c6033894104b6 0x1c6440e83850061) (w 0xb5448581df076a 0x2e2018c8c305ba 0x36405c40f38196 0x344268410781a2)) (q (w 0x2ec453980048213 0x33c00c40058456 0x75c098809900e2 0xa04078407181c2) (w 0x436469809e8217 0x3a4038410f91ce 0x8c4213407182b2 0x29410c411181e2))) (q (q (w 0x44e023805900f2 0x31c34d86e5013d 0x74c064409f808e 0x142c08640c7801a) (w 0x18a064c6f90dee 0x72031c0f118b6 0x1014016401d8456 0x45606a85c6821b)) (q (w 0x273208bc0cb00c1 0x46e58285c7044a 0x42208bc11709a1 0x47a084c4810a7e) (w 0x344055411f8a36 0x48624084d101a3 0x11c27380c90b9d 0x326061810b00b2)))) (q (q (q (w 0x134c02881bd03e9 0x164273809f0242 0x145401780470902 0x30c064850f00a6) (w 0x27e08580590222 0x32609a8957005d 0x1aa406481e500f1 0x27c0498003021e)) (q (w 0x42c023805909ce 0xe408980928193 0x11c02c84e70192 0x1b2204fc09f0216) (w 0x4d4017813d0a1e 0x32608580f10462 0x1e41ff831301e1 0x326049810b0192))) (q (q (w 0x43e01b883f01e1 0x16401785150d91 0x32406180f10462 0x14fc05541138216) (w 0x10401441218242 0xc02987828053 0x30c08580590083 0x51c61040538192)) (q (w 0x32c00c80b9070e 0x171c07d88c30b02 0x14c09081090676 0x1174089809f0222) (w 0xffc48989de80a7 0x2942e841238862 0x2c62092c10b08ba 0x3c41188b4b0a1e)))))) (q (q (q (w 0xf2412c82a8824f 0x1be437b86710c9e 0x14409381bd024a 0x44424081090156) (w 0x48c07483fd0462 0x14c02080f10216 0x164089809f0246 0x10606480c30216)) (q (w 0x6405c8147018d 0x6608480cb1642 0x64029c03710b5 0x8c407d857f0b02) (w 0x230c0ef80f10216 0x44408d82d505b6 0x43a00cc0a700c6 0x52c07340b98216))) (q (q (w 0x3174590800d00fe 0xdcc1d880b90902 0xb7413d84790146 0x77c46182d505b6) (w 0x4440af80a70236 0x53407b407f80c6 0x230c23783870742 0x1752051c11b03be)) (q (w 0x135c28781bd0dfe 0x28c23d83730042 0xafc11880b90902 0x57c0ef88c301e2) (w 0x14400c807f087e 0x18c088811b05aa 0x66061810b014e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7261357677332027069981705548005399),(1,128655075131449),(2,9408924974860010332318),(3,837769596450570334),(4,132506855604333),(5,72846340934455336969306265),(6,13825851550),(7,17114734827),(8,1085491217872265369),(9,67103500501866938325287002),(10,4685909874125402480644),(11,196819494158383),(12,76776124638485471762497593),(13,8892375605646489600164),(14,1139543212782067865),(15,342309858516942869),(17,3579091720554154237956),(18,991257),(19,16108036264),(20,129206375194810),(21,9335151508813493272732),(22,8892344074404334141530),(23,15436021862),(24,76776124683521467566440608),(25,17114652894),(26,9335065933272539480154),(27,15704457325),(28,17114685665),(29,10201530392),(31,17046683768),(32,131953609941049),(33,1777816),(34,1376393),(35,16912449656),(36,1612415125469118560),(37,70126220784692042401128584),(38,99134795215752356383932440),(39,139104127639741),(40,12483231802),(41,15704457266),(42,139104396075128),(43,2064629),(44,16107110512),(45,9335124487216131694765),(46,76473229073771915504124092),(47,581901641235950890175106957470),(48,13691617436),(49,12215058489),(50,6863008520379176960094),(51,12214796342),(52,213860246470686),(53,563009331009093652),(54,15704457322),(55,886396200846194710691126198302),(56,76473228907119483609620570),(57,11275280441),(58,983045),(59,76473450484245343990407337),(60,15033368672),(61,13208332666024390746135),(62,208915598811213),(64,1747438439814627332),(65,11275272232),(66,1769956437951479812),(67,8117513259417175564378),(68,8892344056810604667033),(69,8855509139100660187321),(70,1144046259231064184),(71,572019281996005414),(72,139653010489403),(73,2089050),(74,123709958095056),(75,215509513912350),(76,14161297498),(77,72846340934462485942624432),(78,31132459499919444575141892),(79,138554572718137),(80,9408924974859540627576),(82,15033368671),(83,12215189561),(84,8892402627245260595369),(85,1687739),(88,13020618931),(89,23576045938027306682605586),(90,999920077112557658),(92,15704965177),(94,8892371076209278525598),(95,140195786080307),(96,11274756136),(97,139650191573049),(100,17114251321),(101,129206375243866),(103,129206240960602),(104,129206240895066),(105,123709890863194),(106,139103322218586),(107,9371999958216127406176),(108,123710025097306),(109,123710024704090),(110,139103053652058),(111,102815008776282),(112,102814874558554),(114,87421711769690),(116,139103053258842),(117,873801142919979098),(118,1103509467558240425),(119,9335137998565172584635),(120,12214280246),(121,8670969634721139105882),(122,999920077649428570),(124,139103053381722),(125,139104597409882),(126,9335151512109880639664),(127,9335151509363249217723),(128,140199947345976),(129,123153356218418),(130,6912622614),(131,8670983145520021233754),(132,1062978720179544154),(133,12214804537),(134,72846082657520305287700573),(135,128655075246137),(136,15906291769),(137,131956831862841),(138,1139540463197847642),(139,71939794188743395593388122),(140,13020651699),(141,9335115474516768530585),(142,8892389116447317893286),(143,1765480880501809182),(144,1062978720179380314),(145,69826572460123),(151,7248207913),(154,17114652897),(161,1044962122311393487),(183,8523849825),(189,71335294173751263377039523),(195,139649252048953),(198,123157517115488),(200,1540357528612962398),(202,140203907703009),(204,28253716501),(208,32439351566374),(210,1085496718316200105),(216,69826572509281),(232,1040455773703495846),(235,1058449279075770522),(244,123157785346099),(245,1396148323836420121),(251,62129588412507),(254,1085498367919579305),(255,25301565622),(256,68726724984868),(260,417),(262,846779546229661850),(263,1523770),(278,8855283933277144285344),(298,12483739769),(349,186928252256296),(353,6912983090),(367,138552223965370),(398,3088505),(411,13826056386),(437,6510305330),(440,121),(444,1687735),(454,210015244394575),(477,25502392349),(480,1062978719843999914),(490,32989107339305),(498,6308986950),(499,3449191),(521,132507192090782),(539,9335137992517120098464),(638,139104127639708),(642,139650460008499),(658,196821105041487),(690,139104597401825),(733,68726725247036),(750,884756),(751,991287),(762,102265856090152),(767,1810482),(768,3473458),(774,3448882),(776,6308806706),(783,3506226),(821,25502392365),(824,3449173),(830,210015244574767),(840,131952670662715),(848,1085495068377850032),(866,4698030102),(868,7382818866),(900,115463853326510728799469599),(908,139651869786294),(918,1148547113099509926),(920,8670987650768714547362),(933,227065191194718),(1040,8120631346),(1049,3383607),(1060,1720444883825385569),(1061,1099007517198532786),(1063,51681006379033),(1068,3481957),(1069,884786),(1071,3481959),(1083,62129319977054),(1085,1071985917487964323),(1093,3383346),(1095,25636626463),(1108,3383679),(1113,3416405),(1115,1071983718196240547),(1119,3514709),(1121,16980213949),(1126,495452587550982185),(1139,3416421),(1140,23019331640),(1154,3383355),(1157,139104396091548),(1166,3383639),(1167,3449175),(1176,3088725),(1181,8523817054),(1183,28253716516),(1191,139104597278877),(1204,884761),(1213,3416114),(1214,3416123),(1216,991291),(1218,2785305),(1234,7248240676),(1235,66526762287160),(1245,1220644),(1246,3088476),(1247,572019282264465502),(1248,69825297080375),(1254,139103322218668),(1256,188025011920918),(1265,230905965559902),(1269,69826236997735),(1280,195720653922345),(1284,60480052510790),(1291,3416172),(1295,25637544063),(1302,28186763361),(1304,2916589),(1305,1657393389933281360),(1317,12483739699),(1318,753705),(1319,753714),(1342,28186763355),(1343,69827109281848),(1350,76473598080719780161757392),(1361,139650460008569),(1363,8120582185),(1375,8523595835),(1406,414364154825424916),(1414,210015244656687),(1415,8523669583),(1422,208915598811195),(1429,483369),(1430,8120631337),(1450,7382859879),(1455,23891779661),(1464,335892),(1467,335897),(1475,1139544862318403771),(1477,22818037837),(1489,8120631351),(1499,69826371182683),(1500,139101912670395),(1501,13691756731),(1502,30790016974873),(1522,139104060408012),(1523,1040432131183288470),(1548,129758144512175),(1606,139104060407995),(1607,1540359730857066590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2194786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xb5400c8029021d 0x10403c811b1186 0x29c04f80c90226 0x66085811100c6) (w 0x161c24380eb0579 0x841e080aa8043 0x33c24384d08043 0xbc05081028053)) (q (w 0x8ac17880050966 0x30c3068a7c800b 0x3c41188019000a 0x10608580a70222) (w 0x34c16f802d0155 0x1fe132849e805b 0x131204fc32f0d8a 0xbc29580030012))) (q (q (w 0x8c430686b3013e 0x1444be86a901e2 0x24c018802d1776 0x18c044815f0082) (w 0x42c00c827b014e 0x51405a83490a1e 0x8542ea800d085a 0x1bdc38c80c30a1e)) (q (w 0xb45dd805112fa 0x57c02080930062 0x9ec05380630112 0xf42001c10b0032) (w 0x994292804d088e 0xbc197849d002e 0x3c40d1800303fa 0x198408880c3019a)))) (q (q (q (w 0x1444be86a90cf6 0x24c018802d1776 0x18c044815f0082 0x42c00c827b014e) (w 0xe07882310bfe 0xf4200bc1fd005d 0x28b448f83e700f6 0x1e406180f1065e)) (q (w 0x104049810b014a 0x44405380170006 0xf4200bc0190216 0x278c48f83e700fe) (w 0x2e4295802f065e 0x6407880170a1e 0x29402080930186 0xfa001c10b0006))) (q (q (w 0x35c0244017937e 0x1062fa88208033 0x14f40c980270949 0x26400940498e5a) (w 0xd643d80348027 0x4c026c0e103ad 0x32c0678bb900c2 0x45a009c0d5006a)) (q (w 0x160407f403589fa 0x2d407a80cb0996 0x150429f800d01be 0x18c02d801280c7) (w 0x32009c0d50902 0x150429f806301b6 0x1364067811880c7 0xb6407081d5041a))))) (q (q (q (q (w 0x36402d8035001a 0x354009806301b6 0x36400640138902 0x37c06d80f4806b) (w 0xd407a405b81aa 0x242c2df80e1041a 0x2e1c2c0805b01aa 0x16e06e80f2806b)) (q (w 0x2082031c3ff1379 0x28c42e3407b8a0a 0x1fe36b88e705aa 0x3d45f280e509f9) (w 0x1f4a044c0db00b6 0x1604044409f9746 0xff41f240898aca 0x35408340a188f6))) (q (q (w 0x83a051c5650b02 0x34404340a79302 0x2d616a802b010f 0x73c112817b0041) (w 0x3a406e84fd00c2 0x13404c402185aa 0xae16a80b50056 0xac2c0808709f9)) (q (w 0xb5401085c70042 0xae4c2879a8043 0xc2cb80630319 0x18616a8070809b) (w 0x1cc2031c4fd0241 0xbc400683a50092 0xcc177848105ce 0x12618e85968067)))) (q (q (q (w 0x60c24981710035 0x12cc30081a110b2 0x242c07c894e8037 0x15da038c0fb0a06) (w 0xbac209800d0766 0x21e27b822b05d2 0x142012c0250f59 0x24740f589d10026)) (q (w 0xfc4c2866d1066 0x25a2009c0bb026a 0xdc401d8013006e 0xec1188bbc8027) (w 0x19c0018012816b 0x5cc00f401386e2 0x13ac1938491078e 0x184442c866d09d2))) (q (q (w 0x10fc300888b10b6 0x8c409a803f00b2 0x306200fc37100ce 0x3410f830d009e) (w 0x7c06a80a30112 0x4c14d815f0902 0xdc4033823100a6 0x24744e880a28027)) (q (w 0x2f9c3368379016e 0xfc2b28583130a 0x8cc029803b026a 0xdc400982e100a2) (w 0xe6421f80a0803f 0x17c05181d1064a 0x12042c182eb06f2 0xa3c09a803f0aca)))))) (q (q (q (q (q (w 0x7c029815f032e 0x4c17080510466 0x2704028401386e2 0x16405281230042) (w 0xcc01f837100f2 0x7e1b880670026 0x1b400b81f70125 0x29403c8059003e)) (q (w 0x2afa00bc3710026 0xfc1708051014a 0x4c00b837105da 0x2f942c0805a8027) (w 0x136c21680d50aca 0x2d545048bb700f2 0x5e19785150362 0xe403c80a510ed))) (q (q (w 0xbc02c8017007e 0x2d200bc01306e2 0x2d5200fc0670006 0x4c017806d0a22) (w 0xdc400b803700b2 0x1b400489ea8027 0x2f200bc01300aa 0x5c017803385d6)) (q (w 0x1da027c013051e 0x4c032801f003a 0x7e0528017005e 0x7401d884f0045) (w 0x29400f850f03fa 0x19c009807500f2 0x4200bc017005e 0xec00fc15f0062)))) (q (q (q (w 0x8c430f88bf130a 0x4c0278067002e 0x1a842e040178b96 0x8e07e88c30a02) (w 0x8a018c2e1014d 0xa3c11584b301da 0xc601880168047 0x341d980d90129)) (q (w 0x13e17580d505d2 0x16e0188255002d 0xc400b804d0042 0xecc2978a8c8043) (w 0x16640ff80ab191a 0x13dc00b80210aca 0x8601880130006 0x323a026c5df0f91))) (q (q (w 0x172c00c84351092 0x217c454891d092e 0xc2cb86dd0daa 0x6601080170062) (w 0xc9436a874b0949 0x8621a89a70b2e 0x8c40018821002d 0xc01080310f8e)) (q (w 0x1c402684b30afe 0x4c00b80310032 0xc400b800314fe 0xb5401a81148033) (w 0x642010cb870b06 0xd621f800311d2 0x3bc05585bd0135 0xd45c3822b0966))))) (q (q (q (q (w 0x7c02d80430042 0x172c00b80310032 0x2a8c01f40178026 0x6617080170126) (w 0x8c40385050585 0x10bc010c01305c2 0x5c17680190ffa 0x8c4410803e8033)) (q (w 0x12018c0030fa6 0xb9c1188007003a 0x6401f80a500ce 0x27a002c013002e) (w 0x1400c8003002e 0x6400180050202 0x147c2208000800b 0x8408286a9051a))) (q (q (w 0x14144bd88210d92 0x203c17082630346 0x8c403832f007e 0xbb4043804f0026) (w 0x60098005002e 0x1540ca801f0049 0x2084004885a800f 0x1c01882e71496)) (q (w 0x4c00280170006 0xb8404640018002 0x1617683710002 0x5dc02a80091349) (w 0x14400280010106 0xb84028400585c2 0x26048820e800f 0x22009c18700f5)))) (q (q (q (w 0x26000809305c2 0x2a9a00bc42f1275 0x4a00cc7b503d2 0xbb40008019002e) (w 0x161708009000a 0x40418037025d 0x261b8800500ce 0x23a009c23106d5)) (q (w 0x184031802f0312 0x23400a803b0026 0x2402a8059014a 0x140338075007e) (w 0xdc403c80010106 0x2400980928013 0xdc403c800500ce 0x2628a88cc800b))) (q (q (w 0x4e00080731659 0x42cc89310575 0x5600080730026 0x10dc2cb807f0081) (w 0x4c3d780c10522 0x14000801502be 0x4bc03340138bbe 0x20c595805105c2)) (q (w 0x177200ac0370002 0x5200bc85b049e 0x4c02a40158026 0x1c0334013802a) (w 0x280434d812f120a 0x1b401b80010106 0x56009837100b2 0xe401f80010d21))))))) (q (q (q (q (q (w 0x4c1b88005002a 0x50c1cc805c8033 0x15942bf80270116 0x57400084ff045a) (w 0x14fc16a85c709fa 0x8c4004802f0156 0x20c02c82e100ce 0xdc401c803f0002)) (q (w 0x16f40e783c08003 0x1440558001139a 0x15fc00983710032 0x600280150aca) (w 0xec0568b710105 0x261478032800b 0xaa002c371000a 0x165c36b88b30bbe))) (q (q (w 0x19a009c0050006 0x140018013016a 0xc0048072800b 0x26442540098092) (w 0xa419b80b1116e 0x94c10040138212 0x11c0bb8b7110b6 0x2a200ac001006e)) (q (w 0x14200cc295143e 0x440168bbb0036 0x8c4527840502be 0x54041801900ce) (w 0x11c0028a170dee 0x40048037007e 0x560048037002e 0x4a00bc3fd0219)))) (q (q (q (w 0x21644e8849509b6 0xf0c3368673123a 0x2dc062800d002e 0x57c14882e901c6) (w 0x26ec0d280450a56 0x11c0d2808302ee 0x216a006c001007e 0x11c52683d50b62)) (q (w 0xc9408e40138002 0x1984134833f0306 0x14401e897d0c8a 0x15e4055804b075a) (w 0x8ac14d80110016 0x20c25982310a56 0xc03382310026 0x1402b8015001a))) (q (q (w 0x16ea002c0010012 0x101401b8051058a 0x14049800f05ce 0x160008009008e) (w 0xf3c0378b770165 0x8c411a8237013a 0x2d7c040400980ea 0x1bac34d866b0776)) (q (w 0x1a4004860d1116 0x1aa437b888f0cfa 0x1d458782090cf6 0x401f802f008e) (w 0x10440578afc8013 0x14004400b859a 0x8cc05f400586e2 0x3600780530013))))) (q (q (q (w 0x11a002c371000a 0x401f807902de 0xdc4006800506e2 0x11c58e8006800b) (w 0x66403540078002 0x1bac170805109ce 0x360008047000e 0x25c08f838d1465)) (q (w 0x19ac03e8084801f 0x4e0bc893e8023 0x19c40098b8b0109 0x2c00780110dd6) (w 0x19c1188709161a 0x11c2738075001a 0x1afc37b8001007e 0x1402c82090c8a))) (q (w 0x2414028400b86e2 0x24445400d85c2 0x24c20285b30dca 0x1402c84e70016) (w 0x60008371008e 0x164003800d0dc9 0x41b88003000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h36 h42 h43 h44 h49 h50 h52 h58 h59 h61 h64 h90 h95 h96 h100 h107 h114 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u31 := (R u95 Z1534 95)
  have u34 := (R u50 (R u42 (R u36 Z1707 36) 42) 50)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2194786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4154,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1126 7),Z2332,Z3380⟩,⟨(R u7 (R u6 Z316 6) 7),(R u26 Z1379 26),(R u121 Z2525 121),Z3722⟩,⟨Z619,(R u96 (R u95 Z1615 95) 96),Z2793,Z3896⟩,⟨(R (R Z897 u90 90) u114 114),(R u70 Z1949 70),(R u121 Z2933 121),Z4003⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1196,Z2371,Z3469⟩,⟨(R u65 Z405 65),Z1421,Z2624,Z3780⟩,⟨(R u70 Z667 70),(R (R Z1744 u106 106) u114 114),Z2820,Z3928⟩,⟨Z950,(R u71 Z1999 71),Z3094,Z4024⟩⟩,⟨⟨Z162,(R u121 Z1255 121),(R u43 Z2395 43),Z3570⟩,⟨Z495,(R u26 Z1486 26),Z2700,Z3828⟩,⟨(R u95 (R u71 Z720 71) 95),(R (R u36 (R Z1822 u34 34) 36) u52 52),Z2845,Z3946⟩,⟨Z1019,(R (R Z2112 u106 106) u107 107),(R (R Z3205 u125 125) u128 128),Z4047⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u26 Z1293 26) u58 58),(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨Z571,(R u96 (R u95 Z1561 95) 96),(R u50 Z2758 50),Z3866⟩,⟨Z787,Z1892,(R (R Z2885 u52 52) u64 64),Z3975⟩,⟨(R u6 Z1074 6),(R (R Z2299 u41 41) u61 61),Z3320,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4158,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),(R u42 Z2341 42),Z3386⟩,⟨(R u71 (R u70 Z342 70) 71),(R u26 Z1389 26),(R u121 Z2532 121),Z3737⟩,⟨Z633,(R u96 Z1624 96),(R Z2802 u114 114),Z3901⟩,⟨Z907,Z1958,(R u121 Z2944 121),Z4007⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z1204 96),(R Z2380 u106 106),Z3509⟩,⟨Z421,(R (R Z1450 u31 31) u61 61),Z2643,Z3786⟩,⟨(R u70 Z674 70),(R u36 Z1749 36),Z2829,Z3932⟩,⟨(R Z974 u52 52),(R u71 Z2004 71),(R (R Z3101 u123 123) u128 128),Z4029⟩⟩,⟨⟨(R u6 Z256 6),(R u121 Z1261 121),Z2410,Z3578⟩,⟨(R Z525 u107 107),Z1491,Z2727,Z3835⟩,⟨(R u95 (R u71 Z729 71) 95),Z1852,Z2850,Z3952⟩,⟨Z1034,(R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58),(R Z3209 u125 125),Z4071⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1344 u31 31) u59 59),(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z577,(R u96 (R u95 Z1565 95) 96),(R u50 Z2765 50),Z3875⟩,⟨(R u65 Z830 65),Z1905,Z2897,Z3979⟩,⟨(R u70 Z1091 70),Z2306,Z3333,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u95 (R u71 Z1153 71) 95),(R u42 Z2348 42),Z3427⟩,⟨(R u1 Z373 1),(R u96 Z1407 96),(R (R (R u50 (R (R Z2565 u34 34) u49 49) 50) u52 52) u58 58),Z3758⟩,⟨(R u6 Z647 6),(R u65 Z1673 65),Z2807,Z3910⟩,⟨Z926,(R u7 Z1973 7),Z3052,Z4011⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u26 Z1220 26) 57),Z2385,Z3515⟩,⟨Z448,(R u95 Z1457 95),Z2678,Z3803⟩,⟨Z682,(R u43 Z1760 43),Z2836,Z3936⟩,⟨Z998,Z2039,Z3178,Z4034⟩⟩,⟨⟨(R u70 Z272 70),(R u26 Z1274 26),Z2418,Z3593⟩,⟨Z529,(R u96 Z1509 96),(R Z2747 u125 125),Z3841⟩,⟨(R Z760 u32 32),(R Z1875 u5 5),Z2858,Z3967⟩,⟨Z1041,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u71 Z308 71),(R u95 Z1353 95),Z2472,Z3710⟩,⟨Z590,(R u96 (R u95 Z1570 95) 96),(R u50 Z2770 50),Z3879⟩,⟨Z845,(R u6 Z1925 6),(R Z2906 u128 128),Z3985⟩,⟨(R u70 Z1099 70),Z2317,Z3341,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1167,Z2359,Z3441⟩,⟨(R Z391 u41 41),Z1411,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3763⟩,⟨(R u6 Z653 6),(R u65 Z1684 65),Z2814,Z3922⟩,⟨Z937,(R u71 Z1991 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4015⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1229 57),Z2390,Z3564⟩,⟨(R u43 Z481 43),(R u95 Z1468 95),(R (R Z2694 u100 100) u114 114),Z3823⟩,⟨(R u7 Z697 7),(R (R Z1796 u100 100) u107 107),Z2840,Z3940⟩,⟨Z1002,(R Z2060 u100 100),(R (R Z3183 u58 58) u61 61),Z4043⟩⟩,⟨⟨(R u70 Z276 70),(R u26 Z1281 26),(R Z2433 u107 107),Z3620⟩,⟨(R Z551 u44 44),Z1517,(R Z2752 u125 125),Z3860⟩,⟨(R u96 Z777 96),Z1883,(R (R Z2881 u52 52) u64 64),Z3971⟩,⟨(R Z1051 u69 69),(R (R (R Z2273 u100 100) u106 106) u107 107),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4084⟩⟩,⟨⟨(R u71 Z312 71),(R Z1372 u123 123),(R Z2484 u128 128),Z3716⟩,⟨(R Z602 u5 5),(R u95 Z1578 95),Z2782,Z3883⟩,⟨(R u50 (R u26 Z863 26) 50),(R u70 Z1941 70),(R Z2910 u128 128),Z3997⟩,⟨Z1105,(R Z2327 u125 125),Z3372,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4155,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1129 7),(R u42 Z2334 42),Z3382⟩,⟨(R u7 (R u6 Z317 6) 7),Z1383,(R u121 Z2528 121),Z3724⟩,⟨Z622,(R u96 (R u95 Z1616 95) 96),Z2794,Z3897⟩,⟨Z898,(R u70 Z1950 70),(R u121 Z2934 121),Z4004⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z1198 96),(R Z2376 u106 106),Z3470⟩,⟨(R u65 Z409 65),Z1428,Z2639,Z3782⟩,⟨(R u70 Z668 70),(R (R (R Z1745 u100 100) u106 106) u114 114),Z2821,Z3929⟩,⟨Z951,(R u71 Z2000 71),Z3098,Z4026⟩⟩,⟨⟨(R Z189 u100 100),(R u121 Z1257 121),Z2396,Z3572⟩,⟨Z503,(R u26 Z1487 26),Z2704,Z3829⟩,⟨(R u71 Z723 71),(R (R (R u36 (R Z1823 u34 34) 36) u44 44) u52 52),Z2846,Z3949⟩,⟨Z1022,(R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u44 44) u58 58),(R (R Z3206 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u7 Z285 7),Z1322,(R (R Z2458 u44 44) u64 64),Z3654⟩,⟨Z574,(R u96 (R u95 Z1562 95) 96),(R u50 Z2759 50),Z3868⟩,⟨(R u1 Z795 1),Z1895,Z2886,Z3976⟩,⟨(R u6 Z1076 6),(R (R Z2301 u41 41) u61 61),Z3321,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4159,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),(R u42 Z2342 42),Z3388⟩,⟨(R u71 (R u70 Z343 70) 71),(R u26 Z1390 26),(R Z2537 u114 114),Z3739⟩,⟨(R u6 Z638 6),(R u96 Z1630 96),(R Z2804 u114 114),Z3902⟩,⟨Z913,(R u7 Z1962 7),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4008⟩⟩,⟨⟨Z88,(R u96 Z1207 96),(R Z2381 u106 106),Z3510⟩,⟨(R u42 (R u26 Z431 26) 42),(R (R Z1451 u31 31) u61 61),(R Z2644 u123 123),Z3787⟩,⟨(R u70 Z676 70),(R u43 (R u36 Z1751 36) 43),Z2833,Z3933⟩,⟨(R Z977 u52 52),Z2005,(R Z3102 u123 123),Z4030⟩⟩,⟨⟨(R u6 Z257 6),(R Z1263 u90 90),Z2411,Z3579⟩,⟨(R Z526 u107 107),(R u26 Z1499 26),Z2729,Z3837⟩,⟨(R u71 Z730 71),Z1860,Z2855,Z3962⟩,⟨Z1035,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3211,Z4072⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1345 u31 31) u59 59),Z2462,Z3670⟩,⟨Z578,(R u96 (R u95 Z1566 95) 96),(R u50 Z2766 50),Z3876⟩,⟨(R u65 Z832 65),(R u6 Z1909 6),Z2898,Z3980⟩,⟨(R u70 Z1093 70),Z2307,Z3335,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4163,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2353,Z3432⟩,⟨(R u1 Z376 1),(R u96 Z1408 96),(R (R u50 (R (R Z2566 u34 34) u49 49) 50) u58 58),Z3759⟩,⟨(R u6 Z648 6),(R u65 Z1676 65),Z2808,Z3911⟩,⟨Z928,(R u7 Z1977 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4012⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 (R u26 Z1223 26) 57),(R u43 Z2387 43),Z3517⟩,⟨(R (R Z472 u90 90) u106 106),Z1462,Z2680,Z3805⟩,⟨Z686,(R u43 Z1763 43),Z2837,Z3937⟩,⟨Z999,Z2045,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4039⟩⟩,⟨⟨(R u70 Z273 70),(R u26 Z1275 26),Z2422,Z3596⟩,⟨Z535,(R u96 Z1510 96),(R Z2748 u125 125),Z3854⟩,⟨(R u96 Z771 96),(R Z1876 u5 5),Z2859,Z3968⟩,⟨Z1043,Z2268,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4076⟩⟩,⟨⟨(R u71 Z309 71),(R u95 Z1354 95),Z2474,Z3712⟩,⟨Z596,(R u95 Z1573 95),(R u50 Z2771 50),Z3880⟩,⟨(R u50 (R u26 Z854 26) 50),(R u70 Z1935 70),(R Z2907 u128 128),Z3986⟩,⟨(R u70 Z1100 70),(R Z2323 u125 125),Z3351,Z4141⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,Z1170,Z2363,Z3443⟩,⟨(R u65 Z396 65),(R u96 Z1418 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3775⟩,⟨Z656,Z1687,Z2815,Z3923⟩,⟨Z939,(R u71 Z1993 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4017⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1231 57),Z2392,Z3566⟩,⟨(R u43 Z484 43),Z1471,(R (R Z2696 u100 100) u114 114),Z3824⟩,⟨(R u7 Z701 7),(R (R Z1797 u100 100) u107 107),Z2841,Z3941⟩,⟨Z1003,(R Z2062 u100 100),(R (R Z3184 u58 58) u64 64),Z4044⟩⟩,⟨⟨(R u70 Z277 70),(R u26 Z1283 26),(R Z2434 u107 107),Z3621⟩,⟨(R Z553 u44 44),(R u96 Z1522 96),Z2753,Z3861⟩,⟨Z778,Z1884,(R Z2882 u52 52),Z3972⟩,⟨(R Z1053 u69 69),Z2276,Z3317,Z4085⟩⟩,⟨⟨(R u71 Z313 71),Z1375,(R Z2485 u128 128),Z3718⟩,⟨Z610,(R u95 Z1579 95),Z2783,Z3884⟩,⟨Z872,(R u70 Z1944 70),(R Z2911 u128 128),Z3998⟩,⟨Z1110,(R Z2328 u125 125),Z3373,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4156,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),(R u42 Z2335 42),Z3384⟩,⟨(R u7 (R u6 Z318 6) 7),Z1384,(R u121 Z2529 121),Z3733⟩,⟨Z625,(R u96 (R u95 Z1618 95) 96),(R Z2800 u114 114),Z3898⟩,⟨Z900,(R u70 Z1951 70),(R u121 Z2942 121),Z4005⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1200 96),(R Z2377 u106 106),Z3472⟩,⟨(R u65 Z411 65),Z1433,(R Z2641 u123 123),Z3783⟩,⟨(R u70 Z670 70),Z1746,Z2823,Z3930⟩,⟨Z952,(R u71 Z2002 71),(R (R Z3099 u123 123) u128 128),Z4027⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1258 121),(R u43 Z2399 43),Z3574⟩,⟨Z506,(R u26 Z1488 26),(R (R Z2721 u49 49) u61 61),Z3830⟩,⟨(R u95 (R u71 Z726 71) 95),(R (R (R u36 Z1824 36) u44 44) u52 52),Z2847,Z3950⟩,⟨(R Z1025 u5 5),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R Z3207 u125 125) u128 128),Z4068⟩⟩,⟨⟨(R u7 Z286 7),Z1330,(R Z2459 u64 64),Z3656⟩,⟨Z575,(R u96 (R u95 Z1563 95) 96),(R u50 Z2760 50),Z3873⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),Z2888,Z3977⟩,⟨(R u6 Z1077 6),Z2303,Z3327,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 (R u71 Z1150 71) 95),Z2345,Z3401⟩,⟨(R u71 (R u70 Z344 70) 71),(R u26 Z1391 26),(R (R (R u50 (R (R Z2562 u34 34) u49 49) 50) u52 52) u58 58),Z3749⟩,⟨(R u6 Z641 6),(R (R u96 Z1639 96) u128 128),(R Z2805 u114 114),Z3904⟩,⟨Z916,(R u7 Z1967 7),(R u121 Z2973 121),Z4009⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1212,Z2382,Z3512⟩,⟨(R u42 (R u26 Z437 26) 42),(R (R Z1454 u31 31) u61 61),(R Z2645 u123 123),Z3789⟩,⟨(R u70 Z677 70),(R u36 Z1752 36),Z2834,Z3934⟩,⟨Z978,Z2011,(R (R Z3103 u123 123) u128 128),Z4031⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u26 Z1271 26),Z2412,Z3589⟩,⟨Z527,(R u26 Z1500 26),Z2736,Z3839⟩,⟨(R u95 (R u71 Z732 71) 95),Z1869,Z2856,Z3963⟩,⟨Z1037,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4073⟩⟩,⟨⟨(R u71 Z302 71),(R Z1346 u59 59),Z2463,Z3707⟩,⟨Z579,(R u96 (R u95 Z1567 95) 96),Z2767,Z3877⟩,⟨(R u65 Z835 65),(R u6 Z1914 6),Z2901,Z3981⟩,⟨(R u70 Z1095 70),Z2309,Z3337,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u95 (R u71 Z1156 71) 95),Z2357,Z3433⟩,⟨(R u1 Z379 1),Z1409,(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3760⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),Z2811,Z3912⟩,⟨Z931,(R u7 Z1978 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4013⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 (R u26 Z1225 26) 57),(R u43 Z2388 43),Z3546⟩,⟨(R (R Z473 u90 90) u106 106),(R u95 Z1465 95),Z2682,Z3806⟩,⟨(R u7 Z691 7),Z1784,Z2838,Z3938⟩,⟨Z1000,Z2051,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4040⟩⟩,⟨⟨(R u70 Z274 70),(R u26 Z1277 26),Z2424,Z3602⟩,⟨Z544,(R u96 Z1511 96),(R Z2750 u125 125),Z3858⟩,⟨Z772,Z1880,Z2862,Z3969⟩,⟨Z1045,(R (R (R Z2270 u100 100) u106 106) u107 107),(R (R (R Z3237 u31 31) u59 59) u61 61),Z4081⟩⟩,⟨⟨(R u71 Z310 71),(R u95 Z1359 95),Z2479,Z3713⟩,⟨Z599,(R u95 Z1575 95),Z2777,Z3881⟩,⟨(R u26 Z856 26),(R u70 Z1938 70),Z2908,Z3987⟩,⟨(R u70 Z1102 70),(R Z2325 u125 125),Z3352,Z4142⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1184 u32 32),Z2365,Z3446⟩,⟨(R u65 Z399 65),(R u96 Z1419 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3776⟩,⟨(R u70 Z661 70),(R (R Z1742 u100 100) u114 114),Z2817,Z3924⟩,⟨Z942,(R u71 Z1994 71),Z3092,Z4018⟩⟩,⟨⟨Z141,(R u57 Z1232 57),(R u43 Z2393 43),Z3568⟩,⟨(R u43 Z490 43),(R Z1479 u125 125),(R (R Z2697 u100 100) u114 114),Z3826⟩,⟨(R u7 Z704 7),(R (R (R u36 (R Z1820 u34 34) 36) u44 44) u52 52),Z2843,Z3942⟩,⟨Z1004,(R u121 Z2107 121),Z3201,Z4045⟩⟩,⟨⟨(R u70 Z278 70),(R (R u26 Z1291 26) u58 58),Z2435,Z3623⟩,⟨Z560,(R u96 Z1523 96),(R u50 Z2754 50),Z3862⟩,⟨(R u96 Z781 96),Z1886,(R Z2883 u64 64),Z3973⟩,⟨(R u6 Z1067 6),Z2280,Z3318,Z4086⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u26 Z1377 26),(R Z2486 u128 128),Z3719⟩,⟨Z613,(R u95 Z1586 95),Z2787,Z3885⟩,⟨(R (R Z895 u90 90) u114 114),(R u70 Z1946 70),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61),Z3999⟩,⟨(R u7 Z1116 7),Z2329,Z3375,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4157,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u95 (R u71 Z1144 71) 95),(R u42 Z2340 42),Z3385⟩,⟨(R u7 (R u6 Z319 6) 7),Z1385,(R u121 Z2531 121),Z3735⟩,⟨(R Z627 u69 69),(R u96 (R u95 Z1621 95) 96),(R Z2801 u114 114),Z3900⟩,⟨Z903,Z1952,(R u121 Z2943 121),Z4006⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1202,(R Z2378 u106 106),Z3501⟩,⟨Z417,Z1434,(R Z2642 u123 123),Z3784⟩,⟨(R u70 Z673 70),(R u43 (R u36 Z1748 36) 43),Z2824,Z3931⟩,⟨(R Z973 u52 52),(R u71 Z2003 71),(R (R Z3100 u123 123) u128 128),Z4028⟩⟩,⟨⟨(R u6 Z255 6),(R u121 Z1260 121),(R u43 Z2401 43),Z3575⟩,⟨(R Z522 u107 107),Z1490,(R (R Z2722 u49 49) u61 61),Z3833⟩,⟨(R u71 Z727 71),(R (R (R u36 (R Z1825 u34 34) 36) u44 44) u52 52),Z2849,Z3951⟩,⟨Z1032,(R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u44 44) u58 58),(R (R Z3208 u125 125) u128 128),Z4069⟩⟩,⟨⟨(R u7 Z287 7),Z1336,(R (R Z2460 u44 44) u64 64),Z3658⟩,⟨Z576,(R u96 (R u95 Z1564 95) 96),(R u50 Z2764 50),Z3874⟩,⟨(R u65 Z826 65),(R Z1901 u69 69),Z2891,Z3978⟩,⟨(R u70 Z1086 70),Z2304,Z3331,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),(R u42 Z2346 42),Z3422⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1406 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3756⟩,⟨(R u6 Z642 6),(R (R (R Z1661 u34 34) u41 41) u49 49),Z2806,Z3906⟩,⟨Z919,(R u7 Z1968 7),(R (R (R Z2998 u90 90) u106 106) u114 114),Z4010⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1216,(R u43 Z2383 43),Z3514⟩,⟨(R u42 (R u26 Z440 26) 42),(R u95 Z1456 95),(R Z2646 u123 123),Z3801⟩,⟨(R u70 Z679 70),(R u43 (R u36 Z1754 36) 43),Z2835,Z3935⟩,⟨Z986,(R u36 Z2028 36),Z3158,Z4033⟩⟩,⟨⟨(R u70 Z271 70),(R u26 Z1272 26),Z2416,Z3591⟩,⟨Z528,(R Z1505 u32 32),Z2738,Z3840⟩,⟨Z739,(R Z1874 u5 5),Z2857,Z3964⟩,⟨Z1039,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),Z4074⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1347 u31 31) u59 59),Z2466,Z3708⟩,⟨Z580,(R u96 (R u95 Z1569 95) 96),Z2768,Z3878⟩,⟨Z840,(R u6 Z1920 6),Z2904,Z3982⟩,⟨(R u70 Z1097 70),Z2313,Z3339,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4165,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2358,Z3437⟩,⟨(R u1 Z382 1),Z1410,Z2594,Z3762⟩,⟨(R u6 Z651 6),(R u65 Z1682 65),Z2813,Z3921⟩,⟨Z933,(R u71 Z1988 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4014⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 (R u26 Z1226 26) 57),(R u43 Z2389 43),Z3563⟩,⟨Z474,(R u95 Z1466 95),Z2691,Z3817⟩,⟨(R u7 Z695 7),(R (R Z1794 u100 100) u107 107),Z2839,Z3939⟩,⟨Z1001,(R Z2059 u100 100),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4042⟩⟩,⟨⟨(R u70 Z275 70),(R u26 Z1280 26),(R Z2430 u107 107),Z3613⟩,⟨(R Z550 u44 44),Z1516,(R Z2751 u125 125),Z3859⟩,⟨(R u96 Z775 96),Z1881,(R (R Z2880 u52 52) u64 64),Z3970⟩,⟨Z1048,(R (R (R Z2271 u100 100) u106 106) u107 107),(R u95 Z3257 95),Z4082⟩⟩,⟨⟨(R u71 Z311 71),(R u95 Z1365 95),(R Z2482 u128 128),Z3715⟩,⟨(R Z601 u5 5),(R u95 Z1576 95),Z2781,Z3882⟩,⟨(R u50 (R u26 Z860 26) 50),(R u70 Z1940 70),(R Z2909 u128 128),Z3988⟩,⟨(R u70 Z1103 70),(R Z2326 u125 125),Z3353,Z4143⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z1194 96),Z2369,Z3454⟩,⟨(R u65 Z403 65),(R u96 Z1420 96),(R (R Z2620 u49 49) u59 59),Z3778⟩,⟨(R u70 Z664 70),(R (R (R Z1743 u100 100) u106 106) u114 114),Z2818,Z3927⟩,⟨Z945,(R u71 Z1997 71),Z3093,Z4023⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1234 57),(R u43 Z2394 43),Z3569⟩,⟨(R u43 Z493 43),Z1481,(R (R Z2699 u100 100) u114 114),Z3827⟩,⟨(R u71 Z714 71),(R (R u36 (R Z1821 u34 34) 36) u44 44),Z2844,Z3944⟩,⟨Z1013,(R u121 Z2109 121),Z3202,Z4046⟩⟩,⟨⟨(R u70 Z279 70),(R (R u26 Z1292 26) u58 58),Z2437,Z3652⟩,⟨Z562,(R Z1532 u90 90),Z2755,Z3863⟩,⟨(R u96 Z784 96),Z1889,(R (R Z2884 u52 52) u64 64),Z3974⟩,⟨(R u6 Z1069 6),(R (R Z2297 u41 41) u61 61),Z3319,Z4087⟩⟩,⟨⟨Z315,(R u26 Z1378 26),(R Z2487 u128 128),Z3721⟩,⟨Z616,(R u96 (R u95 Z1614 95) 96),Z2788,Z3886⟩,⟨(R (R Z896 u90 90) u114 114),(R u70 Z1947 70),(R u121 Z2932 121),Z4000⟩,⟨(R u7 Z1120 7),(R u42 Z2330 42),Z3376,Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
