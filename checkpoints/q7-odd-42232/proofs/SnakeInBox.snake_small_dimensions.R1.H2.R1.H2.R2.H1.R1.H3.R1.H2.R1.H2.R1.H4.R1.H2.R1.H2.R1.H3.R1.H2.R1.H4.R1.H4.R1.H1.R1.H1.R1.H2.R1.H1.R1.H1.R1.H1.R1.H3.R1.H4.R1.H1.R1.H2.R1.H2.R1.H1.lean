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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16644087928) (lf 286739) (lf 286739)) (lf 1400875) (lf 14027448519) (lf 1657386792662171696)) (node (node (lf 927837191354318982) (lf 131951596797976) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 53332555816989) (lf 210015244501054)) (node (lf 50031738740763) (lf 34638710399019) (lf 123709890961617) (lf 3359031)) (node (lf 15100813469) (lf 647239) (lf 68727060930667) (lf 3457387))) (node (node (node (lf 303109) (lf 12483354682) (lf 303109) (lf 303109)) (lf 3020251173) (lf 7584096337) (lf 8892402629997261095088)) (node (node (lf 10109040946669330530323) (lf 123157516910646) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12550824083) (lf 139103053766813) (lf 3449251)) (node (lf 1286173) (lf 102816283967642) (lf 2916460) (lf 3359043)) (node (lf 3020234789) (lf 1663051) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 17046757502) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 22952001558) (lf 25233924152)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 69825498701855) (lf 3358995)) (node (lf 10805813397) (lf 16980091037) (lf 1071984270166999238) (lf 3539285)) (node (lf 88858040197222780681601030) (lf 981897982156300482) (lf 69826572574799) (lf 3359103))) (node (node (node (lf 918828892453732484) (lf 15704662122) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 122610379350219) (lf 208915598770236)) (node (node (lf 31338296188937) (lf 139653412798566) (lf 31338296188937) (lf 31338296188937)) (lf 66524279136281) (lf 1008928926708908190) (lf 3408169)) (node (lf 6375858207) (lf 12617908384) (lf 1630363545496281162) (lf 3473761)) (node (lf 10920688686960707141640) (lf 14832738501) (lf 140203907735759) (lf 11275378728)))) (node (node (node (node (lf 1335429) (lf 17046741118) (lf 1335429) (lf 1335429)) (lf 10994736874783114616866) (lf 14966972619) (lf 1657386792527724592)) (node (node (lf 401425) (lf 100066832859176) (lf 401425) (lf 401425)) (lf 1466419) (lf 6510321741) (lf 2089198)) (node (lf 102815008792731) (lf 34638576050203) (lf 1013431976714764496) (lf 3506487)) (node (lf 2617548835) (lf 6912794691) (lf 7315742765) (lf 3309935))) (node (node (node (lf 1613957) (lf 15033491552) (lf 1613957) (lf 1613957)) (lf 7315267629) (lf 1008921229322190992) (lf 3031090)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 4094058533) (lf 1008927827197264028) (lf 3383707)) (node (lf 6241361947) (lf 8389107771) (lf 23891640356) (lf 3408201)) (node (lf 92370051022980) (lf 12175256455500821782594) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 368657) (lf 11275477032) (lf 368657) (lf 368657)) (lf 4228259887) (lf 16644833497) (lf 136905641238745)) (node (node (lf 3691241495) (lf 138553095848026) (lf 3691241495) (lf 3691241495)) (lf 11437233557518980268054) (lf 69825364451407) (lf 3375385)) (node (lf 14832345237) (lf 69823216705567) (lf 1071983720075411622) (lf 3473751)) (node (lf 100617059377319) (lf 6241755211) (lf 69826438324303) (lf 3473791))) (node (node (node (lf 647175) (lf 16644186232) (lf 647175) (lf 647175)) (lf 62125695688749) (lf 121510733373595) (lf 139104664527069)) (node (node (lf 119307817394327) (lf 139653681234026) (lf 119307817394327) (lf 119307817394327)) (lf 12416639145) (lf 1843297) (lf 3522857)) (node (lf 10671579287) (lf 13356277955) (lf 131407546245323) (lf 3391845)) (node (lf 97318121824421) (lf 1695823) (lf 131407411994799) (lf 12483338298)))) (node (node (node (node (lf 1597575) (lf 1187975) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 16040845519) (lf 132507192074417)) (node (node (lf 1450129) (lf 126455112319016) (lf 1450129) (lf 1450129)) (lf 417811) (lf 68725987057693) (lf 17114710238)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 1013431976446263456) (lf 3440955)) (node (lf 11476983971) (lf 126457193447558) (lf 7584194605) (lf 3457393))) (node (node (node (lf 319495) (lf 15704580202) (lf 319495) (lf 319495)) (lf 11879686315) (lf 14698569875) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107669) (lf 1826911) (lf 3244301)) (node (lf 4093878293) (lf 8389107741) (lf 196819494158374) (lf 3162443)) (node (lf 30239321546787) (lf 129206509478091) (lf 1135037413930401964) (lf 3219847))) (node (node (node (lf 1417361) (lf 12483436602) (lf 1417361) (lf 1417361)) (lf 7449468971) (lf 1794139) (lf 136905574121688)) (node (node (lf 711652314142883974) (lf 131956428636256) (lf 711652314142883974) (lf 711652314142883974)) (lf 828762948696850582) (lf 123710025195727) (lf 3162395)) (node (lf 2214846487) (lf 11732696719070832476190) (lf 136905372803241) (lf 3391835)) (node (lf 127005338427555) (lf 7315628109) (lf 110620845065368920025317422) (lf 1089543))) (node (node (node (lf 1433745) (lf 17046839422) (lf 1433745) (lf 1433745)) (lf 11216124826914795126800) (lf 999920078253867210) (lf 139104597409980)) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 12986944728738600452128) (lf 3211569)) (node (lf 1318945) (lf 14161633475) (lf 131407411765419) (lf 3539301)) (node (lf 128105521225897) (lf 7449747535) (lf 140203773452463) (lf 15033475168)))) (node (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 7583965263) (lf 132507057660081)) (node (node (lf 3422724115) (lf 138549740404776) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 123709890977997) (lf 3219847)) (node (lf 120409073868947) (lf 103366643826858) (lf 15504007331) (lf 3162431)) (node (lf 1351717) (lf 180325276237832) (lf 8389500973) (lf 3424627))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 2785300) (lf 16980582645)) (node (node (lf 237589) (lf 136351925076026) (lf 237589) (lf 237589)) (lf 1387139474911428628) (lf 6510338127) (lf 3211535)) (node (lf 10805813403) (lf 16980091067) (lf 128108608643239) (lf 3391829)) (node (lf 56628540153895) (lf 120410416439491) (lf 69826572574827) (lf 3441021))) (node (node (node (lf 1679493) (lf 15033573472) (lf 1679493) (lf 1679493)) (lf 11879702699) (lf 1558297154291458074) (lf 136904768684216)) (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (lf 3825655849) (lf 140202833862815) (lf 3178785)) (node (lf 4228112411) (lf 12416589985) (lf 136355549880488) (lf 3318163)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 132507192090799) (lf 1187973))) (node (node (node (lf 1695879) (lf 119856968712216) (lf 1695879) (lf 1695879)) (lf 11879702697) (lf 999919527894007962) (lf 2089087)) (node (lf 7969822190145161576584) (lf 16711622809) (lf 123710025212065) (lf 3424565)) (node (lf 123705863954585) (lf 13691822212) (lf 1062978719843958954) (lf 3457383)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 9372022478413690945710) (lf 15704563818))))) (node (node (node (node (node (lf 548899) (lf 16912449541) (lf 548899) (lf 548899)) (lf 58827831894059) (lf 14966989007) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 6241869901) (lf 1720444884026638398)) (node (lf 50031738707987) (lf 34638710399003) (lf 123709890961569) (lf 3408183)) (node (lf 15100813465) (lf 6912860231) (lf 62129722712141) (lf 3342701))) (node (node (node (lf 1122437) (lf 14630469639) (lf 1122437) (lf 1122437)) (lf 4094009387) (lf 123709085573325) (lf 1085498367919390896)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 837769598262853778) (lf 139103322218701) (lf 3482023)) (node (lf 2214830107) (lf 1548349) (lf 23891640356) (lf 3391811)) (node (lf 335909) (lf 58829979623499) (lf 139104127639757) (lf 3375481))) (node (node (node (lf 684626317392527492) (lf 10200743953) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906349229) (lf 22951804950) (lf 25233924152)) (node (node (lf 2080579607) (lf 128657491050586) (lf 2080579607) (lf 2080579607)) (lf 34638307680279) (lf 6376087631) (lf 3162391)) (node (lf 12684894365) (lf 1135011022429847708) (lf 1071984270166999206) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 1053955576194228418) (lf 69826572574767) (lf 3383707))) (node (node (node (lf 253969) (lf 16107044881) (lf 253969) (lf 253969)) (lf 16040452263) (lf 122610379350171) (lf 208915598639164)) (node (node (lf 10330428900450345598996) (lf 131957099724906) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825541145) (lf 1144037465621479582) (lf 3424553)) (node (lf 10805829787) (lf 12349472928) (lf 1630363545496281130) (lf 3490145)) (node (lf 10920724715757726105608) (lf 15906480325) (lf 140203907735727) (lf 12214255621)))) (node (node (node (node (lf 1597573) (lf 139271) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 16040714443) (lf 132507192107241)) (node (node (lf 663569) (lf 102265856147496) (lf 663569) (lf 663569)) (lf 450611) (lf 8389402717) (lf 2089182)) (node (lf 120407194837147) (lf 11584834534455804051498) (lf 8302034753247350751392) (lf 3522871)) (node (lf 2886000675) (lf 6912860231) (lf 68726792478765) (lf 3375473))) (node (node (node (lf 1105927) (lf 15435874311) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 1080978823360118928) (lf 2007267)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 4094058517) (lf 1135030266232520860) (lf 3211529)) (node (lf 2214830101) (lf 68723570860077) (lf 1892455) (lf 3424585)) (node (lf 94569074278532) (lf 12175328513094859710530) (lf 1135039063399416012) (lf 3473785))) (node (node (node (lf 630801) (lf 12214255633) (lf 630801) (lf 630801)) (lf 7449485359) (lf 15034163352) (lf 136905641238713)) (node (node (lf 84022336846697872777953286) (lf 139652607492186) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107957927) (lf 69825364451359) (lf 3408153)) (node (lf 14832607389) (lf 69823216672815) (lf 136905372803303) (lf 3490135)) (node (lf 127005338443943) (lf 7315497035) (lf 69826438324271) (lf 3506559))) (node (node (node (lf 385055) (lf 16912449553) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 122610245066907) (lf 139104664527037)) (node (node (lf 119307280507017) (lf 136355548954736) (lf 119307280507017) (lf 119307280507017)) (lf 12416639129) (lf 53332690051153) (lf 3162411)) (node (lf 14966579355) (lf 13624713411) (lf 131407546245291) (lf 3424613)) (node (lf 128104984289447) (lf 5436465227) (lf 140203773485263) (lf 14630469637)))) (node (node (node (node (lf 1335443) (lf 10200743943) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 8781650092566125297862) (lf 132507191877809)) (node (node (lf 1712273) (lf 128654135607336) (lf 1712273) (lf 1712273)) (lf 3959873587) (lf 8389369933) (lf 3162371)) (node (lf 102815008776339) (lf 103916399648923) (lf 1013430876934635680) (lf 3522875)) (node (lf 12013854883) (lf 126457663250566) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 581639) (lf 16107044871) (lf 581639) (lf 581639)) (lf 11611234469) (lf 119860928987282) (lf 1859763)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 3825508373) (lf 6510338139) (lf 3260685)) (node (lf 6241361941) (lf 11658900734477227884572) (lf 1612349146650951718) (lf 3195211)) (node (lf 56627600613411) (lf 120410282221763) (lf 1135039063399170220) (lf 3375485))) (node (node (node (lf 1679505) (lf 14630469649) (lf 1679505) (lf 1679505)) (lf 4228243495) (lf 52233044189259) (lf 136905574121656)) (node (node (lf 819738705199775878) (lf 136354475212896) (lf 819738705199775878) (lf 819738705199775878)) (lf 101167352037526) (lf 140202833862875) (lf 3195163)) (node (lf 4228128799) (lf 12685090993) (lf 136355549880550) (lf 3440987)) (node (lf 127005875298467) (lf 14027432139) (lf 132507192090855) (lf 1106053))) (node (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 11216124826914660876304) (lf 999920078253867162) (lf 139104597278908)) (node (node (lf 7969714099905612644488) (lf 139654620758136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 1585320401457250336) (lf 3309873)) (node (lf 10625473221738958618640) (lf 8338874188302428700867) (lf 1071986469458690250) (lf 3359079)) (node (lf 128104984289417) (lf 5302214727) (lf 8855513644349823500462) (lf 15435874309)))) (node (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 62128917192783) (lf 132506789224625)) (node (node (lf 1812127763) (lf 139649252048936) (lf 1812127763) (lf 1812127763)) (lf 12282388643) (lf 139103322218715) (lf 3227907)) (node (lf 837756402579759250) (lf 103366643826842) (lf 15772442819) (lf 3277119)) (node (lf 3020202019) (lf 22012280840) (lf 110016824881924623630434348) (lf 3473779))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 22817767444) (lf 16913465589)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 1387141673934684180) (lf 8523620447) (lf 3244303)) (node (lf 10537361557) (lf 139100906021037) (lf 131407277777095) (lf 3424597)) (node (lf 56628003266595) (lf 129206509461699) (lf 69826572574823) (lf 3473789))) (node (node (node (lf 1417373) (lf 15435874321) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 1558296054712582170) (lf 2072701)) (node (node (lf 18143619768341) (lf 131956831289446) (lf 18143619768341) (lf 18143619768341)) (lf 3825655833) (lf 140202699612367) (lf 3211553)) (node (lf 6375596059) (lf 103366442483872) (lf 1925227) (lf 3375457)) (node (lf 1384489) (lf 14027432133) (lf 140203907735783) (lf 10200743941))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 1810525) (lf 69826438225983)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 123710025179345) (lf 3473717)) (node (lf 15100813471) (lf 1630279) (lf 1071985919098699946) (lf 3359083)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 1974385) (lf 16107044869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912523388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 16040730831) (lf 13577312605488510795824)) (node (node (lf 139273) (lf 138548666662936) (lf 139273) (lf 139273)) (lf 16174686377) (lf 8389369947) (lf 1720444884026638398)) (node (lf 10404224882845128286226) (lf 33539064487979) (lf 123709890896033) (lf 3424567)) (node (lf 8264866511433774596240) (lf 843847) (lf 8389501035) (lf 3162479))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 132506252353743) (lf 1085498367650955440)) (node (node (lf 10403094675) (lf 128655075131446) (lf 10403094675) (lf 10403094675)) (lf 3825623077) (lf 139103322218653) (lf 3514795)) (node (lf 1946378261) (lf 4094124077) (lf 2916388) (lf 3490115)) (node (lf 368677) (lf 58829979639883) (lf 139104127639725) (lf 3408249))) (node (node (node (lf 756683911430455428) (lf 10201735192) (lf 756683911430455428) (lf 756683911430455428)) (lf 8707709976289488486564) (lf 188022797156374) (lf 25233924152)) (node (node (lf 3691192343) (lf 131956025983066) (lf 3691192343) (lf 3691192343)) (lf 11437260579666835947558) (lf 8523604059) (lf 3227927)) (node (lf 14832378013) (lf 69823216705591) (lf 1044962122311188646) (lf 3408215)) (node (lf 100616656707747) (lf 1679437) (lf 69826438324327) (lf 3408255))) (node (node (node (lf 385041) (lf 16107315312) (lf 385041) (lf 385041)) (lf 1071953480082866342) (lf 121510733439179) (lf 1711436585126035516)) (node (node (lf 10330428896601853558792) (lf 136355146301546) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639529) (lf 1144037465621381278) (lf 3457321)) (node (lf 10805829783) (lf 103366442483872) (lf 1630363545428901930) (lf 3514795)) (node (lf 10920724719606218145800) (lf 15906611405) (lf 140203773485287) (lf 12214902838)))) (node (node (node (node (lf 1204359) (lf 1187847) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 14966972615) (lf 132507192107185)) (node (node (lf 1187977) (lf 119858042454056) (lf 1187977) (lf 1187977)) (lf 483379) (lf 6510321693) (lf 17114710238)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 1013431976714764448) (lf 3359035)) (node (lf 11208532131) (lf 127007486173379) (lf 8389533805) (lf 3408241))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (lf 7315234853) (lf 1080987069898670224) (lf 2007251)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (lf 3422855189) (lf 1135028616763637916) (lf 3178765)) (node (lf 4093911069) (lf 68723570860061) (lf 196819964190790) (lf 3457353)) (node (lf 94569275629700) (lf 12175328519692063703115) (lf 1135039063399415980) (lf 3506553))) (node (node (node (lf 9887797121271134814212) (lf 12215001142) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 136354476007576) (lf 136905641107641)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135846) (lf 8523604047) (lf 3490073)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 132506789404841) (lf 3539287)) (node (lf 127005875314855) (lf 6241787981) (lf 69826438291535) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 16912621692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 122610245001371) (lf 139104127525053)) (node (node (lf 119309428007063) (lf 138554572243056) (lf 119309428007063) (lf 119309428007063)) (lf 16711622839) (lf 1585320401457348688) (lf 3195179)) (node (lf 14966579351) (lf 15235326147) (lf 130307900137643) (lf 3457381)) (node (lf 128105521160359) (lf 5436465223) (lf 140203773485231) (lf 14630821978)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 1712209) (lf 132507057856721)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 8389369885) (lf 3187075)) (node (lf 120407194820755) (lf 103916399583387) (lf 15772475619) (lf 3178813)) (node (lf 15235113123) (lf 5436399625) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 1122439) (lf 16107233392) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 2785372) (lf 1728691)) (node (node (lf 172051) (lf 128655343566906) (lf 172051) (lf 172051)) (lf 1387141674337452068) (lf 53332690034767) (lf 3326221)) (node (lf 6241624093) (lf 12685107373) (lf 1612349146650951718) (lf 3342667)) (node (lf 30239724216359) (lf 129206375243971) (lf 1957999) (lf 3391869))) (node (node (node (lf 1286277) (lf 14630920282) (lf 1286277) (lf 1286277)) (lf 7449468967) (lf 52233044189211) (lf 136905573990584)) (node (node (lf 819742003801809030) (lf 138553498501216) (lf 819742003801809030) (lf 819742003801809030)) (lf 100617260679318) (lf 123710025195679) (lf 3277083)) (node (lf 6375612447) (lf 12685090977) (lf 131957033582760) (lf 3490139)) (node (lf 127005875364007) (lf 13758980293) (lf 140203907735787) (lf 1187845))) (node (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 999920078253801626) (lf 139104060407996)) (node (node (lf 7969822190145161576596) (lf 139654889193596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416524441) (lf 1585320401323032608) (lf 3375413)) (node (lf 10625756950164884652048) (lf 13222035588) (lf 1071986469458690218) (lf 3408231)) (node (lf 6789194545579406164104) (lf 6375989323) (lf 9372026984762365821102) (lf 15436128358)))) (node (node (node (node (lf 73733) (lf 12214919222) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 6510223437) (lf 1085498367919587536)) (node (node (lf 3422740499) (lf 102266795671606) (lf 3422740499) (lf 3422740499)) (lf 12282388627) (lf 123709890977949) (lf 3326211)) (node (lf 981871590655615122) (lf 103366643761306) (lf 15772442787) (lf 3350935)) (node (lf 303139) (lf 180325276237832) (lf 139104396091627) (lf 3506547))) (node (node (node (lf 1122313) (lf 16912539772) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 22817767444) (lf 2039929)) (node (node (lf 85771907383428) (lf 139650460008506) (lf 85771907383428) (lf 85771907383428)) (lf 1499191) (lf 6510338079) (lf 3260687)) (node (lf 12684861595) (lf 139100906021021) (lf 131407277777063) (lf 3473749)) (node (lf 56628540137507) (lf 129207314800843) (lf 62129856897103) (lf 3506557))) (node (node (node (lf 1679517) (lf 15436226662) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 1558297154224209946) (lf 68726792364093)) (node (node (lf 18143619768329) (lf 136354877866086) (lf 18143619768329) (lf 18143619768329)) (lf 8120639543) (lf 140202699612319) (lf 3277089)) (node (lf 4228112407) (lf 12617973936) (lf 61030211084331) (lf 3408225)) (node (lf 22542605918217) (lf 14832771277) (lf 132507192058063) (lf 10201636888))) (node (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 6510321755) (lf 210015244632158)) (node (lf 1269787) (lf 1116994424628641944) (lf 123710025179297) (lf 3506485)) (node (lf 10805813401) (lf 581699) (lf 1941613) (lf 3391851)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 62129722499121) (lf 16107217008))))) (node (node (node (node (node (lf 1204357) (lf 17046683653) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 13893198023) (lf 1657386792661942320)) (node (node (lf 270353) (lf 139648178307096) (lf 270353) (lf 270353)) (lf 8855234388183685070992) (lf 68725718605853) (lf 17114710238)) (node (lf 10404368998033204142098) (lf 33539064487963) (lf 123709622460577) (lf 3473719)) (node (lf 1335331) (lf 5302181955) (lf 7315742797) (lf 3285391))) (node (node (node (lf 1351813) (lf 15033171975) (lf 1351813) (lf 1351813)) (lf 4094042157) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 3825623061) (lf 1135030266232520908) (lf 3547567)) (node (lf 4093878299) (lf 4094124061) (lf 23891640356) (lf 3375433)) (node (lf 95119098552483) (lf 58829979607107) (lf 139104396091597) (lf 3424633))) (node (node (node (lf 237585) (lf 11274616849) (lf 237585) (lf 237585)) (lf 1433647) (lf 136904298930329) (lf 25233924152)) (node (node (lf 3691175955) (lf 136354072559706) (lf 3691175955) (lf 3691175955)) (lf 11437260579666835947542) (lf 6376087583) (lf 3277079)) (node (lf 12684861589) (lf 69823216705583) (lf 1071984270166769830) (lf 3424599)) (node (lf 127004935774371) (lf 5436448843) (lf 61030076833871) (lf 3441023))) (node (node (node (lf 647185) (lf 16643981329) (lf 647185) (lf 647185)) (lf 1450033) (lf 121510733439131) (lf 1711436585126035516)) (node (node (lf 10330428900450345582600) (lf 138554169589866) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8120639513) (lf 1144036915530023070) (lf 3506473)) (node (lf 14966595743) (lf 177026338701379) (lf 131407546245347) (lf 3375461)) (node (lf 10920724719606218129416) (lf 8707854109071898132676) (lf 131407411994831) (lf 12482723845)))) (node (node (node (node (lf 1335431) (lf 1105937) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 16040714439) (lf 132507192074449)) (node (node (lf 1319057) (lf 123156577386536) (lf 1319057) (lf 1319057)) (lf 417827) (lf 68725987057741) (lf 17114710238)) (node (lf 120407060603027) (lf 11584825526706189451290) (lf 1013431976714698912) (lf 3391803)) (node (lf 11476967587) (lf 113263053914246) (lf 7584194637) (lf 3441009))) (node (node (node (lf 188423) (lf 15704342535) (lf 188423) (lf 188423)) (lf 7315365933) (lf 14698569923) (lf 2007219)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 4094107685) (lf 1135030266232406172) (lf 3195149)) (node (lf 6241394717) (lf 8389107757) (lf 196819964190758) (lf 3490121)) (node (lf 1368103) (lf 120410416455883) (lf 1080994218401956012) (lf 3187075))) (node (node (node (lf 1286289) (lf 12482723857) (lf 1286289) (lf 1286289)) (lf 4228243499) (lf 16644776088) (lf 136904835801273)) (node (node (lf 100615985504407) (lf 128657893703776) (lf 100615985504407) (lf 100615985504407)) (lf 101167352135830) (lf 8523603999) (lf 3522841)) (node (lf 1302559) (lf 11732412989545260630046) (lf 136904835915945) (lf 3359067)) (node (lf 100617059360931) (lf 7315529805) (lf 69826438291503) (lf 1105925))) (node (node (node (lf 1302673) (lf 17046683665) (lf 1302673) (lf 1302673)) (lf 11215841098488869093392) (lf 120410684874907) (lf 139104597410012)) (node (node (lf 119307817394313) (lf 139654083887216) (lf 119307817394313) (lf 119307817394313)) (lf 101717107875993) (lf 1585320401457348640) (lf 3178801)) (node (lf 999887088878043286) (lf 13624729795) (lf 131407411962059) (lf 3506533)) (node (lf 128105521160357) (lf 6376005711) (lf 140203773452495) (lf 15033171973)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 6510223439) (lf 132507057856689)) (node (node (lf 1812111379) (lf 136350717116456) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 120409073901723) (lf 102816351084699) (lf 15504007363) (lf 3277117)) (node (lf 8338730055520019054755) (lf 22012362822) (lf 8389501005) (lf 3391859))) (node (node (node (lf 1237127) (lf 16643981319) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 22817767444) (lf 134155586912434)) (node (node (lf 204821) (lf 131953878499386) (lf 204821) (lf 204821)) (lf 1387141674337452052) (lf 69825498701915) (lf 3162383)) (node (lf 85837127663781805736280084) (lf 12685107357) (lf 131407277777123) (lf 3375445)) (node (lf 56628003282983) (lf 129207314784459) (lf 62129856929895) (lf 3416479))) (node (node (node (lf 1417349) (lf 15033171985) (lf 1417349) (lf 1417349)) (lf 7449600047) (lf 1558297154291458122) (lf 1121530463204868280)) (node (node (lf 819742003734659206) (lf 139653010145376) (lf 819742003734659206) (lf 819742003734659206)) (lf 1515577) (lf 140202833862863) (lf 3440925)) (node (lf 2080595991) (lf 12685025441) (lf 136355080093864) (lf 3342685)) (node (lf 6715398561535624495238) (lf 14832738507) (lf 132507192090831) (lf 1089553))) (node (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 990912328639266970) (lf 1139544861982818492)) (node (lf 7969822186296669536392) (lf 16711622825) (lf 123710025212121) (lf 3391797)) (node (lf 10805829785) (lf 112163408068740) (lf 1071986469458493610) (lf 3424615)) (node (lf 8560118009301034123428) (lf 7449731147) (lf 9372026984762097385646) (lf 15704342533)))) (node (node (node (node (lf 172037) (lf 12482723847) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 7583965261) (lf 1085498367919587504)) (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 12550824099) (lf 139103053766861) (lf 3416479)) (node (lf 981886983952629915) (lf 846779546229620890) (lf 1053968771877191842) (lf 3547567)) (node (lf 3020234789) (lf 22012362760) (lf 132507057873101) (lf 3539315))) (node (node (node (lf 2751668233) (lf 17046683655) (lf 2751668233) (lf 2751668233)) (lf 12684992677) (lf 22952001606) (lf 3080313)) (node (node (lf 85772108734596) (lf 123159932829786) (lf 85772108734596) (lf 85772108734596)) (lf 34638441930775) (lf 69825498701903) (lf 3293455)) (node (lf 14832345243) (lf 16980091053) (lf 128108608413863) (lf 3490133)) (node (lf 56628540203047) (lf 129207314768067) (lf 62129856897071) (lf 3539325))) (node (node (node (lf 1679533) (lf 15704342545) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 122610379350227) (lf 208915598770268)) (node (node (lf 31337759301641) (lf 138553901154406) (lf 31337759301641) (lf 31337759301641)) (lf 31339772715033) (lf 1144037465621479630) (lf 3227943)) (node (lf 6375596055) (lf 12617973920) (lf 59930564976683) (lf 3440993)) (node (lf 10920724719606218145828) (lf 15906513101) (lf 132507192058031) (lf 11274616837))) (node (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (lf 11879686313) (lf 68725987057755) (lf 210015244632126)) (node (lf 50031738724379) (lf 1531963) (lf 123710025113761) (lf 3522869)) (node (lf 123705863938201) (lf 6912794691) (lf 7584194667) (lf 3441003)) (node (lf 8560118009301034107016) (lf 14027448523) (lf 1657386792662171728) (lf 16643981317))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de08d800700c1 0x19043ca87c30f45 0x1a843dc48f98c52 0x1b247ec65f11f7) (w 0x1ec435c48ff8d72 0x2406002806d0d2e 0xdca0dec1bd037e 0xd1433f41bf8772)) (q (w 0x16942d180609207 0xe143b9852c920b 0x1e8c31f49078d52 0x1c02485c6a91213) (w 0x1ebc356490d8f86 0x243e002804d0d26 0x244628d83bf0af1 0x14ba349c6930009))) (q (q (w 0x1a6435749138b6e 0x1ae4357c04d0d33 0x90c1ec8060922b 0x241248bc5750af6) (w 0x127c0304919867a 0x10c421780189237 0x247e3548736923b 0x145431b4921886a)) (q (w 0x1a7c37b82b69247 0xc6c3178670924b 0x247c3a1456b8ad6 0x24a62208437124f) (w 0x6e4162492b816e 0x24be06282c6925b 0x1484498c6a30ed9 0x24d608c84729267)))) (q (q (q (w 0x1c1c49bc7930ef1 0x32406381bc8e0f 0x24e63db87a4837b 0x1784343493b8ed2) (w 0x24fe105831c927b 0xc624a0c3d90cdd 0x3424a1c6730c5e 0x251616a82cd05e6)) (q (w 0x23324a3c3d908ed 0x8dc03049498b6e 0x146400c494b87b2 0x1dee3e1877a929b) (w 0x15ea4a7c5850ac1 0x153c2a249518ba6 0x15fc2b14953838e 0x255e10d857a92ab))) (q (q (w 0x19524a0c3d71281 0x1f0c3b94959888e 0xad24aec6f512b7 0xe7a4afc28d0652) (w 0x19424b0c39b07da 0x744b049638a96 0x24e649c86f692c3 0x176c31249658c8a)) (q (w 0x1aa43ca862892cf 0x10fa4b5c6f512d3 0x1f1a261c4c30716 0x25be3a3896d8f52) (w 0xe2c21f83fd0a59 0x1cbe352872e92e3 0x19ba4b9c2ed0ca9 0x1e8c32349758c5e))))) (q (q (q (q (w 0x1c324bcc6a912ef 0x25ee185870d8d52 0x18e44bec2ed0ca5 0x1b7e3d086de92ff) (w 0x260634f87690a49 0x260e01086450f4a 0x1e3a4c2c3830a59 0x181c4c3c7a70f52)) (q (w 0x14b44ad87a29313 0x26363e187c09317 0x24c437d498f8f46 0x264e3db87389323) (w 0x1d9437e49958e52 0xae44ccc73f132f 0x1e4c39e499b8872 0x267e21c899d8eda))) (q (q (w 0xae24d0c6a50e7d 0x19143d287b70dee 0x26964c786429347 0x190a4d3c33f00c1) (w 0x1ce434f89a98f4a 0xbdc14281fc9357 0x1bfe35386fe935b 0xad24d7c3bf08f1)) (q (w 0x1a7c3ba49b192ca 0x26d600f84389367 0x1bdc34f86e103c5 0x26e63db87b4936f) (w 0x191c33189bb8f4a 0x26fe2ed8688937b 0x153c4e0c2f70ca5 0x1b9635186e49387)))) (q (q (q (w 0x1f04354878b0c01 0x271e14c82ce938b 0x19f24e4c28506c5 0xfec33e49cb8b82) (w 0xce418d49cd887e 0x27462c68522939f 0x1b4a4e7c299139d 0x41c35c86d38f62)) (q (w 0xff433f46b980da 0x1ebc36849d38d02 0x275635087a68da3 0x1b324ebc96d0cfd) (w 0x16a403046cd8eca 0x276e3db876893b3 0x1bda4eec9a50cf9 0x1eb432146f78f6e))) (q (q (w 0x1c5419949df8d4a 0xfc61f8867c8e2b 0x1d7a4f0c4bf09e6 0x1bdc36549e38d42) (w 0x19f44c6875a93cb 0x27a648587c093cf 0x1a024f5c5ef0d0d 0xa6418d49ed8976)) (q (w 0x27c60e6854293df 0x14c24f9c5bb0a5d 0x16ec29649f5870a 0x1e54146862893ef) (w 0x23ec39d49f98d52 0x27f647d86f893f7 0x14924ffc5a713b1 0x267c2924a018042)))))) (q (q (q (q (q (w 0x28164c687669407 0x19f2371c7a90dc5 0x1a9c3744a078b9a 0x1aa43b985308d4f) (w 0x46419046e992ee 0x282e2c6865e9413 0x283639c87b70eb9 0x2802507c6330ae9)) (q (w 0x12cc22c4a118eda 0x1dcc3e187269427 0x285e194830c942b 0x1b621f8c3ef07e1) (w 0x268a50cc6c30f5e 0x268e010801f0516 0x14b250dc58d0cc1 0x108c1f34a1d870a))) (q (q (w 0x1af43c3871a943f 0x2886036834f0e37 0x13b2511c95b0ecd 0x2896210873b13c6) (w 0x2842513c7c30e85 0x28464da873d0d46 0x10fa514c7a90e8d 0x1f044f6496f92de)) (q (w 0x1ee432f4a2b8d52 0x28be24588fc945b 0x1eca518c5d50d0d 0x1d0c21f4a33931a) (w 0x1f043424a358d52 0x1db42924a378d52 0x1e9251cc73d0d46 0x16143fb4a3b9326)))) (q (q (q (w 0x28fe1a289ec947b 0x3e2520c1af0a91 0x1eac31f4a438306 0x1cb63c9872c948b) (w 0x1a02523c9d50c7d 0x1e9431f4a4993d2 0x1ce4526c69f1497 0x268a528c439149f)) (q (w 0x24ec31f49a385ba 0x2956142835c94a7 0x27660a283e513b1 0x290a52bc5b50cf9) (w 0x178c3474a4385ea 0x29664b487b28d1f 0x296e20583ff0c49 0xd8248dc4a11235))) (q (q (w 0xfc0734a5d82ca 0xcfc48d4a5f85c6 0x19ca530c66f0ce2 0x246c0308a638682) (w 0x299653085a90b4e 0x14c04985b10c4d 0x177c3124a6780a2 0x18425285b094d3)) (q (w 0xba41664a6b87ca 0x177c0e8854294db 0x269e1a089a694df 0xd92538c1cd03f9) (w 0xf541bb4a738646 0x1ebc398437786d6 0x1afc3ac87888e63 0x10d23c4c06d0ba2))))) (q (q (q (q (w 0x29de2908a75933a 0x1daa53cca4d0f69 0x161453dc52111fa 0x29fe05b82b694fb) (w 0x10da540ca7d10c1 0x189c4324a839342 0x21b423d8a80950b 0x2a262c2865e950f)) (q (w 0x18fc3d2869f0f6a 0x2a361c2843e9517 0x16e443285b10c45 0x1aa43e0867d0b6a) (w 0x134c438863f0f46 0x144545848510aa 0x2184436809100a6 0x24c047850f0962))) (q (q (w 0x1a543494a87950e 0x1a564cf85208d27 0x21142c28a8b816e 0x21845438869088e) (w 0x11c442a4a8790da 0x2a465298520951f 0x2a02549c0b7086d 0x2a1c42c886d0916)) (q (w 0x23f647e87a69503 0x21a2543c2e70c85 0x12dc5474a958c7e 0x23c1b04a8f8962) (w 0x1da42904a978122 0x2a6e0d185249533 0xa3454ec7970c51 0x2a863d28a9f8d3e)))) (q (q (q (w 0x1ab40264aa38c7e 0x2a964b487a28d5b 0x2a5c19c8aa310a1 0x2a0431c8aa790d2) (w 0x2aa62bf85209503 0x259e049809112cd 0x1dca555c60b0ce9 0x2ab6297890b9216)) (q (w 0x1e8a557c0b70871 0xb5c3228ab1920e 0x23c1b14ab390d2 0x6bc5564ab58122) (w 0x15444348ab303ea 0x15f431186270b6a 0x24c048808d1532 0xf2c1d44aad8332))) (q (q (w 0x2a62559c5650ac6 0x218455688650afe 0x2ab606284429533 0x1b255bc28b0591) (w 0x1ec434b4915922a 0x14842bf88648d2f 0x15f43134ab98a9a 0x2ae429080930122)) (q (w 0x21843b48aa910ca 0x18a254cca9910ba 0x16143304ab98526 0x15f42bf8a849577) (w 0x1b22542c0930122 0x2122364c7010f86 0x2a6654c87018346 0x14c255ec5870a41))))))) (q (q (q (q (q (q (w 0xb5c3234abf8372 0x2b0e1be839a9583 0x2142562c5c50a5d 0x2b1e1a283610672) (w 0x1822526ca4d1531 0x10842ff4ac98842 0x23ee47d876a9597 0x244c42e4acd8cca)) (q (w 0x6bc2a8854f10ca 0x24404681f503fe 0x2b460628844959f 0x29344348acf0e01) (w 0x66454c869f0eea 0x12ec33e4a9990c2 0x1c02569c5b9159f 0x29344348a9905ee))) (q (q (w 0x10e448f87948e03 0x23ec55d491f8c52 0x2a664fd8664949b 0x2b56350876b0a45) (w 0x2b4c4384ad78f72 0x17142964ad990ca 0x148a56ec38515b7 0x1f043548adf8ece)) (q (w 0x2b8e1e1847695c3 0x148a572c3c308f1 0x190c3d2869f0ed2 0x16e4570867c8ed3) (w 0x2ba624d867295cf 0x2172575c1d30a91 0x148a576c54b15ba 0x287442e4aef94a6)))) (q (q (q (w 0x152c579c5b515e3 0x24c0488a670c46 0x299e02980510b62 0x21c2517ca2f0ed5) (w 0x1cec21b4af58976 0x15f43374af78d42 0x149257dc47b15f3 0x2cc5014afd94a6)) (q (w 0x2132580c70115ff 0x16d43434b0385da 0x14b4583c4b1160b 0xe143a18773087e) (w 0x2c2e167884c9613 0x280a573c57f15cd 0x10c408d4a038e02 0x2c3e2dc867c961b))) (q (q (w 0x29d2588ca270de9 0x12cc2764b1388f6 0x16bc589866e962b 0x2c4e540805100a6) (w 0x2c4c2a58b0910b9 0x1c0429287670d52 0x2154269850e9627 0x11ec245848510b2)) (q (w 0x1cf4049808f086a 0x1614291876d0d46 0x21843808b1310da 0x12c423d850e9627) (w 0x21642dc867d0cbe 0x1ee45338ad910ca 0x1aa435087730f82 0x161429187670ed6))))) (q (q (q (q (w 0x1c04049808f10da 0x1a86589887110c2 0x10d42d7847b0cdd 0x1a8c3b9873d15da) (w 0x14943b3876d0d52 0x2184540805300a2 0x1a8458988710e02 0x299e2da8ace8d43)) (q (w 0x1d9c35487c10c4a 0x2b9c4328a850a46 0x1c0404980910976 0x2b6643888610d42) (w 0x216422380b71089 0x287256cca0315b2 0x2bcc3124aed8b6a 0x2b64049809112ce))) (q (q (w 0x148c3b386a90ee6 0x218438086a1150a 0x17542ce8622950b 0x10ca579c0930122) (w 0x10ce00b801308be 0x1102588cb11056d 0x1cdc06286a90e86 0x1f6405380bc9627)) (q (w 0x277c3a540a7809e 0x21a458bc44113bf 0x2ac06b82d705e6 0x29c07980fb0182) (w 0x23c046806f1022 0x17941c2885c814f 0x10fc4288321043e 0x14416b82b7051a)))) (q (q (q (w 0x31422040ab80e2 0x13c057811c9633 0x26640554b1b80de 0x1a2419180b7086e) (w 0x1aa439b8a928157 0xd8c05589998e86 0x24404780a7108a 0x10cc31a84b108f6)) (q (w 0x13dc037807309ce 0x2c6c029804f0952 0x26ac21b40a788be 0x10ce2be85228157) (w 0x2a5a22fca270f45 0x249c22040a7814e 0x2c6e56080fa9357 0x35c05182f901f5))) (q (q (w 0x23c046806f1022 0xbcc05e80fa963b 0x13c3ec8b1d019a 0x211258ec08f011a) (w 0x12c40608b1d1256 0x1e8c58d492b88f6 0x2cc05b86a9108a 0x21a422089290e86)) (q (w 0x11ec047808d1256 0x2c0a494c0c10962 0x1aa43a18441018a 0x24ae05b84370e6e) (w 0x1bf458dc1a30571 0x10dc145873f0d4a 0xbec059884d1092 0x24ac42280f305e6)))))) (q (q (q (q (q (w 0x1a9616b808f011a 0x1d0c354875b09dd 0x12c423d86a49257 0x2a0c37e46a59252) (w 0x2c645854a838572 0x10dc39b86a90e86 0x11ec32a862f016e 0x1a9407c88450962)) (q (w 0x1a960468929011e 0x2aa4f1c9e30f4d 0x3e407982d70166 0xd8a585c08f011a) (w 0x2c76048808f05ae 0x1e9434f87391525 0x211458e8643163f 0x21a4494847b1616))) (q (q (w 0x2c7c31f46a58d4a 0x2c2e27b86a49253 0x20443ec85171299 0x249e4938434929b) (w 0x2c861c28b1f887e 0x194c05b82f91089 0x3b455a4a039406 0x1e5a076ca03089a)) (q (w 0x1a22226c7450f6e 0x2c0405880ed0a6e 0x3b631b8923129a 0x147e00980150a3d) (w 0x12c44a6c47b1641 0x118c35280ed10ba 0x1bc0398b0b09c2 0x1d9438440a7814e)))) (q (q (q (w 0x2c8442e40ed8e96 0x64c1c785451407 0x18cc0398811002e 0x2c8e1bd8a349603) (w 0x217421a85450e6e 0xbec58081d71642 0x2044327844b05e6 0x280a580c63300e2)) (q (w 0x11ec35086890bca 0x3c42254a038ca6 0x11ec5808a02964b 0x1a7c39c84349407) (w 0x190c594c7a5164f 0x1aa43ca8ab89657 0x190a354c6430f46 0x1e5623d8b29163a))) (q (q (w 0x29c5018b2d90d2 0x29e58586a50962 0x2c2c35286390891 0x280e09584ee8d4b) (w 0x12b2053c6a5014d 0x13c05384af09a6 0x2c2c27240a780a6 0x29e039806f014e)) (q (w 0x14a2352c2dd0c81 0x26442924a7594ea 0x1dda585c1a3056a 0x2cc63e38b2f8f52) (w 0x1e5a382c7a90e09 0x18a429787979366 0x108427649b38372 0x2cd605b82b89667))))) (q (q (q (q (w 0x19f24f1c9e30c7d 0x16ec33e4b378f8e 0x2442a586249673 0x2443124b3b8126) (w 0x27a433e4b3d8126 0x24c0488626967f 0x68c2914b418b3a 0x147e28f86369687)) (q (w 0x18045a2c5b50d11 0x1a8c3b084ec968f 0x14744ab46a38f22 0x2d262db852c92af) (w 0x19025a5c9b90eb9 0x28cc33e4b4d91fa 0x28ce5198662969f 0x2d463e087c30f15))) (q (q (w 0x163447e4b538bfe 0x197a5aac64111fb 0x188a34fc69f0f6a 0xc6a5abc8610baa) (w 0x11025acc5730c66 0xca43314b5b8182 0x2d7e176836296bb 0xb1a5b0c091011e)) (q (w 0x2b4616b82f915a2 0x2d8e1bd80c10889 0x148a5b2c58d0a41 0x4645724b678afe) (w 0x160432f4ae5802a 0x1d8e3b2876296d3 0x5ca5b5c5c5167d 0x1b435e87870dba)))) (q (q (q (w 0x1e4c3bc852c96db 0x2dbe21f87490ef3 0x11ec5954b71870a 0x2dce06080f09657) (w 0x262e1c2898b0c7d 0x1b247ec8fd0c7d 0x6f416246bb8d76 0x2ca431f4b75858e)) (q (w 0x2de6486873696ef 0x19f2076c0ed058d 0x16ec1c28b7b92de 0x21843808b6696fb) (w 0x2bc42ed85e510ca 0x2d0a578c6870b6a 0x153c42485730afa 0x295c56c85150a82))) (q (q (w 0x2c841bd83a110ba 0x21c4262843f08ae 0x1dcc3e0876d15e2 0x1f0c3c987430e9e) (w 0x21a421a87370e7a 0x2154053847b0f2a 0x1cfc4cb82b68e87 0xe1421083968f2b)) (q (w 0x2bc63c98790932f 0x2dfe2dc8b53161d 0x21825c0c1c70a85 0x15f42c286210ba6) (w 0x1e625c1c0930122 0x25b6314867d12da 0x2b1e048808f158d 0x167442e85c510c1)))))))) (q (q (q (q (q (q (q (w 0x2442da86231676 0x2c0c1b14b3b8126 0x2b1e048808f158e 0x2182581c2f70aa9) (w 0x16d42e286230b3a 0x19f25c2c0930122 0x25e43b94b87931e 0x2e2649b874892f3)) (q (w 0x12a25c5c5db0d0d 0x13c02987430a22 0x1d0e0538093011e 0x15d25c6c0a90635) (w 0x17943434b8f8b6a 0x2e4e056811a9723 0x21825cac0a70d15 0x16ec2dc885d0a2a))) (q (q (w 0x2e662c685fe972f 0x13ba385c71f0e15 0x16144304b9b825a 0x2442be86230ba6) (w 0x1ea43954b9d8126 0x1de63bc87c88e57 0x2184380857f14e9 0x2b6253ac47b10ca)) (q (w 0x1a8453a896792ce 0x1dae3d4876a8d43 0x12ba53ac6390ca1 0x23c02780530a22) (w 0x18da5cfc0a70126 0x29d45cf4ba18532 0x15fc53b46a18d42 0x1a842a58865173f)))) (q (q (q (w 0x2cca350c47b10c2 0x2e4443288710976 0x10d439c87b70eba 0x29c23d849b10b2) (w 0x2e8e2a586a10e86 0x2e962ff869f0f19 0x21b45d3c58d14f5 0x11ec2a588651746)) (q (w 0x15cc31285b29747 0x14542a0838f077e 0x1cee3d4873a9753 0x2ea42e98ba710c9) (w 0x2044039805308f6 0x2e8c049809100a2 0x1a843a1849b10da 0x13c02984ae9753))) (q (q (w 0x2bd45804bab9752 0x18dc5ca86510ca6 0x2e8c350851508f6 0xc7a57acba910b2) (w 0x2c0610d85790cda 0x1f043e1875b1665 0x21340e989448f83 0x2d0443287c1147e)) (q (w 0x1bc23d88710976 0x10c45d488591746 0x11942338b0110a2 0x18d43ec8811123a) (w 0x1d0c28a8bab15ea 0x1a840538b910d42 0x119431c84ae88cb 0x119602780531752))))) (q (q (q (q (w 0x1892350c29905a9 0xfc43288490aa2 0x14b41cd8b650b6a 0x1e4c3b987290eda) (w 0x1ce439e87c30f6e 0x24c04884350e6e 0x14442238845070a 0x13c029847b095e)) (q (w 0x21740538093011e 0x2c2239cc86d08ca 0x119442e847b1242 0x1dce25d8b208edb) (w 0x119442e847b10e2 0x1d0c39c849b10b2 0x36c21b44658eda 0xe5c4ca84348e73))) (q (q (w 0x1c1e38382c48edb 0x10843e0c3850ed9 0x24765c4843e9023 0xad2490ca390869) (w 0x2ddc4344945851a 0x2bd62328b2c9473 0x32c35e87870d8d 0x1ebc3c246c780da)) (q (w 0x18a4226843e8f0b 0x940a389fe9603 0x2cb651185209613 0xdac1e14b418a5a) (w 0x26464c882b49723 0x1ada499c9330f35 0x1e5c29646b78f5e 0xa343cbc3850c52)))) (q (q (q (w 0x2ae42268b18972b 0x11d41b883c2889b 0x20e4040437188e6 0x68c4c88b429573) (w 0x2e8e19c86729323 0x2272499c9330c51 0x27025d4c28d0516 0x68c49049c18aa2)) (q (w 0x2eb62f186889757 0x1cfc31487650f39 0x2a725d7c4350e7f 0xa2431b4a9d8f6e) (w 0x2ece1ef84289763 0x17fa5dac0cf059d 0x10842db8bb78b02 0x128c25280609773))) (q (q (w 0x100420786209777 0x275c3bb4bbd871e 0xd3426786808eef 0x12445cd866293af) (w 0x11125cdc7b90ebe 0x2efe1c2863f08be 0x90c09e894100c1 0x16c2d74bc188e2)) (q (w 0x74c16a4bc380ba 0xa4c1a2830c978b 0x2f260e682cc978f 0x16b2057c0af0a3d) (w 0x245a28fc5ab00be 0x16ae1908319027a 0x16b60d780c105a5 0x2f2e33089b90f19)))))) (q (q (q (q (q (w 0x45c0b74bcd8c02 0x4e40c24bcf82f6 0xa845c64bd182c6 0x2f4e10d8318971b) (w 0x19f25eac4b7167d 0x1c6c1a84bd78b8a 0xd462de85bf00da 0xc6c18e829f043d)) (q (w 0x1edc3da86608b7b 0x1ed623f865e8e37 0x2f660c981910631 0x2f25edc18f0355) (w 0x11025eec0a50276 0x19c23a3c7a90e8e 0x283c18c4bdf8672 0x13434c86f0941f))) (q (q (w 0x1a5e34b80048d33 0x17fa5f0c18106c1 0x59c1b14bcb9796 0x1e443c9876097c7) (w 0x10845a98ace8ec3 0x187c1ef86248f23 0x2f96283862696a7 0x2b225f3c5810cc1)) (q (w 0x4cc15b4ac98b1a 0x2fae28a854897d3 0xd345f6c4c10d01 0x95c12a82c497df) (w 0x1244198866297e3 0x2fd6258868c97e7 0x87a5fbc4d30d15 0x1adc0364bf9846e)))) (q (q (q (w 0x2fee10983188d6f 0x2ff62cf85a100c1 0x276633889d90ce5 0xc6a5ffc4270a1d) (w 0x58c18d4c0182d6 0x1c6e38d87a49807 0x1df2602c13906bd 0x1ea437c477d8f6e)) (q (w 0x301e4c68b0e8df3 0x5142544c098f46 0x1c6e38d86429817 0x24ba3c0c7930f01) (w 0x179c2b9479385b6 0x17fa606c3bd0a2a 0x18e45ef4c0f879a 0x187c20286269823))) (q (q (w 0x104420186249827 0x305e0be8364982b 0x113a60cc59d0ce1 0x306e28785090306) (w 0x1f1c60ec4c50d01 0x1e9e32087a70f52 0x11c260fc33915d1 0xa645e44c21877a)) (q (w 0xdde01483769847 0x2f725c8c3d51721 0x23c5e84bdd804a 0x6a601381a897a3) (w 0xde20d5c0270355 0xe40ec43798052 0x6b601381ac83b3 0x35a05fc025017d))))) (q (q (q (q (w 0xe40eb40d7806e 0x34e01b80d283af 0x34206ac03701a9 0x23c0c240d1806e) (w 0x10e01a8042830b 0x2f2143c091050d 0x24c21540bd804a 0x10a604984288857)) (q (w 0xdd2022c0350089 0xec1c940298052 0xe4601d839086eb 0x10b21c7c03b071d) (w 0x24c5d943938126 0x8ce1198bda885b 0x254a00ec01d0081 0xc40e040418a32))) (q (q (w 0x70e01881c28383 0x9ba065c02f0195 0x21c0ba426f8112 0x5ce043817282eb) (w 0x2542139c08904e5 0x22413849518a2a 0x254e28c8a6e84e3 0x2f12537c2eb1769)) (q (w 0x16dc50e4bb38536 0x2f1631c866e976b 0x2ba572c43115c9 0xec5de40ad815a) (w 0x276604789d8815f 0xd420dec02f0379 0x1a6c00243518b76 0x1634e80048d37)))) (q (q (q (w 0x13234ec6b30099 0x1ad402646b18d62 0x1ace35e806c809b 0x282036c6bf00d9) (w 0x1b5c09b40a18d82 0x1ad63908366826f 0xd9a35ec72506cd 0x1e6c31443678e46)) (q (w 0x1b063cc86288d7f 0x18a236bc79d0c51 0x1d943a546298f3e 0x1c8e3b287548e43) (w 0x1b3a35ec7650d79 0x1c7c38946cf8e3e 0x1c7e3e1874e8e27 0x1ad2050c7c30141))) (q (q (w 0x1edc38746b58f86 0x1c963db87508e1f 0x1b021b3c7b706cd 0x1ebc36146c18f52) (w 0x1bae3d786ea8d87 0x1bb238cc7af0e31 0x1ec439946ed8f62 0x1b163d086c48e67)) (q (w 0x1a7234dc7a10d35 0x1e1c359469d8f0e 0x1b63ac806c8d67 0x132002c71d0009) (w 0xdc00c404d8e3a 0x1e603c8018806f 0x6238ec7cf0031 0xd400c402b8056))))))) (q (q (q (q (q (q (w 0xe601c8018806b 0x6201dc03b0031 0x1dc00c407580ea 0x1d2e407801880ef) (w 0x623a7c8250031 0x206400c47519042 0x1d6641680188eab 0x623b2c8150031)) (q (w 0x210400c47879062 0x1e6e41c80188f33 0x623cec8290031 0x207400c479f907a) (w 0x6641a80188f43 0x202006c00d0101 0x44040400f801e 0x2063e980808023))) (q (q (w 0x76042802d0039 0x112021c0230085 0x9c11940458046 0x1c7600d871c8467) (w 0xd2015c7d10055 0x1f5c3a540358046 0x2063ec80808e97 0x1d423a7c7ed0e9d)) (q (w 0x1f843aa47518fd2 0x1d663fa87588eab 0x1e1a3b2c7dd0ec9 0x20243cc47878ff2) (w 0x1e6e400879a8f33 0x1e7a3cec7f10f39 0x1f943d0479f900a 0x663fe80188f43)))) (q (q (q (w 0x1d8627887610c11 0x15ea3d4c1a10a45 0xdca3d7c573046e 0x68c4af47b1877e) (w 0x15cc3d785b28f6f 0xec01c85488f87 0x1f4e02e811a8f9f 0xa8c01b803905a5)) (q (w 0x20164fe86608fdb 0x203e194858d0f6e 0x20563a7847f0f39 0x8f440cc2310ae9) (w 0x31444f481d850e 0x144006482190f2 0x2096009825f043a 0x20a6400886900c1))) (q (q (w 0x233a022c08d0089 0x145c2a0482d9292 0x20d60b680d69063 0x139241cc16d01a1) (w 0x137a41ec07900ea 0x139226fc4e300fa 0x2afc45644e380f6 0x1a02420c89b11c2)) (q (w 0x16144714949868a 0x16142904bbd8b1a 0x30960b5811a97b7 0x25244538b0f1149) (w 0x30a62c288e8984f 0x11fc4614c2b8a42 0x1ebc10e4c2d919e 0x2ff42b94c2f8af6))))) (q (q (q (q (w 0x86c5fe85749863 0x22e44a488f29867 0x7442a44c359152 0x9841318196986f) (w 0x30ee0b381849873 0x111261ec5851149 0x86c2d54c3f818a 0x234c23f88c69883)) (q (w 0x311614982c49887 0x311e46b84b31195 0x311c25d84c5117d 0xc0e1818458988f) (w 0x312617282dd1111 0x77c0d78b5b05a5 0x2a843214c4b84ce 0x313e552863e989b))) (q (q (w 0xfac12b86d311fd 0x4ac04b8157020a 0x110434084ed09de 0x1d8c21b845908ae) (w 0x264c3928a27131a 0x2f543d287a30f5a 0x213c457847d0c7e 0x2a8c5eac8b1103e)) (q (w 0xc8c4b5894498a3 0xa34277817106be 0x1c94181894498a7 0x314c3af875d0df2) (w 0x1cec3a943038d02 0x48c0958459086e 0xfc435986dd02e6 0x314e23e84ed09de)))) (q (q (q (w 0x314c62ac6c10ebd 0xd241a3830305c6 0xa3423e81a30d02 0x315e36c81728607) (w 0xc0c62cc6c10f8d 0x219c46388b9051a 0x31444698897106e 0x316e55188bc98a3)) (q (w 0x11f421b4c5d91e6 0x2c6e05b8b1a98bf 0x311c62882d71899 0x31746238bd518ba) (w 0x2a0e05b8a8297ab 0xc0c16b82eb1106 0x68c4338837186a 0x316445c828d08fa))) (q (q (w 0x225c46388b9051a 0x311c62e8bd511a6 0xb9447c43038d16 0x2a7261ac28d17ab) (w 0x122421a4c518526 0x5c41ca84f298bb 0x77c0f1826706c6 0x227c17682d3035e)) (q (w 0x10fc22089490182 0x1b843a2875d0f8a 0x10d20f1c1a3153e 0x276c4c9852915f6) (w 0x13cc246817295f7 0x1b7446284211666 0xd1c46086b30a96 0x1a041c283810692)))))) (q (q (q (q (q (w 0x1d143ae87c5087e 0xb5c171865315f6 0x23240d1863903c6 0x22fc4118853111a) (w 0x1b720f1cc471196 0x2bee0b988238d3a 0x3fc1e380b7064a 0x116422b8437128a)) (q (w 0x18a43a989a10dfe 0x68c14686c10dae 0x286406543c78116 0x54407f810302e6) (w 0x116436087529433 0xb641718a1918c3 0x13bc5088151078e 0x1d143ae844109da))) (q (q (w 0xf1e146847d153e 0x19ba508c47b0869 0x25041b983e307c2 0x19cc605835e9433) (w 0xa743f68a19134e 0xb3c31986350536 0xdec06088a105da 0x1f1421f84411292)) (q (w 0x216431c8a9f0e8a 0xf1c46b88d50fe2 0x31644a443c7988e 0x286614d81d88fdb) (w 0xbb406c844b0ca9 0x5441a3888918a6 0x110427786811292 0x211c3a2875d0f8a)))) (q (q (q (w 0x2a74447847d102e 0xf1c44d88990c72 0x78e1468c4703c6 0x24121e3c3470d8d) (w 0x302e33786730682 0x412629c2f30ca5 0x48e0a8809b0246 0x1d4c631c73b0869)) (q (w 0x1acc36a812308b2 0x19f41f6815104ae 0x110427684ef0d02 0x1d143ae87c5087e) (w 0x22bc23e884f103e 0x22bc23e8b271162 0x311c0f188b1117a 0x3162091c3030d16))) (q (q (w 0xc0e34081e3851a 0x2eba1f6c2e50c81 0x30d446946b3851a 0x34007874e98cb) (w 0x2eba42ac8550022 0xb5c32a4c6788fa 0x24144d3867098d3 0x22c04384f298d7)) (q (w 0x99c0b8836298db 0x31c6081890e98df 0x1952639c0c1059d 0x152c3294c7585e6) (w 0xd241a3891498ef 0x137c17f812298f3 0x31ee207838e8247 0xb1a4b6c5c512d9))))) (q (q (q (q (w 0x2dc62f4c7d868a 0x31fe0a584a898bf 0x13b2591cb230f45 0x190a640c7ad0ec6) (w 0x283421a4b239646 0x320e0dc8ac4941b 0x67e192819f0569 0x2402192c41d09d9)) (q (w 0x188a0d9c1b70366 0x20ac48a441d8506 0x10845bf4c8590b6 0x1343c14b7f8afe) (w 0x152c4be459b8b36 0x321e23e84348f07 0x67a644c2e31505 0x1224357419f851a))) (q (q (w 0x1c4c3e64c8b891a 0x32362dc89028f9b 0x19c2647c5d30a81 0x12846354c91920a) (w 0x11ca635cc0b093e 0x2f06339866f1782 0x251235cc2510d71 0x2c24b2c1a312ca)) (q (w 0x8443e7800d14ba 0xef41df8231041a 0x246c2b9857508d2 0x18bc316862b0cd2) (w 0x324e01f839e841b 0xe264ac097020d 0xd8264bc011001a 0xa343604c9982ce)))) (q (q (q (w 0xc9c05c82b69937 0x78c33e4c9d851a 0x32866358892993f 0x1234651c0b9086d) (w 0x22542dc8ca0994b 0x327c3f0884914ca 0x8442ba4ca18c72 0x12ec6504ca78a3a)) (q (w 0x32a62508a629943 0x32ae17c82ed10e9 0xd8a656c5150ae9 0xbb427781711896) (w 0x26343b189490fca 0x1bd437e86e5144e 0x11944a2891b0df6 0x19bc191833f08f6))) (q (q (w 0x2b82625c6390ce2 0x1e0c3f24ae18afa 0x32be31c8a650fea 0x5c42778a9f0eb9) (w 0x19b46448cab06be 0x2b844a4828d08f6 0x148a570cca11896 0xc8c4a286fb1262)) (q (w 0x15f431c8ae10ce6 0x68c25d8ca11896 0x1d745994ae19942 0x32bc4c987fd1897) (w 0x11ec48d8b21086a 0x18e4338866f067e 0x32be05a84389913 0x10cc658c9690ecd))))))))) (q (q (q (q (q (q (q (q (w 0xb640d18c890867 0x2b52644c28d1942 0x1a042be87c70346 0x32242328ac70cde) (w 0x2b8425d8ca10c72 0x32261f884ec95c3 0x225a650c9d50e21 0x16744754cb3989a)) (q (w 0x19d42e585c311ca 0x2514645832311fe 0x219c41b87ff033e 0x9540ef4cb588f6) (w 0x3f4239424b8496 0x32e60f189ec996f 0x2dc06589ab0869 0xa3415c8cb5016a))) (q (q (w 0xa3435d86c512d6 0x12ec33e8867106e 0xd72362c1a303c6 0x83414180bf05d6) (w 0x269c33a84a11236 0x167428a8573076e 0x237447588e514ca 0x1b1450385c10b92)) (q (w 0x78c25d867d0b6a 0xd1c45488691002 0x83665c8349068a 0x1b16042808903cd) (w 0x2b846598c4d0419 0x24142dc88e4841b 0x32a45328a6111d6 0x1d124d5c8691002)))) (q (q (q (w 0x3042208cb3953a 0x19f44d5862f059e 0x22a414684bb18b2 0xb5c57082d905ca) (w 0x2a8c44b420d841a 0x836570820d1357 0x2b860d1896915bd 0x21c44048a610afa)) (q (w 0x10da65ac6391136 0xa3465a4cbb8f2a 0x83444d8c3511e6 0x1b840ef420d8246) (w 0x3a416981af153e 0xd7c455826712e6 0xc0c17c834506ba 0x1102181c3230976))) (q (q (w 0x12ec0608a9f0e8a 0x18bc1a288ab059e 0x23c417c83031972 0x1bd2181c899189a) (w 0xc0c4a24cb593f2 0xc0e44c81a3196a 0x27b265cc28d123d 0xac465c4cbd98b2)) (q (w 0xd241e34cbf8606 0x11041c089ed078f 0x2a743a287c5087e 0x12ec0d182bb016a) (w 0x21ac41d828d196a 0xc0c16c8cbf01b2 0x64410e43039132 0x33065508a86997f))))) (q (q (q (q (w 0x5c40ef85ad01c5 0xbb41ae835f04ce 0xc8c4f683451156 0x1bd44c686fb0dca) (w 0xa3415c86fd0d9a 0x16b60d182e3016e 0x79a59cc4bb1671 0xb8c01f8a5f18de)) (q (w 0x27b41a288ab05da 0x1bd44c686fb0dca 0x16b415b86fd0d9a 0xa341718cc111e2) (w 0xc0c44281a3016e 0x836106889911ea 0xc0e46885b9119d 0x319431c843314c1))) (q (q (w 0x21643f8828d0346 0x16b62e288ce8867 0x83446a8433111d 0x12ec22041238246) (w 0x10ce25f8c88841b 0x2d74637cc630f71 0x3194661c48b1913 0x331653c8b5c98cb)) (q (w 0x319444788970916 0x331e37c87b698cb 0x25be266896f140d 0x1adc4e6c4cd1399) (w 0x124c24a85990d5a 0x26343df8b5d0cc2 0x1edc37a86ff144e 0x215c3f788270652)))) (q (q (q (w 0x29645ae4cc9911e 0x33361c0896e9997 0x333e4be854b119a 0xefc01b81cf001d) (w 0x29bc06684e508e2 0x18b431782cf059a 0x234435b83e9199e 0x16642c688cf0d5a)) (q (w 0x1fbc41386611576 0xbb442c87f110ae 0x124c24a8a5910f6 0xa341948c8908f6) (w 0x24dc35f4ccf9142 0x33241718cce99a3 0xd1c6328cc3111e 0x31960918349068a))) (q (q (w 0xada664c0b5086d 0x32561468c9d192a 0x122c5ae8a2b0f65 0x333e17289649457) (w 0x334e447832911a6 0x67c112897b0de9 0x325436886ac92f7 0x67c5ae830d0926)) (q (w 0x1be44dc870f193a 0x29620cfc7c70f8a 0x16643564c95851a 0x2d743308493092a) (w 0xca44e986b7192a 0x316441387ef10ae 0x331c3884c9d851a 0xa3419482510616)))))) (q (q (q (q (q (w 0x331c0cf867e998f 0x215c3f7828d0652 0x325c200861c833f 0x18bc3308a6f0afa) (w 0x1c4c32981d30f7e 0x14542a585410a86 0x234446788cd0616 0x170c2e585cf04a2)) (q (w 0x1fc414683290b6a 0x19fa663c24710b2 0x228443d8cc718b2 0x67c16b82d905c6) (w 0x223c228828d193a 0x3164340419f99a6 0x3194515819f099e 0x13ba0cfc28d0246))) (q (q (w 0x332a43dc16102a6 0x48c0cf88d70916 0x26c220419f851a 0x123c57d84f298cb) (w 0x327625f843307e2 0xaea663c5c511b9 0x327447f4cd38346 0x123c1924c9d8d5e)) (q (w 0x25ee146897a864b 0x1d5266ac00f0f35 0xe041ce4cd7801e 0x26c0834417882e) (w 0x202c002409b82ae 0x161d58735009a 0xeae35b812b18ad 0x263418684550d01)))) (q (q (q (w 0x11563d287a30e1e 0x332a39accc30245 0x48c39a88bf090a 0x10a2091c19f051a) (w 0x1664330419f87a6 0x2452405c32b0e6b 0x13b4219832b079e 0xd1c1a486630cbe)) (q (w 0xa4c63e4c578d02 0x1ea62cc87a898fb 0x332e1f883fb0739 0x13b40b983cf1045) (w 0xd1c47f43cf89de 0x89418548238692 0x23fa112c32b0cc2 0xc9c5f44cd99916))) (q (q (w 0x2d40ad86b8864f 0xa3415b830d0616 0xc9e14683268d73 0x11da665c03f1995) (w 0x3fc22c4cdb82d6 0xa6c28e863699bb 0x107c2c185fe99bf 0x33861a2892e8b07)) (q (w 0x1084599812f09e5 0x338e1f688f0825f 0x18da240c48119b9 0x11c266ec431053a) (w 0x309423b4cdb99b6 0x339e5ad82ce99cb 0x1c9a674c3291435 0x8415d4ceb944e))))) (q (q (q (q (w 0x16543004ced803e 0x1de4503426d84da 0xada3bcc5cd0706 0xb8c53f49fd93fa) (w 0x33be137860894ff 0x124c24a859518f1 0x19f45ae86610b82 0x1bd437f898d0f7e)) (q (w 0xdf421f4cf18652 0x33ae675839699e7 0x333a67ac385072d 0xcac3304cf78652) (w 0x197a67cc2710452 0x33f62768cfb9696 0x28a439d87390881 0x33fe2ca86608e73))) (q (q (w 0xc943564d018656 0x148a681c75f1736 0x1502682c1a30b1e 0xedc2154d078ab2) (w 0x2a846714d09877a 0x341e28a8d0699c7 0x2a6a685cc3511d5 0x343632087a513b6)) (q (w 0x16e433f4d0f85ca 0xcc01784429a23 0x23c04985109a27 0x324419f8bba9a2b) (w 0x29c2894c919816 0x29e68a808f0126 0x2374683837b1601 0xa3433e85b50b76)))) (q (q (q (w 0x343c14688e518b2 0xd7a573c1a315ce 0x1b12683c18305d6 0x170c33f46c58346) (w 0x181a68bc3471a2b 0x11c268cc08b0112 0x3426605862d1a12 0x15fc35f8af10bfd)) (q (w 0x105468488e50b72 0x1314463849b1836 0x30d443488010962 0x338c146812315ce) (w 0x28145874ae79a16 0x3242671caa9186b 0x26aa648cc0b094a 0x1d9c29249ab95ce))) (q (q (w 0x34260d18ae792d2 0x16ec46c4d0b851a 0x149268dc67d161e 0x68c5b34d1d8ed6) (w 0xdbc203838e96cf 0x34866588b669a3f 0x10da691c76b16cd 0xfc1cd4d2588f6)) (q (w 0x34a61ff842a9a4f 0x2c3a634cc69058d 0xa34648889318b2 0x225431c87e11092) (w 0x126c0c1850c9a57 0x1314062888d10e6 0x18e44b988890962 0x19fc3e3870518d2))))))) (q (q (q (q (q (q (w 0x224c44485b9068a 0x21241468c9112e6 0x247a382c6390fc2 0x111c4398c69816e) (w 0x226444a8d2b0e0a 0xa3409189ab1a16 0x26ae67b88ea8e0b 0x334a67bc7130f7d)) (q (w 0x31e2669c329051a 0x2d7468084950926 0x34b632d863a9a57 0x2d43dc83c70e8d) (w 0x19f42e08cd31a56 0x34aa1e3ccf1068a 0x28a44dc843f0702 0xf1e1e387c70f8a))) (q (q (w 0x19fa04dc09b0881 0x33a2669c30b0aba 0x26ae4d58c95992a 0x2dc53f89e514bd) (w 0x26ae4d5870493cb 0x33e424a84930d31 0x77c5ae86610452 0x1bec37f86e50f7e)) (q (w 0x8a60d183290f6e 0x96c34cc23b050d 0x22040c1836306be 0xb340d7822905c6) (w 0x229c17689730c5e 0x218c3fd8345068e 0x1b54242809a8453 0x4a41e8809b8d3a)))) (q (q (q (w 0x2d743308225061a 0x1f1451489b90e1e 0x218c11486810f8e 0x896194828d0ff6) (w 0x1b563b581a313a1 0x8943dfcce90f72 0x25ae4b58a7e844b 0x2746194828d1102)) (q (w 0x279604389e51085 0xb8c40987db078d 0xa3419489e5101e 0x164c094809a878f) (w 0x2d743308d01061a 0x28a44dc870f19da 0x1a043e387c50df2 0x111c4e889e5078e))) (q (q (w 0x26e194828d044a 0x2d7452f849502e9 0x1adc3dc86cd0db2 0x2dc2668c9b0dfa) (w 0x8a4223888114fe 0xa342748349068e 0x218c419809b0652 0x1c443e38cd28253)) (q (w 0x56c12888fe82eb 0xc2c186867f13a6 0x1edc37a870d131a 0x124c24a897b0d5e) (w 0xca41468b5d0cc2 0x3222112c28d14b2 0x22040c1850d08f6 0x20cc258822505c6))))) (q (q (q (q (w 0x892114c8630ff6 0x8a4223888105c6 0x20cc3fd88630252 0x2b5c330409b8136) (w 0x26a112c58d0253 0x1c1409189ab0f7e 0x17041c08b7a8137 0x2a1c49c82b68453)) (q (w 0x325444a4251816e 0x23221e3c7050136 0xa0c1b046d9898a 0x60c17580fa8e0b) (w 0x1f6e0d1899a8f7f 0x203e0458085073d 0x150a409c9930871 0x60c07d49398ba6))) (q (q (w 0x3c008803692f7 0x27463198c2e9357 0x27960e682f103f5 0x2b5e16382530591) (w 0xfe4617c16111fd 0x145c28c87869913 0x334e3578c889937 0x1f1c676c76b0a41)) (q (w 0x334a67cc58d19e3 0xe145a04cd38066 0x34be2c685bb1a57 0x323a39ac32f0e69) (w 0x6bc1664c8f8a2a 0xf5c0304d3193e6 0x18b423984790296 0x3c006879c9a67)))) (q (q (q (w 0x18bc5ef4d3590b2 0x34de4ed878c97bf 0x936126818b040d 0x261e2ff89870c81) (w 0xb24162815d06a1 0x1d9c4ad890d0a5e 0x34e61458b430372 0x34ee18d82350641)) (q (w 0xb1c492c9250e05 0x34fe67687b89a7b 0x1e5605b87950871 0x35061648b790871) (w 0x350e1c4838b1201 0x2e262218b890a61 0x351602e805b0b61 0x2c626a3c1a50a45))) (q (q (w 0xb1c384c7090e42 0xce41514d49818a 0x352e3398009000e 0x5dc0404d4d8c5e) (w 0x8c16980f104c6 0x9741b14d4f804a 0x353c06780e90102 0x25cc34484110896)) (q (w 0x18bc6a6868b05da 0x5dc06780f09a9b 0x11da6a7c0250046 0x18d426f84e50812) (w 0x354e2f389d09aa3 0x1d3c6aac47d14ed 0x353c47b8d5108e6 0x1f6402b805500b2)))))) (q (q (q (q (q (w 0x24003800b0fe2 0xbb46a682990c6a 0x112c317866f0afa 0x18bc6a5862f12e6) (w 0x5c450684ee8fb3 0x9401182f901e2 0x2c6247bc4bb0916 0x5941af49999332)) (q (w 0x1f7417c88f701ae 0x1f9424580071332 0x9740404d4d8976 0xbe4078835d02ee) (w 0x20d420889990fba 0x202434586890962 0x9401180071a9a 0x2b8a6a6c7e50916))) (q (q (w 0x5dc04084e10bda 0x10444cc87dd01e2 0x1a2c34484b1106a 0x8c0058059000e) (w 0x2b8e3f28635004a 0x1f745148b5b11ed 0x12ec33189990f72 0x26643b248f78916)) (q (w 0x1a2c57184b105f2 0xa8c18988f71012 0x353419187e50916 0x2400587d90f3e) (w 0x198a47bc7f1000e 0x163400c4ae394b2 0x154458587549a9b 0x353e0058009000e)))) (q (q (q (w 0x2b8a6a8c62f0ca5 0x1fa4194848b0512 0x1f643cf88f70532 0x1fc40058009000e) (w 0x23de67d8b328fb3 0x12ec571c68b1011 0x193c2a24d578962 0x1a22165c6330596)) (q (w 0x312c00c4d598bca 0x1fd421a854b1326 0x2c00480071642 0xa644cc87e49897) (w 0x1b5c4d08a929ab7 0x357e0d187549abb 0x356c1518a8305e2 0x2400382f90eca))) (q (q (w 0x355c23d82890016 0xb2a151c7f105ae 0x10fc3d087f506f6 0x240038b19151a) (w 0xa8c3ec42cb8016 0x356e2ce85728547 0x11ec3178c4b0ca5 0xa8c3f88d570fb2)) (q (w 0x2d0c2fe81e68547 0xfc64982e30346 0x153c2a587550032 0x240038b210fea) (w 0x1cb437289310016 0x2b8a0f3c4350e7a 0x194c0f385fd898a 0x111c27b87650c5e))))) (q (q (q (q (w 0x1d3c23d862f0caa 0x1c00580090936 0x1a1c40447d98546 0x2c8429684c50b6a) (w 0x10d439b895b070a 0x153c5d587549aaf 0x126c3a78d570fea 0xa8c003800b0012)) (q (w 0x20d40794d5788f6 0x13e40f387dd05e6 0x8c3278d570962 0x1c3ec847b004a) (w 0x17f416540f38546 0x194422384f70eca 0x10d439b8a2701e6 0x1d3c3ec847b0c5e))) (q (q (w 0x1c00580090936 0x18bc6a580f38546 0x2c4458c41e785da 0x2a2c3b242cb816e) (w 0x15f40f38655088e 0x2400380f30cde 0x3ce151862f0016 0x640f3ccb116c9)) (q (w 0x1e843f0897d0aa2 0xa2431782db05c6 0x2400580f30f3e 0x34bc3ac44f7800e) (w 0x111c4bd45fd8a9e 0x8c27b87dd0fb3 0x13de16b82a3004a 0x20d636b87211559)))) (q (q (q (w 0x19522fec5fd078d 0xbe415184470c5e 0xd7413c80809623 0x1a2c17b84d909ae) (w 0x34bc69c88090fc2 0x163427b87d70fa2 0xa643f282a30646 0x3cc3cf83290ea2)) (q (w 0x352e003800b0012 0xae437d89311685 0x1fd44e187550346 0x13dc144862f1a96) (w 0x16345888765016e 0x2400580f30f3e 0x1ee43304d4b800e 0x201640282b69aaf))) (q (q (w 0x13dc144858d1a96 0x1d9405b80f30f3e 0x24003800b1622 0x11ec0b8850e81e7) (w 0x10dc52f84150962 0x2684366839d151a 0x1bd437e872d144e 0xe1401f80b70df6)) (q (w 0x1d643aa81a30572 0x24003854b0aa2 0xae237dc0b70016 0x1d0437f82f71abe) (w 0x1ff437d86530872 0x2c443b280b701e6 0x2400382a309ee 0x3ce144862f0016)))))))) (q (q (q (q (q (q (q (w 0x1d52151c2fb0ca9 0x1c2a884f79536 0x2b8a37dc00b0012 0xa140ff46fd8962) (w 0x2b8e258844094bf 0x1da2588c16b0639 0x18fc3cd47698346 0x2c004800701e6)) (q (w 0x8c0138a5e81e7 0x352e249843494bf 0x1e946afc2891539 0xb943b440f381e6) (w 0x358e10c85749ac3 0x35961a58bf10cfd 0x359e357815f11fd 0x1982571cae30d15))) (q (q (w 0x7241694a7994f2 0x35ae19486609ad3 0x34a60c18d290a1d 0x8a26b6c27904c9) (w 0x4c421b4229899a 0xb9c1284d6f826a 0x2fb61a48bec84a3 0x24ca6b8c25d050d)) (q (w 0x35d61498d738afe 0x20604084110d15 0x626bbc3390631 0x2c00380091ae6) (w 0x178c2f687f90516 0x3c2040c7e50102 0x35e6012802305f2 0x179400c8d210ff1)))) (q (q (q (w 0xa2c0dc87f50bb6 0x1fe600480070016 0x1f844e18a1d0eb1 0xa2c16d82c90ff2) (w 0x16d40058009000e 0x20544cc47f9818a 0x1c2c3fc86390f3e 0x2c643a4874d126e)) (q (w 0x5b40b38d790eca 0x1a2c25884d909ba 0x1fe60058009000e 0x2c6439087ad150d) (w 0x1fe43cd868b0962 0x35e60058009000e 0x198c32f822f079d 0x27544dc87631736))) (q (q (w 0x205432187a50f5a 0x243f887d70036 0x19d200dc0070016 0x148c15a857d0646) (w 0x19143d289db0dee 0x6c3cf84a90346 0x5b407882f50eaa 0x1a2c25884d909ba)) (q (w 0x1646bc87dd02ee 0x53c02a80250046 0x1fe43cd82dd0516 0x6e0058009000e) (w 0xc8202cc4d90d15 0x6c04043cf8ae2 0xf3c23c401b8fca 0x122c47e4081822e))))) (q (q (q (q (w 0x1fe60648440879f 0x23e247ec2f912b1 0x6c34449598516 0xd1451587f08037) (w 0x6c40487e90fca 0x1f743ec88009457 0x8c16b82db05ba 0x8c4bd4d79804a)) (q (w 0x17f400c497b804a 0x20240058009000e 0x17f619486591a9e 0xb1c38186f70f6d) (w 0x1d546bc8293018a 0x1d940058009000e 0x2400382f705f2 0xd1414985fd0016))) (q (q (w 0x34f22fecd791012 0x111c3b280c5016e 0x2c00480070bfa 0xca440483450526) (w 0xc9c35c45fd9af2 0x19fc4a489d308aa 0x1bdc387898d16ba 0x190c3d287a31372)) (q (w 0xd1414987d70fa2 0x35e42fe879b0652 0x20240058009000e 0x1156249865e864f) (w 0x6c3f283271455 0x1e543b243278fd2 0x2c0048007088e 0x1ae617c897a8bfb)))) (q (q (q (w 0x111c3b284c51a91 0xa4c0058009000e 0x19ca3e8c7e9068a 0x1bd415b83231a4a) (w 0x2dc36b89691342 0x18e46bc86b90eca 0x1f5e00480070016 0x2ba416383231249)) (q (w 0x1d943a780c5016e 0x35e43eb84470fa2 0x18e43f483450526 0x1f4600480070016) (w 0x11ec32984bb1895 0x2c023ebc6390ce6 0xa4c65e4a2b870a 0x1f443f887e9068a))) (q (q (w 0x1e7c3f2801b1012 0x1c004800b064e 0x1c262628708864f 0x1aa23e8c37d1201) (w 0x24005879b05ba 0x1f943f48327000e 0xccc34e8716864f 0x116407e831a8667)) (q (w 0xb744ac46a9896e 0x110a480c7e50e2f 0xf341cb4c4b88be 0x33fe1978cfe997b) (w 0x2a72692c993155d 0x165c5a14d3d8516 0xb1c0af86809a93 0x172435b415f869a)))))) (q (q (q (q (q (w 0x35e60eb85489a9f 0x25526bdc1d70a85 0xa2c3ed4d7d8b72 0x297a6bfc0b705b6) (w 0x1f8417b8a5f8aa2 0x1ff669787fd1afe 0x7ec0d780c51a81 0x8c01382f70a9e)) (q (w 0x360605b82db0516 0x1fd46c087db0ea9 0x202416d80b70ffa 0x2404400828b0036) (w 0x1f9400480070016 0x1ae622386b88fb7 0x2e9c24587fd8fe2 0x2a6c3f08a5f0032))) (q (q (w 0x20043ed87dd05f2 0x24003800b1202 0x1fc435c87dc8fb7 0x197c3fa848b1b02) (w 0x297c00c858d1a5e 0x2c004800705ee 0x360e24584349b03 0x2dc3ee86b90fe2)) (q (w 0x1d5416c81a30572 0x268437f87bb1b02 0x1f6c3b787711262 0x6c40487e50516) (w 0x1c00589011002 0x12ec4cc47db8012 0x39436482c89b03 0x1f7417c87d68d93)))) (q (q (q (w 0x18e4339847b1b02 0x20243f287f10672 0x1e7c48088010036 0x1c004800b0fb6) (w 0x131458947d7864e 0x1d3c3b28b139526 0x11ec3eb8ae90d72 0x1e7c19c86390ce6)) (q (w 0xc9c48088010fb6 0x24003801b1012 0x195a00dc7e50016 0x98434443278a9e) (w 0x1f6e22f8a8c8faf 0x1f962668381087d 0x70a480c2190641 0x97c2ba41c38dbe))) (q (q (w 0x36161fc852c9b03 0x198a6c3c485086d 0x2dcc2214d89890a 0x113c22483850306) (w 0x1fa25b9c0250046 0x362e1918339128a 0xd6a6c6c1d905a9 0x36461758d8f8306)) (q (w 0x54e0a981550d01 0x364e2f584db0d21 0x365623884110ae5 0x1fa24bdcb7312f5) (w 0x14925b9c339153e 0xa964ed8a9d054a 0x27926cbc63f0f4a 0x8c01389e58a9e))))) (q (q (q (q (w 0x3045714d998036 0x3cc16b801b059e 0xef42eb85729b37 0x367e31c86529b3b) (w 0x366e15287451b35 0xb3c060820d0ff9 0x200416b801b01e6 0x202415287451b2e)) (q (w 0x34c400c47fd9b36 0x1f846cc8a5f0eb2 0x20243fe876505c6 0x200415287751b36) (w 0x2c00480071b2e 0x3ce16b801b01e6 0x1872152c4b30881 0x131422047fd884a))) (q (q (w 0x365e0798d0c9a63 0x1ba26cdc5c50cfd 0x7340d78759070a 0x9c6cb87e103f6) (w 0x8c0058009000e 0x2d1a374c0f30036 0x2d9440489db0f1a 0x18e43cf858d1a5e)) (q (w 0x1d6400c82670ca6 0x9c6cc8a5f03fe 0x8c0058009000e 0x1f862458ba6804f) (w 0x202639e89311535 0x1d540d1848b1241 0x2c6cf879f004e 0x10e25a3c0070012)))) (q (q (q (w 0x368605b8d979012 0x2d1c3f886b90eca 0x1ba440080270eaa 0x9e0058009000e) (w 0xa3433883230bf9 0x18e460886550fd2 0x2d94290879f0afa 0x1c00486fb0032)) (q (w 0x1d9405b899f0016 0x24003800b0d72 0x1dbc3978cf48bfb 0x19bc23d87c08d73) (w 0x14843cf857d0c72 0x6421086b916ca 0x2c6cc8a5f0eb2 0x1ae63f88009000e))) (q (q (w 0x1e7c31c8d8b0ce5 0x1bfc21a847b0916 0x2a6c3b787711342 0x2c35c87550346) (w 0x17f43f88009000e 0x3602013c02701e6 0x34943d245fd84c6 0x3cc374c6470d73)) (q (w 0x10e405b87648df7 0x3cc32387a51326 0x2400380270f36 0x308c27b47c18016) (w 0x6c02b80550686 0x24003800b13b6 0x196c07986470f4a 0x15e683801a80ab))))))) (q (q (q (q (q (q (w 0x1c005879b00aa 0x2dcc02b40558012 0x25ec3fa80550f3e 0x1e943d18a270f82) (w 0x9c3cd80f30c8e 0x1560058009000e 0x3045ad820d0df9 0x112437d87dd01ee)) (q (w 0x1e8c51380550fe2 0x1c013879b0c8e 0x94011800b0012 0x17f40ec402381e6) (w 0x9e6978018804b 0x349a02ac4cb0d01 0x12cc21f4057870a 0x1ba43cd4449870a))) (q (q (w 0x2c004800705da 0x1e01180f30036 0x342004c54d13e1 0x17a46b1400b82d2) (w 0xbac3ee40f38a2a 0x1e00d8023000e 0xb4a00dc5510cb1 0xa3c15c402385d2)) (q (w 0xb543d044cb833a 0xe401b82890516 0xba461144f7800e 0x11040aa80e28bfb) (w 0x92c29740e38186 0xfe42204155836e 0xeb435e46e98886 0x13b235ec9710712)))) (q (q (q (w 0x1c64846fb8976 0x16ec3e787588dfb 0x17942a447c18b6a 0xfbc61747dd8a2a) (w 0xb7414589b08fd3 0x1fd60a281848fe3 0x2e1a400c14106c1 0x1c3e0497b898a)) (q (w 0x267e09e811a8f83 0x2ed24d8c4c50cf9 0xb6469c490b9216 0x52c09f831c94bf) (w 0x2dce4ef843e968f 0x2c8e2588b1d1645 0x2c7432288130f49 0x13c4148845016e))) (q (q (w 0x2462414c05300a2 0x1c4824919800e 0x245e0038916920b 0x252a030c00700c1) (w 0x1c48d494b800e 0x29960038a649237 0x27fa4d3c007134d 0x1c53549ff800e)) (q (w 0x2e1e0038bfc94d7 0x2eea2d5c0070b55 0x1c4ec4bbb800e 0x1f3e00387ce93b3) (w 0xe201dc0070075 0x1c03c4039800e 0xde003803680f3 0x30c203ac00700e9))))) (q (q (q (q (w 0x1c41e4bfd800e 0x1de0038076907b 0x30ca617c0071881 0x1c6054c31800e) (w 0x30ce0038c969817 0x31aa530c00714c1 0x1c5e04c41800e 0x26ae00389aa9783)) (q (w 0x1482003c0071a65 0x2cb42974c6b93b6 0x2174344857d0b6a 0xb32596c1af0a9e) (w 0xa2c5804c918c6a 0x440068764992f 0x290267ac845001e 0x24ec5544a418b6a))) (q (q (w 0x842944d078c82 0x349e14286268043 0x3c00680110f41 0x17c43444d33909a) (w 0xd3c38c86ac8be3 0x14821a7c329065e 0x72c2a147198b2e 0x27fa6c0c54d1a73)) (q (w 0x362e339866f067a 0x2eec4ff833b0ce1 0x4726cccd8b094a 0x52c0304da38272) (w 0x2a4c6554da587ca 0x36a61568a9c9b4f 0x198c2c9832d0d59 0x92468a432d8cbe)))) (q (q (q (w 0xa7c15087a09a2b 0x36b610d85789b57 0x227445e8c831169 0x15862bf85609b5f) (w 0x36c62a882f10ca5 0x35a6d9c2850c3d 0x28e07d80f90146 0x323a06bc98d1395)) (q (w 0x2f640eb49cb86f6 0x36de3a28b189b6b 0x212417b855103f9 0x24404681af0372) (w 0x2a74381892e9b73 0xa3417189909b77 0x36fe4ed87449b7b 0x14c2d785670d11))) (q (q (w 0x119433780510bf6 0x297c4244dc18c56 0x2d8417b82ff109a 0x14dc42e858d0686) (w 0x20c028804f0d12 0x18ac32a8651101a 0x14de54b8dc110da 0x2442be858516ad)) (q (w 0x122c53d4a5f8126 0x2a326e0ca5f16af 0x1a1c3b384b1144e 0x19bc2be860b0a42) (w 0x258c42e8dc110da 0x1944232853710ca 0x14de05388590c56 0x19bc59d857d1a55)))))) (q (q (q (q (q (w 0x18ac4b1885d08ca 0x2b3a59dc53710e2 0x16d454d8767131a 0x21b45ab857d0c46) (w 0x2442a888491676 0x216431586510126 0x2cee29b8871014e 0x37062ff8d371551)) (q (w 0x217428a88610842 0x29c42c858d1a5e 0x21c459d8865172e 0x34dc29048618a6e) (w 0x21646e1c4210bfe 0x14dc4388b97014e 0x2184436866f0afa 0x18ac59d886508ca))) (q (q (w 0x218608c84768a6f 0x2da2547c631151d 0x2cc21c4b3b8916 0x1dbc4d08aae972f) (w 0x14542d7866e9b8b 0xe5c436838510ba 0x216421a84210916 0x1446e28845088e)) (q (w 0x1cbc4d085fb0c56 0x14c23285370ede 0x14e2be852080a3 0x3716232862b0cdd) (w 0x37146e3cb6510d9 0x2132028c05100a6 0x37163a28b1916c2 0x14dc28a854b12cd)))) (q (q (q (w 0x189a4b3c05110ca 0x2445428b3d0ace 0x14443285370126 0x2cf62588b708acf) (w 0x1194049808f0a1e 0x372e2458b209b93 0x21b46e48859151e 0x182c2b788710cde)) (q (w 0x119431585b50baa 0x21942b3896710ba 0x15c422456f80a2 0x2d5c3978859088e) (w 0x1674290886d0ede 0x2442b786230afa 0x14dc4b3885d0126 0x21942b385511092))) (q (q (w 0x219429b8a8500a2 0x121432f405180a2 0x159e2c08a7a8a6f 0x2164269848510a9) (w 0x1c403780730916 0x1c63ed863e80df 0x1ce0288afd10d1 0x10da2b7c5850a45)) (q (w 0x46418f47db949e 0x293e2ce866e92cf 0x32f409982551acd 0x10e429685310886) (w 0xe14546822d086a 0x289c4b885250a42 0x276c4c9872d126e 0x18fc3d287ab0f46))))) (q (q (q (q (w 0x21a440680830faa 0x1c04039405180a2 0x146028885d0a2a 0x1562039c49b0e85) (w 0x7b62a4854103da 0x3c4546885d14ae 0x10e455780b3108a 0x18f4028808f011a)) (q (w 0x3044c687a51326 0x289c21f837b0882 0x143c258863f0f46 0x1c06049808f00e6) (w 0x26343808a570c45 0x12c4048863f0f46 0x1cc049808f0a1e 0x7b4078470190e2))) (q (q (w 0x30442e80b30bca 0x289c2208a8d1026 0x1e943d188291646 0x2a045798b1d0c8a) (w 0x29c028808d0cde 0x23c039850f0962 0x146380863d0126 0x1cc0288bc510d1)) (q (w 0x1c064c68a5680a3 0x2114028857d1515 0x1e923a1c0a7088e 0x190c028857d18d6) (w 0x15ea028c74310d2 0x2e5c0784813843a 0x264c51384410182 0x23c04687a50f46)))) (q (q (q (w 0xb5c17388450c7e 0x12c43a1886900a2 0x1cc049808f0a1e 0x1ce1df847080a3) (w 0xfbe1f783fd0bfd 0x27323a1c4311269 0x2f22414ca27131a 0x133c220493585d2)) (q (w 0xd2c33f40c38186 0x10bc31b49cd8b86 0x2a060c8832094af 0xb6c3ca832306c1) (w 0x23c5b0884d0516 0x19f2542c8450122 0x143c47f84b10b86 0x11ec24a84930d5e))) (q (q (w 0x20c3ea8a9319fe 0x264c4068093011e 0x20a44c687a51372 0x18fc3d18a270186) (w 0x1444368a8510d2 0x323c56c40c3908a 0x2a54546885d0a96 0x28a44ea843f06f6)) (q (w 0x30c43280a70f8e 0x23c57a850f0962 0x1c9a542c6790126 0x217402b8385146a) (w 0x21142a8854b1092 0x19f42da8625089e 0x2bd428784b1150a 0x24404780c310ca)))))))))) (w 0x61c0a70126 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,74054897792156997778620560),(4,8892402627248079167657),(5,85222352937106),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,1121528812863422633),(14,145138219417609),(16,23891640325),(17,100616656699542),(18,71335294362929935181734050),(19,72542707243241762295095399),(20,1614018),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,1121523314097201315),(33,10201727113),(34,1376393),(38,15089778950057228369924),(40,16980385937),(41,2916589),(42,1720444882751307807),(43,180326819504153),(44,17114603679),(48,112161730035856),(54,14942214005766452543494),(55,1148540510257782877),(56,8121016414),(57,8670969634721743126723),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,591806371361654903372502155423),(77,9372026945722521182249),(80,15237235799160585879571),(81,65288783480752204265234568),(83,15101264017),(85,66526627954708),(86,1099006967375159443),(87,8892393620596768391344),(94,10470203538),(95,10470228117),(97,123705259860095),(101,10256632915856673923090),(104,86871620378770),(105,100065759912082),(106,100066162573463),(107,1860056472676450383),(113,12618833985101403201556),(118,12654745688531666354198),(121,1062978720179380399),(145,139653010489403),(148,68726724984868),(151,1585329197751713821),(155,126940605530679197676290068),(169,210015244001311),(170,108209781791902498289950756),(175,115463853326510728799469599),(185,1297054836638056472),(186,1039908020416364322709259640882),(194,1008894837821505688),(207,123159329751243),(212,11275640994),(213,11544076450),(214,11544101029),(217,17115392637100354808231985657279463428),(222,255039224581488759049312927748),(223,68312389428000567644946627),(224,10846928735012546469922),(225,14647174186978827886626),(235,819750800968704162),(236,1035923583082487970),(241,3137595),(243,8389533746),(246,74962256325246109491970233),(262,188025011970070),(274,68727060529188),(276,8523751503),(281,1400997),(293,10920972421984172711972),(294,1342104577746755623),(296,66524480421913),(310,13577366650333440614441),(311,1369121227842879528),(312,1369155862660497452),(313,1369155862660481064),(323,1080961229026328744),(337,1121530462130741401),(338,188022998654998),(357,3468258132625054908441),(385,8855491120847215517792),(402,1585335794821480525),(403,9187577554024525136041),(406,7870515798429806254981881165643780),(409,307032101584110996091390001156),(423,20770729053268071102236785078226255876),(424,279808000370303285935342747654),(435,229253141020739),(440,70730351792736862132076698),(442,15436726471),(443,1663173),(444,1671365),(455,13826056386),(456,15436669122),(457,131956429430990),(469,193132549993065121168972972038),(483,1144046258022768699),(487,68727597834337),(502,25233924137),(503,1657386792527847503),(504,210015244394575),(523,180326417162248),(526,1085498367919390893),(532,123159329751244),(533,131955422773452),(534,130307161989326),(537,14094897809208430526543),(548,188023401357403),(550,51681006379033),(554,208915598770253),(559,3088727),(562,16711917713),(576,12765583799854018551837),(609,188023401308239),(613,169328549060628),(623,139653010940122),(625,1144037465621381295),(635,106663500726323),(655,138554573168874),(667,208915598770267),(688,1630365194897940554),(691,68727060914268),(693,76473376692741807541674138),(695,195721459228708),(705,1657386792662163533),(717,2515296122368746694291070814126084),(725,71939757254701411453976720),(726,8634085102639039438944),(734,8633923006042031358106),(760,17114652847),(766,127006143865001),(788,3538994),(839,140203907596463),(841,14351864145614343290884),(842,884756),(843,14499438098204019703812),(844,1080967826297438376),(845,14647012050793696116740),(846,14794631044877875544068),(847,229256563884124),(848,102816619479190),(849,1661881595122647120),(850,25233924151),(851,3547433),(852,856711333598889031927948083291),(854,14315015698961427202052),(855,14499483139698522718212),(856,14610163604140780027908),(857,753723),(858,227054117765187),(859,14351918195407746891782),(860,3088409),(861,14610172612439680614406),(862,8702040188410027849727832706613315),(863,3473458),(864,3448882),(865,3186967),(866,162731479343121),(867,1582161660512826952449269436645382),(868,138665908974827849842021269512),(870,3514649),(871,3547417),(872,3186971),(873,3219739),(874,231455587180585),(875,3506226),(876,1135026961388634207),(879,3252519),(881,3449129),(882,3481897),(884,22951878678),(885,3186987),(886,3219755),(891,3416373),(892,3449141),(893,1585336894333091920),(894,1139544861915750544),(895,3547445),(896,227065191194718),(898,132503769030816),(899,13245041498890372005926),(900,1400689309207945241),(901,3547447),(902,3383611),(903,3416379),(905,3547451),(906,14315231881091403317276),(907,991287),(908,23891779661),(909,563016481123041336),(910,106663500726277),(911,3383643),(912,3514711),(913,3514715),(914,3416411),(917,3449161),(918,3481929),(919,3514697),(920,3187019),(921,3219787),(922,25502392365),(924,1896067126343770137),(925,3449173),(927,2793522),(929,999920078253678739),(931,28253601814),(933,106663500726289),(935,981891382267494490),(936,873800593164091450),(938,873790697559441448),(940,1035934577795940454),(944,279807093454717276362448961568),(945,3514721),(946,873787398353469464),(948,66527701696553),(949,3449189),(950,6174670918),(953,69825901371484),(955,197370860912702),(956,69825901346895),(957,3383659),(958,3416427),(960,3481963),(961,1121530463808970935),(962,3187055),(963,1053948976305422442),(964,2271904730338006148787891343589382),(968,572019282465882209),(969,1396149973036711961),(970,32989107339289),(971,7382818866),(972,1144020968852832382),(973,1116999371088609400),(974,1008912980031717472),(975,1135013769598091388),(976,873798394140835894),(979,572023679236948024),(980,195721458720809),(983,1071985919098699949),(984,71032730817084561135534275),(986,1711436585126076507),(987,1387177408666730537),(991,8302007711304393064584),(992,68311466874590560183525487),(993,76171182144862937689981130),(998,3137851),(999,8781690634857503539346),(1000,1582203750474310256350054534135812),(1001,923340188796805266),(1003,17114194091),(1004,9187491959788853690504),(1005,8120926228),(1006,1148547113099509926),(1008,8389533793),(1010,22952271951),(1012,118478235568433871456436230),(1014,572008833682432050),(1016,66524480462884),(1018,1008927823371681944),(1020,188022797033503),(1022,8892402629997261234383),(1024,103365905457301),(1026,4612172440176251256852),(1028,2793513),(1029,208915598368813),(1031,2686993),(1032,62129319977052),(1033,589330491430581521023703023778),(1034,67707889552622769098694749),(1036,8781713157805590323373),(1038,72544330885527005354639528),(1040,981884784526180375),(1041,118479416146543790858043398),(1042,7600896321918478827667),(1044,27717001295),(1046,8634112177563251892320),(1048,1071984270166769859),(1050,38486598369305),(1052,122605748281490),(1054,9371954918369550155922),(1056,108208232837426736717086790),(1066,981897980142665818),(1072,8117553796212875288723),(1085,1585320401322893343),(1147,4612194984565418999900),(1148,8120631346),(1149,3121509),(1150,136905574064281),(1151,14462598659850004201478),(1152,1058448728716075162),(1153,1720444884026351671),(1154,1139541013624488080),(1155,27716862055),(1156,3375225),(1157,66528037658727),(1158,3383607),(1159,1541626551262151142884897198227460),(1160,1062978719374139562),(1161,1612350796187099174),(1162,1582216129875072045039775274549252),(1163,71939757254702510428618896),(1164,9335119983614021296272),(1165,1139532216457855120),(1166,24092852294),(1167,409620),(1168,753700),(1169,1099007517198532786),(1170,1400652473219563540),(1171,2809948),(1172,8120926233),(1173,1544788004811014176),(1174,93695551328666912121307177),(1175,11437260579666835947545),(1176,3481957),(1177,884786),(1178,127005875388585),(1179,3481959),(1180,8892389116999288766630),(1181,3088741),(1182,140203907596495),(1183,846779546028318874),(1184,139104597156043),(1185,1139531664621789354),(1186,1387141674538827812),(1187,8744747603266966757530),(1188,1720444882952609847),(1189,1067464723593920656),(1190,14831902814),(1191,1630371791967707210),(1192,1085496718316355754),(1193,1085495069048692899),(1194,1630365194897940522),(1195,1071985917487964323),(1196,8120631351),(1197,3383655),(1198,2941237),(1199,1387177408666730532),(1200,22012354565),(1201,1121530463808970968),(1202,544968544220545065),(1203,8080520683831013228691),(1204,3383346),(1205,32988704612377),(1206,572015983461122098),(1207,69825901224006),(1208,196835533447247),(1209,136905573990583),(1210,139104060407987),(1211,27649843256),(1212,24093073464),(1213,207266465562715),(1214,136905574121655),(1215,139104932921527),(1216,3416100),(1217,8120631301),(1218,196819964190799),(1219,4464621033075992297528),(1220,1697919189308276784),(1221,8121073767),(1222,3383679),(1223,3137913),(1224,486421748863352873),(1225,3416405),(1226,2793801),(1227,180327491100769),(1228,51683220971545),(1229,30789681315860),(1230,2924885),(1231,851282594758877330),(1232,3514709),(1233,8120623109),(1234,25703686200),(1235,139101912670352),(1236,27918278712),(1237,7600842271575050961040),(1238,9187564043772244574344),(1239,8670969634171383210138),(1240,210015244632155),(1241,495452587550982185),(1242,2785285),(1243,11400340061674174447624),(1244,3416445),(1245,3121529),(1246,563016480049299512),(1247,17114734823),(1248,136905574195369),(1249,136905574113449),(1250,1724940787072729136),(1251,102816686727318),(1252,132503500562592),(1253,1085496718383702087),(1254,1720444884227645487),(1255,139100771770522),(1256,71939757146614470708412578),(1257,210015244378174),(1258,3449209),(1259,210015244181535),(1260,1139544862318100641),(1261,3416421),(1262,572023680512278584),(1263,23019331640),(1264,14094897809208430420000),(1265,2891897),(1266,9187518980837935972488),(1267,194072326029406),(1268,3137657),(1269,140203236507855),(1270,210015244525630),(1271,103366643867802),(1272,8781695141208057634985),(1273,1612358493171146790),(1274,24025817126),(1275,1612358493171146822),(1276,3383355),(1277,3121493),(1278,1715904447135498260),(1279,1139543212781961360),(1280,2916357),(1281,12986944728738600034325),(1282,3137893),(1283,1720444883556876367),(1284,986391134678106259),(1285,208915598811228),(1286,2891868),(1287,8781713157803040268458),(1288,2785501),(1289,1558298803558899738),(1290,2941257),(1291,11585118262331840020506),(1292,8486326531056171548839),(1293,208915598811196),(1294,24025874535),(1295,71334925383002021839847620),(1296,193137688850243785514731831302),(1297,2941285),(1298,1535789601850638428),(1299,3383639),(1300,3449175),(1301,6912983090),(1302,230905831325788),(1303,196271215050849),(1304,140203907703006),(1305,210564866080828),(1307,1860056472475123774),(1308,16644186204),(1309,3088725),(1310,128651249950725),(1311,1720444883153936439),(1312,1040455772024987687),(1313,8302007703607811686536),(1314,3473529),(1315,3448953),(1316,69827109306430),(1317,3407993),(1318,196271215042620),(1319,1139544862318485724),(1320,991252),(1321,2924665),(1322,132503769120937),(1323,1099002568590778546),(1324,3121202),(1325,1085495067438309552),(1326,103365905473687),(1327,1148550405862432877),(1328,1139544861982810256),(1329,139104597278877),(1330,1139544862318354576),(1331,210022760964193),(1332,8892375605649106927791),(1333,8744810656961022754960),(1334,100617260703910),(1335,100617260621977),(1336,70126220762173494508462216),(1337,101166882226237),(1338,139104932921560),(1339,884828),(1340,68727597793340),(1341,8389492828),(1342,8389484636),(1343,1387141673934725145),(1344,842270998061670554),(1345,414361955399401497),(1347,25233924121),(1348,208915598762076),(1349,884761),(1350,22952075358),(1352,991340),(1353,22817767449),(1354,25234964625),(1355,1540241),(1356,1535796199658586172),(1357,2916393),(1358,3416114),(1359,3416123),(1360,3088443),(1361,991291),(1362,3088434),(1363,16980574353),(1364,23891681387),(1365,9335138000214507094204),(1366,188021186420761),(1367,2785305),(1368,25300942951),(1369,896368328881499156793367478314),(1370,1507473),(1371,1396146674501730326),(1372,9150512897751291920504),(1373,208915598762044),(1374,23891632205),(1375,1612345296145539113),(1376,25234448505),(1377,22012256264),(1378,1612358492768493606),(1379,1139547604654219327),(1380,1657393389933174832),(1381,1657386792662171745),(1382,1607853793696514108),(1383,210015244632161),(1384,93700938331928118214189106),(1385,1720444884228071521),(1386,28253716516),(1387,11437233557518980341782),(1389,1612358492768493638),(1390,196821105074279),(1391,27649736740),(1392,7248166953),(1393,22953320470),(1394,70730351788226115544768659),(1395,409636),(1396,1139544861244612796),(1397,8781690634857772146851),(1398,24026931303),(1399,8121057316),(1400,3481969),(1402,1810577),(1403,28253585428),(1404,139104597278829),(1405,188180185373013794954013704196),(1406,991268),(1407,1220644),(1408,6308806706),(1409,1121528264248836281),(1410,17114579055),(1411,17113669727),(1412,9335137999112042094736),(1413,32989107339305),(1414,8080624266071344644251),(1415,1720444884228071518),(1416,1004406083547381919),(1417,572007736318287897),(1418,1585320401323122768),(1419,66526762172438),(1420,188022797033497),(1421,1387139474911469593),(1422,1187897),(1423,6308986950),(1424,6912983132),(1426,67707852614097526162882696),(1427,3416156),(1428,3088476),(1429,14832050232),(1430,77078208546462533378433169),(1431,3449191),(1432,3137895),(1433,1585329197751713884),(1434,1387139474911428633),(1435,230905965559902),(1436,1720444884228038753),(1437,1711436585461702753),(1438,14966177895),(1439,69827109437534),(1440,60480388128838),(1441,23891640361),(1442,2089071),(1443,121508585619613),(1444,1612350796187099206),(1445,3121505),(1446,563016481123303480),(1447,209465488818270),(1448,3137905),(1449,1085498367650930864),(1450,563016481458847800),(1451,8389492833),(1452,71939794188730202527850650),(1453,22952468574),(1454,208915598639163),(1455,136901480022176),(1456,16711606417),(1457,188029844250718),(1458,23891779697),(1459,195720653922345),(1460,1711436585461702748),(1461,572023680311025758),(1462,193132549993065123368197554182),(1463,60480052510790),(1464,7382818910),(1465,66526762287160),(1466,421967250374600801396880600083942023938052),(1467,991324),(1468,2793783),(1469,69826371108934),(1470,69826572509278),(1471,572019282264465502),(1472,8781695141208057520291),(1473,8892375605644878651501),(1474,9335137948530346156135),(1475,1085497818096042128),(1476,56629546762262),(1477,140203907670238),(1478,103366643605651),(1479,1062978719843696751),(1480,128656686538949),(1481,837767947586076827),(1482,7382818875),(1484,1657393389933281360),(1485,1891580569482674205),(1486,1085494513521107053),(1487,7584178268),(1488,1099002567986733239),(1489,139104597278907),(1490,4612194985665668808784),(1491,8389533788),(1492,12483739699),(1493,753705),(1494,17114734767),(1495,753714),(1496,134155586912307),(1497,127005875265686),(1498,196820165550183),(1499,13577366650333441122384),(1500,13577366650333239763041),(1501,1139534415615328400),(1502,131957099831405),(1503,66527366463510),(1504,76473561101653343815221392),(1505,131957302050973),(1506,139104932954332),(1507,11585127268431583174682),(1508,1040432681274720425),(1509,4612194985665668710460),(1510,4612194985665668546608),(1511,8302034752695648379030),(1512,123156108107928),(1513,1058449279075893411),(1514,8120582185),(1515,1720444883825385566),(1516,103366643736739),(1517,23891779691),(1518,1269909),(1519,139104060137651),(1520,123707676033181),(1521,122607895969951),(1522,72846488539943021856555169),(1523,1711436585461702716),(1524,11363613217159536590877),(1525,1071985919434211494),(1526,1720444883153936415),(1527,1720444883153903647),(1528,11437481256048577101871),(1529,208915598680093),(1530,17114710111),(1531,17114603739),(1532,1067481766225600674),(1533,1058449279075893421),(1534,72846562340430664325890192),(1535,8892344075504718553248),(1536,1004406083547447455),(1537,846779546229547167),(1538,103366442328219),(1539,1860056472676556894),(1540,1697926886091219038),(1541,1139544861915709584),(1542,1062978720179642575),(1543,13577312605488510902349),(1544,139104932954299),(1545,1085497268139319472),(1546,1085495068512084144),(1547,846777896827855001),(1548,1139544862318485692),(1549,1117016417545978064),(1550,210015244476478),(1551,1139544861244612795),(1552,8670969634721743126735),(1553,1040434330609311913),(1554,1004404981955256466),(1555,115461271264294843655635003),(1556,1144042956669296749),(1557,1603421121025130621),(1558,8634085152667758051421),(1559,71939757254701411453919376),(1560,596759038692807993911825105040),(1561,7600842276523591581840),(1562,1607854893543809118),(1563,8781690634857772081315),(1564,8818561578617231671459),(1565,1008928922883293336),(1566,1053942376752324662),(1567,1540282754305286169),(1568,1139544861915701392),(1569,9150593986731625611357),(1570,11437260581316170539046),(1571,139653010899039),(1572,100066833408057),(1573,25300615190),(1574,8120655928),(1575,991282),(1576,27984879671),(1577,1121530463204597913),(1578,2891826),(1579,34897589212001704645165698500718249831840373325828),(1580,3137586),(1581,139650460008569),(1582,22817808461),(1583,186923487027225),(1584,423388948615020570),(1585,3448924),(1586,188022796804115),(1587,6510305330),(1588,409625),(1590,193520556818449),(1591,3121244),(1592,123875410563966681466545386598760192196612),(1593,101167352135703),(1594,1121530462130856089),(1595,1121530463808970936),(1596,21103076649220553042591711637287256068),(1597,16040648898),(1598,11437553315291949621270),(1599,1008927827197264061),(1600,1697910392141611088),(1601,13208440772759499759657),(1602,4665206772184756009858194104090628),(1603,22817808475),(1604,118478235523397875182731270),(1605,14499577742229806120964),(1606,14093884491596361588791),(1607,1085496718383702214),(1608,116010826260646),(1609,180325276000281),(1610,8389533755),(1611,6308806711),(1612,122608164405407),(1613,1053969321632612458),(1614,285878490688016073626736040033316445072090396727754756),(1615,69826371108923),(1616,3088699),(1617,22817767453),(1618,22817808413),(1619,1071986469458256035),(1620,139104597270685),(1621,136901613240344),(1622,1071986469458731178),(1623,2785299),(1624,2924594),(1625,2809906),(1626,2531387),(1627,999920078253867035),(1628,483348),(1629,414364154825424916),(1631,837765199746654375),(1632,8120655897),(1633,8389402683),(1634,68727597662267),(1635,9150620958301275152491),(1636,22817767443),(1637,115464517409327620523630617),(1638,8523669583),(1639,66524480495657),(1640,2940978),(1641,1927017100693637863179502787624964),(1642,614080526323379183558149144696),(1643,510089935508051612032952303656),(1644,1967624011977269892968942149877764),(1645,990912328639266975),(1646,1099002568590680211),(1647,1099007515789025443),(1648,93696436758871651297673241),(1649,69826572542046),(1650,552187756521978178479307587730),(1651,1540332239912845406),(1652,208915598811195),(1653,23018995782),(1654,3448940),(1655,911215751445781187544700256296),(1656,3137644),(1657,22952001603),(1658,927837191354384408),(1659,3121467),(1660,25703719025),(1661,194072191795292),(1662,4612172460519766851664),(1663,208915598811181),(1664,1711436585461309485),(1665,1039986903416344969216453115908),(1666,195720653676585),(1667,66528037658680),(1668,409641),(1669,483369),(1670,8120631337),(1671,991273),(1672,1720444884228071486),(1673,2801671),(1674,1720444884227596335),(1675,1720444884227678255),(1676,202317723713553),(1677,14094366441079263076446),(1678,3448868),(1679,1663175),(1680,62129588027433),(1681,231454781825065),(1682,3416089),(1683,1085497268139327657),(1684,72543851211630997027774617),(1685,7382859879),(1686,16645005437),(1687,69827377897575),(1688,188025011920918),(1689,927841590474686518),(1690,8265069193209423577184),(1691,3023205),(1692,8781695141208057569449),(1693,102816283992218),(1694,3416119),(1695,3121260),(1696,2066283061725316169748),(1697,2089263990565602016948735816286212),(1698,138554371817629),(1699,23891640365),(1700,195721458982953),(1701,22818037837),(1702,8855310942778535420013),(1703,963155738054457713162245505030),(1704,136904768422067),(1705,581901641568073349944506171554),(1706,7248552027),(1707,230905831325756),(1708,17114685671),(1709,9335137999664885547210),(1710,6174425113),(1711,3416243),(1712,8121057321),(1713,8781713157805590405295),(1714,115463853326510728799469615),(1716,828762948495548566),(1717,208915598770235),(1718,1071952929991499942),(1719,22817513501),(1720,1080995314088116392),(1721,7584178226),(1722,62129588101175),(1723,139100771729578),(1724,589329282504743889796995547298),(1725,589329584920792334980951113890),(1726,1630372891680661546),(1727,3691323417),(1728,8892402627248079102121),(1729,22818037857),(1730,1612349146651156559),(1731,186925366075412),(1732,208915598630972),(1733,9335151512112028147856),(1734,69519986937908557700677782),(1735,1013413282600845465),(1736,1013413282533736601),(1737,140203504918735),(1738,584378731273521082861757259978),(1739,335892),(1740,9335151512112363692176),(1741,1720444883825385534),(1742,8892393622247847977167),(1743,139104932921528),(1744,335897),(1745,981873240057274514),(1746,1067474620406661264),(1747,1531360774919520310),(1748,27984699413),(1749,873801144262352950),(1750,8707921672961711890595),(1751,886441843551791801869598670889),(1752,1121530463808577705),(1753,1085498367919587497),(1754,6936818044912346136743),(1755,228704727261209),(1756,9187563995939058671655),(1757,279253966913945625),(1758,486421749064605721),(1759,2924887),(1760,508967238281027664),(1761,62129789829217),(1762,1873634343915339801),(1763,195729982365809),(1765,68726389743710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144436806f1525 0x264c0618871108a 0x143c23d8a92946b 0x2114049808f146a) (w 0x371251ac7a51326 0x143c258806f164e 0x21b4049808f08ca 0x30c438884500a2)) (q (w 0x143a061ca35152a 0x24c047847b00de 0x28e2037c05110da 0x1bc06180a7088e) (w 0xb3c50c82d280df 0x1bc26788709433 0x28e61798656946b 0x21b2542c4950cc5))) (q (q (w 0x21b2547c0510b2e 0x1ee439d80511a96 0x21b42498a8f0cbe 0x1a7c3a24a8f80a2) (w 0xc8c16b871a8d3f 0x21741b08363173a 0x23c60d84b1151a 0x1e8c51380930122)) (q (w 0x29c22388690c7e 0x2b66028886d0186 0x275c4e68cff1229 0x20c3ea82eb109a) (w 0x8ac2944af3901a 0x23fc35785950cc2 0x20c3ea89d7139a 0x1e944dc89db101a)))) (q (q (q (w 0x18fc3d18829131a 0x1a0426788fe8b2b 0x1abc4068c791a2e 0x1102591c7d50106) (w 0x28d45cbc68102ba 0x18fc3d18a27131a 0x111c434806f10e2 0x2f251ac0c3014e)) (q (w 0x30406580f1012a 0x364047808d009e 0x212417281e4809f 0xe141ca885d1846) (w 0x181c129804f0886 0x1adc2e18d150cfe 0x1ab43618b2310a2 0x2bcc2ca884d19fe))) (q (q (w 0x11ec24a8ad910ca 0x203404187d5086a 0x2bc43d289b9151e 0x289c4c687ab0dca) (w 0x21b431f87a31052 0x29c223886900a2 0x28d403788710186 0x21a431f87a51326)) (q (w 0x13e06180a7088e 0x14640680831441 0x2192037c4c51519 0x1f1a04ac5bb170a) (w 0x152c5c140a78e8e 0x10fa061c58d10ca 0x32e25d848b0d3e 0x21b4311857d16ad))))) (q (q (q (q (w 0x16d42dd809510ca 0x13c42c80930122 0x2cd44ae852e8127 0x211414581a31b72) (w 0xbdc17c884d1092 0x219455a82d705da 0x14ba04ac0931a5e 0x21346dc828b0e0e)) (q (w 0x23c1b182d705da 0x21b456380930122 0x2be46e141e5812a 0x21b431c809308ca) (w 0x21940278859012a 0x2434568409383ca 0x21141458b350dea 0xb5c17682f9109a))) (q (q (w 0xf1c42840958346 0x23c04a83650672 0x212456386790122 0x18e4049885d1386) (w 0x152c04a8652811f 0x2b1c4e18849011e 0x23e049885d0c72 0x21ec12b87390755)) (q (w 0x2b3c21b84ef0866 0x26343b184bb13da 0x1ee43d987bd0e76 0x21b4061848b0cbe) (w 0x20c049885d011e 0x20e0278859101a 0x1e4a047cb310d05 0x20c54a40938516)))) (q (q (q (w 0x14204acaa50107 0xb0c0ae8257051a 0x27b433e8829012a 0x13c42c84bb0882) (w 0x20c3d18a27131a 0x19fc129852e80a3 0x110a04ac5cf0107 0x15fc6e040c39966)) (q (w 0xdbc1c741e58842 0x1bd44868c44872b 0x11960628ab68757 0x21322cac6b90c7d) (w 0x7d2341cb6105b6 0x2440468653165a 0x18e4029866e811b 0x24657a859510d2))) (q (q (w 0xc8c54b469f9b8e 0x21b452f85208d73 0x1a7c432805110e2 0x175434440918122) (w 0x212417b808c8bab 0x2ea44a289910332 0x1bfc19c8b6110a2 0xc8c2be80910ee2)) (q (w 0x18e433786730d06 0x21a4028887115ea 0x24449887ab0c7e 0x163452f8864811b) (w 0x242028c05110e2 0x1440278859145e 0xa92027c08d10da 0x2f2046c63f08be)))))) (q (q (q (q (q (w 0x71416640918026 0x14435c866088bf 0x2c7443689a91372 0x15d2028c869154e) (w 0xbe455a46838436 0x13e028804f108a 0x75a028c36f13a1 0x13ac54641938326)) (q (w 0x12fc503469f872e 0x2dc16d82b68d73 0x1c1e19488048d87 0x2cd239cc5bf19b1) (w 0xb323a3c03f136e 0x12e421f47938532 0x201610688f48fab 0x2372406c00f1865))) (q (q (w 0x22a2422c897039a 0x1f3a424c8ab0c72 0x13c0068011001e 0x2e054800a909b) (w 0x3c00680110eb1 0x145464d4851809e 0x217612f8cbe90b3 0x35a2432c2990631)) (q (w 0x14746d6486985d2 0x21c628c8c3690db 0x1fa24a2c0331911 0x177c6c047e98116) (w 0x26a63f98c8492bb 0xb2a4dbc08716d9 0xc40d942cb85b6 0x274633c81228367)))) (q (q (q (w 0x26a51ac0331a85 0xcc41a7409b8cf2 0x129c02e84aa869f 0x12ae2c48d46894f) (w 0xf1a165c28b0595 0x76c04d43c78cf2 0x2036027880c8137 0x2dc446f4a5f84c6)) (q (w 0x1e7a547c4b10c72 0x13c0078011001a 0x1a2c2da8a8e952b 0x24944974a8f8d12) (w 0x24be0c18510924b 0x1a2a54bc2f906b9 0x2a32553c5b7167a 0x2ad61c2842119d6))) (q (q (w 0x1a1a563c5ed0d11 0x1c2c5ba45eb8bd6 0x2c04314838b0712 0xc840c881d895a3) (w 0x16aa579c2f115b3 0x13c317862b0432 0x2be60e482cc95eb 0x12ba58eccd11691)) (q (w 0x11e4238813f07c2 0x121445f4b2386ee 0x344d54b2d8916 0x2a408d4b31809e) (w 0x2d262c688b6967b 0x46a5b0c05b095d 0x2db623c8471027e 0x197a5bac1a31115))))) (q (q (q (q (w 0xf5c1e14b8394b2 0x2e7617682cc970b 0x115c12b83f70f11 0x263438f86810cfa) (w 0x30ce2e28b409847 0x35b40d64c37870a 0xe844a74c6b831a 0x32165a78a88929f)) (q (w 0x322654e87c50d09 0x16d46424c9b868a 0x32ce0ea8542990b 0xb3a65ec1c914d9) (w 0xbb465fc62f02da 0x33ae324850899b3 0x206317862d0101 0x143a6a1c4150bfd))) (q (q (w 0xa4c0764d6782c6 0xffc0cf40ed868a 0x10542be8cfc833f 0x1dca67ec6250c3e) (w 0x105430e4d698916 0x269c33a4d6d8afa 0x187414184271776 0x2eea6c0c04f0c3e)) (q (w 0x36b60278669083a 0xd826dcc28306c9 0x143a6e0c68b09f2 0x5a459e4dc58272) (w 0x371e2a78542967b 0x18424e810b08e5 0x87a6e4c04f076e 0xf026e6c0170776)))) (q (q (q (w 0x6a6e7c40706de 0x1f2459c401b85ee 0x443a84b39926e 0x3746027800f001a) (w 0x8720b7c0d302dd 0x374e2bc857304c2 0x23e2dd808f13e5 0x89c09886b70e29)) (q (w 0xad415c83fb02ba 0xb14164815503be 0x1a9c37f852f0a62 0x1d9c3b8895b121a) (w 0xb640dc81a30a4a 0x13c0088cd682ab 0x13c4828574844f 0x335e2458a888e2b))) (q (q (w 0x1a040a98257136d 0x2fcc27789290866 0x26e425d848b159e 0x1d8c3d1898d0f4a) (w 0x23326eac63f0f5a 0xb526ebc8a10372 0x2ae26ecc68914be 0x2ae602784db09ba)) (q (w 0x3356027801119a9 0x151a6edc23f0355 0x34008800f0076 0x1826eec04f101a) (w 0xc6418d82130222 0x24626efc04f0c5e 0x13c4824919809e 0x245e0278916920b))))))) (q (q (q (q (q (q (w 0x10a030c04f00c1 0x13c4a54043809e 0x246e027891a9297 0x269a532c04f14c9) (w 0x13c4ff49a7809e 0x29ae0278a6a93ff 0x2e1a584c04f1611 0x13c2d54b87809e)) (q (w 0x2eee0278bba8b57 0x32008c04f0021 0x13c007400d809e 0x2ff60278bfc801f) (w 0x30c2617c04f185d 0x13c6054c31809e 0x29860278a609817 0x2f02620c04f1881))) (q (q (w 0x13c4d54bc1809e 0x1e02780069357 0x362a37ec04f0df9 0x13c6cc4d8b809e) (w 0x13e0278da49b33 0x3696469847d118d 0x378633f89d30f11 0x24526f1c4c516e1)) (q (w 0xcec0304de58746 0xcd40304de7867a 0x32841854de9866e 0x85c0074ca18c82) (w 0x37ae2438914842f 0x1df436083050ac5 0x1512182c7c70f8a 0x2c5263dc54318f6)))) (q (q (q (w 0xe26f6c47d141a 0x2fea648cc91038a 0x1ebc42e4bfb8676 0xedc0304def8af6) (w 0x11cc23881111be3 0x37d60e682d09be7 0x2eb434485e11661 0x312e625863e9bef)) (q (w 0x349a6fcc5c516e1 0xbac4e34d278a9a 0x353e2e58d4e9bf7 0x15dc2b981950439) (w 0x9fc0a28060832b 0x37f617b835d06be 0xa7c143859d043d 0x4fc5a3831b04b2))) (q (q (w 0x37fe1f2823d00c2 0x58c150849b0239 0x8dc18e831917a2 0xd740a282f900c2) (w 0x8de1f28dff06c2 0xcca6ffc25b050d 0x122c2468489034a 0x12264cc8b350596)) (q (w 0x37224f3c9e709e1 0x11407c4dc989aa 0x380e200838e9c03 0x374a702c9b90f69) (w 0x179c5984e07877e 0x443cc4e098bd2 0x269c33a4e0b801a 0x383e1748df49c1b))))) (q (q (q (q (w 0x15ca708ca5f0a89 0x33c1694e13877e 0x385e1948be69c2b 0x41270cc2eb05a5) (w 0xa6c03a4e1b8da2 0x35ac67b830c9c3b 0x8d410f4e1f8652 0x5ac14c83211802)) (q (w 0x146428b87a09c43 0x31c607f8c709c47 0x2cc2095c12b136d 0x612712c5d70bb2) (w 0x45c1ae836105d6 0xcfc250849b139e 0x9e41b14e279236 0x382e0078e0a9c53))) (q (q (w 0xc82039c42f00e5 0x25e42974e2b8542 0x17402f834292f3 0xe5c39786d69c5b) (w 0x12144604e2f870a 0x5a41904e3191be 0x1841db8bfc9c67 0xb741688d329c6b)) (q (w 0x21643ac4e3785ae 0x1f063e085bb0b72 0x239a71cc48b0acd 0x38ee47688f519c6) (w 0x19da71ec63b0c6d 0x16e43c84e3f8672 0x22546b088ea8f23 0x390e25d88d29c83)))) (q (q (q (w 0x234a722c48b16ed 0x235a71cc8e51c72 0x263c5694e479b06 0x38e44754e498c7e) (w 0x28165028ad29c73 0x2354725c57f0f21 0x393647688f511ce 0x2ed2727c38511b5)) (q (w 0x239c46a88df1672 0x146431b4e5191ea 0x23bc25d88d09ca7 0x395e25d88cc9cab) (w 0x12ec46a4e599a5e 0xa2c0aa4e5b91ea 0x21ac46f88991156 0x393c61941559076))) (q (q (w 0x2ef447788db11c6 0x30ac69b8bb89cbb 0x2ee646b88e911c2 0x39745dc8cf11a35) (w 0x39444764d1b977a 0x394631f88dc9a6f 0x23cc47a8e4511ad 0x331e66388e49c8b)) (q (w 0x23d431f893b1855 0x2f6c4784e5f91e6 0x68c4494e6191ca 0x1dac731c52517b6) (w 0x399e3e386809ccb 0x2f26ebcdd7111d 0x50607b80f90282 0x285a734caa911cd)))))) (q (q (q (q (q (w 0x2ef42904a17851a 0x39a673488ec9cd7 0x39b64ed8e6b9cd6 0x46a4fac9f511c1) (w 0x34bc45b413b8276 0x1a0432088f29cdf 0x1d9c498898d0f56 0x1d9c4ad89129ce3)) (q (w 0x23bc4568c2b0372 0x226c47a88e111d2 0x239c2bf88ec9ce7 0x1dac7354e75977a) (w 0x39de3408e6b8f8e 0x188a73cc215032d 0xf6c1bc4e7b87b6 0xde400a87d29cfb))) (q (q (w 0x30ac47a47d38052 0x3a0669788ea9cff 0x2d5e6148b5711ad 0x2ef43304e8391ea) (w 0x39de73b8e829d0b 0x3a1e217843100ed 0x1e9271cce3911e1 0x39b671c863f1cda)) (q (w 0x23ba052c0a50275 0x294c474813b9552 0x1f4c23b4a5391e6 0x3a2e3f088d69d13) (w 0x1e2746c8f511de 0x19ba747c42f0862 0x19047304e918c5a 0x39fc34087c713aa)))) (q (q (q (w 0x256c5da4e619ce2 0x23bc73f88e10ece 0x24ec5ed4e7191d2 0x153c6bc493b8c7e) (w 0x39fe1ed84289af3 0x3a4e47385c511bd 0x22e444585851ac1 0x3a5609188b51176)) (q (w 0x22da74bc0a901a1 0x34ac4704e998e0e 0x3a7647a8c291d37 0x30da74fc2dd1159) (w 0x23c446e8ea18b0a 0x2ee44774ea391ca 0x1fc2724bb991ea 0x3a9e2e286849d4b))) (q (q (w 0x23ba754cb1910ed 0x225a70bc8e91c2e 0x3aae45c88f30136 0x222a756c5f51099) (w 0x23d26d7c8b31b5e 0x387a70bc8bd1c2e 0x10c44304e1f851a 0x23c474088dc90c3)) (q (w 0x10740304e8191e6 0x10c4610800c9d5f 0x1f1c5978a1c9843 0x3ace5bb88f09d63) (w 0x23b21f0c3e106f1 0x3ad647388df176a 0x94275bc0c510ed 0xa3439f4eb9851a))))) (q (q (q (q (w 0x3af624e80609d77 0x221275fc1231179 0x6a2049c8ab0126 0x2d9447a4ec1853e) (w 0x3b1610985789d87 0x238a763c4d10825 0x2362764c8db0b8a 0x3b2676485bb0b72)) (q (w 0x188a08dc00d0235 0x3b362f18ecb84fa 0x22d2767cc3d0a41 0x3b3e767834517b6) (w 0x3b4645d83451155 0x344d5880d05a9 0x3b4e0ea82d49357 0x1e94767c9db1d9d))) (q (q (w 0x398673086411da2 0x22a42c28cf11291 0x3b5645c88e511e2 0x29276bc5df1d95) (w 0x2a3446f40a582d6 0x3b6e65380749db3 0x29623880a508ed 0x18276ec4bb13b9)) (q (w 0x3b6e08581151db6 0x3b7e28e82170ae9 0x19f23e6c7cd0615 0x33c65298ec919e2) (w 0x229a770c27906b9 0x2a4471c4ee39a5e 0x39d41bb847109a6 0x38e63178ed286ef)))) (q (q (q (w 0xb3416a82ef1d2d 0x26ae4d58e978392 0x22da70ec29d1c39 0x69c0cb4ed396ba) (w 0x3b965578884832f 0x214400780271c15 0x21d2013c00d152a 0x15e2773c2dd05ce)) (q (w 0x2332774c57304c2 0x338c4534eeb8916 0x3aa444e4ce3914a 0x213443887ce9d53) (w 0x3bbe14988a89ddb 0x3bc6528813316ed 0xd741b082f517a1 0x3bd663688569de7))) (q (q (w 0x3a1a400c1471001 0x233277bc6351872 0xb5277cc8cf1226 0x2afa0e7c635039e) (w 0x4f46024efb870a 0x3bf60f980f0980b 0xe146c18995072d 0x93c10449958842)) (q (w 0xe2104c30f061a 0x18d416a880d039e 0x3bfe58c887c839f 0x11cc23b84db1721) (w 0xef426884709723 0x3c0e09e8b929e03 0x3c1601b80390045 0x3652783c2750489)))))))) (q (q (q (q (q (q (q (w 0x7c41b04d95877a 0x2c3c45b41f186be 0x13546b384749e13 0x3c2e0b484749acf) (w 0x3c2a786ce4311e5 0x122c4584f0b82da 0x24dc4fa4f0f9176 0x3c4631f8eaa93eb)) (q (w 0x22d2789c0a9006d 0xf1c45b4f15878e 0x3c6621881ce9e2f 0x309e6138f091169) (w 0xb4a784c5810c01 0x233a78dc80d1662 0x233278ec8e71b06 0x3c742e288df1b06))) (q (q (w 0x1e8c4c9898d0cfa 0x37e44724f1f8f4a 0x37e678f8e510c7e 0xd8a728c5c51561) (w 0x27d435f4f1f8c36 0x226c45682930372 0x1a7a4fac8bd11c2 0x1eac3968b77070a)) (q (w 0x1a7e31f87a3144e 0x237c476899711a9 0xbac61d868a932f 0x11dc66d8b929877) (w 0x3bac46f4b938c6a 0x23b424588d09dd7 0x22cc4ca88b69e43 0xb324cac8bb1162)))) (q (q (q (w 0x1d40134f2383aa 0x346a792c07700f2 0x2ee469b8e5d1cb2 0x138e03f84e29773) (w 0x3a68dcf0b01a1 0x3bac2b34d379cf2 0x11d272cc8db11b2 0x245273cc11709aa)) (q (w 0x11ac1904f0b812a 0x29365268bda9e4f 0x237c4738e510c7d 0xc82728c8f111ea) (w 0x2abc4434f298436 0x23b42dc88f49e57 0x1e403a8eac9e5b 0x358444c4f2f80ee))) (q (q (w 0x3cc61458d209ac3 0x3cce3cd8d0f0ea9 0x3ad279ac1a31131 0x3cba50ac997142a) (w 0x7440074eb5853e 0x34de14f85191a6e 0x3cde20684110a91 0x271658785b91389)) (q (w 0x224c45281a30fe1 0x161479a4f3991ca 0x1e944ed8afd0a42 0x16144994f3b8c7e) (w 0x3cec45488f10516 0x3cf619789149e77 0x1e8279fc1170641 0xe416b82dd05a6))))) (q (q (q (q (w 0x37e47224f41806e 0x19d26fcc4b109a2 0x29344784e458672 0x3b2433e4f4391ca) (w 0x39b62688e6c9e8b 0x29364748a4d11e9 0x2cfe31185b5167d 0x3ca27a3ca8d11b1)) (q (w 0xc542bc4f29853e 0xa7c5e94f4988ee 0x3d2e31c867697a7 0x3d3645282cb10fd) (w 0x1dac4dc8e851cd1 0x3b2433e87c70f8a 0x34fc7424e69949a 0x3b2459c8a1c9e9f))) (q (q (w 0x236447488cf11c6 0x229c4cc88809673 0x3ba40084f519e42 0x36562178cdb1b2a) (w 0x3a8a0f7c1ef06b9 0x91403083db167e 0xc4c18b8e5f03de 0x18218bc55704f6)) (q (w 0x39ee10582611cf6 0x293459f83db1bd1 0x39ec18c83231e86 0x4442ab827b062e) (w 0xdb46ca842f08ee 0x91218bc02906d6 0xc5c0084a4d9bd2 0x10bc66d84b109a2)))) (q (q (q (w 0x188a18bc02906d6 0x3bca7a9c4030822 0x155c6fc801104f6 0x39fc13d8b3e9eab) (w 0xc8c7a18df90022 0x12c42ab8e5f1eaa 0x11dc66d836d1b2a 0xc5c014836b085e)) (q (w 0xa640c98f36862f 0x447a982310632 0x9dc73d82448327 0x3cda0c9c36d0326) (w 0x2cfe00b801103ae 0x177c311825b0a91 0xf6c31d8ba1167e 0xdb41b4819300c2))) (q (q (w 0x3ce20c9c0170352 0x10bc31d8ba11e76 0x4440c9832306da 0x11dc66d836d1b2a) (w 0x1534014836b085e 0x1e146814193862e 0x39d467843178ba2 0xdac1b68d950962)) (q (w 0x3c1a1edc1930052 0x1e1619a85d18416 0x134400881ef0ba1 0x14820f7c27f1de6) (w 0x2cfe47288eb186a 0x174461acec10631 0x3cf20f7c1ef0416 0x20a44eb880f1a26)))))) (q (q (q (q (q (w 0x289c33089b51ade 0x264c4dc872d131a 0x18fc3d287ab0f46 0x338c59f8e3b1cea) (w 0xf142ac85fd1cbe 0x12c473a81ef00c2 0x4447368011048e 0x7bc1898e3c83df)) (q (w 0x64c1ed836d085e 0x3654217847719b6 0x64e014836b06da 0x136c0088e7f1d99) (w 0xdac0c984d319b6 0x64c1bb8029085e 0xdac1b68d95085e 0xce433a81938052))) (q (q (w 0x9842a441938326 0x302478a41ef84be 0x3b521edcf111e2e 0xb5c1748e5f1cc2) (w 0x17462ab828506b6 0x13441b0827d0021 0x17442a68e94967f 0x336c4cf84b1167e)) (q (w 0x11dc00a8c250272 0xdac1b68d95085e 0x294a2e8c0290326 0x267c25881f107b6) (w 0x174400a8c250272 0x64c1b68d9519b6 0xa41b5842f08ee 0x336c766801083e3)))) (q (q (q (w 0x39fc014842f06d6 0xf6e0f884d309b6 0x7c41ed842f06ed 0xa41b6836b1b2a) (w 0x336c4cf867483e3 0x540c981f108ee 0x64e014836b085e 0x11c20f8c5851169)) (q (w 0xa41b5842f0326 0x18dc1898b3e8327 0xdb473e85130c92 0xdac217847709aa) (w 0x1cec7328ee486ef 0x16d474e867d0f8e 0x13fc13e81830c46 0x152c2a884b106ee))) (q (q (w 0xdac5fb836d1dd2 0x135426880110326 0x135474443778052 0xa41bb836b085e) (w 0x421bbc193178a 0x23321edc4db175a 0x268478e85c519ae 0x1f1c33e8e630ede)) (q (w 0x2e722e8ce650f72 0x17440aa8a538532 0x12c4272807f03b2 0x154400b8e8305fe) (w 0x36542178cdb07b6 0x152c014836b06da 0x64c5e283770326 0xf6e6028c2486ef))))) (q (q (q (q (w 0xddc1bc805d19c9 0xa400a842f06d6 0x174613e836086ef 0x2cfe4498da110fd) (w 0x39d431b82891265 0x9641ae4c0986da 0x2c3c4764cd78632 0x26343dd8e8511ce)) (q (w 0xc8c29087671262 0x3024317864b19ae 0x1afa604ce750962 0x23d461589311762) (w 0x18bc3258cd69763 0x1eec74283231762 0x302447a8c2b1262 0x64c5fb837706da))) (q (q (w 0x1344008836d1b2a 0xa4217836b19b6 0x229c16588809763 0x39cc7358f449813) (w 0xdb41b480171af2 0xc641918f4e86d3 0x39341bc805f043e 0x5c1b482991cea)) (q (w 0xda42a78bb886d3 0xda625880110822 0x2352615c48b119d 0x2282671c8e70f22) (w 0x3a941b44ce58916 0xddc1b68d950326 0xa41b5842f19b6 0x2dc472c43699762)))) (q (q (q (w 0x442f885b5142a 0x36541b484db0d12 0x336c1bb84b106da 0x2ec4014836b085e) (w 0x134426a801086d3 0x3c5c3c888b0942b 0x39d475f81231e2a 0xc043be89548f23)) (q (w 0x265459c8e770f8a 0x3b247a28e5d1cd2 0x39343c8854f1d1a 0x144a3c8c4b1142a) (w 0x30941ed81390c9e 0x10bc00a8e7d08ee 0x338c47643db86d6 0xf6c27249959cea))) (q (q (w 0x64c3c8807f00f6 0xa41b5836d1b2a 0xde21bbc36906ee 0xddc5c88c2500ba) (w 0x3654217801506d2 0x11c4014836b06da 0x10bc1b58193178a 0x37a418e41938052)) (q (w 0x64e1f0819286d3 0x421b5c33b127d 0xdde26d84dd0be2 0x29321edc63914c1) (w 0x109476347918506 0x2ce65bb88e4949b 0xd841ae818305f9 0x2e46282836085fb))))))) (q (q (q (q (q (q (w 0x119e31a84671a75 0x1274281870500c1 0x4408b84789763 0x6e43a34c25885e) (w 0x22823a3c2d90516 0x338e44788cf1906 0x425b0c05f16c1 0x1bbc13843b98772)) (q (w 0x17147a342718d6e 0x1bbe4c68a270cfa 0x3af2678c5d915e9 0x17646b14df98932) (w 0x36ae14c8daa9ac7 0x1d271dc6350641 0x335271ec42f0862 0x1c18d4cd5801a))) (q (q (w 0x26e45f340078c5e 0x18bc69d80069c9b 0x52c1eb84ae800f 0x34ec18d84791bf2) (w 0xb3272cc1190e86 0xecc0304e6185ae 0x10bc23984710222 0x259e15089669cd3)) (q (w 0x39ae18d84630d15 0x346a736c4db1279 0x346e16a82cd05d6 0x11d431a856d063d) (w 0x37a44f74e739be6 0xca4146830a9cef 0x19fc1008b8e9cf7 0x2e3e38887c70616)))) (q (q (q (w 0x2e3a73ec10f08e5 0x27541948d6b0afa 0xda73fc7a51372 0x124c3564e83819a) (w 0x171445a4e89892a 0xc147264e959166 0x253c23843058f8a 0x1df44dc8a8908f6)) (q (w 0x39360d1856e929f 0x19f43e3876b17b5 0x35be6b786629d3b 0x133c47f86af092a) (w 0x3a9275ec9d31d4b 0xcc45424ecd87f2 0x3b561db83e6950b 0x3b32783c91b1be5))) (q (q (w 0x19ec297852d0062 0x25450089b91326 0x1e8c4c687ab126e 0x3b363d289db0e32) (w 0x3c4601980310a61 0xf9a79dc9db0e31 0x167c1db8f3d8932 0x3d1610980609e87)) (q (w 0x6dc7a7c5cf0a5d 0x1ec628d87b0836f 0x3d0a75ececd1d79 0x77a7aac59f0326) (w 0x92c33f824904a6 0xc640888f448497 0x2e1c7574f458636 0x3d5e09188b09d5f))))) (q (q (q (q (w 0x1c62113c00d044d 0x2612517c597145e 0xa8472c49858b9a 0x2f4c1db8de89cb3) (w 0xa7c6174f5990da 0x146c7094c2f8a3a 0x3a72709cc2f0f36 0x3a7646e88e50b8a)) (q (w 0x389e48d82831c4d 0x11ca6dec3291b79 0x3d6e6c581110c5a 0x2bf27a1c4271e85) (w 0x37a47aec2450332 0x3d0c10982811ebf 0x2544148ea49ec3 0x1d2c3cf87351e76))) (q (q (w 0x26345008f111e52 0x276c4c989b9126e 0x18fc3d287ab0f46 0x18403987430222) (w 0x12c42ab8f611bf2 0x2842752c1931e86 0x3d8631f87a51326 0x1d0c3ac81a70f21)) (q (w 0x3d0c10989111ec2 0x44479487589223 0x37e403080730e86 0x155c7a18ea51222) (w 0x3d7a3acc1930962 0x2446140821300be 0x3092752c11108f1 0x146c1df8d9d1ac6)))) (q (q (q (w 0x1e746ea879e9ac7 0x18c423c81191ebf 0x12bc1db886d0af2 0x3c442588d63168e) (w 0x2d1e31f87ab126e 0x1e727afce591ebd 0x3d8e2188e5b1baa 0x358c5a3821b1ebe)) (q (w 0x1eac49b8f110962 0x11bc1904b478c7e 0x3d7e31a86310af2 0x3d8a7b2c48b0f39) (w 0x2d1c6f98f5f0436 0x24dc4888d631e22 0x12c43ac863f0f56 0x1d663ac8e570aae))) (q (q (w 0x21b2488cbf31e15 0x50c2874b47876e 0x4446fc8e730287 0x2a462be8a909ce7) (w 0xbd46c747598eb2 0x3d7e5d48a9c9b1f 0x69e0d382110489 0x9164348ba912d1)) (q (w 0x3c0459e8115001a 0x1d42434c43108e6 0x5ec0074f6393f2 0x367430785d90a1e) (w 0x1cc7b1851d194e 0x12c43d188690962 0x1d642ab863f00b6 0x7140cb48699ec2)))))) (q (q (q (q (q (w 0x3c3c4818ce51c3a 0x1764191800f0cc6 0x329c0d38d9d0b6a 0x65e140851d0422) (w 0x2cf408a82451841 0x65c7b1843108e6 0x26e45b0807300b6 0x18fc3d1898d0f4a)) (q (w 0x12c44348e5b0aae 0x244445941978eb2 0x22c2108c81f109e 0x1f9c108424596ba) (w 0x91425f84c116ba 0x3b7a108c65f0b2e 0x5fc22742458bb2 0x39f20bfc5090a1e))) (q (q (w 0x146c70348698862 0x9140074911802e 0x37c2122c51d1b3a 0x10c42398471021e) (w 0x53c4e986b6821f 0x25412286ad1d9a 0x22cc3a887351e76 0x26e43f3881f109e)) (q (w 0x26343d589370f4a 0x4843d189f90f46 0x3d0c6fc806110d2 0x91648881930962) (w 0x198c32f822f0421 0x1cd47668e7e8423 0x26e44668857051a 0x3d9428e848b0f4a)))) (q (q (q (w 0x84423d8f0f021e 0x26e449b898d048a 0x12c43d287ab0f46 0x18fc3ac81971222) (w 0xf44090859a821f 0x17ec7a18b7700c2 0x8b443588030ab6 0x3bc42cd421195fa)) (q (w 0x17ec10888d518ba 0x264c43588030ab6 0x1e944ed8521045a 0x64c0878afd0c7e) (w 0x37e40bf410f832e 0x43e548810e82ff 0x65e1298ef119a5 0x2bf4290822d1d79))) (q (q (w 0x20bc3fb88d9012a 0x24dc4dc899310be 0x1c643d1898d0f56 0x276c5ed87a513b6) (w 0x16240cb42118f4a 0x2b1456d8d9b157a 0x21ac46f88e70a42 0x276c49b898d1006)) (q (w 0x1e943d587a30422 0x148a087c10f0c7e 0xd1412685890442 0x1b7c559818b0382) (w 0x58435d86ed0e66 0x94c1fc894506fe 0x26345628adb1b36 0x1e8c4ed877d126e))))) (q (q (q (q (w 0xeb20c5c7a50f56 0x1a4c1bf86b507ea 0x1ab439889690522 0x1e6a0cbca85033a) (w 0x8461098967034e 0x358c2ab8281066a 0x444794879a8443 0x3d0c6fc80610e86)) (q (w 0x20a122cd630326 0x173c59387750f8a 0x1cd454286ad0d6e 0x1304517848b18de) (w 0x8841224083897e 0x16840bf8b868443 0x20c46982210c2a 0x219c41b87ff0962))) (q (q (w 0x20e08788f111ba 0x8240ad8caf020d 0x67439b86c10e22 0x156c41b8451032e) (w 0x1bac368828d0652 0x219c54287ff0d5a 0xca4331849315ce 0xa3452c88b9051a)) (q (w 0x166469f41079172 0x237404181070e6a 0x1cd2041c10f11e2 0x3a8a083c4ab11f6) (w 0x3d52041c10f0106 0xab421c410f884e 0x1e8c4c98afd12d2 0x5fe31f815b8f4a)))) (q (q (q (w 0x65e3e38a291519 0xa4434d837f06cd 0x1ac439883ad153a 0x1cd4542819d0d5a) (w 0x276c4dc85250e32 0x7d40e4880c8443 0x3abc021823f084a 0x6040bd818300c2)) (q (w 0xa14087836306ba 0x1d14546424585d2 0x237447887790442 0x5fc3ff883710ce) (w 0x9362ad808308a2 0xe721b3cde91e89 0xeb60458085070a 0x25242da82451151))) (q (q (w 0xa6c22f42458cfa 0x6bc01188a487eb 0x2b6c2988cf3037a 0x24dc5138a01075a) (w 0x1eac3d189db0e5a 0x2efc31f80c10f4a 0x236222fc779070a 0x934728845f1276)) (q (w 0x23c222fc5570106 0x20c126845f1d3a 0xa041098f5c8107 0x9362ce8f070676) (w 0x117e4d382e914a9 0x13d6045808709e9 0x166e69a827b0c45 0x8b447f8c8b16ed))))))))) (q (q (q (q (q (q (q (q (w 0x130457e8521101e 0xff42e78edb0b36 0x276c500872d0b6a 0x1eac49b8f110f4a) (w 0x167423980730c7e 0x11c41db83bd0852 0x58c08d459b8962 0x245c30785d90a1e)) (q (w 0x11cc09e8061046a 0x18ac3168d9d049a 0x126c0878a4f0cea 0x166c50e424d8b3a) (w 0x166e31f87ab126e 0x166a2e7c28d1161 0x9342ce8f611d22 0x43c706424d8962))) (q (q (w 0x93472b859b8936 0x3674214424d8b3a 0x1ac6532841d0c56 0x936041824d0aad) (w 0x16746b1833b0421 0x167435842118502 0x16d424d891b093e 0xd1422f88a88503)) (q (w 0xedc2ce8e0c88bf 0x9342cd8e428d63 0x19f2126c0830b3a 0x18fc3d1898d0502) (w 0x15cc1e989a68503 0xa1431586750c46 0x263433e85b514ca 0x1674140863f0f46)))) (q (q (q (w 0xa0612680830aae 0x84c7628633063d 0xa14311459b8676 0x1184231859a8d6b) (w 0x3a4478344619236 0x8462ce82111236 0x11cc3cd81631049 0xd8c1668d9d0aea)) (q (w 0x18ac316862f07ea 0x16d4532828505d2 0x16744a4867d1152 0x25340cb80731172) (w 0x237412680830422 0x19da0cbc5570502 0x16742308de71bbe 0x21843078e128423))) (q (q (w 0x118410883b71daa 0x1392108c59d0326 0xa141748cbf1ea6 0x252412288a914ca) (w 0x78c10888b90b3a 0xa040cb82111172 0x65e0418557049a 0x8467ad89ff1c89)) (q (w 0x8420c5c80f0315 0x1ad2122c0831ec2 0x26a40a984f3082a 0x2a7c45a424d891a) (w 0x65c122863f0f4a 0x3c440c58bd68503 0x1e8c3968937131a 0x114431f85c50f56))))) (q (q (q (q (w 0x62e2ab81db0502 0x9140c58aa31165 0x12c437787a28317 0x9ec2138622848b) (w 0x135433a88511bce 0x934466427b89a2 0x172c2e48b2704f6 0x19f42be85890b6a)) (q (w 0x91446c8abd0a42 0x1eb44ed898d0ec6 0x18fc25887a50f46 0x2a7c74a42459ec2) (w 0x1e943d1898d0cfa 0x62c12284b10c7e 0x62e0cb80830aae 0x11ec24d8e431641))) (q (q (w 0x844041424591ba 0x846041818b048a 0x366c22f84271835 0x239446e828d18b2) (w 0x1714786867c849b 0x84445c824d03c6 0x62c12288e511ba 0x20e2ab8083032e)) (q (w 0x20c2588eb117ad 0x62c47288dd0b8a 0x37a41b04083832e 0x65e0088d348317) (w 0x46a108c4151c5d 0x336c7a48ee90682 0x3674358867508ee 0x2994316862b0b3a)))) (q (q (q (w 0x93638182c4848b 0x11d213dc60b0825 0xf9a140c471161a 0x2ffa13dc3af04f6) (w 0x117e19a8de91bf2 0x27fc24d8dc508e5 0x118624d86750c2a 0x50e30a814313fd)) (q (w 0x23ca2cdc29f063d 0x2f4c3cc4615948e 0x25e2358c74300e6 0x18b423046b5835e) (w 0x2ddc47946d195d2 0x1cce23d80830ddf 0x37a43cc859f168d 0x397c3a186b100e6))) (q (q (w 0x3312358c0830e66 0x22f447a88f308f6 0x1af2399c0830d62 0x1ab4398869317b6) (w 0xa5c4ed8719092a 0x306a14bca9d052a 0x22f4470828d0422 0x84639980830d62)) (q (w 0x84446b848b0ddd 0x221a108c08311ea 0x109c28781831982 0x118419c89a7117a) (w 0x299431688f30936 0x235a108c0830422 0x238447982110d3e 0x1c447042118106)))))) (q (q (q (q (q (w 0x20c10884b111e6 0xce4779831a8107 0x10bc2188c908423 0x1343ab849688c3) (w 0x125e69788d0809b 0xd72041c0830aa5 0x84c4b3469f84fe 0x1af639d8a928d63)) (q (w 0xa5a0ddc1bb0a5d 0x3bac2458f0f10ae 0x10bc3d842979a26 0x1cce26e868c8ddf) (w 0x1d5e2ba86330641 0x36523acc5d50105 0x1da3cdc51b077e 0xbd41b147b1985e))) (q (q (w 0x21860c0850e904b 0x22ca434cb051439 0x2a247594945951a 0x25e661588e6929b) (w 0xe141cb84eb1671 0x13ae46c88cf1e8e 0x216a4e9cdf71bb1 0xa644e943ad875a)) (q (w 0x28064c98f1c93a7 0x2aec010822b052d 0x1eb42c2856f1512 0x289c3d5893713b6) (w 0x18fc3d289b90f46 0x8ae4fc88ba8043 0x1d642288a010042 0x8631f87a50f46)))) (q (q (q (w 0x37445988e371899 0x1a2c26e8bad101a 0x84532862f1cda 0x1cb427540218106) (w 0x18fc3d18a270f56 0x2a345838a1c852f 0x1d6414b894d1dd6 0x1eac49b87a51372)) (q (w 0x20c31f87a3144e 0x39ac5558688852f 0xa5c53283390c5e 0x20c5fb80830042) (w 0x1a2c5d68ab88043 0x13ae5c38d9c852f 0x8601082970105 0x46a041c3d708f1))) (q (q (w 0x143c08dc1630272 0x10c472c413988e6 0x3b4a4a6c0750eb3 0x2d2432f4a019416) (w 0x2a4662888a694b3 0x2aae006800f1a99 0x1f0a559c3890379 0x842a94abb877a)) (q (w 0x154e1de87ae8043 0x2af66fc8dc908e1 0x2b6e03e807b0be5 0x103c205837300f1) (w 0x2c3620583c2960f 0x2c7259cc48b1705 0x334455f4b1d851a 0x2b6c3994bdb8526))))) (q (q (q (q (w 0x136099804c8e67 0x22ec47a8e931729 0x161414689328267 0x2ffe45988d911be) (w 0xe144498bdb1149 0x28725edce950b8a 0x1dde4fa8bdb0eee 0x13621a804d0871)) (q (w 0x3b4450e8ecf0ee9 0x1dde3bb89f517b6 0x6bc3a28d5f0599 0x32c25edcb890886) (w 0x3041678e630512 0x4cc176838517b6 0x842a88bff0eee 0x264c02641338d16))) (q (q (w 0x233c4bc8772809b 0x1dca3bbcb571d42 0x48c5abc8b11e1e 0x840998a310aa2) (w 0x30860c1835e97ff 0x1434066849d0179 0x60c22380f901f6 0x12761768551008a)) (q (w 0x31a2615cd0b10e5 0x15446158c51851a 0x3c7c288449d893a 0x324617c8183088e) (w 0x32442a88c691855 0x1276010849d1752 0x32ac0c1844701f1 0x110c55f88770182)))) (q (q (q (w 0x1ca43a2877500ae 0x207c1c2896f0442 0x12743f3884f1116 0x156c2a8804508a2) (w 0xa4c41a40578042 0x287433d8b8e8443 0x24cc36087750afa 0x18ac1468a9f1602)) (q (w 0x111c63a449d870a 0x4cc02b8bfe906b 0x3cd41468ae680af 0x8445d855112df) (w 0x342c44d405780ae 0x28c402b88bd0aa2 0x21f202bc0210266 0x2244091896b1922))) (q (q (w 0xca414680210aa2 0x237c0998a311166 0x3954590405780ae 0x4ce33c8d2f1e42) (w 0x148450e822d0e71 0x1c9c4ed895b0a4a 0x1db425c84bd0e52 0xe142108ab5132e)) (q (w 0x23b4435883b1006 0x39bc45e422d91aa 0x126455e82808973 0x1ce602e805f076e) (w 0x1d124cbc0c117b5 0x22044538aad1522 0x397255ec8b71c9e 0x13255fce711a5e))))))) (q (q (q (q (q (q (w 0x34ac3ba85910b1e 0xf4c215404d943a 0x3b242db88e8971f 0x2ffe143836297b7) (w 0x23ba615c0570aa9 0x8b40998c69974e 0x329e1f285b298eb 0x32ae23d805718e9)) (q (w 0xd8a657ca931109 0x37e413f86550a06 0xa6c14e8f248a07 0x23d42dd804c9963) (w 0x3306401886b11da 0x23d2281c5030041 0x32aa662c8ed0b76 0x30ac17b8c2b0a06))) (q (q (w 0x4cc74545038042 0x31d663a822d1e42 0x10ac09c807b1d2d 0x118439c84731e02) (w 0x15c6588c7505e2 0x143a09cc0730042 0x2af47178183082a 0x13a46608ba903ce)) (q (w 0x32ae02b845118ea 0x31d2126ca9f0499 0x140c09c4cb180ae 0x393c5a041399856) (w 0x2afc6604b419a5e 0x15c22881391857 0x23ba09cccb109d2 0xca414681e7093a)))) (q (q (q (w 0x30ac66084b9093b 0x32c427481391857 0x32aa09cc05708a2 0x30aa09cc1390a06) (w 0x114409c8c7509d2 0x2e5445b413980ae 0x140c2c68d2a8a07 0x4e402b86870b6a)) (q (w 0x13a4582804c8a07 0x200c43588ed045a 0x4e402b84510a06 0x2cc40068140809b) (w 0x15c64a88da8273 0x13602688df1166 0x22c402bc4bb1569 0x8b62308bc08283))) (q (q (w 0x3afc09187731161 0x2c165d5889a8a07 0xe1425d8e9516dd 0x48c23d88b1149e) (w 0x18e42aa8ebf0a06 0x2f12281c021009a 0x140c368849b0286 0x50e02680210aaa)) (q (w 0x18e40a18a6511b5 0x2c020a1c021009a 0xa34281ce551c9e 0x126c11646d1916e) (w 0x154417886d1045b 0x8402686390286 0x1b465028b668287 0x3102502c28d1a41))))) (q (q (q (q (w 0x48c4594a4f8c72 0x50c2fd8554972b 0x15f45ed8d2a9783 0x17ec31c83db1882) (w 0x31d6010804d1857 0x31042be8ec91b85 0x23342fd863907b6 0x13463a8c4191c2)) (q (w 0xbc411680210286 0x8402686391782 0x18e453285548287 0x140a116c021009a) (w 0x140c6208ba91856 0x134010822d0aa2 0xa020a1c1431752 0x269c4a083df1ace))) (q (q (w 0x8b6574849b1952 0x50c140c49b178a 0x136010804d0c72 0x29920a1cb250ca9) (w 0x11ec5d745038c72 0x136345804c94cb 0x8b624d822d0cdd 0x2b42574ce5b1db1)) (q (w 0x22ac44c8e5b05b2 0x2ea4401883b10d6 0x21da41dc8f51da2 0x2ea40918b751506) (w 0x2c961ee862695a3 0x2f060a5814506c9 0x12ba592c3e51649 0x2b42257cb251782)))) (q (q (q (w 0x1dcc4564bc185f2 0x30ae5ab88bc8ee7 0x12bc1428b950246 0xbdc1768bc09883) (w 0x11ec0268c4105ae 0x310672d8b209783 0x2f1c3b98a6f1355 0xa143d98a5b0e1a)) (q (w 0x3f4091832916ba 0x1acc45e49ab96ae 0x1ace3178c411356 0x22f4443828d1ab9) (w 0x3aec65749ab9ad2 0x194c35989ab1176 0x122c72d8b008d67 0x1acc787828d070a))) (q (q (w 0x194c316847308e2 0x299a359c04d1782 0xa1454e8cfd0f8a 0x3bac5ca8e57051a) (w 0x1acc45988df11c2 0x16d46b646b3809a 0x24c450e8e2f0a42 0x2a7c3ba89ab8d7e)) (q (w 0x1acc45888cd0b9e 0x122c56846b3809a 0xd141d5483b9076 0x223c4508dd70f6e) (w 0x20ec46a88b111ae 0xbdc17682f9172a 0x1821d5c6b305ae 0xa3459c46b3847e)))))) (q (q (q (q (q (w 0x4cc477858d0f6f 0x327a099c3ab0972 0x22ec66288f51cb6 0x22ca099c3ab0266) (w 0x237c46d858d0f6e 0x235a099c1330756 0x125e46a88cd092e 0x4ce34583ab0266)) (q (w 0x8821d5ccd11355 0x88644388ad070a 0x6ac1b2824117c9 0x7f40ff818d1bb6) (w 0xa341d547b7850a 0x22444b5887c9077 0xa3419487b71076 0x13432c84470086))) (q (q (w 0x3684445496b8266 0x25ac43b87b71357 0x13432c84470086 0x368443e496b8266) (w 0x368443b4a679122 0xeac5334ad19116 0xbb417b82f91752 0x8824b5c04d12d6)) (q (w 0x111c55e8d2f17ee 0x2ea40f38abc8443 0x134110865905f2 0x2afa0f3c13312d6) (w 0x79c4be868b093a 0x1e520f3c96b009a 0x886149832905b6 0x127622382f90cb1)))) (q (q (q (w 0xca455789fb0cc1 0x79c46d887d0b1a 0x134099849d12d6 0x1a1c2da8d2a83cf) (w 0x79c4598b490972 0x20ec66041e792d6 0x13a402684510d16 0x79c46f88bb0266)) (q (w 0x79e17d86528267 0x196225cc57d0bfd 0x111c51c479585f6 0x25ae22387949077) (w 0x249251cc9031141 0x2a4a492c0b705b6 0x32d415b49fb93f6 0x2afe17c844a957b))) (q (q (w 0x2d5e3138c130851 0x2e56470881111ad 0x19445e0cabf0ca5 0x4cc31c804d17cb) (w 0x310431c82809883 0x2e5447741338266 0x2e561ec85ae8503 0x2f5a620ceff1145)) (q (w 0x16fc0dd4c758976 0x16fe34588f28377 0x1a4a5f6c7c517da 0x1abc35688ff0376) (w 0x13e121804e8377 0x3c0a64ac1631b45 0x1fc6e64cab8626 0x32c6206838e995f))))) (q (q (q (q (w 0x30c265ac6311ded 0xba47144c318a3a 0x2bae28c8aea998b 0x2f6a669c5a90839) (w 0x17b43d84bdb8a56 0x1c1e14687068f63 0x3c6258ac47d1629 0x17c3c84ce5885e)) (q (w 0x2aae0088aaa8f23 0x388211bc66d046d 0x44013466d80f6 0x2ec624c8bb0804f) (w 0x9c2679c6331d69 0x324424e42718112 0x35e26680d699fb 0x39ca119c23318d5))) (q (q (w 0x9e41084c6b80b6 0x122616d84888423 0x2f6a62bcc6d18ad 0x8dc6084bdb8bf6) (w 0x33ce1508cf2846f 0x6aa492c28b1249 0x340419642338466 0xc162c08304865b)) (q (w 0x34d614683ab11d5 0x351a2dfcd170b7d 0x16fc47f4d178b22 0x1d143e28bed12e2) (w 0x328a2dfc83710ce 0x317468b86af1916 0x2a7c3ba85bf17db 0x27e43b387371a6a)))) (q (q (q (w 0x234c46e88670ffe 0x16fe09988b9009a 0x1d9c1d58b6511d5 0xa3446e88f112d2) (w 0x1e063c086be9947 0x1a2c4728bdb0ac2 0x220a68bc8eb11ba 0x345c39c8d29155e)) (q (w 0x8b431684710742 0x126c4fc87370756 0xa3446e804d1946 0x1362df81331172) (w 0x79a099c28d1455 0x22f20f3c6390aa2 0x12c409941418282 0x13745d68dd08267))) (q (q (w 0x140c0998c2b09b6 0x11dc056899e8757 0x1a242da8b70815b 0x267e4fc8ade8b7f) (w 0x22da56fc4b10b7d 0x2b7c1d581330282 0x1d9c5544141809a 0x236c45983ab93f2)) (q (w 0x1a242f688d9175a 0x2b7e26d84dd10a2 0x140c46c8ad311b5 0x315c46f4ad3949e) (w 0x26846528ad31dd6 0x1b5c3ae87c50f72 0x2b7c4708a9f0d82 0x23343f988b3051a)))))))) (q (q (q (q (q (q (q (w 0x13425881411056 0x1894216861e8283 0x30545f184e4885b 0x6a569c2f7050a) (w 0x20023dbc2f70f6e 0x33459880bd04fa 0x11405180fb01f2 0x60c17c84470aa2)) (q (w 0x265c1674801893a 0x2c041448ba905da 0x265e02684b1070a 0x1a041e885c118f1) (w 0x327c3318a8519fe 0x1fcc41588db1ad6 0x1ecc54f87c510b6 0xca4470828d12d2))) (q (q (w 0x2abc43e4adf9166 0x1b5c4d08adf1002 0x236a56fc8b3051a 0x293c28188d91552) (w 0x25a43b38adf11be 0x12c44cb88b3051a 0x50426984d109aa 0x4cc46e4141809a)) (q (w 0x13602681411172 0x2cca099c57d0c3d 0x6f448944d39696 0xa245ce8ba8932f) (w 0x1fb614987ec95bf 0x22aa5cec4470145 0xa2c5c14c2b9dc6 0x3a942754c578916)))) (q (q (q (w 0x146c52b44eb877a 0xb3c57982d494af 0x27fc3384af38532 0x362c24f84a11bce) (w 0x328e5b08ca6993f 0x1ec428d83bf0af5 0x30923d8c5ed0432 0x13744a68d17877e)) (q (w 0x253608b8f2900f6 0x1ec415081191201 0x1ec44a68a948f63 0x264c5f649019b26) (w 0xa2c3604bed93b6 0x34d626e868a9a53 0x87a6a3c3890a59 0x36ac16a4d4d9a76))) (q (q (w 0x364c4a688509abf 0x11a418e494d8f62 0x16cc65389469ac7 0x29e0538bd68b67) (w 0x12224a3cabf0ca1 0xa2c58c87450dee 0x396c55a88ec8913 0xd3a55fc49711be)) (q (w 0x2b3c4f6815304ae 0x26d43318ef509de 0x264c4dc875f0f8e 0x12ec10687451452) (w 0x2a645494bd78916 0x3345c688870646 0x2e364e383f51e0a 0x199c25e832f0375))))) (q (q (q (q (w 0x1eec2208ca51992 0x24c44ad8a271342 0x226c5a187670ede 0x2e241c4838b171a) (w 0x20fc43788ef0b1a 0xf145eb88e1100e 0x295c1b380c1035e 0xa6417689c70f26)) (q (w 0x293c24b848b057a 0xa2c2c68b388ccf 0x2e266b488db1146 0x18f402686670502) (w 0x293c24b8abf0916 0x3041e28bd68ccf 0xaf417689c706ce 0xa0452784971712))) (q (q (w 0x2afc24586670c5e 0x293c31e804d092e 0x12c46e581968503 0x240469a894d092f) (w 0xa043458d930f62 0xa0631e804d149e 0x8da333c33906b9 0x18e45d1866705ee)) (q (w 0x2e8c1ed891b047a 0x18e431e804d0ccf 0x8da3d8c2811772 0x18e433349019bfa) (w 0x237c62b88a28ccf 0x39d434584b10b7e 0x253469588cc929b 0x297c52986671cea)))) (q (q (q (w 0x1ccc34484db0b6a 0x13414087b10d16 0x33422542818c7a 0x25cc52b81d900ee) (w 0xbb416787931b62 0xa641b3859f168e 0x202399c63d009a 0x94712855115a6)) (q (w 0x2d1c399862b1c6a 0xd9c02e805f0b3e 0xa641768793059e 0x1482040c63d009a) (w 0xa142a885b50266 0x1d140aa8b7113b6 0x2c12099ce5b15d2 0x2704399cdcb0976))) (q (q (w 0x13417f81330916 0xa0404085030c7a 0x26141a682708f63 0x6dc3d481df058a) (w 0x375c0d182d90f53 0x1dd43b389c1111e 0x2a744b486e10e06 0x235c46a88a10516)) (q (w 0x140c2fd87b1104e 0x1e223d8c2810102 0x2fbc4f682bf17e2 0x1f141068433159e) (w 0x2a7438187450eba 0x238477588a30516 0x20ae415885b119a 0x17c2d084290c4d)))))) (q (q (q (q (q (w 0x2b4c25784eb1be6 0x140c142855105ee 0x4cc2458732929b 0x18ac316894d05fe) (w 0x156c040882b0f62 0x13414085fb0a06 0x24c43d447338c7a 0x1afc37087030eea)) (q (w 0xa2c0d182d9153a 0x2354450888f1bae 0x2534399882711ae 0x20ac3d8862b0c5a) (w 0x17ec281855b0102 0x20631e804d0502 0x3a4c3a489370a5d 0x20428188f5100a))) (q (q (w 0xb3c0608793035e 0x18f4026829905da 0x264c62e47338502 0x1ea61068bd70e8a) (w 0x1ea43d8cc2914ed 0xaf404087330916 0xa6417682cf0182 0x2352399c63d009a)) (q (w 0x140c39987778eee 0x1ec2399c2810102 0x1ddc099848b1ad2 0x18f402682ff0e66) (w 0x4ce04082810a06 0x228c3d48da718e5 0x1ee4144828b0e76 0x3bac2c2865f1672)))) (q (q (q (w 0x233447088d911be 0xa0428180810266 0x214424b8a948103 0x2eb4736868b1a6a) (w 0x20614085030102 0x194a099c9fd0cc5 0x358c76242818c5a 0xdc01c82d0892f)) (q (w 0x1dde12185b28e67 0x2fa3d4c23f0359 0xa6457c47b1828e 0x11e45c28472900b) (w 0x20ae5118ac4904f 0x198c330858512f1 0x22146d08898929b 0x288e67188cc93fb))) (q (q (w 0x8de31c82371745 0x309410f83d706d1 0x1f403d811700ea 0x2afe16d8b3494af) (w 0x1fdc417885f1229 0x21041458cd095d3 0x2dc15d4841915a 0xcfc5ca80ac95f3)) (q (w 0x1f468b40ad8ce6 0x3ca403a4b4780f6 0x2d1e5a381170eb2 0x228a5c2ccc111bd) (w 0x73a5c4c8ad1856 0xde2178e8f006e 0x1f0c3778b0706e9 0xefc039849906f2))))) (q (q (q (q (w 0x37ca0e7cf250a36 0xfd42aa4b079bf2 0x22025c6c2ed12fa 0x1b0a5cac87d1a5e) (w 0x355c37c86c38516 0x142474d8447172a 0xf7c2be85b50646 0xd9c7ac85ab17a6)) (q (w 0x114404084e9170a 0x3c9410d851d053e 0x2e242d5c74300e6 0x1d0c0398f25171a) (w 0x73a5c6c081183e 0x37e43588bd308ce 0x2e340e7c4991bd2 0x3d25c6c081183e))) (q (q (w 0x2ee617c8183088e 0x127422382a30aa9 0x271c005847297af 0xa2c499446188c2) (w 0x2e24615ce7517e3 0x2e3417b846118af 0x11860408bd7183e 0x11842aa897d18ad)) (q (w 0x11860408c1f171a 0x31ce0c184470a19 0x155424e8b4114cd 0x118424c8de91bfa) (w 0x39d47388b851d92 0x13a42288c1f171a 0x36fc5b244618102 0x2d0647088ef151a)))) (q (q (q (w 0x2d9615185550ca1 0xd8c3c9825b1e35 0x2e364b982ed09fa 0x2e72610c2f91841) (w 0x3b825cec2f90306 0x7cc1b14cc185ee 0x111c05181f38aaa 0x28e24e82f90306)) (q (w 0x2c64668cd3d0e89 0x2d040518b9519c7 0x11445d18b89170a 0x13545c684b109d2) (w 0x345e040846109a2 0x37e401382750315 0x345c27c84990936 0x20423084d109aa))) (q (q (w 0x1da13ac63d0282 0x1d0c10a820b1cd2 0x22b4165888688c3 0x118471d84729a2f) (w 0x359e6fc8e689ac7 0x17e2120c2410355 0x89a2fcc07d168e 0x2e1a6b4ccf51b42)) (q (w 0xe445264c6b98d6 0x252c00b800f1adb 0x1bbc03b494b97f2 0x2c19046ef985e) (w 0x44471586ee9b17 0x364e2cf8b8706f2 0xde43ab81190ddd 0x1bbe10c810f1b26))))))) (q (q (q (q (q (w 0x15443db896b0085 0x134426a8d688eaf 0x1094635861c8f6f 0x31ae3db8b471ad2) (w 0x35b673483af1ad9 0x18741418df90b62 0x2f3c6b484250c4a 0x1edc3ac8c6b01a6)) (q (w 0x1d5c6cc849d12fa 0x2c56c45b18102 0xbb441a89c7059a 0x2d1c6b44ad98532) (w 0x18cc31a87b709d6 0x43c6f483671842 0x13545ce410f8eae 0x9ec03044eb99fa))) (q (q (w 0x39a428783910302 0x109420e81931bf2 0x17c24c8d6c84f7 0x299c6198b3e98d7) (w 0xee4526837b1082 0x37a418c829f00f2 0x15f46a2894b18d6 0x34c5e78d6904f6)) (q (w 0x43c27587b70eb2 0x1d5c02285b115b2 0x34e13a80811b32 0x37e428783590ca5) (w 0xd54329410f8506 0x2ec4328427b88be 0x80418c863508e2 0x2cfc732877f0ac6)))) (q (q (q (w 0x43c609857d04f6 0x109417f81550b6a 0x17e46b485d70816 0x2b6402284eb0f6e) (w 0x2046cc80d30eae 0x30d43c8427b84ea 0x1dfc2c2856286b3 0xd64100845f9cca)) (q (w 0xd840c08061167e 0x18440c98f3d1bd2 0x102c2eb827b0c16 0x1edc2fc8d69084a) (w 0x11456c815509d6 0xbfc06985b50eae 0x34e13a80811b32 0x18940c585070ca1))) (q (q (w 0x34213dc27d16a6 0xbb45c689c70eb2 0x18423083588a0f 0x62c0c084ff0a0a) (w 0x9f431184271bd2 0x16c669588d886b3 0x17e647083851081 0x16c4533882b1cc5)) (q (w 0x1e462e28a668b63 0x117c0d7820104c9 0x17e459f87910b62 0x9ec37783590afa) (w 0x141c4fe837504fa 0x1fc03d88011b32 0x9d406980810eae 0x398c483876684cb))))) (q (q (q (q (w 0x16d42ec827b94ce 0x20043ab89fd04ca 0x3664069807f00f6 0x1b22069c2750102) (w 0xb6c01f828b0372 0x34cc11380c5016e 0x502132ccf510a2 0x2822069c63d01a6)) (q (w 0x13545a342758542 0xdd63d8831a86b3 0x1da22fc28b18b1 0x141e18d8967053e) (w 0x37ca2d8c2590631 0x25aa364c05f0932 0x2c16746ef8aa2 0x3ea3d8c62f000e))) (q (q (w 0x60c2238c9103e6 0x1c3d88bdd093a 0x2a0f9c2ed0102 0x96c19083630306) (w 0x3c6a3d8c62f04be 0x1ec40f984d109aa 0x20417689c70f26 0x1ec63648c5683e7)) (q (w 0x1ec46f4869f00c1 0x7cc31680070222 0x34c31c875705ee 0x73c2d5469f8102) (w 0x18e40408b891856 0xd9a0e7c0d303e6 0xd9e317862d0d92 0x17e413d8791167d)))) (q (q (q (w 0x73c275836704f7 0x20434f804502aa 0x34c0f982ff0c72 0x330410c827a839f) (w 0x2e5416583230632 0x2e245a080270146 0x9ea051c4e9170a 0x20040aa8d6919e2)) (q (w 0x18e431780a30eae 0xe1464b40a385fe 0x134426a80a284f7 0x11440f981cf0962) (w 0x18f40a080d30102 0x28c5fb80808147 0xe3c01c85448147 0x150c207854481a7))) (q (q (w 0x102c20385408283 0xe3c02080d2839f 0x297c2a040418a9e 0x392c3ce40d38a8a) (w 0x145c42c87990032 0x84c24b41f38a32 0x379c48d84a1120a 0x64479f4367893e)) (q (w 0x3772207c5491dda 0x150c0e881911e7e 0xc0e18188d6892f 0x7ca275c5f51af1) (w 0x622d5c0a30e86 0x3c0cb8a950fc2 0x17e61c78eed0bd2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,1103503969194827930),(4,8892402627248079167657),(5,10403119255),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,136905372663977),(14,145138219417609),(16,136355080093915),(17,100616656699542),(18,71335294362929935181734050),(19,76776087785532470439821470),(20,1614018),(21,106663500726279),(26,106663500726409),(27,8080624264422345654418),(28,106663836401810),(29,109414427410578),(32,75264155684699498442203282),(33,1245321),(34,1376393),(38,126458535559288),(39,15906611389),(40,589330490434425815846331203746),(41,2916589),(42,1720444882751307807),(43,69826572509281),(44,17114603679),(48,13691617436),(54,14942214005766452543494),(55,188025012019291),(56,8121016414),(57,1058467972988494019),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,136904634532059),(65,8191349784655307579546),(70,66526963785750),(71,4685981958111276548134),(72,10940022933),(73,11438116332871779057726),(74,1720571878760570927),(77,131949918642217),(80,15237235799160585879571),(81,16711991515),(82,8117553796212875280533),(83,572015983461122070),(85,66526627954708),(86,344406301646226324144727781475972227219614),(87,8892393620596768391344),(94,10470203538),(95,10470228117),(97,4698030102),(101,572025879401340998),(104,86871620378770),(105,8560329705973794521246),(106,100066162573463),(107,227057674887247),(113,12618833985101403201556),(118,12655038424156780027926),(121,1062978720179380399),(131,8389484589),(135,5050924178894778135600601998426289),(141,927843789497966747),(145,139653010489403),(148,68726724984868),(149,23575750731575332173946886),(151,1585329197751713821),(153,4612100382582213328916),(155,126940605530679197676290068),(156,65289595146506343321641096),(157,1603421121427783787),(160,1044962122311262374),(161,616567892304085964603733999752),(169,210015244001311),(170,9298194941130742661178),(173,3088505),(175,115463853326510728799469599),(183,67102098324118111362678930),(185,1297054836638056472),(186,1039908020416364322709259640882),(191,121),(194,1008894837821505688),(197,112162736832672),(201,129758010237125),(202,71939794188730202393526444),(203,1008919577906888800),(207,15034097867),(211,71335294173751263377039523),(212,11275640994),(213,11544076450),(214,11544101029),(217,2089281327771039405301756061679620),(219,1612358492499599401),(221,32702359267591966461027046038783956510260336836612),(222,255039224581488759049312927748),(223,68312389428000567644946627),(224,10846928735012546469922),(225,14647174186978827886626),(231,1044962122311262411),(235,819750800968704162),(236,1035923583082487970),(241,3137595),(242,62129789821025),(243,1139547611097014425),(246,74962256325246109491970233),(247,1040455772025512107),(248,1053944575775580218),(249,9372026980363849695378),(260,6369414459848786694579663816376346),(262,188025011970070),(264,9335061410429848117417),(267,1058459173606678686),(272,68723436609561),(274,68727060529188),(275,927837192025522216),(276,8523751503),(277,227066064093308),(278,9335151503316069605562),(281,130853629165733),(283,139104932552872),(288,15906152610),(290,1139543212648267995),(293,115463336817676664395079716),(294,2287662008308016234534),(296,66524480421913),(306,69520835506150346849501336),(310,13577366650333440614441),(311,1369121227842879528),(312,33852800861986789043453958),(313,1369155862660481064),(314,120409073991827),(317,6912983095),(320,136904768643256),(323,1080961229026328744),(331,1148554260596351096),(337,1121530462130741401),(338,188022998654998),(357,51681073487897),(382,9150598473842404229288),(385,9372026982012914884704),(386,14130768972544727670843),(395,38365811928976055336003007255533581602121496788996),(402,1585335794821480525),(403,9187577554024525136041),(406,960756323050513458860092686340),(409,307032101584110996091390001156),(423,2535489386385262585722263803396100),(424,279808000370303285935342747654),(428,9298217482771802579103),(435,9335110971469111976123),(436,112162736783514),(437,1139513521807401114),(440,70730351792736862132076698),(442,842270997189165205),(443,1148544913539555523),(444,1671365),(455,13826056386),(456,15436669122),(457,131956429430990),(458,13826089159),(469,7584178235),(470,22013591569),(476,986399931912011934),(483,131952670662715),(487,68727597834337),(493,139104932954331),(496,1810629),(502,25233924137),(503,1657386792527847503),(504,210015244394575),(506,101167352062115),(519,323987199351478557092432730684129012899986),(523,180326417162248),(526,1085498367919390893),(532,123159329751244),(533,131955422773452),(534,8892402627797700952240),(537,14094897809208430526543),(548,188023401357403),(550,51681006379033),(554,208915598770253),(559,3137591),(560,8191345281054136459435),(562,1396146674501730329),(563,995415928333623469),(576,12765583799854018551837),(580,29319919374779631517433860),(587,4827787959671130974814731198939299),(590,136904768757913),(595,138553499295962),(597,23891632173),(599,76171219011323439695200432),(604,1657454962584436816),(609,188023401308239),(613,169328549060628),(617,1715933586945458268),(623,139653010940122),(625,139653010940079),(629,2832533601332428928029258531654884059262599330),(634,193520556802065),(635,106663500726323),(641,139104932995291),(643,66195846807381092649484442),(655,138554573168874),(667,208915598770267),(681,8781708649257691111597),(688,1630365194897940554),(691,68727060914268),(693,76473376692741807541674138),(695,195721459228708),(705,1657386792662163533),(714,991257),(717,846779545692692634),(725,5152348606011013414675093296734395),(726,8634085102639039438944),(728,846779546229678255),(729,76171182140350540895584410),(734,8633923006042031358106),(735,17113604190),(743,123157785346099),(744,132503769047200),(746,17114734827),(757,140203504943311),(760,17114652847),(764,41875550227431368666520384672533561490),(766,127006143865001),(778,231464245330046),(788,3538994),(819,139104932815035),(822,8634080632029593223327),(833,8781713157805590405283),(839,140203907596463),(841,14351864145614343290884),(842,884756),(843,14499438098204019703812),(844,1080967826297438376),(845,14647012050793696116740),(846,14794631044877875544068),(848,102816619479190),(849,1661881595122647120),(850,25233924151),(851,3547433),(852,856711333598889031927948083291),(854,14315015698961427202052),(855,14499483139698522718212),(856,8670956106328527184019),(857,112162870960284),(858,752167665607172152),(859,14351918195407746891782),(860,1720444883556900943),(861,14610172612439680614406),(862,28253585433),(863,3473458),(864,3448882),(865,169328817659929),(866,162731479343121),(867,1582161660512826952449269436645382),(868,71032693937112161206247611),(870,3514649),(871,3547417),(872,572019282264465449),(873,3219739),(874,231455587180585),(875,3506226),(876,1135026961388634207),(879,3252519),(881,3449129),(882,3481897),(884,22951878678),(885,3186987),(886,3219755),(887,1121528813467279513),(891,3416373),(892,3449141),(893,1585336894333091920),(894,139104597401825),(895,3547445),(896,227065191194718),(898,132503769030816),(899,563009331009093652),(900,1400689309207945241),(901,3547447),(902,3383611),(903,3416379),(905,3547451),(906,9335124487216131555484),(907,991287),(908,23891779661),(909,563016481123041336),(910,106663500726277),(911,3383643),(912,3514711),(913,3514715),(914,3416411),(917,3449161),(918,3481929),(919,3514697),(920,3187019),(921,7158165463548002844818),(922,25502392365),(924,71032693937112161206247610),(925,3449173),(927,2793522),(929,999920078253678739),(931,463901000940683289),(933,106663500726289),(935,981891382267494490),(936,873800593164091450),(938,873790697559441448),(939,136905372737705),(940,1135029166586421395),(944,279807093454717276362448961568),(945,3514721),(946,873787398353469464),(948,66527701696553),(949,3449189),(950,6174670918),(953,9371765701207992795190),(955,76171182140350540895723674),(956,69825901346895),(957,3383659),(958,3416427),(960,2973746),(961,1121530463808970935),(962,1062952328142102692),(963,1053948976305422442),(964,2271904730338006148787891343589382),(969,102816686727334),(970,1121523865060974745),(971,7382818866),(972,1144020968852832382),(973,1062978719441445059),(974,1008912980031717472),(975,1135013769598091388),(976,873798394140835894),(979,572023679236948024),(980,12684951717),(983,1071985919098699949),(986,1711436585126076507),(987,8302039256294403408024),(991,8302007711304393064584),(992,7158066364011812626543),(993,76171182144862937689981130),(998,14130485216627722174506),(999,8781690634857503539346),(1000,1582203750474310256350054534135812),(1001,108314378879131),(1002,188022998556742),(1003,17114194091),(1004,9187491959788853690504),(1005,8120926228),(1006,1148547113099509926),(1008,8389533793),(1010,22952271951),(1012,14462675240287337824262),(1014,69825297080375),(1016,66524480462884),(1018,1008927823371681944),(1020,188022797033503),(1022,8892402629997261234383),(1024,9187564039926436839577),(1026,842274297670394025),(1028,2793513),(1029,208915598368813),(1030,113261375971486),(1031,2686993),(1032,62129319977052),(1033,589330491430581521023703023778),(1034,67707889552622769098694749),(1036,8781713157805590323373),(1038,72544330885527005354639528),(1040,981884784526180375),(1041,118479416146543790858043398),(1042,96768365953177),(1043,70730351788228314702299290),(1044,27717001295),(1046,8634112177563251892320),(1048,1071984270166769859),(1050,1121530462734835865),(1052,122605748281490),(1053,9187577554574884921497),(1054,9371954918369550155922),(1058,9150409311109021220904),(1060,1103481972586381366),(1062,8781690634858308944030),(1064,1035941175671111782),(1066,981897980142665818),(1068,127008827916394),(1070,102266125508775),(1072,1013431976714698909),(1074,103366643867818),(1076,196829695950951),(1078,1062978718233223331),(1080,1071983718196175011),(1085,1585320401322893343),(1147,4612194984565418999900),(1148,8120631346),(1149,3121509),(1150,136905574064281),(1151,14462598659850004201478),(1152,9335174019113974988987),(1153,1720444884026351671),(1154,139104127639708),(1156,3375225),(1157,66528037658727),(1158,3383607),(1159,1541626551262151142884897198227460),(1160,8707921669112951423148),(1161,1612350796187099174),(1162,1582216129875072045039775274549252),(1163,8781708649255677542556),(1164,1139541013624758459),(1165,139103053766828),(1166,24092852294),(1167,409620),(1168,753700),(1169,1099007517198532786),(1170,34088887443481),(1171,2809948),(1172,8120926233),(1173,1544788004811014176),(1174,93695551328666912121307177),(1175,1013431976446263449),(1176,3481957),(1177,884786),(1178,127005875388585),(1179,3481959),(1180,8892389116999288766630),(1181,8389599339),(1182,140203907596495),(1183,846779546028318874),(1184,139104597156043),(1185,1139531664621789354),(1186,1540357528880922682),(1187,1121530463204933817),(1188,1720444882952609847),(1190,14020660531783250452540),(1191,126038708035597594008600683),(1192,1085496718316355754),(1193,1085495069048692899),(1194,1630365194897940522),(1195,1071985917487964323),(1196,8120631351),(1197,3383655),(1198,1085494518957334697),(1199,1387177408666730532),(1200,22012354565),(1201,1121530463808970968),(1202,544968544220545065),(1204,3383346),(1206,572015983461122098),(1207,138549740404795),(1208,196835533447247),(1209,136905573990583),(1210,139104060407987),(1211,27649843256),(1212,1135035763991068765),(1213,207266465562715),(1214,136905574121655),(1215,139104932921527),(1216,3416100),(1217,8120631301),(1218,196821105041487),(1219,4464621033075992297528),(1220,1697919189308276784),(1221,8121073767),(1222,3383679),(1223,3137913),(1224,486421748863352873),(1225,3416405),(1226,9298240005718076809340),(1227,59485244988610499076119070828811911172),(1228,51683220971545),(1229,30789681315860),(1230,2924885),(1231,7248240676),(1232,3514709),(1233,8120623109),(1234,25703686200),(1235,16980213949),(1236,569483248557709473859642834972),(1237,102265856147481),(1238,9187564043772244574344),(1239,8670969634171383210138),(1240,210015244632155),(1241,495452587550982185),(1242,2785285),(1243,23575750731575332442406918),(1244,3416445),(1245,3121529),(1246,563016480049299512),(1247,17114734823),(1248,136905574195369),(1249,136905574113449),(1250,4685981960860928294960),(1251,102816686727318),(1252,132503500562592),(1253,1085496718383702087),(1254,1720444884227645487),(1255,139100771770522),(1256,123156577640507),(1257,9408924958364316131486),(1258,3449209),(1259,210015244181535),(1260,1139544862318100641),(1261,3416421),(1262,572023680512278584),(1263,23019331640),(1264,14094897809208430420000),(1265,2891897),(1266,9187518980837935972488),(1267,38387453493361539474391072),(1268,3137657),(1269,140203236507855),(1270,210015244525630),(1271,103366643867802),(1272,8781695141208057634985),(1273,1612358493171146790),(1274,9371981919625544007806),(1275,1612358493171146822),(1276,3383355),(1277,25569230873),(1278,138549740634236),(1279,139104396091548),(1280,1711499812279394396),(1281,12986944728738600034325),(1282,62129588101161),(1283,1720444883556876367),(1285,208915598811228),(1286,2891868),(1287,8781713157803040268458),(1288,2785501),(1289,1558298803558899738),(1290,1013432526403297454),(1291,1414199006632304666),(1292,8486331036854822174870),(1293,208915598811196),(1294,24025874535),(1295,71334925383002021839847620),(1296,193137688850243785514731831302),(1297,886435798775290912924251447392),(1298,1535789601850638428),(1299,3383639),(1300,3449175),(1301,6912983090),(1302,230905831325788),(1303,8389402701),(1304,140203907703006),(1305,210564866080828),(1306,255037108223340089959562477572),(1307,1860056472475123774),(1308,115460680734267066616119355),(1309,3088725),(1310,128651249950725),(1311,1720444883153936439),(1312,1040455772024987687),(1313,8302007703607811686536),(1314,3473529),(1315,3448953),(1316,69827109306430),(1317,3407993),(1319,139104932946139),(1320,991252),(1321,136901748514982),(1322,132503769120937),(1323,4746633559433165637925957889417362),(1324,14020606462192798892090),(1325,1085495067438309552),(1326,103365905473687),(1327,131405465313438),(1328,139104597410011),(1329,139104597278877),(1330,1810482),(1331,126455112728678),(1332,8892375605649106927791),(1333,1067481769648562348),(1334,100617260703910),(1335,100617260621977),(1336,70126220762173494508462216),(1337,101166882226237),(1338,139104932921560),(1339,884828),(1340,68727597793340),(1341,8389492828),(1342,8389484636),(1343,1387141673934725145),(1344,842270998061670554),(1345,414361955399401497),(1346,25502392349),(1347,25233924121),(1348,208915598762076),(1349,884761),(1350,22952075358),(1351,1148554810620690556),(1352,1878132998223560763),(1353,22817767449),(1354,1135020367473262716),(1355,136901815566489),(1356,1535796199658586172),(1357,2916393),(1358,3416114),(1359,3416123),(1360,3088443),(1361,991291),(1362,3088434),(1363,140195316719719),(1364,23891681387),(1365,8855364992571938938989),(1366,188021186420761),(1367,2785305),(1368,25300942951),(1369,255039224765956199786408443908),(1370,62129319977054),(1371,1396146674501730326),(1372,9408956492909703970936),(1373,623994324130717185557332091084),(1374,270248416993755156),(1375,1387138925155614745),(1376,25234448505),(1377,22012256264),(1378,1612358492768493606),(1379,17114685615),(1380,1657393389933174832),(1381,1657386792662171745),(1382,1607853793696514108),(1383,210015244632161),(1384,102265856917562),(1385,76775977109572728529871017),(1386,28253716516),(1387,11437233557518980341782),(1389,1080995317913796767),(1390,196821105074279),(1391,136901681266739),(1392,7248166953),(1393,22953320470),(1394,70730351788226115544768659),(1395,409636),(1396,579387977797812130688010534940),(1397,1071983718196240547),(1398,24026931303),(1399,8121057316),(1400,3481969),(1401,75264118615558319829631126),(1402,1103512766361591983),(1403,28253585428),(1404,1387141673934684185),(1405,188180185373013794954013704196),(1406,991268),(1407,1220644),(1408,6308806706),(1409,1121528264248836281),(1410,139649252048988),(1411,71032693937112161206100140),(1412,1139543212782231701),(1413,32989107339305),(1414,1076488967493869762),(1415,1720444884228071518),(1416,1004406083547381919),(1417,572007736318287897),(1418,193520556793936),(1419,66526762172438),(1420,188022797033497),(1421,1387139474911469593),(1422,508965588677738555),(1423,6308986950),(1424,6912983132),(1425,9298167941526634250437),(1426,1085495068377850032),(1427,3416156),(1428,3088476),(1429,14832050232),(1430,123159933067357),(1431,3449191),(1432,113261375897751),(1433,1585329197751713884),(1434,1387139474911428633),(1435,230905965559902),(1436,68726725287986),(1437,1711436585461702753),(1438,102265051635863),(1439,128654135984234),(1441,23891640361),(1442,2089071),(1443,9298217481122535137439),(1444,1080966173539803194),(1445,3121505),(1446,563016481123303480),(1447,209465488818270),(1448,3137905),(1449,1085498367650930864),(1450,563016481458847800),(1451,8892393620598446194864),(1452,71939794188730202527850650),(1453,22952468574),(1454,208915598639163),(1455,136901480022176),(1456,138553499295917),(1457,188029844250718),(1458,9187577558973267247257),(1459,195720653922345),(1460,1711436585461702748),(1461,572023680311025758),(1462,67103463608383188885553298),(1463,60480052510790),(1464,7382818910),(1465,66526762287160),(1466,102265856147493),(1467,991324),(1468,2793783),(1469,69826371108934),(1470,69826572509278),(1471,572019282264465502),(1472,8781695141208057520291),(1473,68726725247026),(1475,132507057873052),(1476,9372081028507381448758),(1477,140203907670238),(1478,616567892341155118427871305886),(1479,131955422773451),(1480,1013431426220523696),(1481,8117553791813754970268),(1482,8855473066866287550488),(1483,1720563082667474975),(1484,1657393389933281360),(1485,1891580569482674205),(1486,9187491958689677648008),(1487,7584178268),(1488,1099002567986733239),(1489,139104597278907),(1490,4612194985665668808784),(1491,8389533788),(1492,12483739699),(1493,753705),(1494,17114734767),(1495,753714),(1497,127005875265686),(1498,196820165550183),(1499,13577366650333441122384),(1500,1121520012542263444),(1501,139103322218668),(1502,131957099831405),(1503,66527366463510),(1504,1121530463204933849),(1505,131957302050973),(1506,139104932954332),(1507,11585127268431583174682),(1508,1040432681274720425),(1509,4612194985665668710460),(1510,4612194985665668546608),(1511,8302034752695648379030),(1512,123156108107928),(1513,129205234262179),(1514,8120582185),(1515,9187577558973267320985),(1516,103366643736739),(1517,1144042955796766823),(1519,139104060137651),(1520,123707676033181),(1521,122607895969951),(1522,136905574121696),(1523,1711436585461702716),(1524,11363613217159536590877),(1525,1071985919434211494),(1526,15386354534256239312900),(1527,1720444883153903647),(1528,884791),(1529,208915598680093),(1530,17114710111),(1531,17114603739),(1532,1067481766225600674),(1533,1139539910891815085),(1534,8892402629447102578844),(1535,8855265913381076664480),(1536,1004406083547447455),(1537,846779546229547167),(1538,12349317275),(1539,1860056472676556894),(1540,8855256894083166879804),(1541,139104597401820),(1542,1062978720179642575),(1543,13577312605488510902349),(1544,139104932954299),(1545,1085497268139319472),(1546,1085495068512084144),(1547,846777896827855001),(1548,1139544862318485692),(1549,1117016417545978064),(1550,210015244476478),(1551,1139544861244612795),(1552,136904298692761),(1553,562167573919715776909369589954830655422470),(1554,67103463590368790980288686),(1555,115461271264297046370148446),(1556,1144042956669296749),(1558,8634085152667758051421),(1559,130857655820451),(1560,8892402629444485013660),(1563,69826236997735),(1564,8818561578617231671459),(1565,9408848385625510125724),(1566,1053942376752324662),(1567,1540282754305286169),(1568,12618608874397388030046),(1569,9150593986731625611357),(1570,11437260581316170539046),(1571,139653010899039),(1572,100066833408057),(1573,8120746006),(1574,8120655928),(1575,991282),(1576,483353),(1577,1121530463204597913),(1578,2891826),(1580,3137586),(1581,139650460008569),(1582,22817808461),(1583,186923487027225),(1584,423388948615020570),(1585,3448924),(1586,188022796804115),(1587,6510305330),(1588,1144046255204180060),(1590,193520556818449),(1591,3121244),(1592,15121510078609214046209153087049875460),(1593,1121520017173348505),(1594,1720444883825385569),(1595,1121530463808970936),(1596,21103076649220553042591711637287256068),(1597,1044962122311155878),(1598,11437553315291949621270),(1599,1008927827197264061),(1600,1697910392141611088),(1601,13208440772759499759657),(1602,8818115693112499880028),(1603,22817808475),(1604,572017632124321842),(1605,14499577742229806120964),(1606,14093884491596361588791),(1607,1085496718383702214),(1609,180325276000281),(1610,119857573224594),(1612,122608164405407),(1613,4685968442362243244082),(1614,285878490688016073626736040033316445072090396727754756),(1615,1139544862318354619),(1616,36572293709856089513017386),(1617,1135039063399334109),(1618,22817808413),(1619,1135039063399309484),(1620,139104597270685),(1621,103915862605979),(1622,1071986469458731178),(1623,932356736383549611),(1624,14966907074),(1625,8781695141208057634991),(1626,1076480721626194084),(1627,999920078253867035),(1628,483348),(1629,414364154825424916),(1630,100617260753065),(1631,1103504516601798815),(1633,8389402683),(1634,100617059377312),(1635,9150639029325103300719),(1636,22817767443),(1637,115464517409327620523630617),(1638,8523669583),(1639,66524480495657),(1640,2809911),(1641,1139543212849496237),(1642,1117005968963780728),(1643,846779546632339631),(1644,1121531012356432031),(1645,990912328639266975),(1646,1099002568590680211),(1647,1099007515789025443),(1648,93696436758871651297673241),(1649,6308683801),(1650,8080624277068138659990),(1651,1540332239912845406),(1652,208915598811195),(1653,75264672225069206941171920),(1654,3448940),(1655,911215751445781187544700256296),(1656,1103514415629033647),(1657,76775645036653652596973747),(1658,927837191354384408),(1659,3121467),(1660,25703719025),(1661,194072191795292),(1662,1121528813467713689),(1663,208915598811181),(1664,1711436585461309485),(1665,1039986903416344969216453115908),(1666,195720653676585),(1667,66528037658680),(1668,409641),(1669,483369),(1670,8120631337),(1671,991273),(1672,1720444884228071486),(1673,2801671),(1674,1720444884227596335),(1675,9371765728147973849148),(1676,202317723713553),(1677,66499000662536631381966994),(1678,3448868),(1679,1663175),(1680,62129588027433),(1681,231454781825065),(1682,3416089),(1683,1085497268072218793),(1684,3448887),(1685,7382859879),(1686,16645005437),(1687,69827377897575),(1688,188025011920918),(1689,927841590474686518),(1690,17114554527),(1691,8523323606392395554974),(1692,8781695141208057569449),(1693,102816283992218),(1694,3416119),(1695,3121260),(1696,2066283061725316169748),(1697,1657439569421647980),(1699,196819964190787),(1700,195721458982953),(1701,22818037837),(1702,70729060331475776753123482),(1703,117572721930475793989894150),(1704,136904768422067),(1705,581901641568073349944506171554),(1706,7248552027),(1707,230905831325756),(1708,17114685671),(1709,9335137999664885547210),(1710,6174425113),(1711,7158178974346079551542),(1712,1134999473396588652),(1713,8191345281054136459418),(1714,115463853326510728799469615),(1715,8302034752696185479340),(1716,927837192025522328),(1717,208915598770235),(1719,1711554783766872093),(1720,1080995314088116392),(1721,7584178226),(1722,62129588101175),(1723,139100771729578),(1725,589329584920792334980951113890),(1726,1630372891680661546),(1727,3691323417),(1728,9335137999664952705249),(1729,22818037857),(1730,1612349146651156559),(1731,186925366075412),(1732,208915598630972),(1733,842270998262907031),(1734,69519986937908557700677782),(1735,1013413282063917209),(1736,1013413282533736601),(1739,335892),(1740,1139544862318403771),(1743,139104932921528),(1744,335897),(1746,1117015867520909405),(1748,27984699413),(1750,76473598080719780161757392),(1751,886441843551989962457528729658),(1753,1085498367919587497),(1754,6936818044912346136743),(1755,228704727261209),(1756,1085470876638748832),(1757,279253966913945625),(1758,563009331008970777),(1759,2924887),(1760,1148541614870200496),(1763,9187550532427431878822),(1764,71032693923596414051778719),(1767,119860459299015),(1768,927843789497942074),(1769,71335294344902343740719266),(1770,572025880273756166),(1772,9408767319732370260118),(1773,12684927138),(1774,8781695141206715383966),(1776,63473212942080005790860637184259653638),(1777,69826371182683),(1778,145655974592827369775372087065332959723524),(1779,139101912670395),(1780,13691756731),(1781,170156637581812646928428209682656945815556),(1782,6510305360),(1783,8781708649256550088871),(1786,8523224525002509721750),(1788,123709890977964),(1789,102816619372694),(1790,1121517816941871273),(1791,1080961228892078247),(1792,7969822194543677874326),(1793,14027382978),(1794,1878069771338784859),(1796,1076489519061254295),(1797,1144027566728003710),(1798,139104060408012),(1799,1040432131183288470),(1800,72241878051680066983215262),(1802,828762947891486873),(1803,114857324944418279247003774),(1804,100616455266454),(1805,14351828114618972332050),(1807,563009331210444826),(1809,1040456320707346486),(1811,9335137990317962649783),(1812,101166815191200),(1814,138552223965370),(1816,1135033564565127261),(1817,842270998262964375),(1820,1103508914581135510),(1822,120410684539039),(1823,1139544861982818491),(1824,1117024660258422892),(1826,139104060407995),(1827,1531363526316114045),(1828,572023680713711713),(1829,69826572542049),(1830,195721459228713),(1833,1099005316765728931),(1834,1144046261780742239),(1837,1144052858850607199),(1840,100617260679225),(1841,195728774594685),(1843,230905965428798),(1844,8191345281054673428652),(1846,140203907571919),(1850,138554573144173),(1851,112162736890010),(1852,8302025745497400500383),(1853,1414199006632304682),(1856,9372081032906099441784),(1857,873798943896707223),(1858,1711499815500619836),(1859,120410684645538),(1860,14315236402282276978692),(1862,1144052859925168254),(1863,120410684907682),(1865,9298212981914779746415),(1868,594267438519785093171243270164),(1869,1144040757645918316),(1871,1144014369366941753),(1875,14093884488297558556734),(1876,12618410716013783662650),(1877,9372063014105919062136),(1878,628946084140266739667870007454),(1883,837753097467387927),(1884,66524480495641),(1888,102816351060133),(1889,1603421122233090161),(1890,8707921672961711890605),(1891,71939388288306286689861830),(1892,1080992568865448047),(1893,1085498367919390895),(1896,9297996782744386895935),(1899,1085497268072218799),(1900,1540369626461864030),(1902,572023680512303160),(1906,186933889400956),(1907,100065759666233),(1908,1062978719843958959),(1910,589329282504779927391449628818),(1911,1116992771199557683),(1914,193529079644177),(1916,108207494967686874387972134),(1917,196819494035497),(1918,576935675425598079446434365588),(1924,13577366650333441122352),(1925,4259929638372363518329334689455885696635027460),(1926,1144050659827318879),(1927,1135030263882686522),(1928,24025817095),(1929,106663500800151),(1930,8855491099959246184554),(1931,1080966176425631856),(1933,927842690590425246),(1936,1135039062526001245),(1937,1040432681274720431),(1938,76776087785532469634416786),(1939,8228234261203881705642),(1940,129205166956698),(1941,186934023618686),(1942,9372081028500267327595),(1943,628946084140266739667064602770),(1944,62129588068393),(1945,1116999371491393682),(1946,138549740404773),(1947,1040455773703495846),(1948,9150639002939575582780),(1949,27985420365),(1950,71334925378498971968291012),(1952,873787397950611513),(1955,1540359730857066590),(1957,1139547610761887932),(1958,8633895965198249607228),(1959,1612358492499599398),(1960,76171182081783400881848414),(1963,1144037463138041952),(1967,27985920182),(1970,8265015132419829768285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a34fce111dd9 0x1aca3c8cc2f0bd2 0x444237831907ce 0x17d46b18461196a) (w 0x3cbc0148637081e 0x1512359c0a319e6 0x17d23d8c54f0396 0x20ae2a2854104c6)) (q (w 0x1a7a420c0110bf1 0x3cc008800f0076 0x1e2483c759168e 0x1d0c2f38073185e) (w 0x226c6d088869297 0x10bc1dc847092cf 0x328a1dcc07f00fa 0x2e8a4b5cc0d06ce))) (q (q (w 0x1cc2fc4a098c72 0x45c50487430146 0x147c3c24a4d88e6 0xcd43d883191d82) (w 0x11845048e6906de 0x233c06588e688c3 0x17c02081ac8f63 0x118479783c31a6e)) (q (w 0x11cc08b8a4d1d5a 0x11863a180a308e2 0x2d1c21785f90145 0x17e62308a090e86) (w 0x1d0c1c9838f0d65 0x147c230842f0c5a 0x1522230ca090bf2 0x2bac2a78de91b6a)))) (q (q (q (w 0x102c0e783af080e 0x34fc4a645f980fe 0x1ace4ca8e750646 0xf9c20284010a91) (w 0x2f6418c820f00c2 0x33cc74680290d66 0x11d40888a090a3e 0x252c1dc8f2f0bf2)) (q (w 0x28c3a185ab08c2 0x18e44e18236880b 0x328c079884088c3 0x28c2308759168e) (w 0x9e40fb45ab880a 0x26522fcc2f70396 0x39d423d8e8d14f6 0x16ac0518461080a))) (q (q (w 0x7ce0f980a28b57 0x2c8c0dfc38d037d 0x7cc0518e8f1e5e 0x252e3598e8c9083) (w 0x1fd24a6c46117b2 0xa1c4a58361152e 0x21044a681410a9e 0x16ac03e807f12d6)) (q (w 0x1d640f9840516c2 0x327a0f9c0a308c2 0x3a1c4d744058c72 0x2e1c42687cf0222) (w 0x1d645a389070ba6 0x34c1b7803a8b57 0x1fd62388473022e 0x210601c803b0a89))))) (q (q (q (q (w 0x4413e85df0859 0x10bc3fa8b6114ae 0x28c2a585ab1082 0x5ba2d5c4050eb2) (w 0x25f432982f906aa 0x3c08b80070636 0x152c2d5829f12a6 0x1e20287590146)) (q (w 0x122c25d8c850a8d 0x1e7401c803b0f3e 0x145c28c88590f32 0xd4c140847082df) (w 0x37a430e862507ca 0xe34200807917b2 0x17740a081cf0a82 0x28c2a5816f000e))) (q (q (w 0x1e0f984050eb2 0x5be21784311081 0x7ce21784311e5d 0x255a041c08315c9) (w 0x1d0a140c3bd0bce 0x307a041c1190106 0x17a43e143558c72 0x1d6442083bf0022)) (q (w 0x28c0b786c906b2 0xd62202c00706aa 0xefc3e1435986aa 0x13c07945ab8f9e) (w 0x1ac63a186b1001a 0x17a47048bb91ad1 0xd6435880bd0b56 0xd543648b0700b6)))) (q (q (q (w 0x28c202854f000e 0x16ae5ce8d6886b3 0x1d47438045006e 0x153c1ac842f0862) (w 0xd6600380a3080a 0xd641aa8b470f21 0x6a21acc0a3000e 0x147c3c28de91bfa)) (q (w 0xdbc24c8df9184a 0x20ac041803b0fea 0x1c1aa80a302de 0x24fc275440586b2) (w 0x11e4239836f1bf2 0x45c73b80831e5e 0x17c3c283351d5a 0x20c0d48f2f1ace))) (q (q (w 0x28c202851f0a9e 0x7cc003835506b2 0x7f20f9c3590146 0x6b4202c2f70086) (w 0x97418c823f093a 0x85469b829f092e 0x209c08b800f03a2 0x8fc66b41d1802e)) (q (w 0x153c32581ad835a 0x45c0078d3703a2 0xd640518e53104e 0x7cc14f8017000e) (w 0xa7c0c7831883a3 0x1ec2fa840e831f 0x8fe14f80170026 0x8fc69b87a9031d)))))) (q (q (q (q (q (w 0x74431689c3071e 0x28c1ac81f3002e 0x84c2d08574831f 0x7446b3838e83a3) (w 0x7462a585d3191e 0xc640f9c62f0ca1 0x9dc534820b0a02 0x29745e742778a96)) (q (w 0x37a414182770022 0x21043fa8d670932 0x7442a5816f0106 0x7460518007031e) (w 0x9de1c78a810a89 0xa7c4a9800f022e 0x63c2a581d1002e 0x37e4238418f8146))) (q (q (w 0x179c2a98e8f03a3 0x1b021acc281077a 0xab63b58527055a 0x1e41c6837906e5) (w 0x11c423c84990232 0xde674780a3039e 0x64c0df87591e5d 0xd5474783790a3e)) (q (w 0x28c003818f06b2 0x11c41ff8cea86f3 0x11ec53d89fc871b 0x73c24e81c708e2) (w 0xd641bc8e750282 0x1c051818f06aa 0x22046d08894881f 0x37a41078318892f)))) (q (q (q (w 0xde414f84991bf2 0x394c207838d000e 0xa7c0c780070146 0x287c030438d86f2) (w 0xc6c107811108de 0x287a207c29f0632 0x119c6fc446f875e 0x11bc6f4840e88cf)) (q (w 0xe34014851f08ce 0xd641aa8379002e 0xd660518007031e 0x37e4238862d021d) (w 0x73c312861d047a 0xd642a585dd084a 0x43e00380a3031e 0xd540c7c75900f1))) (q (q (w 0x58424a891486b3 0x2e9c11485830492 0x3c24136867f161e 0x1f044a7878d0f8a) (w 0xac3a587990eaa 0x216400c879f0e3a 0x18ac4e183590106 0x145428c85170c62)) (q (w 0x1c1aa80a3021e 0x1dc03a8d6884db 0x111c4e0818f0106 0x1454136854b0ca2) (w 0x18ac31885170a32 0x28c0038355021e 0x97c1308542800f 0x97412d85428107))))) (q (q (q (q (w 0x28540068840821f 0xefc01d418f89aa 0x17a410c857b04ea 0xd566a6832084db) (w 0x11b41df87770a0d 0x3cc2f482190af6 0xde61c7887086b3 0x85600782150641)) (q (w 0xe3620684110a81 0x3a143d98c07167d 0x345c60485f913fa 0xc4c31b8e390356) (w 0x37a419a849908ee 0x127441c84b10646 0x28c0418275000e 0xc6427e81f28627))) (q (q (w 0x13941b7831306c2 0x9d408780d30076 0x1c1c68ead0106 0x1043d441f38146) (w 0x5c14f8d370632 0x3ab4041827503e6 0x7ce0518007071a 0x20c0f986351e4d)) (q (w 0x1c051838d1d5a 0x11b41d9836883e7 0x3d32189c1ef06e6 0xc8c1338d17138a) (w 0x2e7424b8cd706c6 0x12c431b8d1b0c96 0x7cc73a854f008a 0x28c00384d11d5a)))) (q (q (q (w 0x2cfc4e28966866b 0x2e741b0849704ce 0x13fc19a82991956 0x11dc088806107ce) (w 0x54189853f06de 0x39d42a780450962 0x3ab40f9851f0326 0x37e4051800709a2)) (q (w 0xe3c0f782748627 0x3ab43c283131e5e 0x6a428f800709a2 0x6a605181f30a9e) (w 0x75a0f7c1bf09c9 0x138c3598f3713de 0x3cbc08c8e8d09ca 0x153c00381a903de))) (q (q (w 0x28c0f9851f0326 0x3ab40d68d368353 0x1acc6da41ad853e 0x3cdc26881d31d1a) (w 0x394c32581ad00fe 0x153c00381a9053e 0xc7a0d4c0a303e6 0x3cdc26881911296)) (q (w 0x10c42358f2f042a 0x28c0d48635085e 0x6a60518461000e 0x1e44268826d031d) (w 0x2e720d6c4d101a6 0x20345988d691c32 0x6b42a78359008a 0x6b60518a4f09a2))))))) (q (q (q (q (q (q (w 0xd720f7c38d09c9 0x20742d982ed062a 0x30342a981d70af6 0x153c79b84090822) (w 0x2e920f9ca4f06b2 0x122c55580190842 0x2a54008800d0b6a 0xd640f98197109a)) (q (w 0x6a452781ad03de 0x3a0d6c0a3000e 0x28c1ac81ad0502 0x6b60d48a4f000e) (w 0x270c74380350b55 0x28c2688b8d042a 0x10c421786350c5a 0xa0427241ef88d6))) (q (q (w 0x10bc21881ef107a 0x1c05181a9035a 0x6b6118821e8353 0x1ec4a58b1106c2) (w 0x6a4230816709aa 0x8fa0f7c0a3000e 0x7bc03e8017071e 0x23da0f7c1a90146)) (q (w 0x235c47788f50b1a 0x32fc5d041f396f6 0x28cc33e421585da 0xdcc1f08cda847f) (w 0x289421b426d877e 0xc4e47688d50503 0x8fc46b828111dd 0xc8c66d847b0626)))) (q (q (q (w 0x2c460085710166 0x9b403a82a104ea 0x5b425885410b6a 0x7bc79480a308c2) (w 0x1c0d484d5022e 0x15cc2da81f284eb 0x336c23d8b61194e 0x9d41bd838f06de)) (q (w 0x118426a807d0962 0x1c0d481ef0146 0x34ec3258bfe83e7 0x329c2b942758c6e) (w 0x9b466d853b16c2 0x9d4150883d077e 0x135403d81f30a9e 0x3ca4051846102ce))) (q (q (w 0x1c0d4811703de 0x45c0f78f291c7a 0x13fc0c541678352 0x177c13e8a6916a6) (w 0x6a4007818e8353 0x152c1c684e5071a 0x63e051800702ce 0x18bc0f7cbc112c5)) (q (w 0x75c2a185d306aa 0xd520f9c54b002e 0x9b603d80750542 0xe34136829f04ed) (w 0x152c569821503e6 0x1ec00384d5022e 0x7ce0518167031e 0x7cc2e98f291af5))))) (q (q (q (q (w 0x2b4c08b807b042a 0x135405181670a96 0x7ba0f9c007031e 0x63c26a81f30c5a) (w 0x1c05181670a96 0x2c646df8aa882cf 0x216471180190eca 0x2c20c7c5190a2e)) (q (w 0x3540c7811906ea 0x2e344e18045173a 0x18ac00384b109a2 0x28c0b386330c62) (w 0x20f408c835481ab 0x145c319800709c6 0x3540b385150a32 0x6a43db40d58146))) (q (q (w 0x1c32884471382 0x3542a581670c56 0x59c3158be50146 0x1e05180d50a96) (w 0x1454003811704d9 0x28c0b385170a32 0x122c2698b68800f 0x3400c8787152a)) (q (w 0x12c426d8197001e 0x17c45fb83771ab2 0x1c05186670d16 0x59e2ed8ddc81ab) (w 0x3542a58bad1cda 0x1c69a80070146 0x151c28a85f481ab 0xec01c80771082)))) (q (q (q (w 0x63e2f4857a8073 0x153c1788d511791 0x73c1b780d28353 0x34e1c780d283df) (w 0x11e20f9c5e91a71 0x59a10ac38d039e 0xbb450c41678a96 0x136c26e801084db)) (q (w 0x9de29c82d084eb 0x20c2140c29b1ca5 0x161447842d186de 0x6fc008431391ca) (w 0x146403a43158a2e 0x3bec44943358a2e 0x2b6c348435991b2 0xdde0d7853086eb))) (q (q (w 0x103e28b851900ed 0x119e4768329116d 0x2332235c6c5108d 0x118c1b5446d951a) (w 0x2d9c447436b9236 0xb544504463919e 0x2a740d781bd0512 0x233477c838b0712)) (q (w 0x1a84454446f8182 0x244c06081af037a 0x1ffc3a287750882 0x2dbc1c4838b10ce) (w 0x25c44cb44798b6e 0x2bba24cc8b3113a 0x6ec51a85910336 0x3261c480c9018e)))))) (q (q (q (q (q (w 0x66e4b88ab31225 0x22c20ddc44d1105 0x36c4db44e393f2 0x1f5c4a144eb82a2) (w 0x12621b5c33906d6 0x289c4fc88b30712 0x2b402783608933 0xb4c5308ca91876)) (q (w 0x339452f825d0c5e 0x137426d86891bb2 0xdac24c404f86d6 0x2b62f880c1009e) (w 0x3242468a03086d 0x2364452897118ba 0x1eac49b80ad119e 0x344c3d28993136a))) (q (q (w 0x1eb43b18ef5087e 0x289c22080c1009e 0x12c4123863f0f46 0x2a4445b40ad8be2) (w 0x3041b5804f015a 0x1e943d18a270882 0x13e25885f10c7e 0x2b646f819b1155)) (q (w 0x244c05681af0d41 0x26e42378b3b11be 0x2b60608993136a 0x26e41158b3b09c5) (w 0x110421f8ef5015a 0x1eb449b8a270ec6 0x18fc3d287ab0f46 0xe2c0a8812a815b)))) (q (q (q (w 0x110421f84ef01b6 0x264c5138763086e 0x18fc3d287a30f5a 0x20bc46788d912f2) (w 0x13ac27740ad815a 0x2e6c21b89710882 0x264c49b8a270ec6 0x1eac3d187ad13aa)) (q (w 0x23b446d863f0f4a 0x2b441988d11e42 0x17c412384b1009e 0x26e423c404f975a) (w 0x23c446988eb1676 0x1341b5829711ca 0x12c42f8804f11ba 0x1342f880a2809b))) (q (q (w 0x13e0a886c6809b 0x7ca026cac70099 0x1b1a056c5150a9e 0x153479940c9805e) (w 0x3c00685db1bba 0x1a242da81e481b7 0x1e1c06d80190257 0x3c406803b0fba)) (q (w 0x137426d8275001a 0x13426d84dd032e 0x2144258807081b7 0x136c26e8ab901b6) (w 0x28141134071809a 0x59c00c86391386 0x374440687dd0f0e 0xec03880a301aa))))) (q (q (q (q (w 0x1340078275001a 0x2e9a06dc4dd09b6 0x6406d8a951eca 0x3c03880a302ce) (w 0x13740268275001a 0xe3c2a4404d89b6 0x10bc1b78b6c80e3 0x136026868a81b7)) (q (w 0x5020b3c4bd0ff1 0x5ba0cdc519038e 0x2aa445a416f9702 0x8ae4fc8dd083e7) (w 0x9d6019802f1895 0x228214bc38b0fa9 0xa4c45a436b8e2e 0x6440eb446f914a))) (q (q (w 0x3404744832c88f3 0x2d846538910865b 0x12661498b82891b 0x13225ec1771049) (w 0x164c22a404d97ee 0x34007878688ab 0x90c1b044db8022 0x206430f44dd847a)) (q (w 0xb0c4b444e38b42 0x26343408a270882 0x13ae2dc85608587 0x243a280c2f70cb1) (w 0x234204cc0990262 0x12a2283c8c5054a 0x134272451f87ca 0x9fc0d544e189c2)))) (q (q (q (w 0x1382293c1fd03f6 0x73c1e1453982da 0x14ee31789348787 0x2eea29fc54f0ca5) (w 0xcee338866f0676 0x11f446a45538c72 0x18222b0cb2d1192 0x1b6c357859104d2)) (q (w 0x13cc0a889b702e6 0x1122134c421025e 0x3caa2b8c727144e 0x14940d1889b0dde) (w 0x2eea2c1c73b0ed6 0x1bf22d0c6730b4a 0x2aa447485ab8c72 0x321c46545b38ed6))) (q (q (w 0x17e639d852b0146 0x1aac19186c30039 0x10d423d8c8b1e96 0x201c2be858d11ea) (w 0x148437c873b10de 0x69444d89e5115a 0xf43b581990346 0x17e41cf88e10a4a)) (q (w 0x763b5872b0842 0x7446b85b31d85 0x259a00ec76b11de 0x160c00e403d893a) (w 0x221c0f388f48b07 0x10e421a80b70916 0x235c68e81a31136 0x185439d801d0b06)))))))) (q (q (q (q (q (q (q (w 0x11fc26987b4803b 0x23242c288c283cf 0x160e61488f489a7 0x31ea2d9cc3d1155) (w 0x10bc2188841038e 0x1e46ee45f98c62 0xcd628c8335081e 0x185647a84b71191)) (q (w 0x18c632f88fb1685 0x12cc456804d113d 0xaac54e464b8976 0x21ba333c9b91b12) (w 0x230a350c853009a 0x1aae02688c50baa 0x19521dcc4030771 0x122c47a46b18c72))) (q (q (w 0x12b60a584ac8d67 0x340c64e8ccb0d6d 0x1c52363c3251736 0x2c82364c05b0426) (w 0x89a36dc47d0966 0x18bc14489c11a12 0x3c00682ed0e66 0x6e412647338022)) (q (w 0x89c16c828b10a2 0x1ccc6998e0b068a 0x2cd411586f48e87 0x194c0d182f919ea) (w 0xb6414587430a96 0x1d443998d33044e 0x8ae0078011001a 0x6e4428854b0d3d)))) (q (q (q (w 0x257c37a890d188a 0x18ac31c8a950346 0x89c16c803b0456 0x340078751068a) (w 0x1ccc6998e0b0022 0x1a7e2a58c8e8457 0x35a45ce8c67032d 0x1ccc699828b006a)) (q (w 0x1cce0078011001a 0x8ae115800710aa 0x8ac3a1c5511359 0x44007800d006a) (w 0x1d0c399422b901a 0x44007800d006a 0x8ac0268855101a 0x1cce27b8a9c8457))) (q (q (w 0x3c923a8ccd11559 0xb4a3acc03914ea 0x1cec62f476585da 0x324c134820c8eef) (w 0x28a4578876318ba 0x1f243e5873b0e56 0x1f04114867d0f8e 0x1d3c0268e0b0976)) (q (w 0x1d2c38e802b1bda 0x4411580190842 0x136a015c00f001a 0x6440687dd1a42) (w 0x3c006803b0456 0x270a134c28b0022 0xac3aa80410c56 0xae007800d0022))))) (q (q (q (q (w 0x1a1c5e285b50971 0x13b423d88150f3e 0x1d245148af10ebe 0x13442a84b30892) (w 0x214421084e909c2 0x4411580190056 0x382a020c00f001a 0xac428804100ae)) (q (w 0x34008822b0032 0x35cc26d402b801e 0x6401d880d0fba 0x3c00680110456) (w 0x99417b85268077 0xd440684f70076 0xee008800f001a 0x2154020c4c516f9))) (q (q (w 0x8ac00c88510146 0x9960078011001a 0x3c0068e0b0072 0xea01cc22b0022) (w 0x2cc440680390eca 0xe60158197088e 0x10d201dc54f1ad1 0x1bf454a84b9890a)) (q (w 0x264c49b8bb509b6 0xe1455687450e92 0xb4c699803b10a2 0x2cc4406804d10aa) (w 0x111c67a822b0032 0x44006802b032e 0xe4324864f001e 0x382c01d82648033)))) (q (q (q (w 0x65c22380390032 0x4e401d40198056 0x3401a86b1004e 0x9e1158011001e) (w 0x9c17b82f91ad1 0x4411587590032 0x9e00c800f001a 0x127432c82f71ad1)) (q (w 0xee69287448073 0x8c67a87511a65 0x20342aa83851486 0xe411580351662) (w 0x44007800d10a2 0x9a43b287a0806b 0xe401a854f044e 0x20340068019004e))) (q (q (w 0x65c5988011001e 0x247429940198056 0xae48c85a0804f 0x4400687330f49) (w 0x6466a863f001e 0x3e23e8a82801b 0x19da008c9b709dd 0xac19d4019920a)) (q (w 0x6cc7a786ba8057 0xd614782910d36 0x281c2e683f90a65 0x4c411783328073) (w 0x1ed209cc2b9056a 0x2aa445241978b1a 0x8ae38f86a8844f 0x2b1c00684d70bd5)))))) (q (q (q (q (q (w 0x40c104426580b2 0x2722081c6ed0d2e 0x153c1e3420985ea 0x95c34042698a96) (w 0x2adc40d42b98cfa 0x374a017c02f0062 0xdb400b805f07c6 0xcce11882868063)) (q (w 0x2ff2075c0eb0085 0x145449c433b8a2a 0xf8e4d3835e86db 0xfe62ef85dd0019) (w 0x15cc30e836f1c05 0x18ac61485d3191e 0x152c2be82f90ca6 0x7342a6836c89b7))) (q (q (w 0x167c213861c89ef 0x16861e985728a67 0x322f5c5690a81 0x1d603a807900ee) (w 0x1de2a6828503ed 0x354a03cc5b911d5 0x7de28a800d03de 0x193e44f847d1141)) (q (w 0x1a1e218842f00e9 0x7a42a181410be9 0x363a0f4c35d04f2 0x12a603084a904fe) (w 0x23146c384851531 0x373c2f5469791da 0x204a2f5c51507b2 0x1a6e28a807f0bce)))) (q (q (q (w 0x21fa354c57f130d 0x22c238ec8870b72 0x166a399c8a11292 0x10bc4d7459b8436) (w 0x2542cc8dea8e93 0x24dc4c686610cc6 0x1eac3d189b91e76 0x334167474b8f4a)) (q (w 0x1d561458abe8e9f 0x2c4c23d8a091c61 0x24023acc0a31182 0xce46fe47659bd2) (w 0x3542538c1107ca 0x21d414586d6894f 0x15ae2b58b108f0b 0x26c23c3c28b175d))) (q (q (w 0x15fc34a47918b76 0x232a3ccc8ef11d2 0xba44e3479d88fa 0x15d420585788f3f) (w 0x936149824c8f43 0x336a3e0c6391069 0x176400647c99b92 0x146463d45d98bae)) (q (w 0xbbc70a47cb802e 0xa86150807485df 0x13823e7c4d90019 0x1a2456d87d58822) (w 0x135c3e747d78d16 0x2f1463f86708f9f 0xb7c0768b188fbb 0x147c33840ed818a))))) (q (q (q (q (w 0x14e450c42df8ce6 0x147e34485db0bc2 0x1a2426b825d0019 0x1a2a3fac68b00b2) (w 0x9f41b147f98f9e 0x143c65f866e901b 0xf8c25184270b4e 0xcfc6dc48138306)) (q (w 0xce4551888a902b 0xd3a40cc18306be 0x307415c83cb02b2 0x116422b86630cbe) (w 0x291c3a987b90f8e 0x135c446889b090a 0x109428784b109a2 0x22640c187df108e))) (q (q (w 0x1f7e0c18e008797 0x51c1a1cdfb0685 0xd8c11d804501e2 0xf2c00680cf06be) (w 0x51e0c1880d1032 0x52c1a1c23b0685 0x33c409835f06c6 0xf2e43981470306)) (q (w 0x21cc0c1834306c5 0xd7c43981470296 0x2eea0a5c8730306 0x12c449e4343902a) (w 0x28a469884411136 0xd7c1918d890f72 0xd0c44c8df9111a 0x204c14183629027)))) (q (q (q (w 0xf2c006814b0182 0x60c0a38343101a 0x1e4c445414790e6 0x1a2444d414b878e) (w 0x8ec6b88dff0296 0x51c0a5c36306be 0xa1a0a3c8730306 0xc6211dc2990b62)) (q (w 0xa641ad823b0462 0xb9c16e81468477 0x22420a3c2d71892 0x8ec44542879a5e) (w 0x198c5ae81710646 0x1ee43af847f09de 0x8ec3a78c948797 0x1f54344423b939e))) (q (q (w 0x204e3458a6f0b63 0x48c44583390475 0x291c1e588991026 0x8ee447888d0966) (w 0x104427081770295 0x222c091868b0d12 0x22520a5c23b0532 0x8ee0a3888f079e)) (q (w 0xf2e5e9879b1e81 0x392444943cf920a 0x204e026889b112a 0x204c5fd891b079d) (w 0xce44e781110232 0x222c14c823b1132 0xb5c0a5804d0246 0x223c17388731892))))))) (q (q (q (q (q (q (w 0x205c6ea414b828e 0x389c44c889b111e 0x48c4458c490296 0x13ba11dc147009a) (w 0x332422082b9009e 0x28a44c688290ec6 0x1ee43d987bd0e76 0x211c40b848b0cc6)) (q (w 0x1614449404f8976 0xce40278898879f 0x222c17382dd0646 0x223c026889b0246) (w 0x74c10f404f828e 0x224a3decf23059a 0x27fc5c388991276 0x226c5b588909027))) (q (q (w 0xee43104815809a 0x3d0401b83150326 0xa0c107800d07f2 0x224c40a8f230f7a) (w 0x44408b88130796 0x8ec02789ef0632 0xb5c14c84bb0296 0x226c62481231116)) (q (w 0x1d3c0a3888f009a 0x134091888b0532 0xb9c4398c4905ae 0x3040464037828e) (w 0x21cc01b888d1bf6 0x51c4478c4905ce 0x1a2c5d6851e806f 0x52c01b888b0246)))) (q (q (q (w 0xde0a38c4905ae 0x187a027cbad0ff1 0x2c92046c26304b6 0x269c31c865306a6) (w 0x51e31c866f0ce2 0x3a9a0a5c4c51181 0x1d6443e420f868a 0x96e14688bc8477)) (q (w 0xc5645187731141 0x194c2d48a6b128d 0xee60a3859d0c72 0xf2e00684e10d1d) (w 0x22c445784b304f5 0x2c403a44e19166 0x147e56e88928163 0x3a310c28d1115))) (q (q (w 0xee4531400f8346 0x51e31c814713fe 0x22d444980ed10fd 0x35fc43c43b9914a) (w 0xa0c5ab468f911a 0x1a3e347889e8e9f 0x1d664448da110e9 0x1a243058a650cdd)) (q (w 0x1dce14581470c72 0x1c0a3deca8d1121 0x15f449948139a7a 0x1f4240bcc11102b) (w 0x10fc0da81b1018e 0x1fcc47081670fca 0xb6449682c5058e 0xeb423687bd1a26))))) (q (q (q (q (w 0x2a7414587290e8a 0xd1427040c78516 0x59c51588e082cf 0x204c2a880c682cf) (w 0xa2c3b9881702ce 0x31e0a3854b0a06 0xd641078a9b1121 0x1dd43e289311b5e)) (q (w 0x1bf44fa8a9d0d7e 0x154431c8817018e 0x51c2a587730516 0x19bc5d48a64818f) (w 0x8dc31c86890c16 0x14e20b3c1470aa2 0x1a24027826d0bc2 0x15445d681670d16))) (q (q (w 0x28620b3c1470a96 0xb4a0d8c00d019e 0x6d6131880d01d2 0x6d450c80e906c5) (w 0x152c17685510c22 0x18e44b981470896 0x50c5848364836b 0xbb42a880450c72)) (q (w 0x27fc0be81470c2e 0x50e31c89730896 0x1f741ee8ecb1431 0x154431c81430cde) (w 0xbb428181470a96 0x2b7c5804143836a 0xdec1c8801703b2 0x269c30d89410826)))) (q (q (q (w 0x154411b835f06c6 0x20340a3854b0c72 0x33c406800d05da 0x112c0da814301d2) (w 0x25cc0b38c4709be 0x3a628182ed0c72 0x269c0a1c9d906c9 0x269a0dac5a70c2e)) (q (w 0x19bc074820f8946 0x51c31c81b50ce2 0x302c51140e985da 0x2ebc3ba847b08fa) (w 0x140c3478639153a 0x152c0b3896701d2 0x1d6414581470aa2 0x9b607481470aa2))) (q (q (w 0x19bc23d80c70629 0x9b417c8c47036a 0x152c07485030c72 0x1f7a063c167028e) (w 0x2e742238cfd02da 0x51c2a8804505f2 0x1d620dac0c701d2 0x147c26283b91906)) (q (w 0x2abc439426d94ce 0x259c136868e858b 0x2ea454e8775036a 0x3a40638d990dfa) (w 0x152c2a8863902ce 0x932063c503028e 0xa3436b40e9868a 0x59e1d28de4828f)))))) (q (q (q (q (q (w 0x230444f87471119 0x18d449a41b590f2 0x9b64e18966849b 0xb1e242858d0c61) (w 0x31c46887c1114d 0xcf4054811c862b 0x376413088650642 0x1a242088adb0be6)) (q (w 0x1d921acc2990d16 0xbec29f439187ca 0x1ec20781ee874b 0x7be20585f5161a) (w 0x7bc16883350785 0x16bc121867283df 0xf6c063863907b2 0x145c28c80748487))) (q (q (w 0x23bc690889a85a3 0x30e41bc433591d2 0x10bc11687b709a2 0x2ea4499422d8c6e) (w 0x8b4225897306f3 0x1ea431b842f00ea 0x15f45e186731726 0x90c16883db1386)) (q (w 0x28c02680070c72 0x9dc4be422d818e 0x2cf431b837905da 0x269c4a084771726) (w 0xf6c2be8bc30ce6 0x28c02680070c72 0x8b42188243818e 0x22f46ba88ac845b)))) (q (q (q (w 0xde213bc8e911de 0x13400383db0afa 0xf0e6b988ee86f3 0xf664538e4b1141) (w 0xa4c4588e4b116d 0xb32205c46f07b2 0x10bc218807503a6 0xde417980a30c6a)) (q (w 0x2292116c243045a 0x8f41ae424387b2 0x246c17c83db134e 0x222a1bcc22d093e) (w 0xcd40918f151a42 0xf666ae8880866b 0x2ea41ec8ba90669 0x8f44e1835d05da))) (q (q (w 0x1c31c83db134e 0x11ec06380a3009a 0x8b424f849b1236 0x28e4458422d86f2) (w 0x1ecc4c684bb0606 0x22aa19ace5b0cc2 0x3aa47428885089a 0x1f1c3e28a291372)) (q (w 0xcd673a8335184e 0x22b447a86b30931 0x39d419a88d7117a 0x1341d981ee866b) (w 0x17d412e840483df 0x153c0cd81c70a86 0xb4403a804d0146 0x3c3c6ae419b8146))))) (q (q (q (q (w 0x2ea419a832910ee 0xbc429d8326866b 0x112c4ca833506f3 0x13405180071d1a) (w 0x1f4c23a4335845a 0x17d403e81bf07c2 0xb440268007142a 0x28c2a781ef085e)) (q (w 0x72c0878404837f 0xcd4168854f037e 0x7a2087c0a30336 0x7a62a781bf9bb6) (w 0x7fc0e8c27f03a1 0xbdc021842f03d2 0x43c6e381cb142a 0x13419a801705a2))) (q (q (w 0x28c2a7819b03de 0x73c08a80d2821f 0x542a781d108e6 0x34e13f8df90862) (w 0x34c1c68cb11055 0x18ac2a78015009a 0x153c32c844b1386 0x34e17b810f0146)) (q (w 0x7fa08ac29d1269 0x270c021862b037e 0x13406982f70a9e 0x34e08780130146) (w 0x279453882390355 0x6c3ab844a821f 0x822069c0d30337 0x11cc4ae8a5b0236)))) (q (q (q (w 0x2b4c2fc862b08e2 0x1c4e08285095e 0x153c24e82fb009a 0xc14481411b8146) (w 0x3c8478785b9037f 0x90c1bd87b11706 0x39d44f8882b0816 0x1f42fa8e8d132a)) (q (w 0x6fc46741cb80f6 0x2ce418188b111a2 0x31ea0dfc40b0486 0x73408a854501b6) (w 0x39d40df40db8a9e 0x36a08ace8d132a 0x7340e5814109ca 0x1341168007022a))) (q (q (w 0x383a06dc0a30a9e 0x36c31982d1019a 0x12740268007022a 0x34c08d80a30a9e) (w 0x192c45040cd845a 0x153c178810e81a7 0x6ac02f8b5681b7 0x1f2c293410f8482)) (q (w 0x23342d688d6822b 0x6ae06685548283 0x238a0dfcd29114d 0x234423f8d5914fa) (w 0x1fe20e5c04d118a 0x72e0e581d18be2 0x3c6a0f4c28b15c1 0x1a2429e85ef1c2a))))))))) (q (q (q (q (q (q (q (q (w 0x229c1498bae83df 0x22dc468847d03de 0x17c411b81d11b3e 0x23b431c83a505f2) (w 0x72e02688c50396 0x8e61168c671189 0xdec1d08def0a91 0x1a1421f84570b6a)) (q (w 0x1cdc4c68a270e3e 0x293c23d88c5086a 0xd1411c85151816 0x90631c88b70526) (w 0x11ec21a899d1685 0x18e46088ba30afa 0x225447782410487 0x39544688639074a))) (q (q (w 0x72c17c86b1088e 0x275c15c80108483 0x2634414875d1736 0x12ec39b89930e76) (w 0x23447908d830023 0x365a168c8ed1066 0xc1602287d90166 0xb4424e854f112a)) (q (w 0x23bc06c82f90482 0x2482120c8a70396 0xa3411c8c0b08f6 0xc540d18243116e) (w 0x18e41d28895057a 0x21ec1a742398482 0x1a0415c83250cc6 0x1cec4c6875d0f72)))) (q (q (q (w 0x122c6c187371326 0x202444a42438976 0x90c46888350a76 0x23bc15e823911da) (w 0x9043fd88630396 0x23140038f1685a3 0x14ec1688435090a 0x23b412188d1106a)) (q (w 0x1fec12082bd0472 0x1e0e588ef10c6 0x1a2426c84d714bd 0x9c20e5c7930d16) (w 0x77c0af81b70072 0x1b8438187750f8a 0x13446240398372 0x8e63338436836f))) (q (q (w 0x28c46288ed090a 0x23ba120c993000e 0x2a3403784b110d2 0x236c12087450eea) (w 0x1be00380a3118a 0x1bc31c800716c9 0x111c36d88d080df 0x236c05188c500de)) (q (w 0x4d42774007800e 0x17c40f7406f825a 0x12cc0db8e54825b 0x8f4030413589d2) (w 0xf941af835d028a 0x51619c8ba30ce2 0x32542d183670f35 0xfd40548075043e))))) (q (q (q (q (w 0x1840a2862b138e 0xd7c60283330462 0x273c19c8cd706ba 0xa7c15040a99aee) (w 0x6de6fc87c8828b 0x22f44438dbd1135 0x337466f807483df 0x90635988d6847b)) (q (w 0x3da138ca8d1881 0x2c4a07bc0b30182 0x1c2444242a1890a 0x24e46488ab0126) (w 0x2352168c0071101 0x34218ac8c90966 0x4c08e40d18026 0x47600a811c8027))) (q (q (w 0x1d200ac0150179 0x46403a40bd853a 0x2ee05d80748233 0x1d2089c11300e9) (w 0xa6c05e4075821a 0x436527822c817b 0x357a14ec5d30675 0xa4c6704335857a)) (q (w 0x6ae0d580208527 0x26219dc16b06e9 0x5c0fb4099803e 0xd3e026835883ef) (w 0xd6646a842111d9 0xd9e6b58cf71cf5 0x4e21bac0c7116d 0x276c68287e7109e)))) (q (q (q (w 0xa2c32087a50dee 0x2dd431c88b905ca 0x276c29188bb03b6 0x76c5ba86410f4a) (w 0x22ec31c88b905ca 0x26046d484388273 0x5fc45c43b39326 0xf6e45d863907b3)) (q (w 0x34b211cc9930471 0x13ba1f2c3db0c7a 0x5ca202c4c102a6 0x289c673415382a6) (w 0x18bc549873705da 0x264c6c141738976 0xb3c060820d0e8a 0x18bc0b9887705e6))) (q (q (w 0x3c3c458889d117a 0xf6c32d83e51172 0x1a2466c87d482e7 0x22e444e81730d16) (w 0x2dd4490417387ca 0x2e9c45b420d8dde 0x18e445d8173041a 0x66e0cd8ad0841b)) (q (w 0x2a4c39d87b914b2 0x18e445d820d10ee 0xbcc2238658841b 0x14ec0b9854b15a2) (w 0x22ec24288af0146 0x2921edc89d0c72 0x11407d8513171e 0x111c639818309a2)))))) (q (q (q (q (q (w 0xbb456880a58c5a 0x22bc051853b07b6 0x2274106847b090a 0x3ee31c88bb02e6) (w 0x275a0b9cf3b1e15 0x2ea4627420d931a 0x27ac02c8dd087b7 0x15fc69543e58f9e)) (q (w 0x13c45b85b70817 0xf961f288b51166 0x103e0c182eb06c5 0xf942f88aa71165) (w 0xf9645a804f116e 0x12142dd83751175 0x22f42628b2116e2 0x12c44a24375915e))) (q (q (w 0x1cdc45a8a271462 0x121453b84350b0a 0x28c45780c71176 0x10be23e88108827) (w 0x121453b44319162 0x10c2237cb4908db 0x29dc2bf88b504ca 0x22c42d583e48863)) (q (w 0x11bc45d843108fa 0x22bc4598413116e 0xdd445943e58146 0x1f1a1bac0a307ca) (w 0xf9623e879118c6 0x1122209c10d115d 0x2b42218c4b31256 0x11be24e865905ee)))) (q (q (q (w 0x12661ba89c31355 0x2b4408a81af1a81 0xb6c06284990c9a 0x10c1ba889d1752) (w 0x25f224cc877016e 0x111c24c82bd01f6 0x139a237c8b108de 0x1954052816d0806)) (q (w 0xbe40e880f90a26 0x2962238c730306 0x152c2a7804515a2 0x22c423d837508de) (w 0x11f42098f0e88df 0x8f2209c46f09d2 0x1e1c07d423d8a2a 0x11be20982f90ca6))) (q (q (w 0x66e0cd83750a96 0x62435d81dd0385 0x1ba407280e30eaa 0x1b3c37f8ab715ae) (w 0x1cdc3a0890d144e 0x2ea405b82db1526 0xdd4295884f103e 0x21dc75b82bd0826)) (q (w 0x12ec45e40e388de 0x104c59984b10d16 0x66c45b89930eba 0x22ec09c86fc81cb) (w 0x7cc07288b1174e 0x104c21a873d1262 0x153c445819b116e 0x1bea071c37501c6))))) (q (q (q (q (w 0x108421a89930eba 0xa6c02180da81cb 0x153c29d89351076 0x227441a8ad08273) (w 0x22d20e1c13901c6 0x104c1ba8d59173e 0xdd20eec19b116e 0x38c07d889d0386)) (q (w 0x38c07288b081c7 0x22f40cd88b70826 0x2ea447c40e383ba 0x3ee0c1820881cb) (w 0x36ca0cdccbd0ff1 0x138c42e41c38a9a 0x7762e9862b06da 0xb741988be91379))) (q (q (w 0xa2c0af41f38516 0x26ec542420985ba 0x38c1ec43758c7e 0x281c2e68d8487b3) (w 0x3c4c0b4811c8827 0x11bc0b4801288df 0x18742018b8a88df 0x1f3c34644038bb6)) (q (w 0x12be2c2887e8933 0x138644c82e31109 0x138425782e3079d 0x138e2b08b2089c3) (w 0x268421c82a70d7d 0x3cd4292876f1262 0x13962428baa854f 0xb9418980a309a6)))) (q (q (q (w 0x32281c2a7079e 0x187465985410802 0x18ac3178a6f07f2 0xc4c281854b18ee) (w 0x15f416c82e50b66 0xf3c27082d71cea 0x133c5cb42a7854e 0x217c0b988d889c3)) (q (w 0x1384281c5850b32 0x1f5434545199052 0x1614467451f8d12 0x1846fc88608a4f) (w 0x155679e841d0a8b 0x15122d6c4bb0a4d 0x3b1c268841d075e 0x166457443af884a))) (q (q (w 0x1fdc18b45458b0a 0x5745df85850b32 0x27545de85fb0a8a 0x263433e82b90d02) (w 0x54a18bc6430f46 0x1a7420b86dd01ba 0xe043fb84450b32 0x124418b85c913c2)) (q (w 0x19f451387ab0e5a 0x1d8c77a87a3131a 0x16b432183d10f5a 0x374219831681bb) (w 0x1d8c77a8b9b064a 0x1e8c3d689d5131a 0x3762d685270c86 0x2e6a0a9c9e30865))))))) (q (q (q (q (q (q (w 0xc9443d8545148e 0x1a0415c815313c6 0x54e4f485ad0a4e 0x187a18bc3dd0851) (w 0xe061fc800d04fa 0x38a1e8c3f90ffa 0x35406683dd8246 0x121411c4417809a)) (q (w 0x17362c288d88b5f 0x142a2f7c48516ed 0x33c0b283d3089e 0x37e45d98e7906e2) (w 0xa6408b8d3b06aa 0xdc64bd864682cb 0x142e1e78da1095d 0x4522f9cd0b079d))) (q (q (w 0x73417782e90086 0x59445a85f30a9a 0x19f429384d30962 0x1e8c4c68acf1362) (w 0x16d418985850c7e 0x160c1fc85df0bba 0x59632d8bbd0bb6 0x152c3ab849d0a15)) (q (w 0x5e407c45df977a 0x142c067844705e6 0x5941fc81a9008a 0x8e426945f3977a) (w 0x149c32d84170916 0x16d42938acf0f8a 0x59432d85db0b06 0x15120b2c5f3177a)))) (q (q (q (w 0x7342a342398572 0x59434445478a9a 0x151c28b80ae8be7 0x2be2a68009050a) (w 0x1b944c681a30495 0x92e32087ab0f46 0x342ef8a6f0895 0x18ac31785410802)) (q (w 0xbb44be861d0cb2 0x5945de857d0a96 0x145c12583128a2f 0xf3c2f98583048e) (w 0x2ef40b280af054e 0x1512125c65b0afa 0x1e8c51387e506ea 0x17cc2c185970c82))) (q (q (w 0x2ef40b280af054e 0x92e125865b0afa 0x25f428b862f1e45 0xdd65de854b05da) (w 0x145e4c68a2709c1 0xc4c320824b0f46 0x160c05782a706ea 0x15f432d81650be6)) (q (w 0x1bdc0f940af977a 0x62a0b2c6410f4a 0x172425788b50306 0x9f44a489dd1996) (w 0x1e8c4c687ab0e5a 0x15142668bbd0c82 0x275c76b842702ca 0x16cc2cb857d01ba))))) (q (q (q (q (w 0x263412383cf015e 0x153415386410f46 0x1b1a06ec65b177a 0x12fc4b089dd0b32) (w 0x1cb44ea806700d2 0x1d8c3d1898d0f56 0x1902034c6410f5a 0x2ea455241659902)) (q (w 0x92e4df8bbc848f 0x196c12580dd0b05 0x92e1458d6481bb 0x10941d784070aa9) (w 0xebe26284d286eb 0x49c22c44078cb6 0x1514243c487137a 0x101c15c8681069a))) (q (q (w 0x16cc2cb84990b06 0x26343d28725015e 0xa9c06e86410f46 0xfa432d84d30a9a) (w 0x8e2203cbbd0bba 0x160a11cc59717de 0x2e6c11c8547937e 0x26344ea80af0b66)) (q (w 0xa9c32083e90f46 0x149c32d8bbd0a9a 0x2e2c2c14239880e 0x149c11c84b1096e) (w 0x196c2698bbd080e 0x92c0f985448473 0x12c45c585830992 0x1bdc05785b30b2e)))) (q (q (q (w 0x1e8c486898d0f4a 0x2ef42a682a70c82 0x340a7865b09a6 0xe5a0f9c0dd0472) (w 0x121c2a283f107f6 0x1c942cb82b913ba 0x26343d5872d0f4a 0x153415386410f46)) (q (w 0x53c32d84d3177a 0x7cc06e8239001a 0x7ce5de865b0a8e 0x149c1b78a151849) (w 0x1a431981450a92 0xc8c2a2831b1b6a 0x1f408b8f390662 0x2434125863d0b2e))) (q (q (w 0x1a041a689dd0b6a 0x1e8c4c6894903e2 0xf3c15380dd0c82 0x2bc2d98bbd0a9a) (w 0x7cc32d804d0b06 0x341f4878880d3 0x17ec417885f00d2 0x2774486824b0a56)) (q (w 0x1e8c4c68681069a 0x153415380dd0c82 0x7cc0268583177a 0x161432d80af0b66) (w 0xcc4266854480d3 0x18f42cb814f1e72 0x7cc02685830496 0x19043d1898d121a)))))) (q (q (q (q (q (w 0x16cc5de854d054e 0x1614034865b015e 0x341ba85ac8473 0x1a4258823907f2) (w 0x7cc02681930b06 0x196c5de857d01ba 0x30fc2cc8c9c80d3 0xbc636854507f6)) (q (w 0x8343b18b9b0572 0x27544c6890d144e 0x268c32187a30f5a 0x149c2cb85ad1dba) (w 0x196c2d982dd0b06 0x1a41e8802f815e 0x376026857d177a 0x160a0c9c4030701))) (q (q (w 0x134c23f819302a6 0x196c1e8852701ba 0x3760348bbd0afa 0xbe33c84e9005d) (w 0x11fc153841502c9 0x134c6d9861d0962 0xbc2c1804d1716 0x1a45de857d0cb6)) (q (w 0x54e26c8b8a805f 0x7c46f481090b79 0x160c1258de1068a 0x1e8c4c6890d02a6) (w 0x184417885f0c82 0xa9c21382830b0a 0x149c6d9861d0c3e 0x2ef42fd857d005e)))) (q (q (q (w 0x196c05785b30a56 0x3740a7807b00d2 0x184c213818a805f 0x4c42a2415382f6) (w 0x37e42698d870992 0x189c23d82830cc6 0x12c41a581530a1e 0x240c33e867f03e2)) (q (w 0x1e8c4c989b9131a 0x165c2be865b0f4a 0x5ec5de85b5029e 0x1a405785b30d4a) (w 0xbc2ed858301ba 0x1512034c65b177a 0x19fc25f834b17e6 0x1e8c4dc898d0cfa))) (q (q (w 0x18fc0a785970f4a 0x16d406e80af0b66 0x2ef401785db0b06 0xbe03485270cb6) (w 0xca405789250b65 0x127425740698cb6 0xd14661852700d2 0x2bc2d986890b06)) (q (w 0x196c01783130a96 0x152c24e4069977a 0x196c0178313177a 0x4c639f8d8681bb) (w 0xa2c06e84af016e 0x2bc2d980d509a6 0xbc189806901c6 0x37b426940698cb6))))) (q (q (q (q (w 0x10540348527082e 0xc4c2a5857d0c3a 0x1a632d8bbd005e 0x16d454e87c51361) (w 0xa2c03485db0b06 0x2bc2d98bbd09a6 0x35407140dd8cb6 0xbc189890302cb)) (q (w 0x1a42ed85830b6a 0x196c05785b3177a 0x2c6c1e7406981ba 0x1be406e80cd054e) (w 0xc4c14580690f8e 0x196c05785b3005e 0x12bc24e841680d3 0xc4c2a580dd00d2))) (q (q (w 0xbe32d8bbd005e 0x10ec39e89311cc5 0x1bbc02287d90166 0x17bc269406985f2) (w 0x48428c40af8cb6 0x143c213806104ea 0x1e9451e8bbd1bf2 0x289c4c687ab126e)) (q (w 0x160c017863f0f46 0x376057804d0cb6 0x7c420789030b65 0xa0c30f818b0b6a) (w 0x160c01080dd00be 0x1e8c4c680af009a 0xbc2be865b0c7e 0x3760c18bbd0c7a)))) (q (q (q (w 0x18fc30f87010f45 0x13442c1800d04fa 0x196c026802109aa 0x2ef431e802f0afa) (w 0x2be06e80af0962 0x12bc191828b04a1 0xd8c17485b3015e 0x2ef4142865b06c2)) (q (w 0x841b884d281bb 0x15f431186270b6a 0x196c2c1863d005e 0x1732090cbbd050a) (w 0xba44024193805e 0xd341a485b303e2 0x160c0c98a3d0e96 0x1fc42d941f18cb6))) (q (q (w 0x7e40fe819905d2 0x7ce142857d011a 0x134c3a581f100a9 0x28f45de81f30042) (w 0x64c2098f110c7a 0x196c2c187a3131a 0x1563d58937005e 0x140c17482090b65)) (q (w 0x154191833106ba 0x3c44209858510be 0x1e8c49b898d121a 0x3432387a50f56) (w 0x28f409084250086 0x160c0578193005e 0x5ec5de82850cb6 0x2bc25782e701ba)))))))) (q (q (q (q (q (q (w 0x37620a8c9280ab 0x155c06e8aed0c39 0x12bc5de863d0afa 0x64c39683cf015e) (w 0xa9c32087ab126e 0x15602a802f0cb6 0x2bc25784851251 0x196c02a804d09a6)) (q (w 0x1ab41838e1a80ab 0x2a7422c8151013a 0x110403784ef09ea 0x1d8c331822f0e4a) (w 0x1e8c3d689b9144e 0x165c31f806f8f4a 0x134269847f147a 0x2be02a85270cb6))) (q (q (w 0x1be259847f00dd 0x376340815d177d 0x64c31f87a3131a 0x26343d28a3d0a06) (w 0x1eac49b8f110f46 0x27545cd8583005e 0x196c02a85270c7e 0x24dc2c189850326)) (q (w 0x64c32d863f0f56 0x262c0c940af815e 0x15142488d6e8243 0x165c2c180950982) (w 0x24dc3d289b91326 0x18fc3d1898d0f56 0x64c32d80550a4e 0x2be057812107fa)))) (q (q (q (w 0x2bc026806f09a5 0x196c02a85270c7e 0x1a2a02aca3d0b2e 0x28c1d7406f8962) (w 0xc4c017806f0b06 0x2ef2057c65b00aa 0x28c269848500d2 0x196c02a8313005e)) (q (w 0x1a43ab850a80d3 0x196c02a8313177a 0x16d420a89e680d3 0x27246d9862702e2) (w 0x4862a882f7050a 0x149c0908bab079d 0x2bc5de857d00d2 0xbc05184d3090a))) (q (q (w 0x1a632d80550626 0x5ac579827b0b65 0x1a2c2f083cb0a72 0x330c0718689175a) (w 0x2bc5de819309d2 0xc4c0348583005e 0x149a017c65b00aa 0x1a42c1802f009e)) (q (w 0x14b2017c65b177a 0x26c202ac53104aa 0xf1c071406996a2 0x48605b8878815f) (w 0x2d7c1388f5f0e89 0x12c43e784fd04ba 0x74422386890d16 0xa646c58dd882a3))))) (q (q (q (q (w 0x1c84557878482e3 0x12c413887451326 0x135c13081710d16 0x13c3458adb0f9e) (w 0x9940a881d10d12 0x9840b84151888e 0xbcc26c87cf09ae 0x5c60e5868b0d12)) (q (w 0xc8c194831901c5 0x1f3c2f18b028327 0x54432a86510d12 0x89c0df41518d16) (w 0xa3414580e302e2 0x64c6ab876b0d82 0x17b42f18261005e 0x18bc547868b0f9e))) (q (q (w 0x5460e8868902a2 0x15d20b8c12302c9 0x64e31581dd0ba6 0xaa0dfc3290d85) (w 0x35413b402b8c72 0x20d44b341cb809a 0x23bc5ed88e10a9e 0x1efc059879883bb)) (q (w 0x3a340ee864912ce 0x2f6c470854f008a 0x16dc47341dd91de 0x39320f8c8df11da) (w 0x7ce0cb87b90ed6 0x3b240fccb4511dd 0x89e23f8ba683fb 0x23844608151105a)))) (q (q (q (w 0x5446168ba6845f 0x6ac11785b717b6 0x6ae0fe81f11d92 0x12e20f8cbdb11c1) (w 0x232c09d876f1342 0x16e423688c48277 0x116209dce750276 0x1f8445f41fd8e3e)) (q (w 0x4ee5a2813a845f 0x3cb40a88d5511a9 0x4ee73a813b1192 0x230c11cc485174d) (w 0x4ee09d88e711c6 0x33b463c84cf1ccd 0x34fc1968d010d6e 0x20bc5d38493092a))) (q (q (w 0x134474885f0fee 0x170c2e080d501c6 0x39d447188e711d2 0x262125c13b009a) (w 0x352c56186611016 0xa544d0872f0f76 0x1484499876f1262 0x16e443188330d2a)) (q (w 0x4ec0268f2d1cea 0x6ac2a78895007e 0xfe12585b905a2 0x4ec01f80d5116d) (w 0x72a01fc24b0b72 0x4ec026803f03ba 0x232c6aa8302807f 0x23bc2bf803f045a)))))) (q (q (q (w 0x3cc4477409991d2 0x226c09dc8ad11d2 0x6ae47781f10a9e 0x2640e5c7c112cd) (w 0x23bc0f8854f0356 0x2662da8689007e 0xb7a0d5c007092d 0xce432a8bc3088e)) (q (w 0x8b431c82f91822 0x224c6d0887f007e 0x3b242a781ab0b72 0x153c78a403f8132) (w 0xfc04c85b91d92 0x264764854f0356 0x23142dc88c2807f 0xee423d8a088133))) (w 0x1c7445284c51626 0x367c4be89c305f2 0x16e47648679007e 0x6ae11680990c72)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,136905305038960),(4,8892402627248079167657),(5,10403119255),(6,13825851550),(7,3579078208655425085465),(8,844313494799525030129968545798),(9,981874339568910491),(10,13087506581),(12,9335151508813493272732),(13,136905372663977),(14,28254912638),(16,136355080093915),(17,100616656699542),(18,71335294362929935181734050),(19,495452590168391718),(20,1614018),(21,1139547610694820027),(23,15704498285),(24,8670893063630996660410),(26,487305453014498292990443134969803402428420),(27,92367097372712),(28,566250962322759596926608412179355490615302),(29,2809881),(30,9372067513310117167230),(31,1121528264315969647),(32,69826572509275),(33,1245321),(34,1376393),(38,2089179),(39,17114734817),(40,589330490434425815846331203746),(41,2916589),(42,196819494158383),(43,69826572509281),(44,17114603679),(48,13691617436),(52,202868419051611),(54,14942214005766452543494),(55,2089055),(56,8781690634858309107878),(57,1058467972988494019),(58,873801142919995547),(59,8892371076208338976932),(60,9150665994297548857451),(64,136904634532059),(65,1044962122311000235),(70,1085497268139057319),(71,4685981958111276548134),(72,10940022933),(73,76170370235876478959976510),(74,1720571878760570927),(76,8855491117548680634458),(77,131949918642217),(80,15237235799160585879571),(81,16711991515),(82,5050914272351891026567005165789320),(83,572015983461122070),(84,9335133468024288764082),(85,66526627954708),(86,1121525515335098537),(87,1121528261094211711),(88,63475763668198435427893396),(93,873787398689071253),(94,13020618931),(95,10470228117),(97,4698030102),(99,16980582641),(100,193134968324319696343904960528),(101,572025879401340998),(102,136904902926505),(104,89620802109591),(105,123157516902454),(106,16711901371),(107,227057674887247),(109,9187518980837935956104),(110,14093884495994139951135),(113,16711630906),(114,102266796187704),(116,571989592027619366),(117,14563860617),(118,4685896365526483279897),(121,1062978720179380399),(123,7969822186295728988181),(125,132506252026009),(129,4382523843778236952872167506971780680318500868),(131,8389484589),(134,16980582619),(135,8892375601798668656802),(137,873801142920011931),(138,8560329682881567047816),(140,986394983572717723),(141,9298280541962678640793),(142,981891931754954907),(144,119856968712213),(145,139653010489403),(148,68726724984868),(149,140195316719713),(150,9408888943310991188121),(151,1585329197751713821),(152,68725584052244),(153,4612100382582213328916),(154,131948912320607),(155,126940605530679197676290068),(156,1121523315909255337),(157,9372026982010096435241),(160,9371999958216127406176),(161,9335151512109880639664),(162,13020651699),(163,3506235),(165,1035947769586303071),(168,17114800353),(169,8892407127548030836895),(170,9298194941130742661178),(173,3088505),(175,115463853326510728799469599),(178,16711901242),(179,17780270328602092265278209970992627716),(183,71939646596776410562060457),(184,1144051209583943848),(185,38094646352575030115476774174121510233378448785412),(186,1039908020416364322709259640882),(191,121),(194,1008894837821505688),(197,112162736832672),(199,8671010170415783207082),(201,74055598845018285201481914),(202,71939794188730202393526444),(203,1711436585461620827),(205,1148541612319981737),(207,15034097867),(211,71335294173751263377039523),(212,136904701305001),(213,76473745650166564609990767),(214,1053939631262097570),(216,69520835515162494309302425),(217,2089281327771039405301756061679620),(218,69521278228004816269557796),(219,8670983144970265133215),(221,9150269673680304300087),(222,255039224581488759049312927748),(223,1387177408666722329),(224,10846928735012546469922),(225,1085498367919579305),(229,76776124719550264182636670),(231,1044962122311262411),(232,17114652897),(235,819750800968704162),(236,1035923583082487970),(241,3137595),(242,62129789821025),(243,4612194984565418999899),(244,7248207913),(246,74962256325246109491970233),(247,76773652491012681285738604),(248,9371999958209550753903),(249,4612194984015663161385),(251,581901944684940443942466732190),(252,131949851967599),(254,1860038329325281306),(260,14094708658025691275295),(262,227057674412063),(263,139103322218685),(264,9335061410429848117417),(266,70126220951344472349335706),(267,1058459173606678686),(272,68723436609561),(274,68727060529188),(275,68727060832347),(276,8523751503),(277,1022595298863129988764430729307),(278,139104932937947),(279,1008926171687952474),(281,130853629165733),(283,139104932552872),(284,8389533787),(285,75264118615541274244857911),(286,73753146006658947686613175),(287,4686036005155095937084),(288,1144052858850623581),(289,4686035998005585379332),(290,1139543212648267995),(291,25301565622),(294,127007754477737),(301,139650460008499),(306,17114685665),(308,1121524415823077435),(310,9372067519907589455998),(311,1369121227842879528),(312,1540357528612962398),(313,1369155862660481064),(320,1099005316765769891),(323,8486258948471169884200),(329,11437553315291949621273),(331,188023401357391),(334,1085496718316355740),(336,572025878260146201),(337,1121530462130741401),(338,188022998654998),(342,28253716501),(348,210015244501039),(353,227057674731575),(354,186928252256296),(355,68727060783145),(357,51681073487897),(360,136905304703000),(367,9335151502766045102236),(375,824251651682721945),(382,9150598473842404229288),(386,9187491959789860364329),(393,1135043461243666541),(394,1135030266030424159),(395,123160135082190),(402,1585335794821480525),(403,9187577554024525136041),(409,1080961229026320552),(410,873801144329355414),(413,9408920470160737034395),(417,9335137992517120098464),(423,77078356133926475786576055),(424,279808000370303285935342747654),(426,8633918497494601580698),(428,1135039062526099537),(435,563009331210444842),(436,112162736783514),(437,123157517115488),(438,1085496718383702182),(440,572023680512254008),(443,196823789396038),(444,1121523315305275561),(454,1044962122311393487),(455,13826056386),(456,1139547610829004987),(457,131956429430990),(458,13826089159),(466,1121530463137374361),(469,7584178235),(470,22013591569),(473,417),(481,1144046255204032562),(483,131952670662715),(492,1523770),(493,12483739769),(494,1144051209583673512),(496,1810629),(497,139101912629408),(498,572019281996030043),(502,25233924137),(503,1657386792527847503),(504,210015244394575),(506,101167352062115),(508,132507192058014),(514,14094897809208430526495),(517,62129789821031),(519,123707340488857),(526,1085498367919390893),(532,123159329751244),(533,131955422773452),(534,8892402627797700952240),(535,62129319977051),(536,463924094107869216),(537,14094897809208430526543),(548,188023401357403),(550,51681006379033),(554,208915598811213),(559,3137591),(560,139104932913339),(561,13135135745950582972512),(562,1396146674501730329),(563,1135039059975864381),(565,162738995658769),(566,8389492827),(567,119857237680279),(572,819750801170038951),(576,12765583799854018551837),(580,29319919374779631517433860),(582,623994324019987178770394538170),(587,131952670867568),(588,140203706294446),(590,136904768757913),(595,1121519467350155433),(596,66801195232962088686289049),(597,23891632173),(598,1135028616763637949),(606,96768365944985),(609,188023401308239),(613,169328549060628),(621,628948804481615249477903294573),(622,15906218144),(623,139653010940122),(624,210029673177119),(625,1135030266030252126),(626,8389353513),(629,1630372891680661578),(634,193520556802065),(635,1085496718316200105),(640,136904768684201),(643,12618653933487835185174),(651,27717001247),(655,17114595486),(659,1053965466496508000),(665,8892402629447505420493),(667,208915598770267),(668,123160269275287),(669,134705678049449),(671,1121530463137497257),(681,1139547610761928891),(688,138553499271261),(691,68727060914268),(693,626469901867098513919182102682),(695,195721459228708),(696,180876575776859),(714,991257),(717,1058449279075770522),(720,8781713157805590585549),(725,139104932946145),(727,27985420379),(728,140202766753950),(735,17113604190),(743,123157785346099),(744,132503769047200),(746,17114734827),(748,132507192090782),(757,8744815164409612288203),(760,17114652847),(766,127006143865001),(778,9372081016405639307359),(784,102265856090152),(788,3538994),(807,1008926175512993846),(822,8634080632029593223327),(833,8781713157805590405283),(835,14698569890),(839,981884785600430170),(841,14351864145614343290884),(843,76171182054723317257437204),(844,1080967826297438376),(845,71032915230477703850590370),(847,1121528814138876102),(848,8456454161),(849,1661881595122647120),(851,3547433),(852,4464621033075925188664),(853,140195249602650),(854,14315015698961427202052),(855,14499483139698522718212),(856,139104932790456),(858,752167665607172152),(859,14351918195407746891782),(860,1720444883556900943),(861,14610172612439680614406),(862,28253585433),(863,3473458),(864,3448882),(866,162731479343121),(868,9335124487216131694765),(870,3514649),(872,572019282264465449),(873,3219739),(874,231455587180585),(875,3506226),(876,1135026961388634207),(879,3252519),(881,3449129),(882,3481897),(884,22951878678),(885,3186987),(886,3219755),(887,1121528813467279513),(891,3416373),(892,3449141),(894,139104597401825),(895,3547445),(896,227065191194718),(898,132503769030816),(899,563009331009093652),(901,3547447),(902,3383611),(903,3416379),(905,3547451),(906,9335124487216131555484),(907,991287),(908,23891779661),(909,563016481123041336),(910,9371999915327724838936),(911,3383643),(912,3514711),(913,3514715),(914,3416411),(917,3449161),(918,3481929),(919,3514697),(920,3187019),(921,115460680752311702836215902),(922,25502392365),(924,71032693937112161206247610),(925,3449173),(929,1121528809709158536),(932,1058467972921188506),(935,8892393620598446194861),(936,4698071065),(939,136905372737705),(940,100066833662006),(944,279807093454717276362448961568),(945,3514721),(948,66527701696553),(949,3449189),(950,6174670918),(955,231453707952153),(956,69825901346895),(957,3383659),(958,3416427),(960,2973746),(961,1121530463808970935),(963,753719),(969,102816686727334),(970,1121523865060974745),(971,7382818866),(974,1144034160576045149),(975,102816619503766),(976,1062978719843999914),(979,572023679236948024),(983,1071985919098699949),(986,1711436585126076507),(993,76171182144862937689981130),(997,127558852329635),(998,14130485216627722174506),(999,140202833862830),(1001,108314378879131),(1002,131406673731742),(1003,1148549862080168160),(1004,9187491959788853690504),(1005,8120926228),(1008,8389533793),(1012,14462675240287337824262),(1014,69825297080375),(1018,17114603697),(1020,17114603694),(1024,9187564039926436839577),(1030,132503500611744),(1031,2686993),(1032,62129319977052),(1034,1941554),(1038,72544330885527005354639528),(1040,981884784526180375),(1041,118479416146543790858043398),(1044,27717001295),(1050,1121530462734835865),(1058,9150409311109021220904),(1060,1103481972586381366),(1070,102266125508775),(1072,1013431976714698909),(1078,1062978718233223331),(1148,8120631346),(1150,136905574064281),(1151,14462598659850004201478),(1153,1720444884026351671),(1154,139104127639708),(1156,3375225),(1157,66528037658727),(1158,3383607),(1163,8781708649255677542556),(1164,1139541013624758459),(1165,139103053766828),(1167,409620),(1168,753700),(1169,1099007517198532786),(1170,34088887443481),(1171,2809948),(1172,8120926233),(1175,1013431976446263449),(1176,3481957),(1177,884786),(1178,127005875388585),(1179,3481959),(1188,1720444882952609847),(1192,1085496718316355754),(1194,1630365194897940522),(1195,1071985917487964323),(1196,8120631351),(1197,3383655),(1198,1085494518957334697),(1202,544968544220545065),(1203,139649252262014),(1204,3383346),(1206,572015983461122098),(1207,138549740404795),(1208,196835533447247),(1209,136905573990583),(1210,139104060407987),(1211,27649843256),(1212,1135035763991068765),(1215,139104932921527),(1217,8120631301),(1218,196821105041487),(1219,4464621033075992297528),(1220,1697919189308276784),(1222,3383679),(1223,3137913),(1224,486421748863352873),(1225,3416405),(1228,51683220971545),(1229,30789681315860),(1231,7248240676),(1232,3514709),(1234,25703686200),(1235,16980213949),(1236,569483248557709473859642834972),(1241,495452587550982185),(1243,23575750731575332442406918),(1244,3416445),(1247,17114734823),(1248,136905574195369),(1249,136905574113449),(1251,102816686727318),(1253,1085496718383702087),(1254,1720444884227645487),(1255,139100771770522),(1256,123156577640507),(1257,9408924958364316131486),(1258,3449209),(1259,210015244181535),(1261,3416421),(1263,23019331640),(1265,2891897),(1268,3137657),(1270,210015244525630),(1271,103366643867802),(1272,8781695141208057634985),(1273,1612358493171146790),(1275,1612358493171146822),(1276,3383355),(1277,25569230873),(1278,138549740634236),(1279,139104396091548),(1280,1711499812279394396),(1284,139104932823227),(1285,208915598811228),(1286,2891868),(1287,8781713157803040268458),(1288,2785501),(1289,1558298803558899738),(1291,1414199006632304666),(1293,208915598811196),(1294,24025874535),(1296,193137688850243785514731831302),(1298,1535789601850638428),(1299,3383639),(1300,3449175),(1301,6912983090),(1302,230905831325788),(1303,8389402701),(1306,255037108223340089959562477572),(1307,1860056472475123774),(1309,3088725),(1311,1720444883153936439),(1312,1040455772024987687),(1314,3473529),(1315,3448953),(1316,69827109306430),(1317,3407993),(1320,991252),(1321,136901748514982),(1322,132503769120937),(1329,139104597278877),(1330,1810482),(1334,100617260703910),(1335,100617260621977),(1337,101166882226237),(1339,884828),(1340,68727597793340),(1341,8389492828),(1342,8389484636),(1343,1387141673934725145),(1344,842270998061670554),(1345,414361955399401497),(1346,25502392349),(1347,25233924121),(1348,208915598762076),(1349,884761),(1350,22952075358),(1353,22817767449),(1357,2916393),(1358,3416114),(1359,3416123),(1360,3088443),(1361,991291),(1364,23891681387),(1367,2785305),(1368,25300942951),(1370,62129319977054),(1373,623994324130717185557332091084),(1374,270248416993755156),(1376,25234448505),(1378,1612358492768493606),(1379,17114685615),(1380,1657393389933174832),(1381,1657386792662171745),(1382,1607853793696514108),(1386,28253716516),(1393,22953320470),(1395,409636),(1396,579387977797812130688010534940),(1397,1071983718196240547),(1399,8121057316),(1400,3481969),(1401,75264118615558319829631126),(1402,1103512766361591983),(1403,28253585428),(1404,1387141673934684185),(1405,188180185373013794954013704196),(1406,991268),(1407,1220644),(1408,6308806706),(1410,139649252048988),(1413,32989107339305),(1415,1720444884228071518),(1417,572007736318287897),(1418,193520556793936),(1419,66526762172438),(1422,508965588677738555),(1423,6308986950),(1424,6912983132),(1426,1085495068377850032),(1427,3416156),(1428,3088476),(1429,14832050232),(1430,123159933067357),(1431,3449191),(1433,1585329197751713884),(1435,230905965559902),(1436,68726725287986),(1441,23891640361),(1442,2089071),(1445,3121505),(1446,563016481123303480),(1447,209465488818270),(1450,563016481458847800),(1452,71939794188730202527850650),(1453,22952468574),(1454,208915598639163),(1455,136901480022176),(1456,138553499295917),(1457,188029844250718),(1459,195720653922345),(1460,1711436585461702748),(1463,60480052510790),(1465,66526762287160),(1468,2793783),(1470,69826572509278),(1471,572019282264465502),(1475,132507057873052),(1476,9372081028507381448758),(1480,1013431426220523696),(1482,8855473066866287550488),(1484,1657393389933281360),(1485,1891580569482674205),(1486,9187491958689677648008),(1491,8389533788),(1492,12483739699),(1493,753705),(1494,17114734767),(1495,753714),(1497,127005875265686),(1498,196820165550183),(1499,13577366650333441122384),(1501,139103322218668),(1505,131957302050973),(1507,11585127268431583174682),(1508,1040432681274720425),(1509,4612194985665668710460),(1510,4612194985665668546608),(1512,123156108107928),(1513,129205234262179),(1514,8120582185),(1515,9187577558973267320985),(1516,103366643736739),(1519,139104060137651),(1520,123707676033181),(1521,122607895969951),(1523,1711436585461702716),(1525,1071985919434211494),(1526,15386354534256239312900),(1527,1720444883153903647),(1528,884791),(1529,208915598680093),(1530,17114710111),(1532,1067481766225600674),(1533,1139539910891815085),(1536,1004406083547447455),(1537,846779546229547167),(1538,12349317275),(1541,139104597401820),(1542,1062978720179642575),(1543,13577312605488510902349),(1544,139104932954299),(1545,1085497268139319472),(1546,1085495068512084144),(1547,846777896827855001),(1548,1139544862318485692),(1549,1117016417545978064),(1550,210015244476478),(1552,136904298692761),(1553,562167573919715776909369589954830655422470),(1560,8892402629444485013660),(1563,69826236997735),(1569,9150593986731625611357),(1571,139653010899039),(1572,100066833408057),(1574,8120655928),(1576,483353),(1577,1121530463204597913),(1578,2891826),(1580,3137586),(1581,139650460008569),(1584,423388948615020570),(1586,188022796804115),(1587,6510305330),(1588,1144046255204180060),(1591,3121244),(1592,15121510078609214046209153087049875460),(1594,1720444883825385569),(1596,21103076649220553042591711637287256068),(1598,11437553315291949621270),(1601,13208440772759499759657),(1603,22817808475),(1604,572017632124321842),(1606,14093884491596361588791),(1607,1085496718383702214),(1612,122608164405407),(1613,4685968442362243244082),(1614,285878490688016073626736040033316445072090396727754756),(1616,36572293709856089513017386),(1617,1135039063399334109),(1618,22817808413),(1622,1071986469458731178),(1623,932356736383549611),(1627,999920078253867035),(1628,483348),(1629,414364154825424916),(1630,100617260753065),(1631,1103504516601798815),(1633,8389402683),(1634,100617059377312),(1635,9150639029325103300719),(1638,8523669583),(1639,66524480495657),(1641,1139543212849496237),(1642,1117005968963780728),(1643,846779546632339631),(1649,6308683801),(1652,208915598811195),(1655,911215751445781187544700256296),(1656,1103514415629033647),(1660,25703719025),(1661,194072191795292),(1663,208915598811181),(1667,66528037658680),(1668,409641),(1669,483369),(1670,8120631337),(1671,991273),(1672,1720444884228071486),(1673,2801671),(1674,1720444884227596335),(1676,202317723713553),(1679,1663175),(1680,62129588027433),(1681,231454781825065),(1682,3416089),(1683,1085497268072218793),(1685,7382859879),(1687,69827377897575),(1688,188025011920918),(1697,1657439569421647980),(1699,196819964190787),(1700,195721458982953),(1701,22818037837),(1703,117572721930475793989894150),(1708,17114685671),(1709,9335137999664885547210),(1712,1134999473396588652),(1717,208915598770235),(1723,139100771729578),(1726,1630372891680661546),(1727,3691323417),(1728,9335137999664952705249),(1729,22818037857),(1731,186925366075412),(1732,208915598630972),(1734,69519986937908557700677782),(1735,1013413282063917209),(1736,1013413282533736601),(1739,335892),(1740,1139544862318403771),(1743,139104932921528),(1744,335897),(1746,1117015867520909405),(1750,76473598080719780161757392),(1753,1085498367919587497),(1755,228704727261209),(1757,279253966913945625),(1760,1148541614870200496),(1767,119860459299015),(1769,71335294344902343740719266),(1772,9408767319732370260118),(1773,12684927138),(1777,69826371182683),(1779,139101912670395),(1780,13691756731),(1782,6510305360),(1786,8523224525002509721750),(1789,102816619372694),(1794,1878069771338784859),(1798,139104060408012),(1802,828762947891486873),(1803,114857324944418279247003774),(1807,563009331210444826),(1812,101166815191200),(1814,138552223965370),(1817,842270998262964375),(1823,1139544861982818491),(1824,1117024660258422892),(1826,139104060407995),(1827,1531363526316114045),(1830,195721459228713),(1833,1099005316765728931),(1834,1144046261780742239),(1837,1144052858850607199),(1840,100617260679225),(1850,138554573144173),(1856,9372081032906099441784),(1857,873798943896707223),(1862,1144052859925168254),(1865,9298212981914779746415),(1868,594267438519785093171243270164),(1869,1144040757645918316),(1871,1144014369366941753),(1877,9372063014105919062136),(1884,66524480495641),(1890,8707921672961711890605),(1892,1080992568865448047),(1896,9297996782744386895935),(1900,1540369626461864030),(1906,186933889400956),(1907,100065759666233),(1908,1062978719843958959),(1911,1116992771199557683),(1918,576935675425598079446434365588),(1924,13577366650333441122352),(1926,1144050659827318879),(1929,106663500800151),(1931,1080966176425631856),(1946,138549740404773),(1955,1540359730857066590),(1958,8633895965198249607228),(1960,76171182081783400881848414),(1963,1144037463138041952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239a0eec979174d 0x92e2dc81ab174e 0x33438382e31125 0x230c06a80e31cea) (w 0x239c05b824b090a 0x16e433c871d0356 0x239c22381dc8497 0x77612585b90356)) (q (w 0x233a128c2f90495 0x15041bd80cb093a 0x94432b862b1cea 0x3b2401f85b503ba) (w 0x92c2dc81ab11ce 0x1cdc5138d308197 0x271c04c80c11b0e 0x32c16880b701aa))) (q (q (w 0x33434b41ab85da 0x6ac78b84671cea 0x32c16880b70cb6 0xd1437c81748357) (w 0x38c2338e99037e 0xb6c14580b70cb6 0x4c404c417585a2 0x229c145817501aa)) (q (w 0xb4405b88e30356 0xfc4bf41318196 0x5d6065813111da 0xb5c63e8461116d) (w 0x11043a6870b1b3e 0x5d445380c5098a 0x4c4476822d0132 0xfc76480cb05a2)))) (q (q (q (w 0x7c2098c1f90197 0x4c609880cb168a 0xbdc6cf86891d19 0x5d6065803f0b6a) (w 0x226c746897f0275 0x32c2da803f0d12 0x37b4465417582ea 0x6fe31c826c8357)) (q (w 0x1274329853b12cd 0x32c01f88ad05da 0x4c60ba81510262 0x4c4474828b0785) (w 0x32e065817502a2 0x121446580d51c2d 0x23bc2c0865b0cbe 0x72c09d413191d2))) (q (q (w 0x153c74d413b9136 0x23bc065857f0276 0x6fc74d413b91d2 0x32c09d849d0afe) (w 0x4c447a88e911de 0x32c0f288d68263 0x4c609888e911de 0x4c6098801d0f71)) (q (w 0x4ee03f807b09cd 0x62a034c0690c0d 0x8e4465417582f6 0x114052418b81aa) (w 0x11ec24288cb0146 0x7bc2fd818b174e 0x23d2052c58d0316 0x17ec09880a50b56))))) (q (q (q (q (w 0x232c2428b04814b 0x23bc06388f50146 0x152c01e418b814a 0xf605288ef0316) (w 0x29607183290265 0x232c22485af0e89 0x31c47a88e10146 0x3a3408681aa8267)) (q (w 0x62e46b88ef0842 0x90400e84db1459 0x62c063813311ea 0xf64b3803d11ae) (w 0xb4446282a1114d 0x6ae69788c88267 0x22ba0a5c14b098a 0x19ca04dc88d0136))) (q (q (w 0xb3a0dfc66f1232 0x12d427641cb817a 0xb9447941dd8836 0x72a0f7c03d1136) (w 0x5605f80151d06 0x126205fc0f30019 0x16602c85d9158e 0x227a0e5c9b919d1)) (q (w 0xa1420741f18e2e 0x7fc0c6810e83f3 0xbdc14285510e86 0x23d401e8c69021f) (w 0x120c6c0430482 0x37c050845b026e 0x67415b8c7101c2 0x19c412d8323016e)))) (q (q (q (w 0x15f42c78591073e 0x1cb437f88bd1242 0x1db41bf83830e3e 0x1d0439d84a714ee) (w 0x302c47087370e7a 0x270c21a84210ab6 0x232c3ce88ef0262 0x63431c810d018e)) (q (w 0x201c41f886f110e 0x29ca002c8d7007a 0x136c087866501de 0x2c8439d88e10f72) (w 0x23d41208c471c8e 0x62c06382850236 0x16002803d05ee 0x23d2050c03d0036))) (q (q (w 0x1ee40cb82f70d62 0x153c051801d1196 0x23bc00288d7007a 0x140401e401d8142) (w 0x22b2002c01d000a 0xbec17888870ea2 0x3144443401d807a 0x18e40158bd7117a)) (q (w 0x23bc098823911ea 0xae05188cb000a 0x6644ad837703f5 0x7455789210e6e) (w 0x23d44438043090a 0xac06386ef0aa2 0x2384002803d070a 0x1200ec0a31196)))))) (q (q (q (q (q (w 0xf400e854f093a 0x7ec0d784648057 0x243449885290332 0x2dc21c87370e7a) (w 0x4e4456854f05b6 0x10c002803d003a 0x23d42c6802b110e 0xac3ab88ee8057)) (q (w 0x742a780051b3e 0x1601e82f7007a 0x7615482af11f1 0x32015c27f00c1) (w 0x9ba01ec4d509a2 0x1ebc34d40a19a2a 0x1b9c397880e81bf 0x203a070c1db08d6))) (q (q (w 0x1634304878f0e56 0x224045854b10c6 0x3bc172886681df 0x214a077c86b01c2) (w 0x3bc045810d1bda 0xb94070411b90ae 0x219c2d5811a81c3 0x2902077c0ef01c2)) (q (w 0xe640f0860306f6 0x276c39786a70f1a 0x16345a1876f0ee2 0x18e40d1886310d6) (w 0x224042808b0a96 0x4c607088668237 0x3a09bc1af06d9 0x214c42588430516)))) (q (q (q (w 0x25fc16b82f910ae 0x219c6cf85ab021a 0xdb2007c0ef01c2 0x2140f040e181de) (w 0x17aa0c5c1a30112 0x25442ba8b870222 0x1b8454f884f063e 0x145407081af0316)) (q (w 0x1b82070c0ef0ba6 0x5140c5884f153e 0xdb44a8836f035e 0x245a0c6c0ef191e) (w 0x1b8454f884f066e 0x66409b818a8333 0x3bc28a818d01c2 0x362442940e18ba6))) (q (q (w 0x26e41f6886701aa 0x62c37287ab0dc2 0x21ac191836d035e 0xdb442e80ef001e) (w 0x4de070823501de 0x271c0c6cc0508dd 0xfb443380d505da 0x213c37287ab13de)) (q (w 0x6bc0c586e1153e 0x6440eb80ef06da 0x14540ed836d0106 0x20e09b80e101de) (w 0xb640d787931095 0x1b140f0884f05ae 0x1e3c3c686e3153e 0x18240d18089010a))))) (q (q (q (q (w 0x22c04188630b1a 0x3e007886b0112 0x224045857f0c09 0x18c57485fb0196) (w 0x19c0258065008e 0x35442940838092 0x264c54f8d87109e 0x210c05b80e70d96)) (q (w 0x152c0428087093a 0x122c67d84f481c3 0x20d4315811a81df 0x210c0778857093a) (w 0x46e16c82e31096 0x181409bcd230f1d 0x22c07088630196 0x2ba42c2811b0112))) (q (q (w 0x1940238063001e 0x38602480670096 0x161407080ef10ad 0x194023806315d2) (w 0x3c02480670096 0x2ba409b808281c3 0x12c032804700c6 0x218c007804900ce)) (q (w 0x4c4070886b018e 0x28c2728852801f 0x28c4294083801e 0x224045806881c3) (w 0x15f460840698b76 0x76c1e38b43109e 0x16ec68c878f0ed6 0x20c43580c710c6)))) (q (q (q (w 0x11c025800f1352 0x18c032804900ce 0x26a42b883ac8107 0x19c023804b001e) (w 0x3e03180650092 0x3e00780830d41 0x215c0a8808310dd 0x13ca007c131001e)) (q (w 0x3ec423408393c6 0x14405e4089801e 0x15242fe893507ea 0xe72028c515039a) (w 0x73428a854906f6 0x16e42dd885f10b6 0x3c42380850116 0x331424c40ef8b6a))) (q (q (w 0x34642da80ef10de 0x18fc3d58af10e5a 0x211c0c1808910c6 0xb9c4214089801e) (w 0xb7442540898112 0x22c04140898112 0x12ec4374083810e 0x20c08dc4b10d16)) (q (w 0x22604488570107 0x2bc439680ef1a31 0x66c42340ef948a 0x4c60418857001e) (w 0x2a409bc33914a9 0x2dc073418b85d2 0x21404381f91086 0x218a042c00f108e))))))) (q (q (q (q (q (q (w 0x1b34044808501de 0x21bc04188570f5a 0x20e04486450262 0x20c14c8c4d109d) (w 0x1d403040838112 0x109460a850880eb 0x22619c8c18810b 0x20e04187171095)) (q (w 0x1794431856715d1 0x1a2443585610bb6 0x11c02482f71b3e 0x19c03280630096) (w 0x13400788470a9e 0x21bc041886702a2 0x20c17b886681cf 0x153c6cf800f108e))) (q (q (w 0x3c423808310ce 0x215c62a8b1481df 0x12145898843093a 0x20c433854f0116) (w 0x21ac073800f108e 0x215a098c28b01de 0x249451f8843093a 0x2a7c19483450f8a)) (q (w 0x4c442980d5109e 0x211c04188670a9e 0x3bc43580e7001e 0x39c0d4884a81cf) (w 0x3c423808310ce 0x3be697886281cf 0x219c0a8806910dd 0x12c07389a90106)))) (q (q (q (w 0x1940248067008e 0x10bc42b406980c6 0x11c02589a900d2 0x18c032804900ce) (w 0x28c42980c710c6 0x1a6041886701ce 0x21c0a8843110ad 0x19c023804b1352)) (q (w 0x121403180650092 0x219c07380a310a6 0x4c6034886b0106 0x12c4d480870861) (w 0x1940248067008e 0x1a4435848500c6 0x219c07380a310a6 0x1bbc07741998106))) (q (q (w 0x4c4437819910ae 0x219c00788471086 0x12c07389a90106 0x1940248067008e) (w 0x3e034886b00c6 0x21bc26284851641 0x26a4041886702a2 0x19c023804b01ce)) (q (w 0x21ac03180650092 0x1ddc3af404780d2 0x215c08d847f09e2 0x21ac043808b008e) (w 0x39c070800f00d2 0x10d2007c08310ce 0x2e9c45540478ac2 0x12e3ab810e8093))))) (q (q (q (q (w 0x19f43e3873b008d 0x34c33e4063988e 0x35407181e31206 0x11a031c63900c6) (w 0x2a7c071404781aa 0x11e31c8993008e 0x11c032c745087d 0x18c2da854106f6)) (q (w 0x153c6ac80050a76 0x8541c740478a2a 0x38c70f80fd0e92 0x311c72a858d01aa) (w 0x11c2588e5b0cf6 0x153c03185b50a82 0x18b46ac80050a2a 0x1f0a023c53b0c72))) (q (q (w 0x14542a08abb072a 0xd946ed81fe80c7 0x340bd81b704fe 0x71c39c80630bce) (w 0x12b41af4063822a 0xd7a033c42b0a1e 0x340bd80671c5a 0x179c0e780de80cf)) (q (w 0x1454056806300ce 0x4540e386390c5a 0x153c023849d0086 0x2aba033c4b105ee) (w 0xa2c16d82c916f2 0x1314410889f10f2 0x14ec002806701aa 0x10c08a81af1ab2)))) (q (q (q (w 0xbdc2a78047093a 0x21e401d844080cf 0xee09982391042 0xec4558ce31109) (w 0x14ec31c800501aa 0x153c023849d1ab2 0x3b44049406980ce 0xf4031403b8076)) (q (w 0x2b403380690076 0x14ec31c862d000a 0x11c24e80431ab2 0x189201dc54f05ee) (w 0xa143ab842d0802 0x153c01d85d3191e 0x231406388c68077 0x11e24f8244807b))) (q (q (w 0x31c408188230619 0x14941bf8189034a 0x1c4c4c2852d0a5e 0x25a431487750ece) (w 0x188c47985b5153e 0x156c3ff88370baa 0xa341e2832311ba 0x269c023803d0b3a)) (q (w 0x31c19c88b90bf6 0x36945d74063801e 0x269c023828d084e 0x11e06383391172) (w 0x25a444b87671535 0xa340238063050a 0x11e06383391172 0x2f4c0c5846f1b19)))))) (q (q (q (q (q (w 0x22e44f78cf1027e 0x2994145828d1152 0x11c338862f0cea 0x1d3a031c0c70b3a) (w 0x8424f891b0936 0x1674023867500c6 0xec40384021818e 0x269c19f885d076a)) (q (w 0x14542b985750672 0x2172023c5d30b3a 0xffc741841d1bf6 0x75c5378cd50776) (w 0x36840c8825f1106 0x225c2ba8dcf0a92 0x19c431780c70386 0x15cc023867507ae))) (q (q (w 0x18e28a859d0ba6 0x246c24d84290839 0x19d41eb8063181a 0x14542e98573008e) (w 0x182010c0210b3a 0x84c0898109076a 0x153c3ca40478436 0x1c9c5138d1280c7)) (q (w 0xb601680330736 0x3072019c02f0f69 0xcca033cd31057e 0x3bbc45c406984b2) (w 0xc4c566856e80e3 0x1442041c8f111ca 0x3e432c860f02da 0x139a043c179088e)))) (q (q (q (w 0x3c0de408b8822 0xb400783508127 0x38600781b281bf 0x1aba073c00f0d59) (w 0x3c03640ef801e 0xb435b406d805a 0x3c35d4103801e 0x3c47f410f805a)) (q (w 0xb43494115805a 0x4c601689b68237 0x5e6016800f1939 0x626007802d18f1) (w 0x1fa20c5c00f1469 0x3c6114199805a 0x3c6a7419b805a 0x3c06441a9805a))) (q (q (w 0x6ce00784888193 0xd20dbc00f17d9 0x90a01ac00f005a 0xb400841bd801e) (w 0x3c01681728023 0xb40078a2082e7 0xe6016803883c3 0xb6007802d02cd)) (q (w 0x2312007c00f15f5 0x52e5be84c50296 0xc8208dc11b01cd 0x23020b3c36300d2) (w 0xb6445441e3951a 0xb20fdcc49112e 0x134463402d8902 0x7fe4698f0d0966))))) (q (q (q (q (w 0x197a03cc07911c9 0xb744524215805e 0x32c03c422d91ca 0x8d62da8cad00f3) (w 0x1f2a120cd150c01 0x1a8c56541c7838e 0x1b7c0e042438842 0x2f0c16f410f821e)) (q (w 0x30441c88a088383 0x31c3eb4245918e 0x5ac579424b82a2 0x10445d689d302da) (w 0x282c46242518d12 0x95639d87b91382 0x36435885ab0895 0x231455488c305ee))) (q (q (w 0x10f439e89311382 0x9544644259816e 0x95605b843d04b2 0x18e446489fb0cc5) (w 0x2954462425984aa 0xbdc464865f0b1a 0x96419186bd0f72 0x230212ac2550c72)) (q (w 0x111c4648d2f00c6 0x1bbc4628151000a 0xa8a031c25510f2 0x21e422380630c72) (w 0x2044460406384aa 0xf403188bf074a 0x95443c86390c7a 0x10d400881bc84b3)))) (q (q (q (w 0x22fc12c88c90fd6 0x78a031c25500c6 0x230c3458d590962 0x1cec51387b91512) (w 0x96446484350e6e 0x2312031c063000a 0x144648d2f0eae 0x78e031856102a2)) (q (w 0x95603187570ac1 0x163424e8a8b10f1 0x23042a78255118a 0x18c464856103c6) (w 0xfc20588c083c7 0x367c605853f1186 0xf4031847b05ee 0x78c06386390c7a))) (q (q (w 0x93414080da807f 0x31c122809a80c7 0x23220f1c03f0c7a 0x95600287eb037a) (w 0x15c46084610135 0x18f412a803d018e 0xf615e8005007e 0x2664008c0111b05)) (q (w 0x1584002803d113e 0xf62748c471192 0xf2122c63d0489 0x45201ec00503c6) (w 0xc1d441e38b82 0x39c3758731040e 0xf24198826b07d6 0x2da45f38f091732)))))))) (q (q (q (q (q (q (q (w 0x1eec3c6895509d6 0x1d9c49889db0ef6 0x1fac2dc8b67020e 0xbfc002803f111a) (w 0x21e2001c2451192 0x152c24e81079b42 0x294a12ac03f111a 0x320c562889f035e)) (q (w 0x256c00282551182 0xc4628e4d0ece 0xfc446803d117e 0xe46182451192) (w 0x22fc610803f0d1d 0x6344f74255807a 0x9540c6c2ed138e 0x152c2e9861e84ab))) (q (q (w 0x109c0ba800c84b3 0x23020bac623084a 0xbe40da426b86da 0x17640bd8b5f06c6) (w 0x22340d1862304b2 0x6d62cf8427007e 0x22342ec8087020d 0xe2043c03f008a)) (q (w 0xad44c886f70b32 0xe60d1828b05b2 0x9f40ec8793113d 0x30c42a588c10072) (w 0x6d41a980870a66 0x1401f888d0bf6 0xc8c00182451192 0xcdc6f4803d117e)))) (q (q (q (w 0x894462400384aa 0x68c12288c90006 0x954191803f111a 0xfc684888c8007) (w 0xe00180e3051a 0x158401f8bab1119 0xe60018151018e 0x158401c8ba71189)) (q (w 0xf600181510cb6 0x367c44f812d0495 0x2be416b82d910f2 0x38c14681a3056a) (w 0x2d9c3b886ff048a 0xf4464888d1186 0xe4462803f0006 0x41e0e08670810f))) (q (q (w 0xe40a880870646 0xc01e88c90c72 0x302c23d8baa8073 0x18e401f888d0072) (w 0x231a01cc03d1192 0x3e201ec0390c7e 0x233201fc16302d2 0xb042984087943a)) (q (w 0x2d8442e8234825b 0x32dc50b41b59946 0x70633c8c470962 0x2d605a80b90235) (w 0x2342112c13d08dd 0x1bb408a4135826a 0x1ce2468072846b 0x19e462380cd0245))))) (q (q (q (q (w 0x59633c8c4702ca 0x5ba122c9d101c5 0xd1448181c10b6a 0x38c54f87c50a2a) (w 0x2042a7800501aa 0x5be258868b188e 0x70601d824d0479 0x5bc2da81b50a85)) (q (w 0x1c340e080d31206 0x914674854f0f66 0x145431e865b00e6 0x2a7c3e281350102) (w 0x1462380d501c6 0x270209ac4b10d16 0x6d6091816f8076 0x20406a80e3026a))) (q (q (w 0x206258868b188e 0x2040b2806f0009 0x235421788ec80df 0x206026803902a2) (w 0x24c45548d5911cd 0x20446f84350e7a 0x23b40a8804d0ac2 0x4d634c835e8103)) (q (w 0x2020b2c5bf11bd 0x13418a8165137e 0x97c23c408182a2 0x158430a8b3282cb) (w 0xa2c48f423d91aa 0x9164558885016e 0x6e40aa82d901d1 0x237c47a88ab03b6)))) (q (q (q (w 0xdfc05a40e98102 0x23b40d2819d13ee 0x120c3b386ef0a4a 0x2ebc4b487750ac2) (w 0x200c145891f153a 0x28c00188df11ea 0x22ac07488990102 0x283411e40e9848a)) (q (w 0x9a432c41558ac2 0x20447a82f901c6 0xc1211ec0e9048a 0x2040aa82f903b6) (w 0x8f406a824511da 0x8f42a58658847b 0x8f6074824505f2 0x1d9c554801b11d9))) (q (q (w 0xec14588e712d2 0x8f444c82fb064e 0x6e455824501d2 0x5bc0668561175d) (w 0x38a074c8ab0516 0x37b446480d50fda 0x22ac47a80e906b2 0x111c0408e5b11aa)) (q (w 0x28c27140e98036 0x111c72d80e911be 0x6e122801b0102 0x2b9a074c15511d9) (w 0x6c4558f350516 0x7dc0b680228037 0x24d409c80ad00e6 0x7040e6854f09ee)))))) (q (q (q (q (q (w 0x1ce06a80a3019a 0xa340398f3515cd 0x2b600d80d501c6 0xde20aac1db12dd) (w 0x158476c8ee5088e 0x27e45d787450e6e 0x226400d828d153e 0x23d405686d902aa)) (q (w 0x3a4c6f141558102 0x2b400188f511be 0x3ac06d41c18102 0xde41268df51ca6) (w 0xa6417881c10a76 0x3ae00d81551176 0x268469880f70871 0x1dbc22380f7944e))) (q (q (w 0x2eac29285610ece 0x2b400188f51e6a 0x3ac44c80450102 0x3ac4fe801b05e6) (w 0x24d414d80da81d7 0x556178879281b7 0x6bc4f9804b11d9 0x237c65c88bb02aa)) (q (w 0x10e439b895b01b6 0x221402189fd016e 0x12e040801b11ea 0x23542b086151641) (w 0x12c05680810dde 0x1d9c07b876e81b7 0x3a407bc4470a4a 0x204056800311ea)))) (q (q (q (w 0x11400d804b05e6 0xc07b88f482ab 0x12c1798081015a 0xdec34f40038036) (w 0x15845908b1f11be 0x20447a86d90006 0x3cd40aa80eb015a 0x52c46f4003808a)) (q (w 0x23d447680e90272 0xc04080ad0036 0x13dc06d88de8097 0x3ac00d80030096) (w 0x6e089831a8007 0x6ca025c3230319 0x18e447e408181da 0x21fc1d58880815b))) (q (q (w 0x1bf405680c718a2 0x36e00180e30c72 0x21d2074c8150aa5 0xa2c07440eb9516) (w 0x154c2be80ad01d6 0x35419c818c815b 0x2b600180db015a 0x29f206dc06f1641)) (q (w 0x173c49940e9965a 0x233c29380e901aa 0x233459680da81d3 0x68409440db8146) (w 0x624039832b111e 0x124c67c86810e66 0x2e9c0378229092a 0x142c687ef0cb6))))) (q (q (q (q (w 0x234406a80e3009a 0x3ac11c803881d7 0x272c58f40eb91a2 0x3a403780db0a96) (w 0x19206dcb2d01d6 0x323c54f837b00de 0x28c06a854b01c6 0x19607480eb01b6)) (q (w 0x26e410a81b51401 0x28c032848b0f8a 0x28a06dc0d501c6 0x3a606a80e3036a) (w 0x3ae002806f1291 0x3a40758ba7114d 0x38c06d80650916 0x36e0b880cd01aa))) (q (q (w 0x32e0658b4f0429 0x1f1c074c73b190d 0x3a607487b881d7 0x229c39b8bef0335) (w 0x156c0748197190e 0x12dc24580eb0196 0x15da065c52b000a 0x2340cf81d70322)) (q (w 0x5bc2e9836d0c3a 0x152c32f82150afa 0xe424580cb18de 0x192046c06501b6) (w 0xc8c5ac40cb9b06 0x198c1d080fd0afa 0x115c22c865f042a 0x1cdc39d871f0f72)))) (q (q (q (w 0x25242da80e30196 0x1425b848b0cfa 0x452065c45f00ca 0x1a0415c845902b2) (w 0x16644c6871f01de 0x1cec5cd87790b2e 0x228c21a8a7b0e6e 0x12dc04680cb0fc6)) (q (w 0x1424580db0072 0x494082408d80ca 0x330c0324097812e 0x5641fb81e08197) (w 0x1a0415c845708b2 0x8fc3d9898d0e3e 0xaf40c683231b12 0x12dc07180d50072))) (q (q (w 0x32c07180d50072 0x23403280050916 0x32e128868a811b 0x36e3458cbf0b61) (w 0x234074c2ed12e6 0x32c5ae80e281d7 0x1cec3dc8197000e 0xe4032848b086a)) (q (w 0x3ac225808d009a 0x23422580e88197 0x3ae345808c81d3 0x36c629853d1c29) (w 0x3ac34482f30faa 0x32e04680cb01d2 0x15042f2802f1671 0x2c7c024837b0516))))))) (q (q (q (q (q (q (w 0x90a024c48b0cb6 0x1c6ac8b45005e 0x194245806f137e 0x1f847a840db811a) (w 0x32c032865b0a96 0x122074c0db00de 0x26fc3288f510c56 0x234032865b0896)) (q (w 0x3a403780db0196 0xe24070852e8093 0x122c3c388a2811b 0x1bc032848b1642) (w 0x4ca024c0cb0092 0x54401c80050472 0xf1c00240658092 0xec066406f81c6))) (q (q (w 0x2a6c162403b8146 0x25a43b387370197 0x1d5c066c7590516 0x35403240db8092) (w 0x54400283c701c6 0x8ea032c0db0092 0xa2c24280a50082 0xe409980b705b6)) (q (w 0x270c0518b951712 0x1432d80db00ca 0x12447e804902a2 0x19602488350083) (w 0x2d746c4804b01c5 0x10e439d87b90097 0xe45ca8485016e 0x1432d807300c6)))) (q (q (q (w 0x10c020804902a2 0x2e9c24b406380ca 0xe4242806300ca 0x19406a80ae80cb) (w 0x1240a8800500c6 0x1043c180a280c7 0x1214025406380c6 0x104637804b8072)) (q (w 0x1060318039090a 0x18e05b873b0871 0x15f4017854b0325 0x146748d6b1e2e) (w 0x28c020804902a2 0x1ee2032c0d501c6 0x21ca031c06500c6 0x1ee43b580631536))) (q (q (w 0x1cec065406380ca 0x12c06640658ed6 0x12e03180650f72 0x1242c687571101) (w 0x1ee2031c0b70096 0xe40318537055a 0x18e020804b0076 0x198c49082a9175d)) (q (w 0x10401d8039090a 0x19457b87b880cb 0x10401d8039090a 0x1a025c04b00c6) (w 0xec37780390472 0xee024804b0082 0x28c14382c70071 0xec0248151000a))))) (q (q (q (q (w 0x52003c04b000e 0x30843ec81d3066e 0x1417980af0f26 0xec022804902a2) (w 0x59a003c0070096 0x2e740c182f9007e 0x104317815100de 0xec0228049088e)) (q (w 0x3a0a003c0070096 0xf840a483730122 0x24bc2898409081a 0x1f6403e8425173a) (w 0x111c0c182f901f2 0xd8c30d892e802b 0x3e400a880102da 0x111c24e818305f2))) (q (q (w 0x12c01d8045000e 0x124020862b0c5a 0x560e78394800f 0x101201dccd31775) (w 0x1eb43b187a3131a 0x10617a8c16807f 0x113a024c06d0de5 0xb84149404b81f6)) (q (w 0x1e92031c879115e 0x2a0416a40658396 0x274444e406f8cda 0xe402680d5115a) (w 0x2b445084211bda 0x1c45580c7114e 0x34c55a88a3074a 0x212406388a1114e)))) (q (q (q (w 0x18f400388ab015a 0x1f600380ac80e7 0x29606380071155 0x2944538a251525) (w 0x2284455810d0c9e 0x2b4069807310ea 0x1540874073800e 0x86400640a58a62)) (q (w 0xfc21981e0815f 0xa065c7ad0ec6 0x29e446340cd800e 0x5ac03740d38072) (w 0xa642f087d50a72 0x36e112831880df 0x1ee433182b10fb5 0x231c5238039118e))) (q (q (w 0x3a632d85610072 0x286c0c1832306bd 0x21e40fc88c51372 0x223416e889f05ce) (w 0xb5c01c88c705ca 0x3a401c88c71496 0x2a7c3d2803c81d3 0x144460403d915e)) (q (w 0x3ec46280990b76 0x1f3c465867d0b6a 0xabc33040518962 0x18c46340eb8a46) (w 0x25dc031c90d0072 0xe432088c681db 0x276c017852081ef 0x231c07486410f4a)))))) (q (q (q (q (q (w 0x1a2446540f98072 0x15d41188bba820b 0x232446086750a2a 0x15f42c685bb0132) (w 0x1eac57886090c0e 0xe446388c50c82 0xf7c33a410d84ce 0x60448241138946)) (q (w 0x142092c6750a1e 0x231c0c1850f13d2 0xcfc25440518072 0x4ce2528bbb0946) (w 0x230c0e6890b1181 0x9e4006819505de 0xf4c46588af078e 0xce419f842307be))) (q (q (w 0x103c1af83e30fea 0xe446382eb0306 0x99c4c441398bf6 0x6541b186470132) (w 0x44c006833902f6 0x17c21183df07a6 0x231c17384150bf6 0x60401541498072)) (q (w 0xae4d383e306ba 0x9e40e4823303e9 0x52e174802b00be 0x52c24c81491195) (w 0x21e4174802b0086 0x2fec03040438272 0x2d9c1b088c30302 0xa644ed8113021a)))) (q (q (q (w 0x190404d87a50672 0x10c44686891196 0x231c09c887905ce 0x10e20a85fb0072) (w 0x26c19c810d05f9 0xe4463889f05ba 0x19044c78c8c8273 0xce445781951186)) (q (w 0x9e413f83df07a6 0xbd41b1802b06be 0x4e444f82dd0306 0x10540218039118e) (w 0xd4c0a4414b8bf6 0x9e40a58879134e 0x17ec20a80430272 0x231c44f82dd021a))) (q (q (w 0x17ec20a80430072 0x230c04c86a88273 0x141403086750b4a 0x17ec08983610302) (w 0x44e01c88c7082a 0x4e4089833901d9 0x231c16e88cb0296 0x1a24021889f0072)) (q (w 0x3b607480f68087 0x1a2446580430355 0x17ec086836081ef 0xc8c46580e9082a) (w 0x1a243d289b90cc2 0xc72086c0431192 0x84c1ff83c1023a 0x2fa089c0610f5e))))) (q (q (q (q (w 0x5ec089842307be 0x1984191810d0302 0x1e944dc85150b1a 0x10c4648065115e) (w 0x2eda05fc0f71182 0x2bc405f88c30132 0x232420a85fb0f56 0x3b402186891196)) (q (w 0x1682021c0431192 0x6644c340bf87be 0x93c60780f781de 0x344458783310ac6) (w 0x263467f8be716d2 0x1e8c4dc877d15e2 0x3b404c87a50f56 0x1fac4618581020a))) (q (q (w 0xe446380e90bf6 0x303c12080f68133 0x3a43f5867d0cfe 0x21e207bc039118e) (w 0xc640348d911a4a 0x82444f82990bfa 0x17ec3f580e70206 0x4161918039118e)) (q (w 0x4362fe8d491119 0x1b43798d4919dd 0xf34086889f0412 0x17042e188c1020a) (w 0x198432f80f70b76 0x26e44ed8039118e 0xec46578074820b 0x8641098047001a)))) (q (q (q (w 0x22bc2c68104808f 0x194578898d121a 0x3b43d287ab0f46 0x1d6132809880cb) (w 0x19204cc3311435 0x1e944dc809919fe 0x1d4465806581da 0xba417a882080eb)) (q (w 0xd8416b8b17103a 0x24142588181180a 0xc6c5dd8675024a 0x17ec19c8af50d92) (w 0x1bf4317862b0086 0xe446380751192 0x227c03187a28133 0xb5c17482f50c82))) (q (q (w 0x3282031c039118e 0x29b444f82dd068a 0x19d4100885d0646 0x17c25185a30e2a) (w 0xa34031802b00ba 0x232c04c88af0136 0x1bf4315862f0d12 0x23242fd8039118e)) (q (w 0x341c463402b80ea 0xae01588c30072 0x60c0998cc500a1 0xb9c44f888d10f2) (w 0x231c16b82dd05ca 0x1d446480430072 0x21844ff402b8056 0x2e42021c03b0cea))))))))) (q (q (q (q (q (q (q (q (w 0x109c6c08e0d0c36 0x27fc30c8be080a3 0x188a02ec04300a2 0x109c2d3850f06ae) (w 0x17602e89a70946 0x188c1428ccf1119 0x269c45784270b4e 0xe446383230672)) (q (w 0x223202fc02b118a 0xd8416b82850ed2 0x15f44ff818106be 0xe4463803b0cea) (w 0xee02f802b118a 0x14427f861906c1 0x231402e805f0076 0x343c446403b8056))) (q (q (w 0xe44638623050a 0x21e2028c02b118a 0x34c464405f8306 0xc8c028857d0076) (w 0x109c6f4803c80a3 0x14601588c500a2 0xd841428b431119 0x276c2be8b870302)) (q (w 0x232407687a500a2 0x1d601588c50076 0xc6c0a2836f0a91 0x14540d78573008e) (w 0x22342ab81a303be 0x18743118267050a 0x2665078bd30072 0x227c0b281b904d5)))) (q (q (q (w 0x22344f781a303be 0x99c142861b0212 0x109c0ba800d00c2 0x26410c8213084a) (w 0x1440748075141e 0x2a7c45787ab0dca 0xac46280ed0f4a 0x232407c803b1192)) (q (w 0x174c07c402b8076 0x1eac49b8a1d1182 0xac2da80e90c82 0x231a01dc039118e) (w 0x2232028c0391656 0x109c4578d2712ca 0x19d470683230672 0x232401c88c700a2))) (q (q (w 0x7e443c403b8076 0xb94173889f111a 0x231c01d805185ba 0x144463403b8072) (w 0x2ac454340518072 0xac2da80fb10f2 0xec4608039118e 0xec686888c8077)) (q (w 0xee01c88c700a2 0x169c4ff89a717c1 0x7457740518c1a 0x14446480e90e36) (w 0xe4463803b0afa 0xcc407b401d8056 0x2bc44c68cff0cc2 0x1e943d587a31372))))) (q (q (q (q (w 0xe44638b4d0c82 0x231401585b501d2 0x13745dd403b803a 0x1d46a1850e80eb) (w 0xac2da87ab15e2 0xec464801d118a 0x12405040758afa 0x18041f781610492)) (q (w 0x2d9c5878d110956 0x26340c089051186 0x1e8c03a89db15e2 0xac2da87a50f56) (w 0xec464801d118a 0xe4463863f0afa 0x1d60e682ee8077 0x143c211800d0bee))) (q (q (w 0x21e466281331c1a 0xb94173889f111a 0xac01c88c705ba 0x26601d8679003a) (w 0x18c303826706c5 0x105432187ab15e2 0x16d433a850f0672 0x231401c88c70056)) (q (w 0x18e04c803b003a 0x2eec19f827f06c1 0x2fec461406380c6 0x19d44ed8bbb16ce) (w 0x190419c8bdf0f4a 0x264031888d0136 0x744628039118e 0x48405540638076)))) (q (q (q (w 0x60c43c82e708f6 0x26601c88c700c6 0xc8c19c8eb9115d 0x60c43c80990cea) (w 0xec01c88c700c6 0xec03288c88077 0x232a01dc01d118a 0xd8a01dc03b0d16)) (q (w 0x231c16b82e700be 0xec3e7825d0072 0x17b44618d070056 0xac01c88c70f9e) (w 0x17e01d801d118a 0x227c446807510f1 0x231c16e82e505ce 0x1f1c4ea86410072))) (q (q (w 0x4ec04585f70cfa 0xec20884b10b6a 0x231c02f88cb0056 0xc8200ec01d0072) (w 0xa6418c802b844a 0x5740b084408077 0xe417288c680bf 0xb4c0b6851e80c7)) (q (w 0x18c44681cd00cb 0x18e345801d05ae 0x5ac4e78aa1115d 0x231c00e851f0c86) (w 0x18e34580630072 0x18c46480e916a9 0xe446389bf118a 0x18e00e80630ac2)))))) (q (q (q (q (q (w 0x4a03acc470d01 0x6a4481408b827a 0x2ae00e822e8133 0x1a24345855b00dd) (w 0x231400e889f0d56 0x231c07488f880df 0x2ac037828b0072 0x5cc26080dc80df)) (q (w 0x26345f986b90e6a 0x1eac3d189b9126e 0x1bc46580ed0f4a 0x7446388bf0fd6) (w 0x452037c03d0072 0x37c29781b704a6 0xf417f87eb00be 0xa5c3d589370f4a))) (q (q (w 0x22fc31f87a3144e 0x2ae01c88c7003a 0x1a243ea816b0ad5 0x232a069c3390d16) (w 0x232405580d300ea 0x1e8c4c6803d00de 0xe446388c50c7e 0x1f5c4654075803a)) (q (w 0x263403a88c318ea 0xe4463863f0f46 0x1d6295801d117e 0x300464c860d17bd) (w 0xce434586890faa 0x2a7449b80348157 0x1e943d583890716 0xb5c446864316e6)))) (q (q (q (w 0x58c1b0835f050a 0x232c62383390fd6 0x232401e80750156 0xe4463801d00de) (w 0x30645fc4035829e 0xc743178bdf053e 0xce403d80350636 0x1bc4648075007a)) (q (w 0x30644b688c2806b 0x311c19c862f0512 0xf403a80ab1196 0x37600e806f1192) (w 0x227c4ea8ac1059d 0x29c38b87c70182 0x22fc46588c318ea 0x29e01c88c7003a))) (q (q (w 0x176431580471ab5 0xc64053808917a6 0x311c19c80350636 0x232401e80750156) (w 0xd606e801d00de 0x74258868b188d 0x190c3d182c3007b 0x232c01c88c705ba)) (q (w 0x231a037c89f0d16 0x8a03ac03911f2 0x7342da8beb16c6 0xd4460809b0cfa) (w 0x231458788c3144e 0x20a40f0409b931a 0xa344f682b909c2 0x1e8c4c68a2700ea))))) (q (q (q (q (w 0x231c00e88bf0c86 0x1a2c465803d0072 0x242203ac06f057a 0x24d431980090136) (w 0xe4463867d0b6a 0x27a401a88c10bfa 0x1bc03a82e5111a 0xe4463868b1196)) (q (w 0x18c0f84009807a 0xd4460800909be 0x2601c88c7003a 0x46a00ec51d0d05) (w 0x23ca01ac3a70746 0x38c45c4005800a 0xf631c80cc8073 0x2f62031c2991245))) (q (q (w 0x8da015c1910056 0x33431c81bf094e 0xce4083406f80fa 0x18e405680d500de) (w 0x1be0038003018e 0x33203ac235040d 0x1bc1ee409b818e 0x3560268008814f)) (q (w 0x3d341658d2110e5 0x319c00440dd857a 0x37e03780e3051a 0x2c744678a651815) (w 0x234446685cf070a 0x2b431c80c701be 0x1bc07180070006 0x14f403240a38146)))) (q (q (q (w 0x1964bf868b0d12 0xa056c13506c5 0x28c176800700ca 0x2b40bb87d48007) (w 0x26c32a844b0d12 0x1a2c2f8803d1386 0x356405140078146 0x41c19180dc80cb)) (q (w 0x1c17c849700ca 0x13404d868b0962 0x1cc051803d1386 0x33403780031752) (w 0xc4e180a68007 0xe03e80a3007a 0x1ad2003c5e30019 0x23c416782d505ae))) (q (q (w 0x6a01ec0030b6a 0x22c190401b828a 0x27c01a40658632 0x115c2c58a9d1736) (w 0x28a43928e0508b2 0x7fc46984410e8a 0x243ff88e51886 0x3201ac003009a)) (q (w 0x141c4f785e102d2 0x1343318b690646 0x114c2b2406f8182 0x110415288cf00de) (w 0x16d4060804d0012 0x1e8c4dc877d144e 0x30401a86430f4a 0xac3c982d7030e))))))) (q (q (q (q (q (q (w 0x19201ac299009a 0x16c237406f9c66 0x233202dc355043e 0x24dc29788df0066) (w 0x19043d287ab1372 0x225c0f988d28067 0x1ce00188f111ca 0x36a01ec03d11bd)) (q (w 0xea02dc35500b6 0x1343448dd904c2 0xee03d807f0532 0xa6416a879f03b1) (w 0x68c041407d8076 0xf40198c43112e 0xcec348804f0b6a 0xc84032832302d6))) (q (q (w 0x1f40c88bd9038a 0xb540d7804d0012 0xc14c82cf05ae 0x12c40fe87b28067) (w 0x234c62186910f6a 0x134004804f0bb6 0x1f3c039403d8006 0x23ac0e6804d0012)) (q (w 0x3f44788313007a 0xb540ea8bb306aa 0x1a2c00180330532 0x118c3da8d60807b) (w 0x13400487cf1c82 0x1e944dc89db1cea 0xb3c16b81cd0c82 0xa6416a81d5007a)))) (q (q (q (w 0x26fc34580030066 0x289c57140338066 0x1e4c16b86410f46 0xa64026805b0056) (w 0xc47880330182 0xd4344403d8076 0xec02d806f0402 0x13c14c804d007a)) (q (w 0x1fe403940358066 0xd400488eb14da 0xcc01d805b0056 0xf6001804d0532) (w 0x1e9423f89db08c5 0x29b43fc8641169a 0x29b4720804d0012 0xb5c01a8e75007a))) (q (q (w 0xec02d802b0f26 0xc14c804d0066 0x23c45368d60807b 0xec02d802b007a) (w 0xa6402680351cea 0x22e2015c0030066 0xce00188a90376 0x318200ac0150a81)) (q (w 0xd6220809d18ca 0x237201dc0030ab1 0xc441403d8006 0x16e001844e809b) (w 0x18ea032c00311e1 0xc475406f8006 0x1f600188a880e7 0x1ffa03fc00311c9))))) (q (q (q (q (w 0xc46940838006 0x26e00188968117 0x211204ec00303d9 0xc755409f8006) (w 0x29e0018e808147 0xc4a056c0031835 0xc03840c78006 0x33600181fe80e3)) (q (w 0x8b206dc00303f5 0xc02540dd8006 0xe0018cc68097 0x15344f886331791) (w 0x38e23a800881bf 0x37a074c4710011 0xdc04d40df87f2 0x3b64c18082806f))) (q (q (w 0x11a07bce9f0009 0x14540c740478436 0xc61ea803081f3 0x2a2055c04f0155) (w 0x7c05a40a98532 0x2d605e8bc8803f 0x202082c2eb0361 0x356401540818976)) (q (w 0x64412f81d9139e 0x1e7c14c82d50642 0x4363438008820f 0x22089c3b70011) (w 0xef4004411b877e 0x4ce24d80088243 0x2209ac4d10011 0x127c004413989aa)))) (q (q (q (w 0x45e08b80088277 0x22088c1110011 0x11a4004410b8216 0x5262508008827b) (w 0x2208cc1190011 0x11dc004414b88e6 0x47e228811e8013 0x4a08ec4510239)) (q (w 0x1144273401388a2 0x286050827282a3 0x15408780010191 0xa3455e40018a62) (w 0x1fc2bf807280ab 0x24c011807c821f 0x16d4041852f035e 0x110406084c30eea))) (q (q (w 0x3343a2843f0712 0x43c2ed803d01aa 0x130c046809a8127 0x1dd4049843f006a) (w 0x340a78b270e8a 0x178c2ed85e1007a 0x43c06680830b6a 0xd604580d508fa)) (q (w 0x11f44df8b210079 0xd45fa808b01aa 0x5ac08f4035821e 0x24e0388c9a811b) (w 0x47e187855f08b9 0xc3c18580ff0311 0xd24016845682ab 0x1b046448753068e)))))) (q (q (q (q (q (w 0x32940c4402d88fa 0x1c840458083052e 0xf40a38c891342 0x142c3828d0006) (w 0x56603f8589006a 0x57600287ed00f9 0x5862ae8c890009 0x19c4337813b134d)) (q (w 0x6241c3801e82c7 0x268437f8ca50576 0x2c040d181470c52 0x58c31789350136) (w 0x8140b08301005a 0x22c041857d0aba 0x57400285890b0e 0x32941f98188805b))) (q (q (w 0x32243bf89a10aca 0x20c58086c1028e 0x1cda0aec0050116 0x161c0ae4161946e) (w 0xc420aec02d0b12 0x3bc0c4811502ae 0x26843908ca50882 0x172c36081470e22)) (q (w 0x20c016815d0b92 0x142c485870116 0x31c01a828d02b2 0xc5a016c0cd00fe) (w 0x70c69386750bba 0x45c18d41578672 0x1cdc5088e4482b3 0xe4063857d12d2)))) (q (q (q (w 0x4ec030415d805a 0xd745ec81ac82cb 0x59e18c879319ae 0x18409d84b708b1) (w 0xd8439b82310e3e 0xbac0268bd11526 0x3f409f831902ce 0x11ec145807d139e)) (q (w 0x57414483391c8a 0xd4002802d0072 0xb6045857d018e 0xa2c01c802b00f9) (w 0xd66f386768057 0x1d20aec14902c9 0x4340744075849e 0x5be0668a2a82cb))) (q (q (w 0x40a061c3850185 0x80c07386850992 0xc2c08080ff0aba 0x3fe38887c7061a) (w 0x1b043e3855d1205 0x74450e803c82e3 0x24dc2ae8171000a 0xa0c6e041718d7e)) (q (w 0x120b9c6751776 0xc8c07381730132 0xc4418581270202 0x161c041857d02e2) (w 0x1f1c31487130b12 0x13c00240998d82 0x26604c8101868a 0x3f464484b10295))))) (q (q (q (q (w 0x1c4c1858bc70aba 0x18b433a83230c52 0x3540b18133000a 0x1fc2be81010132) (w 0x43c038803900fa 0xb6c0264071805a 0x1c603880c68133 0x54c28285d10019)) (q (w 0xa0c6c086271826 0x40619c86751776 0xd840c18a930099 0xa2c14189690e6e) (w 0x19d4087847b1776 0x1f4016857d0672 0xbe038802f00ca 0x1c621281350a1d))) (q (q (w 0x49e13e82630c45 0x152011c1cd0045 0x49c337862f1cc2 0x269c01c84270946) (w 0x13405b83230672 0x1c12093c27d081e 0x54e33a8bbb09f2 0x55407f8309023d)) (q (w 0x3fe25883e9026a 0x13416b80b700a9 0x3fc0068a6f197e 0x1c8c3178713024e) (w 0x51c33786290d82 0x269c01c84a3051a 0x140a983230672 0x31c02785870b12)))) (q (q (q (w 0xbc03f80830afa 0x29fc04d4055805a 0x14240c1804b009a 0x269c21384a30a1e) (w 0x27e437a80c70646 0x12e02a802d051a 0x12c01c8339018d 0x2eec14183610097)) (q (w 0xcd207fc02d018e 0x47410581d91e26 0xe44e78d770026 0x68c4cd8289051a) (w 0xb5c174809b016e 0x13402183f906ba 0x3fc0bd81830a0a 0x4cc5dd84a50506))) (q (q (w 0x154016802f018e 0x19d406340138096 0x4e025857d0026 0x52a016c16905a9) (w 0x4cc0b2402f8232 0x12e009810e8087 0x2202ac2e5006d 0x269c02040c78222)) (q (w 0x144a020c5a713fe 0x2bf403e40ff9776 0x43e03e8a510566 0x3a208ec11301d1) (w 0x15ca08fc121026a 0x304c00341278242 0xe2003c2851b66 0x51e1a2835b1bd2)))))))) (q (q (q (q (q (w 0x43405d811b0011 0x2ee088859b029a 0x3aa0a6c2dd021d 0x5564ed81539372) (w 0x2ee0be81490175 0x596087828b1029 0x1cc04580cd03cd 0x289c033416980ca)) (q (w 0x1ecc0754067931a 0x19e03280670ece 0x3ae006821701f1 0x1f1c3e2876b02a5) (w 0x43c773809881f3 0x10614280408133 0x5e2038c48500e1 0x4520a9c34b069a))) (q (q (w 0x5c64c6882913ae 0x1820b9c1330ce9 0x9fc5dd41758226 0x15ca0bbcd8f0cea) (w 0x179c093417582ea 0x273409841278a2a 0x4c64c680d7041a 0x1bc4035826f1591)) (q (w 0x33fc19280ef001e 0x4c43d9875b0f16 0x2d2c5f9400f8976 0x123c3b0406b825e) (w 0x1bcc07780a10b26 0x33fc4e6806d022a 0x26e44c680d7041a 0x3c279875d0eb6)))) (q (q (q (w 0x76c25d806b0842 0x3e039808301b2 0x6a035c5c303c5 0x46c089800d1bd2) (w 0x145400e85730242 0x3c045401b81e6 0x194087809901b6 0x4a2007c0f7029a)) (q (w 0x1942c6832f034a 0x2841a68048803b 0x1ecc4c689cd0cfe 0x19fa024c661179a) (w 0x3e44e6867d0332 0x74024833101de 0x16340418419083e 0x2b543c7401d80ca))) (q (q (w 0x745e585ff055e 0x43c06d81db0b1a 0x3dc0a6806500e6 0x15cc28a8014803b) (w 0x8041b340158a2a 0x7ac2ba8039028e 0x19c2a4801b0226 0x16342b982d71a3e)) (q (w 0x54032851500e6 0x16d403c85bb007a 0x3dc0078183003a 0x43c0b2809901b6) (w 0xf2007c14d00e6 0x22a00ac1d1176a 0x5543ba8015044e 0x163400780d501ba))))) (q (q (q (q (w 0x560a6806500e6 0x54132816901a9 0x53403280730b1a 0x16d43cb400f801e) (w 0xa2c0e8803d0d12 0x43a00ac14d021e 0x76045847d0f0e 0x5606a814d002a)) (q (w 0x1260258bf1021d 0x1cc01e85bb0f2d 0x5407b810f0516 0x5640064067829a) (w 0x6c079862f0bce 0xa2036c3391c7e 0x1e40f240298062 0x534039803181ba))) (q (q (w 0x1f4a050c01501ee 0x2407483e702d6 0x58c4d3862d0226 0x1b409383930cea) (w 0x19c00781650142 0x283459940a189d2 0x252206bc4b708fa 0x16d43648039019a)) (q (w 0x524030851509d2 0x43c0a680d70276 0x3b1409e836881bb 0x316448140f38426) (w 0x43c14587150b6a 0x10f4158830a81f3 0x1f1c3e2873b0e1e 0xe406e8902825f)))) (q (q (q (w 0x524030851501e6 0x59408780d70276 0x3e4100812f029a 0x14540798039068a) (w 0x18423d828b02ca 0x53406b81490276 0x35c0508031021e 0x5340398067001e)) (q (w 0x3aa018c01501ee 0x374c00480e902d6 0x24ca050c1270226 0x18b405080dd8096) (w 0x53414581630c56 0xcfc4d3820f021e 0x2640b281770672 0x53402440a181b6))) (q (q (w 0x2440b680f481d3 0x14547748dd3001a 0x3fc1e9842301d2 0xcfc1a082d70a1a) (w 0x5dc10789a70672 0x2640b2818301b6 0x24477e81c681d7 0x16d40b084388123)) (q (w 0x87405887150166 0x1ec0b683630122 0xf9c20483b502a2 0xd044ba84fb011a) (w 0x83c4d38339067e 0x18b428a818302ee 0x7b8dfa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7261357677332027069981705548005399),(1,1053968765165699183),(2,17046683768),(3,9408924974860010332318),(4,990907380299677786),(5,10403119255),(6,13825851550),(7,138554572718137),(8,4686035998008135835672),(9,132506855604333),(10,17114251321),(12,9335151508813493272732),(13,8781713157805925949530),(14,1008906380142927929),(15,342309858516942869),(16,139104396075128),(17,127005875314838),(18,71335294362929935181734050),(19,495452590168391718),(20,129206375194810),(21,9408974513348882677811),(22,824256599485046939),(23,67103500501866938325287002),(24,131953609941049),(25,837769596450570334),(26,9335151509363249217723),(27,11274756136),(28,12483231802),(29,16108036264),(30,15436021862),(31,1697926885017354271),(32,1139543212782067865),(33,9335065933272539480154),(34,1376393),(35,1058457525413044379),(36,128655075246137),(37,15704457325),(38,10201530392),(39,17114734817),(40,1139543212916842721),(41,2916589),(42,11275280441),(43,69826572509281),(44,140203907703009),(45,1777816),(46,1139543212849635550),(47,22951747615),(48,13691617436),(49,9003069580890380656823),(50,16912449656),(51,131956831862841),(52,131953275003048),(53,1765480880501809182),(54,76473266012301006999085146),(55,2064629),(56,72846082657520305287700573),(57,16107110512),(58,23576378033471526839533598),(59,8892371076208338976932),(60,1080992561953177711),(61,12756621788410725814947303421296184779295329238210294259081278),(62,12214796342),(63,15704457322),(64,4685909874125402480644),(65,983045),(66,72846340934462485942624432),(67,1612415125469118560),(68,1139544862318485691),(69,15033368672),(71,4685981958111276548134),(73,460568705424967415046882156599),(74,1720571878760570927),(75,1270046982769172501),(76,12215058489),(77,11275272232),(78,8855509139100660187321),(79,824250549083619368),(80,9335092956518228377657),(81,1144046259231064184),(82,886396200846194710691126198302),(83,1144052859925217400),(84,1139542659670933687),(85,140204713058491),(86,123709958095056),(87,1058459174680486046),(90,1040438178900009129),(93,76473228907119483609620570),(94,13020618931),(95,1071985919098757325),(97,6912622614),(99,8117513259417175564378),(100,23576045938027306682605586),(101,7748813913771533134155704107974702),(102,15033368671),(104,89620802109591),(105,1148557008972808379),(106,2089050),(107,69826572460123),(109,12215189561),(110,15704457266),(111,8892371076209278525598),(112,255039224581425708654999519236),(113,999920077112557658),(114,102266796187704),(115,1747438439814627332),(116,15704965177),(117,9335092956520510832697),(118,458757),(119,1769956437951479812),(121,584378731273525578213503639642),(123,139650191573049),(125,132506252026009),(128,9335137998565172584635),(129,213860246470686),(130,8486430116046624325785),(131,1148520721598857366),(133,87421711769690),(134,14161297498),(135,12214280246),(136,102814874558554),(137,129206375243866),(138,215509513912350),(139,102815008776282),(140,873801142919979098),(141,129206240960602),(142,8670969634721139105882),(143,8670983145520021233754),(144,129206509461594),(145,139653010489403),(146,76473229073771915504124092),(147,1062978720179544154),(148,68726724984868),(149,140195316719713),(150,13208332666024390746135),(153,139103322218586),(154,123710025097306),(155,1139543209426747561),(156,123710024704090),(157,139103053652058),(160,9371999958216127406176),(161,9335151512109880639664),(162,13020651699),(164,139103053258842),(165,999920077649428570),(166,12214804537),(169,4259921471596003675859214099147958208438665220),(171,76473450484245343990407337),(173,3088505),(174,139103053381722),(175,115463853326510728799469599),(177,139104597409882),(178,15906291769),(179,8633923006042702536882),(183,123153356218418),(184,1860202158906335278),(185,1139540463197847642),(186,71939794188743395593388122),(187,9335115474516768530585),(191,121),(194,1008894837821505688),(197,31132459499919444575141892),(211,71335294173751263377039523),(217,3579091720554154237956),(219,1878217106232451076),(222,572025878662791172),(225,1085498367919579305),(232,17114652897),(238,12987016787981905911887),(240,2877975834164675854366),(244,7248207913),(247,139649252048953),(263,139103322218685),(264,9335061410429848117417),(272,68723436609561),(277,1022595298863129988764430729307),(284,8389533787),(291,25301565622),(301,139650460008499),(306,17114685665),(312,1540357528612962398),(329,11437553315291949621273),(334,1085496718316355740),(342,28253716501),(348,210015244501039),(354,186928252256296),(417,9335137992517120098464),(423,77078356133926475786576055),(437,123157517115488),(440,572023680512254008),(454,1044962122311393487),(455,13826056386),(473,417),(483,131952670662715),(492,1523770),(493,12483739769),(498,572019281996030043),(504,210015244394575),(550,51681006379033),(554,208915598811213),(566,8389492827),(606,96768365944985),(613,169328549060628),(624,210029673177119),(635,1085496718316200105),(651,27717001247),(655,17114595486),(667,208915598770267),(668,123160269275287),(669,134705678049449),(714,991257),(717,1058449279075770522),(743,123157785346099),(744,132503769047200),(746,17114734827),(748,132507192090782),(766,127006143865001),(784,102265856090152),(788,3538994),(863,3473458),(864,3448882),(868,9335124487216131694765),(872,572019282264465449),(873,3219739),(874,231455587180585),(875,3506226),(884,22951878678),(894,139104597401825),(895,3547445),(896,227065191194718),(899,563009331009093652),(907,991287),(908,23891779661),(914,3416411),(922,25502392365),(925,3449173),(949,3449189),(955,231453707952153),(957,3383659),(960,2973746),(969,102816686727334),(971,7382818866),(976,1062978719843999914),(979,572023679236948024),(998,14130485216627722174506),(1008,8389533793),(1014,69825297080375),(1030,132503500611744),(1078,1062978718233223331),(1148,8120631346),(1154,139104127639708),(1158,3383607),(1169,1099007517198532786),(1171,2809948),(1172,8120926233),(1176,3481957),(1177,884786),(1178,127005875388585),(1179,3481959),(1194,1630365194897940522),(1195,1071985917487964323),(1196,8120631351),(1198,1085494518957334697),(1204,3383346),(1208,196835533447247),(1222,3383679),(1225,3416405),(1228,51683220971545),(1231,7248240676),(1232,3514709),(1234,25703686200),(1235,16980213949),(1241,495452587550982185),(1247,17114734823),(1254,1720444884227645487),(1255,139100771770522),(1261,3416421),(1263,23019331640),(1270,210015244525630),(1273,1612358493171146790),(1276,3383355),(1279,139104396091548),(1289,1558298803558899738),(1299,3383639),(1300,3449175),(1301,6912983090),(1303,8389402701),(1309,3088725),(1316,69827109306430),(1329,139104597278877),(1334,100617260703910),(1339,884828),(1345,414361955399401497),(1346,25502392349),(1349,884761),(1358,3416114),(1359,3416123),(1361,991291),(1367,2785305),(1370,62129319977054),(1379,17114685615),(1386,28253716516),(1397,1071983718196240547),(1407,1220644),(1408,6308806706),(1413,32989107339305),(1426,1085495068377850032),(1428,3088476),(1431,3449191),(1435,230905965559902),(1453,22952468574),(1459,195720653922345),(1463,60480052510790),(1465,66526762287160),(1471,572019282264465502),(1475,132507057873052),(1484,1657393389933281360),(1485,1891580569482674205),(1492,12483739699),(1493,753705),(1494,17114734767),(1501,139103322218668),(1512,123156108107928),(1513,129205234262179),(1514,8120582185),(1520,123707676033181),(1521,122607895969951),(1528,884791),(1532,1067481766225600674),(1533,1139539910891815085),(1537,846779546229547167),(1550,210015244476478),(1560,8892402629444485013660),(1563,69826236997735),(1581,139650460008569),(1587,6510305330),(1594,1720444883825385569),(1629,414364154825424916),(1630,100617260753065),(1638,8523669583),(1652,208915598811195),(1669,483369),(1670,8120631337),(1680,62129588027433),(1685,7382859879),(1688,188025011920918),(1699,196819964190787),(1701,22818037837),(1708,17114685671),(1709,9335137999664885547210),(1723,139100771729578),(1726,1630372891680661546),(1727,3691323417),(1739,335892),(1740,1139544862318403771),(1744,335897),(1750,76473598080719780161757392),(1755,228704727261209),(1757,279253966913945625),(1773,12684927138),(1777,69826371182683),(1779,139101912670395),(1798,139104060408012),(1812,101166815191200),(1826,139104060407995),(1830,195721459228713),(1955,1540359730857066590),(1963,1144037463138041952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2195390 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x16d410087cd0d09 0x143c1e980bf0af2 0xb5c074851500f6 0x43c1a283230516) (w 0x13140c1820f134e 0xce401c80a101d6 0x36c04c816502ee 0x12203dc0f7029a)) (q (w 0x269c19c807b0052 0x19c018808b02ee 0x26406d800f002a 0xc7a007c14d02ca) (w 0x3cc319851b0232 0x46c28d8572802b 0xf407d816e8053 0xa1425e80070a9a))) (q (q (w 0x3ec0a6801c800f 0x7606d800f0132 0x262018c2c10a69 0x12600780db01f6) (w 0x1112033c1c30079 0x1ee5148b2f025a 0x2e6c39a815313d9 0x1ec3af87b90f8e)) (q (w 0x3640878385145e 0x22c07b80830132 0x3c0108065019a 0x12400e80d5029a) (w 0x5340b280db00ce 0xc42224067801e 0xe1459b8a29165e 0x70c01e80030063)))) (q (q (q (w 0x59408780db00ce 0x7406a80f7001e 0xe0a68049019a 0x3a42e980310079) (w 0x3c08780030b6a 0x33400e80d501ee 0xf2001c14d0092 0x1cc03c85bb0036)) (q (w 0x30c408c400f8b6a 0x34200dc1110052 0x74c16682d505d6 0x78200ec017028a) (w 0x1e8c2e482570a2e 0x12c69540319492 0x12601e85c50ab6 0x11ec2ad804b14ed))) (q (q (w 0x1f4049803880cf 0x2365bf800480f7 0x23e2043c141010d 0x45c2ec40918c42) (w 0x44c004801b8036 0xbe086802e8013 0x166a021c9570085 0x18401780938222)) (q (w 0x10c089811b1bce 0x24140ba402f8266 0x15a431680348087 0x45c071814b0226) (w 0xd62f485e7001a 0x145401a86c9005d 0x4e4006402f8266 0xd62f485e7006a))))) (q (q (q (q (w 0xc6c2bd811b0289 0x3419e81110432 0x4e409a86c90086 0x1454099802f006a) (w 0x19ac088831a805f 0x47201acd9913fe 0x25c22c40438276 0x25e4c98725086e)) (q (w 0x26614c8de70635 0x44c004886d0219 0x167400d80990276 0x6e23e8b288013) (w 0x23e204cc7810ac5 0x14c33a40a184b6 0x14e3d289db0672 0x52c706810b1209))) (q (q (w 0x2412058c1390086 0xce433a831b0212 0x2fe4ac88ac8167 0x2c637e862d0161) (w 0xf1a068cbe11209 0x307415c81e1126a 0x36615e84c509c2 0x1bf43168133023d)) (q (w 0x38e55183d881b7 0x342057c0b3015d 0x35dc33a82e900d2 0x1bf431783390152) (w 0x35dc5dd80ae80d3 0x2be37e862f17f6 0x46c2b681451aed 0xce433b8019018e)))) (q (q (q (w 0x9fc0d3801481a3 0x4ec48280610426 0x43200ac3390292 0xce406880190126) (w 0x31c090800c8033 0x18b448282110166 0x19d400a80190c5e 0x21d200ac339002a)) (q (w 0x6c1b54019955e 0x8aa00dc0030c86 0xce405d409388fa 0x4ec07980608167) (w 0x1b6482851500da 0x146c2b984110085 0x434006890500c2 0x11c08b81110232))) (q (q (w 0x2f4c5fd8d770432 0x18619c89cf0532 0x190a011cb5b0045 0x11f449440bb82b6) (w 0xd82063c8cd10fa 0x57453140d18672 0x3a60b185a913fe 0x188a075c17b06c5)) (q (w 0x3ac2ec800d084a 0x167414282e9197a 0x221a079c6fd0c5e 0x12403f40f58b2a) (w 0x3de19c81668093 0xa4c698802f0071 0x2abc39b890d144e 0xbe06281d1000a)))))) (q (q (q (q (q (w 0x134017804b1515 0x88c03a402f82fe 0xd1437484cb056e 0x2643a286ff00be) (w 0x2dc54e86291b76 0x17e02680c50516 0x5fc03e8003005d 0x10e40ce801e805f)) (q (w 0x163c2c8837d0a4a 0x24cc58089310e6e 0x1cc26286bf12d2 0x1f414581d1000a) (w 0x38a4006401f82fe 0x7c09980db0162 0x37401782f50306 0x7e0bf807d0516))) (q (q (w 0x73437e862f14d9 0x2a401c828d01ba 0x7e0bf801f05d2 0x35c00a87ed0071) (w 0x5fc0458073019a 0x1f400f8d59000a 0x4ac046402f82fe 0x22c039802f00fe)) (q (w 0xbe0bf801f019a 0x33454f87450045 0xbc0bf85fd0072 0x18b4021401f803e) (w 0x12c409986fd1c1a 0x2dbc6f1808b0afa 0xe142dd80571a56 0x22c0668ab48047)))) (q (q (q (w 0x1cc011800504ca 0x8e00f817f007a 0xbe03e800300bd 0xf403f85b71a55) (w 0x8c0258073003e 0x2fc403e401f82fe 0x4c61b402382fe 0x10e00f802100fe)) (q (w 0x2d400b8ddb06b9 0x10c01e809f00ee 0x7c14281db05d2 0xbc0208156802f) (w 0x8403f801300f6 0x334021803d003e 0x13422681b2805f 0xbc2da81c30082))) (q (q (w 0x7c041808b019a 0xbe021803d00fa 0x268455780fb0099 0x1f4017828b0dae) (w 0x4da00bc01f002e 0x2c94337402f85d2 0x10e0a189a70b4e 0x10a02bc02f01c5)) (q (w 0xba4142854d0a76 0x7c02b80168087 0x109409a80ac80af 0x3a43178cbd001a) (w 0xa1417480eb0266 0x15c1ed801680eb 0x5c00d801500ef 0x175c6d6401580ae))))) (q (q (q (q (w 0x91c0578e45084a 0x5c00a86fd0c8a 0x15c00f80030b3a 0x6e38b88a2802b) (w 0x21c25d8c751e8d 0x2634513852b0cf2 0x190c3d587a3126e 0x5400b80570006)) (q (w 0x1e8c3808540802b 0x12ec5b9864306f6 0xc47c801680f7 0x21e02b88a10516) (w 0x1534315800300f6 0x15c00a80e90036 0x3200ac01f002e 0x6e19c80d11806))) (q (q (w 0x25c06586d302e1 0x26943d287a30572 0x11f432187a7007e 0xbfc043803f898a) (w 0x5c001801500ee 0xd40b9401580ae 0xd66cc862f0672 0x131400189df04e1)) (q (w 0x6c334808480f7 0xa142a6895d0202 0x1ec6cc862f0c56 0x3ec03b805b006a) (w 0x7c00b8057002a 0x35462d8004802b 0x5e00f802f002a 0x6e3458be30a3d)))) (q (q (q (w 0x10c470825b1455 0x12cc01ac01f005e 0xba400d801711ae 0x5e00a801f050a) (w 0x22b414588f90009 0x104003401b8006 0x1f4055828b0066 0x5400b8005019a)) (q (w 0x5405f4007803e 0xce00380170006 0x1c01980ab01c9 0x1e00f80170006) (w 0xb9c2e384c70001 0x1e5c01a80c30eea 0x76c12d8a9d11f2 0x14474802f057a))) (q (q (w 0x7c02188e1070a 0x5402780f300ea 0x3d2000c01f000e 0x5e010805901f6) (w 0x2ea447c80131265 0xc00b801b0156 0x400f8007002a 0x1e1f280608003)) (q (w 0x1c940ee87c501b1 0x24c4938a130eb6 0x1cc003803d08fa 0x3f414c83390116) (w 0x28c0308005139e 0x1fa003c17f0002 0x26c03980070da2 0x5fc002808b0002))))))) (q (q (q (q (q (q (w 0xb8c1468a82800f 0x34c026847d0072 0x26c5638d59020a 0x104406a808b0002) (w 0xe200ac68b0d12 0x14e44fc816b020e 0x1d9c34484110a3e 0x68c00a804b0a46)) (q (w 0x404d80070d16 0x4c4cf400782fe 0x404d81a30042 0xa0c0ae4013800e) (w 0x27fc0c28e4506c2 0x3dc088811705d6 0x3a43178339139e 0x540098038802b))) (q (q (w 0x1d4a00bc0070042 0xbac509804d0eee 0xa6407e80f708fa 0x22c0098039139e) (w 0x4e00b80070042 0x2400bc12307b1 0x2600385d50002 0x40918055007d)) (q (w 0x28200dc0011eae 0x400d801f83de 0x1764012802c8037 0x18ac09f8d5b053a) (w 0x2247228bd3008e 0xce44e782991aee 0x17542ce80090036 0x2600980070002)))) (q (q (q (w 0x406a8015002d 0xdc200ac009000e 0x22d402a86470062 0x5e00084b30246) (w 0x6e44785cf17a9 0x400d8017003d 0x14bc4b880e0802f 0x289c31082911a8e)) (q (w 0x1e8c0768a9d126e 0x191406387a50f56 0x178402a814f020a 0x1a2428f89bf0b6a) (w 0xaf40008017175a 0x540048013000e 0x644141821e8027 0x2f4416a85d106c2))) (q (q (w 0x35dc07b82eb0016 0x4c19c89cf0532 0x7a2003c0070012 0x1f4000809b0096) (w 0x319a004c17f000e 0x6dc08a400b8516 0xd2c1a687750716 0x6e404789f3004e)) (q (w 0x2414036800f007a 0x204026800b0166 0x8403980cd0146 0x1f404180050012) (w 0x22c000809b000e 0x2c06a400982fe 0x22c003807d0012 0x16ec4d9400782fe))))) (q (q (q (q (w 0x402a8d0c8013 0x191451d82c48017 0x402a800b0002 0x190c0298090801f) (w 0x222401b82eb0686 0x400781830016 0x2fe2005c717000e 0x35dc02e816b003a)) (q (w 0x1446cc862f139e 0xce44ff81810ba2 0x3c0f4807c801f 0x19c68580391c8a) (w 0x404d80070092 0x1a007c07f0096 0x3c0024013809e 0x82007c00b0026))) (q (q (w 0xe2005c00f0016 0x34844fc82891aee 0x404d8b670ece 0x1dec03c89550402) (w 0x26c03f8b670ece 0x3e0bf80730002 0x8c4fc834f0071 0x1d9c007800503a2)) (q (w 0x1c025807f16ce 0x5fc000809b00e6 0x41e3400f8016 0x1c0078265000a) (w 0x492009c00b02fe 0xec04e838d0802 0x41af86fd0c56 0xce433a89050302)))) (q (q (q (w 0x2401e80af0bce 0x1cc034807d0516 0x99400280010136 0x84c3d0400182fe) (w 0x2bc0008bbb0cd2 0x2c0bf80130072 0x1c00786fd0c56 0x2dc6cb809a8003)) (q (w 0x3ac06f4007809a 0x1c004c28505d2 0x1c5c00c400782fe 0xc32187a51326) (w 0x19ec6db400b800e 0x1fc02f8a9d1b76 0x3e145804d0096 0xe2009c33706c1))) (q (q (w 0x2e1c0c080130442 0x35fc04d82850386 0x1403e800f0ba6 0xc0058065009a) (w 0x1e0278001000e 0x2ec001800900a9 0x2bac08689228013 0x49c014838f017a)) (q (w 0x24cc15581288017 0x12c03281a31b2e 0x3ec04d400f8002 0x24003800f0027) (w 0x5623d8070801f 0x34c4294857d0015 0x1cdc39e8a271262 0x33c0068015086a)))))) (q (q (q (q (q (w 0xbac40680f10182 0x13dc02285d30306 0x13dc04d81a315fe 0x2e000800500ca) (w 0x2eac585865d1265 0xa2c009800100ca 0x3c005800300fa 0x4004800700de)) (q (w 0x36840644007809e 0xa440c58443014a 0x26041828b051e 0x1cd4542871901cd) (w 0x1b044b487b90ece 0x138404a81030012 0xecc3a287750f8a 0xf40328083199a))) (q (q (w 0x32ea004c001000a 0x2e19884950172 0x1e0bf80070011 0x26000828d0055) (w 0x1c006c5d501ba 0x3344cc400782fe 0x4032808b0916 0x20c15e81bc801f)) (q (w 0x4002808b00ca 0x122c00780108027 0x1f400080650116 0x1c0bf80050026) (w 0x432003c17f001a 0x1fa006c06317a6 0x17f4006809b1c9a 0x35f2007c00100ca)))) (q (q (q (w 0x1d9c03f82010ef6 0xa64007800d0632 0x33a433080390646 0x3600080650b1a) (w 0x3e2c682ad0e0d 0x1942fe86d50135 0x3c01c40118002 0x11b400687b90022)) (q (w 0x3e00080650b1a 0x45403583f11731 0x1cd422a80ee8023 0x560d28ad48027) (w 0x1cec00a8d4b01dd 0x2c00880130f72 0x1f4145815f139a 0x1942c68083001e))) (q (q (w 0x1e343e28001000a 0x1c03983b30e06 0x2e000806f02fe 0x3e2fe89f90071) (w 0x1ecc6ac800912d1 0x2c06a84850cbe 0x19400380730b1a 0x32004c00102fe)) (q (w 0x4032858d0a6e 0x1cc11c80648017 0x360bf80070002 0x1fc49181d30219) (w 0x28c72687930532 0xc16b80650136 0x1dac006800f0002 0x1bc00587b90f66))))) (q (q (w 0x14001800700e6 0x240e8800102fe 0xc3f0808a8007 0x5fc032800700e6) (w 0x8e406a40038002 0x29c039800100ca 0x4003817f0006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := (R u50 (R u42 (R u36 Z1707 36) 42) 50)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3934,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1004,(R u71 Z1991 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4028,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1202,Z2333,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z596,Z1430,Z2472,Z3572⟩,⟨(R u96 Z781 96),(R u43 (R u36 Z1751 36) 43),Z2755,Z3806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3952,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),(R u36 Z2028 36),Z2908⟩,⟨⟨(R Z391 u41 41),Z4069,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u121 Z1261 121),Z2365,Z3333⟩,⟨Z633,(R (R Z1480 u95 95) u125 125),(R (R (R u50 (R (R Z2562 u34 34) u49 49) 50) u52 52) u58 58),Z3621⟩,⟨(R u50 Z858 50),Z1852,Z2783,Z3854⟩⟩,⟨⟨⟨Z162,Z3978,Z162,Z162⟩,(R u70 Z1102 70),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,Z4134,Z474,Z474⟩,Z1330,Z2392,Z3401⟩,⟨(R u70 Z670 70),(R u96 Z1523 96),(R Z2641 u123 123),Z3715⟩,⟨Z919,(R Z1900 u69 69),Z2814,Z3880⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4006,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),Z2304,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z544,Z4157,Z544,Z544⟩,Z1385,(R Z2430 u107 107),Z3509⟩,⟨(R u7 Z706 7),(R (R u96 (R Z1637 u95 95) 96) u128 128),(R (R Z2721 u49 49) u61 61),Z3761⟩,⟨(R Z974 u52 52),(R u70 Z1949 70),Z2840,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1027 u5 5),(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4033,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1216,(R u42 Z2340 42),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨Z609,Z1442,(R Z2482 u128 128),Z3578⟩,⟨(R u1 Z795 1),(R u43 Z1760 43),(R u50 Z2760 50),Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3964,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1073 6),(R Z2059 u100 100),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z405 65),Z4074,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u26 Z1274 26),(R Z2377 u106 106),Z3341⟩,⟨(R u6 Z642 6),(R u26 Z1488 26),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3653⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1874 u5 5),Z2794,Z3861⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3982,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R (R (R Z2270 u100 100) u106 106) u107 107),Z3092⟩,⟨⟨(R u43 Z493 43),Z4138,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1346 u59 59),Z2396,Z3432⟩,⟨(R u70 Z677 70),Z1550,(R Z2646 u123 123),Z3721⟩,⟨Z929,(R u6 Z1914 6),Z2820,Z3884⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4010,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1167,Z2311,Z3201⟩,⟨⟨Z560,Z4161,Z560,Z560⟩,(R u96 Z1406 96),Z2435,Z3515⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),Z2729,Z3776⟩,⟨Z978,Z1958,Z2845,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u71 Z2004 71),Z2892⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4042,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u26 Z1226 26) 57),Z2345,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z616,(R Z1454 u61 61),(R Z2486 u128 128),Z3593⟩,⟨(R u65 Z830 65),(R (R Z1796 u100 100) u107 107),(R u50 Z2766 50),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3970,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z417,Z4082,Z417,Z417⟩,(R u26 Z1281 26),Z2382,Z3375⟩,⟨(R u6 Z650 6),(R u26 Z1500 26),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3661⟩,⟨Z900,Z1881,(R Z2804 u114 114),Z3868⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3988,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1126 7),Z2276,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R Z522 u107 107),Z4143,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1372 u123 123),Z2410,Z3441⟩,⟨(R u7 Z691 7),(R Z1558 u32 32),Z2691,Z3735⟩,⟨Z937,(R u6 Z1925 6),Z2829,Z3897⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4014,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1187 u32 32),(R Z2323 u125 125),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,Z1410,(R Z2459 u64 64),Z3546⟩,⟨Z739,(R u65 Z1684 65),Z2742,Z3783⟩,⟨Z995,(R u7 Z1968 7),Z2850,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u36 Z2017 36),Z2901⟩,⟨⟨(R u1 Z376 1),Z4046,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1255 121),Z2357,Z3320⟩,⟨Z625,(R (R Z1476 u95 95) u125 125),(R u121 Z2529 121),Z3606⟩,⟨Z845,(R (R u36 (R Z1822 u34 34) 36) u52 52),(R u50 Z2771 50),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3974,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),(R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u44 44) u58 58),(R u121 Z2973 121)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4087,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R (R u26 Z1293 26) u58 58),(R u43 Z2387 43),Z3384⟩,⟨(R u70 Z661 70),(R u96 Z1511 96),Z2624,Z3708⟩,⟨Z907,Z1889,Z2808,Z3876⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4000,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1139 71),(R (R Z2299 u41 41) u61 61),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z527,Z4153,Z527,Z527⟩,(R u26 Z1377 26),Z2418,Z3469⟩,⟨(R u7 Z700 7),(R u96 Z1630 96),(R (R Z2699 u100 100) u114 114),Z3756⟩,⟨Z947,(R u70 Z1941 70),Z2836,Z3902⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4023,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 Z1194 96),(R Z2328 u125 125),Z3211⟩,⟨Z578,(R u96 Z1420 96),Z2465,Z3566⟩,⟨Z772,(R (R (R Z1745 u100 100) u106 106) u114 114),(R Z2751 u125 125),Z3789⟩,⟨Z1000,(R u7 Z1976 7),Z2858,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3935,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,(R u71 Z1993 71),(R Z2882 u52 52)⟩,⟨⟨Z315,Z4029,Z315,Z315⟩,(R u96 Z1204 96),(R u42 Z2334 42),(R (R Z3236 u59 59) u64 64)⟩,⟨Z599,Z1431,Z2474,Z3574⟩,⟨(R u96 Z784 96),(R u36 Z1752 36),Z2756,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3961,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1065 6),Z2039,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z396 65),Z4071,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1263 u90 90),Z2369,Z3335⟩,⟨(R u6 Z635 6),Z1481,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3623⟩,⟨(R u50 (R u26 Z860 26) 50),Z1860,Z2787,Z3858⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3979,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1103 70),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u43 Z481 43),Z4135,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1334,(R u43 Z2393 43),Z3422⟩,⟨(R u70 Z673 70),(R Z1532 u90 90),(R Z2642 u123 123),Z3716⟩,⟨Z921,(R Z1901 u69 69),Z2815,Z3881⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4007,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z2306,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4158,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 Z1389 26),(R Z2431 u107 107),Z3510⟩,⟨(R u71 Z714 71),(R (R u96 (R Z1638 u95 95) 96) u128 128),(R (R Z2722 u49 49) u61 61),Z3762⟩,⟨(R Z975 u52 52),(R u70 Z1950 70),Z2841,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,(R u71 Z2000 71),Z2886⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4034,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u26 Z1220 26) 57),(R u42 Z2341 42),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨Z610,(R Z1450 u61 61),Z2483,Z3579⟩,⟨(R u1 Z804 1),(R u43 Z1763 43),Z2762,Z3826⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u6 Z1074 6),(R Z2060 u100 100),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z409 65),Z4075,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u26 Z1275 26),(R Z2378 u106 106),Z3352⟩,⟨(R u6 Z644 6),Z1490,Z2594,Z3654⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1875 u5 5),(R Z2800 u114 114),Z3862⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3985,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),(R (R (R Z2271 u100 100) u106 106) u107 107),Z3093⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,Z1350,Z2398,Z3433⟩,⟨(R u70 Z679 70),Z1552,Z2678,Z3722⟩,⟨Z931,(R u6 Z1915 6),Z2821,Z3885⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4011,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,Z2315,Z3202⟩,⟨⟨Z562,Z4162,Z562,Z562⟩,(R u96 Z1407 96),Z2437,Z3517⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),Z2730,Z3778⟩,⟨Z984,(R u7 Z1962 7),Z2846,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z2005,Z2895⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4043,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1229 57),(R u42 Z2346 42),Z3317⟩,⟨Z618,Z1460,(R Z2487 u128 128),Z3596⟩,⟨(R u65 Z832 65),(R (R Z1797 u100 100) u107 107),Z2767,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),(R (R Z2112 u106 106) u107 107),(R u121 Z2943 121)⟩,⟨⟨Z421,Z4084,Z421,Z421⟩,(R u26 Z1283 26),(R u43 Z2383 43),Z3376⟩,⟨(R u6 Z651 6),(R Z1505 u32 32),(R (R Z2619 u52 52) u59 59),Z3663⟩,⟨Z902,Z1883,(R Z2805 u114 114),Z3873⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3997,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1127 7),Z2278,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R Z524 u107 107),Z4144,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1373 u95 95) u123 123),Z2411,Z3443⟩,⟨(R u7 Z694 7),(R u96 Z1624 96),(R (R Z2694 u100 100) u114 114),Z3737⟩,⟨Z939,(R u70 Z1935 70),Z2833,Z3898⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4015,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1189 u32 32),(R Z2325 u125 125),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,Z1411,(R (R Z2460 u44 44) u64 64),Z3550⟩,⟨(R Z760 u32 32),Z1687,(R Z2747 u125 125),Z3784⟩,⟨Z996,(R u7 Z1971 7),Z2855,Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3949,Z35,Z35⟩,Z1048,Z2019,Z2904⟩,⟨⟨(R u1 Z379 1),Z4047,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1257 121),Z2358,Z3321⟩,⟨(R Z627 u69 69),(R (R Z1477 u95 95) u125 125),(R u121 Z2531 121),Z3610⟩,⟨(R u50 Z852 50),(R (R (R u36 (R Z1823 u34 34) 36) u44 44) u52 52),Z2777,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3975,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),(R (R u42 (R (R Z2142 u34 34) u41 41) 42) u58 58),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨Z448,Z4088,Z448,Z448⟩,(R (R u26 Z1294 26) u58 58),(R u43 Z2388 43),Z3385⟩,⟨(R u70 Z664 70),Z1516,Z2626,Z3710⟩,⟨Z911,Z1890,Z2811,Z3877⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4003,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R (R Z2301 u41 41) u61 61),Z3158⟩,⟨⟨Z528,Z4154,Z528,Z528⟩,(R u26 Z1378 26),Z2422,Z3470⟩,⟨(R u7 Z701 7),(R u96 (R Z1634 u95 95) 96),Z2700,Z3758⟩,⟨Z951,(R u70 Z1944 70),Z2837,Z3903⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4024,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,Z2329,Z3231⟩,⟨Z579,Z1421,Z2466,Z3568⟩,⟨(R u96 Z775 96),Z1746,(R Z2752 u125 125),Z3801⟩,⟨Z1001,(R u7 Z1977 7),Z2859,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3936,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u71 Z1994 71),(R Z2883 u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4030,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1207 96),(R u42 Z2335 42),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z601 u5 5),Z1433,Z2476,Z3575⟩,⟨Z787,(R u43 (R u36 Z1754 36) 43),(R u50 Z2758 50),Z3818⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3962,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),Z2045,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z399 65),Z4072,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u26 Z1271 26),Z2371,Z3337⟩,⟨(R u6 Z638 6),(R u26 Z1486 26),(R (R (R u50 (R (R Z2565 u34 34) u49 49) 50) u52 52) u58 58),Z3629⟩,⟨(R u50 (R u26 Z863 26) 50),Z1866,Z2788,Z3859⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3980,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1105,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u43 Z484 43),Z4136,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1344 u59 59),(R u43 Z2394 43),Z3425⟩,⟨(R u70 Z674 70),Z1547,(R Z2644 u123 123),Z3718⟩,⟨Z926,Z1905,Z2817,Z3882⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4008,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1158 u95 95),Z2307,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z551 u44 44),Z4159,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u26 Z1390 26),(R Z2433 u107 107),Z3512⟩,⟨(R u71 Z717 71),(R (R u96 Z1639 96) u128 128),(R (R Z2726 u49 49) u61 61),Z3763⟩,⟨(R Z976 u52 52),(R u70 Z1951 70),Z2843,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u71 Z2002 71),Z2889⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4039,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u26 Z1223 26) 57),(R u42 Z2342 42),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨Z612,(R Z1451 u61 61),(R Z2484 u128 128),Z3589⟩,⟨(R u65 Z821 65),Z1784,(R u50 Z2764 50),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3968,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1076 6),(R Z2062 u100 100),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z411 65),Z4076,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u26 Z1277 26),(R Z2380 u106 106),Z3372⟩,⟨(R u6 Z647 6),Z1491,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3656⟩,⟨(R (R Z897 u90 90) u114 114),(R Z1876 u5 5),(R Z2801 u114 114),Z3863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3986,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),(R (R Z2272 u106 106) u107 107),Z3094⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,(R (R Z1370 u95 95) u123 123),(R u43 Z2399 43),Z3437⟩,⟨Z682,Z1553,Z2680,Z3724⟩,⟨Z933,(R u6 Z1920 6),Z2823,Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4012,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1176,Z2317,Z3204⟩,⟨⟨Z563,Z4163,Z563,Z563⟩,(R u96 Z1408 96),(R (R Z2456 u44 44) u64 64),Z3519⟩,⟨(R u71 Z730 71),(R u65 Z1676 65),Z2736,Z3780⟩,⟨Z986,(R u7 Z1965 7),Z2847,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z2011,Z2897⟩,⟨⟨Z368,Z4044,Z368,Z368⟩,(R u57 Z1234 57),(R u42 Z2348 42),Z3318⟩,⟨Z619,Z1462,(R u121 Z2525 121),Z3598⟩,⟨(R u65 Z837 65),(R u36 Z1806 36),Z2768,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3972,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z4085,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R (R u26 Z1291 26) u58 58),Z2384,Z3380⟩,⟨(R u6 Z653 6),(R u96 Z1509 96),(R (R Z2620 u49 49) u59 59),Z3670⟩,⟨Z903,Z1884,Z2806,Z3874⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3998,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1129 7),Z2280,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R Z525 u107 107),Z4145,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1374 u95 95) u123 123),Z2412,Z3446⟩,⟨(R u7 Z695 7),(R u96 Z1625 96),(R (R Z2696 u100 100) u114 114),Z3739⟩,⟨Z942,(R u70 Z1938 70),Z2834,Z3900⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4017,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1191 96),(R Z2326 u125 125),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z576,Z4167,Z576,Z576⟩,(R u96 Z1418 96),(R (R Z2461 u44 44) u64 64),Z3563⟩,⟨(R Z763 u32 32),(R (R (R Z1743 u100 100) u106 106) u114 114),(R Z2748 u125 125),Z3786⟩,⟨Z998,(R u7 Z1973 7),Z2856,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3950,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),(R u36 Z2022 36),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z382 1),Z4063,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1258 121),Z2359,Z3327⟩,⟨(R Z628 u69 69),(R (R Z1478 u95 95) u125 125),(R u121 Z2532 121),Z3613⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R (R u36 Z1824 36) u44 44) u52 52),Z2781,Z3840⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,(R u70 Z1099 70),(R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58),Z3052⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4089,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1322,(R u43 Z2389 43),Z3386⟩,⟨(R u70 Z667 70),Z1517,Z2627,Z3712⟩,⟨Z913,Z1892,Z2812,Z3878⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4004,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R (R Z2302 u41 41) u61 61),Z3178⟩,⟨⟨Z532,Z4155,Z532,Z532⟩,(R u26 Z1379 26),Z2424,Z3472⟩,⟨(R u7 Z703 7),(R (R u96 (R Z1635 u95 95) 96) u128 128),Z2704,Z3759⟩,⟨Z954,(R u70 Z1946 70),Z2838,Z3904⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4026,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1198 96),(R u42 Z2330 42),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z580,(R Z1425 u90 90),Z2468,Z3569⟩,⟨(R u96 Z777 96),(R u43 (R u36 Z1748 36) 43),Z2753,Z3803⟩,⟨Z1002,(R u7 Z1978 7),Z2875,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3937,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1025 u5 5),(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4031,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1212,Z2339,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R Z602 u5 5),Z1434,Z2479,Z3577⟩,⟨Z792,(R u43 Z1757 43),(R u50 Z2759 50),Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3963,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1071 6),Z2051,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z403 65),Z4073,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u26 Z1272 26),(R Z2376 u106 106),Z3339⟩,⟨(R u6 Z641 6),(R u26 Z1487 26),(R (R u50 (R (R Z2566 u34 34) u49 49) 50) u58 58),Z3652⟩,⟨Z872,Z1869,Z2793,Z3860⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3981,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1110,Z2268,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u43 Z490 43),Z4137,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1345 u59 59),(R u43 Z2395 43),Z3427⟩,⟨(R u70 Z676 70),Z1549,(R Z2645 u123 123),Z3719⟩,⟨Z928,(R u6 Z1909 6),Z2818,Z3883⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4009,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,Z2309,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4160,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1391 26),(R Z2434 u107 107),Z3514⟩,⟨(R u71 Z721 71),(R (R (R Z1661 u34 34) u41 41) u49 49),Z2727,Z3775⟩,⟨(R Z977 u52 52),Z1952,Z2844,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u71 Z2003 71),Z2891⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4040,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u26 Z1225 26) 57),Z2343,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨Z613,(R Z1453 u61 61),(R Z2485 u128 128),Z3591⟩,⟨(R u65 Z824 65),(R (R Z1794 u100 100) u107 107),(R u50 Z2765 50),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3969,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1077 6),(R u121 Z2107 121),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z412 65),Z4081,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u26 Z1280 26),(R Z2381 u106 106),Z3373⟩,⟨(R u6 Z648 6),(R u26 Z1499 26),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3658⟩,⟨Z898,Z1880,(R Z2802 u114 114),Z3866⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3987,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1124 7),(R (R (R Z2273 u100 100) u106 106) u107 107),Z3098⟩,⟨⟨Z506,Z4142,Z506,Z506⟩,(R (R Z1371 u95 95) u123 123),(R u43 Z2401 43),Z3439⟩,⟨Z686,(R Z1555 u32 32),Z2682,Z3733⟩,⟨Z935,(R u6 Z1921 6),Z2824,Z3896⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4013,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1184 u32 32),Z2320,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z571,Z4164,Z571,Z571⟩,Z1409,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨(R Z735 u95 95),(R u65 Z1679 65),Z2738,Z3782⟩,⟨Z992,(R u7 Z1967 7),Z2849,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3945,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u36 Z2016 36),Z2898⟩,⟨⟨(R u1 Z373 1),Z4045,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),Z2353,Z3319⟩,⟨Z622,Z1471,(R u121 Z2528 121),Z3602⟩,⟨Z840,(R (R (R u36 (R Z1820 u34 34) 36) u44 44) u52 52),(R u50 Z2770 50),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3973,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4086,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R (R u26 Z1292 26) u58 58),Z2385,Z3382⟩,⟨Z656,(R u96 Z1510 96),Z2621,Z3707⟩,⟨Z905,Z1886,Z2807,Z3875⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3999,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1130 7),(R (R Z2297 u41 41) u61 61),(R Z3102 u123 123)⟩,⟨⟨(R Z526 u107 107),Z4146,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1375,Z2416,Z3454⟩,⟨(R u7 Z697 7),(R u96 Z1627 96),(R (R Z2697 u100 100) u114 114),Z3749⟩,⟨Z945,(R u70 Z1940 70),Z2835,Z3901⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4018,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,(R Z2327 u125 125),(R Z3209 u125 125)⟩,⟨Z577,(R u96 Z1419 96),Z2462,Z3564⟩,⟨(R u96 Z771 96),(R (R Z1744 u106 106) u114 114),(R Z2750 u125 125),Z3787⟩,⟨Z999,(R u7 Z1974 7),Z2857,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3951,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),(R u36 Z2023 36),(R Z2907 u128 128)⟩,⟨⟨(R u1 Z385 1),Z4068,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1260 121),Z2363,Z3331⟩,⟨(R Z630 u69 69),(R Z1479 u125 125),(R Z2537 u114 114),Z3620⟩,⟨(R u26 Z856 26),(R (R (R u36 (R Z1825 u34 34) 36) u44 44) u52 52),Z2782,Z3841⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3977,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1100 70),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4132,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1328,Z2390,Z3388⟩,⟨(R u70 Z668 70),(R u96 Z1522 96),Z2630,Z3713⟩,⟨Z916,Z1895,Z2813,Z3879⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4005,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z2303,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,Z1383,(R Z2429 u107 107),Z3501⟩,⟨(R u7 Z704 7),(R (R u96 (R Z1636 u95 95) 96) u128 128),Z2710,Z3760⟩,⟨(R Z973 u52 52),(R u70 Z1947 70),Z2839,Z3905⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4027,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1200 96),Z2332,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z590,Z1428,Z2470,Z3570⟩,⟨Z778,(R u36 Z1749 36),(R u50 Z2754 50),Z3805⟩,⟨Z1003,(R u71 Z1988 71),(R (R Z2880 u52 52) u64 64),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
