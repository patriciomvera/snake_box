import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (lf 89462576903014139050622984) (lf 1153024871049330848) (lf 1071986469458493610)) (node (node (lf 1695879) (lf 12080021511) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 12175328513094859710530) (lf 24830951474)) (node (node (lf 1253401) (lf 11275321384) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 1728595) (lf 3195157)) (node (lf 8117414157133615939732) (lf 103916399648923) (lf 778331) (lf 3350935))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (lf 8560118009301034123400) (lf 5167947843) (lf 132507057873101)) (node (node (lf 1812111379) (lf 16643981319) (lf 1812111379) (lf 1812111379)) (lf 16174686383) (lf 6241755205) (lf 140754200363192)) (node (node (lf 119307817394327) (lf 136351656640566) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813337) (lf 990910679573217428) (lf 3211553)) (node (lf 10671579287) (lf 4094074925) (lf 14966964382) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 10200743941) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 5302198343) (lf 7449960495)) (node (node (lf 1220629) (lf 1736721) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 5436465223) (lf 17249018097)) (node (node (lf 102815008792731) (lf 15705210986) (lf 102815008792731) (lf 102815008792731)) (lf 12416639145) (lf 119311240331416) (lf 3162411)) (node (lf 3422855203) (lf 69823216705567) (lf 195720318058532) (lf 3375457))) (node (node (node (lf 1417349) (lf 15704342533) (lf 1417349) (lf 1417349)) (lf 15906250925) (lf 1477224663142154248) (lf 141303419363561)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 16040714439) (lf 3383707)) (node (lf 2214830101) (lf 1531963) (lf 999920078253867162) (lf 3408183)) (node (lf 1368103) (lf 17248542909) (lf 1117024664621220008) (lf 3539303)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (lf 10920724719606218145800) (lf 5570601027) (lf 7584194667)) (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 129206375243971) (lf 15168323762)) (node (node (lf 18143619768329) (lf 14228553780) (lf 18143619768329) (lf 18143619768329)) (lf 11437233557518980268054) (lf 6107586627) (lf 3211543)) (node (lf 4228128799) (lf 105015911211163) (lf 1040479) (lf 3195205))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (lf 58827831894059) (lf 117111478853827) (lf 130307833036972)) (node (node (lf 5570224147) (lf 10200743953) (lf 5570224147) (lf 5570224147)) (lf 16174686377) (lf 13758980293) (lf 1153058409375531192)) (node (node (lf 6789122479188201341064) (lf 119859250413626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 6376022087) (lf 3424547)) (node (lf 14966579351) (lf 12685107373) (lf 193520355475536) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 12080021509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 113812943986883) (lf 8523735087)) (node (node (lf 10182836931262867980292) (lf 15704342545) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282388627) (lf 7449731147) (lf 3195139)) (node (node (lf 102815008776339) (lf 128657491050586) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 51133398278171) (lf 3309867)) (node (lf 29139809902627) (lf 11732696719070832476190) (lf 196819963920422) (lf 3514795))) (node (node (node (lf 1679533) (lf 16643981317) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 128107668906183) (lf 132507057856689)) (node (node (lf 2080579607) (lf 131951596797976) (lf 2080579607) (lf 2080579607)) (lf 99517816152213) (lf 5436465225) (lf 3195149)) (node (lf 6241361941) (lf 33539064487963) (lf 1810525) (lf 3522871)) (node (lf 3154452519) (lf 12685090977) (lf 1630363545496281162) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 13356277955) (lf 7315742797)) (node (node (lf 401425) (lf 1736711) (lf 401425) (lf 401425)) (lf 1450033) (lf 129207314800843) (lf 25233924152)) (node (node (lf 10330320810210796666888) (lf 136351522422836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642742935) (lf 14295916691) (lf 3408153)) (node (lf 6375596059) (lf 855787295844155546) (lf 6376087631) (lf 3375433))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 918844288368394372) (lf 69826572574827)) (node (node (lf 10403094675) (lf 12080021521) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 14832771277) (lf 25502122044)) (node (node (lf 7969822190145161576584) (lf 12483280954) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 188022797254726) (lf 3227943)) (node (lf 2214846489) (lf 12685058221) (lf 193520221159456) (lf 3424599))) (node (node (node (lf 368645) (lf 12482723845) (lf 368645) (lf 368645)) (lf 7315234853) (lf 1646665) (lf 131957436039342)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 33538930286643) (lf 100949364644900102929465414) (lf 3285391)) (node (node (lf 837756402579759250) (lf 131957099724906) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 12765561280206010400794) (lf 3309873)) (node (lf 3020234789) (lf 12819292335) (lf 136905372803273) (lf 3457381))) (node (node (node (lf 647199) (lf 139271) (lf 647199) (lf 647199)) (lf 7449485359) (lf 7969930299079227113608) (lf 132506789224625)) (node (node (lf 84022336846697872777953286) (lf 100066832859176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846777897163571364) (lf 7583965261) (lf 3326221)) (node (lf 12684861595) (lf 32439015923739) (lf 6241869853) (lf 3309881)) (node (lf 3691372583) (lf 17248526497) (lf 131407546245291) (lf 3408241)))) (node (node (node (node (lf 106662426886276) (lf 3391869) (lf 106662426886276) (lf 106662426886276)) (lf 6789194545579406164104) (lf 14161600707) (lf 7584194637)) (node (node (lf 1450129) (lf 15704342535) (lf 1450129) (lf 1450129)) (lf 11216124826914795126800) (lf 5167996997) (lf 141303956185273)) (node (node (lf 10330428900450345582600) (lf 14228570166) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855785096552431766) (lf 121510599237781) (lf 3195163)) (node (lf 86441664369572614550798358) (lf 33539064504365) (lf 8523604047) (lf 3490121))) (node (node (node (lf 1237127) (lf 139269) (lf 1237127) (lf 1237127)) (lf 102266259734699) (lf 1630279) (lf 69826572574799)) (node (node (lf 14161207443) (lf 12482723857) (lf 14161207443) (lf 14161207443)) (lf 3691405347) (lf 15906611405) (lf 210015244632158)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 12416639157) (lf 136903762026697) (lf 3424553)) (node (lf 10805829785) (lf 34638576148527) (lf 23891640388) (lf 3391835))) (node (node (node (lf 1286289) (lf 1736709) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 44535120437257) (lf 1657386792662171728)) (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 16040730831) (lf 3449251)) (node (node (lf 2214830107) (lf 16107159664) (lf 2214830107) (lf 2214830107)) (lf 12416524441) (lf 121510733373595) (lf 3473717)) (node (lf 99517413531813) (lf 860289795624386718) (lf 136355549880520) (lf 3408231))) (node (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 8560262142083443753096) (lf 9445818464107209818288)) (node (node (lf 711652314142883974) (lf 119858042454056) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163456660) (lf 132505178595529) (lf 3260687)) (node (lf 14832378013) (lf 11584834533905444192282) (lf 121510733455517) (lf 3277117)) (node (lf 100067236438150) (lf 1153025970829459632) (lf 131407411962027) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 10920724719606218145828) (lf 1597507) (lf 1062978719843958954)) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 12175328519691929477186) (lf 1859795)) (node (node (lf 18143619768341) (lf 100067638165556) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 745555) (lf 3227925)) (node (lf 1302559) (lf 103916399583387) (lf 8523604059) (lf 3547567))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (lf 8560118009301034107016) (lf 5167980613) (lf 132507057873069)) (node (node (lf 5570207763) (lf 16644104312) (lf 5570207763) (lf 5570207763)) (lf 11879686313) (lf 7315497029) (lf 140754200232120)) (node (node (lf 119309428007063) (lf 12214845494) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136309) (lf 972894631594852500) (lf 3277089)) (node (lf 12819095707) (lf 4094074909) (lf 6376104017) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 10201636888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 598087) (lf 69826438324303)) (node (node (lf 29138736029715) (lf 1736849) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 6376005711) (lf 17249009904)) (node (node (lf 120407194837147) (lf 16107864176) (lf 120407194837147) (lf 120407194837147)) (lf 12416639129) (lf 136354006204568) (lf 3195179)) (node (lf 2886000675) (lf 69823216672815) (lf 7449665575) (lf 3408225))) (node (node (node (lf 1679493) (lf 15704563818) (lf 1679493) (lf 1679493)) (lf 12684992677) (lf 1477224663142137864) (lf 132507192074417)) (node (node (lf 30238247673875) (lf 14228324376) (lf 30238247673875) (lf 30238247673875)) (lf 101716973740181) (lf 16040845519) (lf 3178761)) (node (lf 4093911069) (lf 34638710399019) (lf 999920078253801626) (lf 3424567)) (node (lf 30239321546787) (lf 12819308721) (lf 1925227) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (lf 10920724719606218129416) (lf 5033746499) (lf 7584194667)) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 129207314784459) (lf 2039929)) (node (node (lf 31338296188951) (lf 119858847760436) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579666835849238) (lf 6107586579) (lf 3227927)) (node (lf 6375612447) (lf 102816351084699) (lf 778271) (lf 3227973))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (lf 10994520702001000833058) (lf 117111747289283) (lf 131957301805228)) (node (node (lf 3422773267) (lf 10201735192) (lf 3422773267) (lf 3422773267)) (lf 8855234388183685070992) (lf 14832738507) (lf 7315628093)) (node (node (lf 7969714099905612644488) (lf 128655343566906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 6376022039) (lf 3522851)) (node (lf 14966841503) (lf 12685107357) (lf 193520355475488) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 12080685108) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042157) (lf 109964519030918) (lf 110621361578709332567638062)) (node (node (lf 99516071190675) (lf 15704662122) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 6375989319) (lf 3219847)) (node (node (lf 120407194820755) (lf 131956025983066) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297241) (lf 12765570287955625001034) (lf 3178801)) (node (lf 2751766563) (lf 12819325111) (lf 24025546790) (lf 3375461))) (node (node (node (lf 918828892453732484) (lf 16644087928) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 128107132035269) (lf 141303419347121)) (node (node (lf 3691192343) (lf 136349643374616) (lf 3691192343) (lf 3691192343)) (lf 103916265447573) (lf 7583965263) (lf 3244301)) (node (lf 6241624093) (lf 33539064422427) (lf 761947) (lf 3178809)) (node (lf 3691323431) (lf 17248526521) (lf 1630363545496281130) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 13624713411) (lf 7315742765)) (node (node (lf 663569) (lf 1736839) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 129207314768067) (lf 25233924152)) (node (node (lf 10330428900450345598996) (lf 12080627764) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855785096552530086) (lf 14698569923) (lf 3424537)) (node (lf 4228112407) (lf 846779546229620890) (lf 8523604059) (lf 3408201))) (node (node (node (lf 319495) (lf 57349) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 954873085387358340) (lf 8523751535)) (node (node (lf 12013707411) (lf 12080783412) (lf 12013707411) (lf 12013707411)) (lf 3557187619) (lf 15906513101) (lf 208914457788476)) (node (node (lf 7969822190145161560200) (lf 14228717640) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11511025036863824265240) (lf 188022797254678) (lf 3309863)) (node (lf 2214830105) (lf 12685058205) (lf 15772442819) (lf 3473751))) (node (node (node (lf 630789) (lf 12483338298) (lf 630789) (lf 630789)) (lf 7315365933) (lf 44535120453701) (lf 131407344681134)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 14027448523) (lf 3318163)) (node (node (lf 981871590655615122) (lf 136355146301546) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 122610379350227) (lf 3375413)) (node (lf 3557105701) (lf 12819292319) (lf 136905372803241) (lf 3506533))) (node (node (node (lf 647215) (lf 1187847) (lf 647215) (lf 647215)) (lf 3154468903) (lf 8560226109437932765320) (lf 9445818464107210014928)) (node (node (lf 100615582834835) (lf 102265856147496) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163571348) (lf 7583965257) (lf 3162383)) (node (lf 14832345243) (lf 11584834534455804051498) (lf 761933) (lf 3359035)) (node (lf 88858040197222780681601030) (lf 17248493729) (lf 130307900334283) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 8338874188302428700867) (lf 7584194605)) (node (node (lf 1712273) (lf 15704580202) (lf 1712273) (lf 1712273)) (lf 11879702701) (lf 7315497035) (lf 141303956054201)) (node (node (lf 88520954929301) (lf 119858981978166) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 119311307415701) (lf 3277083)) (node (lf 10805829787) (lf 4094124085) (lf 8523603999) (lf 3539273))) (node (node (node (lf 1368199) (lf 1187845) (lf 1368199) (lf 1368199)) (lf 128654538801323) (lf 4899528771) (lf 69826572574767)) (node (node (lf 12013756563) (lf 12483436602) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 8707854109071898132676) (lf 210015244632126)) (node (node (lf 50031738707987) (lf 136352864600136) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974313) (lf 119311307448473) (lf 3457321)) (node (lf 10805813401) (lf 34638576148511) (lf 23891640356) (lf 3440987))) (node (node (node (lf 1417361) (lf 1736837) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 1477224663142154308) (lf 1657386792662171696)) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608782356) (lf 14966972619) (lf 3482023)) (node (node (lf 1946378261) (lf 16644030584) (lf 1946378261) (lf 1946378261)) (lf 16711622825) (lf 122610245001371) (lf 3506485)) (node (lf 94569275629700) (lf 12819341497) (lf 136355549880488) (lf 3424615))) (node (node (node (lf 1695889) (lf 10201653272) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 1663051) (lf 9445818464106941382832)) (node (node (lf 819738705199775878) (lf 128654135607336) (lf 819738705199775878) (lf 819738705199775878)) (lf 1499191) (lf 132505178579145) (lf 3293455)) (node (lf 12684861589) (lf 105016045559987) (lf 121510666272924) (lf 3162431)) (node (lf 1384489) (lf 1153025970829459616) (lf 129207851638955) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (lf 10920688686960707141640) (lf 4765294659) (lf 1071985919098699946)) (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 129206509478091) (lf 1859763)) (node (node (lf 13745439023113) (lf 102266661453876) (lf 13745439023113) (lf 13745439023113)) (lf 11437260579666835947558) (lf 680003) (lf 3277077)) (node (lf 2214846491) (lf 105015911276715) (lf 6376087583) (lf 3490115))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 11953832472922519257092) (lf 131957302051020)) (node (node (lf 1812127763) (lf 1032199) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 7315628109) (lf 136904768684216)) (node (node (lf 119307817394325) (lf 109963645616186) (lf 119307817394325) (lf 119307817394325)) (lf 31339772715033) (lf 990909030104334484) (lf 3293473)) (node (lf 14966579355) (lf 11658617006051033448476) (lf 6376103969) (lf 3359055))) (node (node (node (lf 110512261243017) (lf 11274616837) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 581699) (lf 69826438324271)) (node (node (lf 29139004497941) (lf 14630469649) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 7449747535) (lf 3162371)) (node (node (lf 102814874558611) (lf 16644735096) (lf 102814874558611) (lf 102814874558611)) (lf 16711622839) (lf 136354006106264) (lf 3244331)) (node (lf 10699336765825203077155) (lf 69823216672799) (lf 24025874502) (lf 3440993))) (node (node (node (lf 1417373) (lf 16107044869) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 128106595147973) (lf 141303419347177)) (node (node (lf 1677910035) (lf 119856968712216) (lf 1677910035) (lf 1677910035)) (lf 103915996995749) (lf 8781650092566125297862) (lf 3227913)) (node (lf 6241394717) (lf 34638710399003) (lf 990912328639266970) (lf 3473719)) (node (lf 2751782947) (lf 17248542905) (lf 61030211084331) (lf 3391851)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 5570617411) (lf 893035)) (node (node (lf 139273) (lf 13422362631) (lf 139273) (lf 139273)) (lf 16040452263) (lf 120410416439491) (lf 3080313)) (node (node (lf 31337759301641) (lf 128654940913716) (lf 31337759301641) (lf 31337759301641)) (lf 11437260579116744491030) (lf 14698586323) (lf 3277079)) (node (lf 2080595991) (lf 855787295844221098) (lf 8523604047) (lf 3293509))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 117111747322053) (lf 1957999)) (node (node (lf 5570256915) (lf 11274616849) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 15906480331) (lf 25502253148)) (node (node (lf 7969822190145161576596) (lf 131953878499386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 5570617367) (lf 3178789)) (node (lf 8191210140627843104918) (lf 103916399665325) (lf 1585318752055590944) (lf 3359063))) (node (node (node (lf 368657) (lf 12214255621) (lf 368657) (lf 368657)) (lf 7315267629) (lf 113263121064070) (lf 132507192090831)) (node (node (lf 117108257235091) (lf 16107044881) (lf 117108257235091) (lf 117108257235091)) (lf 837769598330101906) (lf 7449731143) (lf 3227907)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 12416622761) (lf 12765570287955625000986) (lf 3211569)) (node (lf 3557072931) (lf 12819325103) (lf 196819963920422) (lf 3391845))) (node (node (node (lf 647185) (lf 1032197) (lf 647185) (lf 647185)) (lf 3288719399) (lf 128107668906181) (lf 141303419314385)) (node (node (lf 3691175955) (lf 10201579544) (lf 3691175955) (lf 3691175955)) (lf 103915996881045) (lf 5436448841) (lf 3260685)) (node (lf 10805813403) (lf 34638576115755) (lf 6241869853) (lf 3211577)) (node (lf 30239724199971) (lf 12685025441) (lf 1630362445917274154) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 15235326147) (lf 925805)) (node (node (lf 1187977) (lf 14630469639) (lf 1187977) (lf 1187977)) (lf 62125695672361) (lf 1053955576194228418) (lf 25233924152)) (node (node (lf 10330428896601853558792) (lf 102266795671606) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855785096552530070) (lf 14698569875) (lf 3490073)) (node (lf 6375596055) (lf 855786745484361882) (lf 6376087583) (lf 3424585))) (node (node (node (lf 581639) (lf 1105925) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 954875284410613892) (lf 7584211023)) (node (node (lf 10403111059) (lf 12214255633) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 14832738501) (lf 208914457788476)) (node (node (lf 1269787) (lf 119860189937736) (lf 1269787) (lf 1269787)) (lf 11511308765289750265880) (lf 188021991850006) (lf 3375401)) (node (lf 10625473221738958618640) (lf 851282596235411612) (lf 15705333954) (lf 3490135))) (node (node (node (lf 368669) (lf 13422362629) (lf 368669) (lf 368669)) (lf 11879686315) (lf 40136939708425) (lf 1974385)) (node (node (lf 117108525703317) (lf 1032209) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286629) (lf 14027448519) (lf 3350935)) (node (node (lf 981886983952629915) (lf 15704506474) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280873) (lf 122610379350219) (lf 3391797)) (node (lf 3557138469) (lf 105015911309487) (lf 132506789159081) (lf 3539301))) (node (node (node (lf 9961593105864873607174) (lf 1105937) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 8560262138234951729288) (lf 9445818464107210014896)) (node (node (lf 100615985504407) (lf 109962437656616) (lf 100615985504407) (lf 100615985504407)) (lf 828761849185206420) (lf 101553901283135817486237712) (lf 3211535)) (node (lf 10805813397) (lf 11584834534455804051482) (lf 761885) (lf 3391803)) (node (lf 100617059377319) (lf 17248428193) (lf 130307900137643) (lf 3457393)))) (node (node (node (node (lf 73733) (lf 3441021) (lf 73733) (lf 73733)) (lf 8560081976655523119240) (lf 1613893) (lf 893005)) (node (node (lf 1204243) (lf 16107044871) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 5436448837) (lf 136904835801273)) (node (node (lf 101715094462613) (lf 128655075131446) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 121510330671253) (lf 3522847)) (node (lf 10805829783) (lf 4094124077) (lf 14967062734) (lf 3162443))) (node (node (node (lf 1630343) (lf 1089553) (lf 1630343) (lf 1630343)) (lf 128655344124075) (lf 4899528771) (lf 8523735147)) (node (node (lf 14161240211) (lf 13422362641) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 1695823) (lf 210015244501054)) (node (node (lf 10404224882845128286226) (lf 13422805064) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974297) (lf 136903762026649) (lf 3506473)) (node (lf 725166411895472272) (lf 69823216705591) (lf 23891312676) (lf 3490139))) (node (node (node (lf 1679505) (lf 14630469637) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 12101424440460528091144) (lf 1657386792661942320)) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363446580124630417428) (lf 16040714443) (lf 3514795)) (node (lf 4093878299) (lf 16711622809) (lf 999920078253867210) (lf 3522869)) (node (lf 98967322140804) (lf 12819341489) (lf 131957033337000) (lf 3457383))) (node (node (node (lf 1302663) (lf 11274616839) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 58829174300739) (lf 9445818463007429755056)) (node (node (lf 819742003801809030) (lf 131952670539816) (lf 819742003801809030) (lf 819742003801809030)) (lf 31339772796951) (lf 941365585509941392) (lf 3326223)) (node (lf 14832345237) (lf 105016045559963) (lf 121510263619740) (lf 3277119)) (node (lf 26940786663461) (lf 1153025970829394080) (lf 1071986469458690250) (lf 3424627))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (lf 10920724715757726105608) (lf 5033730115) (lf 1941613)) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 120410282221763) (lf 1728691)) (node (node (lf 31337759301653) (lf 109963242962996) (lf 31337759301653) (lf 31337759301653)) (lf 11437260579666835947542) (lf 679955) (lf 3162391)) (node (lf 2214846487) (lf 105015911276699) (lf 778319) (lf 3178821))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (lf 58827026554915) (lf 112713432342723) (lf 131957302050988)) (node (node (lf 3422740499) (lf 1106046) (lf 3422740499) (lf 3422740499)) (lf 16174686381) (lf 14027432139) (lf 1153058409375531192)) (node (node (lf 119309428007061) (lf 14228602938) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 990910679573102740) (lf 3391779)) (node (lf 12819095703) (lf 12685107381) (lf 6376005665) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 11275378728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234859) (lf 647239) (lf 8523735119)) (node (node (lf 10182728842672787832836) (lf 14630920282) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550856883) (lf 5302214727) (lf 3187075)) (node (node (lf 120409073885339) (lf 1736830) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 1794139) (lf 3260715)) (node (lf 1351717) (lf 11732412989545260630046) (lf 24025874470) (lf 3490145))) (node (node (node (lf 1679517) (lf 16107217008) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 119311039013063) (lf 132507057856721)) (node (node (lf 30238650343447) (lf 128653061865496) (lf 30238650343447) (lf 30238650343447)) (lf 103915996995733) (lf 1712209) (lf 3178765)) (node (lf 4093878293) (lf 33539064487979) (lf 999919527894007962) (lf 3506487)) (node (lf 30239724216359) (lf 17248542881) (lf 59930564976683) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 11880072519325024026691) (lf 7315742765)) (node (node (lf 270353) (lf 13422878792) (lf 270353) (lf 270353)) (lf 16040583343) (lf 129206509461699) (lf 25233924152)) (node (node (lf 18143619751945) (lf 131953475846196) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091735) (lf 14295916739) (lf 3375385)) (node (lf 4228112411) (lf 855787295844221082) (lf 8523603999) (lf 3342661))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (lf 10994736881380318609451) (lf 7822338331541218279556) (lf 7584211051)) (node (node (lf 10134659219) (lf 11275477032) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 14027432133) (lf 25502253116)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 6375923735) (lf 3211559)) (node (lf 1318945) (lf 103916399665309) (lf 193520355377184) (lf 3408215))) (node (node (node (lf 237573) (lf 12214902838) (lf 237573) (lf 237573)) (lf 4094009381) (lf 113263053914246) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 16107315312) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 7449862223) (lf 3252619)) (node (node (lf 120409073868947) (lf 14630764634) (lf 120409073868947) (lf 120409073868947)) (lf 12416622745) (lf 12765570287955624935450) (lf 3244337)) (node (lf 29140078370853) (lf 12819325087) (lf 196819963920422) (lf 3424613))) (node (node (node (lf 385055) (lf 1089662) (lf 385055) (lf 385055)) (lf 4228259887) (lf 128106595131529) (lf 141303419314353)) (node (node (lf 3691241495) (lf 98967321215016) (lf 3691241495) (lf 3691241495)) (lf 6936804533563976614036) (lf 62127843418185) (lf 3293453)) (node (lf 10537361557) (lf 34638576115739) (lf 6241869901) (lf 3277113)) (node (lf 3691307043) (lf 17248526513) (lf 1630363545428901930) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 128104984289417) (lf 13624729795) (lf 7584194637)) (node (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (lf 11215841098488869093392) (lf 1679437) (lf 141303956185305)) (node (node (lf 10330428900450345598984) (lf 109963377180726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 828762948696850582) (lf 121510599237829) (lf 3162395)) (node (lf 6375858207) (lf 1548349) (lf 69825364451407) (lf 3457353))) (node (node (node (lf 1122439) (lf 1089543) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 954875284611965060) (lf 7584210991)) (node (node (lf 12013723795) (lf 12215001142) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 15906480325) (lf 69826438225983)) (node (node (lf 50029859676187) (lf 128656283091016) (lf 50029859676187) (lf 50029859676187)) (lf 11511308765289616048152) (lf 188022797156374) (lf 3408169)) (node (lf 10805829789) (lf 1564735) (lf 7315431461) (lf 3359067))) (node (node (node (lf 9887797121271134814212) (lf 13422862408) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 44535120453641) (lf 62129856946257)) (node (node (lf 117110136316053) (lf 1187966) (lf 117110136316053) (lf 117110136316053)) (lf 93089501971846011145191444) (lf 14966989007) (lf 3416479)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 122610379350171) (lf 3424565)) (node (lf 88253503491431971867082756) (lf 105015911309471) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 1302673) (lf 1187975) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 8560262142083443769480) (lf 8892402629997261095088)) (node (node (lf 100615985488019) (lf 14228455464) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 132505178595533) (lf 3244303)) (node (lf 12684894365) (lf 11584825526706189451290) (lf 121510733455565) (lf 3440955)) (node (lf 95668787273862) (lf 855787295642878112) (lf 131407411962059) (lf 3482023)))) (node (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (lf 8560118005452542083208) (lf 4899512387) (lf 892973)) (node (node (lf 1543675923) (lf 16107233392) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 7315529805) (lf 140754200363224)) (node (node (lf 119307280507029) (lf 131953610063926) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 990910679573217476) (lf 3178785)) (node (lf 14966595743) (lf 4094124061) (lf 14967062686) (lf 3195211))) (node (node (node (lf 1122313) (lf 1187973) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 5302198343) (lf 7449960527)) (node (node (lf 7748434236364146507923) (lf 13422960712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 5436465227) (lf 1720444884026638398)) (node (node (lf 10404368998033204142098) (lf 14631469146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297269) (lf 136903761928345) (lf 3522857)) (node (lf 2885984291) (lf 69823216705583) (lf 195720318058532) (lf 3318163))) (node (node (node (lf 1286277) (lf 14630821978) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 1477220814650114056) (lf 1657386792527724592)) (node (node (lf 7822230220957885309060) (lf 102264782405656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464594523139899412) (lf 14966972615) (lf 3547567)) (node (lf 6241361947) (lf 136901614182553) (lf 8191345281055680184474) (lf 3359031)) (node (lf 98967590576260) (lf 12819341473) (lf 136355079848104) (lf 3506535))) (node (node (node (lf 1433735) (lf 11275395112) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 12175256455500821782594) (lf 679987)) (node (node (lf 819742003734659206) (lf 136350717116456) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638441930775) (lf 1080978823360118928) (lf 3178773)) (node (lf 14832607389) (lf 103916399648939) (lf 1826911) (lf 3309887)) (node (lf 22542605918217) (lf 1153025970560958624) (lf 1071986469458690218) (lf 3473779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c2c384eb09a1 0x257606b852289a3 0x17f24afc3470261 0x20724b0c4150826) (w 0x259635689638db2 0x1b2c4b3c6f500e9 0x1b2440a86f492d3 0x7c44b5c00d00ea)) (q (w 0xef435d496d83de 0xb0c1d3838e92df 0x25ce36a87aa92e3 0x110c4bac7d70b89) (w 0x201434649778dc2 0x209c3af49798dc2 0x1a4c182880512f7 0x1b1440986e692fb))) (q (q (w 0x624bfc00d00ae 0x124c30149818b66 0x1b1400649838b66 0x261e31785c6930b) (w 0x15c4c4c6cb0dd1 0x1aa4c6c6f51317 0x17fc3028267095a 0x14542898018895b)) (q (w 0x25d63708974931f 0xc1a4c8c1eb0609 0x1b6c3e8499381d6 0x26561e7838e8fa3) (w 0x15824cbc14f0ac1 0x159a4ccc38f0356 0x1fdc3ee498f931e 0x3bc076896c9337)))) (q (q (q (w 0x267e40d8806933b 0x209c3f149a18f9a 0x268e30685e88fc7 0x1e1a4d2c6090bd5) (w 0x8aa4d3c79d1026 0x186c02b426b84d6 0x209c3eb49a98c32 0xb742e587531357)) (q (w 0x26b6157831f03d6 0x26be158839b05b1 0x8ac38d87eb0e8d 0x13c0018001027a) (w 0x18fc2e249b180a2 0x1304231463f888e 0x1f5c31f49b388be 0x7c16b87530dc2))) (q (q (w 0xc5a4dac10b0042 0x21a24dbc2c1067e 0x20144dcc9b70d2a 0x213431f87d70dc2) (w 0x8b44da884901d6 0x1b4437a874700ea 0x20cc38c871b0d96 0x38402888390006)) (q (w 0x1d1e13981e10216 0x267e349899f0ea9 0x26d6010801f05ae 0x201416b89b91091) (w 0xb5e010801f0ea6 0x140c2c884470a61 0x2154221845e8b23 0x1b843fc86809373))))) (q (q (q (q (w 0x213428182d70ff3 0x43a3813f01d6 0x78408580e1009e 0x9cc4d8836b06e2) (w 0x1b04350436b831a 0x202c415437186a2 0x17124d8c7b10e8f 0x26ee2238531099e)) (q (w 0x26f636d880d0d29 0x16f23ccc6dd0f31 0x26f439d49bf8f9a 0xc624e0c20b137b) (w 0x1a8a4e1c3b7068a 0x7c16e49c5868a 0x272615889c78042 0x18fc31a848309a1))) (q (q (w 0x1b443a587a10532 0x4fc38b871b0d8e 0x1e943d687d70b22 0x13c41c80050002) (w 0x9b40c6805300a2 0x1464028694800b 0x1a02002c0050dc2 0x1ae44364053855a)) (q (w 0x140c2c085310b86 0x201437087ad104a 0x1b2c38c8695027e 0x20cc00280750dea) (w 0x63402788390002 0x222002c26d0216 0x20ec41a83d707aa 0x7400289c08907)))) (q (q (q (w 0x222002c10b0042 0xd1418c83d307a2 0x134625e883b106a 0x120e16384830635) (w 0xdcc31fc6e10ee5 0xac41cd82d70da3 0x1bd43658719027a 0x441984d100ea)) (q (w 0x26dc424804f1072 0x78442689c304da 0x26dc4e4884885af 0x1d413d86ba89a3) (w 0x1b2c1db86f510da 0x120c38c831b097a 0x1344428813d058e 0x1b8436b88250eaa))) (q (q (w 0xb5c10587350e6e 0x3ac426800510d2 0x8400e80011066 0x634070804f1072) (w 0x161b581e10216 0x1cc216bc3450d41 0xb2400c436b9006 0x26fa241c8350036)) (q (w 0x1e8640384d18dae 0x1e9601180210d26 0x1ac24dfc4410b89 0x202c3f949c18ad6) (w 0x268434949c39012 0x272e4d588049393 0x209c41249cd8b8a 0x1aec4e8c805139f)))))) (q (q (q (q (q (w 0x1d624e9c6330d2a 0xd5435249d58fa2 0x206c3aa82dc93af 0x8400f8693100e) (w 0x276e4e8869093b3 0x27761ad82a90441 0x1d23aec6df0eb9 0x1c6437b813f0b22)) (q (w 0x1cbc39886cb0d9e 0x1eb41b9827303e6 0xb843a986e10ee6 0x7c00180011066) (w 0xe6c02788390042 0xab416383b710a2 0x26dc18b83191092 0x7843d288690692))) (q (q (w 0xb622c8c84d108a 0x3ac2c8472f933e 0x42c0c680e1000a 0x16464de8206800b) (w 0x26f616083390629 0x81a4efc5830d79 0xd6c35249e18e6a 0x1b5c40c86b093c7)) (q (w 0x206c40c49e58ad6 0x1a54358880713cf 0x27ae1ad86a093d3 0x1cea4f6c42b0a3d) (w 0xcfc18a49ef8db6 0x266c2e349f18582 0xc524fac80d13e7 0x80442249f7858e)))) (q (q (q (w 0x27ee15483fe93f3 0x21241cd82b11369 0x133435c49b5937a 0x274435e49fd8a62) (w 0xfac1c749ff8d22 0x26d442882c7062a 0x27e24dac84d026a 0xfec1fe83410522)) (q (w 0x26f442482e1072e 0x1b6c3aa873b136a 0x1a44403880d0dae 0x2134010801f003a) (w 0x218424985648e77 0x15a42b5860b10ba 0x1b0435786b110ca 0xa4410789f8936b))) (q (q (w 0x20744da83ff0d42 0x1d5c36b86d90e6e 0x21441cd82dd0eaa 0xab434382c70906) (w 0x27c418a83191092 0x7439d8869068a 0x213409a8021003e 0x27e62c489fe8e77)) (q (w 0x844ffc6150b75 0x26e2500c6c110ca 0x7435188590a72 0x1f2c5008a038046) (w 0x1af441286e10f22 0x16244fc8869068a 0x6bc39d83b710da 0x42c00280eb109a))))) (q (q (q (q (w 0x133c35d400581c2 0x175c4eb473b8d7a 0x1c5e409871693af 0x1a7a500c6d91011) (w 0x1d1c35d4a058ba2 0x281e3e487148e8f 0x28263488119101e 0x1ae2505c81b0f99)) (q (w 0x206c3aa4a0d93b6 0x28461a886a2941f 0x16bc509c4c50d71 0x1b643e24a158b1a) (w 0x28661458088942f 0x4641708a0f0e21 0x1c46010801f003a 0x1ae450dc9cf0f81))) (q (q (w 0x7c00e8a08943b 0x287e4bc88249413 0xb044244a218d76 0x288e18e832f062a) (w 0x1d2512c5890d79 0x1c6436586f50c92 0x1aec2cc8593027e 0x20e400088330d7a)) (q (w 0xf2c4fb4001809e 0x1b844128000809f 0x7400f81190e1e 0x18cc2e3400190da) (w 0x1f2c30a85c08e33 0x162435e88250dc2 0x8c01086c110ca 0x742eb89b89067)))) (q (q (q (w 0x20d40fb49b98046 0xf4435089b913ef 0x289e3c889b713e2 0xcac42289b90d41) (w 0xc743c88a271092 0x28ae22185ca9453 0x28b60f085d710aa 0x27c41e886a113ee)) (q (w 0x1712517c0e1136e 0x21942218a318c66 0x1a842eb85d310aa 0x212419588451467) (w 0x28a437087d7145e 0x2134000831d1066 0x3840c6800501d6 0x258c3ab400190da))) (q (q (w 0xe6c16f89b5145f 0x28b24dac021003e 0x28a442286e10fae 0xd9435087110656) (w 0xab43438483136a 0x13c18a831910a2 0xedc4f88849068a 0x213409a80e10002)) (q (w 0x263a000c00501d6 0x164c430885d0922 0x1aec35e863d0afe 0x1a3440286e1104a) (w 0x21b404488350036 0x20d44de83d107a6 0x282419788491076 0x842de4365826a))))))) (q (q (q (q (q (q (w 0x1b5c3e684838046 0x2822388c68d100e 0x21a41b283b71446 0x384075884d0002) (w 0x28bc3584001800a 0xd964e787ca800b 0x1ae239cc80b0e71 0x1b7c39f498f8c8e)) (q (w 0x1b843eb85ca8dbf 0x1ab2028c0510e7f 0x53c2b349b58c2a 0x1b844f088449413) (w 0x1af41788825041a 0xb041db83e103c2 0x8400e89bd136e 0x17fa4f0c86d068a))) (q (q (w 0xc544308a238d0a 0x89431686310c0e 0xddc35c86af076e 0x1dcc412881d06ea) (w 0x1d4c3ab86e10db2 0x84158839b135e 0x21244f086a48ee7 0x13c2c488510ee6)) (q (w 0x1b041a2886d10ca 0xedc41949e1909a 0x16243b98849137a 0x13c436886510a2) (w 0x21344f0869b0d82 0x1f5c51989f68ee7 0x289c1e886e110da 0x1dcc1a289bd136e)))) (q (q (q (w 0x3ac42680e10002 0x27861cd83749067 0x1d5436b87931405 0xac4010801f05ba) (w 0x21241a2804f10a2 0x213400087731066 0x1ae2000c0e101d6 0x1624319848306ca)) (q (w 0x1dce360886d10ca 0x21b4419c3b71449 0x28a4370882513e2 0x3ac42680010ee6) (w 0x13443c949f781c2 0x8c01086a11372 0x27dc424832b108a 0x6000831d0ee6))) (q (q (w 0x1b5603a86d50df9 0x1dce1a682a907ed 0x26e616183a705e1 0x1c7a4fbc4c31425) (w 0x1aba501c7071026 0x110c2e24a138c2a 0x1be43f5877c944f 0x28a603a83c70efb)) (q (w 0x6000871110d1 0x1eb2388c9ab0f95 0x202c3d84a2d904e 0x28d64d885309467) (w 0x28de2218589144a 0x289251cc81b0e6d 0x205a51dc6e1104a 0xd5c3514a3d939e))))) (q (q (q (q (w 0x29063068860947f 0x2832521c3bd1449 0x20343464a458c5a 0x1e5a523c7970db6) (w 0x28043464a498fee 0x293650f86bc9497 0x201c3464a4f8b12 0x1a32529c6d714a3)) (q (w 0x18b435c4a559342 0x28e651c875494af 0x10d252cc0410231 0x12d42174a5b896a) (w 0x29761a08312885f 0x10d252fc50d0ac1 0x1e72530c4130952 0x294c40c479d9026))) (q (q (w 0x1f3a532c6ad14c7 0x29a62dc8a6792ca 0x14c2535c60d0d59 0x1b1c4c24a6d8886) (w 0x25a64b486e8930b 0x2022537ca550b71 0x1a34469496592ca 0x29ce373805694e3)) (q (w 0x87431681e10b8d 0x29de1a481f894eb 0x1b84402869311a6 0x10e418e85c90fae) (w 0x11cc111862d03c2 0x21dc2ea867b043a 0x26c04c809500f2 0x1b6c3b2830894f3)))) (q (q (q (w 0x22cc3ee82af01d6 0xd241aa85c9116e 0x110c31681e1063a 0x22ac33d821d0446) (w 0x26404a853d0ba6 0x18a433c45c98136 0x16c51386db8c5a 0x29ee04d809900ba)) (q (w 0x1a4c40286e10fae 0x22fc46185c911a6 0x29f60e3841d14f2 0x86453fc1e11455) (w 0x17402d86da9503 0x1f5a36dc09b0132 0x1b6c4bcc5c712f2 0x29f418e821903c2))) (q (q (w 0x22fc46185c911a6 0x2542dc841d14f2 0x17263e681c70132 0xc7434989771009) (w 0x25e236dc8d3117e 0x1b6c10c897783c2 0x18b42e985d511a6 0x172430386790cfa)) (q (w 0x71c04d8099012a 0x171c31e88d68b93 0x1a3440286e10fae 0x88c0f0869711a6) (w 0x1b6e04c80950432 0x11fa4bcc8cb069a 0x142c2f785eb0936 0xad41de86810456)))))) (q (q (q (q (q (w 0x1e7c398800d03e6 0x1b2c36786c90e86 0x65c03a86f50dee 0x110435c86bb04f2) (w 0x8742ea88bf087a 0x22c2e385c503c2 0x21cc41d8099012a 0x18f40fd87fb0fca)) (q (w 0x22cc0e681d511ae 0x1b843eb882512f2 0x1a6c469868d100a 0x71c46585c90db6) (w 0x22c3a68296887b 0x1e2421245c984da 0x127422985c90d96 0x171432c865b080a))) (q (q (w 0x1b643eb87f30b8e 0x1a3440288090dc2 0x88a2e4c1fb1076 0x21dc2eb821d14ee) (w 0x1b2e04c809500f2 0x13cc32c89750fdd 0x1b2e36588bf0886 0x1b3e369878d0849)) (q (w 0x1fcc32d82490b91 0x234c34688090db2 0x1f340e385b90d96 0x10f446786090c5e) (w 0x3ac184443d9196 0x1b2e37f80c88b93 0xfda369c0eb0a69 0x263403a46db872e)))) (q (q (q (w 0x1b2640a86c88e63 0x16e23c6c6090b71 0x20ac35d479f8c1a 0xc143a3876292f3) (w 0xab41cb82f08e8f 0x1a024c6c6810d5e 0x15d43564a77856e 0x1b1436386e700ae)) (q (w 0x20ec0458507001a 0x107c1a8898d10e6 0x20643fd81c70846 0x74c45981cb03a2) (w 0x26362db843d115e 0x22fc53cc5391185 0x1834357498d931a 0x2a0e3cf88ca94fb))) (q (q (w 0x45c3af88270e1d 0x1f344c68a82950b 0x2a0e1628018931b 0x172a543c339116d) (w 0x10742924a8983d6 0x29f44654a8b8ad2 0xb1416080fe951b 0x21dc06b82f50252)) (q (w 0x2a3e04b809500ee 0x2a361cb88191519 0x3ac18481ff0229 0xab416080c1116e) (w 0x1c5454682f105f2 0x203c37086dd0ebe 0x22ac1988693100a 0x74c45981c7151e))))) (q (q (q (q (w 0x2634469843d115e 0x162446b4a8d9186 0x22dc184867f0a66 0xc7408a81ff0672) (w 0x2a462828984951f 0x2a4e20f843b08bd 0x2a1a54ac4230b71 0x22cc0608a8f01d6)) (q (w 0x1b843d6875f03a6 0x203c36e8715100a 0x22bc546831d0d26 0x2a1e4c688d3087a) (w 0x45c36381610d95 0x3454781ff0d8a 0x141428380eb0612 0xab41608053116e))) (q (q (w 0x21cc41d8a8705ee 0x22cc0e587fb038e 0x1b843d6875f03a6 0x203c36e8715100a) (w 0x22bc546831d0d26 0x14e4c688d3087a 0x22cc029834f1155 0x10f44578a8d03a6)) (q (w 0x1acc2808a8a80a7 0x22ec3068a770b72 0xbac19c83a7116e 0x230c5468053072e) (w 0x10f445781d31166 0x232c3e687fb1032 0x7fe198869480a7 0x171a175c3390801)))) (q (q (q (w 0x294c029443d8c7a 0x2541a482228d67 0x13cc32f46c58132 0x1b2e27986588d8f) (w 0x1b7619f82c105e1 0x258c3e7498d872e 0x174c4c388ce92c7 0x25410c822303c2)) (q (w 0x7f432d4a538132 0x22bc31785c703fb 0x194c33c4a878c1a 0x1ec03c8a87119e) (w 0x1f64465809b0132 0x1a5c02986d70fe2 0x16c31486b311a6 0x1acc4698a5300ba))) (q (q (w 0x71c02986d70fb2 0x162435c4a539196 0x233a545c631150f 0x1a8446b8a8b0d82) (w 0x1acc469882914a6 0x14e46580530dae 0xd4445781d31165 0x1acc469805306b6)) (q (w 0x1ace4b18a7c80a7 0x18b4529ca8711ad 0x1b643e785ba951b 0x171254bc81d151f) (w 0x18344654a998c7a 0x1b5c3e685ba9537 0x16ea54ec691100e 0x1e743734a9f94aa)))))))) (q (q (q (q (q (q (q (w 0x16ba550c05708fe 0x18c446b4aa38362 0x233c552c4f30cb2 0x19da53dc8cb14f6) (w 0x2a94546c8cf151a 0x14e445f8a7b0d2e 0x1f5c41287f11186 0x1f2c3e686e10dae)) (q (w 0x18a404d80990b76 0x232c029805d00b6 0x29ee1aa86a08c53 0x2a6c54f862911a5) (w 0x18342dd462980a6 0x2a9628a81509537 0x1712318c6310d71 0x16042d44aa78c5a))) (q (q (w 0x14ca555c4f31553 0x28b44024aad81d6 0x1b843e085aa955f 0xd444594ab18f5a) (w 0x2ad60e985bc9567 0x202255bc3970d61 0x10d42394a17942e 0x21dc02e883f089e)) (q (w 0x2ae604d809500f6 0x1fea55dc1eb115d 0x16d255ec7af1036 0xabc3fc4abf802e) (w 0x1ed43e487669583 0x2b0e40587da8ecf 0x202c3b14ac59056 0x16a2564c82b158f)))) (q (q (q (w 0x7ac2e34acb89e6 0x2b3e50b868c959b 0x1ae2568c6070b71 0x2b4e3ed86d91056) (w 0x1ae256ac6330d71 0x17e41ca4ad7943e 0x2b6e0e985ba95b3 0x148a55fcabf0d11)) (q (w 0x34417b4add883a 0x2b760608adc95bf 0xe32553c439154d 0xd143524ae1858e) (w 0x1b5c40c89b495c7 0x2b9e4f387c295cb 0x22ea574c5ab0d62 0x18cc56b4aeb8796))) (q (q (w 0x2bbe1cd89e895db 0x1ae2578c9650d1d 0x2bd63568af3947a 0x19f433d86070c5a) (w 0x2be651e86b095ef 0x10041db83970d7a 0x2bee04c809707fe 0x1fba57ec6510bf9)) (q (w 0x1d7416c4aff904e 0x22bc35881d31046 0xedc1fe835b072e 0xc7404c80970d7a) (w 0x26ac40b4b01855e 0x174c54488ae9607 0x1f6c3568615119e 0x20ac37086d9102e))))) (q (q (q (q (w 0x2c0455946d9904a 0x18544b246d98db2 0x26c04c8af68dc3 0x1ec03b85a0904b) (w 0x1b5c40c86ac92cb 0x2ace2ea88ae8daf 0xfda57bca2d0f81 0xe6c3584b01956e)) (q (w 0x1600282d8960b 0x159a583c6150b71 0x1a1c24989830716 0x2c2e07083069613) (w 0x22fa586c6090b75 0x182c3564b0f88e2 0x2c4e0e385bc9623 0x2b5a3e3c7c90f8d))) (q (q (w 0x286c2d54b158c7a 0x2c661608688962f 0x1be43f587230369 0x1f742e24b1b80ea) (w 0x14c43d98b1d8fee 0x27343464b1f8886 0x1b8434649cd8886 0x1bde37b80748dc3)) (q (w 0x2c86183899d0609 0x2c8e22184f308b5 0x1b82592c7f70fe9 0x10a42274b278ad2) (w 0x21dc03d847708f2 0x1eca594c09b012a 0x2b943ec4b2b9336 0x2cb61ac83f695cb)))) (q (q (q (w 0xff2597c0bb02a1 0x17ec1ca4b31876e 0x2cd630a86589667 0x16aa3b4c7830ed1) (w 0xedc5854b3782c6 0x18b459886ba9617 0x1ac430383970cf2 0x202c40c882b0d5a)) (q (w 0x25c40388091036 0x1e52598c09b0132 0x1b0450847959016 0x2c7658e882c9673) (w 0x1ae2389c80b0e25 0x2cee3da87c9105e 0x1ab259ec80b0f9d 0xb1c3444a97952e))) (q (q (w 0x20fc43b8a82967f 0x2d0631988d69507 0x17125a1c2c105e5 0x22fc2218b4115ca) (w 0x2b9646185690a72 0x2c3a5a2c5691369 0x26c04a84390886 0x206c40c8b44961f)) (q (w 0x29a25a2c5c50fb2 0x18545a28b0f083a 0x172a572c56915ca 0x2d045724b0f83c2) (w 0x22dc22186d895cb 0x2bec2e88345117e 0x235c36085890cf6 0x1b6604d80990c5a)))))) (q (q (q (q (q (w 0x1f6c405882b14a5 0x2d062e88b2894a7 0x1b64529ca530b89 0x15a45a088bf0886) (w 0x1b6657288cf1186 0x235c36085891049 0x235c2c48afa904b 0x1b64412869d0d2e)) (q (w 0x1b6657288cf0ad2 0x1c32412c2b105b1 0x1d407886f90fd6 0x9c015852495cb) (w 0x1a0455e853095f7 0x171438885b8968b 0x253429c8934968f 0x2d2e20984949693))) (q (q (w 0x1bca4eac9d505b1 0x2af45564b4d9026 0x275456d4a7794ee 0xabc48a49d583a6) (w 0x174c4f54abd8562 0x9c0158522969f 0x286601d8a1896a3 0x1a025a9c4530b51)) (q (w 0x174c53d47fb8ff6 0x12ce25984fc94f7 0x2d561e980f50629 0xbd4178817b01b9) (w 0x18bc305865896af 0xf841894b5989e6 0x130429843eb87d6 0x1af25adc5870b5e)))) (q (q (q (w 0x2d7e1e28b5d8b36 0x1f142ba8b370d61 0x2abc29b4b37903a 0x3ac5b1c69116c3) (w 0x285426681b50652 0x9f43e283c500ea 0x1bcc41586bd0d72 0x1fac39186e71026)) (q (w 0x2d843464b658dda 0xef41ba4b618886 0x1f6c2e34b67856e 0x18cc5434b699016) (w 0x1b044a1894716d7 0xc8c1e5891896db 0x2f605e8abe96df 0x189631280690c4d))) (q (q (w 0x20343fb87dd14fd 0xe9c1fb46278d2a 0xc74191890914ff 0xe340b884ac957f) (w 0x38418c44ad872a 0x279c3f84b7183c2 0xe3a5b9c65b0d5e 0x1ac00c83ab028a)) (q (w 0xc4a5bac485091e 0x25de1a082c712ee 0x2dd403586210bf9 0x5b411a89810112) (w 0xfdc1c680b50342 0x77a5bac3a712e2 0x260411184ad046a 0xaa45ba80f3008a))))) (q (q (q (q (w 0xd04027831303ea 0x19da256c5d5058e 0x1abc035860709f6 0xfdc1cb83ab0752) (w 0x11da4c0c8c310b6 0x45c2d7803f09ce 0x14dc21c8981035e 0x201c40d88190b12)) (q (w 0x1eb4404880b0f8a 0x1f2438a8805104e 0x238c2a1832f101e 0x1a2c07085d5095a) (w 0x25041548b751212 0x18b431989430c7a 0x13c18981f512ee 0x230c44982c70682))) (q (q (w 0x28ac49944ad90b6 0x20343fb87dd095a 0xb1c18981e10d1a 0x140c49f44ad8682) (w 0x1abc30a89428a87 0x12b6256894692ef 0x1a9a4c0c48f0835 0x2bfc3eb4b758bae)) (q (w 0x2da25bbc65915ff 0x2db44a1882b0c66 0x18545b94b698d82 0xaa41cb89430c66) (w 0x2da41ff83fb0522 0x2514189894703c2 0x2db61638341095a 0x2dce1a0804f033a)))) (q (q (q (w 0x83c1fc83971425 0x1a841a082c70626 0x1c643ec881b1032 0x12b44a2894716d2) (w 0xb1c1a0831303c2 0x4840bb81bc96f3 0x174c15486a707f2 0x2da45b68b791286)) (q (w 0x230c189894703c2 0xd0402784ad128a 0x11c2256cb73058e 0x26e44844b6989ce) (w 0x66c0b681bc96db 0x1274202842496e7 0x1fd42dc8a310cb2 0x202c3fb87cf0fb6))) (q (q (w 0x2de6319882b105a 0x8625b4c43916d1 0x71c10d4b7b83c2 0xe5c1fc4b7d85b2) (w 0x185432d86af0522 0xfbc5be4b7f8c66 0x18f435c4b7d872e 0x1d43be83c89703)) (q (w 0x2b5a1e4c6350c6e 0x18cc3bec9450b12 0x7c412782969707 0x1c64357865b0e9e) (w 0x20643fa88030b76 0x1fdc3c587cf0fb6 0x20b45bc880b1036 0x1854543882b1052))))))) (q (q (q (q (q (q (w 0x1d3e31988c110b2 0x1a925bcc2570719 0x20643574b858a7e 0x28f43574b879036) (w 0x3ac19481169713 0x2e2e01f804511c6 0x250c5c1cb83128d 0x250a5c6c5d70baa)) (q (w 0x7ec36089470e9e 0x2e3e256891908a2 0x20343fb87dd0e31 0x13d25c8c1e10d1a) (w 0x1d42b986fd12e6 0x289413e85af0b56 0x2a1c2c48a1516be 0x2e2c11089471722))) (q (q (w 0x1f243e2882b0e2a 0x1a34404880f1016 0xfdc0d78b8f128a 0x246422888c11122) (w 0x86a37ecb8d095a 0xb6418481c703c2 0x207440587570ec6 0x185407583210d5e)) (q (w 0x1b045c2894311c6 0x1d8e2568919055e 0x1144b9c0eb11c5 0x71c0f082230612) (w 0x1d543af82d916fa 0x201c402881b104e 0x1d8c4a28abf0d1a 0xe9c1f88909055e)))) (q (q (q (w 0x24645c686fd072e 0x15ac35646fd895a 0x7ec3a789468ec7 0x1bf4154894308a2) (w 0x4a237ec4ad1232 0x175c5c2474f808a 0x3bc1e485c6957f 0x2df61848719060a)) (q (w 0x8642ea81e11286 0x1d7c16c81c70446 0x1fdc41387550fba 0x201c40688051036) (w 0x2afc4a283230d1a 0xe5c1d38909055e 0xd84460889107f2 0x11437e84ad1232))) (q (q (w 0x175c29f86a68fbb 0xaa44a18b83157f 0x1a823eec6fd0fba 0x71c5bd4b858bae) (w 0x1c5416c83091716 0x209c3e487550ebe 0x201c402880f1036 0xc845c289450d26)) (q (w 0xe9c0d78909055e 0x1bf41fc83ff072e 0x24643ee88e301d6 0x1ec42994715895a) (w 0x1bf45c247b19016 0x1c5415489431706 0x1c5640a87888dfb 0xe323c4c0c105b5))))) (q (q (q (q (w 0x9b418247dd846e 0x200c3c54b7b84de 0x15c21286eb0f17 0x2e2e2b984091707) (w 0x14da511ca230719 0x3ac4a386b70b86 0x15c4c4874c971b 0x251a5c7c2971313)) (q (w 0xc241838b8d0efa 0xabc1ac88e301d6 0x201441387ad0ebe 0x24641a689090d1e) (w 0xc741ad8945095a 0x15ac58846fd8dfa 0x127436787508efb 0x1b3e32d8659052e))) (q (q (w 0x1b3a364c6c90019 0x15cc35646cf880a 0xc243b385368f5b 0x1d9e15780eb0642) (w 0x251c36086331285 0x1fdc3fa8b34971b 0x13cc5c68a87105a 0x24cc36089471286)) (q (w 0x1fbc5bf4b8d8dfa 0x1f5c40d88271032 0x110c4a38a310fb2 0x1bf449985d31286) (w 0xffa3ebc35b171a 0x2e344f54b7f833e 0x15ac49f47d78fae 0x2e3630586ae93d7)))) (q (q (q (w 0x2e4640d88191425 0x164c5c9c5030a61 0x19543eb86c2972b 0x15c3df86ee972f) (w 0x2ab433f83088ddf 0x2e6e1e187309733 0x2e7606283a305b5 0xc124b4c9691351)) (q (w 0x15a4d4c27d04f6 0x1ab41d183a10ae6 0xe8c3584b9f8d5e 0x187c02b4ba18aea) (w 0x1ba45cf8ba38c3a 0x285403a86f5102a 0x1f1446088591122 0x2024405882b16be))) (q (q (w 0x1d7c15783231352 0x20645d08805104e 0x2e9634688071036 0x1aac02b825105b1) (w 0x93c2dd4ba78ae6 0x13b435780571753 0x1dcc0d785af1746 0x20643e68859074e)) (q (w 0x2d943e288071036 0x23044488589166e 0x24cc34688091016 0x24643eb89450dfa) (w 0x2e5c4a18947095a 0x6bc5d38b008f9b 0xabc1918ba5173e 0x2cdc5b287cd1212)))))) (q (q (q (q (q (w 0x21644488a870b12 0x20644a382a91182 0x20ac403881b0eaa 0x250c34688091016) (w 0x24643eb8945172e 0x191c03a47cd895a 0x209c3af88911352 0x202c4158b5f100a)) (q (w 0x204c37982af1012 0x206c40c8b9f0dce 0x2164460868d100e 0xf0c2c680749603) (w 0x1bcc58086bb0d72 0x22445cf86e71026 0x206c40c88c110b2 0x202c4158b5f100e))) (q (q (w 0x2e8a373c68d1012 0x1bd4379c8150dd2 0x21644488b0180ea 0xabc4d48ba11182) (w 0x1aac08782da96cb 0x131426685a908c2 0x20645d28b650b1a 0x1e5c403881b0eaa)) (q (w 0x1d7c3e2880d0fee 0x20ac5af8805104e 0xabc34688091016 0xf0c2c68b008f2f) (w 0x22443cb86bb0d72 0x20ac5af88c110b2 0x20645d088091016 0x1b9c34688071036)))) (q (q (q (w 0xd3447189090dcf 0x251c3e6831d06b2 0x1f5c4a286fd1266 0x19723cbc4ad1232) (w 0xe9c1fc82910c66 0x25a23e6c9470f2e 0x251a4b4cb5f1742 0x16344b44b018c66)) (q (w 0x2dec1ff81af0b5e 0x2c0432c865d0522 0x1f3448482af0646 0x230442c889109e6) (w 0x206c40c89470f2e 0x20343fb87f5100e 0x2024405882b0f8a 0x1a3440288270ebe))) (q (q (w 0x1f5c4a286fd1266 0x1d23afc4ad1232 0x28545cd47cd969a 0x9445af8ba10d76) (w 0x2e9416c86af092e 0x242403582af0646 0xe9c1d583a9035e 0xaa41fc83ff072e)) (q (w 0x1f14415875f1286 0x206c40588190eaa 0x216c34688071012 0x230442c88911186) (w 0x251c3cb84ad1232 0x1ac23aac7d7128a 0x8d41c6475f82d2 0x1884311806a8f2f))))) (q (q (q (q (w 0xc74373894692d3 0xd3448484ad1232 0x24cc3aa835911c6 0x12b63eb89450dfa) (w 0x201a373c1a5071d 0x184402b46fd970e 0x20543748b9f0c26 0x2e8432180750dea)) (q (w 0x184e0b683fa8c23 0x24fa374c81b0fc9 0x202c3ab46f58b26 0x20144e786308eab) (w 0x1f5e02281328eaf 0x1fa237ec6fd0d21 0x13cc36747e58fee 0x19642dc86af049e))) (q (q (w 0x18542dd8a3103e2 0x264a367c6330e32 0x1fd436747e98642 0x1fdc3e787db1032) (w 0x20a4416880b1036 0x250c31986bb1056 0x7ec46088590d82 0xf2c48c8947076e)) (q (w 0x124427246cf895a 0x202c4158a249033 0xedc5274a159012 0x12b43678945128e) (w 0x2c0655688e28d9f 0x20ac2568833128d 0x251434688091016 0x28c42298658969b)))) (q (q (q (w 0x1f3c3ed87f50b72 0x20ac416880b0fee 0x251c31983b70d76 0x24ca3edc615095a) (w 0x1b3c1ad87db170a 0x71c5b78b6c8fb7 0x1f3c40485bb0d1e 0xedc30a89791016)) (q (w 0x251425689470c66 0x274a3e7c9430fb6 0x251c1db87cf063a 0x250c3ed8945095a) (w 0x19d426c867c895b 0x138c26b867a89b3 0x1b3c2e986a08f9f 0x6ec20044ad895a))) (q (q (w 0x12b62568b4c8d9f 0x12b6256835b1699 0x29823edc0450261 0x12a45a547f58056) (w 0x202604b8b728fef 0x76a0eec02903b9 0xa40ef41db8052 0x10de015843692f3)) (q (w 0x10d2218c02b0861 0xec0fb44358056 0x7e601d81f883ef 0x3fa06fc02701bd) (w 0xe407d40ff8072 0x3f601c80fc81f7 0x6f207cc03901f1 0x90413541bd812e))))))))) (q (q (q (q (q (q (q (q (w 0x12601b80488483 0xaaa023c037008d 0x9c06e426b8132 0x36e01380da81bb) (w 0x13f2155c09b09fd 0xdc02544fd8136 0x10ce01584328097 0x112a226c03d0899)) (q (w 0xf4227444b807a 0x13fe0158a5a889f 0x12ca217c02b085d 0xd444dc44b38136) (w 0x77e12b81de93a7 0x10a27ac09309e9 0x8c2124043803a 0x7ce01981f2884b))) (q (q (w 0x75a078c03101e1 0x24414b41d78042 0x32600f80c8852f 0x6d2063c01f018d) (w 0x24414c41b5811e 0x296e1a18b548533 0x289a530c35f157d 0x14e45a04abf8c5e)) (q (w 0x2ee05d80bc9683 0x267205ec03312d9 0x185454b496d8062 0xf2631983c8933b) (w 0x15a006c6cd0019 0x1bac02b46cd8dda 0x15e37880568dd7 0x1d2376c6f900e9)))) (q (q (q (w 0x1c740cc40758df6 0x1bc639581c48333 0x71237cc7290389 0x1e1420741c58e4e) (w 0x1bee3ff8680881f 0x1a0238ec7fd0d01 0x1f243da46819002 0x1ca63e487bc8e4f)) (q (w 0x662207c7c9081d 0x1e0c37841998f06 0x1cae41387b68de3 0x1ee23bac81b0ee9) (w 0x206c0e247839036 0x1e1640d87fa838b 0x1c7237cc80b0df1 0x204c383471d9016))) (q (q (w 0x1d0640987408e0f 0x1c023bdc8130ef5 0x20543a14701902a 0x1b9640186e48e87) (w 0x1c2a381c8030e05 0x200c006470b9006 0x1b363f586cc801b 0x1c92376c7eb0dd9)) (q (w 0x1efc03a47258f7e 0x15e3c0805680eb 0x6201cc0390031 0x20d400c40818102) (w 0xb601680188f03 0x6201bc0370031 0xf400c403b8076 0x1f603e8018807b))))) (q (q (q (q (w 0x6203fc07f0031 0x21dc00c47b590ea 0x1ee644b80188f6f 0x623dec88b0031) (w 0x21ec00c47bf90fe 0x1fae44180188f93 0x623fdc88f0031 0x229c00c47fd9136)) (q (w 0x200645180188fff 0x62401c8870031 0x227c00c480b9126 0x4e00980888033) (w 0x10a00ac0150111 0x122021c08d005e 0x940234049804a 0x12e012804a808f))) (q (q (w 0x1e02044c02903bd 0x20dc01641df8036 0xde0128036805b 0x1eda3c0c83d0f69) (w 0x217c3dc47b5907e 0x1ee642987bc8f6f 0x1f223dec8470f7d 0x212c3f547bf9086)) (q (w 0x1fae42b87fa8f93 0x1ffa3fdc8630ff9 0x21ac40047fd90de 0x200642788028fff) (w 0x62401c85b1015 0x7442dd401990ce 0x204e2b589289017 0x20562fe825b0c09)))) (q (q (q (w 0x1ab240dc4930835 0x10c428f48139026 0x124c2458555104f 0x98c0ed48358a1a) (w 0x34441fc2f505e6 0x15e440a806a90bf 0x74c4d748638aaa 0x17f440a862a90cf)) (q (w 0x21de296830890eb 0x21ee0f587850b96 0x21fe014802705f1 0xc62441c06702a1) (w 0xb3616680390076 0x219c443ca2f0d5d 0x217a445c39b0c2a 0x10ac43a485f858a))) (q (q (w 0x15ac3db48758826 0x4b606b812c911f 0x1abc1cd856b1215 0x218a44bc9b51127) (w 0x1a22431c9650aee 0x147a44dc2c50a22 0x147a0bec52302fa 0x1ab244fc17d0af6)) (q (w 0x62409c8131126 0x3ac48d48938b66 0x185444b48a391ca 0x12e04a804a912f) (w 0x3fa453c1db05f1 0x6a407c4a978352 0x143c2d986889697 0x198433285fc969b)))))) (q (q (q (q (q (w 0x20403e85a096ab 0x167c042859c96cb 0xa401382f48b3b 0x194404185a08b3f) (w 0x2a244914b6d89c6 0x1042304b6f9202 0xef435e4b7389e6 0x1854306895096f7)) (q (w 0x2e1e0d28150970b 0x24725cbc62f0bd1 0x2e6e5bd891f0c62 0x16e45cfc60d12a9) (w 0x2e962b589489747 0x106a5d3c1a901f9 0x8e25d5c4df09b6 0x136c5d6c605102a))) (q (q (w 0x25a42fe4baf810e 0x2ece0cf81bc9763 0x82a5dac56b129d 0x24725dbc3310082) (w 0xc9c46c4bb98c1a 0xcc446e4bbb8652 0x14da5ddcbbb11e2 0xecc1794bbd81d6)) (q (w 0x13ac3984bbf81b2 0x137c23b4bc189e2 0x15ac4a64bc389ae 0x2f1e1198600978b) (w 0x253a5e4c2b70609 0x23c25e5c5890b02 0x240a5e6c8ef0646 0x2f365e68327065a)))) (q (q (q (w 0x140c2994bcf8d1e 0x2f4e38f81b497a3 0x2f5640681eb13e5 0x21ea5ebc785100d) (w 0x1b34391487b856e 0x280c0784bd9836a 0x61c09c813b036a 0x280e3c288288277)) (q (w 0xd743514bdb96f6 0x5400987b697bb 0x23c2d748c7918e 0x1c0c3754bdf8126) (w 0x2f7629e8bdc97c3 0x2f8e29e834b0d45 0x1cc24c4c9890531 0xc1a5f2c3c1077e))) (q (q (w 0xd743544be7877a 0x2fa63ce8a728d53 0xb625f5c1eb0879 0xff25f6c399039e) (w 0x13b42d44bef835e 0x2fce31e8a0c97e3 0x2fd60f481e512d5 0x1e125fbc1b50b61)) (q (w 0x2b7416e4bf98a12 0x2b765058a0f0b7a 0xa9c33c4bfb83a6 0x1a3c4e88b7a97fb) (w 0x259c251898a97ff 0x142c0064c018b7a 0x2fb61588bec9807 0x1702602c4db0fed))))) (q (q (q (q (w 0x267c4124c0783a6 0x6d42d6499f83a6 0x2b6c3248c009813 0x13c432c4c0183a6) (w 0x28409f44f18c2e 0xb6c0ad83748c2f 0x54009803a9817 0x303e0cf83fc981b)) (q (w 0x196c32c82931781 0x304e22985ae9823 0x1cc260ac9f70b51 0x9ec1014c1784ee) (w 0x163460a4c1984e2 0xed40ab81b4982b 0xffc3e6825f0e3e 0x16a40d784c507f6))) (q (q (w 0x219a12fc5ab0d72 0x307640e8c1b8eaa 0x28d44c74c1f960a 0x16644fe4c218b32) (w 0x308e2e886a693fb 0x205a612c99b0df5 0x267a613cb051476 0x1b443a94c29865a)) (q (w 0x29ca368cbed048e 0x306c3bb4c2b8c3e 0xac41cd827706e6 0x30b660d882a84ef) (w 0x30be0cb81890b55 0x30c64fb81b50b5d 0x1c5c376871f0b1a 0x30ce41587c50e36)))) (q (q (q (w 0x1f143908c3112cd 0x187c4c54c319056 0x28438d813e986b 0xac45f682db0d9a) (w 0x141c0528532986f 0xddc516813f1873 0x262c5f682470ea6 0xf041588c331862)) (q (w 0x30ce2c48777077e 0x20945f681c912fd 0x2e842a38c329877 0x2c142b9839b0d5e) (w 0xc45b188a0987b 0x27644344b63806a 0xac42c48b63187a 0x8b430886b893b3))) (q (q (w 0xddc4b387490b1a 0x30dc0e4898b0dde 0xac41cd882517da 0x15cc5d083bf0782) (w 0x2d8e4158777160a 0x91c1bb813514bd 0x15fc2c689671316 0xefc1e082b10736)) (q (w 0x262c4c78966987b 0x20ac1df83c1187f 0x1a444a28c3d0c3e 0x2c142b985691742) (w 0x20443bb839b0d5e 0x2d8e2a38b630eba 0x1d2435c85e50459 0x45c37783770b4a))))))) (q (q (q (q (q (q (w 0x283c5038bed186e 0x22843488807101e 0x2d8c0188007005e 0xefc1e085470562) (w 0x15cc1cd86af1742 0x27644158777160a 0x1d6c5038114800f 0x7c00e8001138e)) (q (w 0x1e15889d9000e 0x27661cd899f11a1 0x2d8e051809f0a65 0x306c0034c3d818e) (w 0x2a1a003cc1d13b2 0xddc3a0822d0bca 0x2fb461b81c914e6 0xf0415889c7104a))) (q (q (w 0x2e844158777077e 0x2c142b9839b0d5e 0x216461945e5903a 0x2e8461a49d98a8e) (w 0x2c142b9839b0d5e 0x30cc5ee88409867 0xf042c48c3113b2 0xe6c3578ba1077e)) (q (w 0x276640e8b050ae6 0x21e64488bdd10f1 0x30cc4b349d993b2 0xdda619c3bf0782) (w 0x4fc100800d0386 0x14c407281090a0a 0x1d4414c81d30a6e 0x29cc37786eb0e2e)))) (q (q (q (w 0xf041cd861f0562 0x133431c85af077e 0x2e842a38c3313ee 0xe6c3578b050ae6) (w 0x452072c6b9145a 0x600f801d0002 0x6000858901c9 0xbc08b85a50a6d)) (q (w 0x276400080350062 0x1d6c4f78a2d140e 0x2c142f287590ea6 0x1ddc3e2881d1056) (w 0x2f642d740018a8e 0x163460a89f70ae6 0x660d8000803b 0x1ce408b8b710411))) (q (q (w 0x16245ef87c50e26 0x22d41a28bdd1152 0x23c04680911182 0x1c1de83b70002) (w 0x1abc2b98c348003 0x2cdc618802f960a 0xefc1e0839b103a 0x162446888a110d2)) (q (w 0x31c04f853681cb 0x1b344b38705099a 0x74c30f82df1316 0xefc1e082b1013f) (w 0x162446888a110d2 0x2e840728a330eaa 0xe6c3578b050ae6 0x31c2838b5a8213))))) (q (q (q (q (w 0x1c844b38705036a 0x187c16f898b0d9a 0x2344450886903a6 0x16ba100c32d0656) (w 0x259c0da85e589d2 0x73c16f49d98e42 0x1c044c58c3d16e3 0x14ec49d89d91837)) (q (w 0x273c08486b89867 0x1abc2b982010f82 0xac41cd8b051742 0x1d542c483bf0782) (w 0xcb419580e51466 0xb7c06085208213 0x2514286820183a6 0x15cc2ba8c33065a))) (q (q (w 0x273c3e3825f0ad2 0x28cc08488171042 0xac41cd80e50eaa 0xc741df83c1076e) (w 0x162446888a110d2 0xcb44a2832b11d6 0xb7a619c3610002 0x3c429b4c4183a6)) (q (w 0x16bc5ad84c10a0e 0x263c41787c70983 0x30c44b381b51466 0x187c4c587090e42) (w 0x2c145d086af0ae6 0x21e41df83c10736 0x16241de88c110b2 0x262c00e896696b7)))) (q (q (q (w 0x3c42668536803b 0x31c37f87070f9a 0x740e782df16c6 0x1ae412f85730aea) (w 0x1d5451989cf0f8e 0x2d6c40e88171042 0xedc158839b06c2 0xef443c83bf0782)) (q (w 0xc742c488c110b2 0x27a383c0010656 0x28744ec409f8b12 0x30c43aa8a33013e) (w 0x1abc2b9861f1316 0xac41cd8b051742 0x210445483bf0782 0x30f416f409f8b12))) (q (q (w 0x27640e78701143b 0x97c2b98575003a 0x1d5451989cf0f8e 0x27c40e88171042) (w 0x22a442088e10b12 0xd844e2853d0a72 0xf041db82b10736 0x237204fc879077e)) (q (w 0xcac18e809f17ba 0x46198707077a 0x15cc128801c8003 0x2c145d086af104a) (w 0x279c50789cf0f8e 0x1a444038805101e 0x21f442288ad0736 0xddc0e6822c813f)))))) (q (q (q (q (q (w 0x1c6c3a08611027e 0x16243668a730d72 0xb6c2b982510186 0x2c145d086af104a) (w 0x279c5078775139e 0x27c3488807100a 0xefc1e082b10736 0x27e43e8845115a)) (q (w 0x14dc29880a901e1 0x259c51984cd01e3 0x30d4383c7091862 0x162443e8845115a) (w 0x6d42604b5b9742 0x1306384872112ce 0x1c044c582511439 0x1d5451987c70982))) (q (q (w 0x2d6c35c882b105e 0x2c145d086af0ae6 0x211445682b10736 0xf04531858910fa) (w 0xcbc1de84c1877e 0x14da384c547013e 0x28cc16d8461020a 0x1ae441587550f2a)) (q (w 0x162421f84e90c8e 0x22b41cd802e820b 0x108c3cf402f908a 0x6fc121822d1316) (w 0xb6c061813f06ee 0x2cf43aa863f104a 0xe6c017881d102e 0x287642288ad0562)))) (q (q (q (w 0x28745ce8755166d 0x1d44b3871b0e92 0xac41cd81050dda 0x4162c4887d115a) (w 0x28cc230810d0a6d 0x191c35c882b0f2a 0x4362c4843f09d2 0x14da50ec57317e1)) (q (w 0x41e0838b5b8886 0x262c08381d505bd 0x1d5451987c7143a 0xe6c017881d1042) (w 0x259c2c488450562 0xbe43e88ad021a 0x41e41087c70b55 0xbc2ba8ba10366))) (q (q (w 0x236447a8589020a 0xd143518bdd0a72 0x23dc478870911fe 0xf041de83bf0002) (w 0x2f8406340018a8e 0x41615886d0805f 0x1d543ba8c3706e9 0x9dc35d882b1052)) (q (w 0x15cc082898b12ce 0xac41cd8b050d5e 0x2e72086c58d0b1e 0x289213bcba1145e) (w 0x18fc60546d1985a 0x2e8440e88170eaa 0x14cc206800c8e13 0xb7c0c681c90a6e))))) (q (q (q (q (w 0x1c1461c80c7027e 0x29cc36686eb0e2e 0xdd42b9861f081b 0x1dd45828ba10d5e) (w 0x20a43aa8a3313ce 0xcac2c48a251056 0x216446088910da2 0x2e762a382b10736)) (q (w 0x16bc08b804109e9 0x614063822d0c16 0x1d240378071031a 0x61661b87a90e06) (w 0x1c26158839b0e11 0x262c37586ef0309 0xdcc0e480a117be 0x271c41282db06ea))) (q (q (w 0x1c4c3aa87750f8e 0x1af44158829105e 0x1abc2b981050b12 0x1c24158839b160a) (w 0x6162a38c1d020b 0x74c16f80a1018d 0x21a446886eb0e06 0x2f7c420840c97c3)) (q (w 0x2f8443c86a30a7a 0x2e843578573048e 0x151c158839b160a 0x1f1c1ba837313ce) (w 0x20bc3aa8a330eea 0x162435e882b1052 0x61418e832d0656 0x616158839b173a)))) (q (q (q (w 0xdcc35d8251182d 0x283c3ba89cf104a 0x10361588807100a 0x4fc53e806f0459) (w 0x1bbc36687490e36 0x90c0df80a10ae6 0xb6c582837506e6 0x1d544f38775104a)) (q (w 0x162435e882b1052 0x22b4158839b0e12 0x14f43514b9d908a 0x4fc0c68b5a97e3) (w 0x1a8c29c88f51872 0x1b3438d868d11fe 0xdd41b98573048e 0x1dd45828ba10d5e))) (q (q (w 0x20a45198a0113ce 0xc742c486bd1056 0x23dc4568845173a 0xac41cd8001030a) (w 0xe6c4cf40018a8e 0x93451c820a830b 0x1a020e7c1cf17da 0x9d411685e7081e)) (q (w 0x179e0c78c36881f 0x28cc22e85a30a61 0x179c1bb87770f2a 0x30ec282843b081e) (w 0x23b449e80c30082 0x149429e8539083a 0x1bbc06087490a42 0x20945f682db0392)))))))) (q (q (q (q (q (q (q (w 0x2354452886d0562 0x107455a440f8ad2 0x1dde29e845d8a3e 0x45a22ec56908b9) (w 0x11824cfc1930312 0x259c51cc4e9087e 0x9e41378208973b 0x24f4020899f173a)) (q (w 0x1ddc476845d0a72 0x2354452886d1316 0x281c30f8569128e 0x1d6c3e889ef1492) (w 0x1abc2b9840f0eb2 0x151c1cd8b051742 0x2404286818512b6 0x44808c1d128e))) (q (q (w 0x634052813e881f 0x4540d88616814b 0x14e449e8041022e 0x248c5f188ed08ba) (w 0x1b3438d80a5060e 0x2c1435782470ae6 0x281c411837506e6 0x1d743e8897b0c7e)) (q (w 0x219c3ac87530eb6 0x103c384818512b6 0x21b42a382b10736 0x251c286890111aa) (w 0x2f8c476440f8002 0xcb4195892312b6 0x251c207845d863e 0x307a000c0011202)))) (q (q (q (w 0x185e49f840f8ad6 0x1dde5828a3d0d79 0x253251ec56b0b06 0x2f4a207c40f030a) (w 0x30542d587cd02c2 0x262c5ce4bd397be 0x1a8c5a48041039e 0x246c5f1834511ca)) (q (w 0x15ac42e8895118a 0x204c5828ba1094a 0x1d643ae8a491046 0xefc207868b10ce) (w 0x185c1b083c1077a 0x208c08686bc839f 0x219c3a9875d139e 0x28f442e8895118a))) (q (q (w 0x43600081cf0e12 0x23642d5810317a1 0x1a4447f88f717c6 0x28cc50087c705b6) (w 0x207441088f10eaa 0x160c51e8b05077a 0xe6c08688f90ad6 0x97a081c0010562)) (q (w 0x43644a88c51796 0x160c460889104bd 0x20844e787c7021a 0xd844f58b05102e) (w 0x4361df83c1076e 0x20844e787c704bd 0x22844688b05102e 0xf041db8361178a))))) (q (q (q (q (w 0xcac0008589077e 0x73e081831d065a 0x103e48d8be311c9 0xedc1b08bdf04bd) (w 0x205c4e783bf0782 0x15ac58288210f8e 0x16240e78879081e 0xc7c18e8001021a)) (q (w 0x1dda086c1030656 0x25342078bcb13d6 0xcb4195810d147a 0x4360818001063e) (w 0x22b418e832f04bd 0x73e47c858310fa 0x23642d5810b17a1 0x23dc0e788ff17c6))) (q (q (w 0x23c451989cf0f8e 0xefc40e88171042 0x2c141db83c1077a 0x23e42b58583147a) (w 0x41b08103021a 0x24045da8c1e8207 0x40c480894708ba 0x127c5fb40018002)) (q (w 0x30543e6801d0e3e 0x4c00a87c88207 0xdbc38e410d9166 0x207440b872b0a9a) (w 0x103e0f5897c839f 0xefc081cacf0205 0xe7c2c486bd0782 0x212435886ad073a)))) (q (q (q (w 0x117648888b11102 0xe7430bc61f0d5d 0x1c1c3acc98b0e3f 0x1af435c83c1077e) (w 0x15cc2ba858916f6 0x22c4440884908ba 0x259a22ec91114c6 0x127c39847598eb2)) (q (w 0x1ab42d48c15073a 0x1af41df83c10d62 0x1d644c789128eef 0xf041df87770ae6) (w 0x1f1c2c486bd166e 0x201c4078a0113ce 0x23bc22e83310d22 0x244c45888811092))) (q (q (w 0x244222ec0011222 0x20ac50087598d1a 0x1176000845d1047 0x24245f18a431205) (w 0xefc30e8c3e90f3 0xe7c2c486bd0782 0x212435886ad073a 0x2f9a44ac8b11102)) (q (w 0x187c405497d856e 0x6cc276898b173b 0x16ac2d4890712ce 0xd143518539182a) (w 0x1af448183c1077e 0x2cf43e3858916f6 0x236c44a881d1042 0x220442488ef10f2)))))) (q (q (q (q (q (w 0x168243cc9091162 0x259c52f84bd033e 0xe741fd898b1012 0x187c61f4895872e) (w 0x2f9e45888811092 0x2fde4fb84cd08c1 0x2fdc4b3880b1315 0x1abc40e8b3d0f2a)) (q (w 0x241c020889517ce 0x236c1a286a30a72 0xedc1e083bf17c6 0x2dec35e86b91206) (w 0x15a42b985750b12 0x220442488ef10f2 0x244c484845d1162 0x2f7446d48798002))) (q (q (w 0xfec1a28902912b 0x172a605c3b7077a 0x13a44b3844303d2 0xd143518539120e) (w 0x264a60bc8b11102 0x305c48182b7064a 0x6c424f898b1816 0x22542d585a9035e)) (q (w 0xe5c1ce839f0b12 0x22c442486b10d5a 0xefc4b34c0b93ce 0x19242e24c178782) (w 0x30e40644c2d8886 0x3a40d881990222 0x1c0c60b8c2d12ce 0x28e438f898b0dd6)))) (q (q (q (w 0x1a8c29c89070082 0x21245f188db068a 0x66648488b11102 0xe74357824706e5) (w 0x190c23e85e8848f 0x26144b386ab045a 0x78c0f3837506f2 0x2f2407380e3014a)) (q (w 0x1d0444a8325060e 0x91c4c58a730e2e 0x66448182b7077a 0x302c2b985750b12) (w 0x279c3ba86e90f8e 0x2b1c3ca8a331586 0x20a441788310e26 0x151c22e88791056))) (q (q (w 0x22c4440884911de 0x38e00089131212 0x22c444088490205 0x285c3bb41039222) (w 0xe7c08183310d1e 0xd8440986b104a6 0x15ac45888811092 0x1af41df83c11222)) (q (w 0x97a081c90b0b06 0x22c444088db0686 0x1f1c0ff86bd076e 0x40c40e88211402) (w 0x1af448183c1077e 0x160c2b5836116f6 0x244450f89111216 0xe7c5f3410391de))))) (q (q (q (q (w 0x73c40986b10c3a 0x1af41e083bf0a06 0x242c2c1856b06c2 0x2b0c3e38c0a8333) (w 0x20ac414882f158e 0x242c2b581030332 0x244c477890901c6 0x31c16e40018002)) (q (w 0x40e0b7852481c7 0x6660b780b101b5 0x2fda0f3c1d3040d 0x2f04604425f8082) (w 0x11760d2856486f3 0x153223ec04108bd 0x5942d741398272 0x4e20b2c4f31596))) (q (q (w 0x287c4a241398ada 0x1e00386d08adb 0x2c1435785730819 0x1c241cd880713ce) (w 0x1af439d858f0d1e 0x21144568547013e 0x15ac577409f90fa 0x276c0c2809f11f2)) (q (w 0xc8c26086bc813f 0x287c1968589065e 0x2f1460f409f813e 0x306a003c8ff000e) (w 0x39438387551466 0x2284434839b0562 0xefc1e086b911a2 0x15d42b985890d7a)))) (q (q (q (w 0x23fc003831f0656 0x2f4c62040e5813e 0xefc1e088a10562 0x20843aa87c70d7a) (w 0xe6c0728b05103a 0x23fc003832b0b12 0x279c08440e5813e 0x23fc00380e51052)) (q (w 0x2f841ba4109813e 0x2e842b98109048e 0x1d544f38775160a 0xac4072882b1052) (w 0x23fc003832b0736 0x140c0e74007813e 0x39622e855c813f 0x42620884650861))) (q (q (w 0x616158839916e1 0x305a0e7cb870ac9 0x23344c789d50de6 0x22741cd82b110ca) (w 0xac419582771116 0x1c00086c10d7a 0x22742828c3a8733 0x1d0411687850c16)) (q (w 0x2f7c61b8a7306ee 0x30c2b983c1077e 0x2c1408286af0392 0x26bc4e382db17da) (w 0x1d544f387750f8e 0xe644158829105e 0xe6c158832b04ee 0x151c00380010d82))))))) (q (q (q (q (w 0x1abc2b98c2a820b 0xe661cd8b051742 0x16f4282861d0849 0x207459e871d15b6) (w 0x305c3e687150732 0xac4228898f03a6 0x219435e83bf0782 0x30d4357440d919a)) (q (w 0x207459b89d9143a 0x2334432839b0f8a 0x148c20e85bc88bb 0x1d540e982df0182) (w 0x103449c845d167a 0xf04286839b0562 0x23a429e86bd077e 0xe6c40e8a12881b))) (q (q (w 0x11960e989fe88bb 0x1b04206845d167a 0x11761cd8a12881b 0x7261bb81c90459) (w 0xac40b0815905be 0x18cc44e415980aa 0x58636086b9081a 0xac4474853d0401)) (q (w 0x10360498bc08403 0x1abc2b486150401 0x20a43aa89e7160a 0x143408281611056) (w 0x1c00086c10736 0x20a44f38896820b 0x2c1457385a882c3 0x28f404f8b048403)))) (w 0x414360894b0ad6 0x2b5404fc001000e 0x27e082809f02c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,140749569327163),(2,3394471156330082484260),(3,1116985075087925301),(6,14647012050793696116740),(9,927837191354343568),(10,927848737300267152),(12,131954415648880),(14,4259921471595009711509078536024762669326188548),(22,13020315655),(23,188180185188519328770460614660),(27,13020315785),(28,106662762528900),(29,106663836270724),(30,109414427279492),(33,145140366901257),(35,92369178460297),(36,109961364504713),(37,13423149193),(39,102816686727318),(40,66525151559718),(41,128657424261157),(43,15089778950057228369924),(58,14942214005766452543494),(62,106663299399812),(63,106664373141636),(64,113812473790596),(68,12080996517),(79,527416864596132673019980455977),(82,1270064574820999191),(93,15704744083),(94,193138595433860469253046665220),(99,1243008891927830546),(100,1243022086335799314),(109,810733705035423890),(110,954848893111279762),(111,954862087519273109),(113,6247665517753317075163893828091922),(114,990912328639266975),(120,103373414390132628451999768),(124,86871620378770),(125,100065759912082),(126,100066162573463),(127,100066162565266),(129,8117526774614708166811),(131,209463274078240),(132,128106796474565),(134,927840490963058740),(150,65289853400927223680278678),(156,12765570287405265018909),(157,27505239355246035083657239),(172,427445834174956952683695839196888281915421),(178,1585329197550215197),(190,972894631594852509),(194,11363460090923177025556),(204,98966449619093),(218,1297054836638056472),(222,88521290514584),(226,15384809760547429187619),(228,3501622630364165626688855275205095228422004762),(231,552187756521978178479307587730),(235,10773132750418941878306),(237,11544101029),(238,12080971941),(239,13020315653),(243,10920724722354997215240),(249,10846928735012546469922),(251,11678318759),(252,12215238823),(254,111225344864161877822070821),(255,206716306530329),(256,423388947876896821),(288,1342104578082299938),(291,14020939660391073857581),(303,945885326617211867331729629209),(309,1080961229026328744),(315,252230719546564633),(331,1369121227842879528),(332,1369155862660497452),(341,131955422773452),(358,480378166082176798266108297348),(363,140754200363191),(373,9445579743086698168480),(434,3137893),(437,3252519),(440,136905372795061),(444,32156247482411702753523693029000310596371015057412),(460,14316384801496162762756),(484,34156249865056302080851974),(501,1157529020365422758),(518,279798931323641768027426439172),(519,4464391319804625436713),(530,1459208065542299714),(535,995412079304810690),(536,112163609419970),(537,116561655931074),(538,116561924366530),(539,116561924391109),(542,196821105074214),(549,13423403202),(550,13826064583),(551,13826056386),(558,208914793062453),(562,195720653479977),(574,12101392913613734617113),(577,2916357),(598,14228611241),(601,130306155331784),(616,27984953380),(620,9445818463007429746864),(632,202317723713613),(634,12396716465226540220488),(638,114912791199944),(639,121510263562434),(673,14631469139),(694,25704726740),(712,4464364289959383040008),(718,1827034),(719,101167217918085),(740,11437233557518980268057),(754,1585318751183118368),(755,28134910155610123484985071313128629893376243793924),(776,63140905940658197167665842912078381060),(777,9445588753034933149851),(779,25501859885),(786,16108069098),(787,91817341689912),(788,15705251985),(792,1720444884228071518),(799,3383611),(832,28723265586),(852,1153058409375531161),(857,23958741052),(866,9187523484437563342993),(867,1657386792527667248),(868,14499438098204019703812),(869,1657386792662171721),(870,14794631044877875544068),(871,9445579743636118282393),(873,1540276157235519513),(874,15089787958356128956422),(875,27985281116),(876,16711917713),(877,855785096082620477),(878,1121499673590669476),(879,3547433),(880,8121098332),(882,3252489),(883,8228103644170304241823),(884,3416427),(885,14610163604140780027908),(886,14794640053176776130566),(887,14942204997467551956996),(888,15975105570906134839331),(890,119860995547231),(891,14610172612439680614406),(892,15532383713137105600547),(893,28454830130),(894,66527701729336),(896,3219733),(897,3252501),(901,3252503),(904,2941285),(905,3449113),(906,3219781),(907,3186971),(908,196821105123366),(910,28253503538),(911,25501851693),(914,3318049),(915,3514711),(916,3514715),(917,3383643),(919,4464382312605236477988),(920,1582216129875072045039775274549252),(924,3449129),(925,210015244378174),(927,27716534310),(928,3186987),(929,3219755),(931,38387453335714659312222246),(935,60755311598650549368701076),(938,3449141),(939,1697926886091219038),(940,206724830494772),(942,3547445),(943,208911236046869),(945,25502253147),(947,3468303168071438483481),(948,3547447),(953,8892186430823445373088),(954,3416379),(955,520014602124716401344517034391482388234244),(957,3187007),(958,208914793455707),(960,13020315665),(961,3416411),(962,27985068082),(964,11363865418738669363250),(965,3252549),(966,195720653922372),(970,3449161),(971,8670825501939333480621),(972,3514697),(974,3187019),(975,23891632196),(976,25300598820),(978,8120631301),(982,25502253133),(984,231453506551830),(986,13020315793),(987,119859787743322),(988,106665111339066),(990,106663903379496),(991,106662829637656),(995,3514721),(996,106664708685876),(998,14351918195407746891782),(999,9445818460807802511536),(1000,3481957),(1003,65289410679062857581273236),(1005,65289410679062857581273238),(1006,8670825501939333480623),(1009,3383659),(1010,3481963),(1012,11437260579116945915929),(1013,109964183093320),(1018,14228742341),(1019,128656686538949),(1020,27716632626),(1021,128655880765546),(1022,13020315774),(1023,136352462159992),(1024,106664842903606),(1025,14228668562),(1028,10805797016),(1029,195720317870121),(1034,1071985919098699949),(1036,71939757236704607144108230),(1037,71032730817084561135534275),(1041,210573121191988),(1042,11363464597822077575204),(1043,66498890031626630177816770),(1049,25637150847),(1050,71032620136623418419798216),(1055,828761849185239188),(1071,959367887847751827),(1073,589330491430676115860351524996),(1075,1387141124581662761),(1082,72544330885527007770747075),(1083,93694813499436360385576998),(1085,126043725959730191338496041),(1087,103366442524805),(1089,923340188796805266),(1091,20737523772),(1093,508939197244416041),(1095,119859787743325),(1097,1080993118420090992),(1101,124259109609619),(1103,8043753310768959422660),(1105,981884784526180375),(1107,6936804533563573993620),(1123,981897980142665818),(1198,7969952822025031950489),(1199,65288746528717261354745992),(1200,1071986469458452675),(1201,3121509),(1202,1826961),(1203,14462598659850004201478),(1204,8892398125842777112708),(1205,1582191371073917402547305542893572),(1206,23576488700422420093337604),(1207,1720444884026351671),(1208,104466155479194),(1209,116558433542167),(1210,27716862022),(1211,208923317141564),(1212,12081004709),(1213,3383607),(1214,11437553315291949621270),(1215,1541626551262151142884897198227460),(1216,71032730776550515221758147),(1217,1062978719374139562),(1218,14351864145614343290884),(1219,196820165550118),(1220,277321540198485968529253335044),(1221,14499483139698522718212),(1222,1121496924677242941),(1223,210015244501071),(1224,11437260579666835947561),(1225,11437260579666835947545),(1226,846779546229530778),(1227,8191345281055680061587),(1228,544759813722670512407171031194),(1229,3481959),(1230,7584055332),(1231,10330460438842279403528),(1232,3088741),(1233,199018987479114),(1234,1630365194897940522),(1235,2711877),(1236,11437481256048577101871),(1237,3383655),(1238,2582791897438652497940),(1239,1387141124581662756),(1240,3137879),(1241,1477224113386323976),(1242,25502294108),(1243,1121496924677259414),(1244,102816686710948),(1245,196835533275215),(1246,104465887043734),(1247,196819963994185),(1248,25502113852),(1249,3088753),(1250,140754200232119),(1252,23958855736),(1253,3088743),(1254,8121073737),(1255,3383679),(1256,3137913),(1257,136901748498596),(1258,3984766966688788135977),(1259,1121515067961417897),(1260,65139311434396155139370812214536699910),(1262,9187564043772244574344),(1263,210015244476478),(1264,11584834533905645584410),(1265,136904768684201),(1266,27985141820),(1267,3416445),(1268,66526627987512),(1269,14631469149),(1270,8117540287063797637315),(1271,3481897),(1272,1121500773102297238),(1273,28522168358),(1274,25300942886),(1275,210015244394575),(1276,69827109044280),(1277,9445818437715440771232),(1278,1720563082667376719),(1279,23891681316),(1280,3449209),(1281,25703366706),(1282,1153058409979510985),(1283,3514649),(1284,8191340772507713495187),(1285,3416421),(1286,572023680512278584),(1287,3416373),(1288,140754200232117),(1290,25301082174),(1291,3088737),(1292,927846537807249552),(1293,3137889),(1294,193520355352649),(1295,3137657),(1296,69827109437502),(1297,71939794188723605458084010),(1298,25636626494),(1299,24025874505),(1300,193137688850243785514731831302),(1301,24025571366),(1302,3383639),(1303,3121461),(1304,196821105123398),(1305,3449175),(1306,210562785624134),(1307,69824491888702),(1308,180325209153544),(1309,27717001278),(1310,572007184616349749),(1311,1153058408301502617),(1312,15704367109),(1313,210015244214327),(1314,1076430138050854968),(1315,2695289),(1316,3481929),(1317,3448953),(1318,69827109306430),(1319,8523817022),(1320,3407993),(1321,9731686470),(1322,2924665),(1323,210022760964190),(1324,84627500849882925092773908),(1325,100617260621977),(1326,855784546461098150),(1327,999920078253891738),(1328,1153058407294771353),(1329,3121273),(1330,8121057372),(1331,23958749276),(1332,7248511044),(1333,25502244956),(1334,188022797254729),(1335,8121057348),(1336,25234964625),(1337,14315015698961427202052),(1338,108207679444108426217816200),(1339,423383448909439001),(1340,136903761928337),(1341,1153058409979224233),(1342,25502244924),(1343,7010605022307165798560),(1344,108205650050054890407919689),(1345,106664776065169),(1346,11474127033020337799176),(1347,25636626542),(1348,196817279442985),(1349,210015244656747),(1350,115461123681349351664394352),(1351,28253716516),(1352,14351940706808008589316),(1353,180324806451208),(1354,195720318132297),(1355,122607761547410),(1356,196821105074246),(1357,23891632164),(1358,66527701696548),(1359,8121057316),(1360,1825610005947136739028914172723204),(1361,1585318751249883161),(1362,8080624266071344644251),(1363,24026931399),(1364,193520221249616),(1365,1585329197416144969),(1366,1540282755110592537),(1367,3088727),(1368,188572553150496),(1369,1085495616790994984),(1370,195717633581097),(1371,25502916700),(1372,1044951675272970385),(1373,92368707969063),(1374,102266795630643),(1375,196820165550153),(1376,227054654513205),(1377,3449191),(1378,3137895),(1379,3449143),(1380,3137847),(1381,1585329197550370889),(1382,196819963797545),(1383,2891897),(1384,23892697156),(1385,197370860912734),(1386,210015244656734),(1387,69827109437534),(1388,72241988714110318246510746),(1389,195720317935657),(1390,1032507282617525101353203286052),(1391,7859159751647963676819),(1392,855787295844262058),(1393,136904768684215),(1394,1582161660512826952449269436645382),(1395,3121505),(1396,51683221012512),(1397,105015642562618),(1398,69827109462110),(1400,66527701991480),(1401,209465488818270),(1402,572017633064108124),(1403,2892119),(1404,25703448636),(1405,120960574963845),(1406,72544257098550712462819502),(1407,3023207),(1408,12618527793107528466487),(1409,3121511),(1410,208913383776309),(1411,23891681348),(1412,71335294326897291684176051),(1413,11437841596245636210738),(1414,195720653922340),(1415,24026341446),(1416,208914793455708),(1417,23892107332),(1418,69827109412958),(1419,210562785706016),(1420,124258908299445),(1421,193132549993065123368197554182),(1422,25703596102),(1423,60479448432713),(1424,51509167028041400507472876234195648516),(1425,180327490854980),(1426,3481969),(1427,14832050289),(1428,1044953875101589649),(1429,2941271),(1430,7010609521507941220505),(1431,837767947586076827),(1432,13909998085582491738204),(1433,71032767638504118662086810),(1434,202317723713616),(1435,28186492957),(1436,136905372663989),(1437,188574767890526),(1438,3449189),(1439,124258908332215),(1440,1121528812662235281),(1441,846777897297813652),(1442,51682550005810),(1443,60480387858500),(1444,8043757814362546061384),(1445,122605748281490),(1446,129206912049330),(1447,140754200436905),(1448,118761551708293),(1449,12986931216838931570757),(1450,9482711950605160300746),(1451,524942193923226595085950009476),(1452,202317723689033),(1453,188022797180950),(1454,210015244238879),(1455,210015244181535),(1456,66526762311702),(1457,188022796754963),(1458,122608566812804),(1459,11585127268431583174682),(1460,7969898771128894758983),(1461,25636626545),(1462,16108085471),(1463,1612388733432086598),(1465,12101573059248231096345),(1466,9445854480807251869865),(1467,1616854396015837264),(1468,7010609527555859259557),(1469,1720444882952609847),(1470,59489240638144097699440205570995519494),(1471,9445737372922148159647),(1472,210015244607582),(1473,188188649182078809048271159300),(1474,16108044397),(1475,1004404981955256466),(1476,25703579708),(1477,230281935174479653866211246084),(1478,208914793455676),(1479,188181697009966716149051817988),(1480,27985322044),(1481,188022797328454),(1482,188025011920966),(1483,1630365194763722826),(1484,846844682090460359467689254934),(1485,115461271264294843655635003),(1486,23891124265),(1487,15704506477),(1488,25501802525),(1489,195728774250564),(1490,128657491050589),(1491,122607761555607),(1492,195720318001197),(1493,8338932739496235008195),(1494,8781708649256550088878),(1495,8781708649257959547066),(1496,596759038692808002157692452996),(1497,122606352302232),(1498,14630764637),(1499,89464975092337560468619289),(1500,128655075156022),(1501,819747501359702073),(1502,1540282754305286169),(1503,959367887847833757),(1505,8560293671679284551816),(1507,8781713157803979694253),(1508,11437260581316170539046),(1509,1785951),(1510,819754099503210553),(1511,1693453527530406009),(1512,188022797328406),(1514,207265324261417),(1515,25300713522),(1516,188180185373013794954013704196),(1517,4685896378171135549490),(1518,140754200207513),(1519,23623090193),(1521,1153058408100192409),(1522,21103076649220553042591711637287256068),(1524,12212086874558538317828),(1525,1612358492768100393),(1527,1153025970829393953),(1528,1153058408100200601),(1529,572023680310951992),(1530,1582191369562944595469756170027012),(1532,229254281846834),(1533,1032507282617525101353203286057),(1534,9445818464107209818285),(1535,4686017981958144327735),(1536,3969705527225467356632533674699582020775886852),(1537,119989245278008415965200388),(1538,128657827389637),(1539,1603340845535633449),(1542,7600842276523323031684),(1543,9445737372922416595103),(1544,500914421684394344904658361086213282119684),(1545,12986931206393436872736),(1546,1720568580225597519),(1547,118479416146543790858043398),(1548,10920972421984172711972),(1550,1715903897379708969),(1552,69824491937862),(1553,9445854494552153989304),(1554,24092753970),(1555,572007734372163637),(1556,544968544220520489),(1559,193520221020191),(1564,188022796804115),(1566,12618815991593413312533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41600f802105bd 0x58614a861b0cb5 0x14c204fc589013d 0x2c744c744c18a0a) (w 0x2f2a220c6470882 0x179c0e446d18a1a 0x20a43aa8775135e 0x18e43a486b91056)) (q (w 0x182c30d8be50dde 0x216446088911286 0x2c1435785730ad6 0xcac13b83bf0736) (w 0x7261958c1d0562 0x250a13bc39b12ed 0x15d42b98be50c72 0x16b432b8ada8bcf))) (q (q (w 0x1d0c391837902b2 0x18c431c8c170dda 0x4141df83c11286 0x2cf42f386b90562) (w 0x20743aa81050c7e 0x273c35c82b10736 0x20843e388c1102e 0x1c0461e410584ee)) (q (w 0x6144a18639182e 0x28cc3aa810500aa 0x205c4e786b9103a 0x72444882771182) (w 0x41651782da80ab 0x156360858900a9 0x25da0acca2f1609 0xe6c35e882913ce)))) (q (q (q (w 0x27c02a86c10b12 0x23f202ac0070002 0x2e44414409f95aa 0x16241cd88fd013e) (w 0x15400380010d82 0x15621d84c0800f 0x16b204fc39b1851 0x41c58241858f8e)) (q (w 0x207459e8ada8393 0x1b044ac86150d5e 0x24041cd809f12b6 0x149204fc001000e) (w 0xde62b082778332 0x104c2f3c4a90861 0x195e0f285c68c73 0x15cc323871f17c9))) (q (q (w 0x22044248b370eee 0x201c4f38a011162 0x2444347880f0f8e 0x15cc38f801c8de7) (w 0x279c3e38b370eee 0x1a34403880f1402 0x220442486f30662 0xefc1e089111162)) (q (w 0x1d6440289cf0d72 0x1af2379c58911de 0x244c2c486f31046 0x2b9c35646f3813e) (w 0x15d430a8c108e0f 0x279c5928161136a 0x18cc35c8829105a 0x22c444088490782))))) (q (q (q (q (w 0x18540fe85ba8e13 0x2b0c59e81fd8e32 0x20ac319882d164a 0x1aba384c7090d7a) (w 0x29ca391c39d0c36 0x1d0e3e28b37143a 0x244c4778709121d 0x1e2c3754709813e)) (q (w 0x15d41cf86b08eb3 0x15cc30c86ac9027 0x1866391881314e6 0x27c48985890e11) (w 0x600086f30d82 0xa62384c0570f55 0x208e105820704da 0x1b8e3e686e30085))) (q (q (w 0x197604980910cb9 0x18c2418c7d10df5 0x22063c6887986ca 0x289a44ac1d31619) (w 0x2cf444a48979586 0x205c395854a92ef 0x6fc121822c938f 0x23423188bc8487)) (q (w 0x107428f44638126 0x9c015852693b7 0x28be00a80389427 0xb6a577c6851759) (w 0x14d258ec0c3056a 0xc2221dc5050876 0x259a5b8c30704f2 0x196a5c8c4cb032e)))) (q (q (q (w 0x262c5c84aff95fe 0x2eb63a682969723 0x1284136816b171d 0x1abc32e865b049e) (w 0x120c38c81fd0d5a 0x279c59285bb0b72 0x20a44168b3d1586 0x2a1c31986151056)) (q (w 0xd45c841fd8c66 0x2e4619f83128cbb 0x185a5e0c2b30f09 0x20c42dc46178742) (w 0x2f1624c84249063 0x16e25e9ca0b0fe1 0x8aa5f0c68313b6 0x2df25f3c2730386))) (q (q (w 0x7ac3e589ab12f6 0xe525bec2af15b6 0x2ef25f6c38f04b2 0x2cf42dc45878b0e) (w 0x3026208844e97ef 0x25aa605c1470ac9 0x172a608c445088e 0x307629a8c1b9656)) (q (w 0xd5c60fc0d705e5 0x30ae0ea85ba9853 0x205a616c4db0ac9 0x175c3524c318ff2) (w 0x30d60fe80189867 0x1a843608c3790de 0xd1461dc00f0022 0x30fe57d885a987b)))))) (q (q (q (q (q (w 0x3a45fa4c418d0e 0x2b0c29b8c438b96 0x20f441b801b1466 0x187c13e8730988b) (w 0x1ab435c86bd0362 0x20ac59b85ab143a 0x110462287c5103a 0x110c41e88370036)) (q (w 0x2d1428285070b12 0xab43de886f0b12 0x4400788570886 0x1c1e3838aca988b) (w 0x3c62285d3186d 0xd6c10f4c458022 0x172c0f081eb108e 0x213c5de87b31336))) (q (q (w 0x110c0128029187a 0x14f43df8c4510ae 0x2d4429c8011001e 0x17c03186870afa) (w 0x21ba5a8cc410ad2 0x2d465a88c3d8b12 0xb6a620c81d0d5d 0x15a461f4887910e)) (q (w 0x31161548222987f 0x311e0d581a50721 0x311254ec1d31539 0x2a72622c0250052) (w 0x6243984c49865a 0x31363438c3e9897 0x16aa627c2370bfd 0x1adc13e8b371896)))) (q (q (q (w 0x312e41e88370036 0x314660a86b90d7a 0x314e1e189a90d75 0x315e4c58c5592ce) (w 0x1f2442783231742 0x20dc00d82c3058e 0x2d443ff82ad107a 0x30544bd8011001e)) (q (w 0x94c30e8c510b1e 0x201c4f386ad0d62 0x20144e7880f0f8e 0x31664378c4d1402) (w 0x1aec427831d1351 0x2f944b382c110fe 0xe6c409884b1316 0x31442c78c5910a6))) (q (q (w 0xe5c129861d182a 0x25ec3e386b10d5a 0x203c50089e7139e 0x20dc00d8807100a) (w 0x313443782ad107a 0x3c5a887ff0d1a 0x298c357487f8022 0x7d41e8831896a3)) (q (w 0x31460758112989b 0xe325aec3c116b9 0xd4417a4c59874e 0x31764fa868e98b7) (w 0x21fc013802918b5 0x1b343bc83a498b7 0x223c2868afa874b 0x14ca3bcc8030ad2))))) (q (q (q (q (w 0x1da41844c5f81de 0x2ade55b838e98c3 0x11fa531ca630d61 0x13262648c63880e) (w 0x319617a83db05ed 0x15cc53982730f99 0xdcc5af873b060a 0x25ec3588813048e)) (q (w 0x20144f38775139e 0xc741cb8691100e 0x316c17a82f70ffe 0x4400d800f0052) (w 0x21fc41e8837004e 0x214c42783bd056e 0x1434401427390de 0x309c008800f187e))) (q (q (w 0x9cc3e48a3d0f6e 0x213c1de8011001e 0x3fa139c86f10a6 0xe3a613c12f0372) (w 0x1af42a683b7026a 0x14342924c3f8b06 0xe8430e8c5698b7 0x1ab45d08b5f182a)) (q (w 0x273c4bd87c70d62 0x201c402880f13ce 0x20f441b801b0d22 0x21bc4278323055e) (w 0x44007877898af 0xf1407383068ef3 0x1de63bc8c5698cf 0x301c62bc4a10d59)))) (q (q (q (w 0x65435e4c078c3a 0x1f32183c3c5060e 0xe9c17b4c698c86 0x9c01487791096) (w 0x31123bcc27310fe 0x1b046114c6b8ba6 0xc244bd87c09847 0x31be221876698db)) (q (w 0x14342bd4c7183d6 0x9c03185231426 0x30d2015c05f0056 0x31c4423806398d6) (w 0x1624008800f0d3a 0x7846368aca98e3 0xd6c635821f0032 0x94008800f0052))) (q (q (w 0x28c0f1896a98db 0x2dc451c85330876 0x28cc08a8c670612 0x6c3898ac70f2a) (w 0x1624075883d106e 0xe8462547138082 0x30543588a25150e 0x1f1440e882b143a)) (q (w 0x31c463687bd0e26 0x14e442b82af0ad2 0x1efc190858901d6 0x274c3e4802b0a7a) (w 0x1c4e00780110052 0x20ac3588397187d 0x1ebc51989e70f06 0x143429987b7111e))))))) (q (q (q (q (q (q (w 0x16243898afb0a02 0xac29e87bf01d6 0x213c437887f1006 0x44139877910d6) (w 0x16045564273801e 0x1de626585c48e27 0x13d2427c2370729 0x28a2447c5b10986)) (q (w 0xa2c0fb496b832e 0x6240c586bc95f7 0x30fe27185fc96e3 0x28944374c4b8aba) (w 0x21fc2cf4c6d876e 0x124432685fc8b3f 0xae29e802a98e3 0x211c61bcc6b186d))) (q (q (w 0x1f2401587bf0656 0xc74008800f0b3e 0x110c587821e98d7 0xa429d88570bb2) (w 0x30f42d54c73804a 0x4cc50981af0ad2 0xcbc4218027004a 0x1ffc18e859f0f92)) (q (w 0x3c008880318d6 0x215c1548a809427 0x1f1c509853b18e6 0x1a34406880f1336) (w 0xcb442380250052 0x167c3e4832f1086 0x200c63587ff063a 0x14ca421c011001e)))) (q (q (q (w 0x1a52509c5030b02 0x164c2994c3d9086 0x31ce20f85bc98d7 0x9cc1e586f310a5) (w 0x115410346f38d16 0x1bcc18981e100a2 0x215c0fd827310fe 0x1bce31e86ba88ab)) (q (w 0x2ad40e982cf08a9 0x20344f788071416 0x212a22ac8430d2a 0x115622a884b8b3e) (w 0x11544238627043d 0x215c42180250052 0x115461d886a88ab 0x440078c3688ab))) (q (q (w 0x30de1e980f88c4f 0x21fc0078313062e 0x20c0fb4c3b84e6 0x214a63ac00f01f2) (w 0x30ec63a804f013e 0x1f24401802b0c4e 0x9cc008800f0b3e 0x189e63683148057)) (q (w 0x20144e7827310fe 0xac3ff88430d2a 0x31aa636c011001e 0x83c4234c6b8a06) (w 0x214c1da886707ee 0x1f24421806100be 0x17e00780110b3e 0x1edc52f8569156d))))) (q (q (q (q (w 0x67402f886f18d6 0x3e45a583110342 0x21fc61d8c6d01c2 0x201c50789e704e6) (w 0x115434a8805145a 0x3c01587ff1086 0x734071405f8022 0x19fc28389850e0a)) (q (w 0x14cc3a18a1d0d9a 0x6c30b85891742 0x404421883d106e 0x280442b886f0876) (w 0x28b44038a0f13ce 0x1a5440787c7100a 0x1ffc2cf87c91086 0x17c008800f0056))) (q (q (w 0x17c070862680bf 0x20144e7827310fe 0x3c01587ff0d2a 0x1b0a015c8430022) (w 0x17e1fd83f70cde 0x62015c02b10b5 0x87c62281e10e32 0x94008800f0052)) (q (w 0x283c433884a804b 0x1864218691100e 0x38e611853910b5 0xac030820f90d6) (w 0x9c413786ba80c3 0x80c37787510532 0x74c60386171742 0x27bc3e8883d0036)))) (q (q (q (w 0xa41d382ee876b 0x1f22013c87f004e 0x279c4e78027076a 0x1ffc61e8807100a) (w 0xf2c18981e101c6 0x4400780610f72 0xac421827310fe 0x30f410740278caa)) (q (w 0x1ef4013880d0056 0x1092013c011001e 0x9c61a40298f1e 0x18a013c011001e) (w 0x30d2030c011001e 0x20344cd80250baa 0x9c03087ff0d22 0xac4218011001e))) (q (q (w 0x16644c7402590de 0xe8c06282e0804f 0x74c00d8c010057 0x28a2030c83d106e) (w 0x1842e386bb03d2 0x20f441b80010c2e 0x1f243de827305f6 0x166c030c011001e)) (q (w 0xd041a187bf0b32 0x279c50583391086 0x20344cd8807141e 0x1ffc3468805139e) (w 0x3c0128273068a 0x3143ac40638022 0x14dc0898445084a 0x185c0748b7116c2)))))) (q (q (q (q (q (w 0x279c41e801b00c2 0x28b4406899b141e 0x16f4251880f140e 0x201c01380631416) (w 0x1ef40e98843153a 0x1f241a187bf0682 0x1a3440289cf0672 0x9413983450ffe)) (q (w 0x3e4378011001e 0x4628185810a61 0x68407c401b8886 0x1860ac89ae804b) (w 0xc62031c5d30d4d 0xacc16e40e38682 0x72c4bf4159839a 0x14cc0c58112841f))) (q (q (w 0x30642e3411381d2 0x202c107418b83d2 0xabc397420f8b76 0x76c17842738646) (w 0xed60bc81bc85df 0x8e222ac17507f9 0x5c40a8459984ae 0x189e5eb868c8b3f)) (q (w 0x10c234ac5930d71 0x2e845c546a7896e 0x1cbe4f387850d5a 0x36a3acc31f16f9) (w 0x202e343852517ba 0x20de0bf81730721 0x1aa093c12707ed 0x3c5ab406b801e)))) (q (q (q (w 0x210e0078968907b 0xea01ec00f0079 0x3c040403b801e 0xb3600782cc8103) (w 0x1f201cc00f0071 0x3c431407d801e 0x212e0078bb0908f 0x1fa429c00f16c9)) (q (w 0x3c606407f801e 0x3e0078a2e90af 0x862260c4050981 0x26404a821d0d3a) (w 0x16c02e862a90b7 0x11b421748638ba6 0x21ae1578b44885f 0x22ac00a80130f7d))) (q (q (w 0x14346168a5e90df 0x8c01085c090ff 0x4c00a88008b83 0x58c3984969916e) (w 0x28742d485ab09d2 0x28be30e8a9492ff 0x300a54ac2c3183d 0x5fc0354a9d8a12)) (q (w 0x141c6214ab78972 0x14c429b86470a0a 0x2d2e4d58a2d12ea 0x153a5abc2cb1001) (w 0x1aa5b2c56b0b06 0xc521d7c3ad075e 0x24aa5bec31715f6 0x2e2e48a893117d6))))) (q (q (q (q (w 0x21da2f3c9610bcd 0x18242f448778cfe 0x174c1a486a09763 0x26404b8a7e9807) (w 0x1c642ea88ce94ff 0x2034221899b117e 0x233a38cc68f00a2 0x302423c4c0d83fa)) (q (w 0x35c2904c0988ee 0x19246178730985b 0x9c512861f0c3a 0x1f1c59b86ad150e) (w 0x203c50089e7139e 0x20ec3468807100a 0x30ee2c488730116 0x144461ec50f0f69))) (q (q (w 0x311627a85ae9887 0x64c5b88c6d96c2 0x15c4c587ab12ce 0x18740138a250c92) (w 0x94454381fd166e 0x22c41d85b90b7a 0x201c5058a0110e6 0x203c3e38805139e)) (q (w 0x230c62189db0d1a 0x31d60c986f69887 0x30ea621c5891885 0x1a22621cc430ad2) (w 0x2bc07f4c778586 0x230a63cc1330262 0x2dc3444c7b8a3e 0x280c4ef40b78172)))) (q (q (q (w 0x31f615780b98a06 0xabc1588aeb116d 0x1e143b0899295d7 0x1a9e20a86a698ff) (w 0x31ec640c4150861 0x1b64341805d0ba2 0x31ee46b8c0d0d3e 0x10d2641c14f0ac9)) (q (w 0x1b0463d4c85882a 0x37a63dc8d7181a 0x22ba06fc53f0a72 0x11840f0804110b6) (w 0x22ac22184f30b96 0x37c45f88c30a7a 0x31ec02d805912f2 0x1e643e589ab059e))) (q (q (w 0x320429240df8fa6 0x230c643c6830a72 0x31ec36c805d01be 0x175c23288ae81bf) (w 0x119663d85391572 0x216c0fc88630d89 0x1e43038adb115e 0x16c167897918f6)) (q (w 0x218e2c48ad28d8b 0xe8c2e58b030d69 0x216c37581e10aea 0x73420f88af001a) (w 0x27fc2dc8adb03aa 0x22fc2218615145e 0x25e43da809d08ca 0x22c02d883b0b66)))))))) (q (q (q (q (q (q (q (w 0x37c1678c7b10e6 0x232c0298b0c88cb 0x37e63d80df08ca 0x1ed2232ca7918f5) (w 0x149431480d10b66 0x22cc2328c811186 0x1b64341805d01be 0x18b452940df98f6)) (q (w 0x119604d80990cee 0x1f2c4638a2d0021 0x1a0c2f986c50aca 0x2c429c88bf0886) (w 0x16cc3da80d1021a 0x1b6463d8c870c52 0x1e403b88c300ba 0x26b445b46c580f6))) (q (q (w 0x174c4578b7d03a6 0x43436284650d3a 0x16cc3da80d1015e 0x22fc06086290886) (w 0x233c4618539190e 0x1dc03d805d01be 0x31ec36c868500f2 0x1834533879e81bf)) (q (w 0x18a630a8a6888cb 0x13d2362c7a909e9 0x310c46947098e12 0x14c3068a9e935b) (w 0x294e06f88d31196 0x299e29280b10ac1 0x29cc2b888c3118e 0x7842e58405130a)))) (q (q (q (w 0x107425088af0432 0x16e456d81d5039a 0x20ec03d86ad153e 0x254045807900ee) (w 0x259434188730132 0x282c2d987b5013a 0x20344cd880713ce 0x15c606f88d30d1a)) (q (w 0x17540f08a2b117d 0x26404a82230432 0xacc11786f094f3 0x1bac539800d0e82) (w 0x1bc6439808b1076 0x279c1d1875f05c1 0x79400642e1941e 0x22c37588730de2))) (q (q (w 0x2bc18b41e59076 0x230c0f58525116e 0xb840f284050b96 0x74c2de818b083a) (w 0x22bc0fb832d10ce 0x187430f88cf14f2 0x4344bc85710c2a 0x1e403b805b00f6)) (q (w 0x2742f186850d06 0x282c40885b30f6a 0x266c4f78807141e 0x37c469868d101a) (w 0x1bc606888c28ae3 0x16f420e85251185 0x15c437882f5038e 0x16cc3da86850d06))))) (q (q (q (q (w 0x234c34688071416 0x1854546457181be 0x32042dc846d0c0e 0x1bc44618525083a) (w 0x1a0c04d809900ba 0x201c50585b30f6a 0x294c3468805139e 0x19da378c0df11a6)) (q (w 0x74c46788af14ea 0x16f423686070c2a 0x17420e8c810b72 0x282c04d8099012a) (w 0x1a34406899b100e 0x29ca04dc0df11a6 0x20ec22289851742 0x235a3afc8730116))) (q (q (w 0x140c3af85310b26 0x15bc356475f93ce 0x297c463875f0c3a 0x149406080b102b2) (w 0x1ed404e89650d06 0x20145168a0f0b66 0x279c2b8831d0c2e 0x37c469868d100e)) (q (w 0x16c52989790136 0x1e403b86f1021a 0x1874356409b80f6 0x26e04d88c28adf) (w 0x26c34185211185 0x2ca40e98ab28ae3 0x233c3da80d1021a 0x1ec2de85b90c2a)))) (q (q (q (w 0x10742b8807900ee 0x230c28f8c81082a 0x295402e86830136 0xe4a04dc0df11a6) (w 0x30ec46b4571829e 0x37c469809b0ad2 0x37e3d0868c8137 0x84618d82110629)) (q (w 0x20f2378c1b10b55 0x2a7a3afc2f5015e 0x124c2ae47a18c12 0x294e541868892cb) (w 0x130e26184cf0cb1 0x27f24cbc515132d 0x1aea4feca2d139e 0x1a2231dc63b0786))) (q (q (w 0x2d2c3c84a758a26 0x7dc18c4a798886 0x2a3636b87ae9507 0x2ace35e81930a65) (w 0x29b255cc6510bfd 0x22ca581c5030b26 0x2c3606082db01ae 0x8e2059c0b30d11)) (q (w 0x1e402d87b5029e 0x2ca64bc82228f6b 0xbc261dc82d0d75 0x16ec621c397038e) (w 0x2e4263dc60d14fa 0x124c3da4c878582 0x17962c685e49913 0x322e252849f0b61)))))) (q (q (q (q (q (w 0x3032646caf90d75 0x30325a0c8c31682 0x5c06d4c0d8d82 0x5c2888826991f) (w 0x2f7450880da904f 0x1002649c5271923 0xadc1a888bb074e 0x140c4358b451166)) (q (w 0x143c209855d118e 0x22dc4138c930862 0x1e402c805d138a 0x168436c8099012e) (w 0x110c2c4807b00ee 0x2d0445f88c3181a 0x1fa615787e8904f 0x7e43b3885b1575))) (q (q (w 0x231a42dc079116e 0x2bac2af8b450a06 0xd1402783ff02a2 0x10c4209897910b6) (w 0x17408680db0a4a 0x25c03c805b00b2 0x1ec2d086d90132 0x162445f84431156)) (q (w 0x157e29e807701f2 0x20ac4db8ac3161d 0xedc1d38a2507b2 0x1dc1a883ff0802) (w 0x216e04c809700f2 0x3e442d8c3d0abd 0x22fc221853d00ee 0x10c405985248abf)))) (q (q (q (w 0x209c2af80170a22 0x1b6404d805d181a 0x10c202ecb411186 0x2ce29385210a1e) (w 0x2a7a2afc05d1359 0x17453846d9838e 0x2d9464488c6904f 0x1e403b807b08f6)) (q (w 0x18b4566485b826a 0x25c41983f69167 0x26a43e649ad8132 0x204c4b782b714e6) (w 0x2d7c439808b1076 0xe3442d85fc94e3 0x22ec4b888b30586 0xce445788b714e2))) (q (q (w 0x26b418e83e5069a 0x273c4bd87c7182a 0x20144078b311336 0x232c4678827101a) (w 0x185430e861f072e 0x1ab43588a6b0c0e 0x216e3c189e70136 0x143404d849314a5)) (q (w 0x1ec42d856b118e 0x233e461807700f2 0x1ed400b8c7702a1 0x16446786050aca) (w 0x231c28685690136 0x1e403d885b0ad6 0x29fa02cc8c300ee 0x22bc1db88bb069a))))) (q (q (q (q (w 0x18b445986bb12de 0x20144cd89cf00b2 0x174469868d101a 0x16e402989da80b3) (w 0x282c02e88d3153e 0x15ac463850d0ad2 0x1dc03c807b10b6 0x164465860d1186)) (q (w 0x14c58c88b680a7 0x216c2b588c70a1a 0x26c03c807700f6 0x1744698a511186) (w 0xf0c1e289d880a7 0x1c044c281e3060a 0x59c5b180c70dfe 0x74c157827305ba))) (q (q (w 0xd641a188af116e 0x434439808b1076 0x1ec03c807700a6 0x1f1c4bd8807141e) (w 0x22fc02a8101101e 0x209c4028a2d0a76 0x157c2c4805d11a6 0xfdc585812880b3)) (q (w 0x9cc16e83970182 0xabc04c8097012a 0x4a41cb8b0c8137 0xc241db80e107ee) (w 0x22bc10c81e1060a 0xabc04d81c703a6 0x234c04c8097012a 0x1dc029810d00ba)))) (q (q (q (w 0x201c507807b00f2 0x164413880512f6 0x8640f087188137 0x234c04c80950446) (w 0x16c4bc41e380ba 0xb641e586da860b 0x22bc04f81d31176 0x26404b830503c6)) (q (w 0x1e403b8053021a 0x209c4038a0f00f6 0x3413e8c7483c7 0x289435c89fd0a66) (w 0x20ec33f82b50566 0x28b44e788730116 0x78c45b43058b12 0x15418280590136))) (q (q (w 0x1624516853b117e 0x43441388050abe 0x1ec03c807700a6 0x22bc4bc8a8080b3) (w 0x22fc02c831d065a 0x25402d855f0a76 0x43402e88d30132 0x1ec03c807700a6)) (q (w 0x230c413880d1336 0xd041e583f680b3 0x259a02dc099012e 0x22dc5758c670c76) (w 0xe5c4c5805b07fa 0x1b8436186fd0ae6 0x22c41d86550c2a 0x273c4398099012e))))))) (q (q (q (q (q (q (w 0x185c5d0880512f6 0xcbc413880713ce 0x1e403b8053021a 0x25602e88d300f6) (w 0x25e1578c6718a9 0x15cc02d898b116e 0x20ec37e86ad072e 0x2e8419788730116)) (q (w 0x21cc045809680b7 0x9e42e34097865e 0x7ca04cc6490d76 0x115c06f85cb039a) (w 0x1af427a899f08b2 0x259c0d8858f0b5e 0x1eac39980970132 0x187402b86ef1316))) (q (q (w 0x22c41d809500b6 0x273c406899b10e6 0x1f1c503880512f6 0x185c5d081fb101e) (w 0xcbc413880713ce 0x14c08680591156 0x234c03d807900ee 0x2ef41e3405b80ba)) (q (w 0x15cc26686ef0efe 0x163439d8c150d72 0x185c02d807100e6 0x22c41d88bb1742) (w 0x28b44e7880713ce 0x209c40787c7100a 0x14c08680591156 0x16e03d807900ee)))) (q (q (q (w 0x9c1cc80990f99 0x22c41d805b16ba 0x1dc029810d10e6 0x201c4f3807b00f2) (w 0x20144e7880d1336 0x18340f2405b904e 0xb7412980c50186 0x204433f840905b2)) (q (w 0xcbc0c5809f141e 0x27bc4cd80591156 0x234c2de84a3101a 0x22bc56d81d300ba) (w 0x1dc029810d00b6 0x201c505807b00f2 0x163c2d7405d904e 0x191c60084f50362))) (q (q (w 0x1eac2028c730b8a 0x29cc02b82b5130a 0x185c0fe8bc10f0a 0x21cc045883b1742) (w 0x1f1c406899b13ce 0x128c02c88ab101e 0x22bc56d81d30b7a 0x1dc029810d00b6)) (q (w 0x201c505807b00f2 0x1eba029c05d104e 0x1d2c14b40598f0a 0x176157830880b7) (w 0x235a039c4470b0d 0x18543ac405380a6 0x14ec06b87d680ef 0x2abc509407986a6))))) (q (q (q (q (w 0x14ec290407b8d1a 0x2560708a128117 0x1f8204bc6c10d51 0x21dc556409b98c2) (w 0x62e1cd86ae813f 0x78e06b835305e9 0x2df20f2c39b110d 0x2892182c2c10ebe)) (q (w 0x16a21ccc5371362 0x2f22202c5830ad6 0x14c50c4459877a 0x157e06680be8947) (w 0x11e2012c0b50049 0x2f122c3c47509aa 0xd04626463b880e 0x1b6e2718bae8d53))) (q (q (w 0x2c6a37fc41510e9 0xcc5fa4701811e 0x1cce01a8c108e33 0x1cee029816f00d5) (w 0x1a307c60f1855 0x7ec0004007859e 0x1d7e02988568eb3 0x11411047b5851a)) (q (w 0x209e02282229023 0x15f241dc1f50625 0x159c2ae8173096a 0x129c15548578fea) (w 0x12c42be44a789a6 0x14c009800e90b7 0x21ce05a8150801f 0x1ab243ac1d311e5)))) (q (q (q (w 0x12ac24a48879862 0x241415b8902892b 0x22be31e8b469157 0x1d0411548b38886) (w 0x11ec4d1422b94e6 0x22ee5798a6a916f 0x4f245fc10714d5 0x7d452e48c38156)) (q (w 0x232e0d58314918f 0xc32467c1fd121d 0x25ba469c3bd056e 0xd7c3eb48d79052) (w 0x276623685de935b 0x13be277842308b5 0x75e0f581ef03ad 0x20424edc3291205))) (q (q (w 0x18f448648118baa 0x294e0a383929433 0x3e2439c1a110e5 0xb2c3e44a5d802e) (w 0xd6c360806294e3 0x266c4168b6a80c7 0x1804143823894ff 0x4c00a87b89503)) (q (w 0xa2411c4aaf80a6 0x159255dc6030bfa 0x6ac3734aeb8aee 0x2c2e0b988728dcf) (w 0x2c3602980150f79 0x2c3e069834f114d 0x2c66133826505f1 0x14921d7c053075d)))))) (q (q (q (q (q (w 0x2c6e34184b70972 0x2cc602980150ffd 0xe25a0c26312f1 0x1aa5b1c50f0a22) (w 0x2d9602985790aee 0x1aa5b5c2530749 0x14c024406b80a6 0x11e02980468093)) (q (w 0x52421c0531085 0x14c009401580a6 0x212e029884a8027 0x2c32029c053156d) (w 0x17f430182890c9a 0x2adc2d987bc956f 0x19343278012956f 0x2f163ba8b66975f))) (q (q (w 0x2fd61d583a900d5 0x2b4e31e8ad30879 0x175c29c83490d49 0x51c245806a981b) (w 0x143452f8c118aba 0x304660885609857 0x30f61d983b100d5 0x19be337866504d1)) (q (w 0x31a21a1c343009d 0x8e43004c4d8c8a 0x31a616287fc98ab 0x31d619880410b21) (w 0x76a644c9e70ec5 0x324e41e80dd00ca 0xce41e8800f062d 0x32561e984a30582)))) (q (q (q (w 0x325e00980150ff9 0x32660d584e3051e 0xff264dc2830cf1 0xe3a5d9c2a71766) (w 0x124c2fe4c9d8796 0x148c0be80da993f 0x4f638b813c81b7 0xe5437382590475)) (q (w 0x11ca0bec1a5058e 0x76417c4ca18fea 0x1934327800e9947 0x21fc3fb8564994b) (w 0x1d8404f4ca78a1a 0x185454f409f8f5e 0x7a432085c69953 0x16ac0ca81169957))) (q (q (w 0xeec4b341958362 0x144c4b243b98772 0x68405a80fe8777 0x294e1d78a5292cb) (w 0x32b6035848b1095 0x250a657c2af081d 0x15fc4a389411102 0x32c61b285b89103)) (q (w 0x24e2659c9470d7a 0x2b4c4a84cb58886 0x16244ac4cb792b2 0x244c03b89229973) (w 0x32ee46a88a51202 0x25644a88cb5115d 0x2f4c5ac48af970a 0x2d6649e89551746))))) (q (q (q (q (w 0x22bc5ac8cb115a9 0x7ac5694bd3970a 0x2e7c6248912996b 0x254a65ec95b1202) (w 0x28043468cbf8f3e 0x330635e882b167a 0x256a661c1d301bd 0x27cc61d4cc581be)) (q (w 0x30ee59e85bc93e7 0x1af2663c68d1289 0x18f44a94cc98ada 0x1a344d08ba29997) (w 0xd943cf4ccd92b6 0x3122667c9530de6 0xd3c60f4cd18c1a 0xf941f1867899a7))) (q (q (w 0x24340e988fa87c7 0x1af266ac5bd0f3e 0x30ee61d8cd79056 0x32ca660ccc11999) (w 0xce41784cb3970a 0x250266dcc3d19b3 0x2afc4834cdd95a6 0xac44f04cdf921a)) (q (w 0x33865058cd493c3 0x282c671cb850b71 0x339e236852099cb 0x30ea674c1c701bd) (w 0x4482893110ea 0x28ae515893c9877 0x337a675c4dd0cf1 0x337e489890f14fe)))) (q (q (q (w 0x24b2676c16f02a1 0x4677c93103fa 0x23cc668892a99e3 0x68c2b14cf3800e) (w 0x1a3c4ad4cf58356 0x1f444e7880d0d7a 0x333c4ad4cf78f96 0x256c2078922999f)) (q (w 0x256c489832d1202 0xa1c2ff4cf99202 0x2f3c4974cfb851e 0x26ac4c34cfd8002) (w 0x248c5d181eb0f96 0x33fe480895512b2 0x338e4158b3d19c5 0x297a680cce70861))) (q (q (w 0x2762681c1ab0346 0xd4e54a8c2d06a6 0x174433c84af0861 0x10dc00b888293b3) (w 0x7f44ab4a958866 0x341e5c286ae9a0b 0x3426289851500fd 0x25143468ce5100d)) (q (w 0x342e0588cec99cb 0x20c686c0870b41 0x1fd4684855d1a1f 0x25543c689589a23) (w 0x33323c6c95b14aa 0x249a52ac57f1992 0xce441f4cc98002 0x4c44184349a27))))))))) (q (q (q (q (q (q (q (q (w 0x4c4014883802a 0x14540404d15802a 0x14544294d178a26 0x1fd42b285630a26) (w 0x33c4160883e9a33 0x29541a285d10bae 0x342c4418d170aba 0x10741ec8d19152a)) (q (w 0x34443fa8cf5076e 0x28043478cbe952b 0x33dc5d186bd1056 0x261e0f58986997f) (w 0x1fec34689a10f3d 0x144c688c7ff19ef 0x1fd420e89970aba 0x34661db841d14aa))) (q (q (w 0x159468dc3870d11 0x17442198513082a 0x346654a8d190fea 0x144c68ecc350ff9) (w 0x347e3fa89970aba 0x32ca690c0130031 0x107468c8d1f0afe 0x9a254aca95076e)) (q (w 0x104c6804d1983ba 0x342c286855d0952 0x13f2680cca70346 0x241268fc46b095e) (w 0x24ac49788f319a2 0x1fdc2ae4cd18002 0x348e54a850d010e 0x34962908d0b194d)))) (q (q (q (w 0x3304693c6c11389 0x229c61d4d298afe 0x1b0433c82a707ba 0x135c1f18cc10ba6) (w 0x34a428d85a109c6 0xedc20e8d010afe 0x348a453ca951a06 0x229c1ec80870b42)) (q (w 0x244a453ca951a06 0x22ca61dc9230646 0x254c49d88b38c1a 0x34a6286855c9a03) (w 0x34ae6668ce31449 0x175c16480af16f9 0x1fdc20986390102 0x34a62868d290a42))) (q (q (w 0x22bc5ac8cb11449 0xd14694846d170a 0x34a61db841d1a56 0x349243ac8751209) (w 0xbd2692cd030a1a 0x11b45e94d2d8582 0x34962bf841d1a4a 0x2d644ac4d299a52)) (q (w 0xf646928d2296b3 0x2a5468188a71a52 0x1fdc2098080914f 0x330620e8cc09a47) (w 0x15fc6604d25876e 0x214c20a86889983 0xe1c691855d1a53 0x14344538ca7029e))))) (q (q (q (q (w 0x2b1454c48a7952a 0x34be221847c952b 0x158a698cc3d05ed 0xce42548d2d1a16) (w 0x1d6447f4d3399b6 0xadc67c4d35925e 0x23ca67cc9311246 0x2e344a14b8b9716)) (q (w 0x34bc4734b8d9282 0x2b7a697c93711f6 0x34de61e8adf858a 0x136c641c5151905) (w 0x348c2ae4d398026 0x29343fe4d3b932e 0x2b143794d3d8ffe 0x1fec00c87bd130e))) (q (q (w 0x2a024c3c8010ffa 0x2aea69fc28f178e 0x10d43418d4180d2 0x1fd444180150aca) (w 0x2a060348a809107 0x157436d84e3190a 0x33d469f88831a2e 0x34144ad4d438fea)) (q (w 0x342c2d08a5e9a0b 0x34fc2f3846d0a42 0x340c2868087051e 0x339a6a2c8a71a86) (w 0x15742b086391a16 0x2a042184d478a1a 0x2ff403545e78bce 0x1ef40e9810d01b2)))) (q (q (q (w 0x16e430a80190baa 0x37c34688071416 0x2aea540c0150026 0x54403380651902) (w 0x2cc26a4c6390aca 0x10a44294d4b949a 0x350c681850d1a92 0x339c2f34d49914e)) (q (w 0x4c43f84e31a16 0x14346a38d49002e 0x35144538d431a06 0x1f428a85608bcf) (w 0xe243014d438346 0x35162ae85630d06 0x3526147896100fd 0x180434183890ac9))) (q (q (w 0x17443284d4d8bfa 0x10cc0408d3d1a9f 0x353427180150afe 0x33d46418d451a92) (w 0x179c45383b70fea 0x71c337801899eb 0x35165f085bd0c2a 0x18b46a78a211661)) (q (w 0x1ff403f8081076e 0xd4c0ff87be9443 0x19bc3e881dd101a 0x2cc43de8a811a8a) (w 0x7f400c85d10baa 0x1ff451085ff0a42 0xdf431c846d08d6 0x1fc0408069046a)))))) (q (q (q (q (q (w 0x265c6158a5f0aba 0x179c453841d0776 0xd4e67a8d030a1a 0x179a510ccbb12b1) (w 0x225c4154a81879a 0x543f586bf1a8b 0x353431684e31932 0x34e42bf83b70c72)) (q (w 0x15fc6a54c999a06 0x30d26a4c7fd0102 0x10a43fe8d490ba2 0x34e445383b71932) (w 0x340c2f383531502 0xebc17b435399ea 0x5cc0d181508bcf 0x29a65c28a68914f))) (q (q (w 0x5c45385130acd 0xd4c540c7f509fe 0x29542e88a689933 0x15a41db841d1932) (w 0x29561a984b5086e 0x32663e8880d198d 0x159a67ac62912ad 0x340e04281a30fee)) (q (w 0x4c6a4c8a70acd 0x1b5a6a5cd030fee 0x1b5e67a8a51170a 0x33da6a8c2c90101) (w 0x19ba67bc0150026 0x2ff466783e119d2 0xa1c14783b70dae 0x33c442f807e99d3)))) (q (q (q (w 0x284467843e587ca 0x33a42e885d707ca 0x2d942b4841d0862 0x21c68f84b50a2e) (w 0x2ff21f2c35314aa 0x5c6a44a118d82 0x21c3fb83e519d3 0xf961a98a550a1a)) (q (w 0x143431c8ce90861 0xd4c25a8a5519d3 0x355619c82f29aa7 0x12d461e8d4b1aa2) (w 0x352c68183d89a97 0xf9428e85d519a2 0x354c21483530a1a 0xedc20e8d2b14aa))) (q (q (w 0x4232892a87cb 0xbcc160898688cb 0x11941a88c3d10be 0x354c21485d10bae) (w 0x15a41db841d07ca 0xd4c52a851d096a 0x261e1478c9a87cb 0x326e1f2857f1a49)) (q (w 0x2f4a692cc3d05e5 0xbcc2324d4b883a 0x352c21485d71aa2 0x28441a289c507c2) (w 0x21c26b84e307b2 0x15fc0d58c9b0b42 0x147428b8b6507ca 0xd4c2b4841d14aa))))) (q (q (q (q (w 0x12d4674843687cb 0x295605f807c88cb 0x2fa44dc89b00f9 0x1fc07e86850ab2) (w 0x6264dccfb1a7e 0x4c674c7ff0dc2 0xb2405f4d4b9032 0x354e0d381a300fa)) (q (w 0x2abc1f08b430001 0x354c1e88bfd07c6 0xb046894b439032 0xf4c55780011aaf) (w 0x2d0e5a1864f0c9a 0x37a64dcc9b07b1 0x3566000892f10ea 0x4cc64d807d10be))) (q (q (w 0x14345fe83e307ce 0x285467e4bfd96ca 0x159c2fb889b19f2 0x2ff432783d90346) (w 0xedc2e885d51686 0x33d22fbcb650a1a 0x8640e38cc5149e 0x15642ed80bf061e)) (q (w 0x33ec69f807f0d0a 0x20646a584a30506 0x33d2141c569076e 0x7844fa889b8d1a) (w 0x202420082630432 0xa8c1a08873025e 0x4c24885db0ace 0xa0c316828f19d2)))) (q (q (q (w 0x33c2141c6c30ad2 0xc5a40cc819192a 0xd1457d856710e6 0xa3c6a784911aa2) (w 0x354c14185d71032 0x28944da89588507 0x20144e7880713ce 0xc5e2b483b71136)) (q (w 0xd745ee83e718f1 0x33c21f3c50d1936 0x68c03e80bf058a 0xc5c2eb83e7034e) (w 0x2d9421485f70506 0x2a0428685790a3a 0x1194236846f08d6 0xd4c25a8109083a))) (q (q (w 0x1b6c00a410987ca 0x68e25a84ff190a 0xf646a88d131ab1 0x6ac2e885d50b42) (w 0x34dc10c8cf08507 0x166412a830f0622 0x138c6a88601017e 0xa0c2d083d910a6)) (q (w 0x12d420e843108de 0x2d9428e85570aa6 0x155469f81ab0346 0x68e1f283530212) (w 0x2584141c4e30029 0x6ac2aa8d3f0346 0x4261a983e50212 0x336a0d1c33d1a59))))))) (q (q (q (q (q (q (w 0x1bcc4a3430f8582 0x449843179282 0x5c2498d4887b3 0x145c21743e58a26) (w 0x17f4271865087cf 0x1624637442f8aaa 0xdec134446583d6 0x1244328437b870a)) (q (w 0x33ec11a85ff0c06 0x154e27f835288d7 0x201a2f3c2c30bcd 0x1a1452a45f799c2) (w 0x333c2fb8bce9033 0x226e11a8d188bef 0x37c3ff45f78bee 0x95c1c9814f13eb))) (q (q (w 0x17dc16185e7038e 0x10741e583a9054e 0x147408484b5076e 0x17de1a9855316ca) (w 0x176a50ac1ab1a05 0x175421845f78bee 0x29565838958949f 0x10044b2812f0769)) (q (w 0x9a434282130726 0xa8c695823508d6 0x11bc1e783cb0752 0x4241db841d0862) (w 0x1b0c5b2851d07ce 0x154c25a85f7149e 0x139400a421386a6 0x19bc13489870cc6)))) (q (q (q (w 0x100611a860287cf 0xedc6608d1b0acd 0x105420985130212 0x159c0d582828aa7) (w 0x180c67d89610712 0xa0e20a84130a26 0x84e08482130aa6 0xdf4134867107cd)) (q (w 0xf9e28985670712 0x7722a9c5d10861 0x107453445f78586 0x12d410985530ad2) (w 0x2824040466f86a6 0x18041478d4f09c6 0x288457c8a248ce3 0x325c0098c34930f))) (q (q (w 0x261c1eb83d51413 0x15641c98397075e 0x11ac34286710922 0x14345b285d7046a) (w 0x15a41db84350862 0x84c2a9810906c2 0x11ae3378353096a 0x10dc2e8856914d1)) (q (w 0x84c1a984b5083a 0x19be084846b0506 0x5c1bd8d2907cd 0x28542098411054e) (w 0x42423585130506 0xdee1a9866f16ca 0x7741f3c35105e5 0x174c1d4837b0bee))))) (q (q (q (q (w 0xd4c3378b650a3a 0x107453481090426 0x11ac14183530ad2 0x18f44a841098212) (w 0x1f467b42138c66 0x354416487ff00fe 0xd4e34689528507 0x15746a380850fed)) (q (w 0x24841de8cce86f7 0x12d42ae446b925e 0x16e2337c6390862 0x1e7c49546719772) (w 0x25f42958784930f 0x2e2c33882b716f6 0x282c4cd89cf12f6 0x1a34403880d100a))) (q (q (w 0x1474179452b9776 0x334461e833906f6 0x215c216841d0506 0x258c53542838cde) (w 0x11aa50ac9551746 0x217c613452b8a56 0x14ac1a78a818266 0x15a428e8a1519a2)) (q (w 0x107442b828306f6 0x1754337846f08da 0xef44c342838cde 0x2bee50589878ce2) (w 0x1a345dd8807197e 0xef41928cbe9687 0x24bc47f892111d6 0x2f925a1cccd1686)))) (q (q (q (w 0x22644958027166e 0x16e401082510f3e 0x273c23186bd01be 0x20145008a0b1492) (w 0x34043468807101a 0x273c4c386bc97fb 0x261e40388051416 0x1a3a613c46b0d1a)) (q (w 0x125c5fe4c359776 0x15fc20e8431199a 0xc6419c8cd098df 0x6942d0808703ee) (w 0x1fd42b2806710e6 0x333264dc4ff086a 0xce450c4ccf883a 0x1a3c40289cf0d72))) (q (q (w 0x217c4294cdb863a 0x33cc66d4ce199a2 0x24bc19c800099b7 0x333c6708cdb99b6) (w 0x4ba64dc57f1936 0x21cc34780b1063a 0x15942358987170e 0x10d43fa8ccd00ce)) (q (w 0x10742bf8b4309fe 0x217c01c812e999f 0x33f434780d7063a 0x333c666846b130e) (w 0x11bc2ea8c9b1686 0x42420e8c6f08da 0x201a141c2830afe 0x11ae65f868f15f6)))))) (q (q (q (q (q (w 0x24843068cb116f5 0x172a4c3c92f12a6 0x26ac4bd8afb90ee 0x1f2c0f583271062) (w 0x2e7c4808923056e 0x20c6498895b1746 0x1594637c0bb170d 0x32c60d28d0a9937)) (q (w 0x4c265fc3bd1231 0x33444de852b069e 0x544439819b199a 0x78466e452b8ac6) (w 0x21ce2bf8cdb0626 0x3332667c0390629 0x309c418487390e6 0x19c295857f10e6))) (q (q (w 0x20c62c48ad28a57 0x11b423785d50a55 0x13fc21a84330fea 0xa0c343850d0a2a) (w 0x22aa141c109083a 0x2c403e452b957a 0x1592439c5611a8e 0x2832455c55d1962)) (q (w 0x52c03e4abd8b12 0x18046868238984f 0x1fd4034855d19a3 0xef42074cdb886a) (w 0x22ac24885a0881f 0x11b466d8d470a42 0x25a266dc2830bbe 0x283418e83270632)))) (q (q (q (w 0x1ffc4418d470afe 0x1ed46528c970f7a 0x18b43278baf0c9a 0x220e141810919b6) (w 0x24842de836516f5 0xd9666280df125e 0x3342652c39b06ed 0x19bc2b28b87175e)) (q (w 0x175403380690952 0x220e1418883149e 0x14846ac80d100f9 0x122c52787f5083a) (w 0x220c072863908da 0x166469848838506 0x2ebe5e3860115de 0xab418e840f1001))) (q (q (w 0xbe418787ff0f7a 0x4c64b8aaf1a62 0x8ce61e823304ae 0x334c07e80bf13e9) (w 0x9a434281c71a26 0x12442ac82330bfe 0x2d9428e841d175e 0x8ce25a8c3d09fe)) (q (w 0xff41fc834f0769 0xa0c08482330cc2 0x13fc5b282a7149e 0x3312119c4b5187a) (w 0x344c0e383650b12 0x356403e82c51a6e 0x14745278d590466 0x107444184b509fe))))) (q (q (q (q (w 0x10d43fa8d408467 0x8cc1b2c6830a1a 0xa0e2ed82338506 0xdec6538cb10a41) (w 0xed623685d886f7 0x1572207c5690dad 0x10d43fa80671936 0x220e0fe891e8cc3)) (q (w 0xdea5d7c1d905e1 0x10742078661076a 0x143467243b58466 0xed6119841d076a) (w 0x243a207c8730a41 0x1986370892d160a 0x1982439c1d91a61 0x1986346880713ce))) (q (q (w 0xb146744bc79a0a 0x14745b28bc710e6 0x10b4236840f0ad2 0x8cc14185d910ae) (w 0x21ce5838018881f 0x2c1e34688071416 0x2f82439c01310e5 0x15a43304bc78c2a)) (q (w 0x180404382388cc3 0x3945b68cd097c3 0x13fc21a87f500d2 0x273c35c8a549937) (w 0x331640388051416 0x24b2668c1bb0fad 0x336e319891f16f6 0x331450589cf14aa)))) (q (q (q (w 0x1982662c807100a 0x1986682852105ee 0x964330851d1155 0x180434285990472) (w 0x168404384910bfa 0x11b42078c9b16da 0x198611983b50bb2 0x8e406788190bfd)) (q (w 0xff240cc08300d6 0x1b0c2ff825904aa 0x1a341088cc499bb 0x214c40c8cdd0d0a) (w 0x6a40cf81a50ca2 0x10b433080850106 0x103c2bf8d051936 0x42420e82830bb2))) (q (q (w 0x23720d2c3b50466 0x180a108c323065e 0xbd2119c5fd0512 0xd940d24283869a) (w 0x2bc01c41a5876a 0xd9615b89208513 0xfe41fe83591011 0x4ae0dd812a876b)) (q (w 0x24ca207c17b08a9 0x29b448b445594da 0x5c60b886128cc3 0xddc1ba82750459) (w 0x184e0c7813e84eb 0xcee160833b05e1 0x38a40cc491187d 0x9a261fc0390076)))))))) (q (q (q (q (q (q (w 0x1244625429b8536 0x17c10a83fc9897 0x18c6318892c842b 0x158a662ccdb0d71) (w 0x16244ad4cdb8342 0x336e0d48cda99bb 0xe2670c68d1a69 0x1c48640b5816a)) (q (w 0x1c4874ce59256 0x18c44954ce9925a 0xd3417846319736 0x182c32d4b9b987a) (w 0x1ae431e894099e7 0x331c67ac805139e 0x33f638c85ca99f3 0x2cba617cc2f12fd))) (q (q (w 0x2cbe343856501ca 0x340e160833f107d 0xfc463c8cdb0261 0x2bf2098c351147e) (w 0x2e8a51fc2331896 0x205c59e89cf15aa 0x17f465b8d07103a 0xbc42bf8b6d072e)) (q (w 0x336c0f081db1a66 0x10744f882c11722 0x20f256ac3510fea 0x180c28a85990262) (w 0x4c61a88a3f0466 0x273c338896f1715 0x207440b8b3d1586 0x4c45c282130d5e)))) (q (q (q (w 0x251c59782ef072e 0x19c3fa8ad506a2 0x31ba098c41d00d2 0x1a0c2ae85651936) (w 0x1fd427f81090262 0x11bc236843500ce 0x69421985d70ba2 0x10cc2e885d719e2)) (q (w 0x217c68e4131834a 0x4c40d285d706a2 0x10ce0d285d719e2 0x19c628688ab0a41) (w 0x2e1c2d08be10175 0x15742b280e516da 0x16245e9483d8a1a 0x12d441e4a3f96b2))) (q (q (w 0x18e4218806700d2 0x3152219c1310866 0x2ec043883d8c9a 0x15940728b870b42) (w 0x19c03484b50aba 0x10cc2e885530c72 0x2ee0d281310a1a 0x4c62fe82330ca1)) (q (w 0x1cc20d2c33f199d 0x2c1c3ff44338132 0x1e7a57ec41d15ab 0x279c68346b38d66) (w 0x1fd46418802960f 0x344227fc4ff0176 0xebc035838d046a 0xe9c3b947f58586))))) (q (q (q (q (w 0x202421685df15fa 0x3443fa84a915d6 0x424616852101b2 0x2ec27f850d083a) (w 0x2bf650687fc8feb 0x27d2141c2830bbd 0xa0e1618283038e 0x27d616183a719a5)) (q (w 0x146c31c8c830505 0x13fc20e87f508da 0x8d42da42838176 0xebc035838d0d12) (w 0x1fd606c82c3085a 0x2a2400c85d3156d 0x1ecc505899b178e 0x20042218bbd0f5e))) (q (q (w 0x6943f587bf0b6a 0x34461682c30d12 0x15fc28680e50a42 0x23ec53c8d2e834b) (w 0x226449b886111ce 0x69433747bf9192 0xa0c08487f50c72 0x13fc28685210176)) (q (w 0x19bc6418852834b 0x2ec0d2846d0c72 0x179a0d2c4ff0a1a 0x14745b283af16f2) (w 0xb0c27f81a5096a 0x17aa0d2c0bb0212 0x145440142838dd2 0x330c3de44ff8a1a)))) (q (q (q (w 0x28322f3c7ff0f92 0xc6440047f5865a 0xe401d831d0646 0x29e45f987fc94f3) (w 0x320c3ff87c90ff6 0x42469d857f180a 0x2de627f80bb034a 0x25525e3c2130d71)) (q (w 0x2a44c24bd38d66 0x2d8402a8a6d0e86 0x187c44c8861126e 0x28b435784630c1a) (w 0x201450089e71492 0x2f863468807101a 0x8444c8c2f126d 0x1e7c13e861f0d56))) (q (q (w 0x118c35c85b901be 0x282c52489cf0f8e 0x201c4068805101e 0x198c13444638d1a) (w 0xea41c68a230bee 0x304411a81090bb6 0x2fce5bc80bb09fe 0x21ce53c89c910e5)) (q (w 0xe3453887ff00fe 0x8d45f98a4f0752 0x30442548491029a 0x10744cb855d0ac2) (w 0x13fc05d81a50212 0x6a405f49c996f2 0x15941c1860297e7 0x2f3452285fe985f)))))) (q (q (q (q (q (w 0xb1c1bf87ff0ffa 0x18b43fa4a458596 0x2adc3ff87c90ffa 0x1fd664180e50bfa) (w 0xb2c1bf807f1571 0x29e43198a0c9573 0x1ffc3e480190ffa 0x31bc5f98d3898df)) (q (w 0x8d411b806b02f6 0x312c2bf8ab9072a 0x214a5f9cc2f0ab6 0x156c1c78c6f8596) (w 0x694084857f0fea 0x27245bc84ff0176 0x1ffc66187c88feb 0x1b9c2fd814f156e))) (q (q (w 0x1fd4342838d071e 0x2ec0d28109083a 0x325a373c9c916f2 0x25b23faccad14ae) (w 0x154028845b09d2 0xc6c400844316c2 0x273c51687f50d0a 0x1a3c40688051492)) (q (w 0x1fc3f5808114f2 0xec01c81df0f02 0x320c07287ff0f92 0x175403380690952) (w 0x42420e86e7149e 0x2de427f80bb034a 0x1aa274c9c90afe 0x29141ca82350756)))) (q (q (q (w 0x12a4617855b0afe 0x156c59946e7985e 0x9cc4004a458d0a 0xe43de831b03a6) (w 0x320c3ff87c90076 0xe5c3738685148a 0x2de44e484ff034a 0x9ce27481090176)) (q (w 0x29e4300862d15f9 0x15943ff87c90706 0x9cc52784a91906 0x15fc27f81a509d2) (w 0x42405d8b791392 0xe3c1658ad484e7 0x2ec4e4841d0ab6 0x2b52274c2730212))) (q (q (w 0x2ec20e84e91906 0x12a45f944e984e6 0x20443946e7985e 0x3943ff87c900fe) (w 0x13a43738a451906 0x42420e89c904e6 0x2de427f80bb034a 0x80c14889d884e7)) (q (w 0x20040f5831f0d82 0x1ae4342862d0636 0x19c08487fd0fea 0x15fc072855300d2) (w 0xe401d84ff0cde 0x1f2c4e7808100fe 0x74c2de87d50dbe 0x1ef420e81a50f92))))) (q (q (q (q (w 0x174431c8c830ba6 0x3472274c2730176 0x156e2ad838f0596 0x156c373cc831a39) (w 0x156e27481090176 0x8d45118d4f0c71 0x1574608807f0102 0x2ec084855b132e)) (q (w 0x1a222adc27309fe 0x13fc26d8a451572 0x2ec37381090176 0x3472274c4e90ab6) (w 0x265c2ae84a90aa6 0x9cc27f80bb09d2 0x2cfc65a88008953 0x16d43fd87fd0f7a))) (q (q (w 0x30142bf85d31906 0x13a460286e689d3 0x9cc27f80bb1a76 0x2c1c41442738952) (w 0x12a65e982130d72 0x25441098a7f144d 0x52274c955126e 0x144c0728c4b0466)) (q (w 0x156e5fa826889ff 0x135e26b84e30cf1 0x177c65e842919f1 0x73450c46e78afe) (w 0x273c5f086b90b7a 0x201c40284631416 0x33346808cc10d1a 0x17543fac57f083a)))) (q (q (q (w 0x2e6c2ef46e78dce 0x10a467a868c90e7 0x15fc035825710e6 0x22cc49948738586) (w 0x10ac25685de9167 0xb0c1c68873084e 0x1f2c3f185ea90e7 0x254c3cf860d0c7a)) (q (w 0xe34112841d10e6 0x10743738ccd0586 0x109c3fa46e78212 0x51c37383a717ea) (w 0x105427f85130aca 0xa6a373c2730826 0x1b0c1da42318462 0x21e42dc429b8546))) (q (q (w 0xa6a439c95312ae 0x1ac21485e10212 0x10ac5fa81470856 0x1594373841d1102) (w 0x104c20a84ff0a26 0x1824439429b84e6 0x23da373c95312ae 0x30d2439c90903a6)) (q (w 0x2594415812b1402 0x1d5c672412b8c62 0x261a3abcce119d2 0xc741a08ccd08d6) (w 0x11ae2ef82a907ee 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12080971835),(2,3394471156330082484260),(3,92367500042293),(6,14647012050793696116740),(7,113261375897751),(8,22951977030),(9,113261375897747),(10,113262785314974),(12,131954415648880),(13,22951977033),(14,4259921471595009711509078536024762669326188548),(18,10403119255),(19,25636626511),(20,1837510434241421378),(21,11363446580123690835993),(22,13020315655),(23,188180185188519328770460614660),(27,13020315785),(28,13020356754),(29,13020487826),(30,13356253330),(33,145140366901257),(35,11275534473),(36,13423018121),(37,13423149193),(39,102816686727318),(40,66525151559718),(41,130306960498860),(42,188022797180995),(43,15089778950057228369924),(44,23019012146),(45,1747423596542001192),(46,11437233557519181594646),(47,9150634503739337539744),(48,414363605069635620),(49,136905372663977),(53,13691617436),(57,188021790400537),(58,14942214005766452543494),(59,34154294474152943808544774),(60,7859218298442515480729),(61,8120918038),(62,13020422290),(63,13020553362),(64,13893124242),(68,12080996517),(69,8117526774615043678356),(74,22952468571),(75,1121528813937426585),(76,210030746918959),(77,13245014476742516326422),(79,125731753547593655125327897),(82,1270064574820999191),(89,8117540287063394943124),(90,13020389527),(91,15167840403),(92,69825095778354),(93,8707912661913830965434),(94,193138595433860469253046665220),(99,1243008891927830546),(100,1243022086335799314),(109,65289853518029061671288978),(110,954848893111279762),(111,8120729636),(113,855784545857093782),(114,990912328639266975),(120,103373414390132628451999768),(124,86871620378770),(125,100065759912082),(126,100066162573463),(127,100066162565266),(129,8117526774614708166811),(130,14056689230934203318292),(131,209463274078240),(132,1062977619862528191),(134,927840490963058740),(137,103373488123058029636821012),(147,65591236323615140064993429),(149,21925134041186645118370207070044301563665513914462),(150,65289853400927223680278678),(152,8855500134100428767434),(156,12765570287405265018909),(157,27505239355246035083657239),(158,14351828114618972332050),(172,1387139475112747028),(176,1657386792661655593),(178,1585329197550215197),(184,1153025970560802971),(190,70730388551099427000271007),(194,1932095923363119136),(197,208914457518133),(202,106395802717130598847291400),(204,98966449619093),(209,824258248618221716),(210,8707912661913830965429),(218,1297054836638056472),(222,88521290514584),(226,15384809760547429187619),(228,423388946467561504),(231,552187756521978178479307587730),(235,10773146265616138952741),(237,11544101029),(238,12080971941),(239,13020315653),(241,7859128224800700661913),(242,3984762463089160765460),(243,10920724722354997215240),(249,10846928735012546469922),(251,11678318759),(252,12215238823),(254,1040497),(255,206716306530329),(256,423388947876896821),(263,59152836500852785484785768382091804676),(264,819738703185780789),(265,131957099847791),(266,77380403089840006518612128),(277,1541606744826354489052078899593220),(280,8707709982336936681636),(281,1062978719843958959),(288,1342104578082299938),(289,1342130966160039973),(291,14020939660391073857581),(303,945885326617211867331729629209),(309,1080961229026328744),(313,8707912662465063198914),(314,6369414459848786694579663816376346),(315,66498779337643690846019736),(321,1878061525001658410),(324,13020356757),(331,1369121227842879528),(332,1369155862660497452),(333,614089594706093041497805463739),(341,131955422773452),(358,58639912851828222444593298),(363,140754200363191),(368,1878031834496139293),(373,9445579743086698168480),(375,6936804533563976679592),(386,64079857665652720261169304),(387,115463853326510728799469599),(391,112162468438180),(395,210022426116158),(413,846777347407683748),(417,102816619372694),(425,206724830937194),(434,1116992771199557683),(437,3252519),(440,136905372795061),(444,549711876443420933127109247128),(445,4746660793811798592015280780124346),(460,572008834420686870),(466,188185324230183448801647394820),(471,112162871140533),(474,9445588753034396377243),(476,118477608298068373619736582),(477,1058467972988494019),(484,34156249865056302080851974),(492,102266662355070),(497,8892402629995650343097),(498,71032583252144118314819770),(499,1121499673456427156),(501,1157529020365422758),(512,8707921672961711890605),(514,193522570059856),(518,279798931323641768027426439172),(519,1153025970023932053),(530,1459208065542299714),(535,594282554151327445842541633710),(536,112163609419970),(537,520010942184064508438453529965698366881796),(538,116561924366530),(539,116561924391109),(541,188021387845654),(542,196821105074214),(544,69825297244233),(549,13423403202),(550,13826064583),(551,13826056386),(554,1540347634215796818),(556,11437553315291949621286),(558,208914793062453),(561,579416389362556682070273810493),(562,4685801787735151026201),(565,337600155725604764112438294430228434108484),(574,12101392913613734617113),(577,2916357),(586,1053963822665654466),(593,113262516822174),(595,16107839691),(596,1080992559738159164),(598,14228611241),(601,130306155331784),(608,188022797148227),(609,1657386792527847503),(612,12175351037690066329669),(616,27984953380),(619,9445818463006825767088),(620,9445818463007429746864),(628,131957100445802),(631,1477242805352472646),(632,202317723713613),(634,12396716465226540220488),(638,114912791199944),(639,71335294344912241560207555),(661,102266796671027),(673,14631469139),(681,9187564044324349452482),(685,71334150471115093757477028),(687,64383048328715367900954771),(694,25704726740),(695,25502122061),(696,8080520683831013228691),(707,8560262141533687939208),(712,4464364289959383040008),(716,102266259726501),(718,1827034),(719,851282594758877330),(736,23891640325),(740,11437233557518980268057),(754,1585336893124976672),(755,9150458857854969462852),(763,102816351060133),(775,195720250826797),(776,63140905940658197167665842912078381060),(777,10404369016175146000402),(779,25501802541),(780,14316384831183379365892),(786,16108069098),(787,8120844338),(788,7584055364),(792,115461271264297046370148446),(796,13624737989),(797,178125917454405),(799,3383611),(811,196819963682851),(814,1927017100693637863179502787624964),(816,12618473766404674437174),(823,8191340772507579359426),(824,8117553799512148492474),(832,28723265586),(842,210015244632155),(851,130307363242181),(852,100617059377302),(857,7181205564),(866,14462751801482010001480),(867,1657386792527667248),(868,14499438098204019703812),(869,1657386792662171721),(870,14794631044877875544068),(871,9445579743636118282393),(872,14295916639),(873,1540276157235519513),(874,15089787958356128956422),(875,1117024664687444036),(876,11073953900),(877,1058470172212977850),(878,1121499673590669476),(879,3547433),(880,8121098332),(881,193140408490507962174721302534),(882,3252489),(883,74962256307174529263452228),(884,3416427),(885,14610163604140780027908),(886,14794640053176776130566),(887,14942204997467551956996),(888,1585318752055189529),(889,210015244607550),(890,119860995547231),(891,14610172612439680614406),(892,15532383713137105600547),(893,28454830130),(894,66527701729336),(895,8855509141298811019459),(896,23575750731575332442406918),(897,3252501),(899,508966137829752905),(900,2271830445472209030954462866440196),(901,3252503),(904,2941285),(905,1540281105843150873),(906,3219781),(907,3186971),(908,193138594917351635189179219972),(910,28253503538),(911,25501851693),(913,208914793062445),(914,3318049),(915,3514711),(916,3514715),(917,3383643),(919,8458032221534442851389150054187012),(920,1582216129875072045039775274549252),(921,21460130551753330342887428),(924,3449129),(925,112161730027669),(927,27716534310),(928,3186987),(929,126951526156315762056364036),(931,38387453335714659312222246),(935,60755311598650549368701076),(938,3449141),(939,614090803668639489094530883678),(940,12080078889),(942,3547445),(943,113261375971486),(945,25502253147),(947,3468303168071438483481),(948,3547447),(953,8892186430823445373088),(954,3416379),(955,520014602124716401344517034391482388234244),(956,196819964125263),(957,3187007),(958,208914793455707),(960,13020315665),(961,3416411),(962,27985068082),(964,11363865418738669363250),(965,3252549),(966,1117024664687722564),(970,3449161),(971,8670825501939333480621),(972,3514697),(974,3187019),(975,23891632196),(976,66528037658660),(978,8120631301),(982,25502253133),(984,231453506551830),(986,131405465313438),(987,119859787743322),(988,106665111339066),(990,106663903379496),(991,579416390875329325847397777476),(995,3514721),(996,106664708685876),(998,14351918195407746891782),(999,9445818460807802511536),(1000,3481957),(1003,65289410679062857581273236),(1005,65289410679062857581273238),(1006,8670825501939333480623),(1009,3383659),(1010,3481963),(1012,1396149973036736537),(1013,109964183093320),(1018,9150639025481712181428),(1019,128656686538949),(1020,27716632626),(1021,128655880765546),(1022,13020315774),(1023,136352462159992),(1024,106664842903606),(1025,14228668562),(1028,10805797016),(1029,5192913419173171022491895995793554),(1032,72845197051658138817970329),(1033,25501851677),(1034,1071985919098699949),(1036,8707921672963121438927),(1037,71032730817084561135534275),(1041,752757008528485587979675664392),(1042,11363464597822077575204),(1043,70125113957525223174865049),(1048,8523702310),(1049,25637150847),(1050,71032620136623418419798216),(1051,995399983804268701),(1053,7010591510958326538409),(1054,596758434229812626452198572204),(1055,828761849185239188),(1057,132507057873052),(1059,71939757254721205549359317),(1061,8892402629447102578844),(1063,8670825501388973662362),(1065,14966866066),(1067,999919528028291269),(1069,121510263660700),(1071,959367887847751827),(1073,24093122670),(1075,1387141124581662761),(1077,423383449647636533),(1079,927837191354384408),(1081,116560313516069),(1082,837768498012176421),(1083,11437355163505415086118),(1085,126043725959730191338496041),(1087,990912328840634522),(1089,131953610186806),(1091,59379802587186),(1093,508939197244416041),(1095,871611341558253907437834272800),(1097,1080993118420090992),(1098,1603343596931948585),(1099,28253732937),(1101,584378729871419893029369389224),(1103,8043753310768959422660),(1105,981884784526180375),(1107,995400533492850834),(1109,8117553796212875280533),(1111,1080992566852059204),(1113,954873080689025092),(1115,199025228628075),(1117,572017632996999260),(1119,58830181072928),(1121,10404224894390134603803),(1123,855784546461147305),(1125,8228076619823156813974),(1127,131953475969076),(1129,11437553315291882373142),(1131,1873567271356948535),(1198,7969952822025031950489),(1199,65288746528717261354745992),(1200,1071986469458452675),(1201,3121509),(1203,14462598659850004201478),(1204,927841590474686518),(1205,235232183842255729255432454150),(1206,23576488700422420093337604),(1207,1720444884026351671),(1208,104466155479194),(1209,116558433542167),(1210,27716862022),(1211,1896077572711030825),(1212,12081004709),(1213,3383607),(1214,11437553315291949621270),(1215,479133192919794270537443459272923871756292),(1216,71032730776550515221758147),(1217,1062978719374139562),(1218,14351864145614343290884),(1220,277321540198485968529253335044),(1221,14499483139698522718212),(1222,1121496924677242941),(1223,210015244501071),(1224,11437260579666835947561),(1225,11437260579666835947545),(1226,846779546229530778),(1227,999920078253678739),(1228,544759813722670512407171031194),(1229,3481959),(1230,7584055332),(1231,10330460438842279403528),(1232,3088741),(1233,199018987479114),(1234,1630365194897940522),(1235,2711877),(1236,11437481256048577101871),(1237,3383655),(1238,75263602169766953224446100),(1239,1387141124581662756),(1240,3137879),(1241,1477224113386323976),(1242,25502294108),(1243,1121496924677259414),(1244,102816686710948),(1245,196835533275215),(1246,104465887043734),(1247,196819963994185),(1248,25502113852),(1249,3088753),(1250,140754200232119),(1251,14056842373115293614154),(1253,3088743),(1254,8121073737),(1255,3383679),(1256,3137913),(1257,136901748498596),(1258,3984766966688788135977),(1259,1121515067961417897),(1261,6715425557287482589209),(1262,9187564043772244574344),(1263,210015244476478),(1264,1414164371814653978),(1265,136904768684201),(1266,27985141820),(1267,3416445),(1268,66526627987512),(1269,14631469149),(1270,8117540287063797637315),(1271,3481897),(1272,1121500773102297238),(1273,69826370846758),(1274,117110539198617),(1275,210015244394575),(1276,69827109044280),(1277,9445818437715440771232),(1278,227057674633295),(1279,23891681316),(1280,3449209),(1281,25703366706),(1282,1153058409979510985),(1283,3514649),(1284,1080977173287125150),(1285,3416421),(1286,572023680512278584),(1287,3416373),(1288,9187564047075276095661),(1289,22951976982),(1290,128651316920388),(1291,3088737),(1293,3137889),(1294,193520355352649),(1295,3137657),(1296,8855256909480088027194),(1297,71939794188723605458084010),(1298,25636626494),(1299,24025874505),(1300,193137688850243785514731831302),(1301,196826004176934),(1302,3383639),(1303,23891386441),(1304,196821105123398),(1305,3449175),(1306,210562785624134),(1307,69824491888702),(1308,180325209153544),(1309,27717001278),(1310,572007184616349749),(1311,131957100445764),(1312,15704367109),(1313,210015244214327),(1314,71032767728592055201939643),(1315,2695289),(1316,3481929),(1317,3448953),(1318,69827109306430),(1319,8892380094404589273257),(1320,3407993),(1321,66196215737755668879589533),(1322,195729176903748),(1324,84627500849882925092773908),(1325,100617260621977),(1326,107212988154007),(1327,999920078253891738),(1328,1153058407294771353),(1329,8120926268),(1330,8121057372),(1331,67103500542409781875867795),(1332,131957099561028),(1333,25502244956),(1334,188022797254729),(1335,8121057348),(1336,873801144128135220),(1337,14315015698961427202052),(1338,124259512377522),(1339,423383448909439001),(1340,7158192464800975888437),(1341,1153058409979224233),(1342,25502244924),(1343,24093122673),(1344,4381527892462799515929387417632904),(1345,7010591510958058045590),(1346,11474127033020337799176),(1347,25636626542),(1348,196817279442985),(1349,210015244656747),(1350,23019225180),(1351,28253716516),(1352,14351940706808008589316),(1353,180324806451208),(1354,210565000421446),(1355,122607761547410),(1356,196821105074246),(1357,23891632164),(1358,14647124667723489001476),(1359,8121057316),(1360,1825610005947136739028914172723204),(1361,1585318751249883161),(1362,8080624266071344644251),(1363,24026931399),(1364,193520221249616),(1365,1585329197416144969),(1366,1540282755110592537),(1367,927843789497942074),(1368,188572553150496),(1369,14094852773211955413023),(1370,195717633581097),(1372,4868362683607674359766061977919667),(1373,8707921672961711882412),(1374,69827109437496),(1375,196820165550153),(1376,227054654513205),(1377,3449191),(1378,3137895),(1379,3449143),(1380,3137847),(1381,1585329197550370889),(1382,196819963797545),(1383,2891897),(1384,23892697156),(1385,69826169782310),(1387,69827109437534),(1388,72241988714110318246510746),(1389,195720317935657),(1390,1032507282617525101353203286052),(1391,959370086870974611),(1392,855787295844262058),(1393,136904768684215),(1394,1582161660512826952449269436645382),(1395,3121505),(1396,51683221012512),(1397,8080633286467893411994),(1398,69827109462110),(1399,8781708636061336756398),(1400,66527701991480),(1401,209465488818270),(1402,572017633064108124),(1403,2892119),(1404,25703448636),(1405,13209264918294014910502),(1407,1616854396015837232),(1408,12618527793107528466487),(1409,188025011920969),(1410,208913383776309),(1412,71335294326897291684176051),(1413,121508518387863),(1414,7600842277073078861864),(1415,6936791017816621031577),(1416,208914793455708),(1417,23892107332),(1418,69827109412958),(1419,210562785706016),(1420,1067454278904684692),(1421,1067477920552427668),(1422,11363464596172608577555),(1423,60479448432713),(1424,51509167028041400507472876234195648516),(1425,180327490854980),(1426,3481969),(1427,14832050289),(1428,70124486750212318741995656),(1429,2941271),(1430,7010609521507941220505),(1431,8117553791813754970268),(1432,9150512897751291936888),(1434,202317723713616),(1435,28186492957),(1436,136905372663989),(1437,188574767890526),(1438,3449189),(1439,124258908332215),(1440,12685050021),(1441,614088988509004615077998608452),(1442,51682550005810),(1443,60480387858500),(1444,8043757814362546061384),(1445,8376949631490457861455473792827396),(1446,129206912049330),(1447,140754200436905),(1448,8121057340),(1449,12986931216838931570757),(1450,9482711950605160300746),(1451,873801144262352950),(1452,1080992566852173892),(1453,188022797180950),(1454,210015244214303),(1455,210015244181535),(1456,66526762311702),(1457,14295916695),(1458,121510733455532),(1459,11585127268431583174682),(1460,7969898771128894758983),(1461,269893900405549592242462785540),(1462,16108085471),(1463,1612388733432086598),(1464,210015244001311),(1465,12101573059248231096345),(1466,9445854480807251869865),(1467,1616854396015837264),(1469,1720444882952609847),(1470,828762948696866966),(1471,9445737372922148159647),(1472,210015244607582),(1473,188188649182078809048271159300),(1474,16108044397),(1475,1004404981955256466),(1476,25703579708),(1477,13208922701355640225850),(1478,1711499815501332540),(1479,188181697009966716149051817988),(1480,9187334333254019203238),(1481,188022797328454),(1482,188025011920966),(1483,1630365194763722826),(1484,846844682090460359467689254934),(1485,918833841732657316),(1486,23891124265),(1487,15704506477),(1488,25501802525),(1489,195728774250564),(1490,128657491050589),(1491,122607761555607),(1492,195720318001197),(1493,8338932739496235008195),(1494,1765437995051483176),(1495,6936804533563976687785),(1496,1630365194897940554),(1497,633898146122850126325492187288),(1498,14630764637),(1499,89464975092337560468619289),(1500,128655075156022),(1501,819747501359702073),(1502,1540282754305286169),(1503,959367887847833757),(1504,229253677752355),(1505,8560293671679284551816),(1506,15385156547615750807578),(1507,1720507014755377246),(1508,11437260581316170539046),(1509,1785951),(1510,819754099503210553),(1511,1693453527530406009),(1512,188022797328406),(1514,207265324261417),(1515,25300713522),(1516,188180185373013794954013704196),(1517,4685896378171135549490),(1518,140754200207513),(1519,23623090193),(1521,1153058408100192409),(1522,21103076649220553042591711637287256068),(1523,1342104577746755623),(1524,12212086874558538317828),(1525,1612358492768100393),(1526,855786745484386458),(1527,1153025970829393953),(1528,1153058408100200601),(1530,13691756731),(1531,28253716548),(1532,229254281846834),(1533,1032507282617525101353203286057),(1534,614088989025531440996494704708),(1535,4686017981958144327735),(1536,3969705527225467356632533674699582020775886852),(1537,1153058409979240617),(1538,128657827389637),(1539,1711563576638349353),(1540,8560262142083779338376),(1541,8117553796212875288733),(1542,1121513418693992617),(1543,9445737372922416595103),(1544,71032583247640519694049452),(1545,12986931206393436872736),(1546,1720568580225597519),(1547,118479416146543790858043398),(1548,10920972421984172711972),(1549,23018913830),(1550,45084674670614),(1551,7859159753297432559769),(1552,69824491937862),(1553,1121528812863561912),(1554,24092753970),(1555,120409543663771),(1556,9187437918794227794073),(1557,71032583247640519895376044),(1558,8117540287063797440665),(1560,25569148978),(1561,1121515067961442473),(1563,860288144343490706),(1564,188022796804115),(1565,819754096684638265),(1566,13691756725),(1567,873802793596821650),(1568,28186607676),(1569,828761849184362533),(1570,871611341558249396141625507872),(1571,1004406083547381919),(1572,66527701671977),(1574,117572721930475793989894150),(1575,8781713157805590405295),(1576,10330428913095199105044),(1577,115463853326510728799469615),(1578,71939794188730202393526444),(1579,208914457665605),(1580,855786745685754026),(1581,990912328840544404),(1582,66527835914278),(1583,1540282755110592543),(1584,15975132599651529965590),(1585,12175256455500821782597),(1586,860287046576799892),(1587,93696436745360302324047897),(1588,106664776065150),(1589,188025011920918),(1590,7140240112765926302170459165425686),(1591,122608567148723),(1592,8892393622247847977167),(1593,195717969240100),(1594,4464440851153048338457),(1595,124258908332213),(1597,14021128878653821042795),(1598,572007184616316981),(1599,3025545282055280410649),(1600,124808261599429),(1601,990912328102273171),(1602,124808798503109),(1603,1121500773102297254),(1604,27985281115),(1605,193521361985568),(1606,572017631990104124),(1607,878300893853974677),(1608,77380439906779602508488850),(1609,524942193923226597284973289618),(1610,113262516953269),(1611,113261375897726),(1612,23959896276),(1614,846779546565230746),(1615,8781713157805590667459),(1616,70125519893996081396629640),(1617,6936804533563641110676),(1618,11584821019808027197466),(1619,8634067138824910708890),(1620,8121098276),(1621,196819762405417),(1623,4464391319804625461289),(1624,122608030015637),(1625,8855491114247930806334),(1627,1080992560946331686),(1628,16107044959),(1629,6715425583130636853306),(1630,1117021362529304702),(1631,954863185084014651),(1632,1117021365415223358),(1634,14094393438491462590558),(1635,25234964692),(1636,116560716267688),(1637,1117021358972141679),(1638,136355146350660),(1639,7158192485695858557074),(1640,65289410679062857379946644),(1641,959370086871089305),(1642,1603410122285318212),(1643,230905965428798),(1644,846777347407757476),(1646,16643981407),(1647,1080992566852616244),(1649,210572584763460),(1651,70428046519326764470673556),(1652,8855274923878597517424),(1653,77380144848943670346997936),(1654,837756402512601234),(1655,16107651130),(1656,131953879056552),(1657,1657386792662163504),(1658,1697985716607246430),(1659,8634004063687424286788),(1661,1062978719843868847),(1662,7261295777912063529233819046641668),(1663,8855491097760222920772),(1664,9150639012832428884036),(1665,1121496924677275796),(1666,16644964472),(1667,208923317321788),(1668,14698569903),(1669,102265185853589),(1671,1826991),(1674,116562058395806),(1675,14698569935),(1678,16107716754),(1679,128107132076229),(1680,8855365003568129228912),(1681,128656485163154),(1682,918835491201499284),(1683,136905372663991),(1686,828762948898160788),(1690,1116994974250238072),(1692,67405731997299143102152851),(1693,70730351792736862400454843),(1694,1116999370014441534),(1697,8191345281054606352543),(1698,25703596105),(1699,576947161807529617883995259038),(1702,589330793994158900944882360507),(1706,846777347407757460),(1707,100617462022292),(1708,1116994974250238020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x356419c834f1685 0x15fc02f846b0baa 0x5b4072859f083a 0x144c2b28017170e) (w 0xa6c209841509fe 0x852235c10904e6 0xce417c42158d86 0x1e3437387570256)) (q (w 0x17840ed846d08de 0x167c2bf841d042a 0x5c5c3816d00ca 0x22ac072810908d6) (w 0x159414d841509fe 0x4ae13984130a26 0x5b648c85c911c5 0x279c35884a50d5d))) (q (q (w 0x2ff43468463100e 0x33342bf8cc11a02 0xc9c48c4215883a 0x11ae306892a8537) (w 0x11b6154834107ed 0x104c289812b0ab9 0x22cc4a0412b84e6 0x14843608c908b3f)) (q (w 0x15940a3812b002e 0x172613984130a26 0x1a5c2d082a709ad 0x51c215806b0b92) (w 0x144c20980e50aca 0x251a26bc2730256 0x13fc26b841d0b3e 0x17441398413082a)))) (q (q (q (w 0x5c45c344d78256 0x167e338869d0aca 0x73a2e4c6b31255 0x1b042cf843700ce) (w 0x104c09584d70ba2 0x42413980170a26 0x2fd4118806a839f 0x10746718bc68463)) (q (w 0x2cfc26bc41d19fe 0x175c51f459f882a 0x15fc289841d0b3e 0x73c20a84ff0256) (w 0x5c22cfc2730826 0xdec5c386970d3a 0x7645cd437b8aca 0x144c00b837a8bc3))) (q (q (w 0x321c678437b8826 0x269226bc4d703ee 0x32cc41483630dd2 0x22bc254892709d2) (w 0x175c4a38213178e 0x15fc20e837b09ae 0x13fc09581091a1e 0x73c1398413082a)) (q (w 0x14f4616412b8b3e 0x104c095855c839f 0x2fb2095c2730a26 0x155c5b2827398de) (w 0x42405d84b5086a 0x2d541fe43638256 0x95412c819f0212 0x206400a898316ca))))) (q (q (q (q (w 0x4ac2aa84150466 0x1b0c1fe437b86c6 0x2d9412c825506f6 0x540cf89830212) (w 0x155420a82331032 0x1ae21bdc3630256 0xdec2bf89470ada 0xdee1b189610c5a)) (q (w 0xb0c1b184290fea 0x4242ab8b6517da 0x118c53144a98256 0xe42231cccd1a02) (w 0x10a410a456d97ea 0x8561bd84a906c6 0x32643cf8cf506a5 0xdec2bf841d128e))) (q (q (w 0x6244bf4215842a 0x96460785a086a7 0x260c40c8b550cc6 0x154c2aa810912c2) (w 0x174421b8b651902 0xd8e0958215096a 0x1b045fa8bdd1765 0x9a41cb85c886f7)) (q (w 0x2ce40ee8001054e 0x343c1b1837b047a 0x145c2e98109083a 0x174421b8b650af2) (w 0x8f60958215096a 0x2ea139c2730175 0x15544b08601046a 0x42413943638256)))) (q (q (q (w 0x22ea139c12b0aae 0xd8c5ac84e90426 0x15fc2b4841d16da 0x2d941398429047a) (w 0x1a641fb42738256 0x20dc26b436387fa 0x175c032842f0476 0x9cc64284370afa)) (q (w 0x15fc25a81091a1e 0x85611e82150256 0x23a40e9832b00c1 0x8f647e892d121e) (w 0x23f448f81eb196d 0x774153855a84e7 0x33dc3ff41dd846a 0xb2c118808100fa))) (q (q (w 0x53c2f342318bee 0x2fd40ee8231071e 0x107405d81a5149e 0x2d942bc84b50212) (w 0x9641da41a58256 0x8c6153898316aa 0x273c2c484631449 0x2854680868d100a)) (q (w 0x10a42b385df0462 0x10740d28413082a 0x143410a85690212 0x348a0d2c12b16ca) (w 0x8c62b38bed0596 0x12445f68ab90721 0xdee20082350ab2 0x2fb4200c14f1a39)))))) (q (q (q (q (q (w 0xdee5b2837b0d0a 0x176421480bb0dae 0x15a4084841d034a 0x66c1b141a58256) (w 0x19343318259002a 0x4244b089830466 0x12d4640855316ca 0x143410a85670256)) (q (w 0x9660d285d10c72 0xff41fc835d1011 0x10be36082a717ea 0x20c68f86531421) (w 0x9642178151010a 0x15e428681090ace 0x5c2e8863916ca 0x85409584b50aa6))) (q (q (w 0x8d44c141a5834a 0x100212ccb6506f6 0x96451f82310852 0x2d942868109083a) (w 0x42610a812b034a 0x544042813114d1 0x5c20984150ace 0x15a420e81090176)) (q (w 0x4ac0d285790a1a 0x76417a40bb842a 0x23dc0f589188213 0x144c10a8856834b) (w 0x2ec09584b5086a 0x23fc55a89108177 0x540a685668257 0xd4441f42158a26)))) (q (q (q (w 0x96654c89528463 0x1ffc3de8327195d 0xa621bdc7c91002 0x2d92200c7cd0e96) (w 0x35c2a2441597da 0x1ac2217c51f0a4a 0x8fc1a944358742 0x15a45b286b10b56)) (q (w 0x10de67d87dc86a7 0x2d5a231c64f189d 0x4c59844a9858e 0x5fc255857c89af) (w 0x2fb41c7856716ca 0x14922a9c14f132e 0x1384098455b96ca 0x144c249841b0bfa))) (q (q (w 0x15c6165857089c3 0x265a2cfc4f70cf1 0x6942e545c99a72 0x2d9452f45e78886) (w 0x198e1638c9c8bef 0x158c34385f50725 0xedc69e46799822 0x15943438513071e)) (q (w 0xedc1bd46999906 0x17d4249856d0ae2 0x2fd433c857f0d32 0xe4c2fa869886f7) (w 0x19e65fa86628beb 0x1a6647983271229 0xdce1cd82b106e5 0x156e28680d90ab5))))) (q (q (q (q (w 0x1b5e48483231231 0x1b9e4838323122d 0x9de2fb8b6504ed 0xe23abc50d12b9) (w 0x14ec3ab478d81e6 0x1fd63f2882c8fbb 0xc5240cc0d118b5 0x22dc2ae4857992a)) (q (w 0x1ba44f38a6b0ad2 0x22060e98a9a90f3 0x318a457c6471801 0x1e3c3ce805700da) (w 0x93c0b5863b0f0e 0x29ac53e89a30942 0x1ba466a8a9b0906 0x18f45288a0b13ce))) (q (q (w 0x3112036c4510a8e 0x130401448b38f56 0x33542c48ba100ae 0x201450589e7145a) (w 0x187c30e868f100e 0x243447d8c49065a 0x114403688c910c2 0x12dc05d40298bbe)) (q (w 0x102c2f7406d987a 0x1e1415f836d0e32 0x1d43bf83c70a52 0x1ba40f581e90066) (w 0x31ea15fc1970996 0xafc45a82c10672 0x18f462e81eb141a 0x201c505848313ce)))) (q (q (q (w 0x1bcc406899b1532 0xdb63478805139e 0xafe379863d057d 0x102e50589e718f5) (w 0x2a622f7c2c114a2 0x266c4e7843d057e 0x282c241880d100a 0x22d215fca510d1a)) (q (w 0xc7458a82bf0bde 0x197215fc36d064e 0x1bcc12784a102d6 0x29ac53e8a990132) (w 0x266c4e78a9b0f3e 0x20344028a0b13ce 0x1a1c43c436d900e 0xdb434645ef8816))) (q (q (w 0x318a1b6c8ad108a 0x93c0b584c717d2 0x1e7c53e89a30942 0x20ac59e88bb1536) (w 0x1ae441486e913ce 0xafc1b68ad68cbb 0x76a15fc0290c7a 0x2b4405d436d84ae)) (q (w 0x2dc42d748b7883a 0x262c3d5896709ea 0x15cc2b748bb80ae 0x2e7459b88bb0adf) (w 0x280450589e70f8e 0x23242288807101e 0x19244c788611132 0x1b460f49578d72))))))) (q (q (q (q (q (q (w 0x247447382c10fba 0x1a3c18e83270662 0x273c4ab406d91f6 0x16244a0806d100a) (w 0x195401482bf11f6 0xcc2e540298bbe 0x315c2dc406d806a 0xafe4f38a0b0c3a)) (q (w 0x16e24abc23500d5 0x19242e3495d894a 0x16cc40d41e983d2 0x259627a85b09037) (w 0x1aec13782790405 0x51c4ab426f9832 0xb0c4abc38f071a 0x1e9c27a4987875e))) (q (q (w 0x2f924ecc5af1393 0x263c45d4a0d9026 0x1f1c59b8b9d03d2 0x282c15f899b139e) (w 0x2034402880f1402 0x224442c868d100e 0x16242ef84510caa 0x28445678bde9423)) (q (w 0x12ea508c8f70b12 0x15641c94a1589f6 0x28660098b0c8ab3 0x2d9411a85590c01) (w 0x316c6138cec8ab3 0x28fe52f83bb1032 0x16c2527c1dd16c9 0x12ea52bc093011e)))) (q (q (q (w 0x122c27d842d0aee 0xe5c5114a638c42 0x15a45b286b1046a 0x280459b88ba94d3) (w 0x273c4c7880f0f8e 0x282c5ce82bf100a 0x203c3e38bdf100e 0x266c241806d03d2)) (q (w 0x1a34403880d1416 0x124c4294ab588a2 0x1a141658c2b0bfa 0x2fd44ab8a4f03ba) (w 0x162455a41dd94c6 0x1aa527c6550bbe 0x263c45d823f0ab6 0x266c4e787c70132))) (q (q (w 0x203c5008b37057e 0x1a34403880d100a 0x22b443e884508a2 0x18b41db81dc90fb) (w 0x255a0eec6b90d7a 0x28045e783cb058e 0x23cc5fa81dd1056 0x2ec527887d0002)) (q (w 0xa45088a630b12 0x339a43ec6550bbe 0x2d94286855b01b2 0xeac331837a949f) (w 0x3124479437b828e 0x2d94303837b120a 0x210c2ef8a4f0002 0x2844531887d0c46))))) (q (q (q (q (w 0x30aa014c5df0052 0xf3c26b487d96ca 0xa44a24a11879a 0x2ade2608424956b) (w 0x124432685591a99 0xb0c1d789871422 0x20c541455994c6 0x2efc02f81bd033a)) (q (w 0xedc49082c10672 0x17e61e86bd16f6 0x28464b384f51545 0x2a8e32384470b89) (w 0x15c4c587ab1421 0x204c551856f0f57 0x279c3e38b9d03d2 0x20a44178b3d1586))) (q (q (w 0x24bc66e805f1056 0x298c3ee88eb0ab2 0x177c2288655156a 0x23fc46888a110d2) (w 0x154a02fc0290176 0x2dc42d645538596 0x1ffc2d98c9e8ab3 0x255c1e589209423)) (q (w 0x102438e82ad055e 0x301c02b878f084a 0x279c0958b9d1742 0x7744158829167a) (w 0x2344434845117ea 0x244455a8cdd14c6 0x177c014805f11fe 0x17e014805f1a6a)))) (q (q (q (w 0x32ac37984cb12d5 0x22843ec882904b2 0x962095c95311a2 0x21a432e86b9158a) (w 0x7764a9863d11a2 0x21e43ec8beb0255 0x15fc4a9863d06c2 0x772095c54703ba)) (q (w 0x151c02f825999ba 0xebc2fa405f8052 0x6242d643af8586 0x2d94527837a8beb) (w 0x188c4218621128a 0xdee014805f0bbe 0xdec4a2850d0255 0x2512095c02911fe))) (q (q (w 0x188c4218001149e 0x4ac497805f0bbe 0xa42a382590052 0x8d40ec82688053) (w 0xa202fc3ad054a 0x294c035412b895a 0x118c10a42598586 0x8562d9849318e2)) (q (w 0x2052134cba10865 0x15821bdc5b30926 0xac40a887f90a02 0xeb63e4807d0f72) (w 0x241444488b904d1 0x1941d6426990a2 0x2a9c42543ad8776 0x118e2d984930836)))))) (q (q (q (q (q (w 0x1574245873b18b5 0x1f262868b650bee 0x1a40ec82c31735 0x8d42b887fe9097) (w 0x17e311805e92d7 0x293e30789630c2d 0x294e01485d51265 0x249c553c71f1419)) (q (w 0x120c03686bd17be 0xafc4cd89cf0f8e 0x20144078a0b13ce 0x11043468807101a) (w 0x4ae095858914a6 0x2512529c1cd04e9 0xebc05d412b8256 0x96403583890ab6))) (q (q (w 0x10ba12ccb65130e 0x2d9412c86210176 0x96628685d500be 0x255a1d7c50d0a3d) (w 0xb1c1e5898797ea 0x1a3450b88ba956b 0x22344c786b90c92 0x185c5d08855117a)) (q (w 0x20144f382bf139e 0x964483868d100e 0x175409585890caa 0x15cc3bb42598052) (w 0x263c35e8813141a 0x1f1440e882b0e3e 0x22f444688551496 0xa412c85d5124a)))) (q (q (q (w 0x302c42142598b12 0x2ef2446c0bb0c72 0x110c2304a0d8886 0x29a250bc093011a) (w 0xed2525cb650c46 0x12ec30083830cda 0xed6310848b15d6 0x2fd41fb812518b5)) (q (w 0xed41d7854506b2 0x223428685d50552 0x1a3440389e71496 0x1ae435e862d076e) (w 0x14342c480290baa 0x15e42b243b58256 0x14342498463028e 0xed650f83b48cdb))) (q (q (w 0xd4e5ef89e706a5 0x172c07081e101c5 0x120c03683529497 0x282c35c86bd04fa) (w 0x2d840c9826886a7 0xafc55389050c2e 0x282c24189e70d7a 0x20344cd806d100e)) (q (w 0x143445b842f131e 0x1f1c5ef88071416 0x266c3e38353101e 0x1a34403880d101e) (w 0x4ac2c480290baa 0x96650f83b504b2 0x210c2498b651815 0x143450887ff0c46))))) (q (q (q (q (w 0x157c2a283ae84d3 0x2d942e4888d0352 0xb2c2a98bed1a1e 0x18b41db8269029e) (w 0xa42ea86b90d7a 0x964095850d0b12 0x1ac41cb896a84d3 0x265a1a9c56916ca)) (q (w 0x60c3ff85c91a1e 0x2e8430b8a730f9a 0x10bc51389110c92 0x22dc517866d06a6) (w 0x20a459e8ac313ce 0x4ac28682691056 0x110446888a110d2 0xa42ea893b0b12))) (q (q (w 0x28bc553426984b2 0x2f921a9ca0b13ce 0x28742d580f10366 0x1bb43d787c30e1a) (w 0x2dec5ae864906a6 0x110c22086b90d7a 0x19240c3897e875f 0x289c29b86b10b56)) (q (w 0x28cc56189e70f8e 0xebc4158829105e 0x110c2b48b65047e 0x1f645258536875f) (w 0xedc1a989210f5e 0x228443486bd16f6 0xed6221844111a2 0x24444b3818d13c1)))) (q (q (q (w 0x204c21786491316 0x28bc51385370e3e 0x279c3ba8353116e 0x20a459e8a331586) (w 0x110c1d783b51056 0x24ec2208269125e 0x96443488a111a2 0xa42ea812b0a1a)) (q (w 0x93c357412b8b12 0x2a520c6c61f153e 0x24dc31e86b90cba 0x247212cc855117a) (w 0x25b40f083b701c6 0x2a642e586bd00aa 0x273c5168483142e 0x20145058a491336))) (q (q (w 0x1a340708807101a 0x964220844316c2 0xa42ea85890256 0x162409581dd0a8e) (w 0x1da418540298a8e 0x2a942b1412b8fc2 0xa1c1c741dd8aba 0xa1e5cf8a6484d3)) (q (w 0xed64cb83bb0ff9 0x1ff22e4c0bb147d 0xa44a3465d829e 0x8d432e83928ddb) (w 0x22dc53589550cda 0x203450589e71336 0x15a45b2868d100e 0xd3436c82f08cbb)))))))) (q (q (q (q (q (q (q (w 0xe9236cc95b0bbe 0x2e8c53584a10aea 0x2a7c50589e7049e 0xcc434686fd100e) (w 0x255436c85d51202 0x23b432e83b5173e 0xb0c1d386ed13ea 0x256c43688d5059e)) (q (w 0x1ff236cc3610052 0x188c11a82150ae2 0x251c5b282870752 0x856014895b0ad2) (w 0x2e842f686410455 0x7344f386e910f2 0x108c3468a9f100e 0x256c43688d5199a))) (q (q (w 0x25545278b9f06c2 0x14342ae847b127a 0xed465e85d5128e 0xa436c8913042a) (w 0xce443d8922842b 0x1ff4115c90110be 0x255447684630662 0x25ec45b8a6b0fba)) (q (w 0x201450589e71336 0x15e43468807101a 0x177c286895b0ad2 0xa1e01480011202) (w 0x17221dac53b1859 0xd9c3c245c99086 0x18ec21285ed0812 0x1ab42b986eb0f16)))) (q (q (q (w 0x2e7c4aa8ccd0dfa 0x1ba44ad886d11aa 0x17241b3c9e71026 0x22dc5ce8c5b01b2) (w 0x1a3419888071416 0x114414383b511da 0x256c2ef89010002 0x1bb428682151262)) (q (w 0x118c63444098052 0x29ac1d88baf12aa 0x14342b4857916ca 0x143421785c9869a) (w 0x266c4f386ed0c83 0x201c50588b7101a 0x256c20485d50d1a 0x299c1d644098052))) (q (q (w 0x2c145cf85690f92 0x22dc20489130316 0x201c4028a0b13ce 0x24c4376850d0d1a) (w 0x856014895b042a 0xe921d6c66d0ff9 0x2cdc37e86ad0ae6 0x2e7440c83ad173e)) (q (w 0x282c4f3899b116e 0x1974403880d1402 0x27d4476868d0662 0x235416782c3074e) (w 0xeb61b0857f10da 0x16f426082e11705 0x201c4028a0b145a 0x3124347861d0c3e))))) (q (q (q (q (w 0xeb448981d3065a 0x256c43688d50dda 0xa448082150afe 0x214a170c5df08a2) (w 0x316c1b380d908c6 0x25ec45b8b9d0456 0x20344028a0b1336 0x23b43468331100e)) (q (w 0x251c2868287076a 0x114417089310002 0x8544ad85df1202 0x118c3fe40d98052) (w 0xa1e05180c68457 0x20645df822b12a9 0xd342e482c318f6 0xf2c18c422b8a1a))) (q (q (w 0x26140f789230682 0x78407086170e86 0x29b45b080550a0e 0x235411589131456) (w 0x28042bf88a510da 0x28b4406899b1416 0x201c4f38947100a 0x8ae4ad893d0d1a)) (q (w 0x2944c281c31949 0x28ac5b080550a0e 0x185c3c287430e2e 0x2cdc32089130562) (w 0x22dc4a3822b1262 0x279c3ba899b145a 0x20344028a011416 0x175449e868d100e)))) (q (q (q (w 0x21b446a854701b2 0x15fc014895b114a 0x7f44a14029842a 0x5d40bb82f2814b) (w 0x8565b2851e81b3 0x63455180991175 0x266c4e787c7166e 0x203c50089e7057e)) (q (w 0x1a34403880d100a 0x2334432889d1972 0x17642288d0503fa 0x2c645b2418d8052) (w 0x31a420184248457 0xe5c37582f10f16 0x1c8c37086af0ae6 0x26e452a89311026))) (q (q (w 0x201c0e38a0b13ce 0x11441a6868d1952 0x185443688d51a0a 0xb4c39742e192b2) (w 0x7541b3c9e70d5e 0x201c5058a5513fe 0x185443688d508a2 0x176c2ec82e11226)) (q (w 0x1a340c6802912b2 0x22a014c0291a0a 0x2b0c21e408b8a1a 0xb862c48b80831b) (w 0x15c21d6c28503f1 0xcbc46f4403846a 0x22ac62d4409920a 0x100c4c187fc88c7)))))) (q (q (q (q (q (w 0x9b432d4403846a 0x266c59286370b8e 0x1726289881a8ae3 0x13fa2adc0650ab5) (w 0x22b227fc5b30926 0x155c20a45d983a6 0x17ac26485ec882b 0xe3453982250f3a)) (q (w 0x12841cb816b049e 0x29f43068a9b0046 0x22f2011ca6b0f3e 0xc9c43d4225942e) (w 0x25ec406899b100e 0x210c63844c9900a 0x141c2c580bc8aaf 0x279c37480228bb7))) (q (q (w 0x342c62d40239416 0x6940b645df94be 0x154e28a85528bdb 0x77603384b903b9) (w 0xfda2efcd470bbd 0xd3469246418546 0x19b624888148cbb 0x159a36cc4a112b9)) (q (w 0x21400b848d02a2 0x2304590891882a3 0x1e844a1448d9122 0x157458585668ddb) (w 0x1c5e6128a888e1b 0x172a397c31f1221 0x18f44a3476992da 0x18f449e479d9282)))) (q (q (q (w 0x20b418b47a1926e 0x249a18bca271336 0x26ac5b747c9997e 0x1e7c5a387cb0c7a) (w 0xd4c18b479f8c1a 0x162454384411052 0x224449989470f3a 0xc5e49388591182)) (q (w 0x2e421a9c0290ba2 0x10f437981e1076e 0xb042f787d91052 0x218c513479d8c7a) (w 0x9623ffc63d0ffb 0x17443ff82598b12 0x1f3240ac5470052 0x2b0c29b81e901d2))) (q (q (w 0x2894539882b1466 0x205c5ce8aa71026 0x1efc5a584230f96 0x232444c886111ce) (w 0x73c2c4844311f6 0x162422083af0002 0x24ac43088991192 0x14342a38259102a)) (q (w 0xa42e885d306a6 0x289c2f787d8839f 0x26dc61b8b908bdf 0x102c3ec8a2b03c2) (w 0x1efe1a88be30582 0x279c2838813041d 0x108c20f86fb1416 0x1e7c15b87d91336))))) (q (q (q (q (w 0x21b4480892316de 0x1bee22188d5114a 0x1bec19f885f0f7d 0x2e7c498893d07b2) (w 0x174c2e881cf12aa 0xa436083530052 0x2df42d98288839f 0xcfc1608d030d12)) (q (w 0xb0464a8cce86a7 0x31c433384e48df7 0x112c37d84910c9a 0xd4c34185150a26) (w 0x199e1a885d30ba2 0x1e7e5218ac51511 0x23dc48c87bf8886 0x20562e889330ba6))) (q (q (w 0xa449381cf0cce 0xa42e989270002 0x110c3cf88dc8ccf 0xebc1dd88008f3f) (w 0x213445a88850b12 0x3ac192812a9037 0x206c1de81eb1512 0x2ef2095c4430f3e)) (q (w 0x1e7e2c48a431362 0x110c09588f111b2 0xd441a98bdd10be 0x199c28685d30002) (w 0x4ae01486c1039e 0x237c5448b2b1779 0x14341a98bdd122a 0x82a40dc44311e6)))) (q (q (q (w 0x28bc5ce8ba11312 0x2d2c3e588170e6a 0x162422180410656 0x2a2456e87d88e6b) (w 0x2f8c2958915063e 0x21d439a88df0a7a 0x1624324881b120a 0x23cc44487fd0886)) (q (w 0x195409588511172 0x73c333850d0ba6 0xc2a095c0290d82 0x3ac1928a431592) (w 0x245c47083bd03d6 0x2494000835317ba 0x14342e9812b11ea 0x1b042e881cf0cce))) (q (q (w 0x14f4540412b8052 0x251a333c0d706ae 0x3ac63047358256 0x7ac47687e1064a) (w 0x248c3338b6f056e 0x110c1ec890106a6 0x24f449887350a1a 0x17442e9804b0256)) (q (w 0x2542095c1cf0052 0x73e19f81fd0f3a 0x1cd64a3812b0149 0x20fa052c0a5128d) (w 0x764696479d8512 0x347440c80d116ca 0xd4c5a685d70cde 0x1f86160833f0a1a))))))) (q (q (q (q (q (q (w 0x256449e862f0bdd 0x1f8419f84e9039e 0xf4c0fb8b90839f 0x2df407c82c10106) (w 0x30343ee80f990be 0x1f8431280bb039e 0x1cd409582c1067e 0x20241fb41cf8052)) (q (w 0xb8c173856704c2 0x2d341f2849309c2 0x147c5b28d1d0b66 0x1f74286852301a2) (w 0x4ac01485dd0a72 0x99456f8d1c85c7 0x10b4214862b04ce 0x4ac2ee82e30176))) (q (q (w 0xb9e65c827285c7 0xf96109862f12a9 0xb9c1f28aff0b89 0x202445383630522) (w 0x11c421c84170ace 0x30f468e81510556 0x11c2ad8b85039e 0x34428f85770fba)) (q (w 0xb8c31280bb0a46 0x143409585dd0a72 0x11320e7c7350052 0x2d920a8c5c902a2) (w 0x206416280d10212 0x4ac2ad81511a3a 0xa42eb83550a1a 0x18ac28e8b188213)))) (q (q (q (w 0x19bc05d855d0856 0x143409581090c72 0x42601483550bae 0x256449e83e50bdd) (w 0x84c2f7825882a3 0x4242a384e902a2 0xd542eb87350256 0x7e2084c029039e)) (q (w 0x1a5c40541518516 0x68431c83150a3e 0x3941e981430296 0x73e2868a5f0bbe) (w 0x233449c8cb9075d 0x9664ac8865113a 0x197c28386c91759 0x1c745928571039a))) (q (q (w 0x207c158899d09e6 0x244c49e841f103a 0x18a44da886d114a 0x8fc12c861503fa) (w 0x33bc0e7856916ca 0x17741a481fb0212 0x73e01487350256 0x297c41481351789)) (q (w 0x32e412c839b16f6 0x9664ac891f121e 0x25b405e858b0a6d 0x28ac28285070c6a) (w 0x28cc561871d144e 0x248c0c58443103a 0x21b446a8913127a 0x14ac12c861503fa))))) (q (q (q (q (w 0x73c0958cef0e6a 0x29fc51841cf8212 0x112c27242598886 0x73c2eb8cf08517) (w 0x42609581090052 0x73e18f832b11b9 0x3322171c1090d41 0xb8e171835106b6)) (q (w 0x1a92173c4ed0e61 0x1b04171435586be 0x2c40b780dc85c7 0xb8e17180a481bb) (w 0x2a8c2e58b5f0179 0x266c41585050a0e 0x1d843b28ac70f0a 0xebe19f86a0817b))) (q (q (w 0x180a226c1790359 0xbca119c2330b32 0x2b243f444718196 0x24643e488e31486) (w 0x26b2270c9471212 0x141c54844e98a7e 0x19f426c84fc89db 0x147608f8b7c89b3)) (q (w 0x209a050c0a104e9 0x99c029452b86b2 0x99e1618a7080a7 0x2baa2ccc49918c5) (w 0x14442af45df8a1a 0x17be1588ca48abf 0x350a0f2c2b103c9 0xb3c3ac467d8356)))) (q (q (q (w 0x1a860328b0e8d2f 0x28220bec08302f9 0x2442004735802a 0x1bee19c86fa8803) (w 0x12323acc4471841 0x1704107448d90b2 0x1f865ef897e841f 0x1dda3d5cbdf0f55)) (q (w 0x19541f2477797be 0xece1d986a087cb 0x18420bec1ab02f9 0x841b346118c8a) (w 0x19160dc83fe86cf 0x2d12350c2e31289 0x1faa3f4c505088a 0x23f5c013002a))) (q (q (w 0x1b04270880b9806 0x6ac32244e1859e 0xaa42e987cf0b42 0x19161ae86c10002) (w 0x20661ae853f1845 0x249c167864509c1 0x19d2270c6a1014a 0x2dfa259c67b0966)) (q (w 0xaa43e785a10356 0x2562322c6c106b6 0xd6c5ba46758c2a 0x138627089448cf7) (w 0x25cc40c85e71265 0x20ac5638ac3061a 0xaa435e82b7034a 0x27c41ff87c91232)))))) (q (q (q (q (q (w 0x15fc0d581a9033e 0x172a2f3c6c106a2 0x694186852d8a5a 0x246415b88150c8a) (w 0x1af44158ac3158e 0xb8c2bf89470f92 0x115440c8b008c8b 0x1af44158a330c8a)) (q (w 0xb8c2bf87c91232 0x1a0c2ab4645928e 0x150418b83b306a6 0xb5c4e28c030ba2) (w 0x251c2f385a10c8a 0x29449386c105c6 0x7e2171c4e11212 0x87e111821f0502))) (q (q (w 0x2f6a140c2e31289 0x16cc53a42e3856e 0x13862498604862f 0xd5629f85d706a9) (w 0x18bc2798b77157d 0x179e22285c48aaf 0xc4a322c44316e5 0x2fb411d46a1858e)) (q (w 0x124468b85648f93 0x20562c48bc68f9f 0x25044a381a51061 0x3cc2a0481b895a) (w 0xc5c0fb85d100fe 0x1b0460182d7138a 0xf2c1a283150d42 0x209e3458281058e)))) (q (q (q (w 0x2a1a429c6c1169d 0x20b459b8b9d115e 0x266c56183c51416 0x2f4544848d0fb2) (w 0x24cc3f484430882 0xc7c44888c110b2 0x2f648c82af0b12 0x2e745668b5f115d)) (q (w 0x282c4cd882b166e 0x17b43b08765158e 0x162415780bd1032 0x23dc4a38919063e) (w 0x230444884ad1212 0x209c345828110b2 0x20c44a340bd814a 0xd1435081e11282))) (q (q (w 0x1a2c140848d8796 0x1a2c140881b017a 0x2b0c54440bd817a 0x2464499882b0886) (w 0xedc1e58819144a 0xdb41c9838d01ba 0x29425688f7128e 0xb0c1d382f313a6)) (q (w 0x2f41a8868b0502 0x41608286b0817b 0xffc1fc81770379 0xb1c1ea883a82ef) (w 0x159c24a85608503 0x12561a48c3287ff 0x11dc23a84af0555 0x17b630689408557))))) (q (q (q (q (w 0x183448647658d5e 0x9a613483929037 0x882413c001155d 0xa7e14f883183ea) (w 0x1cc241dc1f90441 0x1cc643088991192 0x5de15083d102ed 0x248a42fc8cf1225)) (q (w 0x7f447448639106 0x21e6024822290eb 0x1af243dc26512f1 0xabc501488d9712) (w 0xa061a482809123 0x21aa453c62d1919 0x1fd435d486b8886 0x188c2ff47f58bd2))) (q (q (w 0x1f241ca4623846a 0x22ee57c86b88f93 0x20c03e82cb0f91 0x238e36082d6919f) (w 0x2a22482cc93107d 0x7ac19280eb0136 0x2ddc513409b8886 0x19ee29c867a92a3)) (q (w 0x18124aec6a70175 0x18e430086390d4e 0x25ae29c89d68d4f 0x279c519809f1779) (w 0x282c107409f903a 0x1ab440987610ae6 0x7ac192809f0612 0x141c15b87e901d6)))) (q (q (q (w 0x2ec352496d94ee 0x8ac29e83570eae 0x143461680d706ae 0x334291422b8a7a) (w 0x25ce20587d886af 0x9da4bfcb3d13fd 0x74c48842778a1a 0x2cf450085bb179e)) (q (w 0x26b63068952933b 0x20724d8c1b91659 0x23fc4d68a6b133a 0xa5c363499d92a6) (w 0x1f3440f874b164a 0x52c1ff49d78d5a 0x1a3401188068297 0x282606b82f88047))) (q (q (w 0xa9615281d90445 0x1804257827f0ced 0xdda508c6390862 0x14341bc43778c26) (w 0x1074593842e86f3 0x188c43e46138b72 0x128424e85a88c47 0x18ec4d385988943)) (q (w 0x1ace1cb86b28b33 0x269e487839b1259 0x236a3edc3590fb5 0x1972108c21113b6) (w 0x11414f49db858a 0xa141c6429f868e 0x28c61cb8bee943f 0x328251fc03115c9))))))))) (q (q (q (q (q (q (q (q (w 0x12fc55044a7894e 0x179c2b985750496 0x2e345cb865b0cb2 0x1ba4592899b1622) (w 0x18bc403880d13ce 0x21644a1868d0c16 0x317a125c9411182 0x7c42e344bf8b16)) (q (w 0x196e12b823a8c5f 0x292e48f8323121d 0x18ba104c1eb0411 0x1b844a1462f8c6e) (w 0xffe0a683fe94ab 0x1fea532c3210209 0x34823fdc0150026 0xaec4c24a67802a))) (q (q (w 0x1a344e8863094d3 0x1aa318c95512a6 0x79448849d18956 0x140c38941e5925e) (w 0x14d425f87328e27 0x29c633f82bb0572 0x3fa53ac351177d 0x1e2227c44f002e)) (q (w 0xaa40528cd307da 0x69c0dc83fa94ef 0xb0410f80ff05ca 0xd640228a77058a) (w 0x18c4376894485cb 0x1c343288bcb15de 0x2a5c01e84170892 0x1a1c16282c10586)))) (q (q (q (w 0x13a403c81c714ee 0xb941f783f505f2 0xb961ac82a9053a 0xb040fc808301fd) (w 0x20c22742f9858a 0xe2227c1f9010e 0x3cc0fa800f0892 0x88417c844f14b6)) (q (w 0xb961ac804505ca 0xbe661e8ca300d5 0x11dc23a81bb095e 0x13a61ac80450fae) (w 0xa7411084a307ed 0x7e2318c0870106 0x18c411083f70622 0x88414681f88623))) (q (q (w 0x12dc05282a90cee 0x175427d82e508e6 0xd6402280f3014a 0x11ca328c53b023e) (w 0x1142ea84fb05ca 0x194401c8427014a 0xc4461e853b023e 0xd6402282a90baa)) (q (w 0x47e29d80a50242 0x30f403582a30621 0x20c2090c289084e 0x3c07f82e5853a) (w 0xa2409084750892 0x11406580d30236 0x113a08dc11f06b2 0x11414e822103ea))))) (q (q (q (q (w 0x48608f84e906b2 0x1ac154842d0149 0x87c0fc81d90442 0x135401c847901e6) (w 0x6ec090800f0892 0x11408d87d709d2 0x29208dc11f06b2 0x69c10f82ed0ee6)) (q (w 0x1f5c03c80f5008a 0x47c1ac811b0372 0x28b4509893e8237 0x4864a2868d100a) (w 0x4820fac68d12b5 0x46c2eb802901c2 0x3fc25a89da8237 0x2d8c0dc8523076a))) (q (q (w 0x47c08d807901ae 0x197425a83b480f3 0x47c06b8b630a46 0x1e603c82c10236) (w 0x3fe1ac80d319a1 0x168208dc4490b41 0x47e03c87db0372 0x203c3e389eb0b55)) (q (w 0x175c0148cc70623 0x35c2bf811f1786 0x6bc0228359025e 0x4208fc0790fb6) (w 0xc44516893f0a5e 0x4844a2868d100a 0x11dc224803a8023 0x11415484f90442)))) (q (q (q (w 0x35c008412186b2 0x6bc0228359025e 0x20ea188c0790fb6 0x175c24a8a6107ea) (w 0x1f6c1ac80450622 0x292188c08700f2 0xc4405e80290242 0x1e409780cb01ae)) (q (w 0x3022090c04506b2 0x2f4014855d10b6 0x1ac27d80a48623 0x1aa4604821f03b2) (w 0x4840dc803d002a 0x4bc06580ff01ae 0x1e43ed804506b2 0x87e2eb801083b3))) (q (q (w 0x106420b831103b2 0x6bc06b80ff007a 0x32c08f87db0242 0x1e40228359025e) (w 0x12bc152806a823f 0x76660484750556 0xa40ec421f843e 0x48408f821f017a)) (q (w 0x3fc3ed80d7035e 0x1e41ac8045025e 0x11cc213803a81ff 0x11415484fb1022) (w 0x12c4239403b86b2 0x347468484270aba 0xa401d8735094e 0x168429d853f008a)))))) (q (q (q (q (q (w 0x14fc09282f90022 0x47e1ac80ff0a76 0x114152803b00d5 0x14fc008403b86b2) (w 0x14aa090c0ff0a76 0x4a414e863105da 0x1cd403c804506b2 0x47c09080290076)) (q (w 0x180208fc0ff0a7e 0x154c682824b03ba 0x48600884a70a8e 0x13ec33b84b708e5) (w 0x128c3da82850242 0x48600985a10442 0x484008c0290021 0x32c00982f9053a))) (q (q (w 0x14fc1ac8045023e 0x20ea08fc0ff0a76 0x292090c359008a 0xf4c4d841d98552) (w 0x764295812105da 0x3fc29d853f0022 0xd640dc81290106 0x1d3a0eec079008a)) (q (w 0x1e41ac80d30376 0xb041ef82f281a7 0x440ec8121137a 0x14fc03c83590e9e) (w 0x47c04380ff0a76 0xbaa10fc0d303ba 0x14ac176803b0d86 0x14fc00881d90242)))) (q (q (q (w 0x77408f80870a76 0x87c09280cb01a6 0x272c2e5401181fe 0x20440f089450d1a) (w 0x10e408fc0a50552 0x14ec29f83590022 0xd6408f401181fe 0x47e07f853b0a7e)) (q (w 0x29406985d50075 0x3fc29d811f0872 0x440d781290196 0x4603c804506b2) (w 0x20fc01dc0d71285 0xfaa03cc2c10696 0x14f40f186a5041a 0xb041a58c2917c6))) (q (q (w 0x1e603c894301a7 0xd5a08fc6c11409 0x1aa0ecc53d0a22 0x5745b541dd975e) (w 0x57635686b10936 0x24120f1c60d1291 0x3102057c83f015e 0x1624491420d951e)) (q (w 0x1a4c4d08a9a843f 0x1ee4425887c8443 0x2e8440987b7021a 0x1f844c5857f0b06) (w 0x94c30e809912ce 0x1ab43588c150ff6 0x1e040ef802d14d6 0x20344cd880713ce))))) (q (q (q (q (w 0x3454346880f0f8e 0x2d7c00a80130f7a 0xa765d486ae8497 0x259c4c582a58c3e) (w 0x2d7c12585730aea 0x282c3c081df005a 0x264323880713ce 0x20344cd80150026)) (q (w 0x26dc413424b8d1a 0x3c3af8345009e 0x14e408f42ab90a6 0xaac23289688623) (w 0x1b045ee886f1432 0x26a1abc3110fd6 0xd5c68a43df855e 0x174c4ee4357992e))) (q (q (w 0xd5c1b8810c87d7 0x54009803707d6 0x19fc36943578ebe 0x2f45ee886f0136) (w 0x1f7c3938b030f6e 0x5400984430b96 0x17443f581eb192e 0x1b04155896906ae)) (q (w 0x4c01b83eb1432 0xaae39a875f002a 0xd5e63585931675 0x1a444028a2d0e25) (w 0x16aa1b8c2ab09ae 0x2e841facc150e02 0x273c40389e70ad6 0x160c40787c7100a)))) (q (q (q (w 0x25a4157830706e2 0x1ae41db827d187e 0x4c016858313be 0x20144bd89cf002a) (w 0xaac26b8c970d22 0x105e4198c9686e3 0x200c53386230ff5 0x2a1c31686330c22)) (q (w 0xb344b483070b42 0x1a141568417187e 0x279c3c081df005a 0x20144bd89cf100e) (w 0xaac26b8c970d22 0x5408683710f6e 0xb3643783590026 0x8d440185a110f9))) (q (q (w 0x5400983710f6e 0x105e166838d021a 0x8ec15182570431 0xdc3af838d082e) (w 0x21bc1ac80150026 0x290c3dc42a3859a 0x4c61f89690546 0x1a4440289cf002a)) (q (w 0x20cc64b82ab09ae 0x325c3488805139e 0x30fa151c2ab09ae 0x325c00a80131066) (w 0x8641f68128859b 0xb6416d81c70182 0x21bc1518359072e 0x283c01b800f0ebe))))))) (q (q (q (q (q (q (w 0xabc0098015100e 0x20144e782cd12d2 0x43415584d70d22 0xa8e3198c968253) (w 0xb641d082bf14e5 0x8745d087cd038e 0x299c15480290c8e 0x77c016875f0546)) (q (w 0x319c5078781006e 0xdc440389e70f6e 0xabc4d480150026 0x25ec4e782cd12d2) (w 0x135c64b8691100a 0x2af426b421d8556 0x4a410e8c970556 0x273c1664129821a))) (q (q (w 0x1a3419188051002 0x54009810d0252 0x3452094c2ab09ae 0x25ba10ec12913ea) (w 0x1fac10e87b90496 0xb344b481fb0022 0x4a43468805139e 0x135c64b8013002a)) (q (w 0x290c4b4421d8556 0x1a3440289cf059a 0x92e15584d7192e 0x6f41fd87730d85) (w 0x1af468a83b7177e 0x1a3440289cf069a 0x87415584d7192e 0x1ee41678267074e)))) (q (q (q (w 0x5400981290496 0xc6a094cc970b12 0x14a454c421d8952 0x1c62125cc971702) (w 0x110c5b085cb0326 0x10740e585bc84cf 0xde01e803708ea 0x20041e389bd0001)) (q (w 0x14ec437833115f6 0x1c643bf800d006e 0xb400780750dee 0x19244bd88071416) (w 0x99c3f583b70d72 0x9c28385050d7a 0x20344cd8805139e 0x1e040948a190d1a))) (q (q (w 0xa426b8c9703be 0x4c15585030f6e 0x2ad44004037802a 0xdc5ae8b5f0f72) (w 0x299c13387eb14c6 0x1e040ef8aed0d7a 0x20344cd824b0ff6 0x1a3440289cf004e)) (q (w 0x135c64b81291432 0x140c3db85050a0e 0xde1558013002a 0xdc2cd852919f9) (w 0x77c01385070a0a 0x266c00a80130f02 0x1a3440289cf101a 0x135c0948a19192e))))) (q (q (q (q (w 0xf2c10e40378556 0xf434b87b8807b 0x3c3af86fb021a 0x4c40081291432) (w 0x132c2e6400f802a 0x2f5a01ec98f0c8e 0xaac26b868d006e 0x266c22285ca806f)) (q (w 0x28640f5868d101a 0x3c15584d70252 0xf14073830a843b 0x21bc10e800d0dee) (w 0x4343dc864913ea 0xadc15d82b9159a 0x7ac01e8037055e 0x77c016800f064e))) (q (q (w 0x266c00a80130f02 0x20144bd89cf101a 0x4a450c8c970d1a 0x4c40182ab09ae) (w 0x18543b1400f802a 0x5619f82f28027 0x1af2016c35913f5 0x118a01bc6b904fa)) (q (w 0x59c01740e796ca 0x734004815905b2 0x4365b283b4805f 0x4a62c98a3513bd) (w 0x20ea0acc25504d5 0x174c29e8c030092 0x2fd41e783fc83bf 0x50e0a18564843b)))) (q (q (q (w 0x1fe040807f001d 0xd345df8c3d03b9 0x24f45da87068103 0x1fa0eecbcb12b2) (w 0x140c094407d80fa 0x1454289807c80ff 0x23b419489228253 0x99e1e7800e8497)) (q (w 0x76a135c3cf0719 0x271c3b1427d84ca 0x1aea15dc56b0547 0x6f2166c649077e) (w 0x3cc18a40d981b2 0xeec4cb807c837b 0x33e067807c8637 0x24e21b8c58315e9))) (q (q (w 0xf5442743bf83fa 0x105e25a852287db 0x10662ff84dd0c05 0x262a21cc2c30725) (w 0x3a210c6c90842 0x2aaa227c64d0c9e 0x253c5da876315ce 0x248c3608c0288c7)) (q (w 0x1196197832112b6 0x1682239c2cb00f9 0xb1403e447589c6 0x11de2c48912858b) (w 0x24042c48aed11f9 0x125627f8a7888f3 0x23ec1fb81af117d 0x16240358987054e)))))) (q (q (q (q (q (w 0x11e42b48901063a 0xf2c1638663028e 0x126e5e6800111e6 0x126c251c57711ed) (w 0x126c2518bf48937 0x23ea24dc00111e6 0xe0c30084a38c1a 0x159407285a109c6)) (q (w 0xe0e303850d0aba 0xe0e1c1848b0945 0xfbe33b83ef0ce5 0x2fd447b838316a1) (w 0x126c00088f3072e 0x210c01188fa8707 0x8e1e582c7115a 0x125447d8b151201))) (q (q (w 0xe0c33181470046 0x16242a384790936 0x23bc00088f30796 0xf2c0de8901179a) (w 0xc7400088f3058e 0x23bc19788d9179a 0xd0c070807a8047 0xcbc46c802311f2)) (q (w 0x153203dcbcd11de 0x28cc3958a130276 0x724582881d102e 0x4ee28185810ad6) (w 0x8c47c807b11e6 0x8e477832f0646 0xe203dc08302ed 0x2fc03e403981ee)))) (q (q (q (w 0x2140418652817f 0x5de54e86ea81ef 0x253a0dec50310d5 0x3a438c43438a06) (w 0x11e60fb83128707 0x12562218c1b14d9 0x28f224dc87511d9 0x2bdc55644a7877a)) (q (w 0x155c49e44a98b5e 0x5c042814a896f 0x348c06d414b8a2a 0x36e286814b0ace) (w 0x52e4aa84b712b1 0x20ac5618213144d 0x52e0a58815077e 0x2f45c286a50a72))) (q (q (w 0x2e140a544b786b6 0x12de25b85d70297 0xb0c2b4847b165d 0x18342058a6b0bd2) (w 0x2a6a265c6e913ce 0x2fdc4f3861706ce 0x20a445e8907167a 0x183454387fd1056)) (q (w 0x77c04384b289ab 0x18c36082a90a72 0x1cea259c5d306b6 0x147c2908ca7085a) (w 0x177226bc50d16ca 0x142c09c44dd896e 0x261402b82410b0a 0x1e1c3c787410f9a))))) (q (q (q (q (w 0x13e60798b7c89d3 0x1f2289cc0d1285 0x78465b8943169a 0xf2c163831309f2) (w 0xd744ac859319e2 0x243a289c513059e 0xbd203cc51300f2 0x9ac0a9403b8076)) (q (w 0x2e2289c3a70872 0x144a28ac2b7077a 0x151c01d836d08e2 0x33bc16183a70766) (w 0x3fc03c891f0a2a 0xd7429f8959121e 0x7ac18f81e68077 0x7a401e840081ff))) (q (q (w 0x1f644148203060e 0x79e0f587370ec2 0x1e14603802f02ed 0x79c50589e7141e) (w 0x74c00283a10746 0x21941aa88fd063e 0x256415788cd113a 0xec0808079123e)) (q (w 0xc1c371403b8ad6 0xc7c07f81e9007a 0x1f643b0873703d6 0xd5447e403d9052) (w 0x233444e803d00f3 0xabc4ac84510202 0x252c05e822b121e 0xc7c5fd403d8076)))) (q (q (q (w 0xf403c80ff855e 0x8ac487850d0a7e 0xf601d894b017a 0x13e40f08893196d) (w 0xb1c65c8313167e 0x247c6068cf10796 0x2f4286822b007a 0xee1ae803b1296)) (q (w 0x157c4ae804f02a9 0x296c1ae81d901e6 0xf4449814a807b 0x143c03e403d8076) (w 0xf434440798a22 0xdec10a403d923e 0x18b44a580f38dfe 0x24b40a587fd0276))) (q (q (w 0xf416382c90032 0x14f4080891f00f2 0x6601d89591272 0x42441a8847165d) (w 0x3cc03e403d8d0a 0x140c4a5803d0596 0x52c3fe886b0c5a 0x1a1c4ac89391972)) (q (w 0xec29e890f0032 0x3ce2b58370807b 0x13745c282131296 0x24e42c181bc8277) (w 0x55648789590076 0x1a24449895d03b1 0xf40aa894b0a1a 0x644ac803b0276)))))))) (q (q (q (q (q (q (w 0x105c6164019921e 0x160c48f82e30a02 0x252c17c892d01a6 0x6411580d713ea) (w 0x17744ac835d0a7a 0x14f435240198076 0x6a069c35d007b 0xedc35e882b1466)) (q (w 0x85c4a583630b06 0x2cc099857902fe 0x6403380d50376 0xd744ac80d30bba) (w 0x6629e803b1272 0x199a01dc0d70345 0x140c38b404b8096 0x644a140678886))) (q (q (w 0x58c0b585aa8033 0x4ee3428b7c8167 0x14cc53680eb11c1 0x2dc07d41558cc2) (w 0x3ee00c88e8816f 0x252c4a782591269 0x68e022895e82ef 0x1f200bc01702a5)) (q (w 0xb2403e409d813a 0x2c6058807c82a7 0x1f20a7c14f00f9 0x33403e40cb8196) (w 0x5260a4807c819b 0x1f20a2c14500f9 0xb1c1f6407d81a2 0x6f6584847281a3)))) (q (q (q (w 0x34ea086c50d0219 0x52446741d98252 0x85626e80288407 0x39a10bc2c50f39) (w 0x193c50840e78a1a 0xb2e2c483988593 0x108217cc0790d11 0xc1e2dd85b9039a)) (q (w 0x16aa1aac58f0de1 0x6d21b8c58f16e2 0xafc219439996e2 0xfb613887cc8767) (w 0x13cc365865f0986 0xfb626783ec8803 0x1b52210c9cf16bd 0x2a41c14137826e))) (q (q (w 0x2b0c29885370b96 0x27406440a99466 0x2a0c088832b14ba 0x1c0c0c180e9133e) (w 0x1bac3e683b70312 0x20ac59b8743144a 0x28bc5ce8a930152 0x19243e5870f0f22)) (q (w 0x110c3fe84411696 0x1ec49285890082 0xc441a288f311be 0x2224360885317ba) (w 0x24c449388511172 0x1c445ce40c999de 0x259c479898b1512 0x2cdc50e8b5f0966))))) (q (q (q (q (w 0x22e444487c51056 0x32448a892710a2 0x18b42c484410886 0x24c467787fd0c92) (w 0x14dc02a87688707 0x11041c18a331586 0x245442888b90886 0x15649885890192)) (q (w 0x2492064ca710611 0x249c67780550622 0x1604558801a80ab 0x25a219c56b0707) (w 0x3942d040978a7a 0x11c61dd84930db6 0x297226ec53d191d 0xb0418989b7034e))) (q (q (w 0x64c35e41a7867e 0x13e632389be867f 0x1de2287c1cd0b79 0x5a288c98f0c8e) (w 0x239a0d0c0b50342 0x128c19285138c1a 0xa9c06c82ea8a2b 0xbae36082c10762)) (q (w 0x146428d8ceb0975 0xc3c18283dd09ee 0xbac0ed86dd18ca 0x3c3608d270582) (w 0x11e2182c3d107a6 0x181c360830500f6 0xcc44d6831d170a 0x128c195881b0582)))) (q (q (q (w 0x11e628a8bb90a26 0x3a28ac2c110ad 0x24da28dc3d107a6 0x2fc42f645298c1a) (w 0xcb44d686c1063a 0x11e45c284a31036 0xb0428e82308a5f 0x12c2f642319a4e)) (q (w 0xc745c288190462 0x2aca118c52f08f2 0x23241d9451d8b36 0x76a29fc60d0c3e) (w 0xb0401d8c1f0762 0x14bc25183271772 0x8c44d6831d08f2 0xf742cf42318bda))) (q (q (w 0x187c39843dd987a 0x402a44798c1a 0x151e5648a428a5f 0x22a9c8531709) (w 0x24aa2a9c553059e 0x22644648861154e 0x17b22abc60d0c3a 0x11e22afcb850622)) (q (w 0x27d42f64585806e 0x18745af85848b3f 0x17360a689708b0b 0x4f22f4c14f017d) (w 0x61c0538a7306d2 0x16ac52b87850a9a 0x1e0c28185330166 0x28b43e386b104a6)))))) (q (q (q (q (w 0x201c402880f13ce 0x16ba059c5810ad6 0x259209ecb370e12 0xecc3e685750f4e) (w 0x264013813d0b1e 0x15d40b186b0827b 0x232409e8b710766 0x2e1432a860d0c3e)) (q (w 0x279c2288a410c3a 0x1f1c0368b9f004e 0x203c500899b139e 0x1a34403880d100a) (w 0x4be066812e827b 0x4620c3c4f9173d 0x1aec22b8a290652 0x2962129c06d0b8a))) (q (q (w 0x19dc15484a30462 0x59c27382530c5a 0x6cc40986b10b62 0x78c29f80290aea) (w 0x2e1430385830b1e 0x201c4f3868b1482 0x61c464806d140e 0x26440787c70c1a)) (q (w 0x266c40289cf173e 0x4f4294868d101a 0xa9c150823a84a7 0xa41f78677071a) (w 0xb1c2d78ba509ce 0x155c5b883551772 0x18b429f8585076e 0x94c35c8b370d7a)))) (q (q (w 0x181c3068187173e 0x28043458a41170a 0x20144e7880713ce 0x266c036880f0f8e) (w 0x4f4294868d101a 0x94e0c98b60830f 0x1a3440289cf0d7a 0x14fc09e85290543)) (q (w 0x20144e788071482 0x2e7c406899b00da 0x13e43468a01166e 0x1a34406899b173e) (w 0x36c13d0a52 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12080971835),(2,3394471156330082484260),(3,92367500042293),(6,14647012050793696116740),(7,13825851550),(8,110513066680473),(9,25502294107),(10,9187325326054764462228),(11,981891931754954907),(12,136905305038960),(13,22951977033),(14,4259921471595009711509078536024762669326188548),(17,810740300024061992),(18,10403119255),(19,25636626511),(20,16644907227),(21,11363446580123690835993),(22,9445818437714434064537),(23,51176819439514443145693861434781466628),(27,210015244501039),(28,106664910119063),(29,959367338091905177),(30,1121523864859771033),(33,145140366901257),(35,11275534473),(36,13423018121),(37,75263491484806059574755481),(39,102816686727318),(40,66525151559718),(41,15906611389),(42,16711630906),(43,15089778950057228369924),(44,23019012146),(45,1747423596542001192),(46,11437233557519181594646),(47,8892389092256921264297),(48,414363605069635620),(49,136905372663977),(51,409867701956526121),(53,13691617436),(54,128650981515358),(57,188021790400537),(58,14942214005766452543494),(59,34154294474152943808544774),(60,1745107),(61,9445818434416838828184),(62,117111008960661),(63,69825095843902),(64,959378882964111529),(68,12080996517),(69,8117553797862075342996),(74,22952468571),(75,1121528813937402009),(76,210030746918959),(77,328793012723589145),(78,1589267),(79,14056842353321668034585),(80,52178243255081260601996605983754985491),(82,1966292),(84,8539127199441375223889179143438340),(87,64079857656643871738888343),(88,13020389525),(89,1697916989009920004),(90,13020389527),(91,124257028997271),(92,69825095778354),(93,129758010237125),(94,16711901396),(95,7748506307152592421012),(99,1243008891927830546),(100,6937351624200219044399788949897220),(101,106664775852181),(102,117111008731285),(103,117111008764053),(104,1058448729051619482),(105,136904768659609),(108,6789217068525009748120),(109,4746633558828592164752189201531032),(110,116558635663509),(111,8120729636),(113,855784545857093782),(114,990912328639266975),(115,8080633282069242790060),(120,103373414390132628451999768),(121,69826371223643),(123,16040935583),(124,616558521653239933277989830808),(125,136905304703000),(126,100066162573463),(127,126038486647647107031670825),(129,8117526774614708166811),(130,3394471156330082484244),(131,209463274078240),(132,128108004597946),(134,8080633281518480228505),(137,103373488123058029636821012),(141,1004413231178473630),(143,136905372664009),(144,70125113948518024255709337),(147,65591236323615140064993429),(148,1794259),(149,1085495618200887482),(150,65289853400927223680278678),(151,65289853445964868751638664),(152,8855500134100428767434),(155,1012662458075736554707487948806),(156,12765570287405265018909),(157,1022418282765156502),(158,128656350322797),(161,8117553796212875059357),(162,106665178538139),(164,106665178554523),(165,16108044488),(167,120409543893147),(168,12819284135),(169,13020618931),(170,12618473766408566849618),(172,1080961229026320552),(174,940862237918012993818287276036),(176,1657386792661655593),(178,1585329197550215197),(182,93699573259359712713261094),(184,1153025970560802971),(187,131956026703962),(190,1053964920902049951),(194,1932095923363119136),(195,128650981515289),(197,208914457518133),(198,231455721349158),(202,106395802717130598847291400),(204,98966449619093),(208,119857237680279),(209,65289410674559257953902742),(210,116560447733799),(211,9187356851252155957400),(218,1297054836638056472),(222,8707921670763829485747),(226,15384809760547429187619),(228,423388946467561504),(231,819738698890780713),(235,10773146265616138952741),(236,8634076146574323916987),(237,11544101029),(238,1080983770759151724),(239,42540346781861308219338571421272359081),(241,128657491075162),(242,74960263815616339657555988),(243,69122431924150784943908647102767726598),(244,196821104582697),(249,10846928735012546469922),(250,25234964606),(251,11678318759),(252,12215238823),(254,1040497),(255,206716306530329),(256,423388947876896821),(257,1053948978184806559),(260,10920724723454978629640),(262,7248248868),(263,7220805236920506040623262741954566),(264,819754098429468729),(265,131957099847791),(266,1080992569067528392),(267,873799494927712407),(270,9445651802879423676575),(271,12214591542),(272,66527634587684),(274,22013345809),(277,1121516718034165913),(280,128654135631929),(281,8707921672961711882405),(286,72542412176413472540459100),(288,1342104578082299938),(289,1342130966160039973),(291,14020939660391073857581),(293,819738703521849401),(297,544987236857798687),(300,8523751497),(303,945885326617211867331729629209),(307,113262516986030),(308,846779546229661850),(309,846779546229620895),(311,115463336817676664395079716),(313,8855491097760222806110),(314,6369414459848786694579663816376346),(315,67103463621890688830242968),(318,15906177189),(320,1121499123834806441),(321,1878061525001658410),(323,1243039128766054421),(324,13020356757),(325,71939277558301698440102082),(331,1369121227842879528),(332,1369155862660497452),(333,954863184681312297),(334,208931100917805),(335,72846340826355751168843929),(336,572023679438364703),(337,3984920108869878431818),(338,25504284717),(341,136903023509662),(349,486440442910097482),(351,3416141),(354,13020602547),(356,596758434229925215344109568175),(357,69823686492182),(358,210015244214319),(363,140754200363191),(368,25636626539),(369,572008835225968695),(370,8560118013149727498376),(371,13460015666024508049483804611218292740),(373,616566984133977235681877147800),(375,6936804533563976679592),(380,15168348338),(386,5050916749741872331117594202669208),(387,65305546098163960627262069445190795268),(391,112162468438180),(392,136905372639433),(395,129207314702514),(397,1058467972988494011),(413,846777347407683748),(415,1720444882952380439),(417,14630764627),(425,9187537010080792092840),(426,1585336893997047833),(427,69826371084310),(433,9187527991886756577440),(434,1116992771199557683),(435,1032474636417778668382061895696),(437,3252519),(438,11476992165),(440,1720568580225597471),(441,1414164371814653994),(443,52177918696914427649436388845980712978),(444,67103500542409780936212632),(445,1071985918628880557),(449,50583642382368),(460,14094609578827983323160),(466,188185324230183448801647394820),(470,12215214247),(471,1153058409375260853),(473,567654465922341185242793431433396506116100),(474,8117526774615043907737),(476,118477608298068373619736582),(477,1058467972988494019),(479,131954818146376),(484,34156249865056302080851974),(492,102266662355070),(494,633898146676459624566206472373),(495,328793012924915737),(497,8892402629995650343097),(498,15704399983),(499,1121499673456427156),(501,1121528809709158536),(502,117572131562575955409108998),(506,63477776521375401448801641810792480774),(511,579423041849166354041236054175),(512,7890768493845553163513100742295558),(513,71335294313369449834848382),(514,193522570059856),(516,6862999526923884249145),(517,1878102211831414891),(518,279798931323641768027426439172),(519,1153025970023932053),(522,67405768890801585246396594),(523,8154433775211216740500),(524,1062978719843999914),(528,227057674412063),(530,1459208065542299714),(535,74961518342881623808704693),(536,112163609419970),(537,6107504672),(538,208913383727149),(539,71335294344894647226482863),(540,846779546430947482),(541,188021387845654),(542,196821105074214),(544,69825297244233),(549,13423403202),(550,67103537305263849730162838),(551,132507192090782),(554,1540347634215796818),(556,11437553315291949621286),(558,208914793062453),(561,981853995583504457),(562,8892091821138087682073),(565,128655343591482),(566,8892186430823579590816),(568,71032730821593109370527930),(569,13020651699),(570,16040845470),(571,12080373812),(572,70726182188986430866571292),(574,12101392913613734617113),(577,2916357),(582,1121524964304314551),(586,51682550030374),(589,16107372568),(592,193520355352645),(593,128654135631912),(595,572007184414990389),(596,3468357225010996445209),(598,14228611241),(601,1121528814340055209),(603,1121528264315855017),(607,188021991727135),(608,188022797148227),(609,1657386792527847503),(612,1697923583932031017),(613,126038597197491223955095659),(616,27984953380),(618,900818890044325995),(619,8634062633576015929516),(620,77380144848956864285180080),(622,75263639117312591165358229),(624,8781708649257691013290),(628,258937625823242484991772593896565196514078413247528964),(630,1751945887061426180),(631,1477242805352472646),(632,202317723713613),(634,12396716465226540220488),(638,114912791199944),(639,1062978719441445059),(647,195717633581091),(648,210030746918991),(649,128653061890072),(650,927842690590482582),(653,13825990839),(654,1720563082667376671),(660,128656283115592),(661,8560194570494699405465),(662,196818151718935),(663,136901681381544),(673,14631469139),(675,170982581428279),(681,1121524957391052853),(684,115465402853033813606006815),(685,986405429537317021),(687,136904902778989),(694,918838790138970266),(695,3113037),(696,233653805088815),(707,8560262141533687939208),(712,4464364289959383040008),(716,405366852450582597),(718,1827034),(719,1053945129289850989),(736,23891640325),(740,1058466322244468931),(742,986392784549617823),(748,92362533806097),(749,235233695552968599099492401156),(751,986405430141468826),(752,918833841732690089),(754,1585336893124976672),(755,24025874499),(756,66196437130213049320521876),(758,15705210989),(759,1414162722144469018),(762,12986931216839401267231),(763,999919528095088794),(775,195720250826797),(776,7707630119709252583934787307225092),(777,7221151901542528647350972385730668),(779,25501802541),(780,14316384831183379365892),(786,16108069098),(787,8120844338),(788,7584055364),(791,196820165124143),(792,70124634342178756970676360),(796,13624737989),(797,178125917454405),(799,3383611),(800,7010609525906256240800),(802,1477242805083775001),(811,196819963682851),(813,128654538793125),(817,103366643867802),(822,8781708649257691111597),(823,8191340772507579359426),(824,8117553799512148492474),(826,16107159661),(828,112162736890010),(829,1153058408100339881),(830,990912327565435039),(832,28723265586),(842,210015244632155),(844,6863008542919232012345),(848,855786745887121574),(851,1071985917353828522),(857,12684451908),(866,14462751801482010001480),(867,1657386792527667248),(868,14499438098204019703812),(869,1657386792662171721),(870,14794631044877875544068),(871,9445579743636118282393),(872,14295916639),(873,1540276157235519513),(875,954863188641259577),(876,23891517517),(879,3547433),(880,8121098332),(882,3252489),(883,7379517383580169338937),(885,14610163604140780027908),(887,14942204997467551956996),(889,210015244607550),(890,119860995547231),(891,14610172612439680614406),(892,15532383713137105600547),(894,66527701729336),(895,8855509141298811019459),(896,23575750731575332442406918),(897,3252501),(899,508966137829752905),(901,3252503),(905,188022595706905),(906,3219781),(908,193138594917351635189179219972),(910,28253503538),(911,25501851693),(913,208914793062445),(914,3318049),(915,3514711),(916,3514715),(917,3383643),(919,9150395774467387613225),(921,21460130551753330342887428),(924,3449129),(927,27716534310),(928,3186987),(929,126951526156315762056364036),(931,38387453335714659312222246),(938,3449141),(939,8080646798915438813337),(940,8523497551),(942,3547445),(945,25502253147),(946,208922914488380),(947,3468303168071438483481),(953,8892186430823445373088),(954,3416379),(955,63478344985927295086000614549741420548),(957,3187007),(958,208914793455707),(961,3416411),(962,27985068082),(964,11363865418738669363250),(965,3252549),(966,106664910069911),(970,3449161),(971,8670825501939333480621),(972,3514697),(975,571995639542898713),(976,128656283131976),(978,8120631301),(981,3925083617061781419952412678152535570640846852),(982,25502253133),(984,231453506551830),(991,571997288810340393),(995,3514721),(996,8633932013241554550938),(998,14351918195407746891782),(999,1058466873409659034),(1000,3481957),(1005,7969898756287098986646),(1006,8080633281519486935193),(1008,58487938588842074040215266024526757892),(1009,3383659),(1010,3481963),(1012,6308782130),(1018,4685968450062046019646),(1019,128656686538949),(1020,27716632626),(1022,8523726921),(1023,8523702345),(1028,10805797016),(1029,9445854494549939224635),(1032,72845197051658138817970329),(1033,25501851677),(1036,136905372541081),(1037,128654940938292),(1041,752757008528485587979675664392),(1042,11363464597822077575204),(1051,995399983804268701),(1054,596758434229812626452198572204),(1055,828761849185239188),(1057,132507057873052),(1061,102816485318825),(1065,16712081577),(1071,16107601972),(1073,16107618358),(1075,1387141124581662761),(1081,116560313516069),(1082,131951596920856),(1083,11437355163505415086118),(1084,70125077064037075755761816),(1085,15906275493),(1086,8670969634171584471212),(1087,990912328840634522),(1088,195720250826793),(1089,131953610186806),(1091,59379802587186),(1093,508939197244416041),(1094,572016532612694076),(1095,871611341558253907437834272800),(1096,210561980096565),(1098,1603343596931948585),(1099,28253732937),(1101,584378729871419893029369389224),(1103,8043753310768959422660),(1105,981884784526180375),(1107,1076430136104435772),(1109,8117553796212875280533),(1111,484583194241328158460524240185552246194180),(1113,1010265461661490445447026245664),(1115,195728707903685),(1117,572017632124567612),(1121,10404224894390134603803),(1123,855784546461147305),(1125,8228076619823156813974),(1129,11437553315291882373142),(1131,1873567271356948535),(1137,136905372795063),(1192,508967238280806473),(1195,71032472495102539003814066),(1200,1071986469458452675),(1201,3121509),(1203,14462598659850004201478),(1205,1121513418693976233),(1206,267423460419366604382715117574),(1207,1720444884026351671),(1208,104466155479194),(1209,1616893433443926123),(1210,27716862022),(1211,1896077572711030825),(1212,12081004709),(1213,3383607),(1214,11437553315291949621270),(1215,28253757476),(1216,71032730776550515221758147),(1217,1062978719374139562),(1218,14351864145614343290884),(1220,277321540198485968529253335044),(1221,14499483139698522718212),(1222,1121496924677242941),(1223,210015244501071),(1224,11437260579666835947561),(1225,11437260579666835947545),(1226,846779546229530778),(1228,544759813722670512407171031194),(1229,3481959),(1230,74962034712087604405141596),(1231,10330460438842279403528),(1233,199018987479114),(1234,1630365194897940522),(1235,1080966177230815293),(1236,11437481256048577101871),(1237,3383655),(1238,136355146301549),(1239,1387141124581662756),(1241,1477224113386323976),(1242,25502294108),(1243,1121496924677259414),(1244,102816686710948),(1245,196835533275215),(1246,104465887043734),(1248,25502113852),(1249,3088753),(1250,140754200232119),(1252,14315177848892333588552),(1254,8121073737),(1255,3383679),(1256,121509659377820),(1257,136901748498596),(1258,3984766966688788135977),(1259,153825576292382106096405228882643965313030),(1260,960747860090075234451061276704),(1263,210015244476478),(1264,1414164371814653978),(1265,136904768684201),(1266,27985141820),(1267,3416445),(1268,66526627987512),(1269,14631469149),(1270,8117540287063797637315),(1271,3481897),(1272,1121500773102297238),(1273,69826370846758),(1274,117110539198617),(1275,210015244394575),(1276,69827109044280),(1278,227057674633295),(1279,23891681316),(1280,3449209),(1281,25703366706),(1283,3514649),(1284,7859159753297432445081),(1285,3416421),(1286,1540282754506612761),(1287,3416373),(1289,22951976982),(1290,72846488485888830205403332),(1291,22012305425),(1293,3137889),(1294,193520355352649),(1295,7010609527555859275943),(1296,8855256909480088027194),(1297,71939794188723605458084010),(1298,25636626494),(1300,193137688850243785514731831302),(1301,196826004176934),(1302,3383639),(1303,23891386441),(1304,1153025970023145505),(1305,3449175),(1307,69824491888702),(1308,180325209153544),(1309,27717001278),(1311,193134968324319696343904960528),(1313,210015244214327),(1314,71032767728592055201939643),(1315,2695289),(1316,3481929),(1317,8855256909476933795897),(1318,69827109306430),(1319,7181082669),(1320,3407993),(1321,52178243255081260602010120081843200026),(1322,131955623403612),(1324,84627500849882925092773908),(1326,107212988154007),(1327,999920078253891738),(1330,27807507708152436083597332),(1332,117570471175466436234625028),(1333,25502244956),(1334,188022797254729),(1335,8121057348),(1336,103365186948607773727916036),(1337,14315015698961427202052),(1338,1121513417351774365),(1341,1153058409979224233),(1342,25502244924),(1345,7010591510958058045590),(1346,11474127033020337799176),(1347,25636626542),(1348,196817279442985),(1349,210015244656747),(1350,23019225180),(1353,180324806451208),(1357,23891632164),(1358,14647124667723489001476),(1359,8121057316),(1361,24026013775),(1363,7707630109734470919033465816006660),(1364,193520221249616),(1365,1585329197416144969),(1370,1058466322647048375),(1371,12619032164378748715077),(1373,8707921672961711882412),(1374,69827109437496),(1376,227054654513205),(1377,3449191),(1379,3449143),(1381,1585329197550370889),(1382,196819963797545),(1383,2891897),(1385,69826169782310),(1387,69827109437534),(1388,72241988714110318246510746),(1389,195720317935657),(1392,855787295844262058),(1393,136904768684215),(1396,51683221012512),(1398,69827109462110),(1400,66527701991480),(1401,209465488818270),(1402,572017633064108124),(1409,188025011920969),(1410,208913383776309),(1417,23892107332),(1419,210562785706016),(1421,1067477920552427668),(1422,11363464596172608577555),(1423,60479448432713),(1425,180327490854980),(1426,3481969),(1428,70124486750212318741995656),(1434,202317723713616),(1435,28186492957),(1436,136905372663989),(1438,3449189),(1439,124258908332215),(1440,12685050021),(1444,8043757814362546061384),(1445,8376949631490457861455473792827396),(1446,129206912049330),(1448,8121057340),(1449,12986931216838931570757),(1453,188022797180950),(1454,210015244214303),(1455,210015244181535),(1456,66526762311702),(1458,121510733455532),(1459,11585127268431583174682),(1460,7969898771128894758983),(1461,269893900405549592242462785540),(1462,16108085471),(1463,1612388733432086598),(1464,210015244001311),(1469,1720444882952609847),(1470,828762948696866966),(1472,210015244607582),(1474,16108044397),(1477,13208922701355640225850),(1479,188181697009966716149051817988),(1481,188022797328454),(1482,188025011920966),(1484,846844682090460359467689254934),(1486,23891124265),(1487,15704506477),(1488,25501802525),(1489,195728774250564),(1491,122607761555607),(1493,8338932739496235008195),(1496,1630365194897940554),(1498,14630764637),(1499,89464975092337560468619289),(1500,128655075156022),(1501,819747501359702073),(1502,1540282754305286169),(1503,959367887847833757),(1504,229253677752355),(1507,1720507014755377246),(1508,11437260581316170539046),(1509,1785951),(1510,819754099503210553),(1512,188022797328406),(1514,207265324261417),(1516,188180185373013794954013704196),(1518,140754200207513),(1519,23623090193),(1521,1153058408100192409),(1522,21103076649220553042591711637287256068),(1523,1342104577746755623),(1525,1612358492768100393),(1526,855786745484386458),(1528,1153058408100200601),(1530,13691756731),(1532,229254281846834),(1535,4686017981958144327735),(1537,1153058409979240617),(1538,128657827389637),(1542,1121513418693992617),(1545,12986931206393436872736),(1546,1720568580225597519),(1547,118479416146543790858043398),(1549,23018913830),(1550,45084674670614),(1551,7859159753297432559769),(1553,1121528812863561912),(1560,25569148978),(1561,1121515067961442473),(1564,188022796804115),(1565,819754096684638265),(1566,13691756725),(1569,828761849184362533),(1571,1004406083547381919),(1572,66527701671977),(1574,117572721930475793989894150),(1576,10330428913095199105044),(1577,115463853326510728799469615),(1578,71939794188730202393526444),(1580,855786745685754026),(1581,990912328840544404),(1582,66527835914278),(1587,93696436745360302324047897),(1589,188025011920918),(1590,7140240112765926302170459165425686),(1593,195717969240100),(1594,4464440851153048338457),(1595,124258908332213),(1598,572007184616316981),(1599,3025545282055280410649),(1603,1121500773102297254),(1604,27985281115),(1605,193521361985568),(1607,878300893853974677),(1620,8121098276),(1621,196819762405417),(1624,122608030015637),(1628,16107044959),(1629,6715425583130636853306),(1634,14094393438491462590558),(1637,1117021358972141679),(1641,959370086871089305),(1643,230905965428798),(1644,846777347407757476),(1646,16643981407),(1647,1080992566852616244),(1652,8855274923878597517424),(1655,16107651130),(1656,131953879056552),(1657,1657386792662163504),(1666,16644964472),(1667,208923317321788),(1671,1826991),(1683,136905372663991),(1686,828762948898160788),(1698,25703596105),(1706,846777347407757460),(1707,100617462022292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f609e89cd0a51 0x204c40d859f08d5 0x2642c784791742 0x201c4f3861d173e) (w 0x20144e7880d1336 0x133c0c385130d1a 0x2e7a036c06d027a 0x140407f413d8b12)) (q (w 0xabc0e981e70f0a 0xc540708b5a81ff 0x181c60183050582 0xd4409e8b850d82) (w 0x2ee20c3c06d135a 0x4f40808187177a 0x2ec3ab41878886 0x144c0f180970a7a))) (q (q (w 0x181c53681870a06 0x1b44d685ed027a 0x174c0254187970a 0x25e3608be3012e) (w 0x7ac5dc8305190d 0x174c2e584a303c2 0x25c22183510c0e 0x1b44d685ed08a2)) (q (w 0x2cdc23c41e3970a 0x2e7c5af8027006e 0x20ac0f183af1772 0x61c3d98a331336) (w 0x26b409e86c10c3a 0x308a0c3cb8500da 0xd440c385290a72 0x17b403689ad170a)))) (q (q (q (w 0x1b42af89ac830f 0xf7c5ee851283c7 0x78c29481871036 0x27145dc80630946) (w 0x26b42f68b850d82 0x7841f5430580da 0x2e141ef87670946 0x144c0c3881b027a)) (q (w 0xc14221853d0092 0x14a403689ad0bda 0x306c29b436983c6 0x2a0c35080e103c2) (w 0xd1460183cb00f6 0x154c02a83691772 0x14a4182853d0886 0x17b40c3881b03c6))) (q (q (w 0x1b44d686c1027a 0xcf460f406d970a 0x172c13d85c4827b 0x78e2ba89e8830f) (w 0x140c2ca80e90a65 0x9ee29e8d2681d3 0xb82182c6c117b9 0x18f458f433d9052)) (q (w 0x15d410785071246 0x28bc356821f083e 0x22d450589e70b72 0x282c4404369910a) (w 0x248c1a88903067a 0x245a1d7c5391846 0x248a1b4c3af06d2 0x248a1b4c369067a))))) (q (q (q (q (w 0x14e431689170ffa 0xda447880630966 0x102a1b4c06d123a 0x2a1c26a88290582) (w 0x321a1d7c3450c7a 0x25cc2e543ef83ee 0x69c03e44578886 0x76c696845703c2)) (q (w 0xb041f783d305d6 0xd1403d83af127a 0xc1418888530d82 0xf2c350445786d2) (w 0x219c0f0805508d7 0x1f544d5875d0b96 0x244c440832b0f96 0x23b449e844308ae))) (q (q (w 0xd141828311075e 0x263448643af86d2 0x16ec56d86af038e 0x110c5a587cb102e) (w 0x24dc4aa88e70b12 0xebc44c88c910c2 0xc141b4831100da 0x23d43ff890086d3)) (q (w 0xc44429836911f6 0x20ac5af861086d3 0x26c47743af903a 0x115e481890711b6) (w 0x10d223cc17b0721 0xb0400a44358ad6 0x31c00480a0802b 0x1d2c2c584008143)))) (q (q (q (w 0x9c45c7829702ca 0x1f1c32c865f0492 0x13cc40f8821164a 0x9241388b8e82cb) (w 0x4b2124c6590cbe 0x277c4ac412d869e 0x128e0a689988803 0x15842b284db001d)) (q (w 0x2912134c4a304d2 0x159443f800f0cfa 0x2cfc18d814f01a2 0x128e16383170a1a) (w 0x1a45b68d0f18a9 0x143431c84310cde 0x16841a488ca899f 0xa242488ce906f2))) (q (q (w 0x6429288ab00fa 0xde60a9850d12b2 0x133c606835319d1 0xde6286895906f2) (w 0x14e462d8b1b0861 0xde42f986711156 0xde628681530d12 0x14341bc85b308e1)) (q (w 0x269c65c88ba86f3 0x2d341bd82c10c5a 0x1924173437b92b2 0x13140d881b31272) (w 0x8040e48c0d1176 0x2274487823d134e 0x3ec00c88cd10ca 0xd4a0e4c92d12b2)))))) (q (q (q (q (q (w 0x54c65c81c90bc2 0x2d942bb823f06f6 0x54e28683790ad2 0x72625185771569) (w 0x84c4ac415382a6 0x84e0758c6a8403 0x207c5128a1d154d 0x1f4c3e889cf0f8e)) (q (w 0xabc63f423d8f96 0x1b1a173c5030642 0x80214ac2950c36 0x1f4179420187ca) (w 0xd0c5e584a886f3 0xd2e1a5803c86f7 0x10741a8855b0995 0x2cf444a85b91226))) (q (q (w 0x182c36587f30fe2 0x9041b0867087cb 0x1d243d1847f0016 0x11ec377805709d6) (w 0x26940b08cf30cb2 0x282c3f187f11346 0x147c20e85b90f96 0x24041f2893d0a72)) (q (w 0x15d42b9850d096e 0x4c535894f0ad2 0x251c46a886d0402 0x2e4aa89590c16) (w 0x18240ee896b128d 0x58625b895512b2 0x18ea0eec6cb12b1 0x1964275859909d2)))) (q (q (q (w 0x15411481dd19e6 0x744203849913a6 0x2a6c5d181c70396 0x240430489a51762) (w 0x25544ac820102c2 0x2cf446a886d114a 0x207c3f28b25103a 0x58600588170e56)) (q (w 0x256400589771039 0x7460b0891312aa 0x12dc15783430ff1 0x24044a38c0d1246) (w 0x244c005881703a2 0x77449e416182c2 0x207c592820102c2 0x25544ac860b0016))) (q (q (w 0xf5c1ea800e8017 0x7ac60e4161871a 0x248c0e8c0eb0886 0x77433f809a83bb) (w 0x334290409b9246 0xd2c36085dc83bb 0x2882114c94717c6 0x251c02583d906c2)) (q (w 0x12e4a383050452 0x2b8a114cd270135 0x25644458cbb0bba 0x23b419582cf0452) (w 0x906480893d0096 0x18540e987d30b75 0xf543cc864487ab 0x27438c43d592b2))))) (q (q (q (q (w 0x15a42d985cb032a 0x1f2c2518b3f1356 0x143456d809b07b2 0xcac16788d510da) (w 0x28e43e38a070886 0x23b402087991526 0x65649e89010096 0x6545e583430a61)) (q (w 0x656393893d0886 0x3842d985190bd1 0x140459f82c70946 0x29b41ec8537129e) (w 0x23b45de89230036 0x24f4221893d0096 0x6f44c185e887af 0x15406080e1046a))) (q (q (w 0x18408c811704ee 0x1b445e585a30b4e 0x65430383d70afe 0x1c9c230845f083a) (w 0xb3c0208a070f32 0x74c22182410656 0x24f4480804b11da 0x187430f898880c3)) (q (w 0xac56d819584da 0x1cf43ad820b040e 0xf5432a80610fa6 0x10446a886d03a6) (w 0x12c476832b127a 0xedc51840619202 0xabc4c9811705b2 0xa44360836901d6)))) (q (q (q (w 0x281c36f875d0416 0x1f2c3e987d512f6 0x2c4aa81d31102 0xcac49e804100c2) (w 0x251c480804b11da 0x146424284ba80c3 0xf74175801500d6 0x146c1e988430c9a)) (q (w 0x8a403d83ef06d2 0x2564273841d0d82 0x104322846108be 0x251c53a82fb0886) (w 0x23b404d82c106a2 0x244c480893d0096 0x69c10b401580c2 0x26ac51581e1136e))) (q (q (w 0xd4404d80150f22 0x12c47680611226 0x2df200ac901127a 0x85a025c2c106a2) (w 0xd441e9804b14ba 0xc441a9800a8097 0x18600a80bd0a1a 0x253c188801312b1)) (q (w 0x284c3d789e7015e 0x27c40708061129e 0xd4400a82c10096 0x2f2c04f80128097) (w 0x16cc058407b929e 0x31dc16183e704d2 0x1ab402a83970ad2 0xc9404f896d0d5e))))))) (q (q (q (q (q (q (w 0x9f4201409b83d6 0x42443e83a713a6 0x1ec286809b0afe 0x1a944ac800b0c2a) (w 0xd4446a88a50622 0xc940f589470a72 0x2404476804b1246 0x18bc064404b802a)) (q (w 0x1ee4d5897b145a 0x10744a787dd0179 0x1f2c40b85b90ec6 0xae43fc409b8c2a) (w 0x1ec25f80ed0e66 0x21b44bd8877145a 0x8ac1a1407b91aa 0x29c204fc7f9128e))) (q (q (w 0x2354436807b05fa 0x20644ac809f145a 0x83c09b87a280f7 0x12640558b3d0902) (w 0xaec2a68629103a 0x253c5e58bb50026 0x18dc03d892300c2 0x172c2e38447088a)) (q (w 0x178c48088d5114a 0x27c33f872b1356 0x2c4ac86150136 0x1ee00a804b1032) (w 0x1844db8095129d 0x1ec0f081eb1246 0x20644ac809b145a 0x12e00a89010096)))) (q (q (q (w 0x1a22030c97f1039 0x184009407b88e6 0x1540e48cba8027 0x1f444a7881f0316) (w 0x74c30a89ff0026 0x47c00589591202 0x12c48989470a72 0x160c4a54015802a)) (q (w 0x59c08c404b83fa 0x124c05f406182c6 0x4a40bf817b0286 0x26e5da86b0812b) (w 0x27e34689c30cbd 0x2ae07285a10ab9 0x9243c585a3156d 0x1032057c5730dd6))) (q (q (w 0x1094260858b0ae2 0x229437582490f16 0x114459288d510da 0x9c402d40c983f6) (w 0x128404f858b07da 0x16e4064849d09e2 0x7540fd8b25114a 0x16e46a8615153e)) (q (w 0x3261d185750d69 0x2a7c0e9805b1201 0x244c0648a0b12b6 0x201c4ac861513ce) (w 0x1f1c4028a2d101a 0x27a02dc1f5101e 0x130c2d187cd0526 0x109427684c10226))))) (q (q (q (q (w 0x3043c583310396 0x149453986eb015e 0x15a42ba8573049e 0x1f7447686e10d5e) (w 0x229465485b9083a 0x253c28688d510da 0x16c22886150ec6 0x20345928a0b12b6)) (q (w 0x203c5038805145a 0x25640fa880713ce 0x1434505861280b7 0x201c4f38763129e) (w 0x18540fa895b00b6 0x28bc124409f92b2 0x244c0648ca91892 0x16c49e84f3013e))) (q (q (w 0x18544ad88d510da 0x2c9440389e71416 0x251c4ac81f5101a 0x27e1608cd880b7) (w 0x2652057c53b0259 0x30142b240c9829a 0x2402084c12903b2 0x52089c923064e)) (q (w 0x2d3403e411790a6 0x4b6542805c823f 0x4de2148c8f0a45 0x18d4383858b13ad) (w 0x50e27989510c6e 0x24f40d3c5391865 0x229446a835b0286 0x8fc00a81fb0ad2)))) (q (q (q (w 0x25644a3861516ca 0x16245ef4143822e 0x6f6348880f0f8e 0x22c45e8a47142d) (w 0x15a40de832f1152 0x279c1cd88d50d62 0x140c3c2408b9182 0x22e158808b118a)) (q (w 0x9d20dec4ff0199 0x23142a48a9d0e8a 0x1b42b48785037a 0x62c3588a7d0c0e) (w 0x21c441c877513ce 0x13416f81cd1182 0x30416d832f1152 0x283c1cd82b10116))) (q (q (w 0x14f419088a8809b 0x1c6018063116a 0x2352003c6c111aa 0x279c22e408b83fa) (w 0x14e443c41bd919a 0x174c1ad82a90a7a 0x71c2ec81d980c6 0x283c0de8007135e)) (q (w 0x1e460804d11a2 0x1a94290831d0f11 0x279c4f58b04809b 0x1bc09f41bd817a) (w 0xdcc4d78b1d0486 0x247c5b383bd0642 0x1b340a987490e36 0x27042ba894b0dde)))))) (q (q (q (q (q (w 0x29f468380fb10ca 0x1ac4252845d0c2e 0x283c4f3839b0316 0x7d60de80070eea) (w 0x1bc1e0822d06e5 0x1c6c13a809d027e 0x73437786cd0e92 0x1c3ba82b10042)) (q (w 0x178c2528ba11382 0x1ac42b484ff0c2e 0x279c0c586070736 0x138c11c86a6813b) (w 0xb2433780690156 0x2ec29c84310c72 0xb7c06085250a42 0xd8428684ff013a))) (q (q (w 0x7d40de8a0f0562 0xe6c35885690c0e 0x2764f3818b00da 0xcac48d8c0311f1) (w 0x209416f80a10642 0x1dd4507839b0562 0x74c0ec88f88143 0x1d2438280a1038e)) (q (w 0x217437786cd0d82 0x6f40038617013a 0x12945d089c103ea 0x1b42f1839b0d62) (w 0x76204ec9e70316 0x5423289af038e 0x2562050c53d11da 0x283c4f380a108ba)))) (q (q (q (w 0x22dc02640a1813a 0x2f428680a10a3e 0x283c505839b0562 0x26a026c09d0286) (w 0x13404e89e70736 0x27612183728137 0x1b32050c2b10f09 0x129400387050c2e)) (q (w 0x279c1cd86b10316 0x158443f85a08157 0x152409f894d0306 0x25142808569026a) (w 0x173a0dec6cd0e36 0x9c223882b1586 0x9d45f281c30c8e 0x1d240de83750bde))) (q (q (w 0x22844ad86170dde 0x28c05580c7065e 0x1dd403685e30142 0x7c412809b000e) (w 0x1ac40b4818b094a 0xac41cd82df13ce 0xe4007401f941e 0x1bc0c7809c8073)) (q (w 0x29f413a80ad027e 0x1b3438d87750562 0x1c01086ef0e92 0x9441cd86b1094a) (w 0x1be00f89e70316 0xdcc4f081bf0a92 0xe6c358801f0eea 0x279c409409d93ce))))) (q (q (q (q (w 0x240df83768143 0x1c6c3c2809d00de 0x1ac412884a50d9a 0xe6c15889c10316) (w 0x84003877513ce 0x77a003c0a1003e 0x1cc2ed4009851e 0x174369843b141a)) (q (w 0x3ac190897b145a 0x50c62d401f8886 0x118420e810f06f6 0x3044ac84f308b6) (w 0x12cc00483f88043 0xe5c01086c10552 0x1d4c3c882dd05b2 0x11442218541003e))) (q (q (w 0xd6c157886d11aa 0x24f44768321002a 0x2649189470a72 0x1764a78bb51555) (w 0x1594134849308e5 0x50c2868c5b0332 0xe5c1cd893100ba 0x13cc22d841d05b6)) (q (w 0x7644ac800b0042 0xc8415782cf002a 0x248c0e3844311da 0x1f043a987910012) (w 0x235429c893d003e 0x26476892310da 0x13bc59e816513fd 0x26c0c58793103a)))) (q (q (q (w 0x118c0a184a31262 0x21b445288d50c2a 0x2564221801503f6 0x251c0058539127a) (w 0x39c58d84ce8043 0xc5c245868900fa 0x118c0a1850d0946 0xb0404080690c2a)) (q (w 0x14e449e80211226 0x251c0058959002a 0xb1424580808043 0x17628683bb0aba) (w 0x282c592824913fd 0x1ebc3d985730aea 0x1742bf8a0d0e0e 0x244c30a84630286))) (q (q (w 0x13cc01089230012 0x21b446a89590016 0x14f4476801503f6 0x264a38539127a) (w 0xfac259828d03bd 0xd6c00486c10552 0x14e429e8049002a 0x175c4f14009928e)) (q (w 0x2c8c49e80150012 0x10742dc87d30f32 0x240a1850d0a3e 0x45c4ac8615128e) (w 0x1e1c53489228013 0x101c31d81c1181a 0xa8c4438629127a 0xd0c2318bcb0026)))))))) (q (q (q (q (q (q (q (w 0x1854004894f176a 0x251c00a886d114a 0x26e2004c11712b2 0x1c528400b869a) (w 0x5644785aa8027 0x2c4a010c2c11aa9 0x252a02ec525083a 0x10a4291406f972a)) (q (w 0x26e2c4800880e7 0x74c048808d0409 0x2860b881a0813b 0x582051c06d15e1) (w 0x321c0fb8087050a 0x1cfc3c840878586 0x784055ca170886 0xb5c2e888bd190e))) (q (q (w 0x15fc09540ad8d82 0x2e5407088c50a6e 0x1e440f08a2d136e 0x235450b80ab0886) (w 0x174445e80ad0796 0x22f2056c6c105ae 0x2b445a81eb0156 0x2f42a184a88157)) (q (w 0x22a429c88d50b12 0x23c04988191846 0x2b445a80ab06a2 0x3ac0f5812c8157) (w 0x238c45481cf116a 0x23404785d11032 0x23418f8208815b 0x78404e408d8122)))) (q (q (q (w 0x22d41a283cb0d42 0x1c36f88b9011a 0x2ac45887930f36 0x2ac45880ad044a) (w 0x23404588cc811b 0x162456785ae8117 0x23646a808f0126 0x2352045c08b11a2)) (q (w 0xd6440840918b12 0x7f4466409d8552 0x14f404588ad00c6 0x230446a808d11a2) (w 0x303446040639152 0x15ac45a8383117a 0x24c28180910952 0x234404588ad011e))) (q (q (w 0x2332031c063011a 0x2a1c31686330966 0x2445ef87c1139e 0x2f446a808b115a) (w 0x2344688063118a 0x22942c4853680c7 0xd42e587df0e4e 0x1eba018c0330062)) (q (w 0x30c4358403393ca 0x23e429385030ad2 0x30f415b810d085a 0xbd4479839704c6) (w 0x14ec06b89f519a6 0x23da01ac011069e 0x4447880350022 0x1ce06b8072806b))))) (q (q (q (q (w 0x23dc045c2c50d0e 0x23da01ac011006a 0xd600880350a76 0xb14343853b00e5) (w 0xd419380739232 0x23e14d8034811b 0x38448d80331425 0xec41cb80af021a)) (q (w 0x2702019c035064e 0x246c0d78569020e 0x434019821f0a4e 0xec404780d7085a) (w 0xd41938397187a 0x23e66989188067 0xd4193808d0066 0xcc29d89188067))) (q (q (w 0x23a019c035064e 0xcc4f4839700e6 0xed4286891a806b 0xd42b4856b1232) (w 0x1ce0458cd2806b 0x10b4293856913d1 0x35c0398397187a 0xfd2045c0330a76)) (q (w 0x2360188037166e 0x273c3e386bd078a 0x1a44402880f1402 0x251c0808bcb13d6) (w 0x22e01a80330116 0x273c21085890119 0x28044028569011f 0x246348880f0f8e)))) (q (q (q (w 0x53c08d84270b91 0x3244ab838f0636 0x1af449383b70586 0x273c04885891486) (w 0x158a048c691100a 0x2ffc1ba857f026a 0x15a449382b7077a 0x23c34888070eea)) (q (w 0xe5c61e83a70916 0x1f1c50088050122 0x23a048c691101e 0x203c3e388051402) (w 0xc0c299408f8d22 0x273c33f8589144a 0x1c044ec4093945a 0x15d42b98643189a))) (q (q (w 0x314c5458589157a 0x23c4a08b5f0126 0x273c4bd87c70122 0x251c3488805101e) (w 0xd4019810108a2 0xce03180310116 0x14ec08683b100e5 0x562019c08b0066)) (q (w 0xb8c490403584fe 0x24ba045c95b125e 0xe9c135408f86ca 0xc940fe88fc8123) (w 0xc403183c88127 0x2b60318a728157 0x1baa057c0631315 0x18c02b40c780c6)))))) (q (q (q (q (q (w 0x32603186ee80af 0x1d2073c0630d99 0x1f3203ac03100c6 0x1bda083c0630062) (w 0x259a086c03100c6 0x2612087c03100c6 0xc400641178062 0x46e01886c8801b)) (q (w 0x1032095c0310eed 0xc4380412d8062 0xc4031801c826b 0x18c0188be4803b) (w 0xc40318c16827f 0x18c01888ae82b3 0xc4031807682c3 0x596031873280ef))) (q (q (w 0x1d0a0b4c0630c31 0xc43f0417180c6 0x18c0188b4a8317 0x6fe0188a9c837b) (w 0x31320e0c06316d5 0xee20e1c03100c6 0x1eaa0e7c0630062 0x18c1b341d98062)) (q (w 0x7d603183a483bf 0x8160318031154d 0x28fa104c03109d9 0x18c0ae420f80c6) (w 0xbe031802e82bb 0x85e03180310765 0x89601880631451 0x79a054c0630151)))) (q (q (q (w 0xc418341e78062 0x18c1d7422980c6 0xc407f422d8062 0x656031819481ff) (w 0xc603180310479 0x2f6211cc0630491 0x18c00f423d80c6 0x3ac192830a803f)) (q (w 0x152c5bd815c80c7 0x1eec40e882b0a9a 0x241c0e888da82bb 0x906281890a83a3) (w 0x266c2598a8911f1 0x2ef43fe87b30c5a 0x24d404b844311ca 0x20a4389808c8493))) (q (q (w 0x1c741e287af0f86 0x2e628180b90f0a 0x2e2046c7c50119 0x1d1a05cc2af0ad6) (w 0x62c1e189a903e2 0x1f1c63384350d62 0x20a44178ac713ce 0x94619082af1056)) (q (w 0x2f3447f872f1241 0x4a40a7856484c7 0x311c2438bf484d3 0x14345b2823b01ca) (w 0x254035423b8106 0x5341c78bed0916 0xffc0d58202812b 0x392101c50d010a))))) (q (q (q (q (w 0x6ac0d48415012a 0x25610184730a1a 0x2542fb83cf17d9 0x1ab204ac14d08e6) (w 0x8d42b6420380da 0x124c07285df16ca 0xf3c04a814d0a1a 0x244407f88fe84ef)) (q (w 0x1b4578895b1242 0x19dc27e81370fb6 0x143436180290caa 0x1b0409b814a81ff) (w 0x143407b80ff06ba 0x267207fc31d010a 0x6a407f40a38146 0x28a07fc19f07ee))) (q (q (w 0x28e18e854506b2 0x11a423380f70ced 0x1a6c20d86c30146 0xfdc07f85690a2e) (w 0x15b412d8255043a 0x15dc2aa823f0752 0x14342b48b650af2 0x20c3e486850b9a)) (q (w 0x5f40cf83cf029a 0x323a051c09504ee 0x15b40328255024e 0x149428f823b17ea) (w 0x28c0728109090e 0x2540a6850d033e 0x25613b83cf0b9a 0x2dc091811d0a45)))) (q (q (q (w 0xb1c34281ad07ee 0x1fdc1d480830f92 0x9dc042850d0ace 0x15dc2b685f704aa) (w 0xf3c0a6809514be 0x1a4466e85aa8147 0x20744108a010f8e 0x13640a540e58406)) (q (w 0xfcc07285390d3a 0x52a07bc1af063a 0x42636080ff8a72 0x254c48683231239) (w 0x98c1d6821a823b 0xfe408480e50052 0x6bc0dc80db01ee 0x96c12a80890146))) (q (q (w 0x15a42bb83a90ada 0x2541638a5f0bee 0xf3c2e682770f92 0x602014c14d0106) (w 0x1f4290409581aa 0x36e160813c8147 0x7ca072c5750b55 0x316207bc10d06d6)) (q (w 0x26d44a541098586 0x49e12c80088247 0x2d2461941379296 0x2b2a09ec68b126a) (w 0x252c1ad813d1796 0x24fc09188210f8e 0x5f61af803c8247 0x4da091c6c10245))))))) (q (q (q (q (q (q (w 0x48c33d893510a6 0xd6c09e4123927e 0x4de4a5800904b2 0x824056413d8d82) (w 0x2f2c1248176833f 0x16dc11c41778012 0xabc62882dd0366 0x1e429241a98642)) (q (w 0x6a410ec0c103e7 0x1e4436c8b23083a 0x1f2c3f787530e1e 0x214c4a584f3003e) (w 0x15a40fd885d1236 0x4f433d89350246 0x300c09b41239216 0x4da091c13d0246))) (q (q (w 0x48e09e812314f6 0x23940be85d3026d 0x238a091c93f0246 0x7f400441378ba2) (w 0x2a1c4cf8160827b 0x1cf45058a07144a 0x2bc3a688230e6e 0x20ac30b8ba10ade)) (q (w 0x24d4020885d103a 0x23e419581d30622 0x1b045ee88e50246 0x2449f813d1296) (w 0xac0ca8ada82c3 0x1ce43aa82070416 0x74c1958161167a 0x2f74472804110ba)))) (q (q (q (w 0x24d409188f90d82 0x24fc09e894b0622 0x246c1e5808682c3 0x58448583a702ee) (w 0x252c49f81230622 0x2a466b4087827a 0x28bc4098a93027e 0xc440b8791173a)) (q (w 0x1042218441037a 0x217418889351796 0x23e40438055127e 0x2409e894b0246) (w 0x239429e8b388063 0x4f44a5893f0062 0x48c04380550002 0xf2c05086628063))) (q (q (w 0x226a043c345009e 0x187c0f340a1854e 0xc7c16c89d5141e 0x2532091c1d3055e) (w 0x4ba0b0c0310d1a 0xd1c2c384290f1a 0x3d40d1412f808a 0x4bc172800e81eb)) (q (w 0x4320bbc045068e 0x3243a8417d8e16 0x193c2ff41958532 0x14820d1c1f9075a) (w 0x64c11241a98d06 0x81e1a78a0883f3 0xd4a105c3010b95 0x7da11cc0bd0a1a))))) (q (q (q (q (w 0x11ac1e583a9143e 0x8fe2a3897c8477 0x9264fb81071391 0x2dea12ac149071d) (w 0x4fa12dc583162e 0x2bcc1014277873e 0x63c112427d8402 0x1af401b80270a9a)) (q (w 0x160c13fc9cf0e56 0x68406881f6850b 0x21c18a83130756 0x892043c3450796) (w 0x170c5de40d1806e 0x7de18280bc8343 0xa461fb866b07f5 0x1f1c40289cf06e1))) (q (q (w 0xd643674293901e 0x4bc14f800e8533 0x4ac24f81c0825f 0x2cdc2d486ad0d62) (w 0x7063e2881d1056 0x218a14fcbdd1231 0x248a14fc29f0d82 0x69c48f891704b2)) (q (w 0xa8e48c835b10a6 0x64c2b4821d0221 0x2894083835516e2 0x2a420e882b02e2) (w 0x1e445ce8a9308fa 0x19243e587c10e1e 0x26c3fe81bd0882 0x237442680410886)))) (q (q (q (w 0x246415188f1053e 0x2a418889168153 0x2a649189191106 0x4462e5818701ed) (w 0x87650082930119 0x1f1c1498c150449 0x1e4051429f901e 0x7f60fe894e8147)) (q (w 0xa8e2dd82d50d5d 0x9c5b0803703f1 0x273c4a78bcb144a 0x1a344038805000e) (w 0x7e6018894d126a 0x4ba07ac1b901e9 0x5da097c53b0baa 0x77a0bbc53b01ea))) (q (q (w 0x29bc654880703aa 0x4bc4a586150d1a 0x7e4228853b01ea 0xc448d890b129a) (w 0xcbc47c88e5127e 0x2534485832d0646 0x71c65440f58062 0xc74018894d1372)) (q (w 0x71c2dd412f81ea 0x279c35783970676 0x1a3430a88071416 0x4447283291236) (w 0x6e6018894d01ea 0x2d740efc511042d 0xa9e409871f03f3 0x20144f3899b139e)))))) (q (q (q (q (q (w 0xaee40382b9901a 0xc44a6885d0d1a 0xe3c404846c8593 0xb2449483a70796) (w 0xb040dc894b129e 0x4447283291236 0x6e607a8031129a 0x11b44b8819b01b1)) (q (w 0xb2449483a70796 0xc7407a82c1129e 0x1abc30f80e68593 0x24a41cb876f1026) (w 0x4044fa8c1f0666 0xbec0fd82cf10ba 0xc741608a2f13ce 0x253434688071416))) (q (q (w 0x3d40dc89350062 0x9c414b42c98592 0x13cc30a8b350d8e 0x1c8c24b80c90ea2) (w 0x4bc49480811026 0x201c40689e7164a 0xb04164894b0d1a 0x7ec018894d10ba)) (q (w 0x4be0dc893501ea 0x20144e78a43129d 0x23944fa89290d1a 0x2534097891b0652) (w 0x4be49f803101ea 0x35e47280d71aad 0xcc4193891b127e 0xc44a6812f11f2)))) (q (q (q (w 0x27b405140f581ea 0x123c30140a380f2 0x45407083190a36 0x203c4a48a070b66) (w 0x31d40ff822103c2 0x253419c80f50082 0x67428a41158062 0xb0428d83f701b2)) (q (w 0x11244c0412f8672 0x9744a485b3025e 0x40407a81db0442 0x1e40e38031129a) (w 0x676176807d0852 0x1ac4216856903e5 0x6740108397187a 0x3d4348880713ce))) (q (q (w 0x252a0cec031129a 0x1b430a8489142a 0x1ac42b4807d0c0e 0xc3c1cb842d0d5e) (w 0xb040ce82f11a5a 0x1a4440389e70672 0x676018894d01ea 0x1af435c825f0409)) (q (w 0x1ac408c85a5129e 0xe5c49480c1092e 0xbc44dc8d2d061e 0x279c19c82c110ba) (w 0x273c4068a49100e 0x1a444078a07100a 0x104018894d01ea 0x281c03081e28233))))) (q (q (q (q (w 0x652030c691101e 0x21742dd824d0c2a 0x3d434888071416 0x9b40e38031129a) (w 0x20344f78bb7092e 0x71c2c880610d22 0x67449a80410232 0xc44a680f511f2)) (q (w 0x30408a807c80c3 0x1ac010836d04ca 0x4640e38061187a 0x2efc47c819d126a) (w 0x8606b83390582 0x280442e89eb0381 0xc44a680f50d22 0x35e30e80ae80c3))) (q (q (w 0x246c47288a31731 0x4661e68266822b 0x1bcc5c081970449 0x656655851117d6) (w 0xa3c0d584e3001d 0x67638f8216832f 0x3d401889f91299 0x6e64fa893e8357)) (q (w 0x6e40c180d90ee5 0x8144948225074e 0xedc010894b0ae6 0x18457681c1006e) (w 0x253c5e581ab004e 0x201450089e7139e 0xb3c42e8161100e 0xce417d8031129a)))) (q (q (q (w 0x68408a40218582 0x18449489f511ca 0xb3c5e58abd1486 0x28b44bd89cf1236) (w 0x3d40108691100a 0x864a78031129a 0xbdc179834d03b5 0x31b2030c3a70586)) (q (w 0x2dc43d486bd0326 0x185c10b80af0b1e 0x1f1c5d080270ade 0x203c4f3899b139e) (w 0x584403880d100a 0x242c42e81fd129e 0x86018894d0042 0xc6096823d0b5d))) (q (q (w 0x3d634882bf100d 0x3208ac2b50019 0x1284212412d839a 0x60e64587ac82c3) (w 0x256a0d0c0af0d89 0x15449741ab8012 0x147c26e85248373 0x6260c4822483b7)) (q (w 0xb1c04386c10149 0x78e05e848d095a 0x242b5858304f9 0xe5c05a866283e7) (w 0x2d3413f88170d62 0xbec1b0827d0a06 0x13c00481e3058e 0x24025856b068a))))))))) (q (q (q (q (q (q (q (q (w 0x1b04043404f8042 0xbec027885306d2 0x772027c1e3058e 0x92043c0790a7a) (w 0xc543e484b703ee 0xa041a4804f058e 0x7762cc85be816b 0x85205ac3cb0169)) (q (w 0x16d452e834b04f6 0x143434480290276 0x2d402782c703c6 0x14e411d84d68277) (w 0x13c16381e30276 0x13c0e48345016a 0x1a14336404f83c6 0x2fd411a81970726))) (q (q (w 0x12442bb8b650ace 0x2d628681190f9e 0x2d341d3807d07cd 0x13dc145413b8586) (w 0xb9c24d41978622 0x16740e4c19710be 0xedc06780cd00d6 0x105c04340cf8042)) (q (w 0x78e03c80fd0a7a 0x227c099846f0861 0xd7429e803d0376 0x2fc0f1806b01fa) (w 0x8d42fd85f9019e 0x4ec239807b0726 0x2d41e7811900f2 0x3ca01ec04f0152)))) (q (q (q (w 0x1814301862d0c0e 0x2d342d9848f070a 0x2408c80b50042 0x7242b588a6819f) (w 0xf6c5f884850b3a 0xf41cb83e117ea 0x2a408c8009019e 0x2d401083b7009e)) (q (w 0x140c448403d8276 0x1934025885f0d7e 0x2401083b70c5a 0x2463e885e8097) (w 0x18044e88524816b 0x214c42186a70142 0xf9c02580b50622 0xedc02780a90232))) (q (q (w 0x514058838906fa 0x2d340a7802100f2 0x1a9a01ec03d070e 0x1e429085250a72) (w 0x12c41b857a8097 0x12ac30040a1807a 0x12c05080b58972 0x20dc05a857a8097)) (q (w 0x66423c40a1807a 0x104c28f853d191e 0x1a1416184730c0a 0x284025803d00f2) (w 0x2d3405883948143 0x12e01e804b0142 0x2865a6814f0729 0x28434284e108e5))))) (q (q (q (q (w 0xc5a025c03d0096 0x136c43f82690716 0xa443e8b65001e 0x1392014c237046a) (w 0x12bc050c44b0b3a 0xa40d485250a72 0x8dc0a4800f0bf6 0x12c11a814500d6)) (q (w 0xbe403c8b4d0162 0x148c29c80a0816b 0x3c05a84b50962 0x514058814900d6) (w 0x2d340148237046a 0x12c17c85fb00f2 0x1e40f180be8143 0x126c1578a64816b))) (q (q (w 0x3342ce819710be 0x21405a80c100fa 0x17ec5a6804f0152 0x1ac2b4839705f2) (w 0x8d4050838f02fe 0x21601e804b0052 0x2d61f483f10d45 0x146405a859d0359)) (q (w 0x2841c78b4d0512 0x214155803d0052 0x14ca042c04b046e 0x166157850300b2) (w 0x212412087b102b9 0xf4054897100b2 0x2404d804f0042 0x21405f80e100b3)))) (q (q (q (w 0x2d3402580290ad2 0x162042c0a100f2 0x28407080598ad6 0x2d602580290042) (w 0x236a02cc0590041 0x16405cc0eb0172 0x2d405f807d0012 0x21c05080790152)) (q (w 0x840278b4d010a 0x16604d804b0052 0x1b0420786690d3d 0x10ac37f896100d6) (w 0x12e425585fc810b 0xd8a050c51f113e 0x14840bc869f0cd2 0x2584042806b0d82))) (q (q (w 0x216050842b0dfe 0x55451987c50809 0x3c27284e70a06 0x10440358181036e) (w 0x8dc21585170826 0x13c004838b0042 0x14f429c859d0136 0x1a14239837f010a)) (q (w 0x12c11a802900b2 0x552050c03d00f2 0x181c05ac503151a 0x14f429c809b0042) (w 0xa4239837f010a 0x164342804b046a 0x2842928569009e 0xaaa060c03d00f2)))))) (q (q (q (q (q (w 0x1224247806b089a 0x28429280c10bfa 0x2dc2ce838b046e 0x11cc1bf80850a7a) (w 0x1e402582350052 0x13c02c8685007a 0x181c2b580b48143 0x6b4007848f0bfa)) (q (w 0x2dc0508c8f02ea 0x167404285390a7a 0x8d403c804f0136 0xf40148021046e) (w 0xdfc23982c30d0a 0x12e02580590716 0x1662398ad900f5 0x260a042c0b906ad))) (q (q (w 0x280c35c40298052 0x26c31680090a06 0xa40108b4d055a 0x28601e804b00b2) (w 0x149428f817b09b9 0x2d4215856c816b 0x2842f8839100a6 0xf402c8b4d0586)) (q (w 0x113c31540538096 0x12c02980650282 0x19634d83f680b3 0xff2050c4750635) (w 0xf429e880900ca 0x1965a680530702 0xd8c0cd80a1002d 0x1942908c8f01a6)))) (q (q (q (w 0x10ac02c806b04c2 0xe04161804b007a 0x137202cc053169a 0x164292851f02de) (w 0x1665a682c300a6 0x26c2bd8af50285 0x16441b84b90ad2 0x12c316803d0c0e)) (q (w 0x1660298b4d0716 0xa4161857b03b5 0x16430184130912 0x14c5a6838b0b66) (w 0xa441b81028053 0xe2c02c86030826 0x14c01e8b4d0b66 0x2a404280088053))) (q (q (w 0x2f2c010804f0c5a 0x21c029814f0096 0x10c403480610052 0x2c429281a90a72) (w 0x166029802900f6 0xe5c0048bcb1175 0x17e41c680590ad2 0xa4239807b029e)) (q (w 0x12c316803d00a6 0x5c065402980f2 0x10e404880dd02de 0xe9c4e983e706da) (w 0xa425680bd0586 0xf66448828802f 0x10941178251006d 0x45c3c781c5005e))))) (q (q (q (q (w 0x142c05680570e82 0x2fe43c285bd0ade 0x79c50589e7141e 0x1bd409183a30742) (w 0xabc18f80770012 0x69400b890910e6 0x27ac42c84ad11ee 0x178c02780a906c2)) (q (w 0x5e01480bd0042 0x7ca014c77d1285 0x1ebc00d404b802e 0x16609280d880a7) (w 0x19600b80ff0149 0x8405d8b691779 0x12c312849b0cb2 0x27d402385dd00da))) (q (q (w 0x20b45928a330152 0x245e3882b00ca 0x26c00b82730402 0xa449f4047809e) (w 0xa600b80bd1282 0xd4403280470d49 0x2f1c41489e70052 0xa600b809b0012)) (q (w 0xa402584b70041 0x162014c01710be 0xedc1fd83910336 0xdb42dd87cb1476) (w 0x240e383e700da 0x274c1d383511672 0x1b0442980170586 0x74433f8456808f)))) (q (q (q (w 0x2424477831117ba 0x2a442986c1008e 0x52a014c029009e 0x5c1ad8853034e) (w 0x13c1394047895a 0x4f400b809b008e 0x243d08a868097 0xf7c1848ac71056)) (q (w 0xc7c157801701d6 0x13c05481eb0052 0x22032c04b0622 0x19447388e10ffe) (w 0x1b0400b831117ba 0x20640b640658096 0x1e1403387611266 0x19405e85430042))) (q (q (w 0xc7c02582af03d6 0x196014804f0152 0x19e415822d150d 0x236450680091466) (w 0x21141888bdd11ea 0x5c03288fb11ee 0xa4023804f0152 0x5e02586c10136)) (q (w 0x62a014c5b31575 0x1634220404786aa 0x13e00b852e8097 0x47a032c2c101f1) (w 0x8fc004407785d2 0x5a40f7820880f7 0x28cc4f388d30a66 0x1af44158829158e))))))) (q (q (q (q (q (q (w 0x21540758009077a 0xd6c0d388e11272 0x5c02a809b10a6 0x5c03d8054810b) (w 0x23d447080eb064a 0x8fa03dc0a9010a 0x2424d80eb0126 0xc44054801700aa)) (q (w 0x1ee054808500f6 0x8ac1cb89c10041 0x5c2eb8cf100e6 0x2f7436080d30a7a) (w 0x1af441489e7077e 0x2f7400486c1077a 0x5c02a80a900f6 0xefc00440738136))) (q (q (w 0x194000407b90a6 0xd1400b8055010b 0xefa03dc07b00e6 0x1ec5ee80090d82) (w 0x18cc30a80f280f7 0x41158064810f 0xd1400b8055034e 0x1540d380848123)) (q (w 0x62042c345002e 0x2440108085010e 0x1cc03d83110012 0x1545e582e28033) (w 0x2f42a18009002e 0x292039c0190152 0x24cc00c8073026e 0x1c02940198032)))) (q (q (q (w 0x6400b8055121e 0x14e010801904b2 0x15402986c11015 0x90451b4053802e) (w 0x14c05483bd094e 0x8400c801700aa 0x20a2029c68b0356 0x26c5e38cdf009a)) (q (w 0x64228801700aa 0x54a039c0530012 0x1344148cc504b2 0x2f400c801700aa) (w 0x964487404d8012 0x2400c809b009a 0x13a026c05300e6 0x22026c04d10a6))) (q (q (w 0x1f1441581390256 0x1ebc51989e70f06 0x27ac2a1885908aa 0x15405e809b0042) (w 0x13e00c8451002e 0x26c00b8b7b00a9 0x19405440538012 0x2c0c519882b00a6)) (q (w 0x114404b86c114f6 0x13402783510032 0xda2029c0090042 0x29ec02780a90472) (w 0x14e029804d0d82 0x2400b80550f7e 0x3ac16540658032 0x29ec03288d90886))))) (q (q (q (q (w 0xef402680970d82 0x2400b805500a6 0x14e027801908a2 0x62032ca370031) (w 0x321c0f0809b092a 0x1941db83bd0152 0x13400b80550012 0x54c3cf80a880cb)) (q (w 0x110c01084b704b2 0x6400b80550a06 0x194027800900a6 0x14c09388fc809f) (w 0x62027c019009e 0x2402980fb04b2 0x2a2027c04f00cb 0x283403782010472))) (q (q (w 0x7ec0298a33112e 0x26c0048065009e 0x1be00c8443009a 0x5c4010839d1381) (w 0x331401b81070472 0x1bc4158bc716ba 0x6f440b87911472 0x5c02a825910ca)) (q (w 0x19402081fb00a6 0x13404d8009009e 0x952004c0190886 0x61c325401788e6) (w 0x153200cc4450bce 0x29c61c86810e52 0x3222026cbd10a06 0x230a027c8070166)))) (q (q (q (w 0x14e2a585510322 0x244202ac00911d5 0x244a240658012 0x1ce004854480df) (w 0x1b0a03dc0091275 0x2449040858012 0x2460048952810f 0x23fa049c00910d1)) (q (w 0x2468240978012 0x286004842e8137 0x792053c0091359 0x2404540a98012) (w 0x23e004808e8117 0x337202dc00900b5 0x2413140b18012 0x2d6004811c8167))) (q (q (w 0x2004c0091995 0x2de18983390682 0x3c4323864902f9 0x110c4028a2d12ea) (w 0x159c01040b98d1a 0x2f62ae80208177 0x24a011c023012d 0x30ec0d540c18f4a)) (q (w 0x33634c81b88197 0x1ea067c6d700dd 0x10240dc40d38dce 0x37619c851481b3) (w 0x2962078c3d1118d 0x295403740f98662 0x3f61ce827681f7 0x8a207fc56f0409)))))) (q (q (q (q (q (w 0xc01741038b82 0xbe28680208007 0x8208ec1290041 0x124c010411f8916) (w 0x49624880208247 0x82093c4870041 0x51c0104129829a 0x4ce2bc80208257)) (q (w 0x8209bc5770041 0x15840104139829e 0x862b280208277 0xa029c67f00a5) (w 0x1c06c40038566 0x351417040d9859e 0x8209ec0910012 0x1be20a0c0bd1962))) (q (q (w 0x50e11381cd03da 0x9aa0a2c1c30d75 0x702041c0830cb6 0xc8402a41478b06) (w 0x52e08c838e8293 0x8e167832d0045 0x201c51180071229 0x21c54f868d00da)) (q (w 0x175411181c702a2 0x53604e80450552 0x1754154828d0241 0x21ec0a6414f813a) (w 0x88c4818b410112 0xc742ea80450552 0x2cc0438211029e 0x18cc10f8ad68113)))) (q (q (q (w 0x21c0448a4b0196 0x21342c782168113 0xdc12983c6829b 0x20344cd814d149a) (w 0xe642f280ad0ef6 0x213430b80af0e42 0xcbc4f38ba10ade 0x203c3e38805139e)) (q (w 0x1a344038903000e 0x226043808901a6 0x273c2c1856b0439 0x22449140d3900a) (w 0x4ac2b480948113 0x279c0dc86ad00de 0x223441483970736 0x6e204ac0b10d7a))) (q (q (w 0xedc1de83f717ea 0x1f1c14e8030829b 0xf0c1e28a0b13ce 0x201c40785750ae6) (w 0x11dc34686e1149a 0xc8c52589131092 0xc608086070112 0x54e50589e70545)) (q (w 0xb543c784250b7d 0x15bc5d0850500ae 0x279c3c286170d5e 0xc404d41559416) (w 0x8440a480648063 0x99411141498112 0x57602285d51652 0x1ec14c88430279))))) (q (q (q (q (w 0x52401882a902ba 0x304a0b4c31d0166 0xbfc0168537035e 0x1f1c0588a25076e) (w 0x205c4108a33139e 0x5a41cb86af103a 0xaa40ae807b0c0e 0x2cc0a480310112)) (q (w 0x72016c0cb063a 0x2d45a9860f0aea 0x28cc4e787c70a6e 0xf0c1e28621167a) (w 0x207440b882105fe 0xfc4357888d029a 0x24c3038101072e 0xaa40ae807b0846))) (q (q (w 0x524018808900ca 0xb4065831d0166 0x54c414402d8162 0x6bc14883b7144a) (w 0x181c18e84530b5e 0x17940a1810682d3 0x210c11e800d016a 0x3bc07680c7015a)) (q (w 0xe841d1882b012a 0x2234512807f0596 0x181c0808291076e 0x5a420f84230126) (w 0xabc06580b1005a 0xaa40ae807b0112 0xc40598065063a 0x4b42dd402d8292)))) (q (q (q (w 0x1c7459e80c70a0e 0x210c05a8067149e 0xb40d781bb01ca 0x107c21180930c0e) (w 0xabc154815d00f6 0x524018808900ca 0x2c4065831d0166 0x43c21f8536805b)) (q (w 0x289401b80af05fe 0x273c21086171742 0x1f0c3e08a3313ce 0x24c058802d0f8a) (w 0xaa40ae807b0846 0x524018808900ca 0xb6065831d0166 0x223459e82d50b7d))) (q (q (w 0xedc05880cb00ce 0x19404986070112 0xfe2072c0b5005a 0xaa405a80e50d66) (w 0x2cc0a48031063a 0x2c444640e5805a 0x6ec14c814d072e 0x39431088430196)) (q (w 0xaa43038089063a 0x39605981490062 0x53404a803d1449 0xc7431088430376) (w 0x26cc087403d8c0e 0x46c01f83c3078a 0xb540e68223111a 0x141428385bf038e)))))))) (q (q (q (q (q (w 0x19c38e8b3d0f2a 0x32c058803d016a 0x24c30380e50cca 0x1ec0448065055e) (w 0xc418e82a902ba 0xb601680b30292 0xf61e183c50039 0x7d201fc0d50a49)) (q (w 0x2d454d824f1486 0x16e420e803f1086 0x15a42ba80cf005e 0x273c35686af0ade) (w 0x20140698a0b13ce 0x181c080868d100e 0x244c0a480311092 0xb601680890646))) (q (q (w 0x15d41e1861f0039 0x1ac435d8b5f094a 0x21240a481010d5e 0x203c3e3880713ce) (w 0x1a3440289cf1226 0x85a018c0890646 0x1ac45af861f0aea 0x279c4cd89cf0d5e)) (q (w 0x1a34403880d100a 0x212448980310c8e 0x232018c0890646 0xfe08086ab08ee) (w 0x2a7c2ba824f0039 0x2645af803f0d5a 0xafc4cd89cf0f8e 0x20144078a0113ce)))) (q (q (q (w 0x4043468807101a 0x244c01881491092 0x462018c0890646 0x4e41c9403f824a) (w 0x26a033c6850b66 0x47c098408d8062 0x2d600388d6812b 0x28ba067c1ef0389)) (q (w 0x27ca06ac56f12c6 0x3961e1864903e2 0x3b609185b30bf9 0x28cc561820b0a6d) (w 0x185c01e8a2481df 0x1f1440e882b166e 0x22422180d501de 0x19404981490202))) (q (q (w 0xc403d80b10196 0x16bc0d78630807b 0x20bc0dc87c717ea 0x1f0a06ac6b9016a) (w 0x6bc0dc85af000e 0x25e45a086411446 0x139c27d80d50012 0x14ac33b83ad02a2)) (q (w 0x17540a7809d0242 0x22418e803d008a 0xaa4032802d0292 0x2c406580b3011a) (w 0x3b409c402d8062 0x1a142d983788063 0x86c2ea8048807b 0x49405e40458432))))) (q (q (q (q (w 0x19fc1b7854c8093 0x23608f80208113 0x2765a6807d05ed 0xc60188129089d) (w 0x37a059c11f0042 0xacc08a40cb839a 0x165c263854a81ab 0x2fe5d380be81bf)) (q (w 0x12409d8129001d 0x4564fa84ac81df 0x2bb2090c1410a49 0x1064097412d88ee) (w 0xc2097c25704ba 0xaa018c12b1086 0x44410781d3065a 0xad40b282170a6a))) (q (q (w 0x189c5e0851d055e 0x279c30b8a2d141e 0x273c04c8511100e 0x1a34406899b100a) (w 0x45c21280ca8057 0x141c02b80ad0f1e 0x166c15040cb8a0a 0x4ae25680228223)) (q (w 0x9c10b858f03b1 0x21cc13788230086 0x266c4f784ad11ee 0x1f1c40289cf101a) (w 0x1b940038927101e 0x185c057874d018e 0x279c5d0856f10b2 0x251c4848691100e)))) (w 0x249a021c4510caa 0x242401184ad0026 0x138086 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12080971835),(1,93090092267656369448181784),(2,3394471156330082484260),(3,27984879669),(4,128651384258671),(5,102816485286052),(6,1787965338231652356),(7,13825851550),(8,110513066680473),(9,1085484071919190137),(10,106397868842558641094066208),(11,873802793932513439),(12,110629920931010478338588739),(13,22951977033),(14,63477776521369959585503913998972813316),(15,15237339397897014419460),(16,990907380299677786),(17,92367097372725),(18,10403119255),(19,25636626511),(20,8707921659767102587052),(21,572023678632894468),(22,12215287865),(23,14295916634),(24,1085496715363180634),(25,905323592807555193),(26,131953275003048),(27,210015244501039),(28,927848188148564119),(29,959367338091905177),(30,8670992148869508694197),(31,1058457525681610842),(34,72844569826326987182211224),(35,58488607913316497542913359735886651396),(36,8670969634721139122266),(37,8523472969),(38,1540282755781976083),(39,207264049364996),(40,66525151559718),(41,856739739850376759401481920540),(42,10201530392),(43,1842014031989407748),(44,65591014931162157737558165),(45,1966206),(46,13135072689511304831124),(47,8892389092256921264297),(48,102816485310612),(49,11437260579116140511257),(50,12080578612),(51,8670992135125546123354),(53,13691617436),(54,1917037),(55,1736824),(57,14564262040),(58,222656339492894),(59,1058463022568480917),(60,1745107),(61,13422755912),(62,117111008960661),(63,69825095843902),(64,959378882964111529),(65,8633923006042299736223),(66,2105584),(67,12214796342),(68,104575551798932478733279283),(69,837769594302873682),(70,8670960622023990263898),(71,102266796179507),(72,15704457322),(73,983045),(74,72544257098550712462843994),(75,11275272232),(76,210030746918959),(77,1966200),(78,8670929084730360348836),(79,103366375415972),(80,8117526774614976921781),(81,990910679573176501),(82,1966292),(83,15704457325),(84,6862999509330825773076),(85,508967785016541214),(86,1747438439814627332),(87,1769956437951479812),(88,983135),(89,596758434229871177646676074586),(90,572017629775454261),(91,855784546461073467),(92,38387859308208814779777048),(93,999914579554418778),(94,999920077649821786),(95,552184733284965824235039817876),(96,458757),(99,1783467236833591300),(100,1823999633479925764),(101,299606577522048417597996892164),(102,837769597523804217),(103,15384832282943880986659),(104,945824576877142495766067462174),(105,207266465407000),(106,1787965339506991108),(107,1769974579893338116),(108,1878103309395894325),(109,959370087005331609),(110,113261980065942),(111,104576769284041344838918215),(113,855784545857093782),(114,8523276335),(115,1805985234970443780),(116,188022595510297),(118,1071986469458436186),(119,71032583247635570348114010),(120,100617260753065),(121,69826371223643),(122,8120803384),(123,23576045938032805247467550),(124,84629271813875194875027476),(125,16107864156),(126,38386272807148185377529860),(127,14020097496057117106180),(129,118790096345335697382801426),(130,3394471156330082484244),(131,213860246470686),(132,104466155479210),(134,217708537167902),(135,215509513912350),(136,69827109134367),(137,819747499614871609),(138,102816485286041),(139,1751936541212688388),(140,13825990843),(141,1769950939722170372),(142,1728602),(143,129206375243866),(144,66498779337646990454898778),(145,129206240960602),(146,129206509461594),(147,112713566543962),(148,102815008776282),(149,954865933460381749),(150,810717760036151348),(151,4787230566591503957037266276491416),(153,121510330343514),(154,2877899259225504448536),(155,121510330736730),(156,106665178521690),(158,128651384258633),(159,314460346836157933512206548996),(160,8117513259417108389978),(162,14353287334229856206878),(163,15495837029652341620740),(165,927844889882149018),(169,229255422615605),(170,126034501515835525535514628),(172,1765480878152605755),(176,12987967045852671287362),(187,8560248627435062763673),(193,208930832228384),(194,1932095923363119136),(196,2877975834164675854369),(198,231455721349158),(202,14094924830806865559593),(206,69293758101699968216781717032342355972),(207,3062501813999003467780),(208,277323052425806766473933455364),(209,8892393622247847674023),(213,1032312),(218,1297054836638056472),(220,12483231802),(223,1787979085415464964),(224,15495837030751920357380),(231,1765453939111059511),(235,10773146265616138952741),(238,107598382847788770262581284),(239,1032557458388221084472038359044),(244,196821104582697),(250,22971841336692315527544836),(252,1032557458388221092719315091460),(257,25503285340),(259,959370086870974617),(260,213860581916676),(262,7248248868),(265,1540300897656430617),(267,8458710699116307277125022283694084),(270,14095010399198913462296),(274,2877975834164675854366),(280,128654135631929),(281,8707921672961711882405),(289,1342130966160039973),(291,14020939660391073857581),(292,945824577541238800366258470942),(293,819738703521849401),(301,4685887375919683133472),(311,115463336817676664395079716),(314,6369414459848786694579663816376346),(321,1878061525001658410),(322,124826276762586383515074614),(323,1243039128766054421),(329,207266465415199),(330,1657386790178627625),(333,954863184681312297),(335,945900135958416569349100191790),(338,25504284717),(339,126044611718862085066022916),(348,1878208311078641668),(349,207266465144836),(351,3416141),(354,13020602547),(358,210015244214319),(368,25636626539),(375,6936804533563976679592),(391,112162468438180),(414,27918327915),(415,1720444882952380439),(438,11476992165),(497,8892402629995650343097),(512,1720507006567800894),(517,1878102211831414891),(530,1459208065542299714),(537,6107504672),(539,71335294344894647226482863),(542,196821105074214),(544,69825297244233),(551,132507192090782),(556,11437553315291949621286),(569,13020651699),(571,12080373812),(577,2916357),(589,16107372568),(598,14228611241),(612,1697923583932031017),(616,27984953380),(634,12396716465226540220488),(647,195717633581091),(648,210030746918991),(653,13825990839),(662,196818151718935),(684,115465402853033813606006815),(694,918838790138970266),(695,3113037),(736,23891640325),(759,1414162722144469018),(762,12986931216839401267231),(779,25501802541),(787,8120844338),(797,178125917454405),(799,3383611),(811,196819963682851),(817,103366643867802),(826,16107159661),(828,112162736890010),(842,210015244632155),(876,23891517517),(889,210015244607550),(894,66527701729336),(895,8855509141298811019459),(897,3252501),(905,188022595706905),(906,3219781),(910,28253503538),(911,25501851693),(914,3318049),(917,3383643),(928,3186987),(938,3449141),(940,8523497551),(945,25502253147),(946,208922914488380),(953,8892186430823445373088),(954,3416379),(961,3416411),(962,27985068082),(965,3252549),(966,106664910069911),(971,8670825501939333480621),(995,3514721),(1012,6308782130),(1018,4685968450062046019646),(1020,27716632626),(1022,8523726921),(1028,10805797016),(1033,25501851677),(1041,752757008528485587979675664392),(1054,596758434229812626452198572204),(1055,828761849185239188),(1057,132507057873052),(1061,102816485318825),(1071,16107601972),(1073,16107618358),(1081,116560313516069),(1082,131951596920856),(1083,11437355163505415086118),(1091,59379802587186),(1099,28253732937),(1113,1010265461661490445447026245664),(1117,572017632124567612),(1129,11437553315291882373142),(1207,1720444884026351671),(1208,104466155479194),(1213,3383607),(1223,210015244501071),(1224,11437260579666835947561),(1229,3481959),(1233,199018987479114),(1245,196835533275215),(1246,104465887043734),(1248,25502113852),(1255,3383679),(1258,3984766966688788135977),(1263,210015244476478),(1267,3416445),(1268,66526627987512),(1271,3481897),(1274,117110539198617),(1278,227057674633295),(1279,23891681316),(1280,3449209),(1283,3514649),(1285,3416421),(1287,3416373),(1293,3137889),(1298,25636626494),(1302,3383639),(1303,23891386441),(1305,3449175),(1313,210015244214327),(1318,69827109306430),(1319,7181082669),(1321,52178243255081260602010120081843200026),(1333,25502244956),(1334,188022797254729),(1342,25502244924),(1347,25636626542),(1357,23891632164),(1359,8121057316),(1361,24026013775),(1364,193520221249616),(1376,227054654513205),(1377,3449191),(1379,3449143),(1382,196819963797545),(1385,69826169782310),(1389,195720317935657),(1392,855787295844262058),(1396,51683221012512),(1400,66527701991480),(1426,3481969),(1435,28186492957),(1438,3449189),(1446,129206912049330),(1448,8121057340),(1449,12986931216838931570757),(1454,210015244214303),(1455,210015244181535),(1456,66526762311702),(1459,11585127268431583174682),(1463,1612388733432086598),(1464,210015244001311),(1469,1720444882952609847),(1472,210015244607582),(1477,13208922701355640225850),(1481,188022797328454),(1486,23891124265),(1487,15704506477),(1488,25501802525),(1493,8338932739496235008195),(1501,819747501359702073),(1503,959367887847833757),(1507,1720507014755377246),(1508,11437260581316170539046),(1514,207265324261417),(1523,1342104577746755623),(1525,1612358492768100393),(1530,13691756731),(1532,229254281846834),(1566,13691756725),(1569,828761849184362533),(1582,66527835914278),(1593,195717969240100),(1604,27985281115),(1641,959370086871089305),(1655,16107651130),(1707,100617462022292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2460513 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa4c16c86ab15b5 0x31cc020801d01aa 0x23dc439882304de 0x27bc5078a0b095a) (w 0x1f1c40289cf101a 0x31c0038927101e 0x21642b780af0e9a 0x201c4f386171742)) (q (w 0x19544a389090d1a 0x249c09580131266 0x24243468807000e 0x2cda009c0a500de) (w 0x9140fa40418b06 0xa7a021c96f0bd6 0x1e12095c9df006e 0x19e2098c2d30412))) (q (q (w 0xbec14f8569011a 0x142046c805139e 0x444459405190ee 0x77c09dc05716e2) (w 0x279c1528477166e 0x50e28882bf1416 0x244a0a4c57f0175 0x266c50086550286)) (q (w 0x1f1c40289cf101a 0x201c5058483101e 0x2d840d0414d8d1e 0x203c3e386550b5e) (w 0x5462b58284829f 0x2ce09b86210165 0x14242b584810a9d 0x1af40c9814e82bb)))) (q (q (q (w 0x2e840ef858f16e2 0x20344cd82bf0a22 0xa942418805139e 0x1a3c4038a0b13ce) (w 0x26ec00c80d4829f 0x7c49140198f0a 0xc405980030cf2 0x140428180cb0412)) (q (w 0x283c32a85e30032 0x28b4406899b100e 0x2b4063868f100a 0x4c2001c0c90fda) (w 0x2e7c2dd86af039a 0x2e8407a80ad0006 0x534003814f1262 0x282c4f38483054a))) (q (q (w 0xe009868f100e 0x77c01581110195 0x279c15f86171742 0x266c4038a0b0906) (w 0x1a3c40289cf101a 0xe001885f00b6 0x6605980310cf1 0x1ac09181330041)) (q (w 0x15b41c7823508e6 0x7e059803117ea 0xc400f803f0041 0x314082402b805e) (w 0xfe1cd82b10aea 0x40a065c61f01ad 0x207406181d5167a 0x32c35780a9041a))))) (q (q (q (q (w 0x6e41cd8093007e 0x56c529403f80ca 0x205c08280050c7e 0x187c0658ba10aea) (w 0xa1a002c39b0562 0x1c7431f85ef02b6 0x83440e88170486 0xfc00286af0152)) (q (w 0x1d408787030e92 0x144404c8b5d021a 0x1c1cd87d91052 0x19404981b90562) (w 0xb4c31d85bc800b 0xfe3c18a0b00a6 0x1e14212850f037d 0x1e2c505803f17f2))) (q (q (w 0x6842fa810e807f 0x144404c80538d7a 0xfc3e187d91052 0x39c38d80c70b06) (w 0x63c0ae8284807f 0x32c3d1810f16be 0x187430f856b00ae 0x160c4e786bd0e56)) (q (w 0x2d740e680f680af 0x834288843d0132 0x2d44ea87d91052 0x1d615880070736) (w 0x2b4c4148be70505 0x6343f340a99702 0x11ec3fa89a304f2 0x16342c780bd021e)))) (q (q (q (w 0x2bc3a480a90afe 0x29ac5d085690192 0x2a60798a4f0ade 0x20ac013803700a5) (w 0x1f042ac40538f8a 0xdc0d08057021e 0x15ac30e861f004e 0x16b202bc0cb0b06)) (q (w 0x1c603881b10342 0x14306863d00e9 0x15a002c0650372 0x1e45b8801f0866) (w 0x19540138037020e 0x187c056860d06c2 0xbc00c40578c3a 0x6c01f86b08033))) (q (q (w 0x20ac51980190ad6 0xd8432a83cb00ae 0x2e84065861d0c3e 0x9c5af8106807f) (w 0x8240e680ce80eb 0x1d441588290e3a 0x21c15780e5045e 0x2e840568741007e)) (q (w 0x183405383610126 0xa1201fc61d0c3e 0x7c2ba85031582 0x1af41db807900ae) (w 0x29c01f8817139e 0xaa01fc3610126 0xae35687630ad2 0x140c44382af0509)))))) (q (q (q (q (q (w 0xedc03c801f0ad6 0xac40b89cf0d7a 0x279c054401f86c2 0xb840798829005e) (w 0xfc00f80910012 0x194049800506c2 0xc05881ab0026 0x2ba002c0030136)) (q (w 0xae30b856f1742 0x4aa01fc3cb15c1 0x20144e785830ad6 0x494239814a80eb) (w 0x2a601880bb0246 0x2d64f3881303f1 0x2e205dc5d502ed 0x2e62c489250222))) (q (q (w 0xbec05c80750031 0x1a3440380070d1a 0x30c03681528187 0x30e3468807065e) (w 0x54c4988019173d 0x30c49e80070036 0x1a344038805145a 0x2cdc02b806c8037)) (q (w 0x54c1db80d9139e 0x293440388051402 0x23b442085890d1a 0xb4009801b0176) (w 0x6e0028023065e 0x266c4e787c70285 0x2034402880f1402 0x244c424868d100e)))) (q (q (q (w 0x1c7200dc6550036 0xac358805305a2 0x187430f88171742 0x7c2b5850302a2) (w 0x7e17d86550032 0x8c404881530679 0x2ec00081b9003e 0x1940498005005a)) (q (w 0x2c422880130356 0x273c19f85368047 0xac40e88171466 0x14e3b5876d020e) (w 0x64219818900fd 0xcd40fd80010372 0x6ac002802d05f6 0x1ff432480530886))) (q (q (w 0x1ec221813d0096 0x19404980130046 0x40400d80b10356 0xb7c06280ca8003) (w 0x141c08d81cd0b7e 0x58459e87550e3a 0x56407f8715103a 0x1f0c41486bd131e)) (q (w 0xac4003839b0fd2 0x5541688a7c8047 0x29c170882913ce 0x8c0dc801f0122) (w 0xedc071401f8126 0x172c35e80e103c2 0x1ebc3ec88290a6e 0x640d884328047))))) (q (q (q (q (w 0x1c01581b9021e 0x1104324802313ce 0x7c221813d0ffa 0x25c049802d0026) (w 0x15403280050656 0x6c0d580b10002 0x2f426f85a08003 0x16cc09186ff0836)) (q (w 0x2342b481290272 0x2f1c01b821d0c5a 0xbc5128589150e 0x273c003807519de) (w 0x4c3468807100a 0x402d82fb0202 0x14096890e800b 0xa002c00100b6))) (q (q (w 0x21d2002c005005a 0x16c0028003065e 0xe000885f0002 0x164748213123d) (w 0x3a410989fd01a1 0x23a420085030b26 0x26a003ca2d139e 0x1e5a000c0010006)) (q (w 0xb3c00040038752 0x255415280b48027 0x44f38a0b0816 0x2d3403e8d568033) (w 0x23cc0ca892b0037 0x7e00082c11262 0x6e00082c10035 0x120c16083390032)))) (q (q (q (w 0x6600f80011416 0x2da00fc56b028d 0x112015c1e1076e 0x68c0918233040e) (w 0xf41548689058a 0x104016c001069a 0x27a410183971086 0x2d7c10b81570aea)) (q (w 0x266c4e782a50a22 0x20145008a0b13ce 0x24c43478807101a 0xde6778851122a) (w 0x1a3a020c15f16cd 0x3e400a40458576 0x59c1628cd311be 0x27a4076839702c6))) (q (q (w 0x55c2ba87a71086 0x317410b81070c5a 0x2e7407a8b5f004e 0x2e2c32a80e503d6) (w 0x33bc48a893111e6 0x20144e7880d1336 0x120c40787c7140e 0x434788071416)) (q (w 0x12e4f382a6802b 0x201c50584830571 0x13340e740538d1e 0x2e745668991015e) (w 0x2dbc15b80f51026 0x5402989231202 0x25ec406899b13ce 0x201c5058483100a))))))) (q (q (q (q (q (q (w 0x32c08740158d1e 0x2cdc09d822480af 0x2a8c4288589144a 0x273c3e382a50132) (w 0x282c4f382bf1336 0x2034402880f1402 0x24c432a868f100e 0x122032c2fb19de)) (q (w 0xedc28d86bd0afe 0x120c02280648093 0x11634788071416 0x47c0a0805d05e9) (w 0x176000802f026e 0x1ac06d803d025d 0x13c02e8c3d061e 0x282c02d884301ea))) (q (q (w 0xce42058955177e 0x4160868f100e 0x1a3c4038a0b0906 0x1160228947008a) (w 0x11400a8053006d 0x15ac0e04015805e 0x1a544ef86b70182 0x1a444028a01139e)) (q (w 0x246200ac0150026 0x85c1cf86b10082 0xa94288892716ba 0x1dd44cd89cf0906) (w 0x20344028a0b13ce 0x54022868f100e 0x1ac40af8274802b 0x256401680ad072e)))) (q (q (q (w 0x27fc303806d0c3a 0x1d140eb85bb1536 0x7bc104800d0e5a 0x141c281850500a2) (w 0x25ec48082a50a02 0x282c4f387750f0a 0x201c40284c9128e 0x24c449182b70d1e)) (q (w 0x4c022801510da 0x56009801e801b 0x256200fc2a503e9 0x4fc0a24005800a) (w 0xe745ae8859015a 0x1abc4a389410ae6 0xb603688130406 0x210401bc0270339))) (q (q (w 0x1065ae89e71026 0x104194884d006d 0x273c4f3881316ba 0x201c40688051336) (w 0x26f201bc68d0496 0x1b421580490f1a 0xe5c09b86af0142 0xb0403c80db0102)) (q (w 0x2ba020c0010022 0x204c0da81830e3e 0x120c020892716ba 0x282c4f389cf0f8e) (w 0x1c944038805101e 0xccc3b687710d1a 0x7ec17d800d0202 0x49c0a040418026))))) (q (q (q (q (w 0x4dc216852500fa 0x403c82c10102 0x11403980a2808b 0x41608081026e) (w 0x8401289bc80a3 0x702010c0010092 0x15a42be81730292 0x273c50080210026)) (q (w 0xb2010c859100a 0x273c40389e7004e 0xe406e4025900a 0xb600082c101e2) (w 0x49401640298052 0x8608e80210246 0xb04078883d0051 0x1a4310811f0002))) (q (q (w 0x249c34680250042 0x2ba010c04100a2 0xccc49e876d145e 0x21b40fd81010022) (w 0x251a008c0010026 0x204c152801100a2 0x1a344038a0b13ce 0xbec00680211262)) (q (w 0x20344cd80188023 0x1a344038805139e 0xa9c49340218022 0x266c4e784830042) (w 0x20344028a0b13ce 0x251a010c68d100e 0x273c406899b0032 0x843468807100a)))) (q (q (q (w 0x127c02740118022 0x16042b58c890b52 0x203c50587c70906 0x46008868d100e) (w 0x249452682ff16c1 0x8600685890172 0x7415b83bd048d 0x4d43b581830666)) (q (w 0x204c1668b5d020e 0x40401984830042 0x1dd44f38a0b001a 0x9c40787c7100e) (w 0x40098805139e 0x237c1948914803b 0x1a32010c00d006e 0x7bc0cf401d803a))) (q (q (w 0x172c31382a5145e 0x248c2218813056e 0x7449e84831262 0x203450589e71336) (w 0x84019868d100e 0x86000801103f6 0x282c06684830095 0x273c406899b100e)) (q (w 0x34089868d100a 0x102008c0110042 0x40402d868d01a6 0x7402d40218022) (w 0x760fd80210022 0x204216811f0241 0x7042b480a500f2 0x120c00a8589178e)))))) (q (q (q (q (q (w 0x20145008a0b139e 0x4402d868d100e 0x8600980010582 0x15a405280a30101) (w 0x120c03985890382 0x1a344038a011416 0x8400882c100b6 0x860098001003a)) (q (w 0x8443183290935 0x36008800d003a 0x33bc00c8a4310c5 0x20344cd880700b6) (w 0x343468805139e 0x44052400d8022 0xa6c47b400d801a 0x2d446218a9e8023))) (q (q (w 0x15fc05440198002 0x251c1db811d149a 0x341d3803112e2 0x454006401d8002) (w 0x5ac00f40218002 0x80c37e801f8db2 0x279c006836100da 0x1a3c4038a0b0906)) (q (w 0xc17740258026 0xb0c01983cb004a 0x34010834f074e 0x28bc0fa40278002) (w 0x1704499816b054a 0x4c03682030eca 0xb600a89468053 0xa400e803790b2)))) (q (q (q (w 0x279c505800d06c2 0x1a4c00ec8071402 0x400689f5004e 0x7600e868c804f) (w 0x8c4101801f16a1 0x120c01686630062 0x201c5008a0b13ce 0xe9c1b080330d1a)) (q (w 0x34010802713ea 0x27d400e80010026 0xfa00ec001001a 0xe9c1e583f9006a) (w 0x2d4200fc001069e 0x185407a857503ea 0x24cc07d8943052a 0xd8442c88f70022))) (q (q (w 0x1a344068b25001a 0x21400f80330026 0x74010800d13ea 0xd3400040118002) (w 0x7e1d38000803b 0x2010c2c30001 0x4c19b402785e6 0xb616080008053)) (q (w 0x2019c9710001 0x1dcc00040358672 0x10641f80008073 0x2024c9f50001) (w 0x17c000404b8142 0x14e2058000809f 0x202dc84b0001 0xec000405d8102))))) (q (q (q (q (w 0x17e03e80008077 0x2032c0db0001 0x2c0004069813e 0x1ae08480008017) (w 0x2030c0610001 0x16400040738146 0x1d603b800080b3 0x201ec03d0001)) (q (w 0x4c0214001813a 0x8401786888027 0x84059805c8087 0x2eaa03bc02f001a) (w 0x25421b80ef0856 0x18401e813700be 0x7c00e805d00b6 0x3403b802f0042))) (q (q (w 0xe201ec06d0c0e 0x1d4030405b9012 0x1b4006804f0016 0x1a340038804809f) (w 0xd8401e804f0cea 0x1e30a8011001a 0x1c00680210031 0x8dc0354007803a)) (q (w 0x12b40064019879a 0xdb40344007800e 0x2fa01ec01f007e 0xbc01880a900be) (w 0x845a6801f0022 0xf3c00b403f801a 0x15ac01f4017803e 0xf8a01fc00d007a)))) (q (q (q (w 0xdb4001860109a6 0x17c000804100c2 0x3c01f8af10c0e 0x845a68017089e) (w 0xf45dd8019003e 0xe0088007001a 0x3e3468a01006d 0x23b44bd81eb00c5)) (q (w 0x293440289191202 0x15fc5dd83b70d1e 0x7c05486630066 0xc40088003000e) (w 0xc007800d023a 0x41b680668007 0x6010801f0086 0xc052800d000e))) (q (q (w 0x7ac0558062801f 0x84c074890117aa 0x20144bd8a2d000a 0xf45dd88630d1e) (w 0x126c006800706c2 0xe00780110006 0x4401e8bbb0049 0xe0068003000e)) (q (w 0x160e581bf0ff1 0x1e09b81270179 0x8a006c0030125 0x71c221841d09a2) (w 0x1ec01d85890096 0x4dc02280510006 0x3e017802d00ba 0x20a42e3802b0de5)))))))) (q (q (q (q (q (w 0x24400480530fb2 0xd401681ab0036 0x6e40d5800f0006 0x3e001806f0006) (w 0x116446980eb0051 0x32408b877103de 0x15bc38f8813015a 0x20a42838ac713ce)) (q (w 0x290c3f4808b1056 0x6e40d581fb0162 0xc007808f010e 0x14b44694011801a) (w 0x22c4158ac71586 0x25c0f580b11486 0x21c0dc81ab0022 0xf2007c003001e))) (q (q (w 0x7c1e5866300b6 0x225c0ee40118092 0x1fd425e882b167a 0x15fc1db81190d7a) (w 0x20c02c80070072 0x17c04880a70012 0x71c09b80b300e6 0x74005805d004e)) (q (w 0xbc00f80210356 0x4a003c003001e 0x241018a7d0aea 0x15bc3f38091014e) (w 0x20ac001800d103a 0x40488beb1586 0x440438007012e 0x1bc001800f0356)))) (q (q (q (w 0x286c55440018006 0x1e9c0ac84f5144a 0xaf422281170236 0x1c745c9804d14da) (w 0x140c00a87591466 0x340d585830ad6 0xb402e84970006 0x1e00181b90caa)) (q (w 0xc34014810b04b5 0x1db408b81ef1792 0x204c38f80cb015a 0x2b1c4f38c890ade) (w 0x142c284882b1052 0x23c04583bd16f6 0x160c0fd8007010e 0x6e4000856b0356))) (q (q (w 0x612003c00d0006 0x3fc09f88210366 0x187c5ae86bd0492 0x15a004c00d0c3a) (w 0x279c3e3881300e2 0x18740048829105e 0x432004c00d0c3e 0x1af42dd8089000a)) (q (w 0x20a459e872b16ba 0x1d8c644881d102e 0x192432385830ad6 0x6cc5744005801a) (w 0x2e006813f01fa 0x279c3e380471381 0x2c35e8829105e 0x1430f861d0012))))) (q (q (q (w 0x160c2b586470c92 0x16001800d0372 0x37c2de8b530011 0x195c2e281c7037e) (w 0x1f1c03480c703d2 0xe7c59e8ac30f06 0x20ac414882f072e 0x1ae445d861f0c3a)) (q (w 0x160c2b5800501e6 0x16001800d0372 0x273c39580891449 0x270440e88170e3a) (w 0x15403283970a06 0x6ac2c1856b000a 0x1600180970372 0x1c00285030115))) (q (q (w 0x6ac00085830caa 0xc03740058006 0x28cc00a4005800a 0x4402a80870e26) (w 0x1bc001800d0092 0xc00081ab000a 0x4001809a8003 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h43 h44 h48 h50 h51 h52 h58 h59 h61 h62 h64 h81 h96 h107 h112 h114 h115 h122 h123 h125 h126 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u96 Z1639 96),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3947,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),(R Z1875 u5 5),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z527,(R Z4047 u127 127),Z527,Z527⟩,Z1330,Z2064,Z3413⟩,⟨Z682,Z1460,(R u48 (R u43 Z2383 43) 48),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3878,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1002,(R u50 Z1699 50),Z2782⟩,⟨⟨(R u1 Z373 1),Z3973,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1198 96),(R u6 Z1923 6),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z560,Z4074,Z560,Z560⟩,Z1378,(R Z2166 u122 122),Z3470⟩,⟨(R u71 Z723 71),(R u62 Z1499 62),(R (R (R Z2433 u107 107) u112 112) u127 127),Z3666⟩⟩,⟨⟨⟨Z161,Z3903,Z161,Z161⟩,(R u6 Z1060 6),(R u51 Z1752 51),(R u51 Z2819 51)⟩,⟨⟨Z421,(R Z3993 u42 42),Z421,Z421⟩,(R u121 Z1246 121),(R u7 Z1965 7),(R u96 Z3308 96)⟩,⟨⟨Z609,(R Z4118 u42 42),Z609,Z609⟩,(R u96 Z1406 96),(R (R Z2271 u107 107) u112 112),Z3517⟩,⟨(R u1 Z800 1),Z1550,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3758⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3929,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1099 70),(R (R Z1824 u44 44) u52 52),Z2890⟩,⟨⟨Z474,Z4020,Z474,Z474⟩,(R Z1295 u58 58),(R u71 Z2003 71),Z3341⟩,⟨(R u6 Z644 6),Z1428,(R Z2325 u125 125),Z3574⟩,⟨Z898,(R u96 Z1617 96),(R Z2699 u114 114),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z976 u52 52),(R u1 Z1649 1),(R u50 Z2754 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3951,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),Z1884,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z532,(R Z4052 u42 42),Z532,Z532⟩,(R Z1346 u59 59),(R u57 Z2081 57),Z3424⟩,⟨(R u7 Z694 7),Z1468,(R u48 (R u43 Z2388 43) 48),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3882,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1019,Z1721,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u1 Z383 1),Z3979,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1207 96),(R u70 Z1938 70),(R Z3104 u122 122)⟩,⟨⟨Z574,Z4081,Z574,Z574⟩,Z1385,(R u43 Z2181 43),Z3481⟩,⟨(R u71 Z730 71),(R u96 Z1509 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3690⟩⟩,⟨⟨⟨Z189,Z3907,Z189,Z189⟩,(R u6 Z1069 6),Z1773,(R u51 Z2824 51)⟩,⟨⟨(R Z446 u42 42),Z4005,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u121 Z1258 121),(R u7 Z1974 7),Z3319⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,Z1410,Z2283,Z3524⟩,⟨Z847,(R Z1558 u32 32),(R (R u51 (R Z2617 u49 49) 51) u52 52),Z3763⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3933,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,Z1833,Z2898⟩,⟨⟨(R u43 Z481 43),Z4028,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1303,(R u48 Z2016 48),Z3373⟩,⟨(R u6 Z651 6),Z1434,Z2329,Z3579⟩,⟨(R u51 Z905 51),(R u96 Z1625 96),(R (R Z2721 u49 49) u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,(R u65 Z1670 65),(R u62 Z2761 62)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3957 u42 42),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,Z1892,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z549 u44 44),Z4060,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1365,(R u121 Z2100 121),Z3433⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),(R u43 Z2393 43),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R Z1742 u114 114),Z2808⟩,⟨⟨(R u65 Z399 65),Z3983,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z578,(R Z4089 u127 127),Z578,Z578⟩,Z1395,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3501⟩,⟨(R u48 Z746 48),(R u96 Z1518 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3719⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3911,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1076 6),Z1799,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,Z1270,Z1979,Z3324⟩,⟨⟨(R Z627 u69 69),Z4158,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1414 96),(R Z2301 u61 61),Z3550⟩,⟨(R u50 Z858 50),(R u96 Z1565 96),Z2690,Z3780⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3939,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),Z1847,Z2904⟩,⟨⟨Z495,Z4033,Z495,Z495⟩,(R Z1317 u122 122),(R u48 Z2025 48),Z3380⟩,⟨(R u70 Z667 70),Z1445,(R u62 Z2339 62),Z3586⟩,⟨(R u51 Z916 51),(R u96 Z1629 96),Z2730,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3874,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z998,(R u65 Z1681 65),(R u62 Z2767 62)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3969,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1187 u32 32),(R u6 Z1912 6),Z3096⟩,⟨⟨(R Z553 u44 44),(R Z4066 u42 42),(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1373 u123 123),Z2156,Z3443⟩,⟨Z709,Z1486,(R u43 Z2399 43),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1051 u69 69) u81 81),Z1746,Z2814⟩,⟨⟨(R u65 Z409 65),Z3987,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1231 57),(R u70 Z1951 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R u96 Z1402 96),Z2263,Z3510⟩,⟨(R u96 Z771 96),Z1545,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3735⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3917 u42 42),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),Z1812,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z466,Z4015,Z466,Z466⟩,(R Z1291 u58 58),(R u71 Z1994 71),Z3333⟩,⟨⟨(R u6 Z635 6),(R Z4164 u127 127),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1418 96),Z2311,Z3568⟩,⟨Z882,(R Z1586 u127 127),(R (R Z2694 u114 114) u115 115),Z3786⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3943,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),Z1851,Z2909⟩,⟨⟨(R Z522 u107 107),Z4039,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1321 u122 122),Z2043,Z3386⟩,⟨(R u70 Z674 70),(R Z1454 u61 61),Z2362,Z3602⟩,⟨(R (R Z950 u81 81) u115 115),(R u96 Z1635 96),Z2739,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z973 u52 52),Z1640,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3948,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R Z1877 u5 5),(R u121 Z2942 121)⟩,⟨⟨Z528,Z4048,Z528,Z528⟩,Z1334,(R u57 (R u43 Z2076 43) 57),Z3415⟩,⟨Z686,Z1462,(R u48 Z2385 48),Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3879,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1003,(R u50 Z1705 50),Z2783⟩,⟨⟨(R u1 Z377 1),Z3974,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1200 96),(R u6 Z1924 6),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z563,(R Z4076 u127 127),Z563,Z563⟩,Z1379,(R Z2167 u122 122),Z3472⟩,⟨(R u71 Z726 71),(R u62 Z1500 62),(R u48 Z2437 48),Z3670⟩⟩,⟨⟨⟨Z163,Z3904,Z163,Z163⟩,(R u6 Z1063 6),(R u51 (R u43 Z1754 43) 51),Z2820⟩,⟨⟨Z424,(R Z3994 u42 42),Z424,Z424⟩,(R u121 Z1249 121),(R u7 Z1967 7),(R (R (R Z3311 u112 112) u126 126) u127 127)⟩,⟨⟨Z610,(R Z4119 u42 42),Z610,Z610⟩,(R u96 Z1407 96),(R (R Z2272 u107 107) u112 112),Z3519⟩,⟨(R u1 Z804 1),Z1552,(R u51 Z2613 51),Z3759⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3930,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1100 70),(R (R Z1825 u44 44) u52 52),Z2892⟩,⟨⟨Z477,(R Z4021 u42 42),Z477,Z477⟩,Z1298,(R u71 Z2004 71),Z3351⟩,⟨(R u6 Z647 6),Z1430,(R Z2326 u125 125),Z3575⟩,⟨Z900,(R u96 Z1618 96),Z2700,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z977 u52 52),(R u1 Z1653 1),(R u62 Z2755 62)⟩,⟨⟨Z315,Z3952,Z315,Z315⟩,(R u71 Z1153 71),Z1886,Z3052⟩,⟨⟨Z533,Z4054,Z533,Z533⟩,(R Z1347 u59 59),(R u57 Z2083 57),Z3425⟩,⟨(R u7 Z695 7),Z1471,(R u48 (R u43 Z2389 43) 48),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1025 u5 5),Z1724,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u1 Z385 1),Z3980,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1212,(R u70 Z1940 70),(R u62 Z3178 62)⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,Z1389,(R u43 Z2183 43),Z3486⟩,⟨(R u71 Z732 71),(R u96 Z1510 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3696⟩⟩,⟨⟨⟨Z190,Z3908,Z190,Z190⟩,(R u6 Z1071 6),(R (R Z1796 u107 107) u115 115),Z2830⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z3320⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,Z1411,(R Z2297 u61 61),Z3545⟩,⟨(R u50 Z849 50),(R u96 Z1561 96),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3775⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3934,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),Z1837,Z2900⟩,⟨⟨(R u43 Z484 43),Z4029,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1307,(R u48 Z2019 48),Z3375⟩,⟨(R u6 Z653 6),Z1436,(R u62 (R u48 Z2332 48) 62),Z3581⟩,⟨(R u51 Z907 51),(R u96 Z1626 96),(R (R Z2722 u49 49) u61 61),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R u65 Z1673 65),(R u62 Z2762 62)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3958 u42 42),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,Z1895,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z550 u44 44),(R Z4062 u127 127),(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1370 u123 123),(R u121 Z2107 121),Z3434⟩,⟨(R u7 Z703 7),(R Z1479 u125 125),(R u43 Z2394 43),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,(R Z1743 u114 114),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z402 65),Z3984,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z579,(R Z4102 u42 42),Z579,Z579⟩,(R Z1396 u32 32),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3505⟩,⟨(R u48 Z752 48),(R u96 Z1519 96),(R u121 Z2531 121),Z3721⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3912,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1077 6),Z1800,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1274,(R u71 Z1988 71),Z3326⟩,⟨⟨(R Z628 u69 69),Z4159,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,Z2303,Z3563⟩,⟨(R u50 Z860 50),(R u96 Z1566 96),Z2691,Z3782⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3940,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),Z1848,Z2906⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,(R Z1318 u122 122),(R u48 Z2028 48),Z3382⟩,⟨(R u70 Z668 70),(R Z1450 u61 61),(R u62 (R u48 Z2343 48) 62),Z3589⟩,⟨Z919,(R u96 Z1632 96),Z2732,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z999,Z1687,(R u62 Z2768 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3970,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1191 96),(R u6 Z1915 6),Z3097⟩,⟨⟨Z554,Z4068,Z554,Z554⟩,(R Z1374 u123 123),Z2158,Z3446⟩,⟨(R u71 Z714 71),(R u62 Z1488 62),(R u43 Z2401 43),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1053 u69 69) u81 81),(R u43 Z1748 43),Z2815⟩,⟨⟨(R u65 Z411 65),Z3988,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1232 57),Z1952,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,Z1403,Z2264,Z3512⟩,⟨(R u96 Z777 96),Z1546,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3737⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3918 u42 42),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R (R Z1820 u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z468,Z4016,Z468,Z468⟩,(R Z1292 u58 58),(R u71 Z1999 71),Z3335⟩,⟨⟨(R u6 Z638 6),(R Z4166 u127 127),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1419 96),Z2317,Z3569⟩,⟨(R (R Z894 u81 81) u114 114),(R u96 Z1614 96),(R (R Z2695 u114 114) u115 115),Z3787⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3944,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),Z1852,Z2910⟩,⟨⟨(R Z524 u107 107),Z4043,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1322,Z2049,Z3388⟩,⟨(R u70 Z676 70),Z1455,(R (R Z2379 u112 112) u126 126),Z3606⟩,⟨Z951,(R u96 Z1636 96),Z2745,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z974 u52 52),(R u1 Z1644 1),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3949,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z1881,(R u121 Z2943 121)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,(R Z1344 u59 59),(R u57 (R u43 Z2078 43) 57),Z3417⟩,⟨(R u7 Z688 7),Z1465,(R u48 Z2386 48),Z3629⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1004,(R Z1715 u42 42),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u1 Z379 1),(R Z3977 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1202,(R u6 Z1925 6),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z566,Z4078,Z566,Z566⟩,Z1383,(R Z2168 u122 122),Z3473⟩,⟨(R u71 Z727 71),(R Z1502 u32 32),(R u48 Z2439 48),Z3680⟩⟩,⟨⟨⟨Z187,Z3905,Z187,Z187⟩,(R u6 Z1065 6),(R u51 (R u43 Z1760 43) 51),Z2821⟩,⟨⟨Z433,Z3997,Z433,Z433⟩,(R u121 Z1252 121),(R u7 Z1968 7),Z3317⟩,⟨⟨Z612,(R Z4120 u42 42),Z612,Z612⟩,(R u96 Z1408 96),(R (R Z2274 u107 107) u112 112),Z3521⟩,⟨(R Z814 u49 49),Z1553,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3931,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),Z1828,Z2896⟩,⟨⟨(R u43 Z478 43),Z4023,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1300,Z2005,Z3353⟩,⟨(R u6 Z648 6),Z1431,(R Z2327 u125 125),Z3577⟩,⟨(R u51 Z902 51),(R u96 Z1620 96),Z2704,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u1 Z1655 1),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3955,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),Z1889,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z535,Z4058,Z535,Z535⟩,(R Z1348 u59 59),(R u121 Z2096 121),Z3427⟩,⟨(R u7 Z697 7),(R Z1476 u125 125),(R u48 Z2390 48),Z3639⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,(R Z1027 u5 5),Z1730,Z2806⟩,⟨⟨(R u1 Z386 1),Z3981,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1216,(R u70 Z1941 70),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z576,Z4086,Z576,Z576⟩,Z1390,(R u43 Z2185 43),Z3488⟩,⟨Z735,Z1512,(R (R u48 Z2459 48) u64 64),Z3716⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3909,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),(R (R Z1797 u107 107) u115 115),Z2835⟩,⟨⟨Z451,Z4007,Z451,Z451⟩,(R Z1263 u81 81),(R u7 Z1977 7),Z3321⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R u96 Z1412 96),(R Z2299 u61 61),Z3546⟩,⟨(R u50 Z854 50),(R u96 Z1562 96),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3776⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3937 u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),Z1839,Z2902⟩,⟨⟨(R u43 Z490 43),(R Z4031 u127 127),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1312,(R u48 Z2022 48),Z3376⟩,⟨(R u70 Z661 70),Z1439,(R u48 Z2333 48),Z3582⟩,⟨Z909,(R u96 Z1627 96),(R (R Z2725 u49 49) u61 61),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,(R u65 Z1676 65),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3961,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1176,(R Z1901 u69 69),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4063,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1371 u123 123),(R u121 Z2109 121),Z3437⟩,⟨(R u7 Z704 7),(R Z1480 u125 125),(R u43 Z2395 43),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,(R Z1744 u114 114),(R u51 Z2812 51)⟩,⟨⟨(R u65 Z405 65),Z3985,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,(R Z1400 u32 32),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3508⟩,⟨(R Z760 u32 32),(R Z1532 u126 126),(R (R (R Z2537 u81 81) u114 114) u115 115),Z3722⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3915,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1803,Z2859⟩,⟨⟨Z460,(R Z4013 u127 127),Z460,Z460⟩,Z1280,(R u71 Z1991 71),Z3328⟩,⟨⟨(R Z630 u69 69),(R Z4161 u127 127),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1416,Z2304,Z3564⟩,⟨(R u50 Z863 50),Z1571,Z2692,Z3783⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3941,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),Z1849,Z2907⟩,⟨⟨Z506,Z4036,Z506,Z506⟩,(R Z1319 u122 122),Z2034,Z3384⟩,⟨(R u70 Z670 70),(R Z1451 u61 61),(R u62 (R u48 Z2345 48) 62),Z3591⟩,⟨Z929,(R u96 Z1633 96),Z2736,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3876,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1000,Z1693,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z368,Z3971,Z368,Z368⟩,(R u96 Z1194 96),(R u6 Z1918 6),Z3098⟩,⟨⟨Z556,Z4072,Z556,Z556⟩,Z1375,Z2161,Z3467⟩,⟨(R u71 Z717 71),(R u62 Z1490 62),(R (R (R Z2429 u107 107) u112 112) u127 127),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1056 u69 69) u81 81),(R u51 Z1749 51),(R u51 Z2817 51)⟩,⟨⟨(R u65 Z412 65),Z3991,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1234 57),Z1958,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z601 u5 5),(R Z4112 u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1404,Z2265,Z3514⟩,⟨(R Z787 u112 112),Z1547,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3739⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3921,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R Z1821 u44 44),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,(R Z1293 u58 58),(R u71 Z2000 71),Z3337⟩,⟨(R u6 Z641 6),(R u96 Z1420 96),(R Z2323 u125 125),Z3570⟩,⟨(R (R Z895 u81 81) u114 114),(R u96 Z1615 96),(R (R Z2696 u114 114) u115 115),Z3789⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3945,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),Z1864,Z2911⟩,⟨⟨(R Z525 u107 107),Z4044,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1325,(R Z2059 u112 112),Z3390⟩,⟨(R u70 Z677 70),Z1457,(R (R Z2381 u112 112) u126 126),Z3610⟩,⟨Z952,(R u96 Z1637 96),(R Z2747 u125 125),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z975 u52 52),(R u1 Z1647 1),Z2753⟩,⟨⟨(R u71 Z313 71),Z3950,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),Z1883,(R u121 Z2944 121)⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,(R Z1345 u59 59),(R u57 (R u43 Z2080 43) 57),Z3422⟩,⟨(R u7 Z691 7),Z1466,(R u48 (R u43 Z2387 43) 48),Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1017,Z1720,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u1 Z382 1),(R Z3978 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u96 Z1204 96),(R u70 Z1935 70),(R Z3103 u123 123)⟩,⟨⟨Z569,(R Z4079 u42 42),Z569,Z569⟩,Z1384,(R Z2169 u122 122),Z3479⟩,⟨(R u71 Z729 71),(R u96 Z1508 96),(R u48 Z2444 48),Z3689⟩⟩,⟨⟨⟨Z188,Z3906,Z188,Z188⟩,(R u6 Z1067 6),(R u51 (R u43 Z1763 43) 51),(R u51 Z2823 51)⟩,⟨⟨(R Z443 u42 42),Z3998,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1255 121),(R u7 Z1971 7),Z3318⟩,⟨⟨Z616,(R (R Z4122 u42 42) u127 127),Z616,Z616⟩,Z1409,Z2276,Z3522⟩,⟨Z845,(R Z1555 u32 32),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3932,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),Z1830,Z2897⟩,⟨⟨Z480,Z4027,Z480,Z480⟩,Z1301,Z2011,Z3372⟩,⟨(R u6 Z650 6),Z1433,(R Z2328 u125 125),Z3578⟩,⟨Z903,(R u96 Z1623 96),Z2710,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z984,(R Z1661 u49 49),(R u50 Z2760 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3956,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),Z1890,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z538,Z4059,Z538,Z538⟩,Z1354,(R u121 Z2098 121),Z3432⟩,⟨(R u7 Z700 7),(R Z1477 u125 125),(R u48 Z2392 48),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1028 u5 5),Z1741,(R u51 Z2807 51)⟩,⟨⟨(R u65 Z396 65),Z3982,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1220 57),(R u70 Z1944 70),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z577,Z4087,Z577,Z577⟩,Z1391,(R u43 Z2188 43),Z3500⟩,⟨Z739,Z1513,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3718⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3910,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1074 6),(R (R Z1798 u107 107) u115 115),Z2836⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,Z1269,(R u7 Z1978 7),Z3322⟩,⟨⟨Z625,(R Z4139 u127 127),Z625,Z625⟩,(R u96 Z1413 96),(R Z2300 u61 61),Z3547⟩,⟨Z856,(R u96 Z1563 96),(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3778⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3938 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),Z1841,Z2903⟩,⟨⟨(R u43 Z493 43),Z4032,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1316,Z2023,Z3378⟩,⟨(R u70 Z664 70),Z1440,(R u62 Z2337 62),Z3585⟩,⟨(R u51 Z913 51),(R u96 Z1628 96),(R (R Z2726 u49 49) u61 61),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z996,(R u65 Z1679 65),(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3962,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1184 u32 32),Z1905,Z3095⟩,⟨⟨(R Z552 u44 44),Z4065,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1372 u123 123),Z2154,Z3441⟩,⟨(R u7 Z706 7),Z1481,Z2396,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1045,(R Z1745 u114 114),(R u51 Z2813 51)⟩,⟨⟨(R u65 Z408 65),Z3986,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1229 57),(R u70 Z1950 70),Z3231⟩,⟨⟨Z584,Z4108,Z584,Z584⟩,(R Z1401 u32 32),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3509⟩,⟨(R u96 Z768 96),Z1534,(R u50 Z2560 50),Z3733⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3916,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),Z1806,Z2862⟩,⟨⟨Z463,(R Z4014 u127 127),Z463,Z463⟩,Z1290,(R u71 Z1993 71),Z3331⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,Z1417,Z2306,Z3566⟩,⟨Z866,Z1572,Z2693,Z3784⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3942,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1126 7),Z1850,Z2908⟩,⟨⟨Z512,(R Z4037 u42 42),Z512,Z512⟩,(R Z1320 u122 122),Z2040,Z3385⟩,⟨(R u70 Z673 70),(R Z1453 u61 61),Z2360,Z3593⟩,⟨(R (R Z947 u81 81) u115 115),(R u96 Z1634 96),Z2738,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3877,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1001,(R u50 Z1696 50),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u1 Z370 1),Z3972,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,(R u6 Z1921 6),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z557,Z4073,Z557,Z557⟩,Z1377,(R Z2164 u122 122),Z3469⟩,⟨(R u71 Z721 71),(R u62 Z1491 62),(R (R (R Z2431 u107 107) u112 112) u127 127),Z3663⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,Z1057,(R u43 Z1751 43),(R u51 Z2818 51)⟩,⟨⟨Z417,Z3992,Z417,Z417⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z602 u5 5),(R Z4114 u42 42),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1405,Z2269,Z3515⟩,⟨(R u1 Z798 1),Z1549,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3756⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3922,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R (R Z1823 u44 44) u52 52),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z473,Z4018,Z473,Z473⟩,(R Z1294 u58 58),(R u71 Z2002 71),Z3339⟩,⟨(R u6 Z642 6),Z1421,Z2324,Z3572⟩,⟨(R (R Z896 u81 81) u114 114),(R u96 Z1616 96),(R (R Z2697 u114 114) u115 115),Z3791⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3946,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R u57 Z2928 57)⟩,⟨⟨(R Z526 u107 107),Z4045,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1328,(R Z2061 u112 112),Z3412⟩,⟨(R u70 Z679 70),Z1459,Z2382,Z3611⟩,⟨Z954,(R u96 Z1638 96),(R Z2748 u125 125),Z3839⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
