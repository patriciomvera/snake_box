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
private def s2461108 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136351656640566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218155) (lf 129206509461699) (lf 17181687998)) (node (lf 1712273) (lf 11363446580124630417428) (lf 121510599237781) (lf 3522871)) (node (lf 50031738724379) (lf 103916399648939) (lf 15772442819) (lf 3457393)) (node (lf 3557105701) (lf 5033730115) (lf 132507192090831) (lf 1736839))) (node (node (node (lf 73735) (lf 128657491050586) (lf 73735) (lf 73735)) (lf 11879702699) (lf 14832738501) (lf 3482023)) (node (lf 1220629) (lf 11437260579666835947542) (lf 136903762026697) (lf 3424585)) (node (lf 4093911069) (lf 4094074909) (lf 136355549880520) (lf 3219847)) (node (lf 95668787273862) (lf 117111478853827) (lf 132507192107241) (lf 12215001142))) (node (node (lf 630813) (lf 11879702701) (lf 16040730831) (lf 3178773)) (node (lf 2080579607) (lf 66524279136297) (lf 122610245001371) (lf 3391835)) (node (lf 1302559) (lf 12819325087) (lf 1071986469458690218) (lf 10201636888)) (node (lf 128104984289445) (lf 113263053914246) (lf 1859763) (lf 98966247473176))) (node (node (lf 1695889) (lf 3691405347) (lf 132505178579145) (lf 3309867)) (node (lf 10330428900450345598984) (lf 136901614297241) (lf 121510263619740) (lf 3359079)) (node (lf 8191210140627843104918) (lf 17248542905) (lf 893005) (lf 16107217008)) (node (lf 129205167038635) (lf 8560262142083443769540) (lf 136904768684216) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 128655343566906) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 1679437) (lf 17249018097)) (node (lf 3422740499) (lf 103915996995733) (lf 990910679573217428) (lf 3440955)) (node (lf 102815008792731) (lf 102816351084699) (lf 23891640356) (lf 3424627)) (node (lf 94569275629700) (lf 13356277955) (lf 16040943823) (lf 15704580202))) (node (node (node (lf 1122439) (lf 136355146301546) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 1695823) (lf 3178761)) (node (lf 117108525670547) (lf 105015777091763) (lf 136354006204616) (lf 3162443)) (node (lf 6241624093) (lf 12685107357) (lf 1925227) (lf 3441021)) (node (lf 31338833174565) (lf 954873085387358340) (lf 132507057856689) (lf 13422960712))) (node (node (lf 1679505) (lf 16174686383) (lf 16040714439) (lf 3490073)) (node (lf 84022336846697872777953286) (lf 66524279119897) (lf 990912328639266970) (lf 3375457)) (node (lf 4228112411) (lf 1564855) (lf 1941613) (lf 12214902838)) (node (lf 8560118005452542083208) (lf 1477224663142154308) (lf 3080313) (lf 14228324376))) (node (node (lf 1433759) (lf 12550840499) (lf 1080978823225868432) (lf 3309873)) (node (lf 119307280507029) (lf 101716973658265) (lf 778319) (lf 3506535)) (node (lf 10625473221738958618640) (lf 17248526521) (lf 131957302051020) (lf 1105937)) (node (lf 1417261) (lf 8560262142083443769480) (lf 25502253148) (lf 109963242962996)))) (node (node (node (node (lf 73733) (lf 119860189937736) (lf 73733) (lf 73733)) (lf 1433647) (lf 7315497029) (lf 3162371)) (node (lf 10403094675) (lf 6936804533563976614036) (lf 6376022087) (lf 3350935)) (node (lf 120407194820755) (lf 846779546229620890) (lf 24025874502) (lf 3375481)) (node (lf 2751782947) (lf 15235342531) (lf 62129856946257) (lf 16644104312))) (node (node (lf 1122313) (lf 16040452263) (lf 7449747535) (lf 3244301)) (node (lf 117110136316053) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3342673)) (node (lf 14832345243) (lf 12685058205) (lf 131407546245347) (lf 3383707)) (node (lf 10920724719606218145828) (lf 4899528771) (lf 9445818464107210014896) (lf 14630920282))) (node (node (lf 1417373) (lf 16174686377) (lf 5436465225) (lf 3277089)) (node (lf 711652314142883974) (lf 101717107974313) (lf 6241869853) (lf 3490145)) (node (lf 10805829783) (lf 105015911309471) (lf 7315742765) (lf 13422862408)) (node (lf 58827831877675) (lf 128106595147973) (lf 25233924152) (lf 136349643374616))) (node (node (lf 1187857) (lf 12550824083) (lf 679955) (lf 3424565)) (node (lf 119309428007061) (lf 16711622825) (lf 14967070879) (lf 3441003)) (node (lf 725166411895472272) (lf 17248428193) (lf 1957999) (lf 12080021511)) (node (lf 4094042157) (lf 58829979639883) (lf 208914457788476) (lf 131953475846196)))) (node (node (node (node (lf 1220741) (lf 14631469146) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 14832738507) (lf 3227907)) (node (lf 14161207443) (lf 846776247694688404) (lf 188022797254726) (lf 3227973)) (node (lf 981871590655615122) (lf 4094124085) (lf 136905372803273) (lf 3473785)) (node (lf 3691307043) (lf 4899512387) (lf 1657386792662171696) (lf 11275477032))) (node (node (lf 110512261243017) (lf 62125695688745) (lf 7449862223) (lf 3162383)) (node (lf 7822230220957885309060) (lf 31339772813353) (lf 122610379350219) (lf 3473751)) (node (lf 12684861589) (lf 34638576148511) (lf 131407411962059) (lf 1187845)) (node (lf 10920724719606218129416) (lf 647239) (lf 9445818463007429755056) (lf 16107315312))) (node (node (lf 647199) (lf 3959857203) (lf 7583965257) (lf 3457321)) (node (lf 1253401) (lf 12416639129) (lf 761885) (lf 3424613)) (node (lf 14966579355) (lf 12819292335) (lf 7584194637) (lf 14630821978)) (node (lf 10994736874783114616866) (lf 119310502109321) (lf 136904835801273) (lf 109962437656616))) (node (node (lf 663569) (lf 33538661834789) (lf 14295916691) (lf 3408183)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 193520355475536) (lf 3285391)) (node (lf 1351717) (lf 1153025970829394080) (lf 7584210991) (lf 12483354682)) (node (lf 7315365933) (lf 120410282221763) (lf 17248805055) (lf 14228570166))))) (node (node (node (node (node (lf 1204357) (lf 109963645616186) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 129207314800843) (lf 140753462083774)) (node (lf 1204243) (lf 11363464594523139899412) (lf 119311307415701) (lf 3277113)) (node (lf 50031738707987) (lf 103916399648923) (lf 15705333954) (lf 3482023)) (node (lf 3557138469) (lf 5570601027) (lf 132507192090799) (lf 14630469639))) (node (node (node (lf 188423) (lf 131956025983066) (lf 188423) (lf 188423)) (lf 11879702695) (lf 15906480325) (lf 3514795)) (node (lf 10182836931262867980292) (lf 11437233557518980268054) (lf 119311307448473) (lf 3457353)) (node (lf 6241394717) (lf 11658617006051033448476) (lf 136355549880488) (lf 3375485)) (node (lf 100067236438150) (lf 117111747289283) (lf 141303419363561) (lf 12482723857))) (node (node (lf 9887797121271134814212) (lf 132503030849709) (lf 14966972619) (lf 3162391)) (node (lf 3691192343) (lf 66524279136281) (lf 999920078253867210) (lf 3440987)) (node (lf 2214846487) (lf 1564859) (lf 1071986469458493610) (lf 11275378728)) (node (lf 6789194545579406164104) (lf 1646665) (lf 1728691) (lf 100065759117336))) (node (node (lf 1302663) (lf 3691405331) (lf 941365585509941392) (lf 3178801)) (node (lf 10330428900450345582600) (lf 12416622761) (lf 1826911) (lf 3408231)) (node (lf 1318945) (lf 12819243169) (lf 892973) (lf 16643981317)) (node (lf 129205167055019) (lf 7969930299079227113608) (lf 1153058409375531192) (lf 136350717116456)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 5167996997) (lf 2105593)) (node (lf 5570224147) (lf 99517816152213) (lf 972894631594852500) (lf 3522875)) (node (lf 120407060603027) (lf 855787295844221098) (lf 23891312676) (lf 3473779)) (node (lf 98967322140804) (lf 13624713411) (lf 16040943791) (lf 16107044871))) (node (node (node (lf 1237127) (lf 136355548954736) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 5436465227) (lf 3211529)) (node (lf 117110136283283) (lf 105015642742935) (lf 119311240331416) (lf 3244363)) (node (lf 10805813403) (lf 103916399665325) (lf 1630363545496281162) (lf 3473789)) (node (lf 22542605918217) (lf 954875284410613892) (lf 141303419314385) (lf 1736721))) (node (node (lf 1286277) (lf 11879686313) (lf 16040845519) (lf 3162395)) (node (lf 87421443301523) (lf 66524279021593) (lf 999919527894007962) (lf 3408225)) (node (lf 4228112407) (lf 1564847) (lf 7584194667) (lf 12482723845)) (node (lf 8560118009301034123400) (lf 1477220814650114056) (lf 25233924152) (lf 119856968712216))) (node (node (lf 1695903) (lf 12148170899) (lf 1728595) (lf 3326257)) (node (lf 119307817394327) (lf 136901614280873) (lf 778271) (lf 3539303)) (node (lf 10805829789) (lf 17248526513) (lf 131957302050988) (lf 1187975)) (node (lf 3288703019) (lf 8560262142083443753096) (lf 25502253116) (lf 14228553780)))) (node (node (node (node (lf 303109) (lf 128656283091016) (lf 303109) (lf 303109)) (lf 3288719403) (lf 7315628109) (lf 3187075)) (node (lf 12013707411) (lf 846777897163571364) (lf 6376022039) (lf 3547567)) (node (lf 120409073901723) (lf 855786745484361882) (lf 24025874470) (lf 3408249)) (node (lf 3154452519) (lf 15235375299) (lf 62129856946225) (lf 10200743953))) (node (node (lf 40134926082057) (lf 16040583343) (lf 7449731147) (lf 3260685)) (node (lf 117110136348821) (lf 855785096552431766) (lf 12765570287955625000986) (lf 3359063)) (node (lf 10805813397) (lf 851282596235411612) (lf 131407546245291) (lf 1105925)) (node (lf 10920688686960707141640) (lf 5302198343) (lf 8892402629997261095088) (lf 15704342545))) (node (node (lf 1679517) (lf 8855234388183685070992) (lf 7583965263) (lf 3522851)) (node (lf 819738705199775878) (lf 101717107974297) (lf 6241869901) (lf 3514795)) (node (lf 14966595743) (lf 12819325111) (lf 7315742797) (lf 1736709)) (node (lf 58827831894059) (lf 128107132035271) (lf 141303956185305) (lf 98967321215016))) (node (node (lf 139273) (lf 837769598330101906) (lf 6107586579) (lf 3473717)) (node (lf 6789122479188201341064) (lf 16711622809) (lf 122610177917086) (lf 3457387)) (node (lf 2617548835) (lf 855787295642878112) (lf 7584211051) (lf 12080701492)) (node (lf 7315267629) (lf 58829979607107) (lf 208914457788476) (lf 136351522422836)))) (node (node (node (node (lf 1351813) (lf 15705210986) (lf 1351813) (lf 1351813)) (lf 4228243499) (lf 14027432133) (lf 3326211)) (node (lf 12013756563) (lf 846777897163456660) (lf 188022797254678) (lf 3342661)) (node (lf 1286173) (lf 4094124077) (lf 136905372803241) (lf 3506553)) (node (lf 3691372583) (lf 5167980613) (lf 13577312605488510795824) (lf 12080021521))) (node (node (lf 6198790635083801870468) (lf 11215841098488869093392) (lf 14027448523) (lf 3211535)) (node (lf 1237015) (lf 31339772813337) (lf 122610379350171) (lf 3490135)) (node (lf 14832345237) (lf 1432179320012783646) (lf 131407411962027) (lf 1089553)) (node (lf 101716168335525) (lf 113812943986883) (lf 679987) (lf 16643981329))) (node (node (lf 9961593105864873607174) (lf 3557187619) (lf 101553901283135817486237712) (lf 3522857)) (node (lf 18143619768329) (lf 16711622839) (lf 121510733455565) (lf 3457381)) (node (lf 12819095703) (lf 12819341497) (lf 7584194605) (lf 15704342533)) (node (lf 10994736881380318609451) (lf 128106595131529) (lf 140754200363224) (lf 14228455464))) (node (node (lf 1187977) (lf 33538930286629) (lf 14698569923) (lf 3424567)) (node (lf 7969822190145161560200) (lf 11584834534455804051498) (lf 193520355475488) (lf 3375473)) (node (lf 2751766563) (lf 1153025970560958624) (lf 7449960527) (lf 13422362631)) (node (lf 11879686315) (lf 129206375243971) (lf 16040845503) (lf 119858981978166))))) (node (node (node (node (node (lf 1597573) (lf 14228602938) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 129207314768067) (lf 140753462083774)) (node (lf 5570207763) (lf 11363464596172608667668) (lf 121510330671253) (lf 3359035)) (node (lf 10404224882845128286226) (lf 103916399583387) (lf 7315431461) (lf 3359091)) (node (lf 88253503491431971867082756) (lf 5033746499) (lf 16175194319) (lf 14630838362))) (node (node (node (lf 319495) (lf 136354072559706) (lf 319495) (lf 319495)) (lf 12819243183) (lf 15906611405) (lf 3547567)) (node (lf 99516071190675) (lf 11437260579666835849238) (lf 136903762026649) (lf 3490121)) (node (lf 4093878293) (lf 12685107381) (lf 131957033337000) (lf 3391869)) (node (lf 1384489) (lf 117111747322053) (lf 132507192074417) (lf 12483436602))) (node (node (lf 1286289) (lf 11879702697) (lf 16040714443) (lf 3211543)) (node (lf 3691175955) (lf 31339638497305) (lf 999920078253867162) (lf 3490139)) (node (lf 4228128799) (lf 12819292335) (lf 1062978719843958954) (lf 12080685108)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 15168323762) (lf 102264782405656))) (node (node (lf 1433735) (lf 3959840803) (lf 1080978823360118928) (lf 3211569)) (node (lf 88520954929301) (lf 12416622745) (lf 778331) (lf 3424615)) (node (lf 2214846489) (lf 17248542897) (lf 132507057873101) (lf 16644087928)) (node (lf 102266259734699) (lf 8560226109437932765320) (lf 1153058409375531192) (lf 100067638165556)))) (node (node (node (node (lf 106662426886276) (lf 136351925076026) (lf 106662426886276) (lf 106662426886276)) (lf 15906349229) (lf 5436448837) (lf 2105585)) (node (lf 3422773267) (lf 103916265447573) (lf 990909030104334484) (lf 3277117)) (node (lf 120409073885339) (lf 855787295844221082) (lf 195720318058532) (lf 3506547)) (node (lf 98967590576260) (lf 15235326147) (lf 1080995317913600174) (lf 16107233392))) (node (node (lf 1368199) (lf 16040452267) (lf 5436465223) (lf 3178765)) (node (lf 99516339658901) (lf 855785096552530086) (lf 136354006106264) (lf 3293515)) (node (lf 10537361557) (lf 103916399665309) (lf 1630363545496281130) (lf 3506557)) (node (lf 26940786663433) (lf 954875284611965060) (lf 132506789224625) (lf 1736849))) (node (node (lf 1417349) (lf 132503030833321) (lf 8781650092566125297862) (lf 3277083)) (node (lf 100615582834835) (lf 11511025036863824265240) (lf 1810525) (lf 3440993)) (node (lf 6375858207) (lf 1564831) (lf 7584194667) (lf 12483338298)) (node (lf 8560118009301034107016) (lf 1477224663142154248) (lf 25233924152) (lf 128653061865496))) (node (node (lf 1695919) (lf 12550856883) (lf 745555) (lf 3375413)) (node (lf 88520954912905) (lf 136901614280857) (lf 6376087631) (lf 3359083)) (node (lf 10805829785) (lf 17248526497) (lf 130307833036972) (lf 10201653272)) (node (lf 3020251173) (lf 1663051) (lf 25502122044) (lf 119858847760436)))) (node (node (node (node (lf 565253) (lf 131954818023496) (lf 565253) (lf 565253)) (lf 3288719399) (lf 14027432139) (lf 3195139)) (node (lf 10403111059) (lf 846777897163571348) (lf 5570617367) (lf 3178821)) (node (lf 120409073868947) (lf 1548349) (lf 196819963920422) (lf 3424633)) (node (lf 3691323431) (lf 8338874188302428700867) (lf 62129856716849) (lf 10201735192))) (node (node (lf 79790579942186610048679940) (lf 8781505959783715651750) (lf 6375989319) (lf 3293453)) (node (lf 6641530511650192507012) (lf 855784546461073558) (lf 12765570287955624935450) (lf 3408215)) (node (lf 12684894365) (lf 1564735) (lf 130307900334283) (lf 1089543)) (node (lf 10920724715757726105608) (lf 598087) (lf 9445818464107209818288) (lf 15704662122))) (node (node (lf 1679533) (lf 1466419) (lf 5436448841) (lf 3227941)) (node (lf 819742003801809030) (lf 136901614297269) (lf 6241869853) (lf 3375461)) (node (lf 10671579287) (lf 12819325103) (lf 7315742765) (lf 1736837)) (node (lf 58827831861283) (lf 128107132035269) (lf 141303956185273) (lf 100066832859176))) (node (node (lf 270353) (lf 1482805) (lf 14698586323) (lf 3522869)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 6376103969) (lf 3211631)) (node (lf 2885984291) (lf 1153025970829459632) (lf 62129856929871) (lf 12214919222)) (node (lf 4094009381) (lf 12175256455500821782594) (lf 17248936159) (lf 102266795671606)))) (node (node (node (node (lf 1613957) (lf 16107864176) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 14832771277) (lf 3416479)) (node (lf 14161240211) (lf 1499191) (lf 188021991850006) (lf 3375433)) (node (lf 2214830107) (lf 4094124061) (lf 132506789159081) (lf 3539321)) (node (lf 88858040197222780681601030) (lf 11953832472922519257092) (lf 1657386792661942320) (lf 12080783412))) (node (node (lf 7379382255801213173892) (lf 11216124826914795126800) (lf 14027448519) (lf 3244303)) (node (lf 1677910035) (lf 66524279136309) (lf 121510733373595) (lf 3539287)) (node (lf 14832607389) (lf 12819325111) (lf 131407411765419) (lf 1187973)) (node (lf 128104447402149) (lf 109964519030918) (lf 24830951474) (lf 16644186232))) (node (node (lf 1302673) (lf 3557187603) (lf 132505178595533) (lf 3162411)) (node (lf 10330428900450345598996) (lf 101717107875993) (lf 121510733455517) (lf 3506533)) (node (lf 14966579351) (lf 12819341489) (lf 7584194637) (lf 15704563818)) (node (lf 102816082665643) (lf 128107668971721) (lf 140754200363192) (lf 119858042454056))) (node (node (lf 1319057) (lf 11363464596172608782372) (lf 14698569875) (lf 3473719)) (node (lf 1269787) (lf 11584834534455804051482) (lf 193520355377184) (lf 3408241)) (node (lf 3557072931) (lf 1153024871049330848) (lf 13503521126143666798638) (lf 13422878792)) (node (lf 11611234469) (lf 129207314784459) (lf 17181819102) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 119859250413626) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1053955576194228418) (lf 15973728446)) (node (lf 1812127763) (lf 101716973740181) (lf 990910679573217476) (lf 3391803)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 23891640388) (lf 3391859)) (node (lf 99517413531813) (lf 5570617411) (lf 16175194287) (lf 15704342535))) (node (node (node (lf 581639) (lf 131957099724906) (lf 581639) (lf 581639)) (lf 16040468655) (lf 8707854109071898132676) (lf 3383707)) (node (lf 117108257235091) (lf 11437260579116744491030) (lf 136903761928345) (lf 3539273)) (node (lf 6241361941) (lf 12685107373) (lf 136355079848104) (lf 3416479)) (node (lf 26940786663461) (lf 918844288368394372) (lf 141303419347177) (lf 13422362641))) (node (node (lf 1417361) (lf 132503030849705) (lf 14966972615) (lf 3375385)) (node (lf 3691241495) (lf 66524279119913) (lf 999920078253801626) (lf 3318163)) (node (lf 2080595991) (lf 12819292319) (lf 1071985919098699946) (lf 12214255621)) (node (lf 8560081976655523119240) (lf 40136939708425) (lf 2039929) (lf 109961363914776))) (node (node (lf 1695879) (lf 12282405043) (lf 1080978823360086160) (lf 3244337)) (node (lf 84122774184073) (lf 16711622837) (lf 6376087583) (lf 3457383)) (node (lf 2214830105) (lf 17248542881) (lf 132507057873069) (lf 1187847)) (node (lf 128654538801323) (lf 8560262138234951729288) (lf 7315628093) (lf 102266661453876)))) (node (node (node (node (lf 1089541) (lf 14228717640) (lf 1089541) (lf 1089541)) (lf 8707709976289488486564) (lf 6241755205) (lf 17249018097)) (node (lf 10134659219) (lf 103915996881045) (lf 990910679573102740) (lf 3277119)) (node (lf 102815008776339) (lf 855787295844155546) (lf 7449665575) (lf 3252619)) (node (lf 1368103) (lf 13624729795) (lf 1974385) (lf 16643981319))) (node (node (lf 1630343) (lf 12819226791) (lf 6376005711) (lf 3195149)) (node (lf 117108525703317) (lf 855785096552530070) (lf 1794139) (lf 3178833)) (node (lf 12684861595) (lf 12685058221) (lf 1630362445917274154) (lf 3539325)) (node (lf 26940786647049) (lf 1630279) (lf 9445818464107210014928) (lf 14630469649))) (node (node (lf 1679493) (lf 16174686381) (lf 1712209) (lf 3178785)) (node (lf 100615985504407) (lf 12416639157) (lf 761947) (lf 3473761)) (node (lf 10805829787) (lf 105015911309487) (lf 893035) (lf 13422362629)) (node (lf 1400875) (lf 1477224663142137864) (lf 25233924152) (lf 131951596797976))) (node (node (lf 927837191354318982) (lf 12282388627) (lf 680003) (lf 3391797)) (node (lf 101715094446217) (lf 12416524441) (lf 14967070927) (lf 3391851)) (node (lf 10805813401) (lf 17248493729) (lf 131957301805228) (lf 11275395112)) (node (lf 3288703013) (lf 58829979623499) (lf 208914457788476) (lf 128654940913716)))) (node (node (node (node (lf 1122437) (lf 136352864600136) (lf 1122437) (lf 1122437)) (lf 4228259887) (lf 13758980293) (lf 3219847)) (node (lf 12013723795) (lf 828761849185206420) (lf 6375923735) (lf 3195205)) (node (lf 837756402579759250) (lf 33539064504349) (lf 24025546790) (lf 3449251)) (node (lf 3154436131) (lf 1613893) (lf 1657386792662171728) (lf 11274616849))) (node (node (lf 79791760605864921497911300) (lf 1450033) (lf 7449731143) (lf 3326221)) (node (lf 7822122132367603810436) (lf 1515577) (lf 122610379350227) (lf 3424599)) (node (lf 14832378013) (lf 34638576148527) (lf 130307900137643) (lf 1106053)) (node (lf 10920724719606218145800) (lf 581699) (lf 9445818464106941382832) (lf 16107044881))) (node (node (lf 918828892453732484) (lf 3691421747) (lf 7583965261) (lf 3162407)) (node (lf 819742003734659206) (lf 12416639145) (lf 761933) (lf 3391845)) (node (lf 12819095707) (lf 12819325087) (lf 925805) (lf 14630469637)) (node (lf 10994520702001000833058) (lf 128107668906181) (lf 141303956054201) (lf 102265856147496))) (node (node (lf 401425) (lf 31339638579237) (lf 14295916739) (lf 3359031)) (node (lf 7969822186296669536392) (lf 1531963) (lf 6241787937) (lf 3244399)) (node (lf 10699336765825203077155) (lf 1153025970829459616) (lf 7584211023) (lf 12482723847)) (node (lf 7315234853) (lf 12175328513094859710530) (lf 17248936127) (lf 109963377180726)))) (node (node (node (node (lf 1105927) (lf 16644735096) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 15906513101) (lf 3449251)) (node (lf 7748434236364146507923) (lf 11437260579666835947558) (lf 188022797156374) (lf 3408201)) (node (lf 2214830101) (lf 4094074925) (lf 136904835670185) (lf 3187075)) (node (lf 100617059377319) (lf 112713432342723) (lf 1657386792527724592) (lf 12214255633))) (node (node (lf 7379454313395251101828) (lf 97318524526761) (lf 14966989007) (lf 3260687)) (node (lf 30238650343447) (lf 31339772715033) (lf 122610245066907) (lf 3359067)) (node (lf 8117414157133615939732) (lf 12819325103) (lf 1071986469458690250) (lf 10200743941)) (node (lf 128105521160359) (lf 113263121064070) (lf 1859795) (lf 92369177608216))) (node (node (lf 1433745) (lf 3959873587) (lf 132505178595529) (lf 3195179)) (node (lf 10330428896601853558792) (lf 136901614297257) (lf 121510666272924) (lf 3539301)) (node (lf 14966841503) (lf 17248542909) (lf 7584194605) (lf 16107044869)) (node (lf 129204361732267) (lf 128107668906121) (lf 140754200232120) (lf 128654135607336))) (node (node (lf 1450129) (lf 11363464596172608782356) (lf 121510599237829) (lf 3506487)) (node (lf 50029859676187) (lf 11584825526706189451290) (lf 193520221159456) (lf 3441009)) (node (lf 3020234789) (lf 4765294659) (lf 16175194347) (lf 1736711)) (node (lf 12684992683) (lf 120410416439491) (lf 17181819070) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b608b800300ad 0x3e2417c0b10915 0xe2c29f483185ba 0x1cc43884833871a) (w 0x20d62de85cb0e0a 0x17a441bc61f0e51 0x20ee31d805a9073 0x16c30a87210c75)) (q (w 0x6640cd86158002 0xeec1ff8394907b 0x9a4192830c907f 0x100c27784c29083) (w 0x211637085109087 0x1722423c627076a 0x19da424c6270e22 0x2136388884b8e62))) (q (q (w 0x18b2427c5cf053e 0x402186110e3e 0x214e308800090a3 0x18ba42ac5730a25) (w 0x215e021862f8c2e 0x189c422463b8c76 0x13c4277806e908b 0x216e0ca829e90b3)) (q (w 0x1b6a42ec0c30541 0x45426246db8c42 0x218638186e690bf 0x31441e48638cfa) (w 0x1c9c3894865818e 0x1312434c6d710cf 0x17f2435c5c30606 0x1cc4376486d8c12)))) (q (q (q (w 0x14aa437c7230ddb 0x152c29648718a9e 0x1aa438f869490e7 0x75e10981d690eb) (w 0x19b4109c7310dc1 0xae40ca82810a2e 0xc6413e487784ae 0x219c337487984b2)) (q (w 0xee424c48678b9e 0xf2a276c46d09da 0x1c142de487b876a 0x183c2ee47058c4e) (w 0x10e4288487d85ce 0x174243fc3b90932 0x1a92440c6210e32 0x1b5c28546a58c46))) (q (q (w 0x220644086589107 0x1742442c2db0bbd 0x9542de48878e22 0x1a1631386849113) (w 0x220a445c2db0bb9 0x17b2441c7130c3a 0x1c5c37f488d899e 0x21a42e7488f8e2a)) (q (w 0x144410987109123 0x19ce36d86729127 0x72a44ac7130b99 0x19d244bc2f104a2) (w 0x9441be46758c4a 0x220644081b49133 0x226e13382cf055d 0x210244ec61d0dc5))))) (q (q (q (q (w 0x182c2ee489f8686 0x228e17385dc9143 0x133c30e87250bd9 0x229e3938724914b) (w 0x17442f688a98e26 0x22b617885dc9157 0x1962457c4030995 0x218428946598c42)) (q (w 0xaba459c7191163 0x9441bd48b584da 0x22e62ab8508916f 0x172a45dc2690619) (w 0x22fe30f88bd8e2a 0x1c52325c71f0c95 0x1b4c32448c18c3e 0x1b5a462c71b1187))) (q (q (w 0x1c9c33748c78e4e 0x232e17385de9193 0x1ba466c61f0d99 0xd4c18648cf845e) (w 0xcf445a48d184da 0x234e1da8516916b 0x226a46ac8370ce1 0x4c285489b8692)) (q (w 0x189432d48d7802a 0x189c37085168c4b 0xc4a46cc8870cb7 0x138c27e48db822a) (w 0xf3e22c83ce91bb 0x150246fc5570bd1 0x139425948e18b82 0xc6417e48e388da)))) (q (q (q (w 0x1b84398869c91cb 0xb8c128837291cf 0x9a4192829291d3 0x5400883ce91d7) (w 0x22661718898879f 0x193a45bc2e3116d 0x17aa321c6430e3e 0xed428848ed8aae)) (q (w 0x18fc37c868e91df 0x23c610986d48d1f 0x1ada479c7310d65 0x15fc43646b78e2e) (w 0x23de15b85de91eb 0x177a47cc2ed0bb9 0x4443d48fb85da 0x153c3ad487b802a))) (q (q (w 0x23fe38c85c891fb 0x1722351c7030d45 0x1c4c2e449019182 0x1722482c61d1207) (w 0xd24300490790d2 0x161422f85b69213 0xd2c2c386049217 0x111421d85b68c0b)) (q (w 0x2042b685b8921b 0xeaa487c0470092 0xb5c15649118842 0x245623a84c49227) (w 0x245e1c584170755 0x2142354c71f0d51 0x40408183f307de 0x7440ea84b30962)))))) (q (q (q (q (q (w 0x2146482872483a3 0x246e2a689198bd2 0x247628388390db1 0x247e3d0834906f5) (w 0x1c94490c54f0bd1 0xed424c49238c3a 0x214e3098852924b 0xde2493c9070a0d)) (q (w 0x20e438a49298686 0x1ee42e6854d1073 0xde41b9860d056e 0x1732495c07f00fa) (w 0x17243de492d8592 0x24c63168042925f 0x15c4499c18f0a25 0xb7c0d14935838e))) (q (q (w 0x1c442e787bd126f 0xadc28a86e10c4e 0x7342b8818f075e 0x14742db81c707ca) (w 0x1fc03d805f0ed6 0x19f415149398102 0x1b9c12b80c30c42 0xbac28a87a10f3a)) (q (w 0x15c40c782b705be 0x16dc0e381cd076a 0x1ec252851b0f2a 0x16d228ac08100fe) (w 0x23bc310c5710ada 0x20403f8049008e 0x1c4431386e10cfb 0x1eb428a87bd0b9e)))) (q (q (q (w 0x5e41cb89390f52 0x24f60c788d29277 0xd242ff493f8386 0x12402386209283) (w 0x1b82310c08100fe 0x250e28988499092 0xadc0e1818f0c42 0x1eb428a87bd1276)) (q (w 0x141c1cb89390f52 0x1b5c0bc807f00f6 0x188642387108a2b 0x1ef43d482b70b9e) (w 0x1f415e891e908f 0x63c4a1493980fe 0x14743de88470386 0x16d42dc85710a36))) (q (q (w 0x1fc03d85150a92 0x145630681790102 0x85403886650475 0x185c34b839c908f) (w 0xdfc20683c5108e 0x144c28885970b32 0x189c30f86e10dfe 0x1ce42e487110e2a)) (q (w 0x24dc0e64617834a 0x17c3b5851f038e 0x1bea34bc07f00f6 0x1164423c597108a) (w 0x1ea449dc3b5126f 0x7bc30b46978d2e 0x1c5430f86ff0b32 0x141c34b87bd0b92))))) (q (q (q (q (w 0x152c2b986d702f2 0x14563da85150f72 0x28a30bc0c30545 0x30c24e40a38c82) (w 0x1a5e18a85ea8c83 0x181a31dc63b00b5 0x16562b8859511ba 0x141a4a1c2ef0959)) (q (w 0x153c28349458a96 0x95418a8292928f 0x16f24a4c5bd0bd6 0x13642f4494b84be) (w 0x1844309862d0086 0x1ce403884710002 0xe6417389490ece 0x1c9438381790736))) (q (q (w 0x6043ce817b02fe 0x252628285150f32 0x1ea44a6c4a10f59 0x153c2f549499292) (w 0x25464a387b4929f 0x38433b87310c8d 0x1b5c4a4895092a7 0x2546135800c9293)) (q (w 0x25562e7884d0541 0x145a4abc2cf0f41 0xe5c2464959832a 0x253c3da495b899a) (w 0x9ac13380d692bb 0x1dac058829701e6 0x257e03e807b00ba 0x257618a872512b9)))) (q (q (q (w 0x30c15181ab01bd 0x95413380a10f42 0x19244ae82930536 0x1c6c31386230cee) (w 0x1e5416585cf0e22 0x6043ce817912be 0x25243de85150f32 0x13d4495495d8f5a)) (q (w 0xa942dd83350936 0x6ac16787a10546 0x24ae15b80df01ba 0xf2a4afc46f10a5) (w 0x141a1e5c3990762 0x30c4ab49618736 0x1e743da80a11256 0x189c35986770302))) (q (q (w 0x1c6c31186490e22 0x1e644ae82b70b9e 0x255e4a487bd0a2a 0x384309811f0145) (w 0x449581ab0c22 0x11bc23880c30546 0x95413388890f42 0x1d9c39c89570532)) (q (w 0x5ec38381790f6a 0x1acc33b81810f3a 0x188c32487110c4e 0x257415b85cf0e36) (w 0x25243de85150f32 0x28c17287948147 0x1e644ae81810f3a 0x11ac4ad40a38a2a))))))) (q (q (q (q (q (q (w 0x153c4a585070be2 0xb3c19287a10f4a 0x25740518315051a 0x1e640c0879d0f5a) (w 0x1b5c38387250a2a 0xb2c2e840a38f6a 0x1456167837c823f 0x732311c9050145)) (q (w 0x222603f807b05be 0x165a482c4590b3d 0x99c149492b88b2 0x20dc36c494985aa) (w 0x146c42a87b8906f 0x1ec0e181cd031e 0x69c2cc495780fe 0x153c3cc85730a26))) (q (q (w 0xd240ca87a092b7 0x1ee42da85710a26 0x1ed4040807f12b6 0x28c30e86fd0dc6) (w 0x188c3de85d30f32 0x257612f82a092b7 0x256a4b1c0c30f29 0x11c2e9837b0ada)) (q (w 0x255c03f807d0092 0x187437186230f7a 0x22843da81790146 0x1e72051c6230f7a) (w 0xbc417387990302 0x28e31187bd0146 0x14224abc837129d 0x1ca44adc61f0db2)))) (q (q (q (w 0x259e36a850892cb 0x132a4b4c5030b89 0x153c3da496b880e 0x187436b850892db) (w 0x14224b7c5cd0e26 0x1aa43164971920e 0x23ba4b9c04307ea 0x59427e49758ae2)) (q (w 0x18e4271805b12ef 0x10c31686130bfa 0x8640f885710aea 0x1ee422c89050b2e) (w 0x1d9c39c80710cfa 0x12843d4860b0f6a 0x17a409484d70f5a 0x1b2c37e8729129e))) (q (q (w 0x189c30e861f0dc2 0x142436a86d70db2 0x17722bac7b50146 0x15d43de461385d6) (w 0x18b6051896d12e2 0x1eb425289710f79 0x1ed431687950a9e 0x15c42fe462d8146)) (q (w 0x1e524b6c4e30cfb 0x1ed42a584a50aea 0x153c28445758f5a 0x1b8431386d512f3) (w 0x16d42b883b50a22 0x18242b6808100fe 0x28c3da8049008e 0x15d43dc497b8f52))))) (q (q (q (q (w 0x11f408b457592f6 0x15d64a6857492f7 0x1c424bec0c30935 0x1b2427d497f91e6) (w 0x1e724c0c6b30c4e 0x604285498385ce 0x261e18a85ec930b 0x247a466c8cd0e29)) (q (w 0x1fc03e82b70586 0xf041d583e4923f 0x1843b580490e7a 0x1c1a4c4c08100f6) (w 0x140a4c5c6b50e4e 0x1b4c33f498d8016 0x664289467f8d76 0x264638b86e4931f))) (q (q (w 0x1c1a4c9c7170cf5 0x6542de8513113a 0x26561788798913b 0x144a4cbc45909f1) (w 0x23342e44999832a 0x141a4cdc997119b 0x14ec189499d8a92 0x26860c08508933f)) (q (w 0x122a4d1c98d0b89 0x2ac14c49a5872e 0x26a62b885fe934f 0x17fa4d2c0a11349) (w 0x1c9446f49ab866a 0x229c36549ad8c3a 0x16d42a489a0935f 0x1ca24d8c08100fe)))) (q (q (q (w 0x20e42e548bf917e 0x26d605880fa9367 0x9f24dbc7310df5 0x26e60c0872f0cea) (w 0x84c39149bb8bda 0x26fe2ab8838937b 0x270e3dc89c18b96 0x17a24e2c99b0f51)) (q (w 0x1ef24e3c61d0e4a 0xadc16d83151156 0x1f41a4837b06f2 0xadc45f49c980fe) (w 0x1ed42bf85b4917f 0x27360ca82a29397 0xbcc3cc87950186 0x189c3de867705e2))) (q (q (w 0xc542f68723117e 0x1f41bd8379056e 0x1e843ce825700fe 0x26c43cc49cf9392) (w 0x187c3de86d905e2 0xdf42f88729117e 0x1e9419985490632 0x273c2fd83430b6a)) (q (w 0x1f402380450f3a 0x1e924d8c08100fe 0xcd41a1867712ba 0xc5438883790c4e) (w 0x22fc06185ed0b9a 0xb9c17287bd0f2a 0x22fe03f807d056e 0x234a4aec51d0f31)))))) (q (q (q (q (q (w 0x14643cc87a9032a 0x1c4c2e487bd0a36 0x1c94313861d0dc2 0x16d42a485ef0e46) (w 0xdf42fd83150b6e 0x1e844d888bf06f6 0x20403f807d1392 0x1b2647986c88bdf)) (q (w 0x20e245fc07f121d 0x17ba41cc5c90a92 0xdca2f7c60d099a 0x24e42fc890f930e) (w 0x133403f807d056e 0x1724389861d0e4a 0xc642f649b18f3a 0x26c42f789c29393))) (q (q (w 0x128c4e249b1899a 0x1ec05882e501f6 0x1eb427184cd00fa 0x270e4d885ef0f72) (w 0x1f41b985f906f9 0xb3c48749c580fe 0x243e03f807d0692 0x13344e7c2c31381)) (q (w 0x17bc3dc89c30f2a 0x270c48787a09387 0x172438a861f0e52 0xdea30fc4cd1362) (w 0x1fc03e834905b6 0x155c2f9490f8c16 0xc542f787b9099a 0x1e743cc82571372)))) (q (q (q (w 0xadc17382f1062a 0x1fc03e837b06f2 0x1ef448787a10c16 0x258c15049b18c3e) (w 0x1ea24b1c2b705e6 0x258c2ef84a1132e 0x189c30e86770d96 0x271230ec7230e4a)) (q (w 0x1e7418a862785ce 0x97c30e89c90bda 0x26c419a83430f4a 0x1ee43d684e3099a) (w 0x243c3d0860b0bde 0x26d22f7c61f0f7a 0x1f403d82ed094a 0x187e2ab85068c3b))) (q (q (w 0x1422365c86f0a59 0xe5c28349638a96 0x26d61f187a89363 0x17a24dcc9210f69) (w 0x5e428549c38a9a 0x1b4636986d093a3 0x5a24e9c2670b89 0x16c31f86f90ca2)) (q (w 0x1c0c37385108c7f 0x27561da84990d72 0x17224ebc5d906f5 0x276e1da89d99126) (w 0x16a4dfc9bf0b91 0x188c284463d8c7a 0xf22311c7b50a96 0x1c024eec3b508b2))))) (q (q (q (q (w 0xd7c14949df8e06 0x278e26689be93c3 0xf024f2c2f10a49 0x1841f483eb0742) (w 0x279e040807b0ed6 0x1b8a4f4c8610d71 0x26c08b49ad935a 0x27b602e804513d7)) (q (w 0x17f24f7c5570b2d 0x15fc4dc49f18c1a 0x1a0634986809373 0x1a824f9c12109f5) (w 0x182c2ef49f58e2e 0x27e6305860093ef 0x17a236cc7170db1 0x72c3cc496592ca))) (q (q (w 0x165c4e386fc93f7 0x1cf43b5895093fb 0xcc0c789fa92a3 0x1a8437283cd0a2e) (w 0x174c46f87290e2e 0x1a8603f807b0bae 0x19f4372c9ad0a21 0x1ea422c83b50d42)) (q (w 0x133425284a10f2a 0x237a350c7ad0bde 0xed44da49ad899a 0x26d6040807b075e) (w 0x1b8c39387251359 0xe5c48e49ad8a22 0x1a842ab89ad136a 0x63c28b46a1899a)))) (q (q (q (w 0x26d6305867c935b 0x21b2350c5ef0d42 0x15242f449fb8ae2 0x1c944dc886c93ff) (w 0x279a4dcc6e30e4e 0x26e42884a018a32 0x28043d483b513f6 0x1ee43d685ef099a)) (q (w 0x23d42ba49b98d42 0x1a843dc85ef1372 0x1a8639485f08aeb 0x181a4dcc3530569) (w 0xd0c30349fb866a 0x280e48c87bc9403 0x281600c801d0919 0x281e2de898b0931))) (q (q (w 0x23c628888f10a0d 0x282641284a11021 0x9f2505c38b080d 0x1c7c31c46738ce6) (w 0x252c4c5897c8c73 0x262e3c8806e9297 0x19ce0c086731341 0x283612c82570fe9)) (q (w 0x122a507c51b1159 0x17fa508c019003a 0x28562c38a138696 0x285e2c383550bfd) (w 0x16f2467c02d119d 0x146c30947078e0e 0x286620f84628c27 0x286e1a380cf055d)))))))) (q (q (q (q (q (q (q (w 0xa5c1498139016d 0x15cc2a68596943b 0x18242ed4a1f88b2 0x13644f985ec9443) (w 0x127a4f9c7290d9a 0x288e1da85c912fe 0x15aa4d1c09d1345 0x24f22b4c56900aa)) (q (w 0x174438c87030dce 0x1fac19283728ad7 0x1bf249ec2b7057a 0x289e2f58a25914e) (w 0x126c514c46d1031 0x144a515c4e309de 0x28ac3038a2d8ae2 0x28ae3c087ad00de))) (q (q (w 0x17ac517c5571039 0x234430083150c1a 0x1acc515815502ba 0x1c0c39887250dce) (w 0x1c4c38c87110e4e 0x63c45a80bb0b92 0xb5c13682ad033e 0x112c0ae806e9457)) (q (w 0xe52518c5ff0c02 0x182c5184a338802 0x28d628f85e29463 0x165c370c9b70dc1) (w 0xab40cf8a30936f 0x28ac40f87ad0f02 0x28ae13682d7116a 0xf8a518c31511d9)))) (q (q (q (w 0x28e61cb8a37889e 0x28ee0a7812b02e1 0x8dc51ec18f0385 0x14242cc851302f2) (w 0x1c0c36b87010dce 0x28fe38987190e4e 0xdac13e81790389 0x1a3c19d4a41862a)) (q (w 0x15dc2bc833b80b6 0x290e0fe830a8d1f 0x17aa522c4a70bc1 0x1faa523c7270e4a) (w 0x10c185818304d2 0x1c3c42c86310452 0x136426786991032 0x138c22b84fb073a))) (q (q (w 0x145c303859f076e 0x28fc0c785710b2a 0x1eac3a987ad0386 0x1c0c37387010f02) (w 0x1c5438b86cd0e32 0x155c28481790a0e 0x165638987270dae 0x1f2406182c301c1)) (q (w 0x1652018c0310072 0xc42cac37302c6 0x20741e1837302c6 0x1c6c36986490a3a) (w 0x1fe428f881f0b92 0x1c9c3928a311456 0x207c40e85c90e26 0x2072518c51f0a3a))))) (q (q (q (q (w 0x1924018860d0b2a 0x207c2e4871b0da6 0xf0c1b981630c16 0x7122caca2b0ff2) (w 0x9f41518179031e 0x1ca438b86710cf6 0x155c06182bb0bd6 0x183c522881d0f92)) (q (w 0x71651587f904ae 0xa8c01c80c30f91 0x29040bc818f039a 0x1cc4337867704fa) (w 0x172438987110e4e 0x95c0e2881f127a 0xc54192836d0fd6 0x28ac3fc8a310b2a))) (q (q (w 0x165626785e8838b 0x181c42c867b9032 0x1eb42ab85990ae2 0x1c4c39387250f02) (w 0x8dc38c87030e02 0x1724128881d048a 0x7160e2860b103e 0x144a518c51f1489)) (q (w 0xa8c14f80c70d1e 0x14740c7881d147f 0x9f40bc81cd0386 0x1cc433786e70cee) (w 0x1c6438887270e06 0x207c15e85c90e26 0xc943f582571462 0x1eac3bf8375062a)))) (q (q (q (w 0x71451587f905ee 0x129c2f14a318072 0x126a522c51f1483 0x114c1db846d10ca) (w 0x167428985111032 0x18042b884e310b2 0x1d4c3bf87ad0bfe 0x1b9c38087810f56)) (q (w 0x1cc435987190e06 0x292640f85c90e22 0x944122881d148a 0x28ac3fc8a31046e) (w 0x147c2ee4a31838a 0xc40bc8a3c9497 0x19dc324827d0546 0x1c9c39886d30cde))) (q (q (w 0x173c38987110e36 0x95c15d8a4b103e 0xc5419281630fd6 0x30c0e2837506f6) (w 0x28ac3fc8a310f92 0x9f60e28a4a8063 0x9f45158a490ff1 0x8dc1288245103a)) (q (w 0xa7a018c1c50062 0x1a620e2c217042a 0x10c1ce86310e1e 0xc7c13ec4d70706) (w 0x17ac2f485070642 0x1a66470830a8cdf 0x138c2ab866f12f9 0x1d4c3068607103a)))))) (q (q (q (q (q (w 0x1992337c5710f56 0x18be11d80430c5e 0x17ac22b8321063e 0x20742ab85990b2e) (w 0x19bc3d587530c1a 0x30c15182a1043a 0xbbc3e483c3034a 0x1c9c39286d704ae)) (q (w 0x1c6438187010e26 0x1c4439886b30cee 0x1fe417187eb0b96 0xadc178881f1456) (w 0x18a401b466f8062 0x18440a2871f01c2 0x263c1dc8001107a 0x25f424f846f08e2))) (q (q (w 0x1d4c3bf860109c6 0xa8c15080c30f56 0x1b9c33b86b30c92 0x1c6c38187310da6) (w 0x30c2e787190e22 0x1fac33782571352 0xbbc171881f0f92 0xf0c01882b705e2)) (q (w 0xc651587f9034a 0x127a308ca270b2d 0x30c15d82a30cfe 0x15c449b464984ae) (w 0x19be1da85570bfe 0xc4407851b103a 0x182c456467f8c16 0x133c40c467f8cfe)))) (q (q (q (w 0x22b62a685ea8daf 0x15ac11a81e31036 0x9141b9893d062a 0x133c0b1881910b2) (w 0x181c271899b09fa 0x1c9422c87810f5a 0x1c5c36687130e4e 0xc440785c90e2a)) (q (w 0x28ac3fc867f103e 0x1c6438186e712ea 0x207c018880f0b92 0xaf445e48598cfe) (w 0x1b1c31a48bd8e2e 0x49c13f46358086 0x5941d9833a91c3 0xcea49bc4fd093e))) (q (q (w 0x87449b84eb09d2 0x116406182a10546 0xadc17b87ab0efe 0x1c5438b86cd04ae) (w 0x1c4439886b30cee 0x1fe417187eb125a 0x216417787c91456 0x19fc40f8031101e)) (q (w 0x136419085ec8677 0xcec306881c8cef 0x15c427186028677 0x1c04366859d09fa) (w 0x1c6438a87030e2e 0x58c40e84590b92 0xdd41bb823704a2 0xcec018880f064a))))) (q (q (q (q (w 0x2372359c67f103e 0x15c41bd860302c6 0x11644828597046e 0x94434b837491bb) (w 0x1c9419d88dd103a 0x1c0c38087130e4e 0x1c5438b86cd0e32 0x1acc3f582bd0b96)) (q (w 0x19fc40f8a2b0ff2 0x13f234bc031101e 0x180c2da84e3089e 0x9441bd816312ea) (w 0x1a5c2a48859103a 0x1b9c19d8031101e 0x1c5c36687190e06 0x1fac15e85cb0e2a))) (q (q (w 0x207c51587f90d66 0x26a447746978cfe 0x1c6438186e70676 0x1f2417187eb125a) (w 0xc4407869705de 0x1802018c67f103e 0x18e402d433b89c6 0x49e09385ec80b7)) (q (w 0x15a31cc1e10615 0xc3233fc5650ace 0x291c389469782b2 0x1b9e09583768d67) (w 0x19c2377c7270ddd 0x14dc26446718e2e 0x1c0601c80fa8a6f 0x1bca38ac6b30b99)))) (q (q (q (w 0xaec42e46f38e06 0xc61a180308e07 0x1662226c4030899 0x11042dc4725846e) (w 0x100c26148598b62 0x3e601c80f891bb 0x282a48bc01d122d 0x1f451d4937882e)) (q (w 0x62e00d818a927b 0x6320c4c01b0311 0x741d649758036 0xe9e00e83a6875b) (w 0x6821d5c01d0755 0xb40d141a1805a 0x2e600c80b88347 0x34a06bc02b01ad))) (q (q (w 0xac06a40d38056 0x34601580d081ab 0x75a0b8c07d02e1 0xa401e41d783d6) (w 0xee014803a807b 0x2da0f5c07f04a5 0x6405a40b78032 0x94e0408464816b)) (q (w 0x11a2231c08108c5 0xa401f44658102 0xea600e83a8807f 0xef21dfc02f077d) (w 0xbc1e043bd805e 0x119e04084668783 0x2862234c01d1221 0xb9c47549118102))))))) (q (q (q (q (q (q (w 0x6360fe818c9417 0x116a01bc011006d 0x4401a445b80f2 0xd600a839c8023) (w 0x3220cec0250339 0x4c0c240c98046 0x8ee03b823a830b 0x8f20b4c07502d1)) (q (w 0xadc49c423d80ee 0x18163068604873b 0x291249cc2d91435 0x15cc4774a1985ea) (w 0x268e04d89a29437 0x219241ec0251079 0x155c4b248658046 0x186630c800092cb))) (q (q (w 0x10a000c61b0001 0x18c4021461b8c66 0x10e31b80428c63 0x16f20bbc65302ed) (w 0x1c242de46338e16 0x16f638685bc8c6f 0x1b12329c6d30d75 0x1a4c34546bb8da6)) (q (w 0x5de34981768d17 0x1a1a349c7310d7d 0x1c9c36046878e4e 0x1b0639387068d7f) (w 0x195a31bc7170c6d 0x1c7c32e46578e3e 0x197e390865e8cbb 0x186232ac70f0ca9)))) (q (q (q (w 0x1be430d46198e1e 0x1ab636386ac8c37 0x2335c6910cd5 0x1a4402140018d22) (w 0xae015800c8087 0x32033c0670019 0x7c00646918e66 0xa6014800c803f)) (q (w 0x32016c02d0019 0x18c006402f805e 0x196032800c80c7 0x32362c7690019) (w 0x1e1400646c78ed6 0x1be63bc800c8da7 0x32383c76f0019 0x1dcc00647098eda))) (q (q (w 0x1c363be800c8e17 0x32387c7890019 0x1dd400647178f22 0x1c863c0800c8e3f) (w 0x1ba006c78d0019 0x240374007800e 0x1be39b806e8013 0x4201bc021006d)) (q (w 0x1cc01b40118042 0x460398010806f 0xea01ec0170079 0x5c01f403b802e) (w 0x63600d818c807f 0x7a348c00f0d21 0x5c014401f8e6a 0x1b1639d86c48053))))) (q (q (q (q (w 0x1ba363c73d0d8d 0x1d64369406f8e7a 0x1be63a686f88da7 0x1c22383c7430e0d) (w 0x1d1438547098e82 0x1c363a8870c8e17 0x1c5a387c75d0e1d 0x1d2438f47178eca)) (q (w 0x1c863aa87208e3f 0x1422006c7610019 0x8042a3472782fe 0x10141ca42018a7e) (w 0x1cce1d384868e63 0x62239bc14300b5 0x1d6614b82950412 0x80402b47698156))) (q (q (w 0x21e23b5c4b909ba 0x8042b7476d8302 0x1254151476f8a7e 0x65436085170ee7) (w 0x6c00c829a8eeb 0x1df602981168ef3 0x1db43c0c8d50bd5 0x1da23c2c3190aae)) (q (w 0xe8c3b7476984d6 0x133c36947898716 0x1e4605880f48f1b 0x17be2f784db0ed5) (w 0x1dae13584790b89 0x2356245813b090d 0x1fea513c5010019 0x9ca515c7cb0186)))) (q (q (q (w 0x1ec01f4a318006 0x28ee0c4829a807f 0x34251ec15d01ad 0x14042e24a4582ba) (w 0x6414b4a4788ee 0xcc1e64a498036 0x153c4134a4b88b2 0x56408b4a4d8aae)) (q (w 0x29462b9852a949f 0xf02529c4cf1041 0x10fc2334a55888e 0x295e0ae80d488cf) (w 0x296622384430729 0x296e2a3820103c9 0x5c252ec06d0886 0xcc0dc4a5f82a6))) (q (q (w 0x56408c41b98596 0x298e2a787fc94c3 0x299616182c10f7d 0x29943ea82cb0f85) (w 0x299e061849e94cb 0x29a605983310529 0x18ea454c8a9129d 0xfa2535c45708a6)) (q (w 0x2092223c43f088e 0x77c2a14a6d899e 0x29c612f829e94df 0x29ce3e982bd0fa9) (w 0x29cc16082c70fc9 0x29d6272881894e7 0x22c638c81951161 0x1aaa53bc6c10e25)))))) (q (q (q (q (q (w 0x97c3ba4a798c32 0x194630d86508eeb 0x190c0644a7b82d2 0x50c080810302d2) (w 0x29f617985de8c87 0x1b4a53fc681053d 0x1ec63d88009000e 0x2a0603c807509f9)) (q (w 0x29f2541c4590799 0xb842ef4a7d894a 0xbcc2f242e1894a 0x2a1636489968bcb) (w 0x1a2436181d105f5 0x209c22c881283a3 0x2a1e0b183788d13 0xa0222ac45509f1))) (q (q (w 0x231c464850b134a 0x2a2612785b4934b 0x1432545c443126d 0x115c2cb4a8d872e) (w 0x1c0164a8f8ab2 0x54c1bc4a918012 0x165c11c8a6a9527 0x87c0d842398b32)) (q (w 0x1c144b34a958432 0x1ca4338876c92cf 0x14642f14a979392 0x2a6e43086329533) (w 0x5160a6814509f5 0x53626b8a7b09f9 0x32253dc8370bd5 0x32624f84990116)))) (q (q (q (w 0x127a22ac4d708a9 0x1b4427d4a9d876a 0x12942ef4a9f8e5a 0x11441d983cc9543) (w 0x51c04381068767 0x1c004870a810f 0x105423141478f3a 0x213e0ca884e88a3)) (q (w 0x1c9a551c5630bd5 0xc5c47047278ac6 0x2134538431784b2 0x1dea426c1950b96) (w 0x8601380211506 0x2d23bdc12d0919 0x1322470c12d0122 0x4042594a8382b2))) (q (q (w 0x265c09184fc954b 0x115c328412388b2 0x13ec27c814302d2 0x13462688aa48ca3) (w 0x2a9623e826f0b89 0xe9a541ca830985 0x18ea553c38907a2 0x18fc27e463b82ca)) (q (w 0x60445c4aa99502 0x23b618c88ec9557 0x13e2535c07914d5 0x1262556c9c9135e) (w 0x2ac61d88aaf88de 0x104622b84110b2d 0x2722559c3b50791 0x23842464ab5953e))))) (q (q (q (q (w 0x105c1d34ab7898a 0x29c255dc38b1573 0x26bc2f44abd832a 0x2b062af85ea957f) (w 0x136431d4ac38636 0x11644cb845509fa 0x136418e85ec8c77 0x135c2ae85e8958b)) (q (w 0x15765618ac51262 0x2b1e03c80770b39 0x258a319c6db0c65 0x1a2c3974ac98302) (w 0x1c8c34984b09597 0x2b3e2ab87e0959b 0x5d60ba81ed03b1 0x123a0f6c397090d))) (q (q (w 0xaa568c019003a 0x170452d4ad38012 0x11bc1d8849c94b7 0xa8410e82a28763) (w 0x2b5616a82ac843b 0x2a8a56bc25b0d81 0x18cc2834aa3863e 0x2b6620580348c67)) (q (w 0x141a56dc8c70df9 0x172a0f6c5bf03da 0x28fa447c597111e 0x65436a82131096) (w 0xc4a51fc2571342 0x144a56ec30d03fe 0x13a45334adf8dc6 0x1ca436c850695c3)))) (q (q (q (w 0xe261c483c095c7 0x2b961db83b90c29 0x145a473c8e70799 0x2ba624e8ae793d2) (w 0x1422575c0b10529 0x110c2644aed8306 0x2bc60b184fa95df 0x32579c7050e45)) (q (w 0x147c2f04af58aae 0x2be616d88a095ef 0x170c3aaca050ea9 0x1bc0ab84ca95f7) (w 0x18042c38585080e 0x14027886d11ea 0x28540374afd8b86 0x149457e84ef09e2))) (q (q (w 0x2afe55f899695ff 0x138c2fe8571108d 0x342ab8459157e 0xc1da8aff0a36) (w 0x211e2e98751000a 0x6543a182f10391 0x1ae44308517031e 0x6c57c874914ce)) (q (w 0x211c3a883b5002e 0x1400184a50e12 0x170c2708a110942 0x1334025804f09be) (w 0xd0c4fc484795f6 0x2bf63048afc95f3 0x1cac4ef89b50b2d 0x342ab84590bd2))))))))) (q (q (q (q (q (q (q (q (w 0x1d4442384e315fa 0x137c2708a110942 0x12c002804f0006 0x211e57d84cd0b86) (w 0x177a3c0c78104fd 0xb0c4aa4a1185ea 0x211c38b82550186 0x1d524aac0050006)) (q (w 0x229c2f68755899a 0x9440e64afb8b86 0xc5457d890295fb 0xc42387170ef2) (w 0x6044b74779800a 0x5c00d8afc92df 0x2bf6163896e95f7 0x28c61a183491461))) (q (q (w 0x1c2438282c9110d 0x57436980f308da 0x1614037815309e2 0x5c2ff86010b0e) (w 0x1c5c3bc870b04aa 0x640018005108e 0x1c223bcc7791462 0x28c43a482e512aa)) (q (w 0xc2ff83350552 0x11b441a42a9800a 0xd3430084f10da6 0xaa42c3858500de) (w 0xc423871704aa 0x18343bc82b7000a 0x1de62e187548553 0x1400182a915e9)))) (q (q (q (w 0x221e42885ea8553 0x25560cf83450565 0x2462518c3190e29 0xc42387170ef2) (w 0x372154c2a9000a 0x3cc3a047798186 0x2bfe11381ea908f 0x70a44ec5731139)) (q (w 0x16642e58237056e 0x227437f87110e86 0x5c00d86370e0a 0x11b43694b018a96) (w 0x1400184cb1607 0x97c5808b0588d6 0x12c1a1874d105a 0x112c2b887490e7a))) (q (q (w 0x68c001800d088a 0x13c02680050eba 0x2c1e03785890b0a 0xc26684c30f19) (w 0x1c940e14b09800a 0xb04395874313be 0x2c244e085e9056e 0x1c9600b801b08d6)) (q (w 0x1d14584c3250615 0xc12f82570df2 0x2c04585c2a9000a 0x15c458387250e92) (w 0x79c0d184450896 0x342a5804d0e92 0x1d7400280030b0a 0x166a392c06f0b12))))) (q (q (q (q (w 0x70c3a88237078a 0xbc428881c90a3e 0x18cc3a186ff0dc6 0x6c44e86370d82) (w 0x97c1e2c54b002e 0x182c30083430e9a 0x2c141a181168b37 0x1d94305859b0c02)) (q (w 0x15c43a4804b0e4a 0x161400684450896 0x1d740d180050006 0x1be22cdc06f0b12) (w 0xc12f8b0b0686 0xb9c14b4725800a 0xaf45248744913b 0x172a582c2a9056e))) (q (q (w 0x22ce0ca82c11166 0x2c1e154846b0b89 0x1d2458083c50ec9 0x15c40028003001a) (w 0x1d742818b070e4a 0x8b411880050b16 0xf163a4859b0b0e 0xb8c148836b0385)) (q (w 0xaa400c80170036 0x16640e28a6a86d7 0x229c4ef884b1546 0x1c4c38c871109b2) (w 0xaf42e589c1111e 0x22cc3a1836b0e16 0xc30587170aae 0x16ec39a8005001e)))) (q (q (q (w 0xc2788b02838b 0x68c0e2436b800a 0xc300860d001a 0xdac1a68069000a) (w 0x1d242b883c50282 0x6400d889c838b 0xbcc079436b8552 0x1d422cdc019002e)) (q (w 0x147c2888725876a 0x6543a182f10392 0x95c15d82a3031e 0xc00d836b0e16) (w 0x30c2b88017000a 0x1ae435e88610d02 0x54c2cd870912fa 0x182c30084e302ba))) (q (q (w 0x54e1a680050006 0x173c38982570d81 0x140018717057a 0x13c4300436b82a6) (w 0xf140e2836a8b37 0xda414c436b8e92 0xaa400c801b052e 0x186c34683228ebb)) (q (w 0x1a363ae87448647 0x97c388884b0545 0x25f244ec1950186 0xb9438485cd12fe) (w 0xc00d8b05052e 0x138c1548019000a 0x1c5c1a6868d0c02 0x1d14002800302a6)))))) (q (q (q (q (q (w 0x1d241e281c506d6 0xd7c1b0829082a7 0x6400d86070bfa 0x24543c641c58552) (w 0xaf439089c1099a 0x18344168717001a 0x17f41a1834d0c16 0x134025804f0c0e)) (q (w 0x140e2870b0e7a 0x11d450241c58006 0xa4639084cd0f1a 0xdae00280031392) (w 0x1d221e2c0c70935 0x17fa0e2c153038a 0x1a04151468d8c16 0x20b60a985fe8e7b))) (q (q (w 0x211a3aac7551381 0xc344be836d06d2 0x6400b84bf147a 0x1c4447984e30552) (w 0xdac37c875508d6 0x1c2c2e58713114e 0x20b4306800d0eba 0x54c3468717160a)) (q (w 0x71400180050e92 0x1e344c3830c86d3 0xdac37c836914c2 0x1c2c2e58713114e) (w 0x1c5c582882d0eba 0x1d24154804b0d1a 0xc00281c502a6 0xdae1c083f486d3)))) (q (q (q (w 0x18dc0e8436d8866 0x97c39d8735001e 0x152431b86a083a3 0xc640e8870f0a86) (w 0x110c3a6825f09c6 0x13bc369846d0f1a 0xa620e8c003000a 0x1d141adc29706b6)) (q (w 0xd340f2806f03a2 0xda419a83430696 0x6400d8153038a 0x54e3a482a9009a) (w 0x71607b816d01ad 0xa420e8c4750919 0xa82148c0050006 0xc7c5604369817e))) (q (q (w 0x1a8620785e8897f 0x2a623a4c51b15f5 0xed4324474d8c1e 0x65456f4755832a) (w 0x2b4423a84de8ebb 0x7400c804f0916 0x13944be404b8096 0x78c1aa8312905b)) (q (w 0x261e1aa830a908f 0x281627f842f08b5 0x68251ec60d1281 0x8bc0d04a618462) (w 0x2a661a98606845f 0x168e30385a30c01 0x2b062c484ef0c0d 0x130c56fc44b0a7d))))) (q (q (q (q (w 0x29261548a489603 0x2c0e20185810a7d 0xcea582c4a50095 0x155c55f833b8692) (w 0x12843a881530522 0x1d24006860b0096 0x1c2416287430097 0xc524870b160a)) (q (w 0x722148c2b7000a 0x1d4429083b5135a 0x1d2600b801b0946 0x58c266833b09f5) (w 0x6400b80fb15a2 0x1c2c164874102a6 0xa4438b82b71492 0x26b600180050e42))) (q (q (w 0x1d243a88251127d 0x218436889ad0946 0x6c2e487190e36 0x1d041638743002e) (w 0xadc524870b0592 0xc39082910e2e 0x1d2407d493f800a 0x6400b825106e2)) (q (w 0x13fc51b870c8e93 0x2b440b184cd076a 0x1b4400e801901f6 0x63c28b83af0e36) (w 0x1d0449f87490386 0x1d0c00b801b0592 0xadc524870b058e 0x1c5c2e4871910c2)))) (q (q (q (w 0x1400187210522 0x6425187248033 0x1d240e1818f0a2e 0x172449f871910c2) (w 0xb1c3a180170036 0x292438582c90e82 0x1c841488717056e 0x126a00cc0050006)) (q (w 0x1742148c46d09ca 0x291430047258032 0x4631480108e83 0x181c2a1835303c9) (w 0x134036843f0876 0xd240a9462982a6 0x23641e381b48e93 0xaa43a482ad031e))) (q (q (w 0x26140c0875102a6 0x1c6432c8713118e 0x1d120dac0190ba2 0x7220dac1b51492) (w 0x6c0da87430ad6 0x6e3a88019002e 0x6e00d88a10ec9 0x12e00280030095)) (q (w 0xab4158834701a1 0x6d60a982a90006 0xc06880690341 0x15ae1a482ae878f) (w 0x2c1402581b5078e 0xaa400280030e42 0x1834290404b82a6 0x6d60a983490c02))))))) (q (q (q (q (q (q (w 0x1d440da84e31445 0x6c00280030e2e 0x2ec2b5401b8096 0x6e0a982a90036) (w 0x18a41f184a31489 0x1c3c303815d00de 0x163c2b9856f0e42 0x5c002804f0006)) (q (w 0x54c0cf804d003a 0x147457d404b8ae2 0x21840258512809b 0x1c9446c8719075e) (w 0xab40c782af0032 0xd2400d804d001a 0x1400182a902a6 0x182c50c87408097))) (q (q (w 0x6c001804b0eca 0xaa40a98349055e 0x68411885fe8097 0xd24156860b009b) (w 0xab2037c1530552 0xd2402582a9009a 0x183429141b582a6 0x6d6025806f036a)) (q (w 0x1b41d7825307c9 0x13c30681a111b2 0x63c00c801d002e 0x1bc38b81b5009a) (w 0x6c1a482ad0096 0x54c15480050006 0xad410881a0802f 0x126c24c80bb15ca)))) (q (q (q (w 0xaa439d8735001e 0x139424d80c102a6 0x11b456b86c104ba 0x1d82007c1530692) (w 0x6c42ff85930c1a 0xad40c78a610a26 0xc38382a901a2 0x6e0a98349000a)) (q (w 0x13c4300860d15e9 0xd2400280030036 0x3c369401b82a6 0x196416c87090036) (w 0x1c44479871910c2 0x25bc0c085c90e26 0x1c2c00c82d70e0e 0x54c16d8717059e))) (q (q (w 0xe0028003002e 0x1262002c57f0bfd 0xed4007c46d09ca 0x6628d85e2802f) (w 0xd2400dc2d70565 0x5f412d8280803b 0x1c7c4dc86f88097 0xac12a825704b2)) (q (w 0x37a026c003005a 0x2a54289404f835e 0x10d424d406f8326 0x4dc0b84153893a) (w 0x6be09983788327 0x45a0d8c1fd03c9 0x29dc2e441b5825e 0xaa625180b484bb))))) (q (q (q (q (w 0xe9a1e3c0af0959 0x212450d44358846 0x17a433b827c8ad7 0x28fa13ec8a70d82) (w 0x29f405a45938572 0xc3a2f1c5c3091a 0x15a314c13d0262 0xc50e40578006)) (q (w 0x19fe001867e8da7 0xb2017c003005d 0xc033402d8006 0xae001802a80cf) (w 0x17ba031c00300c5 0xc03245ef8006 0x1c960018a9080cb 0x1ec2001c00315a5))) (q (q (w 0x11ac23a849909ca 0x1cd602f805d00c2 0x1e6239dc37f155d 0x70a3a0c18f0386) (w 0x1fc03d81c70bb2 0x11c024856e8e87 0x15cc3f747458a36 0x1d4609c80b48e93)) (q (w 0x1e5400480070e11 0x11d457789148ec3 0x2ac05981188ecb 0x54009850c9093) (w 0x1c004871e8a1b 0xd3430048d98f42 0x26162b08960927f 0x26b6212813d00ad)))) (q (q (q (w 0x15a50cc2710e3d 0xaba196c32b065a 0x2ae2117c2b1045e 0x16ec3b94a1d9066) (w 0x28de2a5852a8ee7 0x28fe28d82df0bb9 0xfaa524c2510b61 0x1222530c3e90712)) (q (w 0x121c3d64a778162 0x26404b85c49523 0xdec1a183328133 0x10d61c68434952b) (w 0x19ca557c8c70d69 0x164c3cc4ab98572 0x243c17882f70f42 0x155c17381470666))) (q (q (w 0x174023804500c2 0x177c3b3807100be 0x1fc03e892895a3 0x1e1456bc7a515a7) (w 0x2bee1c683a695df 0x177c15b8aef1329 0x260e2ef898315a2 0x1fc2a4854f1395)) (q (w 0x2bec54849958102 0x1244c187b90a32 0x260e2ed85750b7e 0xeaa4e5c1150991) (w 0x182c4c14ad1871a 0x129c25080b89307 0xcc3a187988173 0x116428b83cd031e)))))) (q (q (q (q (q (w 0x1eb42528795076a 0x1144ba80b90f52 0x84c13a8983008e 0x2e636e86a50daa) (w 0x16fc2508afb0919 0x12405c87ad0d4b 0x1e6205cc9830aea 0x12844c4851f1556)) (q (w 0x1d1444446dd9306 0x26843cc87430346 0x25d44c1805f0a92 0x17ca3a2c04704ea) (w 0x13641908517137a 0x18643a18631031e 0x60c0be83990f32 0x261445c85071342))) (q (q (w 0x1b743d483b50aae 0x14044ba86c70106 0x1d9c03880470e72 0x17ce05c82751306) (w 0x17cc3da80a312c5 0x260a05cc9830172 0x140436345f3929a 0x123431680ab0dbb)) (q (w 0x1e742f98afb0f5a 0x15d42df80490172 0x15fc2d940b99306 0x2226040807f0be7) (w 0x1b543d888f3001d 0x16fc29a87450992 0x24425087a9076a 0x140436380ab028e)))) (q (q (q (w 0x15d44c186a50c5a 0x17c02e87ad0092 0x21dc3d0474580c2 0x146c3cc822f0302) (w 0x51c3a288890bb2 0x140436380ab011e 0x1ea4050862d076a 0x1ee43d684a10d4a)) (q (w 0x17403080490172 0x260c2ba85c100be 0x1a964c885108173 0x1fc2d985f50b71) (w 0x155c49347458102 0x2e43de839710ef 0x1e7405586c69113 0x1c4c463850b0302))) (q (q (w 0xf5c3cc84890b92 0x22243dc87450a3a 0x16fc0248ad1074e 0xe341cb80b90f7a) (w 0x22262ab891c8e8b 0x1a6c0a38aa30085 0x1eb401a848d0156 0x17439c806109b2)) (q (w 0xf0c2df807100be 0x1b1c2f4891d881e 0x188c28385010e76 0x1c4446388a711e6) (w 0x138c2ab85c90e26 0x1ef2311c0b90f7a 0x1ed24a6c0b91202 0x12340538a1f0dba))))) (q (q (q (q (w 0x1bfc2df84a9095a 0x188c05c87a9129a 0x16d2254c5bf1522 0x121c316857f0c1a) (w 0x16fc040807f0f5a 0x12a63a284a90f72 0x1234311c0a70959 0x14043d686c7090e)) (q (w 0x11c024856d15f6 0x2e41e184a90b7e 0xe5c39d891c8dbb 0x229c47985070bd2) (w 0x17243898711118e 0x2e43de854909c6 0x1ea42b685010d8e 0x12a402480470dba))) (q (q (w 0x28c2a789708953 0x1b7605c87bd0f6a 0x1ec424680910989 0x214c49884d50f5a) (w 0x70c0c7851706fe 0x5f41cb840f0f32 0x25c428389a10306 0x17439c80610bd2)) (q (w 0x1fc03d807100be 0x20c25485bf0ece 0x229c46385010d8e 0x172438c88610e26) (w 0x1ea226ac0b90f7a 0x70c28e818f11a6 0x1d1603f807b039a 0x197412d81db02ed)))) (q (q (q (w 0x1ce431889310c32 0xa120bbc76700e2 0x23244538321024e 0x5dc0c88618824f) (w 0x1ce403886310ece 0x1e8404782b082ef 0x145c3d68195091a 0xe5c093817706fe)) (q (w 0x1db40c0850b00de 0x1d143cc81a1058e 0x155c2b085630f72 0x1840a3897509aa) (w 0x16fc02f805d008e 0x1b1c04185290b82 0x2324463871d0a02 0x1c6443086590e26))) (q (q (w 0x5de05c87bd0b92 0x1eb20edc0ab0f59 0x5e42858397091a 0x16fc0bb81db052e) (w 0x231c28086c70b82 0x2e43de85c90e26 0x155c2f987b882ef 0x2bec28383d70a92)) (q (w 0x76c3d6848d072e 0x16fc040807f0092 0x1c4c46385010d8e 0x2e43de86dd0b92) (w 0x1e6449a85b283b7 0x15242ab81810f72 0x2bec283850b07ae 0x1fc03d8049072e)))))))) (q (q (q (q (q (q (q (w 0x218438988c70102 0x2e43de85c90e32 0x214c33b893084b7 0x1d9c0388739076e) (w 0x145c0c789b8850b 0x1b0412b87a1050a 0xa1645385c108da 0xa142b084d30bd1)) (q (w 0x11b436082590f4a 0x23c02589150f62 0x16fc24680a10122 0x140436380830952) (w 0x2a8c38c88611192 0x1c4c4538177056e 0x96c05c87bd0b92 0x51c02386dd12ea))) (q (q (w 0x18402f805d03b6 0x12243d6404b8f5a 0x25720bbc04b0b7e 0x2ac0a389e70302) (w 0x141c2ab87b90d8e 0x17c02e80610a16 0x2bec1c6839702ee 0x16fc02587ad090e)) (q (w 0x2e43de89070092 0x1ee430689948097 0x1c4c45385e90aae 0x1ef402584cd0b92) (w 0x220c2e4404b8172 0xad40df82ae8173 0x76e17181c282ef 0x1b4a12dc3910781)))) (q (q (q (w 0x25c2142c297011e 0x101426144a98a96 0x13564a885c489a7 0x10be21784390b2d) (w 0x13142e2826913d9 0x11f442f44398096 0x17ce44d87a08b67 0x1712363c1a10565)) (q (w 0x5e414946d38612 0x253c28486dd862a 0x99c56a471d8a9e 0x217e23a87b08e8b) (w 0x1cca441c00b0169 0x2d2399c00b08f2 0x1c0a469ca7d1196 0x11dc1d3470384ae))) (q (q (w 0x25c248ec48f0912 0x101426a493582f2 0x244a26ac4750096 0x5cc28449138692) (w 0x18b63168486929b 0x18b24a8c2570545 0x8ea4aec4770742 0x68a335c69b0cd6)) (q (w 0x1ccc05a496380be 0x1d0c28f87ad123a 0x1ec0228049038e 0xb7c4b1404980fe) (w 0xa9c0d487408e67 0x30c39489930542 0xcd412f83150bd6 0xdec3d0837d0f4a))))) (q (q (q (q (w 0x1ec48782e71416 0x6a60bc807f00fa 0x178a3a0c5571172 0x1cd42e2848d0126) (w 0xed428b86e90ca6 0x177c28f87a90956 0x1240c787330bba 0x1d040a389a10f32)) (q (w 0x17402280610aea 0x5e406c804b00be 0x155c28383971172 0x19942bc823a8093) (w 0x11644828857111e 0x155c0388739130a 0x2fc0ce85168957 0x59401a80e106fe))) (q (q (w 0x1d9c2bc857700b6 0x230c38c88610a0e 0x195c45c817d0e36 0xdc021869b1262) (w 0x1c455188570c56 0x229c16486770e72 0x155c4d085c90e26 0x2fe1bf8034806f)) (q (w 0x10c34d80370a22 0x155c28380710e72 0x19dc551871910c2 0xde2e48713114e) (w 0x3863d2831515a5 0x12ac01b840f11bd 0x2a8c38c89df0a0e 0xb2433b85571342)))) (q (q (q (w 0x51c2e48713114e 0x676030805f00ba 0x127c447850f0ee5 0x37427a84f712fa) (w 0x34444d87a10186 0x23cc42580d900ba 0x172438d88c30e22 0x123405080ab01bb)) (q (w 0x133c3d687b108ea 0x67448f89bf099a 0x17403080490f7a 0x155c283839700be) (w 0x34416185f28093 0xdc3ce80ab01ba 0x123405084ad0786 0x1eb43d88475090e))) (q (q (w 0x18426684d7099e 0xe5c06c805f00ba 0x182c3de85570a0e 0x182c3de89bf0092) (w 0x15fc45f40378092 0x126040807f0b6e 0x3761cb83c107c5 0x133c39a89230d69)) (q (w 0x18b423a87b1076a 0x1740308507072e 0x1ed42a787ad00be 0x257406e8506833b) (w 0x1ec030819d0f52 0x1ed42a787ad0102 0x13342ba8a0280f7 0x183456940818a9e)))))) (q (q (q (q (q (w 0x28c438a87a5062a 0x20403d40dd8592 0x17fa03dc7b50146 0x28e30680818686) (w 0xee4570419d8afe 0x2b4a27ac05b0957 0x2af43d044f7864a 0x226416783350f32)) (q (w 0x17ac18a837d06f2 0x1c4c38888a71096 0x1f40d487bd0b92 0x13dc3d2899500fe) (w 0x6a601b87b90c1a 0x293c23a84d50991 0x15d4436876b09e6 0x12c02e804500c2))) (q (q (w 0x247c0d4404b8afe 0x1eb427b804b0f7a 0xdc3dc860d00f6 0x146c06e87bc8097) (w 0x12c0a381810f32 0x18430689950092 0xdc3dc805f00ba 0x18344ca85088093)) (q (w 0xde01b87b90092 0x184267885f0f59 0x1ef2024c05f00ba 0x1b6c38c85c90c16) (w 0x155c2c9404b806e 0x155c4ca87b880f7 0x37453d803681bb 0x189c21c41a98096)))) (q (q (q (w 0xc6456b44d58aea 0x1243d884d5028e 0x6a418a85e9099e 0x1cac02f805d00c2) (w 0x1b6c38c85c90f7a 0xde02580dd006e 0xba425180b10e01 0x17244bf82908097)) (q (w 0x1db407085ea8353 0x38646488a701ba 0x11c0228a9506f9 0x225226ac07f00fa) (w 0x1354177879901c2 0x51c1ce80370f2a 0x386030805f00ba 0xb941be8315110d))) (q (q (w 0x1fc03e80dd01c2 0x3763de80370f2a 0x1ee2070c4a30911 0x10e206ec0dd0c1a) (w 0x12418a87b1138a 0x26fc2f584cd099e 0xb942e48713114e 0x1e5402f805d00c2)) (q (w 0x3742ab87bd006e 0x1ca445e87a08093 0xc641b985eb0692 0x11c02287a50666) (w 0x155c3de807f00fa 0x174024814701ba 0x24ba022c06100be 0xd0c1b983150d66))))) (q (q (q (q (w 0x155c03f807d008a 0x1e142c9404581ba 0xbbc16c87990f42 0x1240a38045056e) (w 0x17403080dd0aae 0x1e543b3807100be 0x2ec1484045806e 0x1e5417984d4808f)) (q (w 0x1143058045006e 0x11430e87ac8093 0xde02480370f2a 0x29f2022c3490559) (w 0x183c2f240498c16 0x17e39e86ea80bb 0x17aa030c77312f9 0xc643c040718632))) (q (q (w 0x99c142822e80fb 0x9b41a982ac80ff 0xa1612f86c081bb 0x233a022c2cf0089) (w 0x10f41f5439d806e 0xe0456c43eb87ce 0x10f616b89548873 0x1e2226ac44b14b9)) (q (w 0x1d431f44f7871a 0x15d60138ae48a1f 0x2bb22c9ca810ca1 0xdc39245518aa2) (w 0x732118c2310bc7 0x5e445c45e58072 0x18762c58a128be7 0x682313c15d0461)))) (q (q (q (w 0x67c156462b85be 0x4c421084e08c5b 0x18fe48b84cb0986 0x105621d841504a5) (w 0xa328c7490fe1 0x45a32bc037000e 0x155c4054665812a 0x1c962ab87f08d67)) (q (w 0x45a399c05109c1 0x1cd626584c30262 0x1e8c3fa877700f5 0x17a239cc80b0fae) (w 0x1064203473d95e6 0x1f9c12f87e48e83 0x1d261a581468e87 0x11423b3c3ed10e1))) (q (q (w 0x56c04f44518876 0x1d261a687488f03 0x6123c4c5850bf9 0x29e23cac1950332) (w 0xb0c3f2479983aa 0x1e8608683108f3b 0x1c2a332c1550cc9 0x27a424f47a584e2)) (q (w 0x623d4c3b51436 0x79200cc2f10c1e 0x1ed62ff87ad8456 0x150a3dcc57f0a86) (w 0x2437c47bd8f5a 0x79242fc037000e 0x21b62a2853f045a 0x1a5a447c4db0991))))))) (q (q (q (q (q (q (w 0x4c4332469782be 0xdc0048706912b 0x834105829a917b 0xcb601b832c917f) (w 0x233e2ff82310569 0xdc27784f11315 0xdc0048716921f 0x247e1058298923b)) (q (w 0x248e23b84790055 0xdc26e84db00ad 0x25560fc8322925f 0xf202bc03700ad) (w 0xdc01d403d806e 0x19fe01b867e8077 0x1a004c0370011 0xdc0014007806e))) (q (q (w 0xde01b89ac8007 0x22f24aec0a701c1 0x14fc2a2822d0b02 0x258c280870692c7) (w 0x25d61da8a0692c7 0x15a4bfc8490531 0x28824c1c329064e 0x262e25089898a32)) (q (w 0x147c25082df0bc1 0x23ec2538524932b 0xff402b48f991f2 0x245447dc4c3021a) (w 0x23ec26249ad88ea 0xcc4197805691f7 0x17fc2c28656937b 0xd342ff49c5942e)))) (q (q (q (w 0xb6616c88b493cf 0x7aa4f6c1e50a85 0xcc4404a038406 0x231406f4a218596) (w 0x174616580330ba2 0x18b2462c8a70b29 0x181a52ec26705a2 0x16140014a798b12)) (q (w 0xcc40b84a918b0e 0x2aae202886c952b 0xac255ec6550c61 0x99c16783450cae) (w 0x121a158c347073a 0x2d2569c48d01d2 0xad256ac48b11aa 0xc644564ad7833e))) (q (q (w 0x416325810495b3 0xc640388acb05f9 0x1a5c0ff81e69597 0x1a5e0ac826d0626) (w 0xa6a572c60d0bfd 0x170414b4aef830e 0x284433827e95f7 0x24dc2644867891a)) (q (w 0x182582c4750eca 0x25c2583c6b50cf2 0x11ec2694b0b8aae 0x14c02a833289a7) (w 0x1e8619687a0961b 0xa7a587c4250a7d 0x1c0c3e8429f907a 0x19e438985c91002))))) (q (q (q (q (w 0x2c4e12b884e9623 0x1fdc3ff8a1f0ff9 0x2c5e1da8814962b 0x2baa58cc5c9103d) (w 0x6043ef4b1b85ca 0x2c7628589470fde 0xa4a58fc4ef098d 0x2c8e4de8b21859e)) (q (w 0x2c963f78a1b0fd1 0x286c370c6e1143d 0x2ca612c88e4964f 0x2cae4638a4d0a0d) (w 0x2e2596c3d70911 0x11142da4b2f82f2 0x2cce09681169663 0x2cd60af8157098d))) (q (q (w 0x14c59bcb2d074d 0x57c0ab89149673 0x1ffc3aa87ce9677 0x17aa3aac7e1102a) (w 0x11f40324b3d949a 0x2cac3894b3f88f6 0x2d0640f8b2b8b92 0x70a599c0911665)) (q (w 0xb3c3ac4b4382f2 0x1c3be83aa968b 0x1c390477d8012 0x2c7c5a4c009168f) (w 0x11ec23e8066963f 0x2d3627784c31697 0x245c5a6877d163d 0x2c7e1a58917166a)))) (q (q (q (w 0x65442a4b4f867e 0x147c00688bd16a3 0x1c642e4891d0a32 0x141c36a86db0426) (w 0x1c1d4870f0a9e 0xd4c5a688d90012 0x2d4e48b8b35072e 0x1c3c2e48869128d)) (q (w 0x2c7a5abc71716ab 0x2cda58fcb4f16a6 0x11d426184170716 0x2c7c58281571666) (w 0xf5420d8462966f 0x2d4e1748294969f 0x240038b39022d 0x2ccc59b84ef0696))) (q (q (w 0x2c7c23a8b0502ae 0x34604a80d0963f 0x1fca59bc60f1109 0x2034414882b15b2) (w 0x2ce6133829695b3 0x2d6649b838b00cd 0x202a58fc343163d 0xa625adc8090a9a)) (q (w 0x9645654b5d937a 0x206c456881c96bf 0x269e13589a696c3 0x11f44e54b63937a) (w 0x2d9600384431397 0x2d662d98b590985 0x2d9e1198a6f0f79 0x16fc5b4c05510d9)))))) (q (q (q (q (w 0x1df400484c90756 0x1543de477d922e 0x13542258ad10f7b 0x2d9c3be8b4b0986) (w 0x2cb23bec917166a 0x130c2628abb1666 0x1ef41d34b3588ea 0x2a2402b47bd943a)) (q (w 0x6040a380b3143b 0x155c006851d0e0e 0x172438988c70a0e 0x2dae00480070172) (w 0xadc3c282e7028d 0x147c2ef800d0e0e 0x12245b587170a32 0x2d3c3de83d7074a))) (q (q (w 0xe5c59a85fb0bf2 0x210c004800710be 0x1df459d834b08ea 0x2374003477d963e) (w 0xc1c26447bd88fa 0x237629f85430b7e 0xa623bec3430ef9 0x55c08b4b1f865a)) (q (w 0xd2c0044b6b8262 0x11ec265815f09de 0x132a5b6c00b16d6 0x11a40058b6b08f6) (w 0x245c5b64b6f922e 0x20aa5b6c77d08d2 0x24dc2654b719112 0x132a5b9c06b02ae)))) (q (q (w 0x24dc0038b7596d6 0x16145444b7796e6 0x29344e34b798c1a 0x2dee5b889c79206) (w 0x45a5bcc4cd16f2 0x17f422284cb1346 0xd2c5bb8b790c16 0x10841cb83a707aa)) (w 0x2dcc3be892f09ba 0x5bbcb6d08ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,927837191354376338),(2,140753663516862),(3,113261375897747),(4,113262785314974),(6,131954415648880),(7,22951977030),(8,213307940339721),(11,22951977033),(12,136905372663977),(13,855784545857093782),(14,100616656699542),(15,13020315655),(16,180333329653767),(20,13020315785),(21,13020356754),(22,13020487826),(23,13356253330),(24,14228611241),(26,1459208065542299714),(27,130306960498860),(29,11275534473),(30,13423018121),(31,13423149193),(33,15089778950057228369924),(34,100617462104230),(35,22952468571),(36,16711852185),(37,7859218298442515480729),(38,106662426222643),(39,693263348769253145902856716308),(43,13691617436),(45,14351918195407746891782),(46,1121528813937426585),(47,13245014476742516326422),(48,846844682090527914012996583449),(49,13020422290),(50,13020553362),(51,13893124242),(55,13209201853055220654116),(56,208914457518133),(61,34154294474152943808544774),(62,3984762463089160765460),(63,64079857665652720261169304),(64,17181819067),(67,1270064574820999191),(76,15167840403),(81,16175186107),(90,810733705035423890),(91,954848893111279762),(92,8120729636),(95,1459208065542316101),(100,103373414390132628451999768),(104,86871821713559),(105,100065759912082),(106,100066162573463),(107,100066162565266),(110,102816686727334),(112,8117526774615043678356),(124,65289410679062857581273238),(130,14351828114618972332050),(143,206716306530329),(145,1585329197550215197),(147,1878031834496139293),(162,193520221020191),(163,927840490963058740),(166,58487938591320069111708987278722465796),(169,188021991923734),(180,1297054836638056472),(184,88521290514584),(186,1342130966160039973),(187,8597038522895112151190),(194,10773132750418941878306),(196,11544101029),(197,12080971941),(198,12080996517),(201,121506840690840),(206,16175161531),(208,11678318759),(209,12215238823),(212,8120918038),(215,9445588753034396278933),(216,102266259726501),(218,851282594758877330),(220,89464975092337560468619289),(226,534845714274326558191314419848),(232,990912328840544404),(235,1342104578082299938),(237,6678514081137148854408),(245,1080961229026328744),(246,13135104218557390168172),(256,1071985919098699949),(265,3383655),(270,11437233557518980341782),(279,828762948696866966),(280,131405465313438),(284,500914421684394344904658361086213282119684),(285,1369121227842879528),(286,1369155862660497452),(297,131955422773452),(301,15235399879),(302,8120844338),(318,8458032221534442851389150054187012),(322,229253677801527),(328,22951976982),(335,421963096293715152957217802118228139442180),(340,65592084932391524614971538),(344,113262516953269),(364,102816619372694),(368,1153058408100192409),(395,11363613216609780801565),(401,188185324230183448801647394820),(406,112162871140533),(413,17181368415),(429,860287046576799892),(436,93694038668630720082337817),(437,12175256455500821782597),(438,12175351037690066329669),(452,13826056389),(462,113262516822174),(467,112163609419970),(468,116561655931074),(469,116561924366530),(470,116561924391109),(472,188021387845654),(473,180325209153544),(478,13423403202),(479,13826064583),(480,13826056386),(482,1540282755110592543),(483,9150562458790488416405),(485,180324806451208),(487,180327490854917),(501,8560262141533687939208),(520,1657386792661917765),(522,16107839691),(535,1657386792527847503),(538,130307363242181),(540,178125917454405),(542,100617059377302),(547,8560293671679284551816),(550,71939757236704607144108230),(552,14027415752),(554,193520355352649),(557,12396716465226540220488),(561,114912791199944),(562,131955422757064),(563,131956362322120),(564,121510263562434),(596,66528037658660),(597,188021790400537),(607,208914793013293),(616,12765570287405265018909),(617,1058467972988494019),(618,1058470172212977850),(630,22951977039),(634,963220715750951934851218014214),(635,8855509141298811019459),(646,23891640325),(647,23575750731575332442406918),(650,9445579743086698168480),(667,71637525772793750729613466),(680,195720250826797),(686,14316384831183379365892),(692,16108069098),(693,66528037658697),(698,21460130551753330342887428),(713,7139687983347417645198686195736580),(714,25502253147),(717,140752186753183),(721,132506789331134),(729,999920078253678739),(734,28723265586),(744,4464440851152175808532),(753,113261375971486),(754,70125113957525223174865049),(759,71939757254721205549359317),(761,23892107377),(770,16175055023),(776,508967238280806460),(777,1153058409979224233),(778,1582191371073917402547305542893572),(779,11437233557518980268057),(780,14647012050793696116740),(781,14794631044877875544068),(782,17181794479),(783,23891681348),(784,25300942921),(785,9150562458790488350867),(786,3547433),(787,1076482920313839767),(788,995399983804268701),(789,1121498024323170471),(790,7010591510958326538409),(791,188181697009966716149051817988),(792,14610163604140780027908),(793,59379131383858),(794,14942204997467551956996),(795,28253503538),(796,8670825501939333480621),(797,479136349876861461947115259306474276438020),(798,14610172612439680614406),(799,999919528028291269),(800,1540276157235519513),(801,27505239355246035083657239),(804,3468303168071438483481),(805,3186971),(808,1080992565509873716),(809,3514711),(810,3252517),(811,113261375897751),(812,3481897),(813,27716534310),(814,3186987),(815,3219755),(818,102265051635863),(821,1463696820017659944),(823,140750239965257),(824,3449141),(825,3984766966688788135977),(826,3547445),(827,25501802525),(829,208921840746604),(830,17181687919),(831,132507057873052),(832,3547447),(834,3383611),(835,3416379),(836,1080992566852010065),(837,3547451),(838,16712057022),(839,34156249865056302080851974),(840,13020315653),(841,3383643),(843,70730388551099427000271007),(844,71939794188723605458084010),(848,208914457665605),(849,3481929),(850,28253732934),(852,3187019),(854,3318091),(857,131953878474810),(859,3449175),(861,3514715),(863,3416411),(864,27985068082),(866,13020315665),(867,7010591510958058045590),(868,2892119),(869,1715931938416320554),(872,3514721),(873,1017928977057407131),(875,14631469149),(876,3449189),(877,3481957),(878,828761849184362533),(880,197369921364041),(882,62129789698118),(883,9445588753034933149851),(886,3383659),(887,3416427),(889,3481963),(892,106665111339066),(896,65289410679062857581273236),(897,1396149973036736537),(898,27716632626),(899,106663903379496),(900,106662829637656),(901,106664708685876),(902,109964183093320),(903,128655880765546),(906,66527701729336),(907,136352462159992),(910,14021128878653821042795),(911,106664842903606),(912,14228668562),(914,131953475821620),(915,23891124265),(920,71032730817084561135534275),(921,121510263619757),(922,67103463608383188885553298),(923,117570913856781912274763782),(924,8855274924978108579893),(925,188022797148227),(926,59379802587186),(928,1053963822665654466),(929,837769598329061427),(930,1121500773102297254),(932,113262516928564),(934,1121528812863561912),(936,851279295821291666),(938,594271671863334794548390641717),(940,828761849185239188),(942,228705801003049),(944,927837191354384408),(946,990912328840634522),(947,199025228628075),(948,959367887847751827),(949,124259109609619),(950,1387141124581662761),(951,8855509141299683492042),(953,11437355163505415086118),(954,126043725959730191338496041),(956,10330428913095199105044),(957,8117526774614708166811),(958,8707912662465063198911),(960,63475652987732343903125651),(962,508939197244416041),(964,140753663410383),(966,119859787743325),(968,65289853400927223680278678),(970,10773146265616138952741),(972,819548647207832387062027304964),(974,6715425557287482589209),(976,66196215737755668879589533),(978,873801144128135220),(980,508965588073783318),(982,105015844110507),(984,981897980142665818),(986,1153052358974210219),(988,77380144848958513418289324),(990,71032583247640517277892755),(1046,1540281105843150873),(1047,7969952822025031950489),(1048,65288746528717261354745992),(1049,1071986469458452675),(1050,66525956866098),(1051,3121509),(1052,15905792092),(1053,14462598659850004201478),(1054,193138595433860469253046665220),(1055,68312389428000567846273219),(1056,104466155479194),(1057,1058466873409683663),(1058,27716862022),(1059,1058448728716075162),(1060,8043739782374401204373),(1061,3383607),(1062,4464391321453960028201),(1063,4464391319804625436713),(1064,3121273),(1065,14351864145614343290884),(1066,196820165550118),(1067,14499483139698522718212),(1068,9445818463007429746864),(1069,11437260579666835947561),(1070,11437260579666835947545),(1071,927843789497942074),(1072,3481959),(1073,2941239),(1074,23576488700422420093337604),(1075,4462657538735940263678972145344562),(1076,3088741),(1077,8191345281054270775475),(1078,8707921672961711882412),(1079,3121515),(1080,199018987479114),(1081,1630365194897940522),(1082,2711877),(1083,8121098308),(1084,1387141124581662756),(1085,22012305413),(1086,136905372795061),(1087,196835533275215),(1088,4464364289959383040008),(1089,878300893853974677),(1090,140754200232119),(1091,8121057340),(1092,7584055364),(1093,140754200363191),(1094,25502113852),(1095,8080633286467893411994),(1096,23958855736),(1097,25300942918),(1098,121508518387863),(1099,9187564043772244574344),(1100,9445818436615727816864),(1101,12282405014),(1102,13909110774745033678873),(1103,12550840474),(1104,16712007864),(1105,140754200363189),(1106,27985141820),(1107,3416445),(1108,25300918332),(1109,66526627987512),(1110,208914793455676),(1111,8670969634171383308442),(1112,207265324261417),(1113,66527835906089),(1114,102816686727318),(1115,9445818437715239444640),(1116,23891681316),(1117,855787295844245658),(1118,7600842277073078861864),(1119,1067454278904684692),(1120,3449209),(1121,3514649),(1122,27985281115),(1123,3416421),(1124,3416373),(1125,140754200232117),(1126,2891897),(1127,77378853369679181977469078),(1128,103366643867802),(1129,77380439906779602508488850),(1130,972894631594852509),(1131,2916357),(1132,927841590474686518),(1133,8080529691030267969683),(1134,589330793994158900944882360507),(1135,25502294108),(1136,98966449619093),(1137,190221686366234),(1138,11584834533905645584410),(1139,1616836251590639624),(1140,8892186430823445373088),(1141,102816686710948),(1142,208914793062453),(1143,24025874505),(1144,60480387858500),(1145,3383639),(1146,136905372819678),(1147,140754200231993),(1148,9445854494000049094809),(1149,71032583247640519694049452),(1150,15704367109),(1151,3473529),(1152,3448953),(1153,3407993),(1154,1657386792527667248),(1155,2924665),(1156,17181687991),(1157,9445818460806728720560),(1158,9445818460806728736944),(1159,1117015317832646776),(1160,130306155331784),(1161,100617260703910),(1162,999920078253891738),(1163,14228742341),(1164,8121057372),(1165,66528037658716),(1166,9150512897751291936888),(1167,8744603467186022228116),(1168,25502244956),(1169,14295916695),(1170,188022797254729),(1171,8121057348),(1172,1153024871250657440),(1173,1657386792662171721),(1174,206716306628633),(1175,121510733455532),(1176,14315015698961427202052),(1177,24026341486),(1178,11073953900),(1179,128656686538949),(1180,100617260621977),(1181,62129789829193),(1182,10805797016),(1183,17181687967),(1184,17181819063),(1185,1117012018022785193),(1186,195720653922372),(1187,23891632196),(1188,1121499673590669476),(1189,423383448909439001),(1190,195720317820963),(1191,25502244924),(1192,11437233557519181594646),(1193,11474127033020337799176),(1194,269893900405549592242462785540),(1195,23958741052),(1196,196817279442985),(1197,28253716516),(1198,8117526774615043678355),(1199,14351940706808008589316),(1200,195720318132297),(1201,596758434229790089760484769832),(1202,7584055332),(1203,59379131236388),(1204,128656954900658),(1205,579423041849166354041907200154),(1206,17180778591),(1207,544994932298260521),(1208,8121057316),(1209,1825610005947136739028914172723204),(1210,51682550030386),(1211,1585318751249883161),(1212,23891632164),(1213,8080624266071344644251),(1214,1540282755110592537),(1215,539806239365111299974458753179),(1216,188572553150496),(1217,13691756731),(1218,23891386441),(1219,846779546229661866),(1220,136905372664009),(1221,136905372639433),(1222,15705333907),(1223,196819963797539),(1224,3449191),(1225,3449143),(1226,1121513418693992617),(1227,1585329197550370889),(1228,196819963797545),(1229,544997683627786313),(1230,23892697156),(1231,72241988714110318246510746),(1232,195720317935657),(1233,15704744083),(1234,1032507282617525101353203286052),(1235,959370086870974611),(1236,17181425775),(1237,17181818943),(1238,71032583247640519895376044),(1239,3121505),(1240,23892369516),(1241,66527701991480),(1242,16711925871),(1243,1616854396015837264),(1244,842273747578962070),(1245,3394471156330082484265),(1246,13691756725),(1247,8121098332),(1248,66528037535800),(1249,208914793455708),(1250,9445818437715642007703),(1251,131957099798620),(1252,208913383776309),(1253,990912328102273171),(1254,11437233557518980292630),(1255,544997683493265433),(1256,23892107332),(1257,124258908299445),(1258,60479448432713),(1259,77380439983342997478965408),(1260,8121073734),(1261,8121073737),(1262,180327490854980),(1263,3481969),(1264,9482486742582755213476),(1265,14832050289),(1266,1121528264248590521),(1267,17181819039),(1268,2941271),(1269,837767947586076827),(1270,71939794188730202393526444),(1271,202317723713616),(1272,16175186142),(1273,28186492957),(1274,3449161),(1275,16711876792),(1276,16711925950),(1277,15973728319),(1278,508967238280904784),(1279,25503309916),(1280,15973728443),(1281,1080961229026295973),(1282,871611341558253907437834272800),(1283,51682550005810),(1284,8043757814362546061384),(1285,136901748498596),(1286,102266795630643),(1287,140754200436905),(1288,1153058408301404313),(1289,17181819055),(1290,17181843631),(1291,140753663123631),(1292,873801144262352950),(1293,196820165550153),(1294,77380144857966262831644828),(1295,202317723689033),(1296,4464440851153048338457),(1297,66526762311702),(1298,3121521),(1299,1080993118420090992),(1300,14631469139),(1301,981884784526180375),(1302,24026931238),(1303,16107864173),(1304,544994932499611701),(1305,71032730776550515221758147),(1306,9445854480807251869865),(1307,1630365194897940554),(1308,7969898772228406386757),(1309,6936804533563573993620),(1310,16175186103),(1311,1153058409979240617),(1312,9445854489603344892057),(1313,7010609527555859259557),(1314,122605748281490),(1315,129206912049330),(1316,9445818464107210014889),(1317,12101573059248231096345),(1318,16108044397),(1319,1004404981955256466),(1320,1630365194763722826),(1321,128657491050589),(1322,14966907074),(1323,122607761555607),(1324,8338932739496235008195),(1325,8781708636061336756398),(1326,855784546662473897),(1327,122606352302232),(1328,8560262142083779338376),(1329,128655075156022),(1330,819747501359702073),(1331,1540282754305286169),(1332,959367887847833757),(1333,279798931323641768027426439172),(1334,136354072559709),(1335,8781713157803979694253),(1336,11437260581316170539046),(1337,819754099503210553),(1338,14631469151),(1339,8117540287063797440665),(1340,129207516127422),(1341,23958749244),(1342,140754200207513),(1343,15975159621799385645094),(1344,23623090193),(1345,990912328639266975),(1346,1544796800904036425),(1347,1153025970829393953),(1348,9445818464107209818285),(1349,128657827389637),(1350,195726291075108),(1351,202317723713613),(1352,1085498912440246418),(1353,9445737372922416595103),(1354,851279846181159064),(1355,414363605069635625),(1356,130856783405239),(1357,24092753970),(1358,188022797180950),(1359,209463274078240),(1360,1153058408100200601),(1361,25501802541),(1362,124259512279187),(1363,128106796474565),(1364,7139640937394167932271273084911622),(1365,71335294344911690193649836),(1366,423388947876896821),(1367,2924887),(1368,188022797180995),(1369,180325276262468),(1370,423388946467561504),(1371,549711876443420933127109247128),(1372,3984766966139032322089),(1373,13624737989),(1374,10810134324956612395012),(1375,508966137829752905),(1376,129207314800830),(1377,208914793062445),(1378,25501851677),(1379,202317723713553),(1380,1603343596931948585),(1381,3984775975537310318618),(1382,14056842373115293614154),(1383,131952670515240),(1384,124808798503109),(1385,8117526774614708134039),(1386,65289853518029061671288978),(1387,7010587004609718722710),(1388,114857103529442897447780472),(1389,3023205),(1390,855786745484386458),(1391,8707921672963121340618),(1392,1540274507968077849),(1393,25569361988),(1394,16175186110),(1395,23018913830),(1396,45084674670614),(1397,7859159753297432559769),(1398,195720317935661),(1399,6936804533563641110676),(1400,193524851785820),(1401,25569148978),(1402,131954415648877),(1403,1121515067961442473),(1404,16711925947),(1405,1022418282630906004),(1406,66527701671977),(1407,1080995314088116392),(1408,584378731273521082861757259978),(1409,8892393622247847977167),(1410,8634067138824910708890),(1411,125731753547593655125327897),(1412,855786745685754026),(1413,8121098276),(1414,112712626946228),(1415,8781708649257825312970),(1416,15348808062099694010421),(1417,4464391319804625461289),(1418,13577884630817082622006),(1419,131954818023495),(1420,25234964692),(1421,959370086871089305),(1422,1603410122285318212),(1423,7527113854721564377236),(1424,846777347407757476),(1425,918834941445685412),(1426,13208922709052086951988),(1427,7584178249),(1428,1414164371814653978),(1429,131957099798596),(1430,70428046519326764470673556),(1431,11073953860),(1432,77380144848943670346997936),(1433,102265185853589),(1434,576947161807529617883995259038),(1435,136905372663991),(1436,828762948898160788),(1437,990912328840503455),(1438,208923317321788),(1439,14698569903),(1440,1117024664688427076),(1441,6789194545579405934629),(1442,824258249557868692),(1443,954876383720751262),(1444,116562058395806),(1445,14698569935),(1446,120960977592522),(1447,128107132076229),(1448,1612350796186705961),(1449,6936791021115222990996),(1450,1053948975231475780),(1451,1117021363468648516),(1452,70730351792736862400454843),(1453,1080992565912510522),(1454,918833841732616340),(1455,486422848576331802),(1456,1711499815501332540),(1457,959378882963996819),(1458,67405731997299143102152851),(1459,8707921659766834151599),(1460,8707921672961913340090),(1461,995400533492850834),(1462,71335220526406349807411386),(1463,67103537435897378666700986),(1464,1117024657037033540),(1465,70730351788228314098294943),(1466,549712178674862321587138805906),(1467,4787228092828300111337713871347898),(1469,1117024664687444036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461108,get4 s2461108 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461108 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ddc005838b16e9 0x2db65b684750efa 0x2dde11285b516f5 0x2d56004800716a9) (w 0x57c5bb8b79921e 0x2dde27785fb0bf2 0x14645bec8890019 0xd2c0048007074e)) (q (w 0x57c2778b4f16ee 0x1084266839716da 0x2c5ba4b6d8efa 0x2dde23a8abb074e) (w 0xa525bfc2cf0529 0x2ddc1d64b81937a 0x18345444b778842 0x15fc41983ab125e))) (q (q (w 0x2db45bb83d50842 0x1c5be4b838efa 0x325c2c44d16fb 0x1c38b8b87937e) (w 0x2e225c5c44d1713 0x2df25c4cb8b0b12 0xd341a58b850b12 0x2a9c26683971706)) (q (w 0x2dbc1d083d50842 0x2a9e3be8b6d16ee 0x225a2c2671689 0x10842348ad109aa) (w 0x17e42fd8a8889ab 0x13342778b7c8bf3 0xe9c1ea85f902be 0x13544978421072e)))) (q (q (q (w 0x2a9c25c8b6702be 0x2226acb6d0efa 0x2d9c26a88330896 0x2db4553815f0972) (w 0xb4c59c44d58efa 0x17e61338b2285a7 0x287a2fdcb250fe1 0x205c4158ad9144a)) (q (w 0xb4459c477d9052 0x4ec09e82989067 0x1fc44e187ee8277 0x2d6c2f44a259392) (w 0x10145ba4aa7944a 0x9ac0314ad18016 0xb044274b238b8a 0x2b4623d8ad0909f))) (q (q (w 0x9cc4f588af000d 0x20344e487f2964b 0x2d9e30588ca96b7 0x113258fc269163d) (w 0x1352226c4ef0b12 0x2e438b44d58686 0x2dbe0af8b7296db 0x15125b9c51d074d)) (q (w 0x13bc0044b7583c2 0xe5c5a04b7786aa 0x2e0e1d0852096fb 0x8961158225041d) (w 0x62a5c2c519074d 0xb9c14a4b8b84d2 0x2cd40358936971b 0x1c08b4b8f8986))))) (q (q (q (q (w 0x13bc2788b789723 0x2e5612485b49727 0x168c5c9858715c9 0x5da5cbc4d5072e) (w 0x108426141778cca 0x712332cabb074e 0xad207dc0fb0ed2 0xe00380030bc6)) (q (w 0x71626489a3149d 0xaba5ccc1591665 0x28343a14b9b8056 0x2cd404880628e87) (w 0x13545724a0d898a 0x2e5e5cb8ae58afe 0x13225cec4d50b45 0x1925ccc4c31732))) (q (q (w 0x2e7e02b81e50152 0x2da25d0c11100c5 0x16fc23a83ab122e 0x12242788b3296d3) (w 0x148a5c7cb8f160a 0x7fc14c4ba3972e 0x2e9e2228936974b 0x2dea5d4c3d70a41)) (q (w 0x7142614bab899a 0x7161d5891700a6 0xa4a5d6c24506e9 0x2ea45c74baf830e) (w 0x2e5c1cb8bab038a 0xad416e80d0838b 0x1c2068c19f055a 0x3440014837906e)))) (q (q (q (w 0x71423a8b408007 0x1222068cb97072e 0x14841eb863f141a 0x2c8c5c441c5972e) (w 0x8c400d8b24941b 0x9bc031401b8cae 0xdbc59781c29713 0x25c04d81a302c2)) (q (w 0x283400d80631712 0x162c5b8844d0b8a 0x6e300824b0c0e 0x14e42658ba11721) (w 0x1134303858b0036 0x162c0ef85408037 0x202c4e487f0812f 0x2d72506c9bf06df))) (q (q (w 0x229c5064b5d830e 0x24ba506c5c90e26 0x71426684dd0036 0xf441ed84d5072e) (w 0x2e8c290863f07aa 0x3da00dcb9701a2 0x2cbc14b41c585de 0x179c17f4b2f85c6)) (q (w 0x231c50685070d66 0x1d0c2e487130d0e 0x73c001881f165e 0x27ac5c8858b0a86) (w 0x14c2648b9901fa 0xe5c23483ab122e 0x187c006400389e2 0x172438988c70c3f)))))) (q (q (q (q (q (w 0x2e2624480ab165f 0x2e242428b5d125d 0x2a45974b5d872e 0x187e003861e9753) (w 0x1ffc3f882bd04fd 0x7b62ab81ec9757 0x83c3a183151756 0x25c11a81bd033e)) (q (w 0x187c2c5823f03be 0x13541cb88c71192 0x2845d480571206 0x2d741cb8489037b) (w 0x13c426a8003074a 0xf441ea844d0036 0x3445d1852107ae 0x162c5374ba9972e))) (q (q (w 0x2ec62668a0c9757 0xc1d28b5d1752 0x6c1e883d5089a 0x2e8c29084d507ae) (w 0x1fca5aecb9701a2 0x1b6c055872b00e2 0x133428384890e2e 0x20344158b710aae)) (q (w 0x12245c481bc9753 0xc5d483a509e2 0xf441ea844d09aa 0x2e8c29083d70036) (w 0x6f61cb8b9701a2 0x25c483c9070c3d 0x2d742e081bd125e 0x13541cb80031752)))) (q (q (q (w 0x6c27883d5089a 0x2e5c29083d707a2 0x243a001c0d11746 0xb243e1401b920e) (w 0x8b42a241bd857a 0xb8c14b43d18a7e 0x3445b4800287ab 0x346047802a8007)) (q (w 0x612483c25f1001 0x13bc3014185957a 0x24f25aec937174e 0x2da61ba837905de) (w 0x281a0d7c139035d 0x2acc3fb4b8984be 0x2e5e49287f69567 0x1b9a5d1c5f506f1))) (q (q (w 0x116455946e7825e 0x15fc3014ab38fee 0x1ffc2b587fc9753 0x86c0ec4bb38fee) (w 0x41a0ecc2ff05fa 0x13bc49b41078292 0xaca0a4c4c50992 0xb44149421b8462)) (q (w 0x100c56f42d184ce 0x906120820e85fb 0x131a56fc4031601 0xaa580c15d02aa) (w 0xb8c1494095812a 0x9ac38b4bb5937a 0x2ee652f8908976f 0xdd41bc82f302e1))))) (q (q (q (q (w 0x17fc58684f115fe 0x147c30588cb0c02 0x14c02a83d70a32 0x135400183ab0752) (w 0x2eee137800c8753 0x11d4244809304e5 0x1d563aa87f0977b 0x13c427785871721)) (q (w 0x2aec029888f0bfe 0x14645c286090b46 0x174c2ff4bbf88ea 0x2e4424489a30b16) (w 0x13c42778b99149e 0x19940298421111e 0x2f0623a8abb074e 0x2e645e1c5390b89))) (q (q (w 0x11d45c78489177a 0x1db43834bbd8bfe 0x2c742c58007028e 0x237c39486d90ce2) (w 0x1f8454b87f08ce3 0x1ce43f346718ce2 0x2ef426686710e73 0x18042ff84f109de)) (q (w 0x182c15b82e705b6 0x2f041eb851f13ee 0xc1cb83a9177e 0x26643f2400389aa) (w 0x269433c43a98fa6 0x2ecc400467190ba 0xb5616a8b9a934b 0xe5c54bcb2f0e2d)))) (q (q (q (w 0x255e4ab8946965f 0xc48b89cb0e41 0x7845ab491788d2 0x9a419680570616) (w 0x2cbc19288e896af 0x223c49e83a50a4e 0x2cc0558b57082e 0xe5c26a8a770912)) (q (w 0x223e001891708ea 0x2db21eac3d50a4d 0xf5613483d502f2 0x2d5e13483251635) (w 0x120c55d89cb07a9 0x245c1cb888f07ae 0x78428143d58006 0xcb402b830b0b8a))) (q (q (w 0x223e0598269074a 0x2564006851b12c5 0x1ae4463886103da 0x1c7c1da8a670d6a) (w 0xb5438687090a06 0x2ac53b82690b8a 0x138c23a8a830912 0x13544478abb0cca)) (q (w 0x11d4244800307aa 0x155c47841ed922e 0x17fc00683b50ae2 0x1540c4870d0a36) (w 0x2aec1d382971396 0xf5c24185d30bb2 0x13541cb83d503da 0x7b648b800304d2))))))) (q (q (q (q (q (q (w 0x24bc1968a43163d 0x245c0f68421090a 0x7b600184d504d2 0xb5623a847d0e41) (w 0xf562a686cb1159 0x1c7a1ebc2710b89 0xb415b82bd0566 0xe5c5c946cb8056)) (q (w 0x2d6454589cb00ca 0x2e52447c00305aa 0x83a48bc5870c1a 0xc2c34c8b8b0b4a) (w 0x78426a8523064e 0x223c00182d511f6 0x1b2c448861e8d33 0xc2c3d2871700ca))) (q (q (w 0x78434c8b73064e 0x23ec20b84030226 0xe5c2d984c3098a 0xb5400181ed09aa) (w 0x211c5b24699911e 0x22462788271022a 0x2a5a47dcae5111d 0x1a6447d83971122)) (q (w 0x1234cc88f0006 0x1626a86990c12 0x1c1a369c6d30a89 0x234428f8a1900f6) (w 0xbdc2608abb061a 0x1a32447c6c5003e 0x1b4c2e0830b0a76 0x34385888f0992)))) (q (q (q (w 0x1a6416a81ed1122 0x2be400284d50006 0x141a29dc6990006 0x2244006855714f6) (w 0x1429d8315072e 0x2f0c30340058006 0x14ec00284c310d6 0x1616a800309aa)) (q (w 0x153c1da857111e1 0x1464304870d0bfe 0x12242ec83768a77 0x182c02480b5127a) (w 0x272c264810d0e42 0x7b426a8b591516 0x1434c82d50006 0x2cf42a68ae283db))) (q (q (w 0xe5c387853b001a 0x285a29dca8b1396 0x2b8c59e46d38c12 0x1a6426a853a90d7) (w 0xc0f68005062a 0x2e14526886a8a77 0xc5429d84c3082e 0xb541cb800503da)) (q (w 0xf4400440058d32 0x7b623d8a8315be 0xb5621f844b0b69 0x245a120c1dd0481) (w 0x13bc0048417969e 0x1423d838b1506 0x10fc5c18b7c887f 0x141c5838d03da))))) (q (q (q (q (w 0x1fac0c087da8a77 0xdcc0df82348d33 0x185c3e441bf848a 0x9145d146178ff2) (w 0xb043fc486b837e 0x11ec29d84c2911f 0x234a29dc0050716 0x161c00441af835e)) (q (w 0x224627784f10bfe 0x9064c1824100ad 0xb9c185822106e9 0x21aa468c269064a) (w 0x1242928983127a 0x17fc11683a10746 0xe7c120486b8c16 0x21ac018818b0a4a))) (q (q (w 0x13bc305800911a2 0x2a0c21f853b09aa 0xe2c23d84c9021a 0x1764373418b800a) (w 0x2ed22ecca4f0ba6 0x17645c7486b830e 0x5245278053075a 0xde457f85fe8bb3)) (q (w 0x1764469c51f0c16 0x293c0da80510256 0x13540c5814909e2 0x7b429d847b0016) (w 0x10fc002838b071a 0x1423d838b0986 0x7844978468800b 0x1c820a4c4bb0626)))) (q (q (q (w 0x9c42a281e1125e 0xc25c81490b82 0x2e4a0a4c00509aa 0x24bc56e827100ca) (w 0x10841d584bb072e 0x1426a80030292 0x62e27880088293 0x12e41c683d105fa)) (q (w 0x2e4a0dac149000a 0x6d41cb84ef082e 0xbf64c1830e83db 0x7b4290441783ba) (w 0x206a0a4c1490742 0x172438988a71386 0x13340f6881f103a 0x5260a481b5000a))) (q (q (w 0x13545c286091121 0x6d60a480050842 0x7b61bc85d506e5 0xe9e1d384170011) (w 0x1b14383807b0019 0x147c3d2871f003e 0x9b413883a70742 0xe9e17b8add04d2)) (q (w 0xb7e13982df13ed 0x149416f82eb13ed 0x2c1c683a10b8a 0x12dc21083a70006) (w 0x13c427784d50976 0x14497847f0292 0x234c1d642df836a 0x13840288137027a)))))) (q (q (q (q (q (w 0x6d4002842105be 0xbf20a4c4d50292 0x24bc0f08b75097a 0x3448d870e836b) (w 0xe9e0a48b9c85bf 0x170456e8115152d 0xc5bd892f036a 0xe5c1d385210742)) (q (w 0x1421084cd09aa 0xe0a484d513f2 0xeac23d81490c7d 0xe00180050842) (w 0x11ec00481130995 0x5261738758800b 0x1c5c38382c11625 0x79a0dac70b0e3e))) (q (q (w 0xe9e45d83110456 0x221d5c0550e65 0x2c425643ad87fe 0x286221fc487091a) (w 0x1c48e446984da 0x12f641f8066896f 0x24bc24682a9090d 0x106427044d588ea)) (q (w 0xc34265892f027a 0x106608a85b315ba 0x15a29dc3ed0985 0x1314261810d07f2) (w 0x24bc24645d588f6 0x18fe27787888bb3 0x1cce18c825905f5 0x176623a80b30bb1)))) (q (q (q (w 0x20ba2cec23b0b39 0x2b414d475988ea 0x1e96066802a8f13 0x14aa417c4a30eb1) (w 0x1e24532483f87da 0x1a242cb4789856e 0x1bbc4ef852b104e 0x742344c7130e32)) (q (w 0xac415748918156 0x22ee03885fa8563 0x248426687670985 0x25e23b3c6ef114e) (w 0x229c38e48d38302 0x170c3b3471d918e 0x7f40c4471d8e3a 0xe5c4ce800291f7))) (q (q (w 0x246e1fe8426922f 0x247601380250a2d 0x231c2b086a10a0d 0x78402b46a1914e) (w 0x258e209850683c3 0x782398c5010e61 0x786186830b021a 0x28724cec32d04d2)) (q (w 0x118421349f98cfe 0x144250ec3fd1433 0x1c45e442d885a 0x1e403a84fe9487) (w 0xe9426d8426949f 0x11862b283fd08c2 0x2cb253dc5d900ad 0x24bc23a85d90166))))) (q (q (q (q (w 0x26b649789ac8167 0x2a0e19f8341096d 0x1ac441d845b12ed 0x106222dc04310ae) (w 0x1e8402b46b184e2 0x1e0400347a184d2 0x76a20cc2710832 0xa62016c029005a)) (q (w 0x8020edc26b0122 0x2aaa3c0c501080a 0xed453349778a02 0x1cc1da83cc952f) (w 0x26341eb4aab80f2 0xb8c0c381c287af 0x19fc2c18a6e95bf 0x20fe376883e95c7))) (q (q (w 0x131a572c1dd0615 0x1c12263c4c312f6 0x8ac186497b84b2 0x2a0e541830c8457) (w 0x2a0a549c15f1525 0x2a0e08684c90886 0x1cca53bc4a314ed 0x5d404281d9020e)) (q (w 0xc6443c827f02fa 0x4d414a408584b2 0x9e413e41078266 0x26b20ecc8a70bd6) (w 0x94c1f142798402 0x9fe29d8a3684fb 0xf8e08685370f41 0x81610482050385)))) (q (q (q (w 0x121a070c47501c1 0x45403345378946 0x1e8647084888a77 0x1ab61b586ad0cd1) (w 0x15e428982150b31 0x38251bc86113be 0x62409d40e1815e 0xff43dc413b8b82)) (q (w 0x2bfe1ab8b488f73 0xd0c30184bb1081 0xeac3dc84e09627 0x12e43d6860289c3) (w 0x226409d85410a7e 0x2c4c270813d026e 0x4ee2bf83ab0c1a 0x246c46e85ab0bfd))) (q (q (w 0xc2bf805707fa 0x1c27884c4827b 0xb20edc47d03b6 0xba42808afb014a) (w 0x10140ed802c89c3 0x150429f809703fe 0x61c12684e11606 0xd2c5a3402d8afe)) (q (w 0x25e30689e70bfe 0x25c0edc47b0e61 0x15fc4fc845f07a6 0x4ec2938a1d0c1a) (w 0x18fc04b424d8006 0x1444bb857f0c1a 0x180a04bc24d033a 0x15a126c34d09e2)))))))) (q (q (q (q (q (q (q (w 0x5c444c43d38f72 0x6741e9832f005a 0xb62bf860d049a 0x14c2318b4b1085) (w 0x147412885b5005a 0x15fc09d860d012e 0x25e1a1899c805b 0x22f442f884d11b1)) (q (w 0x1e2419a834b000e 0x93451e85ff0c7e 0x25c2bf81890662 0xd2c31f8b488277) (w 0xcc409d82e306ea 0x19fc2b38565049a 0x15fc01685a70b52 0x4ee0598056805b))) (q (q (w 0x217c12f884b10b5 0x23640558711117a 0x172415b83350696 0xdf41bc85150916) (w 0x2a240b8845f07ba 0x9344de8097049e 0x20bc09d80510c1a 0x11d42bf852708c2)) (q (w 0x1762198c003005a 0x2c40b843dd80a2 0x61c19788990536 0xf4a270c2e307ba) (w 0x934270892f027a 0xc19883dd0c1a 0x151a09ec02d0afe 0xf8c21a8abb0f6a)))) (q (q (q (w 0x159426e83dd0166 0x4f42d3867f0ace 0xb62bf802d08ea 0x24059c0070369) (w 0x28f42ff83350696 0x18341268a8908be 0xd2c059413d8afe 0x28f431f85ff066a)) (q (w 0x1834126813d12ee 0xb4293819d0afe 0x4f62bf85fc8167 0xcc6029805507a5) (w 0xcc409e84ef08c5 0x67430682510b6a 0x2ce2bf80b30a3a 0x217c0a3885100e1))) (q (q (w 0xf4e177837a8663 0x17f42778a130661 0x169c0ce824d0a92 0xb62bf802d0166) (w 0x2ce5c8800912d5 0x1c00488ef0e19 0x145a1f1c5710b0e 0x18c41da86550f2a)) (q (w 0x5409481f50f56 0x253c4bc87f9130a 0x10d6490880f128e 0x14ba270c83d0a2d) (w 0x73c354852d06da 0x4a40fa830b1262 0x25e400a840f062a 0x24844a3894f0a9e))))) (q (q (q (q (w 0xd4c4e288ce86db 0x159655587a68a83 0x66402c82c90191 0x214c271857d010a) (w 0x191437a864d0cc2 0x24c423784710bfa 0x1b0442b861b0c6a 0x229c25782591546)) (q (w 0x15c41da86871192 0x3b401e4059843e 0x61c56f88990536 0xb8c21f892f065e) (w 0x162042c25108ea 0x1e1c3d988090cee 0x1fbc04088a70eb6 0x145c2b8818f010a))) (q (q (w 0x204c1da88ef130a 0x1c64430858f0a3a 0x231c48b871111e6 0x183401685c90e26) (w 0x216163876c80b3 0x28f427887691521 0x1ff4484889b059e 0x20bc3e682cb0eea)) (q (w 0x183440480850fde 0x1442042c7df1192 0xe0c1bf887f0afa 0x10c37a869b006a) (w 0x49c037856110ae 0x2c74163818115fa 0x19643ad87b30fde 0x1c44479871910c2)))) (q (q (q (w 0x1c4c46387df0e4e 0x130421340c98b92 0x180c589813b01db 0x16a42d285ad049e) (w 0x2d5c420893d06f2 0x2141a180c9064a 0x245c02c85270786 0x1c4446388611096)) (q (w 0x163c2e487130e32 0x1d9a02cc02d0c1a 0x284a042c4750cfa 0x13bc278833107c6) (w 0x218402c854f010a 0x14742e487130e32 0x133449040c98c1a 0x121a093c475087e))) (q (q (w 0x133418a83751286 0x3241a18921129e 0x231c4538917024e 0x147412885c90e26) (w 0x32602c860d08ea 0x2272093c60d1429 0x1c7c2e4870914ca 0x2444d88bd105e)) (q (w 0x217c32b80070662 0x21427784f1024e 0x32429380590a9e 0x240c30688c7122e) (w 0x1d9c2b88602810b 0x1b140c08322843f 0x49c5b28009117a 0x7d410f84ef09e2)))))) (q (q (q (q (q (w 0x1434266840f0252 0x25e44a38921129e 0xbdc23a860d0a9e 0x16445388c70686) (w 0x16648180850192 0x219441e84eb1445 0x97c360846f08e2 0x1c4c1608774810b)) (q (w 0x1c44425871910c2 0x87e13685408193 0xb8c21a834906e9 0xcc6306851d04a2) (w 0xd43fc833b0e75 0x149c3ed83c30192 0x1fac021869b0662 0x7d418e83190f56))) (q (q (w 0x1434402840f062a 0x25e44a38921129e 0x2184463860d0a9e 0x229c38888f30e32) (w 0xb440d85c90e26 0x9a434c433180b2 0x138c540836d12f2 0x12bc40d80310b46)) (q (w 0x1bbc45388c7005a 0x172438d86d10e26 0xb6198834300b2 0x166345872f0bd9) (w 0x17fa198c63f096d 0x168c487833b8b0e 0x11c4275883c886b 0x97c18c8ab88a1b)))) (q (q (q (w 0xd341a583308a4f 0x10d4306802d0663 0x9e2016c02d0c1a 0x1a9439442798806) (w 0x229c377836c886b 0x2ccc0e8436d918e 0x55c5994541922a 0x217a2b3c91503a2)) (q (w 0x2e422d1c1470632 0x1ac2095c14f0256 0xd5c2d2c06308fa 0x23541e381d08b4f) (w 0x6341ef81c2878f 0x11d400185430916 0xf7c1ed848a831b 0xa540c6820b0386))) (q (q (w 0xd241b0835f0346 0x27ac599824b0c0e 0x210c26584dd125e 0x1ac290852308ea) (w 0x636201858900da 0x210a14ac8df06dd 0x16fc0f2835f8756 0x1624036853f0a86)) (q (w 0x796016818d0806 0xf6e0298425098d 0x1dbc2b785bf06bd 0x100c0c681e507b6) (w 0x636035802d0b12 0x2dac26583ad0a05 0x7964c684750ace 0x130c26584dd022d))))) (q (q (q (q (w 0x26340f28607088a 0x79623a806d00d6 0x159c52684cd0bd1 0xd7e2e48713114e) (w 0x132c26e89eb0b89 0xd7c30384450986 0xc035847503ca 0x796016818d0ad2)) (q (w 0xc642b9871d0fd5 0x206c2f5881d100a 0x1c4c4538a4d06c2 0x27ac0bb435f8b92) (w 0x2d2c2658b4d0262 0x5de0358607088a 0x21543ca87ab1579 0xc6c09483190952))) (q (q (w 0x207440287f9081e 0x5dc40d85e90bd6 0x1c64453886106be 0x2d042e480150e26) (w 0xb40c68a4d0a46 0x2d0c585401583ca 0x1c2f18029001a 0xd341b283610012)) (q (w 0x2cd42a041778696 0x344df84cd031b 0xa520f2c009000e 0x132c0a7837305c6) (w 0x1c4c45385ed062a 0x5e445c836e86bf 0x14e4031820f0ed6 0x11d41af84050a7a)))) (q (q (q (w 0xc54463892f0496 0x133438988a70bda 0x172438988a713fe 0x181c2c581e5099a) (w 0x134c5d0891486bf 0x181c2c581e506be 0xd96125837286bf 0x148c00a817706bd)) (q (w 0x55c303435f805a 0xf6e266891886df 0x5de29181770c0d 0x181a1efc02d002a) (w 0x29341ed44c7869a 0x1634034818d0a7f 0xb41af801507be 0x16a61fe8b0e86bf))) (q (q (w 0x2bd22d5c2e31701 0x28bc2f445ad800e 0x133438985bf914e 0x165c0948a6a8bb3) (w 0x155c48e85eb146e 0x16fc40e8ac311ae 0x134c5a38141100a 0x229c46385710bb2)) (q (w 0x1c6443089df0e26 0xd7c1ef858b0b92 0x206a1efc02d002a 0x17a4266881d04fe) (w 0x293448086f10e52 0x16342b88b3f04ff 0xf7c1af801502ee 0xf6c2614015805a))))))) (q (q (q (q (q (q (w 0x11d42c48445149a 0x5dc1a681e482ef 0x5430085fd0466 0x11ac1424177805a) (w 0x242413f88050ff2 0x9fe1a68b4883cb 0x1c4c0f282858b12 0x15c411981770b92)) (q (w 0x5401686010bfa 0x5de1a48606802b 0x202c401856b1011 0x1ac034858c83cb) (w 0xd7e20789628467 0x132a13fc27f0c01 0x1ac00583ff022e 0x74c356823a822f))) (q (q (w 0x14c20341d38856 0xf7e222840687b7 0x8ec01a84570b3d 0x186400086670d36) (w 0x28dc31b838308e2 0x148c0d2878f0ec6 0x1cac4ef85210786 0x1fcc0be818304b2)) (q (w 0x17a439486d91172 0xb44158557099a 0x17f44f086068707 0x2edc149440f8b82) (w 0x16a43b789bd080a 0x5e41c182e3081e 0x2dc439486d91172 0x203429184cd0bd2)))) (q (q (q (w 0x54016882b0aae 0x20344fd8aca8707 0x54016882b0aae 0xd340a78364881f) (w 0x26f4171818d0276 0x97c20787f3103e 0x3f41fe81771002 0x148c1c184c50986)) (q (w 0x54016880d0a42 0xd2c1a684b68277 0xe0e23a881e86cb 0x74a09dc0150276) (w 0x22e4528887303de 0x1ca439586d90de6 0x165c5b889c3081a 0x20a42b9854b0b32))) (q (q (w 0x53c1b941d39056 0xc5414d8b33069a 0x2b64456817905c6 0x1bcc36c872b1172) (w 0x130c1f688710de2 0x8dc0e984cd098a 0x12bc3b386fd0b32 0x152c2b9880d034a)) (q (w 0x74e1c1882b1052 0x5401685230276 0x144423885748277 0x1eec3b1873d146e) (w 0x17a439489910e56 0x9640be82378aae 0x1ca436c88b90282 0xb441585570bd2))))) (q (q (q (q (w 0x9544c78236881b 0x136c2fc8bb51002 0x22e40bc89910282 0x13342f487290db2) (w 0x207c016882b0aae 0x148c266840d0fe6 0x16242c584b70ae2 0x54016880d0276)) (q (w 0x13140888716846f 0x162c25b823709a6 0xe0c00a813b0b12 0xb429181d3002a) (w 0x22542654015802a 0x2a6c4ac413b8986 0x8de15c87f283a7 0x9fa1c1c2330499))) (q (q (w 0x18242fe85870c7e 0x2ca206c01504ff 0x159c26d84dd069a 0x1684001840d08ea) (w 0x180431f85fd0b0e 0x1b8a206c0150c12 0x299a207c8ef0e3a 0x3ea22bc95913d2)) (q (w 0x3ee05882ed094a 0xbb620688f50029 0x54206c60b1211 0x17f41a582848a43) (w 0x54142c60b0c02 0x1fe438e875c8b43 0x17f42b8881b0fb6 0x168430582e7081a)))) (q (q (q (w 0x103c40745a9802a 0x182c2fe85711036 0x16a428f82eb0b42 0x239c288440f802a) (w 0x206c593880e8b43 0xbc033827c8b53 0x14942508b6684fb 0x103c00a82ed0b7f)) (q (w 0x15bc24288be8bb3 0x199400184c30746 0xa6a322c4751576 0x61c4fb89bd0902) (w 0x5417584db125e 0x1802326c40f0bb2 0x193424385670ba6 0x176428f82eb0c8a))) (q (q (w 0x103c23a801505da 0x103e212856e85d7 0x1e122b3cb290fd5 0xa142d445d98572) (w 0xa161768015103a 0x1fac3ed85270ff1 0x147c40e8557100a 0x14841768285002a)) (q (w 0x218c477428585d6 0x1f3c19a85710e06 0x182c02486010bfa 0x14843f887ff002a) (w 0xa1417582ed102a 0x264449982048c8b 0x237c125872906fa 0x6340c984cd125e)))))) (q (q (q (q (q (w 0x17f401e834d0ae2 0x182c02482f10c02 0x63659d818c840b 0xa1417682050a49) (w 0x19c2102c645002a 0x1ffc3e782b7066a 0x103402489f70c02 0x1fc40c082590c16)) (q (w 0xdf623a880b0fc2 0x1f941d4886310b5 0x1c0a1d4c7430fa6 0x1f543df87291326) (w 0xea418c86730be2 0xcd40c68571099a 0x27dc30085fd056e 0x1d0c00a860b0092))) (q (q (w 0xdf42ab85210e72 0x81428f82850942 0x5617682eb002a 0x63615c82c50f85) (w 0x1fa42fd86e10fdd 0x16447242058fe2 0xcd438140598632 0x11f41ef84ca850b)) (q (w 0xcc2d042eb8016 0x200c3e283b508b2 0x542ee42ed8fae 0xbd617a85e086fb) (w 0x246048812d016d 0x1f6a05bc60b06f9 0xdf63f5881d0f0a 0xadc17382f10e72)))) (q (q (q (w 0x2de206827f016e 0x151213fc86112b1 0x1c0a1d4c3d10362 0x11c44af43d18cf2) (w 0x16e442c846288fb 0x8be074822e88c7 0x65e2bc81970a25 0x214a290c2ef0bc9)) (q (w 0x215c498883b032e 0xde1068036832f 0x25721b5c40b06d5 0x57c5bb440b88f2) (w 0x16e656884d28b43 0x2b8a2eec24b15bd 0x137407045e580a2 0x1f612c807c81c3))) (q (q (w 0x234225ecb4b0979 0x242d6433f867e 0x191603486968b5b 0x9f21d3c269074d) (w 0x128c0e2427d8052 0x106608a8418838b 0x2c9230fc0090c3d 0xca4541464d8b86)) (q (w 0x8e656382388653 0xa7a22dca8108b5 0xa7e15080c7018a 0x712150c15f0c89) (w 0x4c0ec41c58072 0x156e2ad8aec83b3 0x281a322c0b7103d 0x141a330c46f076e))))) (q (q (q (q (w 0x206a332c6950872 0x2438646678ae6 0x182419d4671800e 0x2d2433ec34b0ce7) (w 0x1d32345c4ef09e2 0x294234bc2f3094e 0x18dc379847d0cca 0x754394872b0db2)) (q (w 0xf542a68b2716c2 0x1dfc3a9881d0632 0x15c42c5881b04b2 0x20145a4834b0bfe) (w 0x13c4277868b0c16 0x24442d841d58c8a 0xbc451a43d58b6e 0x7560ea881e8c8b))) (q (q (w 0x265a332c3590ce5 0x1a2c05b4673935e 0xdd42538a948d17 0x162c11385a906f6) (w 0x2d2440e834b0bfe 0x1a2c3058b6705ce 0x1fac05b84ef09e2 0x88c0d140b783aa)) (q (w 0x18020e4c1cd0392 0xcea0e6c60d0662 0x73431f890f06ca 0x2dc40f41cd8c1a) (w 0xabc31582b4816f 0x2a3c05f41d584da 0x2bfa05fc8ef0a22 0xc1c2a1422386aa)))) (q (q (q (w 0x2d3426583ab081e 0x2b0420185891696 0x10142a3430789de 0x162c0f180650a02) (w 0x16202800483c7 0xbd6253851f05e9 0x1a427880050b4d 0x9c408a88468663)) (q (w 0x9457441e383c6 0x286a011c0270046 0x962b98459136e 0x7c436f86750505) (w 0x85c31781830ab6 0x88c2cd8b48804f 0x1b4c304863f042f 0xa0e1db85108447))) (q (q (w 0xab219dc3b51495 0x2b740f3436584da 0x236423489b88757 0x103e2f180090cae) (w 0xcb402b810d074d 0x11a627885a6874f 0x32e05280cb013d 0x151e2d985d50e1d)) (q (w 0x85a2adc2db01b9 0x2dc305830703c6 0x1ec3fc42178b8e 0xc43f5881d0fb6) (w 0x156c17b87ab0efe 0xe0c2ff84ef0462 0x85c30583430c02 0x280a10bc5c7016e))))))))) (q (q (q (q (q (q (q (q (w 0x228419f83750382 0xc94173860b0686 0x171c05b82171416 0x85e3078a0e8383) (w 0x7042e38223016d 0xdd409a81708383 0xd3c316422386f6 0x1d04262423184da)) (q (w 0x106c12943078996 0x206a19fc3e907ce 0x153c3f743838a9e 0x8ae11583108ab7) (w 0x91c2cdc19f0395 0x169e0d181ca848f 0x88e12483450445 0x122d4c3430c01))) (q (q (w 0x162d2806900d6 0x1922d2c2f11759 0x18ae2d981dd0baa 0x109a316c27111b5) (w 0xeac189468b87f2 0x1a66307888a8757 0x132c2618131022d 0x11ec2028734822f)) (q (w 0x182c278893e8263 0xed422b871e88f7 0x15fc47a8a3d09c6 0x115e33e80070012) (w 0x115c352c0090a05 0x17c4ac44578cfa 0xed40ca82bf0186 0xd2416d86c680bf)))) (q (q (q (w 0x1ab402f871e8d5b 0x1d8422b85c504aa 0x195c00480070ce2 0x262c33e82171486) (w 0x12430584750c7e 0xcd453f445788f6 0x17fc0ca82bf0dd6 0x2364006870f16a2)) (q (w 0x290c00487610b1a 0x19f65b38ad48c7f 0x1ac602483a10942 0x11645648adb0b2d) (w 0x1b8c46389a08dc3 0x2c52375c999040a 0x81437589a115b6 0x1f7c01287d88dd7))) (q (q (w 0x1bae3aa8a4d0dd6 0x1ac437ac5251146 0x18042ff84e30ae2 0x182c31f834b00ca) (w 0x95422b847b0092 0x297a31fc4750b8a 0x914300837b026a 0xbc4305834b0b4a)) (q (w 0x30c27187a88b4b 0x19c4006870f0bfa 0x243b0858d11b2 0xbc44fb84a10b4a) (w 0x11ec024860b0c7e 0x291410d458d88ae 0x10341a482db0bfe 0x51a10dc47b0c16))))) (q (q (q (q (w 0x12842d68b671342 0x18fc02f86708c7f 0x6541518679118e 0x1d840618255057e) (w 0x23ba31fc8d90092 0x2aec53d46b1936e 0x9cc52d85dd07fa 0x1ac42b885ff0686)) (q (w 0x16b4250867108b2 0xa438382f113ee 0x24006863f0bc6 0x182c10d858d0c3a) (w 0x171422b847b0092 0x2be439a458d88ea 0x1634277806707fe 0x22ba1ffc47b08ea))) (q (q (w 0x1874003858d89de 0x122c0c989d68c7f 0x15a400146b1891a 0x1baa358c4750d62) (w 0x89c35885db0942 0x138c2ff85a50ae2 0x12400383070696 0x2a943b5800b08ae)) (q (w 0x171404d863f0126 0x11d4305847b07fe 0x17f426d82ea860f 0x18fc18384ef0eca) (w 0x11ec30583ff0136 0x1cd204dc4750b8a 0x19f2175c5fd088a 0x128419f80030092)))) (q (q (q (w 0x115c23a893b0e1a 0x15c4298802f0052 0x289c280855700ce 0x2b0c31d430788ae) (w 0x1ad435b88a70d9a 0x24ec53385790aee 0x1e143a443ff876a 0x2d9c15b86451486)) (q (w 0xffc38684a113ee 0x17fc27183430df2 0x86c38f83070bfa 0x1b1403387090aae) (w 0x289c30e8691003e 0x11ec024860b0a02 0x1ac2183c09b08ae 0x1bd4250833f035e))) (q (q (w 0x138c2b8822704b6 0x169430085ff0076 0x182c10d86a50696 0x26c22b847b0092) (w 0x2be417541af860e 0x182c23a81af09de 0x18744c641af88f6 0x26c23d860b000e)) (q (w 0x164176409b835e 0x205402f87fe80b3 0x81402c87e10f9e 0x128426680fd0e86) (w 0x176c5a684cb05e2 0x162422288a31142 0x17f400a83350ae2 0x13bc57c89090c02)))))) (q (q (q (q (q (w 0x12430584750136 0x1284322405988ae 0x6be3a8830e8137 0x2e6405a839307b5) (w 0x284205ac475091a 0x27c0324205894a 0x17bc24085c10a02 0x122a10dc4750976)) (q (w 0x8fc11a4227814e 0x5f423e42eb83be 0x51c08a858c85db 0xc1e0f184690e16) (w 0xa21edc06b0661 0x9e2222c0070012 0x51c28084ef0b12 0xf6c0f18475060e))) (q (q (w 0x132c280853a860f 0x13bc2c4840304f2 0xf6e36c88b884f3 0x254213cc47504f1) (w 0x15d40618ae1107a 0x1d9c37e8a1e88af 0x62e277818a88d3 0x17bc053850104f9)) (q (w 0x11d4243848b09b6 0xe261c4833e88f7 0x2c7c19581fd0621 0x153c41441fd84d2) (w 0x136c25d84168a63 0x188c2434417925e 0x7f605581fc8977 0x20aa0dfc34b037d)))) (q (q (q (w 0x293448c8817157e 0x17643f9453b899a 0x16363f1880d1002 0x1fcc22c83190c21) (w 0x172440b882b101a 0x83a2d2ca4d0d12 0x6ee12583730376 0x15a107c9651055)) (q (w 0xfe417e81dd078e 0xf1e23a83950982 0xefc1e383d700c9 0xf1e02c847509de) (w 0x3438885731089 0x19c42e483b50e1e 0x243c0c585d9800e 0x16427884ef078e))) (q (q (w 0x20a4012882a878f 0x29344938025902e 0x1641e38623872e 0xd542ec890e878f) (w 0x168627884ef0b42 0x140a1e3c059078e 0x3b418645d98316 0x219c0bc83150482)) (q (w 0x17ec12b82bd0502 0x1c4c38c88c910c2 0x15a401289a50b92 0x3c405782af149a) (w 0x121c05084ad15a6 0x119c23a843f03a2 0x17642e080590b42 0xe342814025878e))))) (q (q (q (q (w 0x138c29d83c7004a 0x218445d402580b2 0x7943898719114e 0x10fc526877d0b92) (w 0x188c012805908ea 0x138c02c853b00b2 0x34593870c804b 0x62c20340ed8e1e)) (q (w 0x43409c84c90456 0x15c44ed40f189de 0x285c2ff86710457 0x13c4277860d0686) (w 0x9241ea4241804a 0x12dc1c6c5870c1a 0x1640168241078f 0x90601284f109de))) (q (q (w 0x15ec0428a3d11b1 0x218442285170ae2 0x172438987190e22 0xed438786910d8a) (w 0x62c003867110be 0x90427884ef071a 0xf1c0128059005a 0x13c42778059005a)) (q (w 0x2c414d4025804a 0x28042b886888483 0x130c1f68a4d0b92 0xf1e012860508ea) (w 0xf1c30385710b49 0x24dc1f68059087e 0x181423a84c300da 0x3b21e3c0250696)))) (q (q (q (w 0x3b62d98113075a 0x1c4c32888a700e1 0x79452685c90b4a 0x3b41f68059087e) (w 0x11d426184c5078e 0x942618abb004a 0x1d9c38740ed88ea 0x15c42c283e30dc6)) (q (w 0xeb430683430c06 0x131426185b30226 0x3b41e38475004a 0xf8e3068600878f) (w 0x13141f181570a81 0xf1c55d8475004a 0x3b423a80250986 0x55e1a183e281db))) (q (q (w 0xf1e01280ed0a7e 0x13340f288511449 0x118a0f2c0ed078e 0x794306824f1072) (w 0x5426d892f099a 0x79607683c7004a 0xf54126843b0e69 0x26ca21dc60d0b6e)) (q (w 0x2cc1a68375056e 0x82c5b1843b0b0a 0x183412784630a92 0x133423a89c70c0a) (w 0x9400a892f09ba 0x3b426d89bd078e 0x1640e640ed83ca 0x20ac2b9846883cb))))))) (q (q (q (q (q (q (w 0x3b440b8829039a 0x96012805908ea 0xdba076c19908f9 0xd341f143c78466) (w 0x2acc3ff43e38a82 0x31c21884e08877 0x24941e488450116 0x1a8c1da8a231562)) (q (w 0x1c44479871910c2 0x12ec0e8408b8b92 0x48c554446388ea 0x211436885770af2) (w 0x116406387110e36 0xed451185cf0186 0x103c00f86cb001a 0x62c0038671028e))) (q (q (w 0x13bc27181e30686 0x36c287446789e2 0x65a06dc4fd0286 0x11c427e84bf0286) (w 0x48c0cbc4590aee 0x288c42289251562 0x202c3f38455076a 0x1c4c453874b0eee)) (q (w 0x1c44479871910c2 0x11a62e4871b0da2 0x24141e681ad0c5d 0x2b143f8831b08b2) (w 0x6b603885eb08aa 0x76c02c846300c9 0x118e01284ef077e 0x6b415a85911775)))) (q (q (q (w 0x2ec21d8517031e 0x288c422808b0792 0x1c4c453887b076a 0x1b44388886113be) (w 0x1a8c2b284690e36 0xe5c27b85c90e32 0x118c2668294835b 0x229c1a5858b035a)) (q (w 0x119c10885c90e26 0x200a0d6c4e3004a 0x118e40a87e911da 0x172438988a7035a) (w 0x23ba0d6c02508ce 0x288c4928ab1032e 0x1b14348801f001a 0x19c40a38455158a))) (q (q (w 0x6b40c5885f000e 0x13bc271802508ce 0x218438988a709e2 0x1b4438888f30e32) (w 0x10fa0cbc5c90e36 0x266c1e484cd072e 0x6b640583b508b2 0x22c05d889b0875)) (q (w 0x1a8c2b2887b1446 0x22e1cb85c90e32 0x17a40ef85490a85 0x10fc266892f0972) (w 0x1c4c45384750116 0x942c581970b92 0xa5a045c4e300b2 0x122425682e513a2))))) (q (q (q (q (w 0x13dc386826b0156 0x16423a843f072e 0x2eaa21dc0250b16 0x12e42f484558a92) (w 0x22c21d84cd125e 0x1c4c45388c7004a 0x1382045c5c9032e 0x15dc46c8471018e)) (q (w 0xed451189251562 0x23bc348800d1136 0x62c00386710cae 0x23cc0cb85650116) (w 0x1c6438886a310c2 0x13c427784e30b92 0x290c13f87188117 0x19c412883b50b92))) (q (q (w 0x28f41c683d511b2 0x22c2bf802d0c1a 0x9402c84f109de 0x127c2bb80da8117) (w 0x1cb435b88450da2 0xf3447687290e46 0x116455684d9076a 0x15dc39b84fc81b7)) (q (w 0x2114367855d093e 0x1a7435188a711e6 0x115455f41978d3e 0x10fc266892f0972) (w 0xf2406d83970fe6 0x1d8c2718475032e 0xed410887bb0f1e 0x9448781e3101a)))) (q (q (q (w 0x164045881708b2 0x20ac016838c81b7 0x164045890f01b6 0xd2c303408b89de) (w 0x22c01280db8b16 0x17342b88620832f 0x103c33882bd1402 0xd0c0028279060e)) (q (w 0x9fe0cb808b004a 0x136c1de84650899 0x11d44218403022e 0x1c21c6c08b004a) (w 0x131c42f81470b5a 0x65c2e48713114e 0xef613f838d0116 0x1c4c453822b08c5))) (q (q (w 0x8ae13f83bd0b92 0x78213fc475156d 0xcac02a82690686 0x8ac012808b135a) (w 0x13342d685e883c3 0x1a8c1e483970a82 0x17243898719114e 0x241da800d08b2)) (q (w 0x1e521dec671000e 0x145c31e81ef0caa 0x13a44828a370a12 0x6b435987f5076a) (w 0x1c4c46382750eee 0x1c6443086a313be 0x278c21f41ad8b92 0x15dc02d43c9872e)))))) (q (q (q (q (q (w 0x15742ab8597146e 0x6b401083cf08b2 0x1a8c4ef8713114e 0x42010c5c90e32) (w 0x1b041d98ae108fa 0x97c04281950332 0x202c58b87ff0a2e 0x1c4c010878b0ebe)) (q (w 0x159438888f310c2 0x462e487190d46 0x14e4010c1110995 0x99c5238b2300c6) (w 0x22c012847502ee 0x4623a8010810b 0x6b62ab83c90a0d 0x30c161821d09e9))) (q (q (w 0x440d688148793 0x11d42e48713118e 0xe341de80850282 0x16404581e1032e) (w 0x15fc4f840118456 0x46012808b0022 0x2162698ba10989 0x296c05581b11749)) (q (w 0x100c08b80670a86 0x12da08bc47500da 0x1640f182790662 0x12da0cbc011004a) (w 0x44045802501b6 0x155c5af41ad80b2 0x65c1c681ac8363 0x11d41b784c4835b)))) (q (q (q (w 0x155c49d41e18116 0x205c41581e10ae2 0x78602c8011035a 0x5d418e811d05fd) (w 0x197c42b84ff04be 0x1b440bb883b1002 0x15c42bb85790d0a 0x27f41cd87230e5a)) (q (w 0x155c444820f0bd2 0x784266892f03d2 0x1d8c04580250a52 0x65c40687bb0f1e) (w 0x4440b882b08b2 0x7340d6814100b2 0x742008c0590022 0x9623a84870552))) (q (q (w 0xf5c26a408b9362 0xe9402a805308ea 0x7d40ec411d8022 0x1fbc46488670502) (w 0x2a0415b852f0a0e 0x231c37786d106e6 0x1c6c1f681cf0442 0x132417e82550e26)) (q (w 0x4cc08680f10b92 0x11d40e880250142 0x29341aa84e30786 0x444c180650742) (w 0x3c623a811d07ae 0x2c2c2cf80c3009d 0x209c3e687fd0fbe 0xdcc15b82e306da))))) (q (q (q (q (w 0xc2c2138221089e 0x210444d83250982 0x277c46186d11502 0x172438987190e36) (w 0x22440e88a450142 0x12bc02983a502e2 0x15a41aa84f109c6 0x4453b8269149a)) (q (w 0x7741d3404f88ea 0x9a4027832d0616 0x762027c35501e2 0x441e181470aa2) (w 0x1c0c5870f0d8a 0x3c646384f109de 0x6ac47582e31485 0x299c4be80df0ee6))) (q (q (w 0x1d8405082c30186 0xe5c0788a7703a2 0x212c47988c30a0e 0x1c4c388871b118e) (w 0x152c25485c902f2 0x1c207800d0e1e 0x4423a804f0316 0x13e27884ef09c6)) (q (w 0x14e02983a50049 0x3c6291803b07c9 0x3c42e2843d04e5 0x2d45228407071e) (w 0x121c0e884a31732 0x94c027805908ea 0x14e277801100a6 0x14c05ac3971655)))) (q (q (q (w 0x744049896880a7 0x14c05a800b08ea 0x4761c78a5480a7 0xa1c11f822506e5) (w 0x171402b82890516 0x19423a839307f2 0x5c420a811d01e2 0x13c40e883dd1732)) (q (w 0x440298a77009e 0x5d62b4805908ea 0x5d40cbc3a100c9 0x2d444841758022) (w 0x25ea029c05302ea 0xfb4528417585da 0x141c1cb81d11732 0x172438988c70dde))) (q (q (w 0x1c006870f0a96 0x11d402780530316 0x105a027c4f109de 0x14fc027405386aa) (w 0xd6452e8b44809f 0x128c47081ae8357 0x6b623a848703a2 0xdaa0d7c9a300c9)) (q (w 0x253a0e6c43910ea 0x14bc18a86f30e56 0x4540e783ed061a 0x78631689cb04e2) (w 0x2c442cc8a8f004d 0x1ec29686ef0dfa 0x128c050811b039e 0x74401281ad1002)))))))) (q (q (q (q (q (q (w 0x11d412a826d090e 0x1fcc3dd878f0ec6 0x15cc2a581e105ee 0x9c1948024804f) (w 0xd540f0801108ea 0x20ac02c854b121e 0x164027882900b2 0xd40ba8694804f)) (q (w 0x14242b984110506 0x152c3c7876312ae 0x277c01ac3191056 0x1cac39186d91322) (w 0x9c4068ad90e52 0x1fcc41480110786 0x243a013c059009e 0x2032029c05900a6))) (q (q (w 0x26444ef8053006a 0x1ca439587230db2 0xf0c01384cd1242 0x13c3f988290022) (w 0x272c38b402780b2 0x2a3c3cc83f4806b 0x1bb437e8a510a5a 0x231c238846f0772)) (q (w 0x18cc2b988f10daa 0xd440682590a0e 0x152c3c78763095e 0x13c3f988291056) (w 0x441d0839700b2 0x222201ac0271516 0xe5c01a8053899a 0x164027882b004e)))) (q (q (q (w 0x15c3458716804f 0x109c196403583ba 0xd4189830b0982 0xdb437e8597089e) (w 0x12bc1aa82690ad2 0xf742a5890f0f76 0x20a441585731122 0x2b0c317403580b2)) (q (w 0x1bf45478599158a 0x1bcc37781a50e56 0x105408e8a5101e2 0xd44068b9907da) (w 0x1d8c23a81d10ae6 0x152c48782110f76 0x13c02c88291056 0xd60138011105e))) (q (q (w 0x13ec0b3816514d5 0x248439686d109f2 0xd4266892f03d2 0x138c008882f0fa2) (w 0x20ac414878f0ec6 0x164027890f0422 0x6bc5824027804e 0xe8402c804f121e)) (q (w 0xe5c02980270022 0x164027882b004e 0xd61648866804f 0x92027c18b04f9) (w 0x4342d98011016a 0x9623a8027098a 0x14e295886f1679 0x2b72012c53f0049))))) (q (q (q (q (w 0x21c208dc3570226 0x222439586f3039a 0x1b6404541759386 0xfb408688710de2) (w 0x133426184c50b66 0x1bf42cb845302ea 0x20ac2a585730ece 0x11d425780251052)) (q (w 0x9c00883c300b2 0x22e004827c804b 0x17542a38a510019 0x130c1f68891149a) (w 0x18ac4c3410d88ea 0x6be1ef8a00835b 0x15419581ad075a 0x172438986ef021a))) (q (q (w 0x11d426184c50226 0x156013802504d2 0xb7a086c35515c9 0x21ac07841ad8012) (w 0x19c1c88a010882 0x4441781ad097a 0x136c2668059004e 0x24bc195810d0236)) (q (w 0x436012826900aa 0x136c086811503f9 0x1560128055125e 0xe8423a81af0985) (w 0x2c7a086c011074a 0x29340868485126a 0x9c0088055074a 0x7c41914055804a)))) (q (q (q (w 0x136426183ed00a6 0x2a3c2298175099a 0x1d9c37e85990b2e 0x441e184af0ae6) (w 0x9413a82f7004e 0x152c3dd876308ea 0x16402a88291056 0x11d429b827e804b)) (q (w 0x15617780f880a7 0x11d426283c70a81 0x14fc012802701f3 0x114c4fe40b5816a) (w 0x3e4266854b02ea 0x441e184af0ae6 0x2d4414882b004e 0x130a012c059004a))) (q (q (w 0x251c26686d5107e 0xe5c2a585731112 0x2d4414882b004a 0x9602c8475004e) (w 0x1dcc1dc81651079 0x299c3bc8471070e 0x128c050876112fa 0x9e23a848703a2)) (q (w 0x187c45c8aa303b1 0x231c00883c30b5a 0x78c2e48713114e 0xb0c3b040b5804a) (w 0x2d41838a77004e 0x212c207801108ea 0x1c6c461871111e6 0x2d601281e30b92)))))) (q (q (q (q (w 0x9f425189cf0ec1 0x1a4405a84cd09b6 0x62c003800d0d8a 0x1640f1840f121e) (w 0x13bc27180250022 0x1843f240b589e2 0x1f02030c8670f82 0x18407cc1bd0f3a)) (q (w 0x63c0dd8517062a 0x8fc3a1834b046a 0x4361ac8ad680c3 0x218442588f300c1) (w 0x1862e487190e22 0x1f4415d855700f9 0x20ac3f9880d1002 0x77c29a810d00c2))) (q (q (w 0x23c52f80570b8a 0x3c403280a90126 0x121c251805909c6 0xff420280a10022) (w 0x7445cc811d082a 0x942c580b508ea 0x168c12c803480c3 0x243c42f81470ec2)) (q (w 0x11d424384a300c2 0x13c4277801100b2 0xce41e44035816a 0x1f9c3f2855d10ba) (w 0x1d0c3f887710f82 0x1f60cf891280c3 0x1942f184450bb9 0x13bc008805901e2)))) (q (q (w 0x47402b808f89e2 0x2e6420283fd082a 0x29dc1ee889103a2 0x940088475006a) (w 0x162c23d4035816a 0x128c24580a7009e 0x136c012801108ea 0x24e2c5821a809f)) (w 0x1d842d682c91461 0x13bc487885f028e 0xa989e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(1,129758010237125),(2,8670969634170040967327),(3,113261375897747),(4,113262785314974),(6,131954415648880),(7,22951977030),(8,14698586312),(10,128108004597946),(11,22951977033),(12,136905372663977),(13,5030631860330166292938918716489796),(14,100616656699542),(15,13020315655),(16,8191340772507713265811),(17,671751),(18,131957100601557),(19,17176050852029605089532180528433414668539075987533092440113156),(20,13020315785),(21,13020356754),(22,136355616989403),(23,13356253330),(24,14228611241),(26,8855441579058466037956),(27,15906611389),(29,11275534473),(30,13423018121),(31,13423149193),(33,15089778950057228369924),(34,100617462104230),(35,22952468571),(36,16711852185),(37,7859218298442515480729),(38,106662426222643),(39,72543777420150553410306201),(41,67103500542409781271888052),(42,7969898756287098986646),(43,13691617436),(44,16711901397),(45,14351918195407746891782),(46,1121528813937426585),(47,328793012723589145),(48,34714477736027908638710810416388787111164226174980),(49,13020422290),(50,13020553362),(51,13893124242),(55,13209201853055220654116),(56,208914457518133),(61,34154294474152943808544774),(62,100617260753065),(63,64079857665652720261169304),(64,17181819067),(66,8670969634721743126687),(67,1270064574820999191),(69,4868313157240579073092861643964562),(71,2676392992086905306994250752196244799111757970),(72,116558635663509),(73,581899224233019532988401442966),(74,13020389527),(75,1058466322647048373),(76,15167840403),(77,1153058408100339881),(81,16175186107),(84,614090803262959741559964549272),(89,38884422113922013366774196199052525724),(90,8855441578508307431611),(91,120410751844472),(92,8120729636),(95,13578416105045296529477),(100,1697923583932031017),(101,63475284052850869712134291),(104,13020356757),(105,100065759912082),(106,100066162573463),(107,100066162565266),(109,15772401839),(110,102816686727334),(112,986405429872664729),(118,14351940718354289967108),(120,614090802709476361153528791192),(124,819754098429468729),(125,75263491403740715653734536),(130,14351828114618972332050),(131,828761849185181853),(139,39549320105166630940858937533779058861),(143,206716306530329),(145,1585329197550215197),(147,1974447),(149,927843789497966747),(152,71032583243123724316295314),(157,8191340772507713486999),(158,140753663516894),(162,193520221020191),(163,927840490963058740),(164,1121495824964321428),(166,58487938591320069111708987278722465796),(169,188021991923734),(171,16175055035),(180,1297054836638056472),(184,88521290514584),(187,15973728439),(194,1541591888941272553707278082113540),(196,11544101029),(197,122610244935854),(198,819738698890780713),(201,121506840690840),(203,959377234770387090),(206,16175161531),(208,11678318759),(209,12215238823),(212,8120918038),(213,100617462079636),(216,508940846713184282),(218,74960558972561707641225278),(220,89464975092337560468619289),(222,819738703185780789),(223,71939683296581733169045664),(224,16711901396),(226,7859218291844371890324),(228,8560118012599568990344),(232,990912328840544404),(233,369333656042749993),(234,9187334335453176643734),(235,1342104578082299938),(236,1032474636417778668382061895696),(237,1058466322244468931),(241,129207314636975),(242,132505849733240),(245,1080961229026328744),(246,9187527991886756577440),(256,1071985919098699949),(258,1153058408100077721),(265,3383655),(267,16712081577),(270,11437233557518980341782),(271,9445818446511735234718),(273,77380144614742743680532632),(275,7969952822025031721107),(279,65591014940169357462020245),(280,842274297670394025),(281,131957436268703),(283,9150395774467387613225),(284,61146779990770794055744428843531812868),(285,1369121227842879528),(286,1369155862660497452),(288,7859159753297432445081),(291,72846340749794557503545480),(294,140753462059167),(297,131955422773452),(301,15235399879),(302,8120844338),(316,1058466323251191995),(321,24025874499),(322,1396220891536728089),(328,22951976982),(330,1711499812279844956),(335,6287740115727710022884872587182084),(336,1053964920902049951),(344,7600887321317233541270),(360,846777347407683748),(361,824258248618221716),(362,9445818463006825767088),(364,102816619372694),(368,1153058408100192409),(373,71939757092565227463319718),(378,136902687924377),(382,918838790138970266),(387,8670956120072422588468),(395,11363613216609780801565),(401,188185324230183448801647394820),(408,1058466322781266079),(413,1477242805083775001),(415,72544109439018734414512264),(429,860287046576799892),(431,23891517517),(434,855786745887121574),(436,93694038668630720082337817),(437,1486237360290619461),(446,8855392017468908593208),(449,15705210989),(452,72544109439018734414504072),(462,113262516822174),(468,8707921672961711882405),(469,8633932013241554550938),(472,188021387845654),(473,180325209153544),(479,13826064583),(480,13826056386),(482,1540282755110592543),(484,64640648646685379583578765819834925062),(485,180324806451208),(488,1873531533538009113),(489,9445588746436856774809),(493,28253757476),(494,986405429537317021),(497,72845971977062463657509050),(501,8560262141533687939208),(511,18777536173453923543995032115274104836),(517,990909029500002451),(518,16711925943),(519,927844339253755958),(522,16107839691),(524,549711573879893098299791671443),(534,196819964010575),(535,1657386792527847503),(538,25569378374),(540,178125917454405),(542,100617059377302),(546,113261375897737),(547,8560293671679284551816),(552,14027415752),(555,31243054203297672701952713849991595965807566389252),(557,3925083617061781419952412678152535570640846852),(560,8892389109851255054537),(574,1751945887061426180),(596,66528037658660),(597,188021790400537),(603,1117005968963780728),(611,15973728415),(616,12765570287405265018909),(617,1058467972988494019),(630,22951977039),(635,8855509141298811019459),(646,235233695552968599099492401156),(647,23575750731575332442406918),(650,9445579743086698168480),(656,8560194570494699405465),(659,486421199040454697),(664,136355146301549),(672,67103500542409780936261790),(685,128654940938292),(686,14316384831183379365892),(690,22013345809),(691,11585510140370808692762),(693,66528037658697),(698,21460130551753330342887428),(710,74960263824656528288186481),(713,7139687983347417645198686195736580),(714,25502253147),(717,70124486763723117825433736),(718,911215751445790194743954997288),(721,7600896326866750914621),(723,70124486759219518130954376),(724,17181687995),(725,918833841732657300),(726,1080977171944816749),(729,999920078253678739),(732,8670969634170376544442),(734,28723265586),(735,9187559540725325930664),(744,4464440851152175808532),(748,1053967122341519534),(753,113261375971486),(754,1085496716369977517),(759,71939757254721205549359317),(761,23892107377),(764,112162468438180),(770,16175055023),(776,508967238280806460),(777,1153058409979224233),(778,1582191371073917402547305542893572),(779,93699573259359712713261094),(780,14647012050793696116740),(781,14794631044877875544068),(782,17181794479),(786,3547433),(787,1076482920313839767),(788,995399983804268701),(791,188181697009966716149051817988),(792,14610163604140780027908),(794,14942204997467551956996),(795,28253503538),(796,8670825501939333480621),(800,1540276157235519513),(801,27505239355246035083657239),(802,1153058408301666473),(804,3468303168071438483481),(805,3186971),(806,39050575613387873410417678529133265052),(808,1080992565509873716),(809,3514711),(811,113261375897751),(812,3481897),(813,27716534310),(814,3186987),(816,6308782130),(818,136905372393647),(819,128657088454767),(821,1463696820017659944),(823,140750239965257),(824,927851486079336520),(825,1715933586744115273),(826,3547445),(827,25501802525),(829,208921840746604),(831,132507057873052),(832,3547447),(835,3416379),(838,16712057022),(839,34156249865056302080851974),(840,13020315653),(841,3383643),(843,136905372541081),(844,136905372795063),(848,3416141),(849,3481929),(852,3187019),(854,1121496924207513750),(859,3449175),(861,3514715),(863,3416411),(864,27985068082),(866,13020315665),(867,7010591510958058045590),(868,2892119),(872,3514721),(873,136905372426415),(875,14631469149),(876,3449189),(877,3481957),(878,828761849184362533),(880,34156213174257078814285865),(882,62129789698118),(883,1153025970560802971),(886,3383659),(887,3416427),(889,3481963),(892,106665111339066),(896,65289410679062857581273236),(898,27716632626),(899,106663903379496),(903,128655880765546),(906,66527701729336),(911,106664842903606),(912,14228668562),(914,131953475821620),(921,1414164371814653994),(922,67103463608383188885553298),(924,8855274924978914787386),(926,59379802587186),(929,102266796671027),(930,1121500773102297254),(934,1121528812863561912),(940,8080646798915438813337),(944,927837191354384408),(953,11437355163505415086118),(956,10330428913095199105044),(957,8117526774614708166811),(960,1071985918628880557),(962,508939197244416041),(966,119859787743325),(968,65289853400927223680278678),(976,66498890031626628566835352),(978,106664910069911),(984,981897980142665818),(990,71032583247640517277892755),(1046,1540281105843150873),(1047,8080633281519486935193),(1048,65288746528717261354745992),(1049,824258248953856148),(1050,66525956866098),(1051,196270073798709),(1054,193138595433860469253046665220),(1057,1058466873409683663),(1060,8043739782374401204373),(1061,3383607),(1063,544969643463688233),(1064,3121273),(1065,14351864145614343290884),(1066,196820165550118),(1068,9445818463007429746864),(1070,11437260579666835947545),(1071,927843789497942074),(1072,3481959),(1074,23576488700422420093337604),(1076,3088741),(1078,8707921672961711882412),(1081,1630365194897940522),(1083,8121098308),(1084,1387141124581662756),(1086,136905372795061),(1088,4464364289959383040008),(1089,878300893853974677),(1090,140754200232119),(1091,8121057340),(1092,7584055364),(1093,140754200363191),(1094,25502113852),(1095,954863184681312297),(1096,8117553797861740028051),(1097,25300942918),(1099,9187564043772244574344),(1100,9445818436615727816864),(1101,12282405014),(1103,12550840474),(1104,16712007864),(1106,27985141820),(1107,3416445),(1108,25300918332),(1109,66526627987512),(1110,208914793455676),(1112,207265324261417),(1113,66527835906089),(1114,102816686727318),(1115,9445818437715239444640),(1116,23891681316),(1120,3449209),(1121,3514649),(1122,27985281115),(1123,3416421),(1124,3416373),(1125,140754200232117),(1126,2891897),(1129,195720250826793),(1130,972894631594852509),(1131,2916357),(1132,927841590474686518),(1136,98966449619093),(1137,190221686366234),(1140,8892186430823445373088),(1141,102816686710948),(1142,208914793062453),(1143,24025874505),(1145,3383639),(1147,140754200231993),(1148,9445854494000049094809),(1149,11476992165),(1150,15704367109),(1151,3473529),(1153,3407993),(1154,1657386792527667248),(1155,1116992771199557683),(1156,17181687991),(1157,9445818460806728720560),(1158,9445818460806728736944),(1159,1117015317832646776),(1163,195728707903685),(1166,2932743),(1167,8744603467186022228116),(1168,25502244956),(1169,14295916695),(1170,188022797254729),(1171,8121057348),(1172,1153024871250657440),(1173,1657386792662171721),(1174,206716306628633),(1175,121510733455532),(1176,14315015698961427202052),(1179,128656686538949),(1180,100617260621977),(1181,62129789829193),(1182,10805797016),(1183,17181687967),(1184,17181819063),(1186,195720653922372),(1188,1121499673590669476),(1189,423383448909439001),(1190,195720317820963),(1191,25502244924),(1192,11437233557519181594646),(1193,11474127033020337799176),(1194,269893900405549592242462785540),(1197,28253716516),(1200,195720318132297),(1202,7584055332),(1203,59379131236388),(1204,128656954900658),(1206,17180778591),(1207,544994932298260521),(1208,8121057316),(1209,1825610005947136739028914172723204),(1210,51682550030386),(1212,23891632164),(1214,1540282755110592537),(1215,539806239365111299974458753179),(1216,188572553150496),(1217,13691756731),(1218,23891386441),(1220,136905372664009),(1221,136905372639433),(1224,3449191),(1225,3449143),(1226,1121513418693992617),(1228,196819963797545),(1230,8670956115124821647541),(1231,72241988714110318246510746),(1232,195720317935657),(1235,959370086870974611),(1236,17181425775),(1237,17181818943),(1241,66527701991480),(1242,16711925871),(1245,3394471156330082484265),(1246,13691756725),(1247,8121098332),(1248,66528037535800),(1249,208914793455708),(1250,9445818437715642007703),(1251,131957099798620),(1252,208913383776309),(1254,11437233557518980292630),(1257,124258908299445),(1258,60479448432713),(1260,8121073734),(1262,180327490854980),(1263,3481969),(1266,1121528264248590521),(1270,71939794188730202393526444),(1271,202317723713616),(1272,16175186142),(1273,28186492957),(1274,3449161),(1278,508967238280904784),(1280,15973728443),(1282,871611341558253907437834272800),(1283,51682550005810),(1284,8043757814362546061384),(1285,136901748498596),(1286,1080966177230889052),(1292,72846488485888830205403332),(1296,4464440851153048338457),(1297,66526762311702),(1300,14631469139),(1301,981884784526180375),(1302,24026931238),(1304,544994932499611701),(1305,71032730776550515221758147),(1307,233653805088815),(1308,7969898772228406386757),(1309,6936804533563573993620),(1310,16175186103),(1311,1153058409979240617),(1312,9445854489603344892057),(1313,927837192025522216),(1315,129206912049330),(1316,9445818464107210014889),(1318,16108044397),(1319,23623073809),(1320,1630365194763722826),(1321,128657491050589),(1322,14966907074),(1323,122607761555607),(1324,8338932739496235008195),(1326,855784546662473897),(1328,8560262142083779338376),(1329,128655075156022),(1331,1540282754305286169),(1332,959367887847833757),(1333,279798931323641768027426439172),(1334,136354072559709),(1335,8781713157803979694253),(1336,11437260581316170539046),(1337,819754099503210553),(1338,14631469151),(1339,8117526774615043907737),(1340,129207516127422),(1342,140754200207513),(1344,23623090193),(1346,1544796800904036425),(1347,1153025970829393953),(1348,9445818464107209818285),(1350,195726291075108),(1351,202317723713613),(1353,1153044112771252383),(1354,851279846181159064),(1355,1540282754506612761),(1356,130856783405239),(1358,188022797180950),(1359,209463274078240),(1360,1153058408100200601),(1361,25501802541),(1362,124259512279187),(1363,14020606488585172320348),(1365,22012305425),(1367,2924887),(1368,188022797180995),(1370,423388946467561504),(1375,508966137829752905),(1376,129207314800830),(1377,208914793062445),(1378,25501851677),(1380,1603343596931948585),(1382,14056842373115293614154),(1383,131952670515240),(1392,1540274507968077849),(1395,23018913830),(1396,45084674670614),(1397,7859159753297432559769),(1399,6936804533563641110676),(1400,193524851785820),(1401,25569148978),(1403,1121515067961442473),(1406,66527701671977),(1408,990912328102043799),(1411,125731753547593655125327897),(1412,855786745685754026),(1413,8121098276),(1414,112712626946228),(1420,25234964692),(1421,959370086871089305),(1423,918837140468826260),(1424,846777347407757476),(1427,7584178249),(1431,1117024662205251730),(1432,77380144848943670346997936),(1435,136905372663991),(1436,828762948898160788),(1442,100617462022292),(1444,116562058395806),(1449,6936791021115222990996),(1450,8634004063687424286788),(1451,117110539198617),(1453,14020642490993509072988),(1454,9445786928462243078334),(1455,486422848576331802),(1456,1711499815501332540),(1459,16711876789),(1460,9445588753034396377243),(1463,8634062630276407222431),(1466,8707921672961711890605),(1468,614088989874230330610915983428),(1471,846777347407757460),(1475,1080970572995698780),(1476,423383449647669303),(1478,1121499673456427156),(1480,7600896323567142273179),(1483,12618473766404674437174),(1487,64382827039861670885548181),(1491,131407344656581),(1492,1153054011530395838),(1493,1062978718233125037),(1495,6936804533563976687785),(1496,1080985419087511673),(1500,1153022120726593688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461108 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295c04981bf07c1 0x170412d80f100fa 0x77c5d585ef006e 0x440c980a90b16) (w 0x24bc05a84f1004a 0xd426d82530972 0xd4027805909de 0x96c4d3808e809f)) (q (w 0x17bc01b820b0a02 0x24bc277858b1756 0x4441780250972 0x1c017808e8127) (w 0x13c41780930316 0xd449784db04a6 0xd600884ef09e2 0x14a027c3c107c1))) (q (q (w 0x92029c011006a 0x18c2a0408f812e 0xff40298891011e 0x9423a84d30986) (w 0x36c0124053806a 0x9e4198808a811f 0x20aa045c0250022 0xacc2b889d90b1a)) (q (w 0x10142dc81a10402 0x3bc1d783c104b6 0x29841f080e70072 0x1cd2049c01504a6) (w 0x24c04bc06b0806 0x11d4251848b0116 0x136c497801100b2 0xd4029808f004a)))) (q (q (q (w 0x15c4331859c8127 0x65450083c914d6 0x21744a8821d028a 0x212c47986d10cee) (w 0x1c4438d88a713be 0x1b1406187130e32 0x95c348801f001a 0x24207892d0592)) (q (w 0xcc43b08307096e 0x24bc0f484cd04f2 0x9401a8053011e 0x245c340a980b2) (w 0x264c4a840b5896e 0x25c26380b481cf 0x23c0548475004a 0x16402984cd006a))) (q (q (w 0x172421a8b5a81df 0x76c031410d9126 0x15c408683af022b 0x23c26680b501de) (w 0x24c054809700b2 0x14c23a8025006a 0x2a625182268127 0x3be13c8331000d)) (q (w 0x20ac3f981b11019 0x3f43038335141a 0x11d406a864d013e 0x35601280ef00b2) (w 0x256c237817d08ad 0x1c1451b89930d6e 0x1ca439587230576 0x1f445ad88010aae))))) (q (q (q (q (w 0x1d8c3dd882b0fe6 0x1d0c06a8141141a 0x20c26e84cd02ee 0x24c054808f01de) (w 0xd402984750022 0x39a08dc059004a 0x1ca415d80c3107a 0x2d6c40083b70772)) (q (w 0x1d8c3dd87f30fa2 0x132c29c8aa5141a 0x43400381410222 0x20c26685710b12) (w 0x24c054808f01de 0xd402984750022 0x13a041c059004a 0x23842658403082a))) (q (q (w 0x46a027c4750902 0x3bc00a804f0106 0x2c23a80a9011e 0x9401a80530126) (w 0x5e458f404f8022 0x12dc240800d1616 0x9e4198808b0012 0x136c012805903c6)) (q (w 0x1a409880648107 0x24bc3c080628117 0x2764372882a8127 0x24c2b88115075e) (w 0x20c04b808b016a 0x14c266805908ea 0x20e0278025006a 0x11d40f182790831)))) (q (q (q (w 0x24e01b891e8117 0x2ac04bc26b0b55 0x94c1e080f08153 0x2d42c48116816b) (w 0x2ac04580930152 0x20bc041800b04d6 0x14c49784db009e 0x940088059006a)) (q (w 0x203441b8506806b 0xe84597404f8fe6 0x14e02c8011006a 0x13a041c3d90911) (w 0x249c027c82b0aae 0x15c25c8bab0a92 0xe941cb80e10816 0x14c278800703c6))) (q (q (w 0x4401a802509de 0x21dc405408b80b2 0x71c5cf8082816b 0xe941d082eb046a) (w 0x10dc22d87ce8107 0x145c20983170aae 0x20c0c78a0d0a26 0x1840c08acf048a)) (q (w 0x232445382110786 0x2a0438888f31096 0x235c05a871b0da2 0x218448e8713118e) (w 0x7dc0bc85c90e32 0x1861cb89270172 0x245c03081bd0e49 0x1c4c4638475124e)))))) (q (q (q (q (q (w 0x2eaa030c3970b92 0x1842a4892f0972 0x138c2c5834b124e 0x78c02c808b009e) (w 0x13bc02984f1000e 0xd41cb8011004a 0x2b3c0c0872480c3 0x9bc03e89270172)) (q (w 0xe5c02c804f00c2 0x13c400381e3006a 0x18601284ef00a6 0x23a041c1e301dd) (w 0x100c09d408b80c2 0xd841b3800701ea 0x29c30385fd069a 0x20c00884750946))) (q (q (w 0x2ec4262408f804a 0x13c23a80b58222 0x18401280530106 0x2e602c8035072e) (w 0x133426e848501a9 0x9404780b90f7a 0x22c01a806100a6 0x162405a8006811f)) (q (w 0x20c0278475011e 0x1841cb802500a6 0x13e0458059006a 0x162429c8021000d) (w 0x22c0278177154a 0x184029802508ea 0x440cb80348043 0xe841cb80590036)))) (q (q (q (w 0x13c42778011006a 0x12e40498a6e8037 0x82c4d3404f925e 0x15c5378061841a) (w 0x295c04f84c10216 0x162c0d5804f0816 0x6c13580ab000e 0x9423a84ef09e2)) (q (w 0x840088035074a 0x13e030856e8037 0x186012801b01b5 0x1ef42c48117125d) (w 0x2a401d408b800e 0x1314065847f0712 0x184045806b0222 0x9ac0418015009e))) (q (q (w 0xe94010801b00a6 0x940088475006a 0xb7401c82468037 0x96093801a8043) (w 0x58c30682511251 0x1b4418a85a309fa 0x24b4164871b0e2a 0xf94251844f0ec2)) (q (w 0x2bf4383851d07ce 0x111401781470a9e 0x94487818b0e1e 0x138c00d801100b2) (w 0x2de201ac4f109de 0x16401a8397004a 0xde201ac4f109de 0x9241a5837b051a))))) (q (q (q (q (w 0x5c400d81d10c1a 0xf742788011105e 0xcbc1bc403b806a 0x24bc121860d0696) (w 0x20bc0b8801b0076 0xd41ee84f10022 0x248426680268077 0x229c42588f31186)) (q (w 0x1c4c388871b0586 0x17644e985c911b2 0x16448784e308ea 0x13c4008882f0ec2) (w 0x1c3c34886c509de 0x9e01a803b0316 0xe5c5bc8011032e 0x13c42778059004e))) (q (q (w 0x9c0938006804f 0x9e00d84ef09e2 0x6a01ac01b0c0a 0x6a01dc02702ae) (w 0xf8c00d404f93e2 0x136c49f80b280a7 0x13c2c2805309ba 0x11d401a803b0c1a)) (q (w 0x2d5201ac0270036 0x2d742c284cb0226 0x11d40f283430c06 0x6c3068605072e) (w 0x16bc127856c8077 0x2e9c49b845f1216 0x2dbc300404f8c1a 0x24bc127890b1722)))) (q (q (q (w 0x13c26184cb09ba 0xe94302860d0076 0x6c0168475006a 0x9e01380590022) (w 0xd600d860d0c39 0x128c3b082850bfd 0xee222801107ce 0x15240c08a491485)) (q (w 0xec1cb85070a16 0x1c4c38888c71096 0xb430682bd0b9a 0x6c51e88d900b2) (w 0xce44ce885e8077 0x1dcc42e883d066a 0x16ec23784710772 0x212c479897d14ce))) (q (q (w 0x1d8416185cd0e22 0x11d401d814714ee 0x15fc51e88d908c2 0xee00d8011006a) (w 0x19fc027c24f0b61 0x1b1401d84dd125e 0x62c0038a550d22 0x13c43068035121e)) (q (w 0x9c2bf84e309de 0xd602c801b005a 0x217c524854916bd 0x180c19a8343036a) (w 0x134c0a3860d147a 0x131407e802d0f7a 0xd400d857f010a 0x9c4218059004a))))))) (q (q (q (q (q (q (w 0x97c42f403b88ea 0x290c19a8343109e 0x26f444c860311b2 0x29dc49e860d147a) (w 0x131404284b70076 0x11842bf84751086 0x164008801b004e 0x13a008c025006a)) (q (w 0x1374497867f0c1a 0x15fc02c802d0022 0x1f42008c01b004e 0x69c335401b9296) (w 0x166442a80bf03de 0x231c4ef8861128a 0x152c25487130e32 0x206c40e85730b92))) (q (q (w 0x2a1a012c2110022 0x1b442f584fd062a 0x1724389871b114e 0x83409a8332804f) (w 0xdd41bd8983137a 0x15242278026806b 0x92401685b10b6e 0x942c380278c1a)) (q (w 0x4440f834b09c6 0x1bda012c0110382 0x29ac0a6402d8c32 0x127c53380c70b26) (w 0x126c07682a68077 0xee402d80c70672 0x27cc561855d0076 0x229c42588f30da2)))) (q (q (q (w 0x1c4c388871b1182 0x9a01dc25f0b92 0x2dc1a5858b09c6 0x9e008802503c6) (w 0x145c21e81910fb5 0x126424f847d0176 0x159a027c77f0ea6 0x2ec043814b1136)) (q (w 0x78c476880480a7 0x2c2a02cc011103a 0x1fac52e87db02f6 0x14c24d847d00b2) (w 0x192c02783b900b6 0x218447989f30aba 0x23043fc88a70d0e 0xec38987190e22))) (q (q (w 0x2014013881d0b92 0x12bc3a987ab0efe 0x2dc1a5821109c6 0x9601281e30022) (w 0x94013c0110381 0x13e0088b48804b 0x13bc27880251691 0x10ac4b940258022)) (q (w 0xa0c26b84d903e2 0x2d8452885990b2e 0x1bbc4ef88611386 0x15cc3898719114e) (w 0x1d4c40e85c90a9a 0xf12029c81b0f56 0x36c029405989d6 0x18140088025095e))))) (q (q (q (q (w 0x704008881f004a 0x3140a940618022 0x872041c05b10a6 0x24c430c8083018a) (w 0xaf43f840838c62 0x15c445840858ffe 0x183416086030b9a 0x1fe401880530fb6)) (q (w 0x12bc00880250686 0x2264486812a810f 0xc543f584c3098a 0x1c42358251099a) (w 0x1b043ed85e90bd6 0x172438980c9114e 0x183403080250a9e 0x1fe4008880504be))) (q (q (w 0x9400a80111036 0x21c00884af00a6 0x24243068052802b 0x4401284af002a) (w 0x13a00ac011103e 0x5400280611582 0x6da002c343004a 0x10c427e404f832a)) (q (w 0x2b84327851102d2 0x20f423e857509d2 0x11c4237819b0332 0x183401d881c80a7) (w 0x15c4153824d066e 0x145c28984950922 0x23cc3688ac500a6 0x229c36088611096)))) (q (q (q (w 0x1c4c38c87110e36 0x2d2412f81410b92 0x1eac3bf88050ff2 0xee03080110ea6) (w 0x2072029c60d1751 0x1401d4087937e 0x1c411c81848077 0x2b0c2ab88b9129a)) (q (w 0x2b140a08513151e 0x1dfc4028b49103a 0x277c43087530f56 0x1c4c46388a70e32) (w 0x14c30385710b92 0x184012803b0692 0xee00280150022 0x1b04266846b1085))) (q (q (w 0x1fe440e825f137e 0x17243898011100a 0x942c485fd0c1a 0xd2400a80050076) (w 0x2dc00a803b1582 0x1272002c011000a 0x9c00240118ca6 0x561be8804800b)) (q (w 0x1802012c16d07a5 0x17dc0b0402786a6 0x11b4416403b8bea 0x201c03887ec80a7) (w 0x22e00580d680c3 0x68c03680690782 0x26f45778056811f 0xf9c0b7841b0127)))))) (q (q (q (q (q (w 0xbbc01c870107d2 0x72c1ce8372813f 0x2a60368069048a 0x72c1b982ab0345) (w 0x1b5c2f640b38152 0x2c6405ac713114e 0xc5400284a3094e 0x2e63068898816f)) (q (w 0x209445c8aaf0521 0x1b5c04380bf9056 0xa6c0bc80050176 0x128c07580b70172) (w 0x2de17784a701d2 0x26f402b824b0165 0x166a059c0d1073e 0xeec32b80d7048a))) (q (q (w 0x39406880b307ce 0xbbc01c80a5015a 0x67c04740c5816e 0xbbc01c82450396) (w 0x180a047c0b7013e 0x68c0e5837106c6 0xeec224802b019a 0x27c0478657088e)) (q (w 0xbbc01c80c50e02 0x271c05f402b816e 0xc341d488a10dae 0x23a420e841f1602) (w 0xa3c12d838f00ae 0xf9c0bc828b030e 0x2ec06880b30392 0x1ac530815502b6)))) (q (q (q (w 0x2b402580cf0072 0xbbc015816d0e02 0xa4440c402b816e 0x207c2e4871111e6) (w 0x147c00280bb00d7 0x108404b402b8056 0x5b42458a7701ae 0xac02580b11246)) (q (w 0x108453b404b816e 0x2c4491848b0b56 0x12c133802b016e 0x12e00284f28057) (w 0x1c6c36886d709f5 0x206424b800e811f 0x1724388808f11e6 0x2284035c06b103e))) (q (q (w 0x3dc058800502c6 0xac02a803905de 0x23c28f806a811f 0x1540b180b1000a) (w 0xac01c82ef01ee 0x129c002806a811f 0x1482035c08f0946 0x3cc12280a9051e)) (q (w 0x25e015803905de 0x25c17780390b4d 0x1b5c043881e812f 0x94428e8096813f) (w 0xac002889b013e 0x58c04784a3094e 0x170c1ca402b80d6 0x574025406b8b82))))) (q (q (q (q (w 0x25e4798016811f 0x19cc2ca409f8d3a 0x2ebc02b40a9899e 0x2de2a788208167) (w 0xcea05fc0051451 0x143fd409f813e 0x1eba063c4e5018b 0x15fc51e40cb800a)) (q (w 0x143fd88231042 0x173c4348978819b 0xfc42bd852a81a3 0x35e23786c081ab) (w 0xb6c06dc3490565 0x17a070c6570bc6 0x146c44b40e584ae 0x1ba4329801681cf))) (q (q (w 0x146433883b50a2e 0x23640ca80050f62 0xa40738a4301c2 0x3a62f18009000e) (w 0x3943b08a7d1691 0xa40738a430c1e 0x23642f18009000e 0x3a443e814701c2)) (q (w 0x19c44c5872081c3 0x386004800701c2 0x13e2074c89b0e3d 0x5c35b86cd0f1a) (w 0x116400287b109ca 0x1c00480e1001a 0x3be02589b481db 0x16b44fe8a391111)))) (q (q (q (w 0x3401780290f1a 0x140708009000e 0x36076867101de 0x1be4356894b11b1) (w 0x129c2e987610b52 0x24003851f001a 0x3b4338804b0cae 0x143d884e508da)) (q (w 0xcfc2508720801b 0x1c0178029001a 0x3b433880e10012 0x1400b87b0801b) (w 0x1c82017c71111e6 0x195c0048007038a 0x1402987b081c3 0x3b638888f311b2))) (q (q (w 0x38601780e10ce1 0xedc4328a2d0c05 0xa44276836306e2 0x5e402581c3001e) (w 0xaf407080a10502 0xac1778147009a 0xa434880ed0ec2 0x12dc00480070d8a)) (q (w 0x236400287b1001a 0x232432b85e3003a 0x23cc38c88610e26 0x3e01786710e22) (w 0x1c02a84a30e41 0x1d82014c6570012 0x143d8802900a6 0x195c2f1801d11b2)))))))) (q (q (q (q (q (q (q (w 0xbc338871111e6 0x227c37c400f801e 0x1c026825f028e 0x3c2e4401d8012) (w 0x1c7a007c00d096e 0xa615b82c101b6 0x172400780c91485 0x1c37c800d096e)) (q (w 0x134360402f8012 0x1c4c32b889b028e 0x1c00684b70b92 0xbc38f846d0012) (w 0x143d88009000e 0xc944bf402f881e 0x51c12a8005003a 0x1c12f86f9009a))) (q (q (w 0x5e4390802f0012 0x7600480070d82 0x10dc1bf802d0af9 0x98c130806f0a2e) (w 0x3a416081951332 0x744bc850b1172 0x7c32b865910c2 0x231c0078a430d22)) (q (w 0x12dc360804d028e 0x23fc0048007001a 0xa200ec00d096e 0x195c00485e3000e) (w 0x3c521800d096e 0x1c4c236801c800f 0x143d880070b9e 0x1652003c00d096e)))) (q (q (q (w 0x108c24340098aae 0x76333881c801f 0x7aa00fc92f14ed 0x133c030402983f6) (w 0x1a016ca4d154e 0x2ca017c06700ca 0x1361718a69137a 0x1f3a017c063005d)) (q (w 0x1a02ac7ff0586 0xd0418540618682 0xd341a5800680c7 0x133c566859480cb) (w 0x1be083817080cf 0x2ce26985b3005d 0xc42064c2d71169 0x10b42cb40db84d2))) (q (q (w 0x160c00340e18aee 0x442de40e98b02 0x3b6138802e8023 0x9ac436838b005d) (w 0x112c02540ef84d2 0x3ce2ff823301e3 0x9ac01740f58c02 0x42e2a787de820f)) (q (w 0x1f7416c80bb0351 0x1f4c16487bf000a 0x190c259410d94e6 0x1c8c35b86930522) (w 0x133c55a89c90e52 0x4343eb846d09ca 0xb2415e80050fba 0x1a4111410d8fa6))))) (q (q (q (q (w 0x20630580808223 0x1fea08ac46d0ff5 0x20443ee87cb00be 0xab208bc5bb08da) (w 0x2b9c492411b8342 0x162c003411d876a 0x7fc54941278b12 0x1b244be412b849e)) (q (w 0x11cc268413189fa 0x214c02181d709ce 0x1a5434d865d00b6 0x4ee1a183768087) (w 0xba0a2c0051045 0x17820a3c47908ee 0xb4a0a5c2f3094a 0xfc07d414d8162))) (q (q (w 0xed423681d2807f 0x54e024881c81f7 0x4a6090812909f5 0x1f1a0a2c4e50289) (w 0x2e5c24d89250186 0x26604c80d282af 0x32069c60b1109 0x17f43008589069a)) (q (w 0x1f3a006c60b0c3a 0xe4418415382a6 0x2e005811882b7 0xba04ec09d005d) (w 0x29c01740a5814a 0x43e087802e814f 0x7a017c0ab005d 0x11b44a5401f88ea)))) (q (q (q (w 0x144118153028a 0x466004880a8157 0x5161a482d706e9 0x51445b81511529) (w 0x94430683491136 0x10bc10c805a82c3 0x59622c892b0b3e 0x34c32289890e71)) (q (w 0x1fd20b4c60b1196 0x27540ca8571147a 0x201c23684e5023a 0x1f5c4c58803000a) (w 0x1404f880682df 0x202c02487c50fae 0x5a20b7c80502de 0x20140b788030942))) (q (q (w 0x13944c0801682d3 0x5c6453800882df 0x202c0bac0530d6a 0x201402482170f8a) (w 0x1fd40b48005100e 0x27542b8894082ef 0x14403846d09ca 0x5dc30589951006)) (q (w 0x5ba0b4c80502d2 0x129402e4177899e 0x616252888280bb 0x25604a81550015) (w 0xafc0aac54f0f99 0x1bc28a41878216 0x183c133832f049e 0x120c59884268317)))))) (q (q (q (q (q (w 0x1fc1ae845d0902 0x6244a4835b0bf2 0x183c59b82670316 0x1fe1a28347000e) (w 0x183c03f81110235 0x14c415b8a4d0a92 0xb142ad82670596 0x61c53181550216)) (q (w 0x61e13382b08237 0x62e1a28347000d 0xe0a0c9c54f1025 0x14c430782b71542) (w 0x2934085855b058e 0x8bc0a441978236 0xe0a0a4cb3704ce 0x293434b8149007e))) (q (q (w 0x5260cb811b056e 0x534575832f0311 0x42c1608a6304ce 0x14c415b811b032e) (w 0x293208dc3830292 0x133c4dd4149842e 0xc6412c8005016e 0x46e0a4811b0216)) (q (w 0x526526898b0705 0x412029c6b700a5 0x50c044893105f2 0x13ec52786c10966) (w 0x1afc236849b0252 0x23cc36885ed03f2 0x1c4c388871b114e 0x3da044c4e5099e)))) (q (q (q (w 0x22405b40a7814e 0x23f42b085c9000a 0x1427280b681ef 0xabc05d8a9c820b) (w 0x152451f807f04ce 0xb9c0828a4d0c1e 0x298a094c0f70a62 0x41406c812914ce)) (q (w 0xc3ac4129876a 0x55405b805d094a 0x1524492812908da 0x3dc2988383020a) (w 0x146c01f4003949a 0xfe30782e100ba 0x654531807f0e89 0x146c28b810b031e))) (q (q (w 0xfc1da82e70a92 0x3dc29883830786 0x1ae443088a1149a 0x3dc29882e70006) (w 0x64c250874c8007 0x14c452682e70006 0x14c2001c38301ee 0x55201fc0f70292)) (q (w 0xc2ad80e514fa 0x64085803f0326 0x2934307888514c6 0x6607b85310706) (w 0x1924085818f01cd 0x156c0828a4d01ca 0x129401e81550006 0x14c41c18019076a))))) (q (q (q (q (w 0xf601f819301ee 0x2ec0c78ae7093d 0xcf408886c706ca 0xf453182db147e) (w 0x12941da811b02d2 0x156c01f81930032 0x183c08283830006 0xe52680f70a62)) (q (w 0x180200cc4d91155 0x31201ec58500c2 0x1fea01fc8a70b2a 0xfc35a8005002e) (w 0xfe001898b0fee 0x103451e844b011d 0x183c16d81110d5a 0x1f0415f87e480bb))) (q (q (w 0x2744b44061831a 0x1f0402f87d280ff 0x5a202fc7e50fd2 0x27618a83190616) (w 0x48c33184eb02c9 0x7bc10c862f0476 0x277c36885970b3e 0x31622c872b0e5a)) (q (w 0x167c0f782190c5d 0xb943c840e58b2e 0x2d9c250881a81cf 0x1ca436c89a10fde) (w 0x1f7c00288210012 0x3de52685730a3e 0x15c4082c3490d19 0x2fc272894a8217)))) (q (q (q (w 0x149c3f88b670942 0x42c3ff808102d2 0x54c3f080051046 0x15c428f8a4d01ee) (w 0x204055816881ef 0x2ae08587ff0ae2 0x312085c5731025 0x2444489650736)) (q (w 0x1d6c3d9882114a6 0x140d285730f0e 0x2ac0858a4d0a4a 0x12440c40c581ee) (w 0x2282085c7cb01ef 0x15cc529411b85ce 0x272402987288247 0x4140b486510ffa))) (q (q (w 0x3142b880810236 0x2ac00288210246 0x14e05585730f9a 0x7602980490039) (w 0x14e06080bd0c29 0xc2c1a8834f000d 0xed40ca8ae88157 0xf6c39440bd8186)) (q (w 0x31607685c48183 0x38a060c0c10011 0x2c82071c121024a 0x128c073410584ce) (w 0xa9412f868e81cf 0x48e45981950546 0x2bda092c95312a1 0xaec3df41298942))))))) (q (q (q (q (q (q (w 0x50e13a80610faa 0x17fc3568589011d 0x73c2218542811f 0xcd40af87330096) (w 0x208a0a4c5fd0bfe 0xc640388557111a 0x26ac17d414d914e 0x5220a9c543039e)) (q (w 0xc2bf85490d0e 0x140a688a700e2 0x1c6002814d0c1a 0xec454b84ab0a19) (w 0x212c47989510c82 0x5261da80c30576 0xfdc07f84e70969 0x8ec33186a900b6))) (q (q (w 0x23aa07fc1ef01ca 0x1c4481414d85c6 0x57e50284fa82ab 0x4fa0b2c26716fd) (w 0xe84245413f82d6 0x1dc03981b282d7 0x22a42e441938302 0xed432d869c832f)) (q (w 0x1d140c781999556 0x183c44585190f4e 0x6643d3419f8692 0x6660cf879f032a) (w 0x6660cc85190235 0x1e7c06181950249 0x1a5c34c8793031a 0x49603980750a32)))) (q (q (q (w 0x1dc03982b9009d 0xd940c78192809f 0x13c3cf82db067a 0x1a9c03886250f46) (w 0x15940cc879b0d3e 0x13e0cc879b024a 0x155c2cf81710df9 0x1edc065807700f2)) (q (w 0x2334527404f809e 0x1eec039c0cb099e 0x99c022404f809e 0x1de27280ca808b) (w 0x32c17a81770f4d 0x1eec027879700ea 0x1eaa092c79300e6 0x1e7c0b787a7132a))) (q (q (w 0x11b403b8131099e 0x13c3cb807500f2 0x32c09280730f76 0x1e0c2368022809f) (w 0xc2ca4023800a 0x1d645286b480e7 0x11b42668af30bd9 0x7c1d287dd091e)) (q (w 0xc5410489bd04be 0x2d5c58d82970fae 0xac17284a30162 0x1dc01587da80ef) (w 0x5aa03bc02b0faa 0x41c2e180798162 0xac03b87db0197 0x1dc25187da80ef))))) (q (q (q (q (w 0x128c03c40778056 0x1e63fc81070b86 0x1da092c0770582 0x1d41484131911e) (w 0x39c00f80bb0ff6 0x1dc160832f062a 0x133454f888c80eb 0x31c24787fb02c6)) (q (w 0x2c41d2801f00ea 0xc544de832f0262 0x1fe200fc0770582 0x49400f80759636) (w 0x1fe200fc0770582 0x1dc160801f0946 0xc5403c8074803f 0x1fea03ac01f1156))) (q (q (w 0x133c3fc8a7708ea 0x2c6a03ac075099a 0x133445540778196 0xc544de83a5091e) (w 0x1de25180b100ee 0x164a03cc3250275 0x2b0c18e849b0ea6 0x1c4c45386d71452)) (q (w 0x1c6c368871111e6 0x29d2065ca75016a 0x88401440e7800a 0xa457883728053) (w 0xc9413483430616 0x207406580e7100a 0x1c6c36880050dae 0x29451d40cb8b9a)))) (q (q (q (w 0xdd40b6824f0016 0x227c1a180790dce 0x183400282e5064a 0x180c27184fa80f3) (w 0x5b412480070b0a 0x1b5c1bb837502c6 0xc54306871b0da2 0x13ea073c005016a)) (q (w 0x1c6c368850f14ea 0x57a092c0230b9a 0x1abc09280410242 0x29c402c819b00b6) (w 0x23cc4258a290786 0x173438d86d10e22 0x8c02784290b1e 0xd2c1a68007100a))) (q (q (w 0x1e405a80e7066a 0x36436b85cd0196 0x1dc002802b05ca 0x203200fc01f00ea) (w 0x5640784041920e 0x18e192806280eb 0x219203bc04f1079 0x13c49840b5809e)) (q (w 0x39e02786348197 0x16a090c04f0c35 0x214a02dc04f0046 0x8c30c41258046) (w 0x601180008263 0x1ee011804f00f5 0x255209dc04f0ab9 0x13c0ec4159809e)))))) (q (q (q (q (q (w 0x58e027832282bf 0x11f20b5c04f0c5d 0x13c14f416f8046 0x13c01183fe82ef) (w 0x8c0278082831b 0x8c02780428107 0x39602780e48087 0x14e011804f00a5)) (q (w 0x48e011804f0245 0x3fa0a4c04f0291 0x42011c023009e 0x74c1da87bf0186) (w 0x32a008c117076a 0x2f43e0404f824a 0x8dc40040ff8fd2 0x2092092ca730fc6))) (q (q (w 0x17a20c9c4e5000a 0xaf43fe41998006 0x2bba0cdc8290fde 0x1afc35a419f85d2) (w 0x1b4034804a8347 0x6ae1348b08834f 0x1b820d6c06b01d9 0x153449541af8a96)) (q (w 0x6c64108823003a 0x23e30e8349011d 0x199410f815d03a9 0x6ce1a985ff0896) (w 0x5a4369803d0bf9 0x2afc4b6893a807b 0x204410b88230aae 0x6d640c860b0136)))) (q (q (q (w 0xa040b3850501c9 0x39615d82570ef2 0x2840b3c1470919 0xd7c4ee839701ca) (w 0x1bec33686470d3a 0x208c22c81490daa 0x6943ab87fb042e 0x26c40881b5099a)) (q (w 0x19ba072c7ed0c16 0x39451f88230692 0x396305809b1022 0x5a20a4c93b1045) (w 0xd241a187fb031a 0x26a42fe84e30eae 0x208c2ab81490ae2 0x26c40880e50c26))) (q (q (w 0x182c102409b8c16 0x26e40c809b0f96 0x17408b80bd0ff5 0x204404d87dd01b2) (w 0x2f6085811b0a32 0x6cc2b889990ff5 0x21e40b4803d0102 0x1b5436f82130cea)) (q (w 0xb140c0860911a6 0x26c3ee80f70f96 0xf4201ec0bd0fda 0x5a42ff8071066a) (w 0x2084066819d0afe 0x163c07b87cb007a 0xf605e87ed0c12 0x133418785c30f41))))) (q (q (q (q (w 0xc5404e84a114fa 0x19ec0cc81cf0686 0x1cac439802d115a 0x1b6c30588110dda) (w 0x9d456481af0daa 0x208c2ab809b0fba 0xb601e801d1042 0x227c2d480750101)) (q (w 0x1aa41b540758c16 0x32c28383b30a56 0x135c36c89f50dde 0x1bfc37e831d0636) (w 0x6c4019861113fa 0x29f450487cb08b2 0x26c3ee85c70eae 0xf400e88230aae))) (q (q (w 0x5a45b3860b1042 0x206401687ed00ea 0xb62df811a803b 0x1e14047807b0ff5) (w 0x1f2c01687ed058a 0x208c04d87dd14fa 0x74006860b007a 0x1724412401d9032)) (q (w 0x1e94053402d803a 0xe416e83eb0742 0xf6067815a8073 0x2a3c2cc80430871) (w 0x10e2b98a510a5a 0x19a2000c0010d35 0x296204dc23d01ce 0x25c388409d8a02)))) (q (q (q (w 0x29e1728240812f 0x72012c34d0049 0x33e27280bd800a 0x1ad2072c12f0129) (w 0x182c07a40f780e2 0x23c00640f58692 0x146428f860b01ea 0x22d42258626811f)) (q (w 0x182c16d802701ba 0x10cc4fe40dd8102 0x50c3e940f58856 0x4c4355406180c2) (w 0xe401080068217 0x3541f980428043 0x1243fc403994a2 0x35600281148087))) (q (q (w 0x31c3fb8a8502ad 0xbc410b81290ffe 0x35606a87f90086 0x2f606a84cf0179) (w 0x10c3e1809f0ffd 0x2f43ea80050ff6 0x4543a18974813f 0xfc3fb819d018e)) (q (w 0x60406087ff1316 0x2f43ea8b670fca 0x35600287fb0ff2 0xecc1fb808d0215) (w 0x261425884b30796 0x231c35f86a30a52 0x1ad435c8191007e 0x474019809f140e))))))))) (q (q (q (q (q (q (q (q (w 0x4543fb83b5002e 0x133c06a84a1018e 0x1f543fc80050ff6 0x1d1c02187c3017a) (w 0xfe15080f0802f 0x57a021c0e50615 0x231c57e816b130a 0x27c482815e813f)) (q (w 0x1c4c38c89df146e 0xc843ab827b0b96 0x25c400e8825063e 0x206204fc01d104a) (w 0x2f60bc8315014e 0x21240a08a2b0245 0x53444f82990fba 0x4143fd82c304d2))) (q (q (w 0x31e3e5801d104a 0x97c02d833906d1 0xb0c06388070276 0x1f2c33d81050ff6) (w 0x28dc42580e1017a 0x5e445389df10c2 0x2c2c38987190e22 0x1d5c04f87ed0b92)) (q (w 0x16e00e8825062a 0x201c03887130059 0x1e9404e8a78813f 0x22d449c8007028e) (w 0x15ac1cb882100fa 0x172438c86a313ba 0xcf400e88251022 0x24e44e2407d84da)))) (q (q (q (w 0x9b419e860d116a 0x1c4403807d1046 0x20943fd85c90e26 0x5b401e407d803a) (w 0x128c28e8020807b 0x1c4c0c1815e8043 0x155c2e489271616 0x128c01e80211046)) (q (w 0x1fb4412807d0786 0x1f2c40c801d0ff6 0xb1c15e82c90fba 0xadc00e88250fda) (w 0x23ac0bc8b0a8043 0x8415b801d104a 0xb440bc8508807b 0x231c45385eb062a))) (q (q (w 0x1fec2e485570e26 0x8401587cb0586 0x208a03ec01d104a 0xb0c3fd807d02c2) (w 0x74412802b0f96 0x584010407d8042 0x17ac2b18120813b 0x201c18a8683158a)) (q (w 0x3645ab8aeb059a 0xa740d282750eae 0xadc1338985114e 0x20942e48713118e) (w 0x8403e8811003a 0x86411d409d813a 0x11642ab89ef120a 0x2b0c20480e70cd2))))) (q (q (q (q (w 0xf4403804d158a 0x1c4c38c88a713be 0x99c04e88230b92 0x69400e88250eae) (w 0xf603e88110042 0x241426b821902d5 0x155c4df8ac313de 0x2b1438c89df08b2)) (q (w 0x2762e48713114e 0x170c0bc8a8d0919 0x133418a8b53014e 0x2f605885e90bd6) (w 0x15fc0a984510b69 0x201c12f85e70c1a 0x2e2063c54916ae 0x12341fd8093026e))) (q (q (w 0x170c08380ef10da 0xc545a9819f0b82 0x152400180c70bda 0x2744118251017a) (w 0x1c4c46388a70d0e 0x2d5c05888070b92 0xf43fd82c30f96 0x20943ab807d1022)) (q (w 0x69400e8021056e 0x2c45a2403d9032 0x2064049c7cb00fb 0x1f7416582c10ff6) (w 0x8400e8825007a 0x62c20085448043 0x140406f80bb0566 0x63c38d88211186)))) (q (q (q (w 0xcc510811f01a2 0x7441282cf0042 0x1bc0a88186807b 0xb3c133818b06e6) (w 0x1bc1dd8a3280df 0x34410188210a02 0x209406c80210312 0xe840a38179003a)) (q (w 0x59a037c28f005e 0x26f42f683a5099a 0x229c0378165062a 0x209401085cd0e26) (w 0x2864411406f803a 0x1524001855707f6 0x17ac2f684cd005e 0x2ce42fc8315074a))) (q (q (w 0xb3c133806f0526 0x842e68713114e 0x226a037c01d104a 0x2ce405085d10176) (w 0x27600e8825059e 0x1c6c46180e30031 0x155c04d40198b9a 0x231c3ab850903e6)) (q (w 0x209401085cd0e26 0x102410a8179003a 0x173438c86590372 0x2740bc88810032) (w 0x1f7403788110066 0x6600e88250042 0x82c050803d005d 0x26f402b816511f6)))))) (q (q (q (q (q (w 0x204404e81790032 0x99c53487dd00de 0xc4a00cc093059e 0xce13680ab01ca) (w 0x23bc28b857b0169 0x1c4443088f31562 0x17aa01ec3b50e32 0x16e2ab850700b6)) (q (w 0xc6c38a406f9046 0x154c4d940938aaa 0x7d438a409b89ae 0x24c041409d8aaa) (w 0x97c0b78059158a 0x5cc56280930196 0x1fec12f80d70546 0x29c0b181051456))) (q (q (w 0x1b5c26c831502f2 0x253c4bc809d0136 0x212c47980210332 0x1c4c38888c7114e) (w 0x14a413a87570b92 0x270202cc01d104a 0x8400e88250dae 0xbc2f988328107)) (q (w 0x3340418019148e 0x99c14e80591042 0x660168713118e 0x138c330842902ed) (w 0x17f412f833500ca 0x15fc30688070bfe 0x1644108757033a 0x1734388884b0ff6)))) (q (q (q (w 0x7441280210032 0x1c4c45388c700de 0x7441280210b9a 0x229c463805a8033) (w 0x209401085cd0e26 0x14a401f402d803a 0x1fec0668a3d004e 0x20d2013c8230c1a)) (q (w 0x95c00e88250042 0x643f6802d004e 0xb40ce8822807f 0x249c551815e80b3) (w 0x229c46380b712f2 0x209401085cd0e26 0x288a02dc821003a 0x164410805b007a))) (q (q (w 0x173400c87ed0eae 0x9c00e88250042 0x1dc4a8403d805a 0x11bc27484eb0926) (w 0x9c01f803d08e2 0x1d5c2e687111096 0x8441280190fda 0x1fb404f802d003a)) (q (w 0x3cc2d440198032 0x1a84389401d8686 0xfbc02740218b9a 0x5a4406402787e6) (w 0x121c0c2848c805b 0x3e212800e807b 0x1704076838b16e9 0x3b44cf80c4807f))))) (q (q (q (q (w 0x22c0ae800c809f 0x27942ed400d81ba 0x49c2bf803b0bbe 0xe8409b800d0077) (w 0x20402788d50912 0x11fc09f400d8686 0x49c2c483bf00d6 0x1514180800d0942)) (q (w 0x2040278a470a02 0x18a4246400d8686 0x13c006838b0a7a 0xefa006c3430102) (w 0x6b446a84490942 0xd0c040804f148e 0xe84241803a80b3 0xc3c04c853d00b2))) (q (q (w 0x3409c80af0266 0x204027850101ba 0x124441400d8686 0x13c0068a4704d2) (w 0xefa01dc3430102 0x137c1fd81ad0892 0x14523808108fe 0xfc02b40598942)) (q (w 0x164246403f8746 0x3401d803f0916 0xd0c040804f148e 0x121c09c8184801b) (w 0xe8c17e403b891a 0x14cc18780370076 0x13c5238269001a 0x15ba006c0810686)))) (q (q (q (w 0x34028810901d2 0x175c1b940378102 0xfe07880b28077 0x129449e803b06f1) (w 0x291c00683030686 0x53c01f800a8077 0x1224441814b03da 0xdc02b82070076)) (q (w 0x9a404083430746 0xde0068a470606 0x1234243812d0309 0x291c134800d006e) (w 0x109400284de806f 0xc241a180370c52 0xf201bc00d148e 0xfec002826909be))) (q (q (w 0x140401b85450716 0xee0068a470612 0xe2c01d86290ef5 0x140418480370a8a) (w 0xde0068343148e 0x3401b810f024d 0x292006c1470102 0x18c048812d0016)) (q (w 0x282c5c688fb01b6 0xc40e08269064a 0x67440e4037801a 0x1f6c01b87eb00f6) (w 0x37400b82f70062 0x182c00e400d801a 0x16ec02f400d801a 0x1f4c4c58a7d01fe))))))) (q (q (q (q (q (q (w 0x85c30780750fd6 0x7600680dd002e 0x45a01bc2170019 0x192458386c1000a) (w 0xae4067803704ae 0x37400b8195003a 0x343078a7d1316 0x4600280108077)) (q (w 0x262c53e803b0f8e 0xdc06e801704ae 0xee006860f003a 0x19e440786970c2d) (w 0x28a400c86c101f6 0x95c0ca803b0382 0x37400b82b9001a 0x443ec403b803a))) (q (q (w 0xec3ed898b14fa 0xdc06e801704ae 0x36006860f003a 0x281a008c0050031) (w 0x205200ec3b508da 0xbc409480378012 0xa4435a88a7042e 0x4a43e380c30022)) (q (w 0x1a044e6403b85e2 0x1400c82910d7a 0x1f643e380c3057e 0xec006816904be) (w 0x2bcc14a403b802e 0x645b3846d099e 0x340b4825f000a 0xec250898b002e)))) (q (q (q (w 0x28dc029403b8092 0x3d41c282650522 0x1cf437286b50e56 0x231400480671352) (w 0x182c1a4846d099e 0x5a42ab80050032 0x20543a780cf001a 0x85c02487c7007b)) (q (w 0x17401e403f8076 0x12401f803b0f8e 0xf425080d2807b 0x252c3e4403b8076) (w 0x704514800d02d2 0x1fac07b897c807b 0x340b480cf0f92 0x290201fc0bf0236))) (q (q (w 0xfe305803f05e6 0x23da00ac00d0029 0x12614e8061094e 0x5201ec0cf0079) (w 0x146428f860b0092 0xf200ac03b007e 0x147c28c801511f2 0x56305803b007e)) (q (w 0x5c16d808f1141 0x5601d880f002a 0x2e244d48349002d 0xed4006816913aa) (w 0x36067860b002a 0x34002846d0031 0x40c0808026801b 0x343b1880d1052))))) (q (q (q (q (w 0x5e2c38006802b 0xeac0f380510129 0x1c4c4538072804f 0xad201ec5cb0077) (w 0x32413683530342 0xeac0138042807f 0x9b40028353007e 0x8b40d38a98804f)) (q (w 0x1403683530066 0x4bc0054033804e 0x8a4185831300fe 0x9c0348033056a) (w 0x9e1a9826d000a 0x11b40c98a6d0961 0xce00680050032 0x34400801b1019))) (q (q (w 0xfe17c86c08037 0x1afc25988a7111a 0x1400c85c90e26 0x13940028019099e) (w 0x6423680050032 0x15840ac4043800a 0x23144f98257111a 0x1c4c460825d114e)) (q (w 0x1fd423684e50b92 0x1400c80430e96 0x10e0ce857f147a 0xfb409e81a713d9) (w 0x1042de86bb0066 0x11b42bf8a3d0c1a 0x3402180050032 0x150c09580068093)))) (q (q (q (w 0xfb422f85e5027a 0x1aec4928033102e 0x1b042de8a890d6a 0x18340ce80410092) (w 0x11b40c9857f147a 0x3402180050032 0x29b4020873c8093 0x1242a480a3001a)) (q (w 0x640218a3d08da 0x2312002c57f000a 0x1f42024c7130112 0x343f9404f801a) (w 0x14e006881e80a3 0x20aa02bc00d102d 0x344004059801a 0x176006882880b7))) (q (q (w 0x1f8a02fc00d0ec5 0x342984061801a 0x106006804080c7 0x492032c00d0325) (w 0x340cd4067801a 0x1a60868060801b 0x14a035c60d1211 0x4c011406d810e)) (q (w 0x8e23a80188027 0x62037c3fd0031 0x132400c40738226 0x2e257800a8033) (w 0x1c4a009c0130b3d 0x1442e4801102e2 0x1fc4002803a80eb 0x1442e4801100ea)))))) (q (q (q (q (q (w 0x2e00580a48077 0x95c016802700b5 0x19400e805680eb 0x1de15d804e803b) (w 0x1a613a82c700d1 0x1ee26789bf0109 0x21402d8557110d 0xc14074854280ff)) (q (w 0x8c037801900e6 0x1fe426785491306 0x17b42f587f5099a 0x1c4c00688a700e2) (w 0x16c3f285c9032e 0xc5402d807f062a 0x1fd418c81968033 0x183400683750686))) (q (q (w 0x19c15b8251000a 0x1ec00c805b0fca 0x5a006c01100b6 0x18341288a4910b2) (w 0x3415e803a802f 0x8e236873c8033 0x44037c46d0e09 0x95c02c80090e46)) (q (w 0x64008800d00a2 0x16403280a880e7 0x1dc028405780ae 0x8a03bc00d01f2) (w 0x95c2a48011099e 0x1ee00c800d00a2 0x9400b851d0039 0x1ec03b82510c1a)))) (q (q (q (w 0x3400c805104ae 0x36008806700e6 0x5e523802f0531 0x201200cc55912c1) (w 0x25bc3ed8a310062 0x1d2017c81b0a9e 0x14017406784b2 0x65c3e6402f8fd6)) (q (w 0xc40aa880480e7 0x14c01787eb00d2 0x44267806c805f 0x256a017c02f0063) (w 0x1401e406d8306 0x2242ca403d8022 0x172c38988a70042 0x1c4c46388d70022))) (q (q (w 0x13dc52c40218b96 0x133c033802280eb 0x1403180510022 0xe6400940678042) (w 0x2009c4590032 0x10e41c08637011a 0x4c019846d11c6 0x1a4c267805f0a52)) (q (w 0x26842838a370e46 0x1cac4ef855701c2 0x1b6445c817d1322 0x600880090e52) (w 0x402e8b270071 0x28dc45c850702fa 0x1bcc4ef86d900be 0x1b439186930e56))))) (q (q (q (q (w 0x155c00880090e52 0x84028806700b2 0x9416a804a8003 0x4e128860d00d6) (w 0xc54586803500e6 0xb240348251028a 0x14013803b056e 0x400683490c1a)) (q (w 0xd40098bb88033 0x5141bd8b0d026a 0x1b644d0806104a2 0x133c18c85f10e52) (w 0xd2400c8063005a 0xec00882b70c1a 0x40068005004e 0x229c03881188033))) (q (q (w 0x9600c85c90e26 0xbc280814700e9 0x1e9409380070c0e 0x9b411882d91272) (w 0xec1a48025004e 0x1e17780190022 0x1e003800d0041 0x1c01d80690041)) (q (w 0x157c2c98290800f 0x27cc46288f30da2 0x1c4c388871b1182 0x1cfc26785c909ca) (w 0x6401082c90f9e 0x1e01d8011000e 0x1ba006c3270c71 0x24060872304ee)))) (q (q (q (w 0x64000805900a2 0x3a000c0070022 0x4c026814701d6 0x99c3068161116e) (w 0x1e000889b0692 0xb3c02281110341 0x2007c0010c1a 0x25c01b40138056)) (q (w 0x200cc713114e 0xfc471402180fa 0x1afc267888d08da 0x1c4c45380110232) (w 0x1652012c03d0b96 0xb2c3f0402790a2 0x6a4008402d8f9e 0xbe000889b0176))) (q (q (w 0x9e00180270021 0x1b744b84035800a 0x172201bc001110e 0x4401580198032) (w 0x972015c001006a 0xadc236803704aa 0x1542ab80250022 0xbc01280350056)) (q (w 0x66402180188057 0x133c2e48713114e 0xac010801f0022 0xd401840198002) (w 0x26fc01640198032 0x6400884cf006a 0x2da200cc0250056 0xc9444f83430c1a)))))))) (q (q (q (q (w 0x2a00fc00104a2 0xa6c1b980ad02da 0xd0c0d588fb0052 0xb941928011113e) (w 0xb8c000400b8002 0xa61928000804b 0x2015c2690001 0x227c000402d9136)) (q (w 0xe603c8000805f 0x1722000c0170001 0x143af85610092 0xe2ab80030022) (w 0xc00c802b006d 0x6240004003804a 0xac0148343001a 0xd401880030032))) (q (q (w 0x4c00e4001804e 0x7c00380410036 0x4032801108da 0xc010800e8007) (w 0x238c00a8032800f 0x259c361817f02f6 0x11b403180410c6e 0x360008011099e)) (q (w 0x3f44be81a311c5 0x3401c802f009e 0xc030800700b6 0x133c032846d000a) (w 0x402980010022 0xc00080588007 0x1adc023802c800b 0x1400880090e52)))) (q (w 0x260ba8004800f 0x16c0088013009e 0x1c00880570002 0xc00280010aae) (w 0x13c0058040801b 0x4426780090046 0x4001855700b6 0x3800d000a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2461108 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1093 70),Z1890,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1293 u58 58),Z2156,Z3579⟩,⟨Z590,Z1459,(R u121 Z2531 121),Z3829⟩,⟨(R u50 Z860 50),(R u1 Z1647 1),Z2835,(R Z3958 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4135,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z3335⟩,⟨Z421,(R Z1345 u59 59),Z2263,Z3654⟩,⟨(R u6 Z647 6),(R u62 Z1500 62),(R (R Z2694 u114 114) u115 115),Z3868⟩,⟨(R (R Z947 u81 81) u115 115),Z1721,Z2886,Z3986⟩⟩,⟨⟨(R u6 Z262 6),(R u96 Z1191 96),(R u71 Z1994 71),Z3412⟩,⟨(R u43 Z481 43),Z1384,Z2317,Z3735⟩,⟨Z686,(R u96 Z1563 96),(R Z2748 u125 125),Z3904⟩,⟨Z990,(R (R Z1798 u107 107) u115 115),(R u121 Z2943 121),Z4016⟩⟩,⟨⟨(R u71 Z303 71),(R u57 Z1231 57),Z2049,Z3524⟩,⟨(R Z552 u44 44),Z1411,(R (R Z2381 u112 112) u126 126),Z3784⟩,⟨Z735,(R u96 Z1620 96),(R u62 (R u50 Z2770 50) 62),Z3932⟩,⟨Z1039,Z1846,(R (R Z3102 u122 122) u123 123),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4085,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1100 70),Z1905,(R u127 Z3295 127)⟩,⟨(R u1 Z382 1),Z1301,(R Z2166 u122 122),Z3593⟩,⟨Z609,Z1471,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3837⟩,⟨(R (R Z894 u81 81) u114 114),(R u65 Z1670 65),(R u127 Z2846 127),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4159,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),Z1958,Z3351⟩,⟨Z454,Z1349,(R (R Z2270 u107 107) u112 112),Z3661⟩,⟨(R u6 Z653 6),(R u96 Z1510 96),Z2700,Z3876⟩,⟨Z953,(R Z1743 u114 114),Z2898,Z3992⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1198 96),(R u71 Z2003 71),Z3437⟩,⟨Z495,Z1391,(R Z2327 u125 125),Z3758⟩,⟨(R u7 Z700 7),(R u127 (R u96 Z1567 96) 127),Z2753,Z3910⟩,⟨Z1001,(R (R Z1820 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4021 u42 42)⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1249 121),(R Z2063 u112 112),Z3550⟩,⟨Z557,Z1415,(R u48 (R u43 Z2387 43) 48),Z3791⟩,⟨(R Z760 u32 32),(R u96 Z1626 96),(R (R Z2800 u114 114) u126 126),Z3941⟩,⟨Z1057,Z1850,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4104,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u6 Z1924 6),Z3317⟩,⟨(R u65 Z399 65),Z1316,(R u43 Z2181 43),Z3613⟩,⟨Z619,(R Z1479 u125 125),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3858⟩,⟨(R u51 Z902 51),(R u65 Z1682 65),Z2862,Z3974⟩⟩,⟨⟨Z141,(R u71 Z1155 71),(R u7 Z1968 7),Z3375⟩,⟨Z463,(R Z1372 u123 123),(R Z2297 u61 61),Z3696⟩,⟨(R u70 Z668 70),(R u96 Z1519 96),Z2727,Z3881⟩,⟨(R Z973 u52 52),(R u43 Z1748 43),Z2907,Z3998⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1207 96),(R u48 Z2016 48),Z3472⟩,⟨(R Z522 u107 107),Z1403,(R u48 Z2333 48),Z3762⟩,⟨(R u71 Z717 71),Z1572,(R u50 Z2760 50),Z3916⟩,⟨Z1013,Z1828,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4029⟩⟩,⟨⟨Z315,(R u121 Z1261 121),(R u57 (R u43 Z2080 43) 57),Z3566⟩,⟨Z569,(R u96 Z1419 96),(R u127 Z2424 127),Z3805⟩,⟨(R Z787 u112 112),(R u96 Z1633 96),Z2806,Z3947⟩,⟨(R u6 Z1071 6),Z1866,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4114 u42 42),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z3321⟩,⟨(R u65 Z409 65),(R Z1320 u122 122),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3635⟩,⟨(R Z628 u69 69),(R u62 Z1488 62),Z2690,Z3862⟩,⟨(R u51 Z913 51),(R u50 Z1696 50),(R (R Z2881 u52 52) u64 64),Z3982⟩⟩,⟨⟨Z187,Z1170,(R u7 Z1978 7),Z3382⟩,⟨Z473,Z1377,Z2304,Z3721⟩,⟨(R u70 Z676 70),Z1546,Z2738,Z3900⟩,⟨(R Z977 u52 52),(R u51 (R u43 Z1763 43) 51),Z2911,Z4008⟩⟩,⟨⟨(R u7 Z296 7),(R u57 Z1223 57),(R u48 Z2028 48),Z3512⟩,⟨Z527,(R u96 Z1407 96),(R u62 (R u48 Z2345 48) 62),Z3778⟩,⟨(R u71 Z727 71),(R u127 Z1578 127),(R u50 Z2765 50),Z3922⟩,⟨(R Z1027 u5 5),Z1840,Z3098,Z4036⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1274,(R u121 Z2100 121),Z3574⟩,⟨Z578,Z1434,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3823⟩,⟨Z845,(R u96 Z1637 96),(R u51 Z2813 51),Z3952⟩,⟨(R u6 Z1077 6),Z1883,(R u127 Z3247 127),(R Z4066 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1095 70),Z1892,(R u127 (R Z3261 u125 125) 127)⟩,⟨Z368,(R Z1294 u58 58),Z2158,Z3585⟩,⟨Z599,Z1460,(R (R (R Z2537 u81 81) u114 114) u115 115),Z3830⟩,⟨(R u50 Z863 50),(R u1 Z1649 1),Z2836,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4136,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z3337⟩,⟨(R Z446 u42 42),(R Z1346 u59 59),Z2264,Z3656⟩,⟨(R u6 Z648 6),(R Z1502 u32 32),(R (R Z2695 u114 114) u115 115),Z3873⟩,⟨(R (R Z950 u81 81) u115 115),Z1724,Z2890,Z3987⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1193,(R u71 Z1999 71),Z3422⟩,⟨(R u43 Z484 43),Z1385,(R Z2323 u125 125),Z3737⟩,⟨(R u7 Z691 7),(R u127 (R u96 Z1564 96) 127),(R Z2750 u125 125),Z3906⟩,⟨Z998,Z1799,(R u121 Z2944 121),Z4017⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z1232 57),(R Z2059 u112 112),Z3545⟩,⟨(R Z553 u44 44),(R u96 Z1412 96),Z2382,Z3786⟩,⟨Z739,(R u96 Z1621 96),(R u62 (R u50 Z2771 50) 62),Z3933⟩,⟨Z1045,Z1847,(R Z3103 u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R u6 Z1912 6),(R u127 (R u96 Z3297 96) 127)⟩,⟨(R u1 Z383 1),Z1303,(R Z2167 u122 122),Z3596⟩,⟨Z613,(R Z1476 u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3839⟩,⟨(R (R Z895 u81 81) u114 114),(R u65 Z1673 65),(R u127 Z2847 127),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4162,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z3352⟩,⟨Z457,Z1365,(R (R Z2271 u107 107) u112 112),Z3665⟩,⟨(R u70 Z661 70),Z1512,(R (R Z2721 u49 49) u61 61),Z3877⟩,⟨Z954,(R Z1744 u114 114),Z2902,(R Z3993 u42 42)⟩⟩,⟨⟨(R u70 Z274 70),(R u96 Z1200 96),(R u71 Z2004 71),Z3441⟩,⟨Z501,Z1395,(R Z2328 u125 125),Z3759⟩,⟨(R u7 Z703 7),(R u127 (R u96 Z1569 96) 127),(R u50 Z2754 50),Z3911⟩,⟨Z1002,(R (R Z1823 u44 44) u52 52),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4023⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1252 121),Z2064,Z3551⟩,⟨Z560,Z1416,(R u48 (R u43 Z2389 43) 48),Z3792⟩,⟨(R u96 Z768 96),(R u96 Z1628 96),(R (R Z2801 u114 114) u126 126),Z3942⟩,⟨(R u6 Z1060 6),Z1851,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z4052 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4108,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1113 7),(R u6 Z1925 6),Z3318⟩,⟨(R u65 Z402 65),(R Z1317 u122 122),(R u43 Z2183 43),Z3620⟩,⟨Z622,(R Z1480 u125 125),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3859⟩,⟨(R u51 Z905 51),(R u65 Z1685 65),Z2863,Z3979⟩⟩,⟨⟨Z161,(R u71 Z1156 71),(R u7 Z1974 7),Z3376⟩,⟨Z466,(R Z1373 u123 123),(R Z2299 u61 61),Z3716⟩,⟨(R u70 Z670 70),(R Z1532 u126 126),Z2730,Z3896⟩,⟨(R Z974 u52 52),(R u43 Z1751 43),Z2908,Z4005⟩⟩,⟨⟨(R u70 Z278 70),Z1212,(R u48 Z2019 48),Z3486⟩,⟨(R Z524 u107 107),Z1404,(R u62 Z2337 62),Z3763⟩,⟨(R u71 Z721 71),(R u127 Z1573 127),(R u62 Z2761 62),(R Z3917 u42 42)⟩,⟨Z1019,Z1831,Z3095,Z4032⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1263 u81 81),(R u57 Z2083 57),Z3568⟩,⟨Z574,(R u96 Z1420 96),(R (R Z2430 u107 107) u112 112),Z3806⟩,⟨(R u1 Z795 1),(R u96 Z1634 96),(R u51 Z2807 51),Z3948⟩,⟨(R u6 Z1073 6),Z1869,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4118 u42 42),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z3327⟩,⟨(R u65 Z411 65),(R Z1321 u122 122),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3641⟩,⟨Z633,(R u62 Z1490 62),Z2691,Z3863⟩,⟨(R u51 Z916 51),(R u50 Z1705 50),(R Z2882 u52 52),Z3983⟩⟩,⟨⟨Z188,(R Z1184 u32 32),(R u71 Z1988 71),Z3384⟩,⟨Z474,Z1378,Z2306,Z3722⟩,⟨(R u70 Z677 70),(R (R Z1558 u32 32) u63 63),Z2739,Z3901⟩,⟨Z979,Z1773,(R u57 Z2928 57),Z4009⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1225 57),Z2034,Z3515⟩,⟨Z532,(R u96 Z1408 96),Z2360,Z3780⟩,⟨(R u71 Z729 71),(R u96 Z1614 96),(R u50 Z2766 50),Z3929⟩,⟨(R Z1028 u5 5),Z1841,(R (R Z3099 u122 122) u123 123),(R Z4037 u42 42)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1280,(R u121 Z2107 121),Z3575⟩,⟨Z579,(R Z1450 u61 61),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3826⟩,⟨(R u50 Z849 50),(R u96 Z1638 96),(R u51 Z2818 51),Z3955⟩,⟨(R u70 Z1086 70),Z1884,(R u127 Z3257 127),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1097 70),Z1895,(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u1 Z377 1),(R Z1295 u58 58),Z2161,Z3589⟩,⟨(R Z601 u5 5),Z1462,(R u50 Z2560 50),Z3833⟩,⟨Z866,(R u1 Z1653 1),(R u127 Z2840 127),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4137,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z3339⟩,⟨Z450,(R Z1347 u59 59),Z2265,Z3658⟩,⟨(R u6 Z650 6),(R u96 Z1508 96),(R (R Z2696 u114 114) u115 115),Z3874⟩,⟨Z951,Z1730,Z2892,Z3988⟩⟩,⟨⟨(R u70 Z271 70),(R u96 Z1194 96),(R u71 Z2000 71),Z3424⟩,⟨(R u43 Z490 43),Z1389,(R Z2325 u125 125),Z3739⟩,⟨(R u7 Z694 7),(R u96 Z1565 96),(R Z2751 u125 125),Z3908⟩,⟨Z999,Z1800,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4018⟩⟩,⟨⟨(R u71 Z309 71),(R u57 Z1234 57),(R Z2061 u112 112),Z3546⟩,⟨Z554,(R u96 Z1413 96),(R u48 (R u43 Z2383 43) 48),Z3787⟩,⟨(R u48 Z746 48),(R u96 Z1622 96),Z2782,Z3934⟩,⟨(R (R Z1051 u69 69) u81 81),Z1848,(R Z3104 u122 122),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4087,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u70 Z1103 70),(R u6 Z1918 6),(R u127 (R u96 Z3299 96) 127)⟩,⟨(R u1 Z385 1),Z1307,(R Z2168 u122 122),Z3602⟩,⟨Z616,(R Z1477 u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3840⟩,⟨(R (R Z896 u81 81) u114 114),(R u65 Z1676 65),(R Z2855 u115 115),Z3972⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1152 71),(R u7 Z1965 7),Z3372⟩,⟨Z459,(R Z1370 u123 123),(R (R Z2274 u107 107) u112 112),Z3668⟩,⟨(R u70 Z664 70),Z1513,(R (R Z2722 u49 49) u61 61),Z3878⟩,⟨Z957,(R Z1745 u114 114),Z2904,(R Z3994 u42 42)⟩⟩,⟨⟨(R u70 Z275 70),Z1202,Z2005,Z3446⟩,⟨Z503,(R Z1396 u32 32),Z2329,Z3760⟩,⟨(R u7 Z706 7),(R u127 (R u96 Z1570 96) 127),(R u62 Z2755 62),Z3912⟩,⟨Z1003,(R (R Z1824 u44 44) u52 52),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4027⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1255 121),(R u57 (R u43 Z2076 43) 57),Z3563⟩,⟨Z564,Z1417,(R u43 Z2393 43),Z3801⟩,⟨(R u96 Z771 96),(R u96 Z1629 96),(R (R Z2804 u114 114) u126 126),Z3944⟩,⟨(R u6 Z1063 6),Z1852,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4109,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u70 Z1935 70),Z3319⟩,⟨(R u65 Z405 65),(R Z1318 u122 122),(R u43 Z2185 43),Z3632⟩,⟨Z625,Z1481,(R (R u51 (R Z2617 u49 49) 51) u52 52),Z3860⟩,⟨(R u51 Z907 51),Z1687,Z2869,Z3980⟩⟩,⟨⟨Z162,Z1158,(R u7 Z1976 7),Z3378⟩,⟨Z468,(R Z1374 u123 123),(R Z2300 u61 61),Z3718⟩,⟨(R u70 Z673 70),Z1534,Z2732,Z3897⟩,⟨(R Z975 u52 52),(R u51 (R u43 Z1754 43) 51),Z2909,Z4006⟩⟩,⟨⟨(R u70 Z279 70),Z1216,(R u48 Z2022 48),Z3491⟩,⟨(R Z525 u107 107),Z1405,(R u62 Z2339 62),Z3775⟩,⟨(R u71 Z723 71),(R u127 Z1575 127),(R u62 Z2762 62),(R Z3918 u42 42)⟩,⟨Z1022,Z1837,Z3096,Z4033⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1269,(R u121 Z2096 121),Z3570⟩,⟨Z576,Z1421,(R u48 Z2439 48),Z3820⟩,⟨(R u1 Z798 1),(R u96 Z1635 96),Z2809,Z3950⟩,⟨(R u6 Z1074 6),(R Z1874 u5 5),(R u127 Z3245 127),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4119 u42 42),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z3331⟩,⟨(R u65 Z412 65),Z1322,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3652⟩,⟨(R u6 Z635 6),(R u62 Z1491 62),Z2692,Z3864⟩,⟨Z919,(R Z1715 u42 42),(R (R Z2884 u52 52) u64 64),Z3984⟩⟩,⟨⟨Z189,(R Z1187 u32 32),(R u71 Z1991 71),Z3385⟩,⟨(R u43 Z478 43),Z1379,Z2311,Z3724⟩,⟨(R u70 Z679 70),(R u96 Z1561 96),Z2742,Z3902⟩,⟨Z981,(R (R Z1796 u107 107) u115 115),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4010⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z1226 57),Z2040,Z3517⟩,⟨(R Z550 u44 44),Z1409,Z2362,Z3782⟩,⟨(R u71 Z730 71),(R u96 Z1615 96),(R u62 Z2767 62),Z3930⟩,⟨Z1032,Z1842,(R (R Z3100 u122 122) u123 123),Z4039⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1291 u58 58),(R u121 Z2109 121),Z3577⟩,⟨Z580,(R Z1451 u61 61),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3827⟩,⟨(R u50 Z854 50),(R u96 Z1639 96),(R Z2830 u63 63),Z3956⟩,⟨(R u70 Z1089 70),Z1886,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R Z1901 u69 69),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨(R u1 Z379 1),Z1298,(R Z2164 u122 122),Z3591⟩,⟨(R Z602 u5 5),Z1468,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3835⟩,⟨Z882,(R u1 Z1655 1),(R u127 Z2841 127),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),Z1952,Z3341⟩,⟨Z451,(R Z1348 u59 59),Z2269,Z3660⟩,⟨(R u6 Z651 6),(R u96 Z1509 96),(R (R Z2697 u114 114) u115 115),Z3875⟩,⟨Z952,(R Z1742 u114 114),Z2896,Z3991⟩⟩,⟨⟨(R u70 Z272 70),Z1196,(R u71 Z2002 71),Z3432⟩,⟨(R u43 Z493 43),Z1390,(R Z2326 u125 125),Z3756⟩,⟨(R u7 Z697 7),(R u96 Z1566 96),(R Z2752 u125 125),Z3909⟩,⟨Z1000,Z1803,Z3052,Z4020⟩⟩,⟨⟨(R u71 Z310 71),(R u121 Z1246 121),(R Z2062 u112 112),Z3547⟩,⟨Z555,(R u96 Z1414 96),(R u48 Z2386 48),Z3789⟩,⟨(R u48 Z752 48),(R u96 Z1623 96),Z2783,Z3940⟩,⟨(R (R Z1053 u69 69) u81 81),Z1849,(R u62 Z3178 62),Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4102 u42 42),Z35,Z35⟩,Z1105,(R u6 Z1923 6),(R u96 Z3308 96)⟩,⟨(R u65 Z396 65),Z1312,(R Z2169 u122 122),Z3610⟩,⟨Z618,(R Z1478 u125 125),(R u51 Z2613 51),Z3854⟩,⟨Z898,(R u65 Z1679 65),Z2859,Z3973⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1153 71),(R u7 Z1967 7),Z3373⟩,⟨Z460,(R Z1371 u123 123),Z2276,Z3689⟩,⟨(R u70 Z667 70),(R u96 Z1518 96),(R (R Z2725 u49 49) u61 61),Z3879⟩,⟨Z963,Z1746,Z2906,Z3997⟩⟩,⟨⟨(R u70 Z276 70),(R u96 Z1204 96),Z2011,Z3469⟩,⟨Z506,(R u96 Z1402 96),(R u62 (R u48 Z2332 48) 62),Z3761⟩,⟨(R u71 Z714 71),Z1571,(R u62 (R u50 Z2758 50) 62),Z3915⟩,⟨Z1004,(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4028⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z1258 121),(R u57 (R u43 Z2078 43) 57),Z3564⟩,⟨Z567,(R u96 Z1418 96),(R u127 Z2422 127),Z3803⟩,⟨(R u96 Z777 96),(R u96 Z1632 96),(R (R Z2805 u114 114) u126 126),Z3946⟩,⟨(R u6 Z1069 6),Z1860,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4110,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z3320⟩,⟨(R u65 Z408 65),(R Z1319 u122 122),(R u43 Z2188 43),Z3633⟩,⟨(R Z627 u69 69),Z1487,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3861⟩,⟨(R u51 Z911 51),Z1693,(R (R Z2880 u52 52) u64 64),Z3981⟩⟩,⟨⟨Z164,Z1163,(R u7 Z1977 7),Z3380⟩,⟨Z469,Z1375,Z2303,Z3719⟩,⟨(R u70 Z674 70),Z1545,Z2736,Z3898⟩,⟨(R Z976 u52 52),(R u51 (R u43 Z1760 43) 51),Z2910,Z4007⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1220 57),(R u48 Z2025 48),Z3498⟩,⟨(R Z526 u107 107),(R u96 Z1406 96),(R u62 (R u48 Z2343 48) 62),Z3776⟩,⟨(R u71 Z726 71),(R u127 Z1576 127),(R u62 (R u50 Z2764 50) 62),Z3921⟩,⟨(R Z1025 u5 5),Z1839,Z3097,Z4034⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1271,(R u121 Z2098 121),Z3572⟩,⟨Z577,Z1428,(R u48 Z2450 48),Z3821⟩,⟨(R Z814 u49 49),(R u96 Z1636 96),(R u51 Z2812 51),Z3951⟩,⟨(R u6 Z1076 6),(R Z1875 u5 5),(R u127 Z3246 127),Z4065⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4120 u42 42),Z88,Z88⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z3333⟩,⟨Z417,(R Z1344 u59 59),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3653⟩,⟨(R u6 Z644 6),(R u62 Z1499 62),Z2693,Z3866⟩,⟨Z929,Z1720,(R (R Z2885 u52 52) u64 64),Z3985⟩⟩,⟨⟨Z190,Z1190,(R u71 Z1993 71),Z3386⟩,⟨Z480,Z1383,Z2315,Z3733⟩,⟨Z682,(R u96 Z1562 96),(R Z2747 u125 125),Z3903⟩,⟨Z986,(R (R Z1797 u107 107) u115 115),(R u121 Z2942 121),Z4015⟩⟩,⟨⟨(R u71 Z302 71),(R u57 Z1229 57),Z2043,Z3519⟩,⟨(R Z551 u44 44),Z1410,(R (R Z2379 u112 112) u126 126),Z3783⟩,⟨(R u71 Z732 71),(R u96 Z1617 96),(R u62 Z2768 62),Z3931⟩,⟨Z1034,Z1845,(R (R Z3101 u122 122) u123 123),Z4043⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1292 u58 58),Z2154,Z3578⟩,⟨Z584,(R Z1453 u61 61),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3828⟩,⟨(R u50 Z858 50),(R u1 Z1644 1),(R u127 Z2834 127),(R Z3957 u42 42)⟩,⟨(R u70 Z1091 70),Z1889,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
