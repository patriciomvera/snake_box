import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2232427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 11879686315) (lf 120960574849172) (lf 3195139)) (node (node (lf 401425) (lf 138554572243056) (lf 401425) (lf 401425)) (lf 136351858475160) (lf 6376054863) (lf 3408183)) (node (lf 1261025489527668744) (lf 117111747322053) (lf 1117024664621465800) (lf 3539303)) (node (lf 12819095703) (lf 15906480331) (lf 1974385) (lf 14362001413))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 52233044189211) (lf 3178765)) (node (lf 12013707411) (lf 855786745484361882) (lf 122060556337312) (lf 3178821)) (node (lf 10404368998033204142098) (lf 118211393167559) (lf 1071985919098699946) (lf 3359091)) (node (lf 6644129827) (lf 13893198023) (lf 9445818464107209818288) (lf 1187975))) (node (node (node (lf 237573) (lf 119860189937736) (lf 237573) (lf 237573)) (lf 11216124826914795126800) (lf 51133398294605) (lf 3227927)) (node (lf 117108525703317) (lf 139100906021037) (lf 7315677253) (lf 3342673)) (node (lf 6241361947) (lf 114912455614601) (lf 132507057873069) (lf 3375485)) (node (lf 15637733513) (lf 1728595) (lf 141303956185273) (lf 15436144742))) (node (node (node (lf 385041) (lf 131955757547606) (lf 385041) (lf 385041)) (lf 20804198422) (lf 121510733455517) (lf 3260711)) (node (lf 118207768879251) (lf 21475229728) (lf 131407143526599) (lf 3277149)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 61030076833839) (lf 1089543)) (node (lf 129204361732267) (lf 981902380739747986) (lf 140754468700348) (lf 14227767313)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 1540282755446358086) (lf 3285391)) (node (lf 1450129) (lf 1414163272302936090) (lf 14967070927) (lf 3522871)) (node (lf 101715631349897) (lf 954875284611965060) (lf 59930565173291) (lf 3457387)) (node (lf 1318945) (lf 15906480325) (lf 1657386792662171696) (lf 15435874309))) (node (node (node (lf 581639) (lf 138550679928886) (lf 581639) (lf 581639)) (lf 12819243183) (lf 12765570287955625001034) (lf 3293453)) (node (lf 7748434236364146507923) (lf 4094124061) (lf 140752254009504) (lf 3227975)) (node (lf 120407060603027) (lf 963883583378350214) (lf 8389501035) (lf 3506547)) (node (lf 11544076420) (lf 16040714439) (lf 24831082578) (lf 12214919222))) (node (node (node (lf 630829) (lf 136352864600136) (lf 630829) (lf 630829)) (lf 12550856883) (lf 68725718605853) (lf 3424537)) (node (lf 1237015) (lf 138551150198940) (lf 195720318304324) (lf 3473749)) (node (lf 4093878293) (lf 936859236700815496) (lf 139104396091565) (lf 3473789)) (node (lf 828759099600830600) (lf 5704933395) (lf 16712007864) (lf 16107233392))) (node (node (node (lf 1302673) (lf 128657491050586) (lf 1302673) (lf 1302673)) (lf 101717107957927) (lf 16980353237) (lf 3260715)) (node (lf 118208171532435) (lf 5570601027) (lf 1071984270166769830) (lf 3342687)) (node (lf 6375612447) (lf 1679437) (lf 7449927727) (lf 1089553)) (node (lf 128654538801323) (lf 46734814781461) (lf 3129454) (lf 14630469649)))) (node (node (node (node (lf 73733) (lf 131951596797976) (lf 73733) (lf 73733)) (lf 15906218149) (lf 122609976533143) (lf 3449251)) (node (lf 1812111379) (lf 103916399648923) (lf 122610245099727) (lf 3506491)) (node (lf 828750302635278472) (lf 47834058006599) (lf 13355938164705535475754) (lf 3285391)) (node (lf 10805829789) (lf 7449747535) (lf 132507192107217) (lf 16107044869))) (node (node (node (lf 1630343) (lf 119859250413626) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 122610379350219) (lf 3244303)) (node (lf 5704425491) (lf 68723570860077) (lf 811075) (lf 3490121)) (node (lf 120409073901723) (lf 1477224663142154308) (lf 7584194637) (lf 3408249)) (node (lf 56628540203047) (lf 12396576851988690042896) (lf 15168323762) (lf 13422878792))) (node (node (node (lf 1679505) (lf 126458065109076) (lf 1679505) (lf 1679505)) (lf 4093943829) (lf 12839492372788973043740) (lf 3195163)) (node (lf 47830836387863) (lf 105015844192430) (lf 195720318058532) (lf 3408215)) (node (lf 10537361557) (lf 1663051) (lf 1135039063399170220) (lf 3383707)) (node (lf 1044936280432230536) (lf 6107586627) (lf 208915598770268) (lf 16912539772))) (node (node (node (lf 1433735) (lf 128658296356966) (lf 1433735) (lf 1433735)) (lf 855785096552530070) (lf 139103053717709) (lf 3309873)) (node (lf 7895918115861830975622) (lf 46734412128323) (lf 16175145191) (lf 3424613)) (node (lf 10551960966121102983190) (lf 6241787981) (lf 132507192090799) (lf 12214255621)) (node (lf 4094009387) (lf 1531270608053633044) (lf 25636487262) (lf 15704342545)))) (node (node (node (node (lf 1122437) (lf 109963377180726) (lf 1122437) (lf 1122437)) (lf 3288719403) (lf 122060220711062) (lf 3383707)) (node (lf 5570256915) (lf 855787295844221098) (lf 17248805073) (lf 3408193)) (node (lf 50031738724379) (lf 56630687948871) (lf 1071986469458690250) (lf 3408241)) (node (lf 2617548835) (lf 7449731143) (lf 141303419314353) (lf 16912449541))) (node (node (node (lf 7379382255801213173892) (lf 136351925076026) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8781505959783715651750) (lf 999920078253801626) (lf 3490067)) (node (lf 5704491029) (lf 8389107757) (lf 7181459523) (lf 3293515)) (node (lf 1286173) (lf 1477224663142137864) (lf 8389500973) (lf 3506553)) (node (lf 15503581351) (lf 14027432137) (lf 3080313) (lf 14362402902))) (node (node (node (lf 1679517) (lf 138552693194836) (lf 1679517) (lf 1679517)) (lf 169328817504276) (lf 16980353243) (lf 3211553)) (node (lf 84023517438318590189256710) (lf 4094042145) (lf 1612349146651181126) (lf 3359067)) (node (lf 12684894365) (lf 12175256455500821782594) (lf 7584211047) (lf 3506559)) (node (lf 58827831894059) (lf 14295916691) (lf 141304224653533) (lf 12215001142))) (node (node (node (lf 1695919) (lf 131957099724906) (lf 1695919) (lf 1695919)) (lf 12416639129) (lf 6376087639) (lf 3473717)) (node (lf 18143619751945) (lf 5167980613) (lf 136905372803273) (lf 3359079)) (node (lf 14966595743) (lf 7315628109) (lf 131407411994799) (lf 13422362629)) (node (lf 7315267629) (lf 990909030104334484) (lf 17249018097) (lf 16643981329))))) (node (node (node (node (node (lf 286725) (lf 102264782405656) (lf 286725) (lf 286725)) (lf 11611234469) (lf 1761367) (lf 3219847)) (node (node (lf 663569) (lf 138555109113976) (lf 663569) (lf 663569)) (lf 1531963) (lf 6376054815) (lf 3424567)) (node (lf 88520954929301) (lf 112163609419908) (lf 1925227) (lf 3359083)) (node (lf 14966579351) (lf 14027432133) (lf 62129856946225) (lf 14362386518))) (node (node (node (lf 73735) (lf 128655075131446) (lf 73735) (lf 73735)) (lf 7449468967) (lf 51133398278171) (lf 3195149)) (node (lf 10403111059) (lf 1548349) (lf 140752388325536) (lf 3342661)) (node (lf 87421711769747) (lf 127007486189767) (lf 1941613) (lf 3391859)) (node (lf 1351717) (lf 14966972619) (lf 9445818464106941382832) (lf 10200743943))) (node (node (node (lf 630789) (lf 126457259802696) (lf 630789) (lf 630789)) (lf 16174686383) (lf 68725718605909) (lf 3277079)) (node (lf 702645114753925252) (lf 139100906021021) (lf 7315677221) (lf 3375445)) (node (lf 2214830101) (lf 128107132035269) (lf 139104127639757) (lf 3391869)) (node (lf 15637880997) (lf 5839167571) (lf 17181909224) (lf 15704342535))) (node (node (node (lf 647185) (lf 136353804124246) (lf 647185) (lf 647185)) (lf 170427993604118) (lf 139103053766861) (lf 3309863)) (node (lf 100615985504407) (lf 175925887369248) (lf 1071984270166999238) (lf 3342685)) (node (lf 1302559) (lf 129207314800843) (lf 7449960527) (lf 1106053)) (node (lf 129205167038635) (lf 1744981) (lf 1153060608667254972) (lf 14228267092)))) (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 1540282755446358038) (lf 3293443)) (node (lf 1712273) (lf 172627285327898) (lf 14967070879) (lf 3359035)) (node (lf 6789122479188201341064) (lf 1630279) (lf 61030076801067) (lf 3244397)) (node (lf 2214846489) (lf 8707854109071898132676) (lf 13577312605488510795824) (lf 15436128358))) (node (node (node (lf 1122439) (lf 109963645616186) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 12765570287955625000986) (lf 3326221)) (node (lf 1220629) (lf 8389107771) (lf 1859683) (lf 3375433)) (node (lf 120409073885339) (lf 1035941177416278150) (lf 7315742797) (lf 3539315)) (node (lf 1368103) (lf 16040845519) (lf 1859795) (lf 12482723847))) (node (node (node (lf 9887797121271134814212) (lf 138551887888456) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388627) (lf 68725718556749) (lf 3490073)) (node (lf 30238247673875) (lf 138551150084252) (lf 195720318304292) (lf 3490133)) (node (lf 6241361941) (lf 1044945627757707400) (lf 1135039063399416012) (lf 3506557)) (node (lf 1044936280432230564) (lf 6107619411) (lf 140754200363192) (lf 16643981319))) (node (node (node (lf 1433745) (lf 131956025983066) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 14832803997) (lf 3309867)) (node (lf 118209782145171) (lf 5570617411) (lf 1071983720075411622) (lf 3514795)) (node (lf 2080595991) (lf 5167996997) (lf 110620845065368920025317422) (lf 1187973)) (node (lf 1417261) (lf 51132995510293) (lf 3129438) (lf 14630920282)))) (node (node (node (node (lf 172037) (lf 136349643374616) (lf 172037) (lf 172037)) (lf 15906349229) (lf 122060220809414) (lf 3482023)) (node (lf 5570207763) (lf 103916399583387) (lf 122610245099679) (lf 3522875)) (node (lf 828750302635262088) (lf 56630151028807) (lf 131407546245323) (lf 3309935)) (node (lf 10805829785) (lf 5302214727) (lf 141303419347177) (lf 16107217008))) (node (node (node (lf 9739988966106397196292) (lf 126456320278586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226791) (lf 122610245001371) (lf 3260687)) (node (lf 1946361877) (lf 499757) (lf 811043) (lf 3539273)) (node (lf 120409073868947) (lf 12101424440460528091144) (lf 7584194605) (lf 3424633)) (node (lf 10846928735012479320070) (lf 12396716465226540220432) (lf 2039929) (lf 14227767303))) (node (node (node (lf 1286277) (lf 128657088397396) (lf 1286277) (lf 1286277)) (lf 20670021668) (lf 12839492372788972978204) (lf 3244315)) (node (lf 47832447000599) (lf 105015844192414) (lf 1892455) (lf 3424599)) (node (lf 12684861595) (lf 58829979623499) (lf 1957999) (lf 3408255)) (node (lf 1044936280432214152) (lf 6107586579) (lf 208915598770236) (lf 10200743953))) (node (node (node (lf 1695879) (lf 131956831289446) (lf 1695879) (lf 1695879)) (lf 828762948696850582) (lf 139103053717661) (lf 3375413)) (node (lf 7896026205551422750854) (lf 5167947843) (lf 136904835915977) (lf 3457381)) (node (lf 10805829787) (lf 7315529805) (lf 132507192058063) (lf 12214902838)) (node (lf 7315234859) (lf 12544200348022960848916) (lf 141304224751857) (lf 15704662122)))) (node (node (node (node (lf 1220741) (lf 116560447045686) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 999917328870719638) (lf 3178761)) (node (lf 10109185061857406386195) (lf 855787295844221082) (lf 17248805025) (lf 3440961)) (node (lf 50031738740763) (lf 98530627489893313900199942) (lf 1071986469458690218) (lf 3441009)) (node (lf 2885984291) (lf 7449862223) (lf 9445818464107210014928) (lf 16912523388))) (node (node (node (lf 237585) (lf 138550948364346) (lf 237585) (lf 237585)) (lf 1450033) (lf 990912328639266970) (lf 3227925)) (node (lf 83418980732527781374738436) (lf 8389107741) (lf 7181459491) (lf 3391821)) (node (lf 2214830107) (lf 114912455614661) (lf 110016824881924623630434348) (lf 3539321)) (node (lf 15503646887) (lf 16174948557) (lf 3080313) (lf 14630469639))) (node (node (node (lf 1679533) (lf 119861129461846) (lf 1679533) (lf 1679533)) (lf 169328817504276) (lf 14832853149) (lf 3277089)) (node (lf 84023517546408279781031942) (lf 21475328048) (lf 1612349146651181094) (lf 3391835)) (node (lf 14832378013) (lf 12175328513094859710530) (lf 7584211023) (lf 3539327)) (node (lf 58827831861283) (lf 14698602707) (lf 141304224653501) (lf 12482723857))) (node (node (node (lf 927837191354318982) (lf 136355146301546) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622839) (lf 52232909938719) (lf 3506485)) (node (lf 1261025489527685140) (lf 5704851525) (lf 16712081641) (lf 3408231)) (node (lf 10671579287) (lf 100344827939109294114947140) (lf 1080995317913600174) (lf 13422862408)) (node (lf 4094009381) (lf 120960574963860) (lf 141304157634800) (lf 16644186232))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 12684992683) (lf 52232641470487) (lf 3227907)) (node (lf 1187977) (lf 172627352576042) (lf 12913148743045081579550) (lf 3473719)) (node (lf 101715631349911) (lf 116561655931012) (lf 61030211084331) (lf 3391851)) (node (lf 14966841503) (lf 15906513101) (lf 62129856716849) (lf 14630469637))) (node (node (node (lf 188423) (lf 131953610063926) (lf 188423) (lf 188423)) (lf 11879702699) (lf 52232909905947) (lf 3244301)) (node (lf 12013756563) (lf 499771) (lf 1153043565163184288) (lf 3162439)) (node (lf 102815008792731) (lf 127008023060679) (lf 7584194667) (lf 3424627)) (node (lf 303139) (lf 16040714443) (lf 9445818463007429755056) (lf 10201653272))) (node (node (node (lf 368669) (lf 128656283091016) (lf 368669) (lf 368669)) (lf 16174686381) (lf 51133398294557) (lf 3375385)) (node (lf 954848892909928580) (lf 103916332482716) (lf 6644342821) (lf 3391829)) (node (lf 4093911069) (lf 128106595131529) (lf 139104127639725) (lf 3416479)) (node (lf 12416589961) (lf 6107603027) (lf 140754200363192) (lf 15704580202))) (node (node (node (lf 647215) (lf 138552827412566) (lf 647215) (lf 647215)) (lf 170427993604118) (lf 139103053766813) (lf 3195179)) (node (lf 118209782161559) (lf 4765294659) (lf 1071984270166999206) (lf 3277151)) (node (lf 2214846491) (lf 119860593524939) (lf 7449960495) (lf 139269)) (node (lf 129205167055019) (lf 51132995625029) (lf 139104060407996) (lf 14362001425)))) (node (node (node (node (lf 9798992004) (lf 126454038577176) (lf 9798992004) (lf 9798992004)) (lf 15906250925) (lf 1540278906820018198) (lf 3350935)) (node (lf 1204243) (lf 105016045559963) (lf 14967038159) (lf 3391803)) (node (lf 720660063086346376) (lf 47833655337027) (lf 61030076604459) (lf 3309933)) (node (lf 2214830105) (lf 5436465223) (lf 1657386792661942320) (lf 15704342533))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 12765561280206010400794) (lf 3162383)) (node (lf 1677893651) (lf 4094124061) (lf 843875) (lf 3408201)) (node (lf 102815008776339) (lf 1035945575865442438) (lf 7315742765) (lf 3252619)) (node (lf 30239724199971) (lf 1712209) (lf 1859763) (lf 12483354682))) (node (node (node (lf 1286289) (lf 117661971955796) (lf 1286289) (lf 1286289)) (lf 12550824083) (lf 68725718556701) (lf 3522841)) (node (lf 47830433718291) (lf 105015911309487) (lf 195719646969892) (lf 3539285)) (node (lf 6241624093) (lf 1044949476249747592) (lf 1135039063399415980) (lf 3539325)) (node (lf 1044931881714614408) (lf 5839151171) (lf 2072701) (lf 16644104312))) (node (node (node (lf 1695889) (lf 136354072559706) (lf 1695889) (lf 1695889)) (lf 105015642742935) (lf 16980353229) (lf 3178801)) (node (lf 118209782210711) (lf 1613893) (lf 136905372803303) (lf 3375461)) (node (lf 6375596059) (lf 6241755211) (lf 132507192090855) (lf 10200743941)) (node (lf 3288703019) (lf 1531274456545771588) (lf 25636487262) (lf 15435874321)))) (node (node (node (node (lf 303109) (lf 138548666662936) (lf 303109) (lf 303109)) (lf 8707709976289488486564) (lf 122060220809366) (lf 3514795)) (node (lf 1812127763) (lf 105015911211163) (lf 17248805085) (lf 3350935)) (node (lf 1269787) (lf 56630687899719) (lf 130307900137643) (lf 3342703)) (node (lf 10805813401) (lf 6375989323) (lf 132507057856721) (lf 16643981317))) (node (node (node (lf 9740205138888510980100) (lf 128655343566906) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452263) (lf 999920078253867210) (lf 3293455)) (node (lf 46731190542357) (lf 499741) (lf 7181492323) (lf 3162443)) (node (lf 837756402579759250) (lf 1477220814650114056) (lf 68727060930637) (lf 3449251)) (node (lf 10847144907794593103878) (lf 14027448521) (lf 3080313) (lf 14228185172))) (node (node (node (lf 1417349) (lf 131955623329876) (lf 1417349) (lf 1417349)) (lf 20670021652) (lf 14832853205) (lf 3277083)) (node (lf 47832446984211) (lf 105015844126878) (lf 61029808365607) (lf 3473751)) (node (lf 14832345243) (lf 58829979639883) (lf 62129856929895) (lf 3441023)) (node (lf 1400875) (lf 14430150867) (lf 208915598639164) (lf 10201735192))) (node (node (node (lf 1433759) (lf 136354877866086) (lf 1433759) (lf 1433759)) (lf 855785096552431766) (lf 9298154428528259072156) (lf 3391797)) (node (lf 1253401) (lf 5704818755) (lf 16712016103) (lf 3506533)) (node (lf 10805829783) (lf 6241755205) (lf 132507192058031) (lf 12482723845)) (node (lf 3288703013) (lf 1531274456545656852) (lf 17249050873) (lf 16107044881)))) (node (node (node (node (lf 1351813) (lf 117659958689846) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 1794139) (lf 3211529)) (node (lf 10134659219) (lf 855787295844155546) (lf 17248690337) (lf 3522881)) (node (lf 50031738707987) (lf 98531217785703672605851654) (lf 1071986469458493610) (lf 3457393)) (node (lf 2886000675) (lf 14027448519) (lf 9445818464107210014896) (lf 139271))) (node (node (node (lf 368657) (lf 116561655005256) (lf 368657) (lf 368657)) (lf 7583703087) (lf 999919527894007962) (lf 3277077)) (node (lf 117108257235091) (lf 8389107757) (lf 15772475619) (lf 3178833)) (node (lf 1946378261) (lf 128106595147973) (lf 139104396091627) (lf 3187075)) (node (lf 127005875364007) (lf 16174948553) (lf 3080313) (lf 14630838362))) (node (node (node (lf 918828892453732484) (lf 126458199326806) (lf 918828892453732484) (lf 918828892453732484)) (lf 1499191) (lf 121510733455565) (lf 3162407)) (node (lf 87421443301523) (lf 21475328032) (lf 1612345298024710182) (lf 3490139)) (node (lf 12684861589) (lf 12175328519692063694914) (lf 7584210991) (lf 57349)) (node (lf 10994520702001000833058) (lf 14430134419) (lf 140754468831452) (lf 13422362641))) (node (node (node (lf 139273) (lf 138554169589866) (lf 139273) (lf 139273)) (lf 136901614297241) (lf 6376087631) (lf 3522869)) (node (lf 1261021641035644936) (lf 5704884293) (lf 16175145161) (lf 3424615)) (node (lf 12819095707) (lf 13758980293) (lf 1080995317645164718) (lf 14227767301)) (node (lf 7315234853) (lf 117112082825364) (lf 3162371) (lf 16912449553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218155) (lf 52232641372183) (lf 3260675)) (node (lf 1319057) (lf 172627352576026) (lf 14967070935) (lf 3506487)) (node (lf 101715631349909) (lf 116561924366468) (lf 59930565173323) (lf 3441003)) (node (lf 8191210140627843104918) (lf 14832738501) (lf 1657386792662171728) (lf 14630821978))) (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (lf 11879702695) (lf 50033349713947) (lf 3260685)) (node (lf 14161240211) (lf 4094124077) (lf 140752388227232) (lf 3211591)) (node (lf 102814874558611) (lf 127008023109831) (lf 68727060930667) (lf 3473779)) (node (lf 368677) (lf 14966972615) (lf 811091) (lf 12214255623))) (node (node (node (lf 630813) (lf 131954818023496) (lf 630813) (lf 630813)) (lf 1080961229026328720) (lf 68725718605901) (lf 3408153)) (node (lf 954848893111279748) (lf 138551150198956) (lf 7315431461) (lf 3424597)) (node (lf 6241394717) (lf 1044949476249747652) (lf 139104396091597) (lf 3441021)) (node (lf 15637881009) (lf 5704933443) (lf 17181909176) (lf 16107044871))) (node (node (node (lf 9961593105864873607174) (lf 126458467762266) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 170427993604118) (lf 14832804045) (lf 3244331)) (node (lf 100615985488019) (lf 5033730115) (lf 1044962122311188646) (lf 3318163)) (node (lf 2214846487) (lf 128656686547147) (lf 7449927759) (lf 1187845)) (node (lf 102266259734699) (lf 51132995624981) (lf 25636487262) (lf 14362484822)))) (node (node (node (node (lf 1089541) (lf 128653061865496) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 1540282755446259734) (lf 3416479)) (node (lf 1543675923) (lf 103916399648939) (lf 14967038111) (lf 3440955)) (node (lf 828746454143238280) (lf 56629748359235) (lf 13355938164705535475786) (lf 3342701)) (node (lf 10625473221738958618640) (lf 6376005711) (lf 1657386792527724592) (lf 15704563818))) (node (node (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 12765570287405265141786) (lf 3211535)) (node (lf 46730922074131) (lf 8389107771) (lf 876643) (lf 3457353)) (node (lf 120407194820755) (lf 1646665) (lf 8389533805) (lf 3375481)) (node (lf 56628540137507) (lf 62127843418185) (lf 1728691) (lf 13422362631))) (node (node (node (lf 1417361) (lf 119860995244116) (lf 1417361) (lf 1417361)) (lf 102266796662930) (lf 12839352759550854397980) (lf 3162395)) (node (lf 30238650343447) (lf 105015911309471) (lf 1603340847549022244) (lf 3359063)) (node (lf 10805813403) (lf 1044949476249731208) (lf 1080994218401956012) (lf 3359103)) (node (lf 1044936279761125512) (lf 5839151123) (lf 68726792364093) (lf 16912449543))) (node (node (node (lf 1302663) (lf 138553095848026) (lf 1302663) (lf 1302663)) (lf 855785096552530086) (lf 16980353181) (lf 3244337)) (node (lf 6715326495144419672198) (lf 4899512387) (lf 132506789404873) (lf 3391845)) (node (lf 6375596055) (lf 5436448837) (lf 132507192090831) (lf 10201636888)) (node (lf 3020251173) (lf 1531274456545771540) (lf 25636487262) (lf 15436226662)))) (node (node (node (node (lf 565253) (lf 102266795671606) (lf 565253) (lf 565253)) (lf 1433647) (lf 118211594469526) (lf 3547567)) (node (lf 5570224147) (lf 102816351084699) (lf 14967087265) (lf 3375425)) (node (lf 32437539397651) (lf 56630687883331) (lf 129207851638955) (lf 3375473)) (node (lf 725166411895472272) (lf 6375989319) (lf 132507057660081) (lf 16644087928))) (node (node (node (lf 13490135177) (lf 131953878499386) (lf 13490135177) (lf 13490135177)) (lf 16040583343) (lf 999920078253867162) (lf 3326223)) (node (lf 5704458261) (lf 1024061) (lf 6913024067) (lf 3195211)) (node (lf 981871590655615122) (lf 1477224663142154248) (lf 8389501005) (lf 3473785)) (node (lf 12282355879) (lf 16174948559) (lf 3080313) (lf 14362001415))) (node (node (node (lf 1417373) (lf 136353669906516) (lf 1417373) (lf 1417373)) (lf 20669825044) (lf 14832853197) (lf 3408159)) (node (lf 47832447049751) (lf 105015575691422) (lf 61029808136231) (lf 3490135)) (node (lf 10805813397) (lf 58829979607107) (lf 7584211051) (lf 3473791)) (node (lf 58827831877675) (lf 14698586323) (lf 1711436585126035516) (lf 12214255633))) (node (node (node (lf 1695903) (lf 138553901154406) (lf 1695903) (lf 1695903)) (lf 855784546461073558) (lf 1826911) (lf 3424565)) (node (lf 18143619768341) (lf 46734412161093) (lf 15638257865) (lf 3539301)) (node (lf 12819112095) (lf 7315497029) (lf 131407411994831) (lf 12483338298)) (node (lf 4094042157) (lf 120960574963908) (lf 17249050865) (lf 16107315312)))) (node (node (node (node (lf 1613957) (lf 119858981978166) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 52233044189267) (lf 3227913)) (node (lf 10403094675) (lf 846779546229620890) (lf 140752388325584) (lf 3547567)) (node (lf 10404224882845128286226) (lf 98531217821735768159698950) (lf 1062978719843958954) (lf 3482023)) (node (lf 6644097059) (lf 14966989007) (lf 8892402629997261095088) (lf 1105937))) (node (node (node (lf 630801) (lf 117661166649416) (lf 630801) (lf 630801)) (lf 7583703085) (lf 1810525) (lf 3211543)) (node (lf 117108525670547) (lf 8389107741) (lf 15705358563) (lf 3211601)) (node (lf 4093878299) (lf 128107132035271) (lf 132507057873101) (lf 3219847)) (node (lf 15637733541) (lf 8855378520966094717072) (lf 3080313) (lf 15435874311))) (node (node (node (lf 253969) (lf 128657222615126) (lf 253969) (lf 253969)) (lf 20804198438) (lf 139103053766869) (lf 3227943)) (node (lf 100615582834835) (lf 175925887369248) (lf 128108608643271) (lf 3195229)) (node (lf 14832345237) (lf 129206509478091) (lf 7449960551) (lf 1105925)) (node (lf 10994736874783114616866) (lf 14698569875) (lf 140754468831420) (lf 13422960712))) (node (node (node (lf 270353) (lf 136355548954736) (lf 270353) (lf 270353)) (lf 16711622809) (lf 6376087583) (lf 3359031)) (node (lf 1261025489527685128) (lf 97926090784102505085681668) (lf 16712016073) (lf 3457383)) (node (lf 14966579355) (lf 14832738507) (lf 1076488969238724782) (lf 14228168788)) (node (lf 7315365933) (lf 990909030104334484) (lf 3187075) (lf 16912621692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x105a442c037039d 0xf74006488781ca 0x1c843a8872e9113 0x1d1a445c5a90b6e) (w 0x223e2e8888d8c22 0x18ba448c62f00cd 0x1c03386010e7e 0x22560d781b11127)) (q (w 0x174a44bc3250825 0x226e2978899856e 0x150e2a2854300b9 0x186444ec72f0b69) (w 0x19fa450c6cf113f 0x229639788a38ea2 0x12c2fe873d0c41 0x2e4454c007114f))) (q (q (w 0x17f62fe80069157 0x188e02586030c45 0xe0402e48ad8c5e 0x22be28d85210426) (w 0x150a458c24d0019 0x118c02e48b38586 0x1c0d388a6916b 0x22de30c86c2914f)) (q (w 0x95245cc4bd0b61 0x98245dc60f0cea 0x184c37948bd81a6 0x10da460c4c9117f) (w 0x1c7c37f48c38266 0x2252463c685118b 0x1cc2464c0d701aa 0x233637788cb8e8a)))) (q (q (q (w 0xa462d78291086d 0x1ea467c3810bb9 0x1d4438148d1846e 0x226428787038e82) (w 0x143a469c4af0a52 0x234246ac4af0a52 0x1cf435048d18752 0x3dc13046a18d6a)) (q (w 0x1a5c341825505ba 0x1d5430c86110ce6 0xf5420a46b58e9e 0x1804258800691af) (w 0xdfc46748d98c06 0x236e1e285a8919f 0x133246ec4ad0995 0x1d4437c48df85f6))) (q (q (w 0x238e157825291c3 0x1954334c7110cd1 0x139c2d584168cab 0x170a472c32509e6) (w 0x23a627688e78bf2 0x1df2475c5bf0f29 0x232c33a48ed878a 0x23be1ea84169197)) (q (w 0x17a2478c3c507e1 0x23d630c88f38e9e 0x23e62df88f78e5e 0x23ee30c874f0bd5) (w 0x23fe2df88fd8e5e 0x1aa2475c8e511d5 0x1cd43aa46a98e5a 0x1332481c6d31203))))) (q (q (q (q (w 0x1b1437783f10b4e 0x1cc4477860f0efa 0x5400988eb064a 0x185435848eb802e) (w 0x23ba482c3350d63 0x4c12b4907864a 0xb3403d4909802a 0x1d9e3b3875f059e)) (q (w 0x197a485c6190d15 0x92c006465f8e5a 0x1332486c75f001e 0x183c377890f895a) (w 0x5c00a85bb0e62 0x244e18984d89223 0x16ea488c9110f11 0x245e2668915919a))) (q (q (w 0x23ba48cc017002a 0xfc419a877d0616 0x183c30986c50d5e 0x16ec2d387310e6e) (w 0x4447587791232 0x1d3a475c0170026 0x246639788ef8ea2 0x244248dc55911f1)) (q (w 0x23ae3c081ab11d6 0xadc2ac86b50bd1 0x17d42fc87990f22 0x12ac27349118b86) (w 0x1bcc19a84cd0616 0x19e430786130d5a 0x4c00882570cea 0x23943bc8017002a)))) (q (q (q (w 0x1b12472c9110f12 0x1bac33d49118e8a 0x1bcc38f86c8923b 0x105a490c3f1123f) (w 0xcd41e089238616 0x183c39086ad0b52 0x133437686ef0c32 0x249600b80150022)) (q (w 0x1b2a493c5f50b8d 0x12b449246158c2a 0x13fc27a87790f12 0x324475879511ca) (w 0x95a472c7810356 0x1cc4475c7450cea 0xa9414249258b76 0x242433986190d16))) (q (q (w 0x198408f81b3043e 0x190c30186090ca2 0x1d7447280db0c7e 0x5ac02080030002) (w 0x180e48c85b88003 0x182630787310b71 0x185c33e46618d8a 0x5400989248cfb)) (q (w 0x18bc2b480668d17 0x239622a84368ebb 0x9ec486c90d04e5 0x1dc40d5868b0f2a) (w 0x23961eb88e4924b 0x32400080d31249 0x227e44f867e8003 0x1054492c4770bd5)))))) (q (q (q (q (q (w 0x24ae23b84149253 0x19ca496c60f0df5 0x4c12b825f1146 0x123c20a492f802a) (w 0x184c379890e9263 0x95c00b80150cf2 0x23c2499c0150026 0x243249ac0170026)) (q (w 0x9ec49987890376 0x4064892f0ee2 0x1d0a000c68b0f2a 0x24be398890d8e8a) (w 0x1c82499c5bf0baa 0x24de2d486730ea2 0xfc249cc2ab0ba9 0x9ec2e3493b8786))) (q (q (w 0xb6c2c185d2927b 0x1d3c34c87470bd2 0x24fe30c860f0c22 0x250600b80131275) (w 0x19cc33a893f0ced 0x5400982b704b6 0x186438b8588927f 0x24fc3c849438e9e)) (q (w 0x25162ad85e6927f 0x251e20483990bcd 0x19424a4c52f11b9 0x48431786518e7e) (w 0xa8c2f0462f80ce 0x17a24a6c43f1297 0x16da4a7c5eb0736 0x193a4a8c6110e66)))) (q (q (q (w 0x1844399464f8e7a 0x19fc3a886968e67 0x254e19284188cff 0x1d54308868304bd) (w 0x255627c85c28c23 0x17a24abc5590bd1 0x24143ac49599202 0x24162f587790eb3)) (q (w 0x172325c6eb0c95 0x1d14377495b8a92 0x257624384148ddf 0xfc449a83c10f0a) (w 0x258630185e692bf 0x179a33ac7450ce9 0x19d434c49638722 0x259e18584d892cb))) (q (q (w 0x1d3a4b4c69905b9 0x8cc03d496b916e 0x25be19284e292db 0x13924b8c3a90b45) (w 0x156426d49738376 0x12b426e4975895a 0x25e625684d892ef 0x2234363497b8ab2)) (q (w 0x2236446867692fb 0x243a4adc54712b5 0x1e12487c017002a 0x23bc376497f8856) (w 0x260e2b385e69303 0x227430c86f912ed 0x261e09982a0930b 0x1e44256852f099d))))) (q (q (q (q (w 0x1bb42fa85f90f32 0x1e242f5874f0c32 0x11dc00b8015064a 0x443ac85ea899f) (w 0xc2c2678779002e 0xf5446b841708ee 0x257a267c7810192 0x10523acc0170026)) (q (w 0x3c2f584771112 0x1b0c30c874f0ebe 0x324267877d0eb2 0x14bc2e844cf8f02) (w 0x257e27f85c29113 0xc2c00b8011120a 0xf5446b841708ee 0xf0421f897e920b))) (q (q (w 0x105c2548477090e 0x62418583ad0832 0x1ab408083350672 0x186430786d90c8e) (w 0x4c00886c30d8a 0x257c3bc8759002e 0x1e0426789050efa 0x1e22000c0c90002)) (q (w 0xf6c4ae44cf921e 0x1ab62d6851a8c8f 0x17d42fc893f0f31 0x1d6449e87708eb3) (w 0xa1a000c00101a6 0x183431b4905855e 0x18de374860d80ce 0x1e52374c38f12c5)))) (q (q (q (w 0x1362000c0010d16 0x257625a893f862a 0x1bcc2f486130ead 0x1bce47086ec8c27) (w 0x1b4a367c7510d9d 0x240c20446d38e6a 0x1d663ac879491c3 0x171c000827f0ed9)) (q (w 0x1d023acc7950eb2 0x12f4271496391de 0x26262ac893e92ff 0x4424c5c5290f19) (w 0x6ac275498d8936 0x26462a98960931f 0xfc2357c71f0d5d 0x19844a049938cc2))) (q (q (w 0x8ac2cd49958efa 0x90c2d1422b8b4a 0x266619184e2932f 0xc1a45ac4651169) (w 0x233c1b2499b870e 0x267e0dd81d0933b 0x17842ef847312b5 0x268e1eb84369343)) (q (w 0xb1e1648057058d 0x22a2164c37d060d 0x46408e835706a6 0x75c0ed842b0852) (w 0x18d4373871286af 0xfb2389c0670ad6 0x247e17d84c9123e 0x1bc2304c6090e85))))))) (q (q (q (q (q (q (w 0x2dc12a49a5911e 0x26a615b85d4934f 0x1d2c4d5c61507dd 0x26ae4d587388e97) (w 0x10224d6c5290ba1 0x17fc2fe49af862a 0x183c3a188988bfb 0x26c62dd87310bff)) (q (w 0x2dc4d9c9210991 0x26de17d84c8936b 0x26e61e180b707dd 0x9da310c6210095) (w 0xa9412949bb8376 0x26fe15282dc937b 0x95249dc0b71275 0x157c2f449c18166))) (q (q (w 0x271630c874f1387 0x27262da89c78e5e 0x10324e5c0d704c1 0x7d416d49cd81a6) (w 0x19a4e8c1fb139f 0x1cfc30048ad915a 0x63405980fa8c03 0x274e29284c88167)) (q (w 0x256434149d5895e 0x174a4ecc25f13af 0xbf426449db8a52 0x277e257852b13bb) (w 0x22a2452c8a504c1 0x17724f0c3c70792 0x279629189e38bee 0x13224f3c3cd0bf9)))) (q (q (q (w 0x22dc39049e985f2 0x22de1e288db07e2 0x1a724f5c55f09b1 0x1d6c16e86178c2e) (w 0x26dc17d89208d3b 0x27b648a84ca9243 0x10f24f7c5f70b41 0x12bc26549f186ce)) (q (w 0x27d622c85e093e7 0xfba4fbc3c31115 0x245446f49f98786 0x27f613d827293f7) (w 0x19ca4ffc5570bcd 0x9ec4cf4a018d9e 0xfb2501c089010a 0x11dc2f84a058786))) (q (q (w 0x282617d83ec940f 0x280412a4a0b887e 0x2286450840a9403 0x1cba506c0d30815) (w 0xf0c4504a0f8d9e 0x1b443a287229143 0x186439085a89423 0x1b5c37586868e43)) (q (w 0x285615282869427 0x1fbc3f984bd0a31 0x28662ac8557142f 0x16ea50dc47711fd) (w 0x1cd437e49ab9356 0x1a0a50fc755143b 0x28863aa86838e6a 0x1c8a308c6110bd5))))) (q (q (q (q (w 0x1c84376492d925a 0xfd44b585ea9447 0x1f543ef80b705f6 0x171c2e1827f09fe) (w 0x10fc24a8a1b0ff6 0x95a4b5c7e308ee 0x13cc1a64a25816e 0x289e0458085064a)) (q (w 0x2822514c5230991 0x179a307c60f0d8a 0x12fc2d846c58eaa 0xa8c29185de9457) (w 0x248e0648922945b 0x1d024b5c46912d5 0xadc2ea8a2f91f6 0x1ffc23b843f1463))) (q (q (w 0x15644b0496b92d6 0x28d630488889467 0x1d3c30c87411111 0x1d3c3a88716946f) (w 0x94a51dc5871473 0x174251ec74d0cfa 0x186637c86190e82 0x175a37cc4fb0b85)) (q (w 0x14bc2644a3f8a5e 0x290e30489a89483 0x27c2381c7030a21 0xf5444b4a458266) (w 0x28865108260948f 0x1b5438f86ff09b1 0x17aa37fc3150812 0x18c40334a498eaa)))) (q (q (q (w 0x984464825e8c63 0x16d430787309193 0x292e23c88fe8c1f 0x34c5068a1304c1) (w 0x293647085e69427 0x25e2527c559062a 0x19841f64a51862a 0x1b2c48e82548cc3)) (q (w 0x294e1ea8412923b 0x129a458c8b103cd 0x1c7c38e4a558bea 0x295e23c88fc8e3b) (w 0x290a52cc5530bd1 0x29763ff8a5b887e 0xc0c1fe809d0019 0x1bf44bd87ef144e))) (q (q (w 0xc2c2e887470e6a 0x235c3fb84130a5e 0x10fc52e87fb0bf2 0x129c3ff876b0f42) (w 0x25ac045808700a2 0x156450b4a5f87aa 0x179c4ff83510aa6 0x1d4436c874f0852)) (q (w 0x14bc23c85d10e82 0x1442fc87f70aa2 0x1d3e1e587ff009e 0x1f9c3a78a4b0ff5) (w 0x129c3f5843f14be 0x1d3e4b5808b010e 0x14a42cf856d0fe5 0x285e04580890a46)))))) (q (q (q (q (q (w 0x1c9250cc5531431 0x24062d485e71202 0x1d3a52fc8c50da9 0xd9450c474f88d2) (w 0x1fec47c806d00a2 0x17dc52a85d90fee 0x1443a78475094e 0x25ac0458087009a)) (q (w 0xcc223ac45906cb 0xbec1fa474f85f6 0x29562a9851a9433 0x2986256852f136d) (w 0x1fca531c0a50269 0x15642ab87ef097a 0x299e28b82a094cb 0x27c2534c52f0b0d))) (q (q (w 0x22c428d49f18146 0x1a7c34448b18b62 0x29ae34182608d13 0xa8c4994a6d8e8e) (w 0x29c622a836494df 0x25ea52ec47514b9 0x26a230cc52f0c32 0x15444584a7394da)) (q (w 0x154c2ab8a650fe6 0x13c3b587a100a2 0x13e3fb83db00d6 0x1fdc0278a370bd1) (w 0x21c21f84a70bf2 0x1fec1b287ff0116 0x13e4b587e714ba 0x192228bc5170879)))) (q (q (q (w 0x116402745518e6a 0x1cd4378404f86ca 0x1d442ab88f28c93 0x10fc2e887411163) (w 0x11d43ff87f70a4e 0x11543f148f38fe6 0x297612485b0946f 0x23ce2e185f911e5)) (q (w 0x1bc426482fb146d 0x10fc2e887470e6a 0x149425787ff06ca 0x1f8c1e1891e946f) (w 0x12bc2928a3708be 0x13b427987f70fbe 0xd9421f87f311e6 0x223c36347f3809e))) (q (q (w 0xf0c447c2fb07da 0x1ffc29784550fc6 0x13cc3fb87df08ea 0xd94027843f09da) (w 0x12f419484e291e7 0x1b1e39a86c6946f 0x1fdc447c52f111d 0x10fc1978a370ada)) (q (w 0x23cc20187a100da 0x1ffc22a87e30786 0x13c3f9836508b2 0x1f7c183834e8f43) (w 0x1dac02884550f42 0x23cc1b2808b010a 0x10fc18a861880a3 0x1443f787f7009e))))) (q (q (q (q (w 0xbb437884c88f43 0xc2c3a383490e6a 0x12b429786190ba2 0x17e43fb87a10fbe) (w 0x1fbc0458085087e 0x22c04384a700a2 0x2902028c7ff12d6 0x11d40284619895a)) (q (w 0x1fdc2778a1680a3 0x1f7c3a185d10a5e 0x198439882fb0e8a 0x11543f183c30b6a) (w 0x1fec0278365087e 0x1fbc23a87ff00a2 0x6c00f83fe80a3 0x16a450884088de3))) (q (q (w 0x6c0ae895a8f43 0x136437984c88fe7 0x230646087268de7 0x1362316c73d0c59) (w 0x23ce18a85a9125a 0x24b625684af10e1 0x236a508c1810835 0xfea460c2fb1182)) (q (w 0x7c1fe4a1787aa 0x1bac3944a378036 0xf141f686cb11b6 0x236e017896c8d97) (w 0x247a391c7230b51 0xaac41a491f895a 0x16402d82c492db 0x29961c684089483)))) (q (q (q (w 0x11b6236846f00b9 0x29d6239847100b9 0xca41ce83a90b3d 0x1bf64ac86fc94ef) (w 0x17aa4acca3b0bd1 0x1d41684a3b8906 0x233c02e42d185a6 0xb4e21a821302a6)) (q (w 0xf5c22f85e11346 0x16402b854e94f3 0x29f60dd826e94f7 0x28aa352c73d0d49) (w 0x16c2a640a7814e 0x54c457454b8a96 0x136a2a6c2a10532 0x14fc28c48af895a))) (q (q (w 0x29fe1e5884e9457 0x172a540c55f0bcd 0xee42504a8389fe 0x1d143a185d2950b) (w 0x2a1e4b185d28e87 0xd3a544c55910a1 0x14944294a8b806e 0x2a3e0558254951b)) (q (w 0xa62548c21b04bd 0x180400346ad8d5a 0x2a4e29385d28c03 0x132254ac9510e35) (w 0xf2c2044a978b4e 0x1b9c3144a9988f2 0x52c12a46298096 0x2a7625e84ea9537)))))))) (q (q (q (q (q (q (q (w 0x19a54fc22304bd 0x150402e462d8c5a 0x1d0c3984aa18a7e 0x1c163a287048e87) (w 0x94c33bc7350ced 0x2a9601b81129547 0xd1a3a1c7430b71 0x1c7c3844aa7864a)) (q (w 0x1c7e1ed84128e13 0xb2a554c32709d5 0x80412342cb80b6 0xb2600f82c88403) (w 0x6a2555c37d06cd 0x7c1844aad803a 0xc0e00f83028613 0x91a183c01f060d))) (q (q (w 0x6c06342478112 0x3ce01680f2818f 0x3ba078c02d01e1 0xc446840ef805a) (w 0xe6015803891a3 0x3120cbc087032d 0x6c06140c58036 0xefe04583be8187)) (q (w 0xcaa182c01f0609 0xc4194432b8062 0xcb6018832c8653 0x280a4cdc01f1335) (w 0x2241004a0389ea 0x6a610181a88113 0xeca01ac0110069 0x4401942018106)))) (q (q (q (w 0x80e04183b08067 0xc7217fc01705fd 0xa418f431d8052 0xc6e014831a863f) (w 0x6d20d9c0270365 0x9406d41b5804e 0x2ee00980ba81b7 0x9020c7c07f031d)) (q (w 0x9406c42418102 0xec613f8a8281b3 0x29121d9c55512b9 0xf7c4f8495d87be) (w 0x29e05280a693e3 0x2252522c03114ed 0x12b43794895804e 0x230625788c08de7))) (q (q (w 0x1a302c605000d 0x182c00346078c0e 0x182e313804a800f 0x12a312c6250095) (w 0x18cc033404b8c56 0x19e31a80668c4f 0x5c204dc6390135 0x1aec1bd41718cae)) (q (w 0x18ae39385a886f7 0x16a2319c7250b51 0x1cac2d446358e52 0x18e637586d68b53) (w 0x26a32bc6eb0db9 0x1a7c326409b8dd6 0x1a4e34f86928c9b 0x1a3234fc7510db1))))) (q (q (q (q (w 0x1d1436d468d8e8a 0xdee3a2837a8d77 0x18ca36bc7450e45 0x1cf432e46338e6a) (w 0x199639f86648cbb 0x1b7a35bc73f0d6d 0x1cb430f46d98e7e 0x18ee396863a8c3f)) (q (w 0x1812320c72d0c81 0x1c4430346058e5a 0x182e388860a8c0f 0x1ae2313c7110c4d) (w 0x1b9c00346b98dce 0x19e3738066800f 0x32025c6950095 0x1cc006402d805a))) (q (q (w 0x1a563af800c80e7 0x32010c0210019 0xbc006402b8056 0xc6018800c805f) (w 0x32037c06f0019 0x1e7c006407180e2 0x1b763de800c8db7 0x3236fc7ad0019)) (q (w 0x1e9400646e78f82 0x1c463d8800c8dd7 0x32391c7c50019 0x1f4400647258f9a) (w 0x1ca63d4800c8e4f 0x32395c7b50019 0x1f24006472d8f72 0x2e005807a801b)))) (q (q (q (w 0xd203dc76300f5 0x8c01940358046 0xd603e80348067 0xe2019c07d0065) (w 0x89404440398032 0x6a600e81a88113 0x82112c00f0d29 0x6401540218ec2)) (q (w 0x1a563b486da8057 0x1b7203dc76b00f5 0x1ddc36f46db8f0e 0x1b7e3c586e68dbb) (w 0x1c42373c76f0dd5 0x1e3c39146eb8ef6 0x1c8e3cb87248e23 0x1ca2392c79b0e4d))) (q (q (w 0x1dfc39547278ee6 0x1cae3c1872c8e53 0x1482006c7930019 0xfda396c519040e) (w 0xf5c1b084310606 0xc401784ea8863 0x1cf602c81348e6b 0x9c239fc88d0ba5)) (q (w 0x57c1fb474581d6 0x34c40f475187fa 0x14a443c475f9016 0x12bc26447638a5e) (w 0x13223c3c7110ed7 0x1e7e496879b8a52 0x143a3d2c17f0269 0xb420b45558aaa)))))) (q (q (q (q (q (w 0x14a441147a98062 0x1ec60f0851c8f5b 0x1ed636b84ad10b9 0x21423dcc4ad0dad) (w 0xbf41f647bd895a 0x1f1629185dc8f83 0x17ac3e4c6d70ea5 0x1f463a985ea8f9b)) (q (w 0x1b6a53bc6410c61 0x171a3f5c7eb0016 0x13cc2e14a8384fa 0x18ee31d8624955f) (w 0x18f2558c11d1151 0x1b5a303c0bb0c0e 0xea4194463d895e 0xf4408d88929567))) (q (q (w 0x3941384ab587a6 0x2ae62af8960956f 0x1b5a55dc2a504a9 0x2afe25c8abd87a2) (w 0x22b2560c0e50829 0x1c3a561c7ed0f7e 0x1812387c53b0096 0x32446b4ac587a6)) (q (w 0xf242fe4ac788ee 0xfa42664ac9878e 0x1a4c3ad43e98b4e 0x2b362ab85e89597) (w 0x1f02567c56d09c5 0x117c1fd4ad18882 0x27c3d24ad387ae 0x57402e88cf0876)))) (q (q (q (w 0xf5c3788a7915a6 0x117c2f085dd0426 0x2b561d18aaa94f3 0x10da56bc5430bbd) (w 0xb4e2f085dd05a6 0xba317c2210c5d 0x2e412a4ad98016 0x18ca56ec2ad15b7)) (q (w 0xf0c2054adf8786 0x25964b2825495c3 0x12e61e384b90c65 0x77a571c4af10bd) (w 0x134232ac1210caa 0x2c41f84ae585f6 0x2ba61e0872095cf 0x98454f8a7701b1))) (q (q (w 0xf1c17883ec94ef 0x2bae08a828685e3 0x2bb62f184370546 0xfd456482fd0c41) (w 0x16e439889111356 0x2bc608a843695df 0x2b62579c4af10f5 0x3244954af5864e)) (q (w 0x1d4c495c2610bd6 0xf243004af78d02 0x12cc46c4af9878e 0x1884178860091b3) (w 0x2bf625688de95f7 0xcd257fc4ef12dd 0x2d40804b0185f6 0x2c160648a209607))))) (q (q (q (q (w 0x2242583c2fd1159 0x260a57dc62d15f6 0x251a584c48111c2 0x231431549478902) (w 0xf2405883ee9617 0x2c3e1ed8ac0961b 0x3f2285c50b03bd 0x600980110002)) (q (w 0x285a008c50903bd 0x157c43a4b118156 0x23c1e7840a9627 0x2ee31d80ba962b) (w 0x18ee227860b0dc1 0x48258bc6770d1d 0x2540904b198ca2 0x156442a4b1b82d6))) (q (q (w 0x14e42e94b1d90a2 0x174c0f98284963f 0xab44e042b18562 0x2c861bc86229383) (w 0x18ba156c2ad1535 0xa1c14280b102da 0x27c061462f84aa 0x6f42754a9b82a2)) (q (w 0x2c96313865a9647 0x10ba593c17f0875 0x16c21b6c42b06da 0x10d2594c3df0496) (w 0xe841b34b27964e 0x285c54d89a29657 0x2cbe19e8302965b 0x18ca598c0910515)))) (q (q (q (w 0xf0c2044b33895a 0x2cde4868af6966b 0x10ea446c88d04a9 0x19dc12a4b3986fa) (w 0x460d080109677 0xfda0d0cb25031d 0x2a6c1ff4b2587aa 0x2cfe1be8302967b)) (q (w 0x12c3604b4187ee 0x1b5a5a2c2031687 0x942064b47896a 0x11a42f04b498052) (w 0x21c04584a69697 0x2d3e2348a16969b 0x21c045896b0951 0x1dfc234840092d7))) (q (q (w 0x2d325a8c01b003e 0xbec4ea496b92d6 0x2d4e2ae85e8969b 0x2d5604180810b19) (w 0x2d5e4ea898113fd 0x2d66247848d15b1 0xca25adc6bd0405 0x18dc2424b5d8742)) (q (w 0xf5c22a83fa8c6f 0xff42338b2e96bf 0x84c1624b2f942e 0x17742f0815916c3) (w 0xefa5b1c4590946 0xe7c1c185c30686 0x11a420084a90946 0x364130439f8bea))))))) (q (q (q (q (q (q (w 0x2d9e11e82da96cb 0xfc45b4c6150c69 0x2db6349874c96d7 0x1d5414285050bd1) (w 0x8844484b6f8d1e 0x2dc07e4b7182da 0x2dd60a0863a96e7 0x293247ac8f50e81)) (q (w 0x77a526c55b0622 0x9520f7c19b03de 0x2dc465c5b91196 0x2de60f7828496ef) (w 0x2dee234845510dd 0x21925bec5f70bc1 0x2740614b7f948e 0x2e0e1e2842a9703))) (q (q (w 0xcaa5c2c2ed07ed 0x2e2620b8b87874e 0x2e2e00d801f0801 0x260a5c6c56d09c9) (w 0xc045924b8f88fa 0x2e4e15b8aa29723 0x73a5cac0ad04a9 0x3ba5cbc1bb04f6)) (q (w 0x17fc3a94b9982f6 0x17a45cdc52f0bff 0x12cc36b4b9d8ab2 0x2c7e15e8b1e973f) (w 0x229a567c4bd159d 0x12cc31948a7834a 0x288e51184c89743 0xe7a5d1c36b05fd)))) (q (q (q (w 0x65a1cfc15902ba 0x5e624f84a902f2 0x84c1cf805d070a 0xe7e23485dd0bc2) (w 0x2a6c21b84310875 0x10c61eb8b5f08aa 0x13225d2ca6d1131 0x2e1625585ab170a)) (q (w 0x161a5d3c1730941 0x8141504a95952a 0x22ec3404ba98536 0xa7a5d5c2611177) (w 0x1b5c3404bad840e 0x2ec632484c8975f 0xef42544bb38e8e 0x2ede48e83f0976b))) (q (q (w 0x2eee1e18bb9816e 0xb04161838900b9 0x29e422f85e10bba 0x1741c485dc977b) (w 0x2ebc1304bbf94ea 0xb041618bbe975f 0x1b0c4518260977f 0xc5c18c88929783)) (q (w 0x2f0e27c834e862f 0x2f162068a5f09b9 0x28da4f9c1a713e5 0x9241624bc78b5e) (w 0x2f2e1d1843a9793 0x2f3617e82f51151 0x13fc2e44bcf8172 0x2f4e23c85ea97a3))))) (q (q (q (q (w 0xfb43618bd591de 0x2422c86db05f6 0x1e0c234877f0786 0x257c3754bd7887e) (w 0x2f5e2fa800917ae 0x1b9c5ecc4791425 0x2413d827f0ee6 0x1bc43bf87830786)) (q (w 0x2f225edcbd70b5e 0x1b6a5e4c05500a6 0x2f241278bdb0522 0x242fa8bd70bc2) (w 0x2dc5008a0c849f 0x9fc3b742918786 0x93c23b82911403 0x1dfc3c18bc90ee6))) (q (q (w 0x178415185af0de2 0x17d42e385f517ae 0x1bc65ce86de849f 0x17242fc800d09ea) (w 0x2412787250b8e 0xadc3924bc984fe 0x174a5ebc009049e 0x1cfc12a4bdb8e8e)) (q (w 0x1c942978bd70e7f 0x2f2437380b7049e 0x93e0048bc70efe 0x1e4c5e4c5f90df1) (w 0x9fc2e4424f849e 0x12c425988a897af 0x2f7e2d383f097bb 0x121c21b8b990829)))) (q (q (q (w 0x10fc22186db17c3 0x9fc13d83f517c7 0x2f1c3bf85af0012 0x2f8c4d44be5849e) (w 0xadc12a86770e8e 0x16bc004827f04f6 0x93e1278bc70efe 0x172412780b71401)) (q (w 0x32127cbc70efe 0x298436f46f18de2 0x185405b8be49403 0x298413f86f50dce) (w 0x2f1c3bf82fb0dbe 0x13ec27a8009001a 0x1e2a530c5c7049e 0x17e40068b9d09ea))) (q (q (w 0x93c5308be38012 0x298427f86ea94c3 0x171a127c009049e 0x25341fa4a6184fe) (w 0x1bdc30a867d04aa 0x24741fa46f58dea 0x17742ef843f0546 0x2dc37a84c90a46)) (q (w 0x1b7c2568a610dce 0x24127872509ea 0x1dec5e3877f05f6 0x2bda37ac5c309fe) (w 0x89c123494d9222 0x6400e81cf03a6 0x17d437a422780aa 0x93e004824f0e4a)))))) (q (q (q (q (q (w 0x1bd625884b30bf9 0x93c5f2c8ff0e45 0x6240854be78012 0x98416e80c90217) (w 0x1cbc39d88a30c2e 0x1c8c00d80190b72 0x2bea5f4c009049e 0x8840b6862f0842)) (q (w 0xb6c058819b03ea 0xa1c2f485eb129e 0x9541298add050a 0x19d434688ef0c2e) (w 0x1cc4397873b1222 0x1da43b0800f0b72 0x7d6004824f0e46 0x2fa439382490eee))) (q (q (w 0x93c3918b770ede 0x2bfc3c544218012 0x270c375872b0aa6 0x23bc4db83c30bd2) (w 0x1cc439786ef0dae 0x16dc00484af0b5a 0x177c291853d0f1e 0x108415182b70e4a)) (q (w 0x1086004824f0e46 0x93c57dc5b50e45 0x2f1c3944be98012 0xfb2210c0090842) (w 0x130648886d70982 0x95a57fc56d15fd 0x13141f843eb87d6 0x243426085d097d7)))) (q (q (q (w 0x101c20d872a8983 0x9842f780c908ee 0x228c47780090b5e 0x154c47b44078616) (w 0x1c8c5f7c5b717db 0x1dca5f8c009049e 0x9a60d5826904be 0x1b9c06989290e55)) (q (w 0x16bc00d8019021a 0xb840c480c90012 0x7413081cd0476 0x1cec30b88ef0032) (w 0x2fa439788a304d2 0xf143174bf38842 0x17ac4a786d715ba 0x2f1c15285e90efe))) (q (q (w 0x2fcc39382490eee 0x1d8427286df095a 0x19d45f885ad0ed2 0x9a447787310d1a) (w 0x245f4872f1146 0x9e43b742698842 0xa943bf8b7717e7 0x1c8c1248777178e)) (q (w 0x101a127c009049e 0x16841d6833109ae 0xbec25684c90a46 0x13c43bf877b0dbe) (w 0x245e381c709fa 0x97c3b98bf10842 0x1bbc134824f0ee6 0x228c39b86af0e62))))) (q (q (q (q (w 0x71e2108be90e5e 0x1b6c394845f07fd 0x6c00483cb0786 0x146a127c5af003e) (w 0x2a7c2f4426983ca 0x112c3118b70880f 0xa1c14282dd028e 0x17a449c82b1129e)) (q (w 0x1da43b0800f0556 0x88c0fe88ac8843 0x112c2f4894f02ce 0x97c12982dd028e) (w 0xadc4d4889904c2 0x108436e82490ee6 0x243b48761001e 0x1cc43468675121a))) (q (q (w 0x185c39788a311de 0x10865f38be90e76 0x242108a370e51 0xacc12944218b5e) (w 0xa940fa44d7834e 0x10842fb872483eb 0x1caa0e3c009038e 0x1cec5f445a1882a)) (q (w 0x2fc64528be896e3 0x2fa439788ef1251 0x35439580c90b5e 0x2dc2494cbf10012) (w 0x1dfc05882550cfa 0x7c00d82a507fa 0x1c9c12487770b5e 0x174a494c0091252)))) (q (q (q (w 0x12045264b718556 0x242108724949b 0x8f454f85888843 0x2f9e23b8be697e3) (w 0x3411f82b305b5 0x2fa439d8617038e 0x13dc0e64bf58012 0x85c0d882470f16)) (q (w 0x6ac02a8019003a 0x2406b85a097ef 0x10525fcc0c90b5e 0x5244fc4bfb8b5e) (w 0x50c4fc4bfd829a 0x2ffe5fe82dd028e 0x30061b783711409 0x1884316838f14c9))) (q (q (w 0x3c1278bff1802 0x244421087690ec2 0x1cec30b86cf0e62 0x2fe45e3877f17ea) (w 0x2fa439788a304c2 0x3242d785a117ce 0x2fa439788a304c2 0x2822127cbe70012)) (q (w 0x1794310843f1592 0xdcc3bd82a3028a 0x2fdc17082db0a46 0x93c11e8bf1035a) (w 0x343b48761001e 0x1cc44888421038e 0x1cec30b87370e3a 0x2fa439788a304be))))))))) (q (q (q (q (q (q (q (q (w 0x245e3877f17ea 0x8f454f858c835b 0x71c2ad800c849f 0x23dc5f444218012) (w 0x3c310862d0842 0x2fe45fa87690ec2 0x6b41278be704c2 0x1cdc38e872f1146)) (q (w 0x240e3800d17d2 0x71c298800c8b43 0x23644ee48f78012 0x24a43b0800f13bb) (w 0x161c210889111ee 0x1bbc3b4876111ee 0x2fe45e3877f0e62 0x6b41278be704c2))) (q (q (w 0x1cdc38e872f1146 0x240e3800d17d2 0xb840a282da835b 0x2ffc5fd872a838f) (w 0x2f1c3bf81ad0b42 0x1cec30b87311222 0x228c13080c917ce 0x6b60048be90e5e)) (q (w 0x93e2ad84810bdd 0x1b6c210c3c507dd 0x1686004843f08b2 0x1dfc12481f50eed) (w 0x240d68727178e 0x7d601a80fc835b 0xd623bbc4af1115 0x112c2e8435985ce)))) (q (q (q (w 0x24a61ea8a3691ef 0x11e434386391419 0xfc426286d69413 0xffa506c911078a) (w 0x299622f8a3787ae 0x7c00c83bd069d 0x2f9e0678260978f 0x17aa5f4c3750ba1)) (q (w 0x18b25fac26102de 0x10fc2ea4bf78ac6 0x1bc627986f097f3 0x19f42648a2d04a9) (w 0xfd436486cd117e 0x1dec36f82fb095a 0x170c05b84ff09ea 0x28b600485f516a2))) (q (q (w 0x13d40068a010ef5 0x242e184fb09fe 0x1e4c27c8bc69403 0x2450c86eb147e) (w 0x19ec33b86150e8e 0x1c9415b80b704aa 0x1322516c009145a 0x1dec25682fb0f8a)) (q (w 0x170c27a84ff0dbe 0x19e445f80090bea 0x17e444d800c8f8b 0x1d1c3e287251402) (w 0x2433c8677117e 0x24a43bf8a2d087e 0x1c942fa85e08f8b 0x280600482a3056e))))) (q (q (q (q (w 0x2dc50087c504a9 0x24a43bf8a2d087e 0x1dfc05b8baa8f8b 0x34c00f801b0802) (w 0xadc3b987c50f06 0x2dc48e89b89253 0x24a421f8a72923b 0x1dcc3e2878301a6)) (q (w 0x1682494c0090e4a 0x1dcc0698a011782 0x1e0c4948b51016e 0x62425145a18f8a) (w 0x10fc33d864b01f6 0xa4448e825508ee 0x17d45a880b70b42 0x1f143c180d31252))) (q (q (w 0x1d1c4d445a18ee6 0x26a23e2c2550cee 0xf545a78725166e 0x2400d84790e56) (w 0x16845f2491d8ee6 0xfe248ec91d0012 0x1b6c1eb892988aa 0x2400f801b123a)) (q (w 0x280615b8b76923b 0xf041e18be10e55 0x116405b80f51356 0x24743bf8a010e4a) (w 0x28b600485a10e46 0x28b436d83c51355 0x1c8c48e877f016e 0x229236dc0090b42)))) (q (q (q (w 0x1e0c452c5b901a6 0x2ddc3948a17123b 0x18da516c01b0012 0x1d845e0c5eb129e) (w 0x2dc12b8a0d0ed2 0x34c3958a170efe 0x228c5f8826117ce 0x1cbc33a871d11de)) (q (w 0x342db87310e6e 0x17842f285f70a46 0x10fc51682a30036 0x1dcc2d087230db6) (w 0xf541fc4a2d8012 0x1ca448e801f0036 0x1c8c51687251402 0x1b6c21f80090b42))) (q (q (w 0x13d42e443f98ee6 0x44c0ba80f28b43 0x6c00c8009021e 0x290c13f87968db7) (w 0x100c36d8b8b087e 0x2d4439283f90ede 0xb7248ec00907c6 0x3241304a2d8312)) (q (w 0x4325fdc77317c3 0x1c9415b8bfb145a 0x1dbc00d80190012 0x185c39788a307f2) (w 0x188a516c5b90e76 0x148c127889113ba 0x11642fb85e5001a 0xa7c09b89dd93ea)))))) (q (q (q (q (q (w 0x3c00482d7045e 0x6b43b4876100a6 0x1454566878e9807 0x126c21a85e5001a) (w 0x4dc4fa84590bee 0x2a44601829b0532 0xb8415980d501ae 0x2416e826117fe)) (q (w 0x1dfc3b981ad00a6 0x1dbc0c98189123a 0xa8c16e405387f2 0x26fc36e818900a6) (w 0x432029c0090312 0x185c516805317f6 0x1bbc48888ef1146 0x16e4398872f0e76))) (q (q (w 0xfe43b7801b0032 0x1c92029c0090e46 0xadc1598a9113ba 0x62416e82e10546) (w 0x32406a80d7021a 0x228c30b826117fe 0x1cec377891111de 0xf842dc87310e5e)) (q (w 0x6c00c800f00a6 0xfe43b787690ec2 0x2439187730806 0x1022029c91d0efe) (w 0x2b6a09bc4810622 0x7a414f43e1856a 0x1e3e15b82da8813 0x1b6a48ec4790c21)))) (q (q (q (w 0x1dbc029840304fe 0x11e4518405387f2 0x8dc16b46db8886 0x28b632f81b493bb) (w 0x2fd426a8631033e 0x228c2f4894f04be 0x1cc439786d711de 0x16dc56dc7690ec2)) (q (w 0x1dbc10b827f0e46 0x2fee004877307f2 0x2413f860f0e45 0x10fc3bd83f90ede) (w 0x1ec1ce8321093e 0x10640c983c117f6 0x64086810f082a 0x24029872b0036))) (q (q (w 0x1ee1fc876f16a2 0x1dbc2db8a610f2d 0x984344873b07f2 0x1ee3b9807b0192) (w 0x2a4420a83c115b5 0x324086818905c2 0x1cec451861704c2 0x17d439185b70e5e)) (q (w 0x1cac00d801900f6 0xfe43b7800900a6 0x252c16e407b8ee6 0x3240868189092e) (w 0x1d6c341861704c2 0x6c00c85eb0eaa 0x11dc3b983f90ede 0x2c14086449780f6))))) (q (q (q (q (w 0x11dc24b849b0bd6 0x1dcc00d801900f6 0x22b203dc3f90ede 0xde40a3821d02d2) (w 0x17ac2f4894f03fa 0x26a4129878f05ba 0x19d434d87551132 0x3c3408683121a)) (q (w 0x125e15b87690ec2 0x253c5fa808f14ed 0x19dc47782550bd2 0x62416e869b0d2e) (w 0x125c13080c9021a 0x1da43b0801b0032 0xfe43b780530ee6 0x2403d8725056e))) (q (q (w 0x1ee1cb84d880a7 0x1c921cbc1e50541 0x6e427443f99352 0xacc4e78252892f) (w 0xf1422183ee8c1f 0x252e22185d48ee7 0x273e17d8bdf136d 0x802454c08f1151)) (q (w 0x2a4619c8335071a 0xb6a56dc3c90dad 0x6641294b058436 0x2fee114824697bf) (w 0x1462601c1690bd5 0x722602c4350756 0x301e0dd8a7d17f6 0xb7a206c3c30819)))) (q (q (q (w 0x6c00c826d0216 0x13d45cb401b80a6 0x14c00c801d0217 0x2e5e2fa85dc84db) (w 0x1e0c1e183151789 0x9bc06480e50356 0x12b402981ad04e2 0x10fc5a883f88f07)) (q (w 0x16d4398890d1716 0x102a1fcc00907c6 0xfe43914b8b88f2 0x17225e2c00907f3) (w 0xf8c5a8872517c6 0x2f165e285c70012 0x345ce826d0f15 0x2f8e00485c70bf2))) (q (q (w 0x245f189270e49 0x6400e8c06924f 0x2f8e02981ad00aa 0x724603c1ab12e9) (w 0x15400c801d17f6 0x2f8c36f8737118a 0x9ba02ac0090b02 0x2f8c36f8055180e)) (q (w 0x1cdc4628053035a 0x2449387230b7e 0xf8431040558b02 0xfc41fa8ac906f2) (w 0x24443b48761001e 0xc3c19a41ad8cea 0x188430e85fd0066 0x1da43b0800f0c46))))))) (q (q (q (q (q (q (w 0x17f430d80328393 0xdcc1bc82f10672 0x2c405b80b90392 0x237c0fe81a5035a) (w 0x1b7c17d84ad0992 0x1e4c27e84f10ef6 0x1dfc3b0800f00aa 0x1cc448886ef178a)) (q (w 0x1c8c2df87370d5e 0x80202ac009124e 0x8ec16d41c98dd2 0x1dbc00d878285e3) (w 0x69c0d680b704a2 0x12b44db88df034a 0x6ec0e986df0476 0x1cec3778617039e))) (q (q (w 0x7417d85bf0e62 0x2f143bf80530032 0x15400489270e46 0x6c5e386ea8037) (w 0x15411380550012 0x7611d859e8037 0x17aa02ac3cb1715 0x11242ea41d388fe)) (q (w 0x11ec57042278576 0x10fc4d4476f81a2 0xf2c23c89ae8ef7 0x6c13d83f88f07) (w 0x96a1fcc00900a6 0x7d2493c2b3034e 0x188c2fe861d019a 0x1da43b0800f0c42)))) (q (q (q (w 0x1b84506845283eb 0x1da400782fd0c16 0x28340d684c8941b 0x1d8400781a515de) (w 0x280437784ad0ed2 0x19d405b892707c2 0xfe43bf85b50e62 0x9ec39182790dce)) (q (w 0x95c00480530036 0x19d41fc877f016e 0x1c8c37385b50e62 0x14c004827b04f2) (w 0x6b454b400f8036 0x6b648886ef07e2 0x13dc39583250695 0xbec17a86eb03ea))) (q (q (w 0xf840d281ad05fa 0x64004867504ae 0x2bea00cc0b7003e 0x24029801b04f6) (w 0x1ce43258018803f 0x3c3c5801f0e62 0x6b62fa85c28033 0x249c33a8731003d)) (q (w 0x25ca00cc0b70032 0x15b425e801f89e2 0x14a43c9871103eb 0xfe602980090a5e) (w 0x1ccc2df826d0f2d 0x2262136c00f0f16 0x1e2c1fc826d0e8e 0x2d44392400f801e))))) (q (q (q (q (w 0x260048019001e 0x3c2007c47913fd 0xae42e9401982f6 0xfe61de859e84db) (w 0x9a625e857904d1 0x1bbc47583e90dad 0x6c0048bf287d3 0x13ec2e5400980a6)) (q (w 0x34c07d401b84f6 0x3ee0d2825680a7 0x1d8617e82f5114d 0x17ba2ebc2b70bad) (w 0x1cd436f47698906 0x1dfe00485530ab2 0x91a3c5c1530269 0x11e42f3420b8416))) (q (q (w 0x1e4e48a89d4848f 0x22ca3cbc3890605 0x242a148a78012 0x176004805c8a87) (w 0x256a459c0091169 0x244d048b58012 0x256e0048aa091d7 0x11b22a6c0090a99)) (q (w 0x2453a446d8012 0x1ea600487a89343 0xc239ac0090e69 0x2401740318012) (w 0x1ce0048072805f 0x1ba016c0090059 0x24038406f8012 0x28360048ad880e3)))) (q (q (q (w 0xb4a53ac00915e9 0x241cf42d38012 0x2a860048ad6873f 0x2efa56bc00916b1) (w 0x245de4ad98012 0x2b8611f88ac8013 0x2bbe3ea800b0dcd 0x2bd61eb8bcb1345)) (q (w 0x17a412f8553131d 0x5c00a84d0931f 0x300c10e889095f7 0x1c9a5a8c5e9129e) (w 0x27a2393c7d90016 0x6e42724b598a6e 0x127a5dec4f11717 0xb0c45a4bbf877a))) (q (q (w 0x177a5e2c5e10bba 0x11bc23688b50582 0xf445624bc5978a 0x2f1e292850e958b) (w 0x1fda5e5c27b0b89 0x24942504be3973a 0x301e2ac85ee97e7 0x2fca604c32d0699)) (q (w 0x1cbc477808b010e 0x1f7c196834897e7 0xf0c1f682ed05f6 0x10fc1b284550fc6) (w 0x100c045808500da 0x2fcc398891109a6 0x11dc250432d8b6a 0x23fc045808706cb)))))) (q (q (q (q (q (w 0x146196805117e7 0x44c088809d01e5 0xcb6477894481e7 0xf2c4a2c7c917a5) (w 0x1b5c34088bc9817 0x303e099843a981b 0x30462fa8b9d0ffd 0x174237fc3c30dfd)) (q (w 0x14a42654c138886 0x21c04584a0982b 0x3066099829e982f 0xb6a60dc53d13c5) (w 0x148c2c185e50546 0x307e0fc82da983b 0x2892490c0b71241 0xd9447f4beb97d6))) (q (q (w 0x1fec04384750116 0x305a1b2c96b0bea 0x1f7a23aca1b009e 0x30443f78a27111e) (w 0x1ffc4b585f90fee 0x1fac22183c506ca 0x11d43fd84a1090e 0x1a403687e7009e)) (q (w 0x1ffc045808700d6 0x15a42f4404f86ca 0x1ae1ef88c280d3 0x1b636788ef128d) (w 0x102e06884830815 0x13a12dc0b704b5 0x17e45f1405180a2 0xd943ff80510ff6)))) (q (q (q (w 0x11d450187ee88eb 0x22f223ac0510ff6 0x2dc15b87df9176 0x1ffc23a87d90fcf) (w 0x25ac02787d506ca 0x11d61e18660809f 0x17223eac23d15c1 0x27406247d984fa)) (q (w 0x21402681130222 0x13c1f1827f010e 0x13402887fa809b 0x112c17b83ec809b) (w 0xaec22685d4809f 0x13453887e280a3 0xb72042cbf3009b 0x2e6c2f540c5828e))) (q (q (w 0x2143fd85f90fee 0x1344b584a108ee 0x22c04383650ffe 0x21629e85dc809b) (w 0x1882043c2970b61 0x7dc120408b8a66 0xa5e17e86608227 0x13221b2ca9707d9)) (q (w 0x1f8e39884ad0dde 0x66625981990995 0xd9648886ef06c9 0x223a1a4c9670691) (w 0xadc39f47ef8786 0x1fee35a85ea8fef 0x236a39fc2af0e7d 0x6ec43a47ff809a))))) (q (q (q (q (w 0x13400587349177 0x6605180188e6b 0x2062461c9990e69 0x2c36f488f911e) (w 0x12f438848db809a 0x259e0518b98928f 0x424b5c3a10655 0xb9c5d1401183e6)) (q (w 0xb9e2ba8bbc83e7 0x2f1a4ccc4b513d5 0x1e2456149eb895e 0xc5e01483169407) (w 0x1723b0c0150ec1 0x1d12513c04d02a2 0x14b44f947458496 0x1e7e281879e93e7))) (q (q (w 0x1052506c04d1419 0x8d45064a7181da 0x2a5e0c088d0846b 0x2b0e29185190ec5) (w 0xd2c1a68383060d 0x13400587248697 0x2e661e2893695c3 0x22aa5d1c1b704dd)) (q (w 0x1322455c3c7034a 0x2c0164bbd895a 0x28c09a4bc7809a 0x2fce297883697c7) (w 0xbec608c3150de5 0x1e6e257879a982f 0x2dc2610c90d16e1 0xd4446a4c23945e)))) (q (q (q (w 0x17a44b18b7091ab 0x37606e806e92c7 0x3022552c27f1549 0xeb42cd4c25838a) (w 0x6040544c278a46 0x3a6074806e9853 0x18b2615c4fd0b49 0xcc25f8c62117e2)) (q (w 0xb6a616c3af05f2 0x113a15cc2b9047e 0x188c370889108fe 0x2d640a681fb0c16) (w 0x14a44d685650996 0x65a227c4af13b6 0x12b44db460b82ae 0x5ee0bd8be28dc3))) (q (q (w 0x103a5f1c4f509c9 0x297e18a83b314be 0x30be28e822f03cd 0x1b76026800b0db9) (w 0x147c28c823103cd 0x22be50f88ae83cf 0x5ea077c09d01dd 0x2a5c272415582aa)) (q (w 0x2a5e026827309ce 0x30c602685430a35 0x2ab24aac5f912a9 0x12bc60a420f841e) (w 0x118422e805c982b 0xc4274445d809a 0x11860268a0d0016 0x13a2619cbd310dd)))))))) (q (q (q (q (q (q (q (w 0x30d627785730646 0x30de1e383c91129 0x150a453c04d114d 0x13402e4543809a) (w 0x234602688d080bb 0x22ca01cc04d0071 0x13445a48b3809a 0x23ae02688ea916b)) (q (w 0x256a3f9c04d0fe5 0x1342a6495b809a 0x11b6026846c8a9b 0x2a4d0c04d1341) (w 0x13453a400b809a 0x29e60268a7894eb 0xe7a169c04d05a5 0x134550439f809a))) (q (q (w 0x2b5e0268ad69543 0x2256cc04d15b1 0x1345e24009809a 0x2f1605e83fa809b) (w 0x30e62b785710015 0x307a309c5570c25 0x253c3894c1f83fe 0x14a438147138bd2)) (q (w 0x132381c4af13b6 0xf64395404d8bee 0xd4c4564c3b87aa 0xb0c160805c987b) (w 0x139455984e6987f 0x3106292885e9567 0x310e430855910b9 0x2f7c0a583791151)))) (q (q (q (w 0x26a444c860f04aa 0x243430b825f04c2 0x1d4c3ad86770d06 0x22a615b85e90eaa) (w 0x13fc622c27b0b91 0x2d440a38b20988f 0xb7444c89a903f2 0x1a6c3a387550f1e)) (q (w 0x12dc45441f9856e 0xd8402e48a989aa 0x268c590c4350256 0x2c8421b4c4987ae) (w 0x16642c982149643 0x312e0dd82728b33 0x167a5fbc56517ed 0xca2626c5710486))) (q (q (w 0xefc2504c4f873a 0x1caa0abc05902ae 0x5640cb4c518016 0xc9c005803098a7) (w 0x15e42bb8bc698ab 0x2c0e0c68b0298af 0xb7262cc3bf0951 0x12541fb4c5b856e)) (q (w 0xff43a880c298bb 0x2dc45b682868187 0x4645584c5f855e 0x31861de84a69563) (w 0x232a631c6091135 0x10ea632c3ff0156 0x319e1eb8af51556 0x2c341fa88ab07d9))))) (q (q (q (q (w 0xe1c25448ab91be 0x158426d4c698706 0xcc4358863489b7 0x97a2b0c3150786) (w 0x7dc31d46b1912a 0x174c2e883af029a 0x1b7a0fbc5890b0e 0x1dfc2ac8557128e)) (q (w 0x251e1a1849e8eff 0x31ae21c828d0bc9 0x10d2636cc3f0bc9 0x26042644c6f8912) (w 0x21ea639c5eb18e3 0x26043cf4b139626 0x21ec43a88831386 0x21ec3cd88829303))) (q (q (w 0xf0c430479b8b6a 0x275443e4c7590aa 0x31de3b184c893ab 0x31dc4eac9d51101) (w 0x31e60a8813498ef 0xb5263dcb9d106d 0x10e263ec07700f2 0x1bb263fc18502fa)) (q (w 0x8bc28d4c8191f6 0x271443b4c83846e 0x286c4c049c590fa 0x204c1e18a12990b) (w 0x14944404a13904e 0x31da643c76310fa 0x24b42f587550c92 0x32265ab888098ef)))) (q (q (q (w 0x322e0c2817d1345 0xc2252fc0d314bd 0x21fa184c3430706 0x1d8c2e94c8d973a) (w 0x32461ef8070991f 0xbb427784f91909 0x9e40874c93860a 0x65c09a817b013e)) (q (w 0xc242fd84a9029e 0xb2421d8305068a 0x13cc63b4c9585a2 0x11dc1768c9518ef) (w 0x324421a8075060a 0x27c63c4c958592 0x10d46498c94813f 0x5ea63cc2c91922))) (q (q (w 0x274c43f4c9382a6 0x192439985b510f6 0x13dc49685eb0eaa 0x8dc18482ed13de) (w 0x10d418284770452 0x274e1648c9118f2 0x13cc053878b0bc9 0x31e403a830513a6)) (q (w 0x29e1648c910876 0x1cf6005873d060d 0xb523c5c3df00e5 0x29e05382c918fe) (w 0x17ac3aa87330f35 0x984413479b9902 0x274e34187330b6e 0x324421d813300e1)))))) (q (q (q (q (q (w 0x1e7a4f7c0a70592 0x1c4427785b5119a 0x1ac18287250e46 0x11dc3cd479f85da) (w 0x1e7e176879f0f37 0x1c8c38887930019 0x3263cc06b119b 0x2c640c71116ae)) (q (w 0x31e423b8c918912 0xb2463f82ed0f3e 0x1e7c27c83048f3f 0x1c9263cc0a713de) (w 0x1bc603583050de2 0x11dc1768c770609 0x29c3cf8c790de2 0x1e7e4f186f193de))) (q (q (w 0x31ac23b8c7f1921 0x1bc44f782ed0f3e 0x20da053c0a70592 0x1bc641a88390f26) (w 0x1e7e43e855f10ed 0x2d7a078c0a301e1 0x29c6458c67013e 0xcf619e832893df)) (q (w 0x105452980eb0061 0x12bc2948c7298d7 0x10d2639cae10e22 0x1cc5554c7787ae) (w 0xb342448c7298f3 0xb5a639c47705da 0x17946458c7300e2 0x4cc63c8435051a)))) (q (q (q (w 0x29c1eb89ef18ce 0x201c52f8854814f 0x213440d883d10a2 0x43b649ef90a6) (w 0xc5450f899894bf 0x85402e49999386 0x20e250fc0bf058e 0x15ec39a4c73850e)) (q (w 0x303e1ef8c0e8e6b 0x10d2648c00b0746 0x30ba63cc06b18f2 0x79a3d8c2370f62) (w 0xc1c2d581e780b6 0x1cf6164873d0876 0xeac183805b185d 0x1ec439e878b086a))) (q (q (w 0x287a39ec2c918fe 0x8bc11982730386 0x21d2119c09d0452 0xb4250fc883191a) (w 0x2cec3aa42338466 0x17941518c2f8bd6 0xf5c1fd80ab0466 0xfec04f89a308ee)) (q (w 0x1ec42d6836100e2 0x1cf464583d71906 0x27c1fd4233814e 0x31fe1eb84370f63) (w 0x29c39e8c8b05a9 0xf7c21b42338466 0x147a39ec17d00de 0x10d421c85ab052a))))) (q (q (q (q (w 0x16ac14a843a991b 0x15f264ac5190a3a 0x2f9464bc4f909e6 0x325423b830500e6) (w 0xb246078c8d00e2 0x32646c233014e 0x133429781a30b32 0x23e43914599970a)) (q (w 0x1c40398553192e 0x2efc48a8598970b 0x2e7400684f90e46 0x146c25584bd11b6) (w 0x2cfc2f28ae1170a 0x1c403981e3051a 0x1ac62489a3086a 0xf5c11980a705da))) (q (q (w 0x17ea2cccc8d1916 0xb040bc84ff09fa 0x2f141fd80bf00ba 0xd8459f829f0686) (w 0x1c464a85ad0266 0x29c11b822f1906 0x2e1664683d70466 0x287449f87a918a1)) (q (w 0x12f446d85f10eaa 0xa5428f86eb0956 0x325421d85530756 0x324423b83d7167e) (w 0x11dc5f24bc59916 0x345ce88da9907 0x320c27c84f3192b 0x29c5e280730e4a)))) (q (q (q (w 0x8cc2cc8b851922 0x172053cc8d1916 0xb04161828d1672 0x32341eb80a70bca) (w 0x11544cd80a78466 0x92c05440a7814e 0x5f60c0817d00de 0x2202119c4551335)) (q (w 0x212c43288770766 0x34c40143b390fa 0x270c4284599905e 0xf0c4324b3990a6) (w 0x116c02e4b8590b2 0x322e14a843c978b 0x219441488bd1029 0x326627e8302991b))) (q (q (w 0x102616682490811 0x21e264dc4f90605 0x21c264ec8730abe 0x327664e85590aae) (w 0x25b62ea89ad12d9 0x10d463f80771555 0x32860058134993f 0x10d2651c45f1335)) (q (w 0x329659f8303070e 0x327e21a8c9f0591 0x101436b4ca78466 0xb450682769953) (w 0xbb43cd4cab8016 0x29042f2479b994e 0x1e6c6518303194f 0x27e0bf809e995b))))))) (q (q (q (q (q (q (w 0x16c20bfcc6715a6 0x1e9427784bf014a 0xc1c164843b00b2 0x328c64f8cad02fe) (w 0x2e9c09a417f8f36 0x16464281358872 0xc2416484ef13c6 0xf7c4cd8307060a)) (q (w 0x5fe176817f07ae 0x1e9621a809f0875 0x105c075c0eb0059 0x3216097806e95a7) (w 0x327e642848b1345 0xdf418287a507f5 0x32b61198c9909fa 0x32be20b809d0f51))) (q (q (w 0x79a144c2af0511 0x16ac1eb83070592 0x5fe0bf8cad03cf 0x179a555c3a51555) (w 0x2092638cc9d18e2 0x17ec4a34cad973a 0x9dc13c80f0928f 0x3c665581b704de)) (q (w 0x24b409a847718e1 0xc24164805909ee 0xf7c4cd8307060a 0xbb4643879b07ae) (w 0x24ec40a413582fe 0x32184c86510b2 0x2c57088db0c32 0x32545704619922a)))) (q (q (q (w 0x251c652479b8016 0x13aa48ac17f0466 0x12f42bc851b045a 0x251c0058c82928f) (w 0x24542438489067a 0x8c428f433d826a 0x286c50f49478a32 0x5fe0bf8915067a)) (q (w 0x329421b8343174d 0x8cc0bf833d8916 0xc1a09ac13503ce 0x274016417f994e) (w 0x218c509885683cf 0x3c424d810d11fe 0x11dc24484870bba 0x10ec3d28a6302f6))) (q (q (w 0xb2402c8345086a 0x328c0538307060a 0x2ac617449b826a 0x31fc151847716be) (w 0x4d4651849b0bca 0xcf609a8ca3067a 0xcf41eb8ca302fd 0x52c3304135826a)) (q (w 0x2dc4c9417f9326 0x16bc0178276867b 0x146c038857c8937 0x266e1b18c6e922b) (w 0x284e2458c85086d 0xf6c21b8c930831 0xd8c6024a63890e 0x301606083fa974f))))) (q (q (q (q (w 0x9d2617c0a30059 0x10d2637ca0d178e 0x24e2638c3db090e 0x13fc1824c83945e) (w 0x13fc09a4c93826a 0x1e9659f87a4826b 0x2d7c11983d7026a 0x1bc3cd41359926)) (q (w 0x15f2649c07100e6 0x1cc4a3c519128e 0x328e03488ac992b 0x1c4039806f0c31) (w 0x11dc5ab4ca78e46 0x32ae3888c79001a 0x1cd2549c2b71525 0x32c6038807300de))) (q (q (w 0x32ce1eb84f70609 0x32cc65ac3df1925 0xf5c27e8304996f 0xbb44664cb7996e) (w 0xf7c2d58c9507be 0x13465983d70592 0xc12466c135196e 0x13e465a4c9589e6)) (q (w 0xf5c4668c95060a 0x3202182c8cd172e 0xb24607843508ee 0x2336182813505da) (w 0x250a640c2ed1955 0x32024a1c9ff0aae 0x4d44668c670266 0x16c2466c4f1060a)))) (q (q (q (w 0x26443914c81849a 0x3294607851908ee 0x12f418284f7167e 0x1792466c8cd026a) (w 0xc1409a8b210582 0x1b7c55c87109323 0x11dc56a8c0f0e46 0x2334182813518f2)) (q (w 0x179e64e85e69573 0x326439180710c31 0x26441be83630262 0xbb40358435086e) (w 0x2ae44668305026a 0x32960c180a88c33 0x32ae21d82930a3d 0xa3e126828f1229))) (q (q (w 0x1c8c36f8a330019 0x24546528c90922b 0x78c0f2805d02ba 0x2e9c23b828f0542) (w 0x2f9248accab0866 0x4d464c837d181e 0x299a519c61908ee 0x329a533c5ad0866)) (q (w 0x10cc2f2829b049a 0x29c09a861905da 0x2e9c4a388cd1466 0x23345198ab9060a) (w 0x17946078ca6928f 0x1864176894714ce 0x28cc05381351572 0xdf448a4947919a)))))) (q (q (q (q (q (w 0x15f428e49159956 0x10ec03880730526 0x251c48a8a67181e 0x4d405386191466) (w 0x15f655c88cd060a 0x934649461989f6 0x10cc59f829b09e6 0x12f4043851e8867)) (q (w 0x10cc607843b1926 0x29c09a857d060a 0x325c59f40878c32 0x1cc0f186ad0867) (w 0x1ac21a8b2100e2 0x4d405385e5010e 0x16c2043c57d060a 0x299c59f84f3051e))) (q (q (w 0x4d42be83050746 0x12f464940a7814e 0x29c6078cab051f 0x18640438135060a) (w 0x146a053c57d172e 0xd8c0388433051e 0x2644149837d1936 0x29c0358435086e)) (q (w 0x15f41828135010e 0x1d2438c81f6810f 0x22fc37786eb07c6 0x324c3c384f3192a) (w 0x1c9400685570a4e 0x107438882250d2a 0x13ec56a8c0f05da 0x217c148880e814f)))) (q (q (q (w 0x21c05341f79046 0x15f45cb81350afa 0xc1409a808718f2 0x29e1e189ae810f) (w 0x174a09ac1b70471 0x269a147c5d506f2 0x12bc43e42938cee 0x20941488810860b)) (q (w 0x15ea1d1c85510c2 0x24b45d844338756 0x21e11980868a4f 0x2f122bec45507ed) (w 0x2c391461988ae 0x1ac5d486188d5b 0x93460c47878266 0x212c18a8864919b))) (q (q (w 0x251e22e89a2922b 0xa7a4c8cc9d0bd1 0x2c8421c85af0a2a 0x268e15782848a2b) (w 0xa142f481d514a9 0x10da4d7c68f0eaa 0x37c01641298252 0x5ac04a889481bf)) (q (w 0x20d20b5ca1504c2 0x10d2519c8330abe 0x24344d6843f11aa 0x186424f48d58e0a) (w 0x53e0a7819694ab 0xe541ac4ab982e6 0xbf429b84c8972f 0x11345fe85d4974f))))) (q (q (q (q (w 0x2ec624188910c46 0x2f161768a29010d 0xe2a2bec3d70af9 0x116460d4be586c2) (w 0x22ce4598b209833 0x137260dcac90dad 0x2ef263cc029004e 0x2434377853717d2)) (q (w 0xaec06285d497d3 0x1cec30b8731121a 0xd8422b838a9923 0x1fc170438b8a7e) (w 0xde42644c958102 0x9040b482e0992f 0x188c4a786711122 0x24340288b1f0c52))) (q (q (w 0x1cec30b873117d2 0x16dc39788ef00d2 0x326e043857c9933 0x1ab2624c45d1891) (w 0x1362652c2cf059a 0x7e2653c5670632 0x1e1a655c2530cee 0x322c28e4cb3849a)) (q (w 0xb3435683630ade 0x32cc391451d859e 0x1ca228ec3d70a3a 0x89434a87251932) (w 0xeec1c54c8b8042 0x68c4fd86ea8717 0x29bc64cc215119a 0xcc1b9833894df)))) (q (q (q (w 0x2ddc30d8621196f 0x19d41b286af07c2 0xa8c39887371592 0x32642da81a50cc2) (w 0x212c42c89fb05f6 0x7ac3cc87cf0ffa 0x290e0f1843f1486 0x914521806b1915)) (q (w 0x290e25684770b02 0x2fa4034806d1761 0x1c94394872b163e 0x23bc4878c790d2a) (w 0x1bbc488890d118a 0x16d439887370e5e 0x1ac59083c107b6 0x13f42568a430c32))) (q (q (w 0x169c5374a4388ee 0x1cc4488843f07da 0x1b7a537c1e30b6a 0x9145378bb180d6) (w 0x2144421887705f6 0x29bc30c8bb094df 0x290e23b84fd1486 0x9343c38c290015)) (q (w 0x16dc648863a8f0f 0x29be44c89a90a6e 0x89434a87250c12 0x11540358b2103d6) (w 0xf5c1f18477083a 0x1b8442c46099486 0x1452370c8771096 0x17442e9843f0546)))))))))) (q (q (q (q (w 0x1bbc48686e10a46 0x312409585b50e62 0x1824291854112b6 0x18da304c47709fa) (w 0xcc19c46e182da 0x14ec05b8cb692b7 0x1abc385861b07ea 0x1814564891106ca)) (q (w 0x1cc439b83c9078e 0x27ec2da8661034a 0x212c42c84ad05f6 0x296c3cc87cf10ee) (w 0x140c27e8581087e 0x322c36f470b83d6 0x9cc1684a438b02 0x8540df81c30472))) (q (q (w 0x328461c81e1058e 0x266c0bd812f014a 0x11dc52183df086e 0x1c2c304824500ae) (w 0x239464f87b0814b 0x294097c3d708aa 0x4a2052c60908ee 0x186402e8a4307be)) (q (w 0x29404384770716 0xd845138a368253 0xf5c22e8947086a 0x29404384770252) (w 0x164c23b8a54814b 0x29605285410b2a 0x237c17d825107e9 0x26b42ea884510a6)))) (q (q (w 0x4a63778911121a 0x187435f80331521 0xbec2268b770c46 0x1fc43c6884510a6) (w 0x5ee29485370b9e 0x6fe43b89c910f9 0x70e42889c710a5 0x14a44db89c71085)) (q (w 0x26dc58f817a83c3 0x70c09481e1108a 0x1cdc377890d0d5e 0x16d439789c50e62) (w 0x29449684fd0b02 0x253 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790686725),(3,14942159955973048942596),(4,1153060607526346949),(5,113261375897747),(6,16107323504),(7,1720437187243892823),(8,1342132618984276011),(12,117658147291287),(13,140754200436919),(14,8892402629997261094961),(15,1085498367583994039),(16,1196039),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(25,17716936713),(26,17717329929),(28,13423018121),(37,15089778950057228369924),(38,16980517051),(39,12544348966810664149065),(40,208915598581789),(41,10330568524683647590420),(42,188022595969046),(46,13691617436),(51,14942214005766452543494),(52,25636429871),(53,999920078253678739),(54,227054990278735),(55,1302674),(56,1433746),(57,1695890),(61,13208364209366475989071),(66,1153060609002922204),(67,129758010237125),(68,16107577515),(69,117269973957713831009583108),(77,15827675724707367387155),(79,122608030015637),(82,623994626251482619772136267871),(83,12618036868861838139465),(89,153933574250518),(93,1703910586891928834940339568640004),(97,959382182505414802),(98,175928102060061),(99,116558702772373),(108,10256777031044749778962),(109,10256777044239291965458),(110,10671562903),(111,12282175639),(116,14429708439),(117,14429905047),(119,819742003801809045),(120,64685132263725575643054235),(121,64684320570944889677881480),(125,20669816852),(133,1121523313090527368),(137,1369155863465828398),(148,623994626177682126630632235103),(151,122060489269434),(154,8781505963632073498794),(155,1540278906820091977),(167,88521290506392),(170,121508518387863),(171,72543740522151658665517205),(181,52178486636574304610812633008891363332),(184,15348114425285586403350),(188,1153042464845824152),(190,945860937390481556),(191,544982289659494429),(199,1297054836638056472),(203,88521290514584),(204,195720317820963),(208,193132549993065123368197554182),(212,1400997),(214,16980582632),(217,1324087980348203042),(218,1324114368627269666),(223,1135035764393869433),(227,21475229725),(228,1720559783125852236),(233,25636331551),(243,1237141),(247,1342130966160039973),(249,1459212463790161989),(250,132506923622583),(251,579420622632206799567699222588),(252,1891580564046135300),(256,1513271052884099148),(257,1513254010252525640),(261,131954080358574),(263,1548453),(274,1196037),(275,208915598630941),(277,9445818463007429755055),(281,14832853189),(282,131405465313438),(288,1369155862660497452),(291,210014103625815),(295,210014304919631),(301,1387155418501120025),(308,1062978720179380399),(310,208915598770221),(324,1414199006430838810),(327,208915598516284),(328,3468379745758248099865),(329,231452902391833),(331,544986138151632973),(342,169331032285213),(344,1711540490115440685),(348,175930249977901),(356,14228742341),(357,138552223965340),(360,12819316918),(361,9445872498505571590354),(371,132506655146159),(376,21476286524),(383,11953868503918762827842),(385,13691846853),(386,138554169589859),(387,14228750533),(388,102767992790143508155433028),(395,2089303612203088261587729672962052),(397,12027664488512367419458),(398,12027736546106405347394),(399,12027736550504854511682),(404,117661570236615),(405,126457663258823),(406,227056735207503),(414,544982289659494425),(420,886427939687426135477235540066),(421,1044951675273003144),(427,470968576149796767899684002923542193684484),(428,12175256455500821782597),(434,1878060424416108612),(438,12765570287405265166362),(445,126034501605920164077453380),(459,8670825501388973662362),(463,9445872513350320693400),(465,594275904210571140567858397244),(472,140754200109209),(473,886441239310459122617369034876),(479,1080978823360118984),(496,20670226461),(500,229254751756324),(501,1387159818225623076),(508,8892402629997261037744),(515,210027525103663),(516,70729207950471510334210202),(517,1540278906819698713),(518,1540278907021344790),(528,1531274456948449300),(536,1058466323251134616),(537,1080995317913739438),(551,4237626170582752859816957661474766544542154756),(560,8781695141206715383966),(566,16980353196),(570,544986138285875268),(587,1071984270166769839),(589,950363987261964434),(604,231454378991683),(608,1878069770264944722),(615,23892639749),(619,2523181),(621,13208350698567593484326),(645,90069069184355891866329122),(650,4807512974987410561600737579991194),(651,71032767724088456044175514),(654,41210956514425603238532813528625504376),(659,1896144101419352132),(673,139104127639708),(677,138554573168874),(678,71939757254703061325463722),(680,3449113),(682,109411956125732189210689610),(688,31133455808775050515521604),(702,14698586308),(716,7896044216645155479575),(720,16711999672),(724,28991832146),(747,208915598770268),(755,1720507014756221022),(766,14351864145614343290884),(767,25703719020),(768,14499438098204019703812),(769,3137657),(770,14647012050793696116740),(771,1703885825068828578298268649308164),(773,88521290481813),(774,15089787958356128956422),(775,21477359661),(776,6308683814),(777,23958790251),(778,3514709),(779,3547457),(780,14832853164),(783,3252489),(784,14315015698961427202052),(785,14499483139698522718212),(786,14610163604140780027908),(787,14794640053176776130566),(788,14942204997467551956996),(789,28454961234),(790,14351918195407746891782),(791,3501636242490319922691048914550330910746738694),(792,14610172612439680614406),(793,28253634642),(794,28723396690),(795,235235811468354868127023104006),(796,3514711),(797,230284051237417362433687814148),(798,27985272914),(800,3252503),(803,14698602646),(804,3449189),(805,3514649),(806,3547417),(807,3186971),(808,3219739),(810,17614096474918247351157474233877225490),(811,3514715),(814,3186983),(815,3252519),(816,544986138151632964),(818,3219755),(820,3285291),(826,3416373),(827,3449141),(830,3547445),(831,2629943),(833,3449143),(836,3547447),(837,991237),(838,3416379),(841,3547451),(842,1196049),(846,25703186464),(847,3383643),(848,2711877),(850,3187015),(852,3252551),(854,1117005968963780728),(855,3481929),(856,6287802016356599320177749073723396),(858,210560503701529),(859,3219787),(860,3318091),(861,3416411),(866,28186624094),(867,3449173),(869,441403347124789316),(871,3383639),(873,3449175),(875,27985199186),(876,3219805),(877,68725584355413),(878,927843789497942074),(879,15436234854),(880,235235811468354868126821777414),(883,10201743384),(884,25636249679),(885,13422968904),(887,3416421),(888,9150666053125849776186),(889,495455339551440964),(890,1751954682080706564),(892,17181909233),(894,2941038),(895,33249260510085932840034377),(897,563010433741979690),(898,3416427),(900,3481963),(903,2515296122368746694291070814126084),(904,15704670314),(905,945820043848148875719020249094),(910,3481969),(911,122060489285830),(912,27716763730),(913,16644194424),(914,16912629884),(915,927841590474686518),(916,14228275284),(917,14362493014),(918,1071985919098699949),(921,3449209),(922,72544183293560019114901662),(926,999920078253711519),(927,68726724976660),(929,68727597793340),(930,968378385838825619),(933,1715922041267961876),(935,1477227412391010374),(936,117112082825373),(940,8053252101),(942,118478825963331667227705350),(943,8043600154838470156311),(944,25692219484141622464217094),(945,131957099831405),(947,927846539149631493),(948,210014103592991),(949,195720318378052),(951,12617982821817884336153),(953,1531292598890307604),(955,8121049170),(957,25503178877),(959,9798819951),(961,1540287703517159497),(963,4503237213224084261271893775122579),(965,14698569935),(967,21475860528),(969,66528037658692),(971,15906439365),(973,9298240003517845979294),(975,1135035764393869423),(976,441404446367957062),(978,66499000698574775524999317),(980,14430126226),(982,1053942376752324662),(986,1878127502812692562),(988,27985240146),(990,126458065084500),(992,1531274456545771597),(994,68725651243028),(996,25703497810),(998,6577438802),(1000,3407966),(1002,2292105426830165765949484571869188),(1004,136904768413849),(1007,391846156621258772),(1009,207265190436932),(1011,562997787881824281),(1013,981897980142665818),(1015,4612194975768654815305),(1017,1139543212782231701),(1019,8389492756),(1021,51681073487897),(1023,113262516822174),(1090,8560194574892544589977),(1091,968389381894627481),(1092,208915598811228),(1093,8120975442),(1094,25568968724),(1095,495231026451139551355619393590),(1096,14462598659850004201478),(1097,1582191371073917402547305542893572),(1098,2089281327771555914135819929124868),(1099,1040453574143393993),(1100,25502392428),(1101,25502392433),(1102,3375225),(1103,2547833),(1104,544987237797502998),(1105,3383607),(1106,66526292402201),(1107,1139541013624758459),(1108,309516143313903191441576869892),(1109,3969995445642372536025202401366383602140495876),(1110,1582216129875072045039775274549252),(1111,210563859537958),(1112,27716886635),(1113,76473229060259466683310252),(1114,139104396091548),(1115,441402796966182932),(1116,129208120131762),(1117,1116993324109987942),(1118,170430141227033),(1119,3481957),(1120,486447589735702601),(1121,71939646596776409353797790),(1122,3481959),(1123,2941239),(1124,6287802019077125185721773408174084),(1125,8120664084),(1126,986391685037899923),(1127,140754468577483),(1128,131404995747998),(1129,68726859587658),(1130,126038708035597594008600683),(1131,122060220833942),(1132,1769969080590188548),(1133,1035941175671111782),(1134,195720318345252),(1135,1603335349118509092),(1136,1724930340168548422),(1137,169333179768868),(1138,122060489269402),(1139,16712081640),(1140,16712081639),(1141,1153060609002741948),(1142,116554340130821),(1143,3383679),(1144,1531273906789842964),(1145,4058747620859629420617),(1146,3121262),(1147,1711436585125978189),(1148,991342),(1149,3383390),(1150,3088478),(1151,991326),(1152,60479716966482),(1153,3137879),(1154,172631714652186),(1155,1040449725718405270),(1156,2523141),(1157,3383611),(1158,3416445),(1159,23891599365),(1160,3416405),(1161,13208364209366475857993),(1162,9298122893429356421191),(1163,66527030706212),(1164,3137913),(1165,8121098343),(1166,50033617985574),(1167,3984960641266122113097),(1168,3984938119419493163033),(1169,118211593429015),(1170,3129567),(1171,20669898772),(1172,986405430476963988),(1173,1720545496387960887),(1174,15705358435),(1175,3121529),(1176,118211594150038),(1177,68727597662268),(1178,186923084324869),(1179,20737441874),(1180,208915598639163),(1181,1531271707766587417),(1182,17181909175),(1183,13208364209366475923529),(1184,186922815889413),(1185,508966138702184496),(1186,53882177380434),(1188,1603350194404778020),(1189,1711436583985127484),(1190,187481162661943),(1191,3129423),(1192,3448953),(1193,1040453574143320214),(1194,16712081609),(1195,25636511847),(1196,62129789829200),(1197,12102253106640456286232),(1198,70730351788226115544768659),(1199,17181909193),(1200,8121073758),(1201,68726859595835),(1202,21542436884),(1203,100065961246871),(1204,27917778976),(1205,126457461932231),(1206,1711496513744511068),(1207,8781695141208057897161),(1208,77380144830929271837483184),(1209,1071984270166999223),(1210,196820165517350),(1211,196819494158374),(1212,196819964190790),(1213,196820165517382),(1214,3121493),(1215,1071985919501590726),(1216,9298276034515498369092),(1217,210013633888335),(1218,66527366266918),(1219,8080529691030267969683),(1220,13208377720165358035017),(1221,128651249950725),(1222,9482630857768951791752),(1223,14094708715207343521847),(1224,210022828949734),(1225,544982289659494420),(1226,116556353429509),(1227,9445818464106941382831),(1228,58830785011785),(1230,1153060607459180747),(1231,8560329682882506653832),(1232,139103053717676),(1233,172631714652202),(1234,196271215050844),(1235,169330495422489),(1236,25502392412),(1237,544986138151632916),(1238,208915598762076),(1239,15496328000635866153019),(1240,8389599340),(1241,3984938119419493122068),(1242,3984938119419493122073),(1243,1603340847549161545),(1244,1531274456680013849),(1245,1040435979809603734),(1246,20670013476),(1247,21475319840),(1248,169328750338073),(1249,25636462695),(1252,8121049191),(1253,170430141227039),(1254,12617964804669589348377),(1255,13135613063733839470612),(1256,21475205157),(1257,231463842136086),(1258,13135216819544397938756),(1259,2547822),(1260,7382425638),(1261,208915598762044),(1262,131404458803358),(1263,195720251088973),(1264,1724210337328127398455371941068804),(1265,139104396083420),(1266,139104395952237),(1267,117571246064808974679588868),(1268,1603340847549096009),(1269,1630365194897940554),(1270,66527702040612),(1271,39881586526911834102938031823738617940),(1272,70730351788226115544473747),(1273,23891632173),(1274,140754468692156),(1275,66527030861909),(1276,1531274456680013844),(1277,544989436686442532),(1278,1121496924475932822),(1279,210014305083486),(1280,68727597604889),(1281,569483248557709473859642834972),(1282,1531274456680013892),(1283,25637412974),(1284,11474284689247691005977),(1285,1531345375045763145),(1286,113261375971486),(1287,3088727),(1288,8191322758108935610527),(1289,120960977617055),(1290,21072666650),(1291,120960709206164),(1292,1531274456545697812),(1293,1826937),(1294,3449191),(1295,1135043461647220856),(1296,25703145494),(1297,59380205240388),(1298,169330495225881),(1300,195728975347780),(1301,8892402629447102603466),(1302,1787985130246430754),(1303,3121246),(1304,8389378140),(1305,1053968769125048378),(1306,68727597834332),(1308,3137905),(1309,25636298783),(1310,25568968740),(1311,1711436585461579836),(1312,13758865594),(1314,72846488539936973401940144),(1315,1040453574143418569),(1316,3440734),(1317,8120918103),(1318,508954592152248393),(1319,4169428083102863474761),(1320,1612349146651091017),(1321,122060220833990),(1322,1153043565096075436),(1323,25300787287),(1324,3129583),(1326,124258908332215),(1327,18791727109),(1328,17181909145),(1329,8117553798961385939130),(1330,1139531116543770772),(1331,71032767728592055201939643),(1332,1657393389933281360),(1333,28253282326),(1334,25568927766),(1335,940872213253269402071660101636),(1336,999917328870596767),(1337,68725651202070),(1338,8523364145386782777502),(1339,51509836397080758250284443574531653638),(1340,1153060607526346938),(1341,131957302050973),(1342,1040435979876753586),(1343,981901272838471763),(1344,210013902397534),(1345,140754199961753),(1346,999920077314269344),(1347,210564866211900),(1348,1035944470111969364),(1349,1044949476249731225),(1350,1053958868621434964),(1351,20670750780),(1352,101561870416186148748034056),(1353,208915598811243),(1354,544997684701659216),(1355,574474002033287802400930152614),(1356,188022595969094),(1357,10403119253),(1358,1071985919434211494),(1359,170431751839791),(1360,1153060608599883932),(1361,28253323300),(1362,1121506818872516756),(1363,8560329699926614810820),(1364,8781690634858913194150),(1365,131407344656581),(1366,1409189),(1367,140754200355017),(1368,15121510078609214046209153087049875460),(1369,8560329705974331408550),(1370,15121652085187000624538223610226065412),(1371,7932955736791659724953),(1372,10805797016),(1373,20670013460),(1374,229254751805507),(1375,229255355785283),(1376,999917328870596761),(1377,8855509136350269907053),(1378,14647124667723489001476),(1379,118211794952215),(1380,14351949740946371952644),(1381,3137851),(1382,25636511851),(1383,1085496718383702214),(1384,1531273906789957709),(1385,118211594469559),(1386,128657827389637),(1387,122609976328359),(1388,9445872493556225515707),(1389,229254751756307),(1390,169330495414301),(1391,231453775028309),(1392,1135020367473262716),(1393,128657222557782),(1394,1603340846676647972),(1395,1531270608053633043),(1396,27717689442),(1397,172633727926331),(1398,6369310517320004581568349717807163),(1399,927837191354384408),(1400,999920078253867035),(1401,136355146301539),(1402,990912328840634522),(1403,228712848703543),(1404,14499523693536048365572),(1405,23891640325),(1406,1603338097897578532),(1407,8892389116449197318345),(1408,1477227411921223688),(1409,1261054626854281224),(1410,175925887361063),(1411,14124629654013445671652665942165471236),(1412,463918595878543430),(1413,24092885074),(1414,186923151433747),(1415,999919528229396633),(1416,120960709206037),(1417,1117021365884354671),(1418,1540282755445858323),(1419,2580789),(1420,14499546182396724600850),(1421,1270064574820999191),(1422,1080990368634101844),(1423,25502392365),(1425,8781690634857772146863),(1426,120960709206212),(1427,990912328639266975),(1428,124259512279187),(1429,128656552321223),(1430,8191345281056015818904),(1431,8597151129380618559636),(1432,1414162721406099475),(1433,28253675602),(1434,1540282755446382662),(1435,209471395217463),(1436,1720503715952754772),(1437,28253323284),(1438,8117526774614708150424),(1439,13624737989),(1440,990909030104391880),(1441,12433447803443052937220),(1442,200569863221943472370722406404),(1443,229255355883602),(1444,188022327492615),(1445,140754468643004),(1446,1603343596932210761),(1447,139102651064468),(1448,14463967755786193600518),(1449,25636511791),(1450,202317723713553),(1451,62129588387908),(1452,1603350193397932105),(1453,1747441190875791432),(1454,117661368910023),(1455,14698586260),(1456,130304812990620),(1457,1153060607727722682),(1458,93702007797178550087516178),(1459,175929444237359),(1460,22884925522),(1461,441399498229973012),(1462,3121467),(1463,1891571774060462139),(1464,208915598770235),(1465,1261054626585821192),(1466,230284051237417362433620705284),(1467,66526158225433),(1468,94911671576630870917103653),(1469,121510330073178),(1470,139104395952316),(1471,76170850031399920573841494),(1472,85772108750997),(1473,12765570287955625025562),(1474,1135024768069632083),(1475,126458804109511),(1476,8486506694834891849878),(1477,1071984270166999215),(1478,8892389116999288766630),(1479,210013633863759),(1480,990910129817362633),(1481,28253855780),(1482,169328817414163),(1483,12175278980096028401733),(1484,169881123905621),(1485,25703719025),(1486,8389533799),(1487,27985068067),(1488,28253503523),(1489,855785096552530095),(1490,68726724943894),(1491,1603350193397997645),(1492,855786745484386458),(1493,32989040001044),(1494,8744603470484557111450),(1495,53881573138454),(1497,209464213651524),(1498,1153054010523590816),(1499,382851052867125268),(1500,382851052867125273),(1501,391859901389307929),(1502,195720318345284),(1503,1153054010657964233),(1504,115455736574465212638429190),(1505,9187564030580252770440),(1506,1603409575146987618),(1507,113261375897751),(1508,2040049),(1509,140754200363191),(1510,1724175665335251888982071854546948),(1511,1724175665335251857456874462953476),(1512,16711753912),(1513,25636331607),(1514,27716706391),(1515,16712007833),(1516,409875400349900825),(1517,230905831325756),(1518,245135098992517561557031370756),(1519,169328817528867),(1520,20804984887),(1521,1121527164602957990),(1522,71335294317890093301997764),(1523,170427993546777),(1524,229256563843149),(1525,102770058307495982790811668),(1526,3088623),(1527,1958009),(1528,33617994427942115373695103633691433075283809320964),(1529,1080966173539803194),(1530,210027525103647),(1531,14352066847730554765318),(1532,208922041360444),(1533,131954214576300),(1534,1531271707766530077),(1535,1531399801005580317),(1536,1531271707766693965),(1537,25635856415),(1538,990909030104015001),(1539,210014305050718),(1540,70126184003807081819349128),(1541,6577414231),(1542,441400597741494297),(1543,990912328102273171),(1544,4058770141606545268804),(1545,1711436585126027349),(1546,195721459228708),(1547,4058770141606545367113),(1548,139104396075227),(1549,126044868703113932502515716),(1550,11807055738833701036141),(1551,21475729453),(1552,229256563884091),(1553,68726725263419),(1554,574473699359187614264108458161),(1555,9445818464106940571729),(1557,9445818463005819084976),(1558,1477242805352472646),(1559,1269911),(1560,9335124487216131555484),(1561,1720513610751377495),(1562,1085494517682479270),(1563,2089298664070889265111775794298884),(1565,14295916630),(1566,145655974592827369775372087065332959723524),(1567,139101912670395),(1568,1053959968133062742),(1569,1080990368768319574),(1570,16712007863),(1571,16711753911),(1572,8670969634171584471212),(1573,1040432681274720406),(1574,8892393622248250540207),(1575,117661771563207),(1576,963883581633183830),(1577,103914654646424),(1578,1040449724778659998),(1579,1076489519061254295),(1580,77380107883396829176987808),(1581,21475860512),(1582,1157547714076623044),(1583,68726724976666),(1584,1153054010657808544),(1585,8389599345),(1586,8117526774614707871804),(1587,8634067138824910708890),(1588,140751247286432),(1589,999917329072144567),(1590,1139540462862434491),(1591,7600914343464887763102),(1592,120960977658058),(1593,11585672273259821236250),(1594,1080981572541087827),(1595,999920078253891786),(1596,196819494387719),(1597,1080966173539754042),(1598,13893099706),(1599,8191345281055881379998),(1600,124258908332179),(1601,68725785722939),(1602,14698143899),(1603,138554573144173),(1604,9298239945237085274180),(1606,11438116350465978597500),(1607,1711499815500619836),(1608,25301065757),(1609,138554573111442),(1610,2621457),(1611,1603335349655412804),(1613,129758010237141),(1614,131957100691567),(1617,63472726080060526395751056403349946372),(1618,9150512907099087233144),(1619,1612345298024849487),(1620,1878054927059312663),(1621,4611956254197313224708),(1622,1080963974516498486),(1623,118211594469525),(1624,1080992568933367954),(1625,999919526551707795),(1626,1135039062929531091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2232427,get4 s2232427 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2232427 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb43df844f1085 0x235457d855f0ac6 0xf5c1f184770a52 0x29ba0bdc90d0dde) (w 0x1fc4398890d07c6 0x10740bd8b1f0f1a 0x16d427e8731121a 0x2940df8129014a)) (q (w 0x18845648720814b 0x4a62568051034a 0x10fc0e1c06b0e45 0xfb405c89e083c3) (w 0x2d64455421587ea 0x26a43a386490d8e 0x1f2c3ca81eb03c2 0xbec43a84ad0ff2))) (q (q (w 0x70a0f0c4fd1092 0x220c23b81e10c32 0x4820e1c0a510ae 0x1a3c143816d15ce) (w 0x6943618ac90c66 0x12b43e5841d0252 0x188432782af05f6 0x4a63fc80510f2a)) (q (w 0x1c8433e83e704b1 0x4a426686ed0dee 0xbec25685d50896 0x2862094c839055e) (w 0x1814312844d0172 0x237c1e483c7034a 0x1924363863316b2 0x1fe425681290e8e)))) (q (q (q (w 0x2eca094c7950f96 0x70c0948b1f0a72 0x13f4424885705f6 0x2944418875095a) (w 0x101420a88628253 0x7e44e986330192 0x11dc62485410a3a 0x220c3fc87cb0f2a)) (q (w 0x11dc09741c387ae 0x21d425681290386 0xbec4c04129814a 0x5ec3a985e8825f) (w 0x215c43d88750abe 0x21244418129025e 0x23fc052c4fd014a 0x2d642d3804e8253))) (q (q (w 0xe641c8874e825f 0x69460d862082f7 0x237c5d38b1f00a2 0x1f4425686ef121a) (w 0x21d4424888310ae 0x4a43ca87cb0ff2 0xfda0e1c0a509fa 0xc5419b41e187ae)) (q (w 0x8e6041807d0fca 0x1d543248bc50af9 0x21d425681c30bd6 0xb4a052c129014a) (w 0xa9416d41298bee 0x94660c80a48387 0x256a163c48710c5 0x134052438b8c3a))))) (q (q (q (q (w 0x9444e488448723 0x27944db439989fa 0x214c2da87310dde 0xf5c094444f925a) (w 0x29422c844f0253 0xb8a1ccc39904a2 0xe62227c07f0102 0xa8c5b743999392)) (q (w 0x148c41985f70bc6 0x1cc439986ef136e 0x210c49688510b6a 0xe441cc812910e2) (w 0x13f4052825108b2 0x148c57641299436 0x18cc346876b0782 0x270c3aa87530c92))) (q (q (w 0xbec43d88750bee 0xe4441c884910ae 0x9440948459125a 0xb1a1c8c4fd014a) (w 0x2a043aa8a1d127e 0x24b41c882c788ee 0x21d42af84fd1092 0xe46128812910f6)) (q (w 0x2cfc0f0c45f03c1 0x117c1eb84fd086a 0x3202052c0a50722 0xb1c0524391897e) (w 0x21d4424887b0abe 0x13f4128892d0252 0x4a63778bc4814b 0xa6a128c3510871)))) (q (q (q (w 0x1fcc2ee42c7845e 0x21845ce88648733 0x21545ce885888bb 0x164e4ab88808a3b) (w 0x1cbc48688ef1352 0x10fc50f85b50e62 0xcfe19f871e8b2b 0x1cbc4778c5b0b25)) (q (w 0x6242da873b0c2e 0x17ec50f85950946 0x318c43b4595814a 0x29450f859510e6) (w 0x16560528a1f1436 0x12c229c6e308a5 0x21cc4e488788c13 0x193e30189908c3b))) (q (q (w 0x1afe38487570bd1 0xee45f246e393d6 0x1c2e22c85948def 0x179238fc2a5135d) (w 0x18244fc47238a86 0x304430885505fa 0x14540b084870156 0x1e443fa841d0256)) (q (w 0x1ec60ca80570272 0x11dc08a88e510a9 0x17ac4a782870c5e 0x1ec441b82a50bd2) (w 0x148c2658bbd034e 0x23bc39181390bca 0x1bbc48886750d1a 0x12b42db87310e5e)))))) (q (q (q (q (q (w 0x10743fa87c710e6 0x2f141a447b18b9a 0x14521a4c4ad0ab2 0x145602b812b1436) (w 0xd262c383ad0691 0x1cdc377871d118a 0x2d7a3e8c5590e62 0x1f442da47f38182)) (q (w 0x1f460528501006e 0x2ac3468aeb02c1 0xa942db88cb0e62 0x148c28a87d11066) (w 0x1ec439181950bca 0x14563858595014a 0x2bc23d8c4ad13d9 0x17ac14385ab08ee))) (q (q (w 0x1bdc61f88370e3e 0x2494251471f8546 0x1c7c2ed8543032a 0x1bbc34688ef178a) (w 0x16dc398872f0e66 0x2942808873095a 0x22ae28a870b0b2a 0x17a42f5894f0c5d)) (q (w 0x2e433a868d11de 0x16dc46587310e5e 0x1fb43df88511066 0x30fc2be891b0c5f) (w 0x165420e80870dee 0x22ac28a82a30e16 0x18ba46ac0a50a02 0x150c45387f30fa2)))) (q (q (q (w 0x165420e88d50a46 0x145645585150546 0x18be2ca84590bc9 0x192450e871d0691) (w 0x17a41a4c7550eae 0x140401b862f0a46 0x29443f88750ab2 0x298c431462f8a2a)) (q (w 0x18cc4bd83c30616 0x215c2f48755143a 0x21c37b857d187e 0x1f4622c8559095a) (w 0x65425483ad12b1 0x1f4429185db0a86 0x94a2edc55908b2 0x87c003866b03de))) (q (q (w 0x31cc1428099033a 0x1a344ba897b05d6 0x1d4c33b8a1d0c66 0x1e5441c85e90eaa) (w 0x2662ac84ad0f96 0x21d443f85db0c5d 0x165405285010a2a 0x87e052864f033b)) (q (w 0x140401b83491385 0x21ec2928875193a 0x29410f887f033a 0x118c61f85de833b) (w 0x53c19f84a0843f 0xf6c2438a13086e 0x294280870b033a 0x17944ab871e829f))))) (q (q (q (q (w 0x1cbc399868d11de 0x21c38585b50e62 0xbae05285010b2a 0xf0c36b84c51449) (w 0x24442be88511276 0x1cc40a7885d0cea 0x674175880d0b6e 0x53e052864f010e)) (q (w 0x2c32175c38d1689 0xbf43b0804b08a6 0x15f40d38855067f 0x24445e288dd177a) (w 0x1f1c2db87310dde 0x173420e87f50f22 0xdbc1754453895a 0x2d542c3897b034e))) (q (q (w 0x231448788dd177a 0x1cc439b86ef0e3a 0x114c2da82eb8ab2 0x148c2a18139065e) (w 0x2942808595029e 0x118e54d8c6688a7 0xc6a28acb5f0afa 0x197435281b31192)) (q (w 0xe3410182e50d7a 0x25ec4ba81a50436 0x2ef42c4858718f2 0xec020804711ba) (w 0x1bbc38e88c51146 0x1cc439b872f05d6 0x148c30e85b5095a 0xcbc0a78453193a)))) (q (q (q (w 0xcfa020c0a50a02 0x1bbc4f684c9034e 0xb962db87311222 0x2dc17285a717d5) (w 0x16dc39886751222 0x2d7c05f86de85cb 0x173420e82e510a2 0x1e243df87ed0a46)) (q (w 0x6742a18139101a 0x26442ca8041029e 0x2942db872f11de 0xa8c61f80988083) (w 0x21c37b85030bca 0x21d4052887f0a02 0x21e2ca84590082 0x26641c82a50131))) (q (q (w 0x140c1ed84871166 0x26e44938608829f 0xb9605b89110cea 0x8fc3108ca70c59) (w 0x102c4ba85890436 0xb9436886fb0e32 0xf0c4d982fd0ab2 0x215c10dc0b7095a)) (q (w 0x1f2c3ca85cd083a 0x4e429188130ff2 0x281a172c8630a86 0x2a6c1a288e50692) (w 0x53c1728b5f0afa 0x140404385230a8a 0x21fc2ac819d0b2a 0x21e0208875014a))))))) (q (q (q (q (q (q (w 0x150c23288a70bc1 0x31c41a886e2829f 0x63434e89c285cb 0xb94431821b056a) (w 0x1f2c3ca85cd083a 0x149443a85590ff2 0x294043887f10f6 0x204c42b859508b2)) (q (w 0x116428a819d0082 0x106043819d0b2a 0x852043c167031d 0x2c43b040a58a62) (w 0x86e070802c833b 0x16ac09985171199 0xbae1bf843c85cb 0x219218dc9051065))) (q (q (w 0x44219fc8591372 0x232a088c1770302 0xd8c3964345854a 0xe3625a85548693) (w 0x27c421e837f086d 0x19640c740a38146 0x114e1ba8c9686ff 0x1952232c02d0829)) (q (w 0xb6c16e821902ca 0x172280c13d0433 0x2b7c431451782a6 0x165634782868aab) (w 0x176e06a80b11755 0x9420cec0b90339 0x1c2450a838d022a 0x9462d4862b0d26)))) (q (q (q (w 0x55621a81550879 0x214a30ec14b0c11 0x157c422462f8abe 0x19762af885e8cab) (w 0x191c209896b02a9 0x18741f8415587b6 0x270a30ec911140a 0xadc655469d8ea6)) (q (w 0x1c2627d80408def 0x1bec29985310c39 0xf0c17d8a511822 0xcfe19f88148c3b) (w 0x23bc319895718e9 0x1c2e4d487470e82 0x212c43285590c39 0x1e643fe888110b2))) (q (q (w 0x212c30e88648e3f 0x1e643fe888110b2 0x1f4447a89a88fa3 0x1fce2ac88808fa3) (w 0x5543e884ad0e16 0x1c24020841d09fe 0x1fcc30e47d1887e 0x1ff4440884b10ca)) (q (w 0x2d0c0e4461d8f32 0x1d4c29c8373089a 0x1b5c511870b0ac2 0x31d442384ad05f6) (w 0x21843c887f510aa 0x104a0e4c71f173a 0x7241ed843512d6 0x13fc3e88709083a))))) (q (q (q (q (w 0x2cfc59341c98082 0xf5c22a857d18fe 0x8660d282188e17 0x72238fc8c71179) (w 0x5cc63f470b8e16 0x15f41a184a111ca 0x724385817388aa 0x11340588bdc8393)) (q (w 0xf0c3f7804f07e2 0x2b9442e84c9034e 0x13fc421815505f6 0x2dc43a386490d8e) (w 0x1efc3c480410a5e 0x20cc38488730fda 0x72442881c910ee 0x5cc59f8c76809f))) (q (q (w 0x13e02784550afa 0x1ad20b9cb6907d9 0x17d45b141c9854a 0x5ca027c041009e) (w 0x309a1a1c4ad05f6 0x29442b084c90aa6 0x12b431588bf05f6 0xf0c3e645618786)) (q (w 0x1c2659d81f88c57 0x29ac0fc470b816e 0x22ae31981f88fa3 0x22ce1588b75050d) (w 0x22522b0cb0b0ac1 0xf3c65389771476 0x1b5c4628755079a 0x12b434086850d06)))) (q (q (q (w 0x17e402785c2912b 0x168c2a0857e918f 0x1dc03a8c250b4a 0x127c0ad8619032e) (w 0x23262fc83bd094e 0x127c08482331785 0x4262fc83bd18c2 0x127c0ad8175032d)) (q (w 0x21420adc109094e 0x8ce46381978a3a 0x14bc40887e71049 0xf0c319874716e2) (w 0x11742568233118e 0x14760278c45118e 0x203446ac2ab0e15 0x14743c487bf0fda))) (q (q (w 0x13c5eb42338466 0x31ec41942338466 0x8ce46382330a3b 0x1f1c3fa87d11049) (w 0x13c6228b9d0f22 0xf6c20a80c9118e 0x253c37048df8466 0x1efc2f5831b16a6)) (q (w 0x23bc48588730fda 0x21cc2978b710e82 0x100c463841d11be 0x8ce463851d0466) (w 0x17e42e581091191 0xf0c25685608213 0x17e4084884b0637 0x164a084c86510ee)))))) (q (q (q (q (q (w 0x13c084851d8f92 0x21941e18877095a 0x172a084c23310b2 0x56e2fc83bd02b6) (w 0x22043f986fd12f5 0x15840ad81548ac3 0xc2c20a8877009e 0x8cc08483db0826)) (q (w 0x55613f85c48213 0x18220adc0b70fbd 0xf3c4f3423386ea 0x201c45e881a8dc3) (w 0x22f441146fd909a 0x231e49686d68fbf 0x23262f48acb1429 0x42602781ad0211))) (q (q (w 0x2e5a1acc36b06b1 0x6f453a436b86d6 0x1cf60c2873c91bf 0x31aa0abc15f02ad) (w 0x16b4658415f87aa 0x243e18c8b089217 0x2d42196c4810659 0x9c45449478102)) (q (w 0x1e1e09987869153 0x1ac24accafb17e1 0x1ac613080d701aa 0xe7a485c24d1215) (w 0xadc385439f8bea 0x14cc0d388dc8e17 0x120c487889092b7 0x188c2f485eb0ad2)))) (q (q (q (w 0x1f2c3fc87950a72 0x144319875510ea 0x1d042e9893906f2 0x215c43183c30e42) (w 0x220c0848839054a 0x42443a84ad0212 0xc6c5df8848921f 0x94218dc4590bee)) (q (w 0x116441c88750a4a 0x26443f425190fe 0x21d4027831b04a2 0x42443188570786) (w 0x42443a84ad121e 0x26627f8bca809f 0x94c12a81a50c0d 0xc6e00586ea84a3))) (q (q (w 0x1d4c486868d1165 0x320c61185eb06f2 0x1f843be8859054a 0x13e41de822a8c0f) (w 0x66c302422b8bf2 0xac414282590c4a 0x1a341e483c707ce 0x1d4c33b8633121a)) (q (w 0x112c22685eb0eaa 0x1edc4328c83054a 0x181c31587e50f02 0x22ce0278477083a) (w 0x22f41e683cf04a1 0x206c33b86830c66 0x18bc2f8801b0eaa 0x946426877d0f66))))) (q (q (q (q (w 0x1d4c05386550bd9 0xf0c31a86d70c72 0x17c429387548c5f 0x18bc41f865d05f6) (w 0x148c29e8251176a 0xb140ac81390546 0x11642f085dd0426 0x26437e42518bea)) (q (w 0x24fc41e4527954a 0x1d543418a1d0a4e 0x213442a85590be2 0x26460383a28a4f) (w 0x26636b8753154a 0x19dc317c9a71011 0x15642f68755154a 0x149c04c83c318ea))) (q (q (w 0x5741288c590bea 0xa8c52082c502b2 0x11642ee85e10426 0x122423b88b30bea) (w 0x28bc44c4099809e 0x20ec115852304a3 0x2922293c83b18f6 0x149c41580a70da6)) (q (w 0x329c3b48b068a4f 0x287447784c912b6 0x161c38d87170c92 0x12a441b83ad0ab2) (w 0x1f6c3ba87ab176a 0x305a2f6c5230bea 0x148c416853d1466 0x19544c488368cab)))) (q (q (q (w 0x20ac05386d5118a 0xb1409c81590bda 0x17d42ee85e10426 0x85c416852708b2) (w 0x11dc04c882f0dba 0x26602784890916 0x264428862b10b9 0x97a04cc04f08ee)) (q (w 0x240c05345279152 0x18a433580108bdb 0x243434682b11346 0x17ac225844d0ea6) (w 0x21dc10b8c831846 0x12b43c487ed11b6 0x122c23b841d0c0e 0x21449646078912))) (q (q (w 0x20341d88c588c57 0x17ac3aa8677134e 0x56431584ad10a2 0xa8c1098a41058a) (w 0x11642fa89f50bba 0xb1624484770c0e 0x26416284ad1065 0x32b4414404f809e)) (q (w 0xb1627f8bd68133 0x27f210fc21f0bb9 0x149c45546078492 0x18ae11e82e08a4f) (w 0x105a0f4cba903d1 0x2c3c07284910656 0xbc139465587b6 0x1ffc139465d805a)))))))) (q (q (q (q (q (q (q (w 0x53e0a7821e8dab 0x1b7616682cf0f35 0x2e8a38bc9670879 0x1c5a38dc249059a) (w 0xf6c209841512d6 0x1fb605b81008e2f 0x2f5a163c2c7053d 0x2bf443b48a989f6)) (q (w 0x90c0db81d09167 0x262616a8c6e921f 0x39413e86d5156d 0x285410c82848dab) (w 0x22b210cc2530c1e 0x22b63c687c30fe2 0x87c61f8385093d 0x87e2fa845913ea))) (q (q (w 0x21da24fccb300dd 0x264410461d8c3a 0x266e3e485e88133 0x1b9a24dc02d0935) (w 0x9f415b81f90526 0x1ca439286950cba 0x16bc24d87670042 0x16be60182dc8937)) (q (w 0x1bac36f89990e55 0x22641d946df8e22 0x1d543a98a1d121a 0x1b721d9cc9d0bd2) (w 0x4cc659843d06c6 0x87c65a86e79926 0xece64383b28dd7 0x1752375c6eb043e)))) (q (q (q (w 0x2ac05480c914da 0x10fc17282a30f8a 0x934099806b0b62 0x10740cb861d1926) (w 0x1bac1d98099196a 0x266443e42e5843e 0xece43288771096 0x1bae4068b9d1021)) (q (w 0x126a22ec45d10b9 0xb942448a5d1652 0x1b7e1ef86de8937 0x53a2ffc5ff0bcd) (w 0x303c649414f8bea 0x53c36e849b14ce 0x3c224dc2e50912 0x122436f843b051a))) (q (q (w 0x9c2078c2490916 0x92413d86070ffe 0x30fc1c080f084e3 0xb942fa85e10bba) (w 0x17fc30e40f18936 0x126c0788197190e 0x3c61728477083a 0x18cc256889b10e5)) (q (w 0x1d543a983c3121a 0x18740cb85eb08ba 0x53c20e828d832e 0x20120a7c2e508ee) (w 0x2d3441f88190522 0x27bc32481f70746 0x7dc3aa85e683ef 0x17d42f082a314c2))))) (q (q (q (q (w 0xb9423b814f01e2 0x321c2ff83b281e3 0xb9423b814f01e2 0x3c422c828c81e3) (w 0x13c1728477083a 0x56c40a40f18b66 0x7de4328859029f 0x97a078cbc901e1)) (q (w 0x2ab2146c6d70d02 0x2a1c2f542918422 0xe063cf86fe85cb 0x127a1d1c24d130d) (w 0xee40bc43b38916 0x11642f082c3187e 0x311c078449b8bea 0x17fe2fa83b0893f))) (q (q (w 0x1e6c2448cb31925 0x1f244c843b38766 0x17fc1d94607925a 0x126c1d945ff81e2) (w 0x3ca1d9c0f10bfe 0x55413f8c09093a 0x3c4079c4ff006e 0xecc03a8079093e)) (q (w 0x7dc0ad86ea82ab 0x17fe22e8099032e 0xecc0f288cd1925 0x3c424d85ff0546) (w 0xf0c303849f02aa 0x55424d819708ba 0x1e4079415581e2 0xdc13f811105ae)))) (q (q (q (w 0xcfc119830881e7 0xad415986811222 0x20a440a81f7117a 0x44643287990ffa) (w 0x126c08882b70bfd 0x3cc24f80f1083a 0x25540788155093e 0x1bac40a40f181e2)) (q (w 0x16cc078804e81e7 0x4cc10f8c92809f 0xf6c209896b087a 0x3c602784870212) (w 0x19d4079c9a701e5 0xb1c13082a30d02 0x93409980e10f0e 0x1b9c64981e70132))) (q (q (w 0xc2070c0c907b6 0x3c419080e10722 0xf6c20a8413032e 0x13c2438109043e) (w 0x2ae41db84a681c3 0x10f42fc86550656 0xf6c209895512d6 0xedc19540f1890e)) (q (w 0x3c438b8105094e 0x104c2fc89550b8e 0x38424383db082a 0x9ec38d404f809e) (w 0x3845e3827081c3 0x13941d484e681c3 0xe941d084e281e3 0x139c11a84e2820b)))))) (q (q (q (q (q (w 0x4462ab88528213 0xbe017803109cd 0x1b8a0aac6bf0a1d 0x8dc2bd41f78aae) (w 0x1ffc46884e4843f 0xf7c01742338212 0x9c6175895c846b 0x556257855702a9)) (q (w 0x1aa159c0590595 0x1ba138c13304e2 0xb2e02782351902 0xb2c1198cb3005d) (w 0xb2e02784f5009e 0x1e3a175c33b0941 0x146a184c23b0c2e 0x10d2190c1e30a82))) (q (q (w 0x15dc1a4878b0c32 0x242c2d8433f86c6 0x13c165878b067e 0xd261938412867f) (w 0x2952088c11110a9 0xedc2d1859b041a 0xcfc27685f90ae6 0x1722106c04f0596)) (q (w 0xe8427a84e904d6 0x32cc21e82d7074a 0x1dc03c80730266 0x9ae027820d0b56) (w 0x1bc2bd84f508c1 0x16ac135827100e2 0x23a4027820d097a 0x13d4271420d809e)))) (q (q (q (w 0x83402783a70756 0x9c624a85c284d7 0xb2e116823109c9 0xc219fc4990b85) (w 0x1cd416583918746 0x83424582330212 0xba1d0c04f04d6 0xe42017c48b0016)) (q (w 0x8cc01783a103ca 0x9ac106848b0212 0x7a4150402f809e 0x13c27a802e83d3) (w 0x7a2017c04f11d2 0x7a603a806f049a 0xd1c01582c9181d 0xacc1b3426b869a))) (q (q (w 0x11840998c0f058e 0x17d413584e10062 0x122425e85ad0b86 0x834017833f04e2) (w 0xe8c038426b809e 0xe8a138c4330462 0x11842748071045a 0x87c274422d84e2)) (q (w 0x9ac194822d0ffe 0x12f410684870912 0x13c27a804f005e 0x8b6474804e843f) (w 0x6140f4421f843e 0xbc25e821f0262 0x3112017c04f041a 0x1f9c40141e989ea))))) (q (q (q (q (w 0x29f2106c82d102e 0x87e0dd827b152e 0x782135c5791715 0x19fc62d40098012) (w 0x2f41fe41e184c2 0xadc44685d684e3 0xd9e15b87c4867f 0xe4643d85291105)) (q (w 0xe8644089eb10f9 0x17821d1c9db1069 0x29ec5b043a595b2 0x10ce3f185b48767) (w 0xd6221ec6e10dad 0x72a0f9c1f30d42 0x25e443b41cb8502 0x4d612181348503))) (q (q (w 0x6e41acc0370399 0x17841d985dc88c3 0x126e4db88468767 0x9aa24bc4f7092d) (w 0x1e8224fc4bd09ea 0xa9c31144a7895e 0x188c15382da89c3 0x2122153cc950faa)) (q (w 0xbec4c9454185f6 0x175e4e889ec8b47 0xa4012840d0f6d 0x161c60087d4881b) (w 0x17fe5aa89410b12 0x982303c3c10dad 0x1866312860501aa 0x2852232c00b08c9)))) (q (q (q (w 0x14d447b461d8d1a 0x195600587108a6b 0x4ee0b2813b0341 0x215a0b2c6491699) (w 0x59c13041a18a82 0x19fe2ab89ea82cf 0x7e2350c5f7177d 0x1b7645e86bf8d06)) (q (w 0xe162ee83850951 0x1b5c3128ac50c75 0x26b44ed8453057e 0x6944f9890d095e) (w 0x216a36fc6ef182a 0x87a370c3c50786 0x1c22371c4bd09ea 0xb0423646e7856e))) (q (q (w 0x17d437fc5df0bba 0x17842a2846c8e13 0x22e298808a8a8b 0x235a138c3d904e1) (w 0x30c04e87119712 0xc0a04ec3d507fa 0x30e07783fb08e2 0x1dc0c1832b14a5)) (q (w 0x27438883d50186 0x171c53084f504f6 0x30e1ea895f0b86 0x3ba388c3d50e21) (w 0x25944df47178306 0x16c556471b854a 0x17ac56382608e57 0x1a5c477869b0d06))))))) (q (q (q (q (q (q (w 0x30e2fa80c28e6b 0x1d9e31086f50991 0xe923c3ca210bd5 0x1dc07743a588d2) (w 0x20aa077c7110656 0x1b8453f478b8e7e 0x1e8617d884a8f37 0x216a3f1c77307e2)) (q (w 0x14a443448358ebe 0x1eb4414488d90de 0xe8e1d1883a8f5b 0x2132466ca5909d1) (w 0x8d23cdc79b0dc2 0xaa427042358b56 0x13865518bda8553 0xd3247bc38707f5))) (q (q (w 0x2ac0be43a98752 0x5f633a82a504aa 0x42620881830211 0x2a12208c97d1351) (w 0x11dc3c3490b88ce 0x15c0f18c3092bb 0x261e4ce851892cb 0x4324ccc46907f5)) (q (w 0x1ea24cec0c1032a 0x9244c449ad87aa 0x21232ec00b0cba 0x9ec32e498988d2) (w 0x26be2fc801a8cbb 0x2f624e2c3c50e41 0x13fc1a549c78796 0x2c01889ad0056)))) (q (q (q (w 0x183c05887668697 0x1c942fa85dd0a46 0xfc422184450882 0x89401082fb07da) (w 0xf044d687290d2a 0x2c3d483db0fd6 0x1d5433b86c70c92 0x11dc2f7875b0c2e)) (q (w 0x1dfc0188bc70832 0xc6c0058bc9001a 0xd2c18d8a0b0696 0x1ca42f787550d8e) (w 0x106423b83c1135a 0x1ea43bf8031178e 0xc6e0058bc9001a 0xd2e1e58479149d))) (q (q (w 0x2b45ca809b0cf5 0x26e1e5811d019a 0x11ec068861d02e1 0x22f2056c11b0316) (w 0xc6c62880d193ae 0x5c45308aee82e3 0x2c5e4800d0efe 0x43a0b8c65d0e4e)) (q (w 0x1b740558aef04fe 0x2b8432e87270dce 0x845e381710bea 0x2c34a802b044a) (w 0x1512015c31b18a2 0x16d4356410f914e 0x13f41a641718056 0x13c4466431b877a))))) (q (q (q (q (w 0x23bc0058031141a 0xbc21a6c1710e5e 0x1042f1859d0546 0x261a178c5f708b2) (w 0x314423b84650b56 0xbc43f58bd30bd6 0x236c4e186550a7a 0x1cbc477802b069a)) (q (w 0x17dc0b8873b0c2e 0x5c439788ef14b2 0xbc65f681708057 0x195454e895711b5) (w 0xc450682f1159a 0x340b8872f11de 0x7e2015c00b0056 0x2c34a82250042))) (q (q (w 0xac57081710e66 0x8608786fe8017 0xae2f0846f1541 0x257a087c4ad1389) (w 0x43c42141718bea 0x169c51442259082 0x286421f83f10bba 0x13c11242f185f6)) (q (w 0x6b41f182f109ea 0x19cc33c88bf016e 0xa8c4d3867b0c2a 0x8960b885f50056) (w 0x1f4c3fc83b10fb9 0xd3613d882285e3 0x9401382630f4d 0x94c0a480ba84c7)))) (q (q (q (w 0x2ee0d2800501f6 0xec623c88e117a5 0x11965e9890300a9 0x98218dc0370635) (w 0x23bc45185eb080a 0x139c0d589d8880b 0xd640e5446f8aa6 0x11ee25e8b8c8397)) (q (w 0x106a2a2c47910dd 0x15cc005441b95ae 0xeec2cd45738aea 0x1c4005453f8a7e) (w 0xec2037c06f00e6 0x155c43f40718796 0xec60c28a1080e7 0x15ea2bac3df00dd))) (q (q (w 0x1ffa2bdc4e501e2 0xec601884eb0762 0x17be2bb85790015 0x104a30ec557101d) (w 0x2af2084c4170212 0x25f43b944b7896e 0x1ae035806e8cab 0x181205fc0bf00dd)) (q (w 0x1564123465d973e 0x19ee48187828cf3 0x210a204c4090535 0x1a56423884b173a) (w 0x96a1cbc2cd072d 0xf74037425b856e 0x1ab62bb8aa887bb 0xbce30082f30c45)))))) (q (q (q (q (q (w 0x1c963af8ba5103d 0x1c9e25684b30369 0x9da394c4f71889 0x2a0bac17702ea) (w 0x5f22b7c56f0ae2 0x60c005417d8c0e 0x313c4b84183874e 0x93403743a78652)) (q (w 0x15c632b8690849b 0x10b2303c4f517ad 0x21822b8c28b0ae2 0x11fc1b5469197a6) (w 0x77433586b900ce 0xeac08441dd872a 0xdae2798325112e 0xe5642e847910cd))) (q (q (w 0x2a016c0e70059 0x1ba073c573132e 0x17cc2e140a98152 0x11a41cc89988757) (w 0xf14405439991d6 0x13ec1d545f3900e 0x2c8a1cfc39f0757 0x30f235cc4bd0652)) (q (w 0x13d42e1475f86aa 0xadc05b87c48ecf 0x1dfe2c988768ee7 0x298232ac0b70ca9) (w 0x2401747838bea 0x29e23ffc5f50f53 0xeca3ffc7ff0bea 0xeac3ff802f0bea)))) (q (q (q (w 0x7a402743b388b2 0x226415b8a3c919b 0x13d4125821e91b7 0x191c1a480a2843f) (w 0x1bc1ef804f090e 0x2e143d089b48147 0x321c1828859102a 0x228c10f87de87bf)) (q (w 0x26cc36184ab095e 0x87e05b83c31276 0x2dc10f873f105d 0x87e05b878b05f6) (w 0x1e2e30e89631005 0x1f7e416811112c5 0x1f7c10f878b1021 0x321c027802f07be))) (q (q (w 0x87e051806f0766 0xf7e408878b1029 0x20a23c5c0b70fed 0xc145c28865181a) (w 0x1fdc3c587de8fef 0x87c3948c8707be 0x13c01783b30146 0x82455640a3845a)) (q (w 0xe4085c10b133e 0x87e27a827b17a2 0x13a116c36b12dd 0x28e051827f0b42) (w 0x2d7c2be845508c5 0xf7e051860706d7 0x42e27a827b0215 0x2cb2231c57309d1))))) (q (q (q (q (w 0x1ca622a848717ae 0x17241b5c27f06d5 0xecc2a58c9b0146 0xdac051454b8146) (w 0x152c27d85f90b96 0x234412583b086d7 0xc9c56081850daa 0x1d1401843b1910e)) (q (w 0xec42d686d48063 0x221c1938031030a 0xc61ee827d1582 0x13cc192846f12dd) (w 0x1b9c21f8b1084fb 0x2ac37343b19352 0xf661ec806e88df 0x2a8236ac4bd14ba))) (q (q (w 0x1772239c5e108e6 0x11cc16088a71342 0x1afe35f825e8e8b 0x21aa138c2710019) (w 0xf541eb8861128a 0x181c43984ad0782 0xc0c05e88f68fbf 0x9c416287df001a)) (q (w 0x9c61ee8ac0801b 0x1b6c2f5886108ee 0x149c412874111de 0x110c4d487470d06) (w 0x13c43583c510e6 0x1f1c00688550c0e 0x363c887f51102 0x17b623c85ed17a5)))) (q (q (q (w 0x1322006c7830019 0xf962d385d107ca 0x1f7e00585771185 0x1f7a036c3c300d9) (w 0x1fcc47c47df84d6 0x204438588548fef 0x1f1c3fa8881001a 0x282443248c38f22)) (q (w 0x21bc4148c8d102a 0x34408479b8f36 0x212c1a5886491c3 0x23ae440887710de) (w 0xf14220836f0cc1 0x110417b866086df 0x2dc19f42f7878a 0x236046806e867f))) (q (q (w 0x1ba125c24b00dd 0x4cc03740a18142 0x2f605e806e8267 0x1ba096c12d00dd) (w 0x49c03741238246 0x49e124839680df 0x32ba1cbc4690d41 0xf7420d46a187ba)) (q (w 0x23de1e686b08837 0xefc1ce848d14a5 0x2dc45b689a2873b 0xcae26f832a877f) (w 0x132c26481a505e5 0x198c0da42f391b2 0x258e2d383e8928b 0x26e24b7c0b104ad))))))))) (q (q (q (q (q (q (q (q (w 0x2fa465149718822 0x17424c3c0c512fb 0x2434225847506ee 0x26aa4cbc5b90e62) (w 0x255441540b5816a 0x1d1c36383ed05f6 0x26b64168443078a 0x18b24d9c3af0671)) (q (w 0xa5a4dac39b043a 0x258c5cf429788a6 0x22a463d4963834a 0x26e43c1883a9373) (w 0x17e454149b99066 0x20dc2ac899a9387 0x271641683c5095a 0x17ac2f4847f0eb9))) (q (q (w 0x188c3198755171e 0x17440288b1f0a6e 0xeac41d8443135a 0x1dd43ed87ab138a) (w 0x20c441683c5095a 0x26a23aec833009e 0xe7a32ac4430caa 0x31ec41d875d1372)) (q (w 0x1afa3aecbc91066 0x205c3ba87db0f56 0x200c13f8884935b 0x1bdc38581ab0346) (w 0x1f6c3d588170d7e 0x121c20941a38eea 0x68a385c32507b6 0x68e0d6883b188e)))) (q (q (q (w 0x20ec1f18c450419 0x12ac559420d835a 0x1f644d688ab0356 0x1eac0d6883b041a) (w 0x100c3ae87750fb6 0x205a0d1c1a30786 0x191c06480eb0fa2 0x6b441d84431062)) (q (w 0x1f6c3d581a3105e 0x68e3ae84f50eea 0x1d72106c24b0dc5 0xe0c1ce46e38ece) (w 0x98430385988707 0x2ac0fc8a170d06 0x1b8c2fa883b0dce 0x1dd43ed87ab102e))) (q (q (w 0x68c416843f0eba 0x166646f82768347 0x68e3ae81e90345 0x6b2371c6070eb9) (w 0x22163ae87d989ea 0x20ba4d6c477148d 0x1b745188a73158e 0x221441d81e9102e)) (q (w 0x1d743ba87db0f56 0x1eae37188030346 0xcfa442c8e90eb9 0x1eac41681a317e6) (w 0x6b441d8803110a 0x68e3ae84f50dc6 0x27e41f68b0d179d 0xfae26283ea867f))))) (q (q (q (q (w 0x142371c5671225 0xca3aec5b5125e 0xdcc1fa8339016e 0x2b2430d862106f2) (w 0x245c4db81a7034a 0xe2a3d5c2fb0b4e 0x1241bc837105e6 0xe2e2fb898886e3)) (q (w 0x1cec30b89870e61 0x1ea401c72f11de 0x134203dc9830ace 0x159e310808b034e) (w 0x203a442c2451855 0x14a442249138a52 0x260e2948852925f 0x21c24c3c52910bd))) (q (q (w 0x14a429c87f112fa 0x14a429c88ac9313 0xf7410d84169373 0x27261ee8416938b) (w 0x167a294c52910e1 0x8a448784970682 0x312c0c0800b0ae6 0x30d412584ef14fa)) (q (w 0x90c1fc41818376 0x30d4277800b0ae6 0x5f41d142298376 0x9dc39882cf121a) (w 0x7c255802d0b7e 0x9ec1c8824b0376 0x1d8c1148181056e 0xe42016c5cd0a46)))) (q (q (q (w 0x60413d817d91f2 0xb42e685530a46 0xc944e4402d8ec6 0x23a41c8418181d6) (w 0xb449742299436 0x16e4184873a805b 0x5f2184c5cd0722 0x1d8c47485cd0aa6)) (q (w 0xd06474876282fb 0xe8e27881bb09d1 0xfe6246848f0015 0x1d8a438c3dd15a5) (w 0x1052114c5cd0452 0x139627280eb0b56 0x173c1bc85af1371 0x23bc30b896d129e))) (q (q (w 0x1cbc39d8c91121a 0xe422e7c5b70e62 0x1d8c2e685cf09da 0x6f4166822909ca) (w 0x29c2114c17d042e 0x8a4005818507ba 0x24c20c2c871064e 0x9da114c0ed07ba)) (q (w 0x8a446f84e581d6 0x6160c288710496 0xe8c52288e90611 0xcbc3b1852309e2) (w 0xb60c2817d005a 0x253c29b8bf51371 0x1eb42de872f1146 0x228c20385cd005a)))))) (q (q (q (q (q (w 0xb43d685bd0e5e 0x16f20bec6030b9a 0x5f60be81859922 0x17340be83410721) (w 0x8a649b89a682fb 0x2622184c17d0a51 0x24b41848c791316 0x26bc3b1434182fa)) (q (w 0x1b4c3aa8bd289db 0x1d8c4548913139a 0x13b43d68309062a 0x2232276c3cb0b9a) (w 0x13b62e684ed06d6 0x148c0278c9b11cd 0x260a294c17d0ec6 0x5f4489809d0caa))) (q (q (w 0x22342768987065e 0x1d8c4e185cd0a52 0xeec1c38178813b 0x1d8c2fc830300b2) (w 0x221a04ec32f013a 0xf7404e8ac1170e 0x13b44c3832f02fa 0xe1e4548762813b)) (q (w 0x3bc38887170825 0xf540be843f142e 0x1eb459b85d48777 0xeec4d445cf8b9a) (w 0x8a431989830e8e 0xadc489817d125a 0x260c1dd85ce8e2f 0xf7415b8717078a)))) (q (q (q (w 0x14a4446809d070e 0xcbc2e684ed130e 0xaec40185d4813b 0x1b8c51d853912fa) (w 0x2314477823918f2 0x1cdc397890d0d5e 0x262c4c385b50e62 0x2741c88309125a)) (q (w 0x136211cc17d0b9a 0x17aa111c4dd0446 0xaec2ea84490c6e 0x100c29b89b90076) (w 0x31e4398890d0472 0x24b439b88c50dc6 0x1cbc477806902fa 0x17c0fc42398612))) (q (q (w 0x1ccc4628c790472 0x24b44c585b50e6e 0x5f404e83910612 0x123c538409d8b9a) (w 0x10d455583468473 0x258426c84770616 0xb8c11d859f0aa6 0x11240a3888d07ae)) (q (w 0x1442ea8983087e 0xc2449685230576 0x1cdc4628731121a 0xef42da873b0c2e) (w 0x173404e892f0ec6 0x154c00e414782fa 0xd0460185e905c2 0x24b4291814700f6))))) (q (q (q (q (w 0x2314398830902fa 0x185c39788ef0e6e 0x1d8c1de85b50e76 0xd0200ec09d125e) (w 0x1ec44681d3044e 0x2314477801d0082 0x1cc439b872f121a 0x5f449685cd0b6a)) (q (w 0x15fa00ec5b30612 0x16942cd81c50752 0x17e41de822b0b96 0xe4427c817d0a46) (w 0x24bc3b185cd003a 0x28e4123401d813a 0x12b417d8b6a8083 0x41c1c2409d816e))) (q (q (w 0x1052083cc3f0802 0x2cdc44c4147931a 0x179a0bec00d0a5e 0x2b0c2908c210ea6) (w 0x2c13a88d1045e 0x11dc24681c10656 0x221c560814712d6 0x5f404c823901ca)) (q (w 0x13d413f8a6107ba 0x2620a3c1a317ae 0x1a34443897502d6 0xc4c1878683143a) (w 0x15843aa87530616 0x1ff442588770efe 0x340d181470f32 0x51e5eb84f507ba)))) (q (q (q (w 0x221c06482610131 0x21dc4bd830b082e 0x3820b5ca1d0d06 0x38611c8ac1091a) (w 0x17ac3aa889b02d5 0x5ae486800d08ee 0x5ac0bec21b0829 0x2bdc5eb84f507ba)) (q (w 0xf740a380e10132 0x3863c18bd709ea 0x16c20a3c30307f9 0x38407784df0142) (w 0x2cba050c5c307aa 0x9ec05040ef87aa 0x2862e385c301de 0x182c2548c690739))) (q (q (w 0x3be0708b25142e 0x3bc23386a1028d 0xf540508413091e 0x321c39f81a28143) (w 0x5ae3508a1681df 0x17ac3aa86771575 0x22414e81a30383 0x13d40dc81cd17f6)) (q (w 0x1c44498847718aa 0x1cac15981e711ae 0x2a6c0b5830300b6 0xe45928a170156) (w 0x2842fa83d501c2 0x235c5c08146838b 0x71424a846708d6 0x2861ea80e10142))))))) (q (q (q (q (q (q (w 0x51e2ad847d12c1 0x11ba0e2c4f712e5 0x8ae3fa87910f8e 0x8be47783d50d21) (w 0xbb4117822b07f9 0x1d1c3a086490992 0x21e4257801d13b6 0x8be006839e8457)) (q (w 0x2204115854b10d5 0x13dc4cf422b845e 0x9d62fa8020845f 0x2bd4005873d14cd) (w 0x1ac09981270876 0x1002035c3d714ba 0x1fcc43b42e38676 0xc4e27a8c9c8613))) (q (q (w 0xcae435855710d1 0xe945a58107073d 0x41e2fa85c708d2 0xcee2fa83130b85) (w 0xcec43e82b7191d 0x62c62d43418aae 0x112415c88ac868f 0x14541958447068e)) (q (w 0x15741a0874d0c2e 0x187419d887d0ab6 0x316a15cc43f0aae 0x1b9c539834181ee) (w 0x26a43a68617069a 0x1f0c18985c90572 0xcec43e87f10f1a 0x21f215cc5570c3a)))) (q (q (q (w 0x18742ab833b0ee6 0x3ba1a6c2b90222 0xd342218869005e 0x187419d887d016e) (w 0x3be15c81110aae 0xae651d89030815 0x3be077831317ad 0x8ae07782b70455)) (q (w 0xf14221874b1295 0xadc41b802f0656 0x1fd43c887c711aa 0x44407788e1016e) (w 0xcec440422b8456 0x285a077c0ef0456 0x241c52381e7092a 0xcae47a8a928627))) (q (q (w 0xa6416782cd0015 0x26004804e8533 0x80a020c0410b19 0xf54116433b8d82) (w 0x9342d8422d89e6 0x209445e8860869b 0x2e7443743859022 0x11741ca8479070f)) (q (w 0x14dc4d28ba6873b 0x20a40688864874b 0x52408040d1902a 0x2ba463243a9828a) (w 0x244405283648777 0xd962598720814b 0x621fec2690015 0x12c432e401984f2))))) (q (q (q (q (w 0x105e36b879d0eca 0x199c09080110511 0xec34684170ca6 0x24345b8806100be) (w 0x130c12c40118dae 0x19d436b80110162 0xabc221890d16e2 0x441f382548023)) (q (w 0x243449c8675055e 0x2f4c5af87e88023 0x23bc5478a170fca 0x26a416f843f0d2e) (w 0x1fc33a890d055e 0x4600887e10102 0x14bc3e3843d10c1 0x285c471819b0986))) (q (q (w 0x4c31080ab087e 0xabc33a89a304aa 0x24140a082b10022 0x22644d483790d1a) (w 0x269c4704141921a 0x50444d819b90aa 0x2f244868675055e 0x96654783fa8283)) (q (w 0xa263e587951125 0x2a2158c67511c5 0x108c14340a981d6 0x19d412a83e70c76) (w 0x130c36b81fd0d1a 0xabc2ea8b7106f2 0x441588015121a 0xabc15685d48023)))) (q (q (q (w 0x460088675121a 0x2bfa00ac5f50b89 0x122c21b41fd897a 0x21bc54c8864855b) (w 0xac60768c56855f 0x11b216fc5f50055 0x6ac23d4205840a 0xf9e00e874286f3)) (q (w 0x16d439d86171929 0x108e1e28776882f 0x10221ec2b7089d 0x1062ac80810106) (w 0x9da223c8ef0cf1 0x17200cc26f0032 0x1fb43f0427780de 0x1a0c45e87e50186))) (q (q (w 0x1f5c170869b0aa2 0x1fc13f827b0fa6 0x105c3fc808100fa 0x105c3fc84f5002a) (w 0x181c3b987d2802b 0x105c3fc80150ffa 0x191c06481e08103 0x1fc04084430fd2)) (q (w 0x7a43eb80150ffa 0x10f2040c4170ff2 0x1f5c04087e10e6a 0x1ff420b87f903d2) (w 0x181c3e94081802a 0x1fe403f81e101a6 0x1f9400a87fd082e 0x7a43eb40158102)))))) (q (q (q (q (q (w 0x5620b87f9002a 0x1ff2040cb9d0fe9 0x1fe20f0c7f5173a 0x782224c4170b8e) (w 0x5450185f50bf2 0xf4031803b007e 0x105c3fc805f00c2 0x2fe450b41e18892)) (q (w 0x9544d380ab0fc2 0x1a6c34c8677121a 0x9fc3e982b7087a 0x10f620b87f903c2) (w 0x148c4af88c10fb9 0x9d438485f5115a 0x2dc3f4871b0fb6 0x1ff406187e1009e))) (q (q (w 0x78413f87d3087a 0x5420b87f900fe 0xf4031803b007e 0x1912061c05f00c2) (w 0x1f403f8101088e 0x18c01d803f1406 0x1f9402f8061007a 0x5402787e90186)) (q (w 0xbc20f0c4170ff2 0xfc50185f50bda 0x18401e80630076 0x1f8406187e500be) (w 0x1fe400a804f0fd2 0x1fd40f082f1882e 0x78620b87f90756 0x1f840f080b705e1)))) (q (q (q (w 0x540208a0283c3 0xf4031803b007e 0x30c3f2805f00c2 0x1fe41d580418fea) (w 0x1ffc0f042f1882e 0x105c3fc82f10fd2 0x1f4c454808083c3 0x5450184170ff2)) (q (w 0xf4031803b007e 0x7843fe805f00c2 0x30c4e387e485e3 0x17e4040443d85e2) (w 0x10f43eb827b0b96 0xec01f80151406 0x17c030803d00c6 0x105c3fc81e10ffa))) (q (q (w 0x1fe427d8040887b 0x1fe2020c43d082e 0x206040841711ce 0xccc359864d0201) (w 0x1f403f8083062a 0x18c01d803f1406 0x1f9402f8061007a 0x2d7c05582f10186)) (q (w 0x54027857d05da 0x1043f484170ff2 0x1f7427f80808083 0x280c0f087fd0082) (w 0x18c20b87f9002a 0xec01f805f00c2 0x112c3e04015807a 0x6a4148851a8077))))) (q (q (q (q (w 0xfe4478828807b 0x21b2020c54510c9 0x1c8a02fc86b0756 0x8dc35c4061824a) (w 0x2d22031cc7d05aa 0x2203ec5bb141e 0xa44c240098bea 0x1f3a013c7cb004e)) (q (w 0x17e43e38b9d0bea 0x2062da87ca80ff 0x9c2e3807f004d 0x1fc13d826280ff) (w 0x31e43808689004e 0x2e943d34027895a 0x9c3df802503d2 0x17d43e387cf0a5e))) (q (q (w 0x9c3df87670bf2 0x20e19289c480ff 0x2c02061c3dd112d 0x2dca080c0230052) (w 0x202092c023004a 0x4043d7408180fe 0x1abc367840d0106 0x9c3df87370e5e)) (q (w 0x492040c0810f66 0x1e8c2dc87390c96 0x1fc3e587b30102 0x20407589068103) (w 0x13a2080c0270f7e 0x6ec03f87cb17de 0x49601387bf09ee 0x2ac0c482e30941)))) (q (q (q (w 0x103c07e80ff08ee 0x1eec367864b08aa 0x16e4525872f0e72 0xa462582790f46) (w 0x1f2c0408023004a 0x9c3df824b00fe 0x2d7a0f0c1010f6e 0x2a6407e87bb0156)) (q (w 0x1cbc39c86cf0c96 0x8c01280290b72 0x1edc03f87cb0102 0x8dc06f87a2846f) (w 0x406080812503c2 0x115425081030801 0xbb41d684770f76 0xcd419b840f1532))) (q (q (w 0x1cdc39786af0d9e 0xa407287b70b6a 0x1fc3e58023004a 0x24a43dd41038102) (w 0x1edc03e8a990782 0x1fc3e580810052 0x3f417680ab01d6 0x1abc367864b066a)) (q (w 0x16fc39b872f0e72 0x9401481030f46 0x1f2c08087af0046 0x1dec3e7407d80fe) (w 0x40e0408b4f0802 0x17ec44c81f50059 0x115453284a50f9e 0x103c54c84770f76)))))))) (q (q (q (q (q (q (q (w 0x2ac0c481030f6e 0x3f407f82ed075a 0x940148335066e 0x20401387bf0046) (w 0x1cdc3578731121a 0x1ce4325872f0d9e 0x1f2c08087af0b6e 0x92c625402380fe)) (q (w 0x8c3d18279004b 0x98c01387bf00fa 0x8e03f87cb113e 0x9e05f812302c1) (w 0xa1c14581f10a15 0x25c04a866b0dae 0x2fd41cd8a7700ce 0x17a42f58261080e))) (q (q (w 0xa600a80230d1a 0xb627b84bd0fbd 0xd5a03ec4771201 0x188203fc023002a) (w 0x543114081802a 0x25e00a8624812b 0x18a2025c0150095 0x5403340fd802a)) (q (w 0x5431340678046 0x5430640ff8046 0x8c31641018046 0x543184103802a) (w 0x5444841238046 0x8c2fe41258046 0x7c6011860483c3 0x8de01180151569)))) (q (q (q (w 0x1a131c0230c01 0x5453b40078046 0x5431d42918046 0xb8e01188d885ab) (w 0x2be2178c0231591 0x5418b43338046 0x8c00a8760862f 0xcde0118946866b)) (q (w 0x30da1abc0231589 0x8c4ac439b802a 0x545fb440d802a 0x8c37a44178046) (w 0x5401181f8887b 0x8c00a8ab083f3 0x540118712888f 0x5401182148893))) (q (q (w 0x540118636842b 0x119e00a8608889f 0x67600a80230339 0x11ae011801511a9) (w 0x11be01180150fa9 0x130e01180150a4d 0x136600a80231155 0x137601180150fa1)) (q (w 0x1c3a26fc0150d61 0x5444a44ed802a 0x142e01185fe89f3 0x1862153c023054d) (w 0x23da28ac023002a 0x5409d4527802a 0x8c36e413b8046 0x8c36f4529802a))))) (q (q (q (q (w 0x543734545802a 0x545e645518046 0x5405d45578046 0x22e00a808a8177) (w 0x772154c0150551 0xec20eec023002a 0x1bda1d8c023002a 0x1afa2b0c0150046)) (q (w 0x25f22bfc023002a 0x26d22d2c0150046 0xbca2d8c0150046 0x1d7a179c0150046) (w 0xcfa2ddc0150046 0x2f0219fc0150046 0x159a2e2c023002a 0x541b84567802a))) (q (q (w 0x543d543718046 0x8c05245c98046 0x541444023802a 0x11e41ce886a802b) (w 0x154443240a588ba 0x29452742898f02 0x202c2f688048b97 0x78404045cf82b6)) (q (w 0x7e434184c28bcf 0x1ce039887a8bf7 0x1ca2fec14d05a9 0x40c5ad407381de) (w 0xa140ea851e8bff 0x1764602854283ab 0x7640eb85ba8a3f 0x151e2a385e28b77)))) (q (q (q (w 0x3760c980dd0219 0x436091865f0365 0x21aa0c9cb370761 0x5c443741b39112) (w 0xa8c12a43b18ee6 0x17c5a6886905be 0x22fc33e841110de 0x210450c86c90d9a)) (q (w 0xb7e05b85b30762 0x219a1d8c8af0bd1 0x9fc4378b9d0b42 0xb7c40588a910d6) (w 0xb7e16f880b0f06 0x2e922eccb9d10d5 0x7a440f85510682 0x202c0d9874d0c2e))) (q (q (w 0x14bc2ec88670c0e 0x21ba0d9c86b0f0a 0x6ce2fc81b30bea 0x6cc2e145d98df2) (w 0x294438f881e8c03 0x171c42d855904f6 0x180427a88670142 0x210440585d910d6)) (q (w 0x213c0d9895f14c2 0xc5427c41b385be 0x284433885b117a 0x9ec27d84f5103e) (w 0x257c2e385c31082 0x2d4c2e242df8f0a 0x2e9435a80cf062b 0x7a440f82b70e4a)))))) (q (q (q (q (q (w 0x21bc2978b9d10ce 0xb7c2fc85f510d6 0x17d41c340cf81ea 0x2f5c43384fb10d6) (w 0x33c4058a610c0e 0xb7e05b8550819f 0x2e7443588a91016 0x33c437884f0f0a)) (q (w 0xe1c4748866870f 0xcd449d831489f3 0x202c5ca825b068e 0x1b1c15b884f089a) (w 0x1d0447787470cee 0x6cc44d874d0c2e 0x13e4435886f019e 0xe1c43384f517ae))) (q (q (w 0x1d540b288688367 0x202c2ac85e9044a 0x33c42785f514c2 0x21040d985b300be) (w 0x6cc0d6886709fe 0x13d40d681b280bf 0x156c092405f80be 0x17c2da886c819f)) (q (w 0x6ce39981f882cb 0x23fc436425b8b72 0x1e140d9431580be 0x6ce02f886d0b72) (w 0x8240e8438790de 0x3f433841cf839e 0x9e406f827281fb 0x7462d583fa81bf)))) (q (q (q (w 0x1cbc25b88a309bd 0x1c4a242098e62 0x2c405c85e6800f 0x13e61ec88b8896f) (w 0x68a140c6fb0501 0x1c2c02745ab854a 0x12f41eb834c8bb3 0x15f409486fa8bcf)) (q (w 0x38443288eb14a2 0x13ec18482c51096 0x181c43b84ad17ae 0x1bcc2188c868253) (w 0x2842be891505da 0x21dc1848129065e 0x11dc34186c489f7 0x2a6c39488e5191a))) (q (q (w 0x2d7c0948c4709fe 0x13ee27d86950612 0x180627d80a111d5 0xf04130892312f1) (w 0x1b5c4328683143a 0x164c60587550ea6 0xc243008c471052 0x13ec02f8877095a)) (q (w 0x80c02586c08613 0x9642f385aa89f7 0x30cc5bd83d70a96 0x1a0c33a875517a6) (w 0x7a441488bd0d02 0x21941848129102a 0x96607f865a8253 0x241c0f3849503a1))))) (q (q (q (q (w 0x79e0508a47045a 0xc2409484f50b86 0x8b620b80808253 0x17a094cbc90251) (w 0x21dc02784ad116e 0xfc2184c12910b2 0x1e6c1e283dd129a 0x205405b87a100be)) (q (w 0x125609488591052 0x2d4c38d818b0b89 0xa94440815b0d6a 0x107401781a311ce) (w 0x216405b84f5092a 0x107641488150252 0x216424ac0b70611 0x1e8440a841d0252))) (q (q (w 0x12da20ec12910b2 0x69c0d2897b061e 0x1bb445488b31102 0xd0c39086fb0882) (w 0x212c3cc83090dae 0xf1443b84ad0f42 0x4a442c804f00be 0x9640c74309883a)) (q (w 0x1074303830884b3 0xc2409488cc8613 0x205410f84948687 0xc2409488590f42) (w 0x231c1858280843f 0x87c01888870f3e 0x17c1e2830907ba 0xc609488590686)))) (q (q (q (w 0x3222140c38110ed 0x2194020828111d2 0x21643d0884b0062 0xc1443e83430252) (w 0xa06454821e8063 0x87e10f88a901c1 0x220410685cb10ed 0xd0c02f83c50612)) (q (w 0x216410f88650062 0xc6140884b0252 0x2e1459981e910ed 0x10f43e6421f8252) (w 0x20410f882901aa 0x1040948b850f32 0x17c3aa86d300aa 0x4f4215421f90ca))) (q (q (w 0x1d54363844507de 0x2812140c7530d76 0x2202184c2fd0882 0x12c4264434392b6) (w 0xd0c18e838185ea 0xcbc353821f0a66 0xabc32488810062 0x2e1402082810da6)) (q (w 0x17c3aa86c70612 0x87e094885910ca 0x1924094838110b1 0x154c4bf80ee8703) (w 0xfbc101858a87df 0xe0418e86a50d7a 0x8fc1a1887709e6 0x1e6410f80950a66))))))) (q (q (q (w 0x19244408031065e 0xabc18587570e3a 0x2e1402082810da6 0x17c3aa86c70612) (w 0x87e094885910ca 0xc410682c501a1 0xc641c988770742 0x1c14157821f0ab6)) (q (w 0x22043aa87530da6 0x4b414d40d190ca 0x10406885ea843f 0xb14152814e8083) (w 0x20a401881a310b2 0x21944668129005e 0x1472020c1290082 0x12ac03e40d1895a))) (q (q (w 0xc9413e80c307de 0xf1441480d110ee 0x4a442c85d900be 0x311c018804109fe) (w 0x255401840418062 0x1060b880318082 0x206c25783c51241 0x1f641188011032)) (w 0x34601885f51279 0x94c3c50c79 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18790686725),(3,30830043577577799233454084),(4,139104932905179),(5,13825851550),(6,136905305038960),(7,1720437187243892823),(8,27985420347),(10,614054530138126393590352691218),(12,7896062248094149165211),(13,140754200436919),(14,15704498285),(15,1085498367583994039),(16,140754468823227),(17,1032476148312995015457287454724),(18,127005942538390),(19,8117526762517664358557),(20,1032557456617149014059214192664),(21,140754468823228),(22,129208120058014),(23,136903896236219),(24,16913473660),(25,17716936713),(26,17717329929),(28,13423018121),(29,1531292598487629901),(30,130857656139941),(31,623982232805936190179303374902),(32,16711753852),(37,1842014031989407748),(38,16980517051),(39,136904634491092),(40,208915598581789),(41,10330568524683647590420),(42,188022595969046),(46,13691617436),(47,16711893082),(48,76473229051235223454605467),(49,581901641826318762526434058398),(51,222656339492894),(52,25636429871),(53,8670960626972329730231),(54,227054990303311),(55,12550643867),(56,6107619398),(57,131957099790447),(61,1720571877149917263),(62,579420018833514912185183854646),(63,7017978670445036409790575547867140),(64,1747438439814627332),(65,127008023060633),(66,1153060609002922204),(67,1297054836503805975),(68,16107577515),(69,1747458785141817348),(70,19),(74,1769956437951479812),(75,1783467236833591300),(76,1135039062929227830),(77,3357699267572028088339),(78,463917496366866457),(79,122608030015637),(80,1121528263040737480),(81,136904902926548),(82,9298240003518651613279),(83,12618036868861838139465),(84,7933045808234115580052),(86,409875398806200345),(89,153933574250518),(90,4464526443738176921625),(93,93090387505628592942022660),(94,14295441557),(95,14295474325),(97,127008492937417),(98,175928102060061),(99,116558702772373),(103,1765473183785664542),(104,16711606396),(108,10256777031044749778962),(109,10256777044239291965458),(110,87421443276936),(111,100617260679321),(112,1121528263040630937),(115,77380144830941916288368798),(116,14429708439),(117,14429905047),(119,136905305702511),(120,1044962122311262374),(121,93096586350329960673747004),(125,20669816852),(126,1373639670742876164),(127,220457316237342),(128,224855362748446),(129,213860246470686),(130,1044962122311262411),(131,139104932765883),(132,70126220951342273326072006),(133,136904701304968),(134,2877935295169953021982),(135,227056064094293),(136,1080992567657357396),(137,1369155863465828398),(145,217708537167902),(146,215509513912350),(147,1058448729051619482),(148,229255355785301),(150,12550660251),(151,13135613073079688339529),(153,14698373275),(154,8892402604705205051562),(155,1540278906820091977),(157,351306061917151256),(160,229264885522491),(163,66528037527631),(170,62129655603274),(171,8855437067760981745813),(173,391859900852396057),(175,122060220833975),(178,25234718810),(179,170427993563167),(181,120960709206214),(185,441403346722111556),(186,824256599485063327),(188,1153042464845824152),(189,1477241706377764937),(190,122060220809369),(191,544982289659494429),(192,127008023060663),(193,122608902586519),(194,8389599261),(199,1297054836638056472),(201,7933059333872847085572),(203,1135039062929473620),(204,195720317820963),(205,11364315877667922378812),(206,46733874995221),(208,1117009269243183173),(209,16711630906),(212,1400997),(214,16980582632),(217,14630756442),(218,1324114368627269666),(223,1135035764393869433),(224,6308716564),(225,21475319856),(226,1071983720075436215),(227,21475229725),(228,210560436592665),(229,74961961010680802535850148),(231,1044936280230903944),(232,124809335447700),(233,25636331551),(234,94909384761421351925284923),(238,235231277369251942769885536290),(240,1751936541212688388),(243,9482747982150824026325),(244,16711999671),(247,1342130966160039973),(248,1787965338231652356),(249,3320792278522405650501),(250,132506923622583),(251,7584178250),(252,28186746884),(254,1085496718316462281),(256,1513271052884099148),(257,1513254010252525640),(258,139103053521067),(260,113945058937833383965155332),(261,131954080358574),(262,136904970133687),(263,1548453),(266,841827035144198526891075059716),(268,6491148592604404979902785710686226),(269,14429659287),(271,855787295844221087),(273,1612345298024710191),(274,1139547610693672985),(275,208915598630941),(276,441399498229907481),(277,1121528264315084911),(278,33551639439835496391606276),(279,8523301086746266435720),(281,8560329705973794463902),(282,127558852763859),(283,225330175238654026754770034692),(284,118211594346655),(288,1369155862660497452),(291,210014103625815),(293,1499315),(294,1532083),(295,210014304919631),(296,8389492830),(300,2877899259225504448536),(301,8389599236),(305,1769950939722170372),(308,1062978720179380399),(309,1058473471284887727),(310,208915598770221),(312,122060220588185),(314,139104932946107),(315,112162736799899),(320,14130629348859973353501),(324,138552827101204),(326,53881573138470),(327,208915598516284),(328,767556375221621368084616118290),(329,231452902391833),(331,13134626769917887266893),(332,7600905337914900496554),(339,7971779290015281558481987357081604),(340,1769956439092584452),(342,990912328638914714),(344,8818602140153620652183),(345,16913113277),(348,47834258989081),(354,16711753881),(355,846779546229661850),(356,14228742341),(357,1044962122311000235),(360,12819316918),(361,9445872498505571590354),(362,28110846098317549125206020),(367,68725181194244),(369,216060678782980),(370,68726725263420),(371,132506655146159),(373,8191345271159337296032),(376,1751946989861617668),(377,118790096345330748506652676),(379,544985588395778121),(383,11953868503918762827842),(385,13691846853),(386,138554169589859),(387,14228750533),(393,1157552112257376457),(394,14630502490),(395,255041944849009797557095907332),(397,132504641650841),(399,12027736550504854511682),(400,8892402629447102455981),(404,117661570236615),(405,68727060938859),(406,227056735150159),(409,1769961388371099652),(410,382843903960907794),(411,215529915031585),(413,1837513183423201352),(414,544982289659494425),(415,841827035218026043279140995076),(416,1441220601913204757),(418,8120655892),(419,175930249306137),(420,1040453574143393999),(421,508963388849315913),(422,15168323771),(427,1787979085415464964),(428,8560194570494498078873),(434,27716632611),(435,8389361684),(437,16712024283),(438,12765570287405265166362),(439,544985588395810893),(440,59157298673058875914757676554776625156),(444,1085496718383702055),(445,126034501605920164077453380),(447,1765429197884588056),(449,8855405546412485181637),(450,11438062307270450151536),(451,16913219674),(453,139104396075221),(454,13355951675504417628234),(456,1135043461243666541),(458,1035947775424774239),(459,1139543211775795401),(460,1153060609002741970),(461,255041340828965974745089818628),(462,76171182108824794016129119),(463,139104932765848),(465,1085498367583764663),(466,563003835665784909),(467,77380144830932569902604464),(468,1261041432714747912),(469,16980582641),(472,7382818854),(473,139104932937947),(477,124829708401977375381536828),(479,68726724976682),(492,1745107),(494,1761491),(495,136904903024859),(496,20670226461),(498,14021128846213328314451),(499,128651250049084),(500,229254751756324),(501,1387163117297508421),(508,14967038126),(510,8707921675710759395486),(514,227054990286903),(515,210027525103663),(516,70729097265501269090730138),(517,1540278906819698713),(518,500954801041260631199203132893817993412636),(520,22885146716),(523,213862461562910),(525,968382783214117014),(528,1531274456948449300),(529,66527634874453),(536,1058466323251134616),(537,66527702081604),(542,213861655527428),(547,225328059175747842285173432324),(548,14093816933753324683294),(551,3505286745255513014302),(553,195719647174733),(558,1135039062929490006),(560,70126220838730839815913625),(561,8892375605648435757214),(562,6107619350),(563,37480131907816965250711556),(565,562996686625120260),(566,16980353196),(567,34155032438489284604035076),(569,1153060608600088764),(570,544986138285875268),(573,1085496718383702182),(587,1071983718397690031),(589,107603253283638882507440213),(591,136904970133679),(595,481936843014291526),(603,25692477869171840758489092),(604,231454378991683),(608,1878069770264944722),(609,11437544332283695521796),(615,23892639749),(619,2523181),(620,68726054076420),(621,13208350698567593484326),(622,68723167903748),(623,93695551441268998171713540),(624,68726724984868),(626,968378385771675814),(630,307042983687591149205452980228),(636,129208120156338),(637,24483625881584896529629188),(640,53171269989661964575387041703240310802),(645,61151384105179070044943191091162890268),(650,6287762401670879278209335369629700),(651,112162871017627),(655,77682819030223540106969241),(659,93695551441271747756089348),(660,562997785868312580),(666,1711436585461522509),(671,9445818464107142906061),(672,1117002666804420677),(673,139104127639708),(674,1878069771271569412),(675,9445872508950931939516),(678,71939757254703061325463722),(680,8388771844),(682,15533275520426828382293),(683,25692219515670119061798916),(688,8388902916),(691,117278939093348055045603332),(695,132507192090782),(696,27808651527893741491011610),(697,132507192058014),(698,1794259),(701,72544183298066368863518886),(702,14698586308),(703,68723168034820),(714,230901468848154),(716,571993285255309899204398399638),(720,16711999672),(721,544982289659535380),(722,8458710628695492840857334798581764),(724,28991832146),(727,210028196233247),(728,1751961284318208030),(733,264946674236744958718098243588),(738,1720424541450518558),(740,7221379717263090432829185857912836),(743,539802309027680648318536876087),(747,1441218408460599341),(748,1121516718168637641),(749,391859900852396051),(758,463920795237392457),(759,131407411994782),(761,981901277200539672),(765,563006583773519876),(766,28110846098317550266187780),(767,2988723862498156331038),(769,3137657),(771,16711999641),(773,88521290481813),(775,21477359661),(776,6308683814),(777,23958790251),(778,3514709),(779,3547457),(783,3252489),(789,175929444130848),(791,11364158203293996851260),(793,28253634642),(794,28723396690),(796,3514711),(800,3252503),(804,3449189),(805,3514649),(807,131957100691577),(808,3219739),(810,68725584338969),(811,3514715),(815,3252519),(816,544986138151632964),(818,3219755),(820,3285291),(826,3416373),(827,3449141),(829,1724935288239349833),(830,3547445),(831,199019188805706),(833,3449143),(837,991237),(838,3416379),(840,1720507013413077083),(841,3547451),(842,1135039062929375304),(846,27918164071),(847,3383643),(848,14430027925),(850,3187015),(852,3252551),(854,8671010170416655884454),(855,3481929),(858,210560503701529),(859,3219787),(861,3416411),(867,3449173),(869,441403347124789316),(871,3383639),(873,3449175),(874,1058472920320794807),(875,27985199186),(876,3219805),(877,68725584355413),(880,119861129420883),(884,25636249679),(885,1080990364607684632),(887,3416421),(888,9150666053125849776186),(894,11437945212580626890836),(895,140754468831419),(897,563010433741979690),(898,3416427),(900,139104932954299),(910,3481969),(912,27716763730),(913,1139539913106489500),(915,161634853437479),(918,1071985919098699949),(921,3449209),(929,68727597793340),(930,1153060608600088763),(935,1477227412391010374),(936,117112082825373),(940,8053252101),(942,68727597604893),(948,210014103592991),(949,195720318378052),(951,12617982821817884336153),(955,8121049170),(959,1720513612228640892),(961,16980582553),(963,6308683798),(965,68726725189657),(967,21475860528),(969,66528037658692),(971,15906439365),(976,1135017065582338117),(978,66499000698574775524999317),(980,1153060609539662011),(984,66527702081572),(986,1878127502812692562),(988,27985240146),(990,126458065084500),(994,68725651243028),(996,25703497810),(998,6577438802),(1004,16980582631),(1009,102767992727026588422127636),(1011,562997787881824281),(1013,981897980142665818),(1015,4612194975768654815305),(1019,1135039055815188583),(1021,51681073487897),(1050,8043744286523381202967),(1090,9445818463005819084973),(1092,208915598811228),(1093,8120975442),(1094,1135035763588440154),(1099,1040453574143393993),(1100,25502392428),(1101,25502392433),(1102,3375225),(1104,544987237797502998),(1105,3383607),(1106,66526292402201),(1107,1139541013624758459),(1108,16712081561),(1110,579387977797812130688010534940),(1112,27716886635),(1114,139104396091548),(1115,441402796966182932),(1116,129208120131762),(1117,1116993324109987942),(1118,170430141227033),(1120,486447589735702601),(1121,1135044011402887280),(1122,3481959),(1124,7382458394),(1125,8120664084),(1126,136903896236215),(1127,140754468577483),(1129,68726859587658),(1131,122060220833942),(1133,8389492772),(1134,195720318345252),(1136,136905304703000),(1140,16712081639),(1142,116554340130821),(1143,3383679),(1144,1531273906789842964),(1145,4058747620859629420617),(1148,991342),(1149,3383390),(1150,3088478),(1151,991326),(1152,60479716966482),(1155,1040449725718405270),(1156,2523141),(1157,999916229023572128),(1158,3416445),(1160,3416405),(1163,66527030706212),(1164,3137913),(1165,8121098343),(1166,50033617985574),(1167,3984960641266122113097),(1170,3129567),(1171,20669898772),(1173,1720545496387960887),(1174,15705358435),(1177,68727597662268),(1178,186923084324869),(1181,1531271707766587417),(1183,13208364209366475923529),(1184,186922815889413),(1185,508966138702184496),(1188,1603350194404778020),(1189,1711436583985127484),(1191,3129423),(1192,3448953),(1193,1040453574143320214),(1194,16712081609),(1195,25636511847),(1198,14965727254),(1200,8121073758),(1201,27985092643),(1202,9335124487216131694765),(1203,100065961246871),(1204,27917778976),(1205,126457461932231),(1207,169330495225875),(1208,563000536795357209),(1209,1071984270166999223),(1211,196819494158374),(1213,196820165517382),(1216,9298276034515498369092),(1223,14094708715207343521847),(1224,210022828949734),(1225,544982289659494420),(1226,116556353429509),(1227,563016479713960013),(1228,139102516822164),(1229,7382777938),(1230,959353042561581192),(1232,139103053717676),(1235,169330495422489),(1236,25502392412),(1237,544986138151632916),(1238,1040449725718405215),(1239,16712081591),(1240,8389599340),(1241,12101573061447455899656),(1243,1603340847549161545),(1245,1040435979809603734),(1246,20670013476),(1247,21475319840),(1248,169328750338073),(1251,50033617985561),(1252,14430027926),(1253,170430141227039),(1255,13135613063733839470612),(1256,21475205157),(1258,13135216819544397938756),(1260,7382425638),(1262,131404458803358),(1263,195720251088973),(1265,139104396083420),(1268,1603340847549096009),(1270,66527702040612),(1273,23891632173),(1275,66527030861909),(1276,1531274456680013844),(1277,544989436686442532),(1279,210014305083486),(1280,68727597604889),(1282,1531274456680013892),(1290,21072666650),(1291,120960709206164),(1292,1531274456545697812),(1293,1826937),(1294,3449191),(1295,1135043461647220856),(1297,59380205240388),(1298,169330495225881),(1301,8892402629447102603466),(1302,1787985130246430754),(1306,68727597834332),(1309,25636298783),(1311,1711436585461579836),(1312,13758865594),(1315,1040453574143418569),(1317,8120918103),(1318,508954592152248393),(1320,1612349146651091017),(1323,25300787287),(1326,124258908332215),(1327,18791727109),(1328,17181909145),(1332,1657393389933281360),(1337,68725651202070),(1341,131957302050973),(1342,1040435979876753586),(1344,210013902397534),(1345,140754199961753),(1348,1035944470111969364),(1349,1044949476249731225),(1350,1053958868621434964),(1352,101561870416186148748034056),(1354,544997684701659216),(1357,10403119253),(1358,1071985919434211494),(1359,170431751839791),(1363,8560329699926614810820),(1367,140754200355017),(1372,10805797016),(1373,20670013460),(1375,229255355785283),(1376,999917328870596761),(1382,25636511851),(1383,1085496718383702214),(1384,1531273906789957709),(1386,128657827389637),(1388,9445872493556225515707),(1389,229254751756307),(1390,169330495414301),(1393,128657222557782),(1394,1603340846676647972),(1401,136355146301539),(1403,228712848703543),(1405,23891640325),(1409,1261054626854281224),(1410,175925887361063),(1417,1117021365884354671),(1418,1540282755445858323),(1419,2580789),(1420,14499546182396724600850),(1421,1270064574820999191),(1422,1080990368634101844),(1423,25502392365),(1425,8781690634857772146863),(1426,120960709206212),(1429,128656552321223),(1432,1414162721406099475),(1434,1540282755446382662),(1436,1720503715952754772),(1438,8117526774614708150424),(1439,13624737989),(1440,990909030104391880),(1443,229255355883602),(1447,139102651064468),(1449,25636511791),(1451,62129588387908),(1454,117661368910023),(1455,14698586260),(1458,93702007797178550087516178),(1459,175929444237359),(1467,66526158225433),(1468,94911671576630870917103653),(1469,121510330073178),(1470,139104395952316),(1471,76170850031399920573841494),(1472,85772108750997),(1473,12765570287955625025562),(1474,1135024768069632083),(1480,990910129817362633),(1481,28253855780),(1482,169328817414163),(1484,169881123905621),(1485,25703719025),(1486,8389533799),(1487,27985068067),(1488,28253503523),(1490,68726724943894),(1491,1603350193397997645),(1494,8744603470484557111450),(1495,53881573138454),(1499,382851052867125268),(1500,382851052867125273),(1501,391859901389307929),(1502,195720318345284),(1503,1153054010657964233),(1508,2040049),(1513,25636331607),(1514,27716706391),(1515,16712007833),(1519,169328817528867),(1520,20804984887),(1521,1121527164602957990),(1523,170427993546777),(1524,229256563843149),(1530,210027525103647),(1533,131954214576300),(1534,1531271707766530077),(1535,1531399801005580317),(1536,1531271707766693965),(1537,25635856415),(1541,6577414231),(1545,1711436585126027349),(1547,4058770141606545367113),(1550,11807055738833701036141),(1551,21475729453),(1558,1477242805352472646),(1559,1269911),(1565,14295916630),(1567,139101912670395),(1568,1053959968133062742),(1569,1080990368768319574),(1571,16711753911),(1573,1040432681274720406),(1574,8892393622248250540207),(1577,103914654646424),(1578,1040449724778659998),(1581,21475860512),(1582,1157547714076623044),(1583,68726724976666),(1585,8389599345),(1590,1139540462862434491),(1593,11585672273259821236250),(1594,1080981572541087827),(1602,14698143899),(1606,11438116350465978597500),(1607,1711499815500619836),(1608,25301065757),(1614,131957100691567),(1618,9150512907099087233144),(1619,1612345298024849487),(1620,1878054927059312663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2232427 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd541a982b50819 0x201c0aa86b517ce 0x1c7432487530252 0x185c33b860f0eae) (w 0x4a63aa86830eb6 0x214c17d80b711e1 0x1b1c0948845101e 0x22da094c5e90eaa)) (q (w 0x215417d84af016e 0x4a443c88e1108e 0x148c02f80d100fa 0x1c243d4810701de) (w 0x1e0c2fa83ab04ea 0x66a03ec0310082 0x2402068c8551732 0x28443083cb08f2))) (q (q (w 0x21e402f84af01a2 0x3461d580ef0766 0x3441cf822510a9 0x1043c183ab11c2) (w 0x1f40d182a50062 0x9ec112880081a3 0x1e0c1ee867515ee 0x1ee2094c5f50b8e)) (q (w 0x244068af70be6 0x269c13d84f51002 0xf740d682a50252 0x4a62fa85c70f06) (w 0x1ad427a8a890bd1 0x9ec40382a51036 0x17d40d685c70252 0xd2c02f41298f06)))) (q (q (q (w 0x8620a7c00910a2 0x1a6c23280b3172a 0x34c33a868d0c96 0x206c34086870d06) (w 0x21340a7820d0dfa 0xa943c18807107a 0xb4a0a7c1290a06 0x11dc02f8459046a)) (q (w 0x7340d58611123a 0x13d424f820b041e 0x17d401587830072 0x173c40641558756) (w 0x200440481550012 0x68c1528783044a 0x1d54149880c82ab 0x5c66058bd3095a))) (q (q (w 0x20fc404809d10b9 0x2402f86e102e2 0x55410682a50f06 0x260d18129029e) (w 0xf14213867f10a5 0x1d543a986330e0a 0x24b404ec5e91192 0x3bc1d9805f0fb2)) (q (w 0xe7c0d183ab0012 0xc4020878301a2 0x1944092400980fa 0x4f408f40418242) (w 0x1a7c5c1407d8122 0xc1c15982c681a3 0x123c1268aa70016 0x7a44b38499091a))))) (q (q (q (q (w 0xc9404189c90186 0x3ca08fc4ff155e 0x1d1c33b80f3858a 0x110c08f89a9056e) (w 0x17341f1802f00be 0x25c4408411f92aa 0x18ba090c861001a 0xb1402f82b717a6)) (q (w 0x1d1c3a0867711de 0x17c22181211112 0xf8c08f8955005e 0x342358810823f) (w 0x2eec3c041218f22 0x316a094c46b002e 0x2d4c62f894f0276 0x1d4c34c81290a5e))) (q (q (w 0xadc0d181210282 0x2494061411f823e 0x1d1c33b80f30243 0xadc4a5874111de) (w 0x47c2ec805f0b9a 0x2022079c95507c6 0x17a208fc6550db6 0x22243a088ef0456)) (q (w 0x4a62e683e31186 0x4a422180a300bd 0x2f8a051c3e31792 0xfa094c5530356) (w 0x47c48683dd15ee 0x17c44d83c50886 0x1e2a01fc0f30b9a 0x17a208fc8010a5e)))) (q (q (q (w 0x1d4c08f825f0252 0x12f40d181410d02 0x230c01f804f005e 0x29201fc5cd07c6) (w 0x1d4c2d085eb009e 0xf8c0d1814104fe 0x28c01f80e10b9a 0x2942f5411f81e6)) (q (w 0x1d0413f88ef0b42 0x38408f802f1136 0x17341f188c3007e 0xbe5e480a301e6) (w 0x1a5422e84430fdd 0x38446681e900be 0xf8c54185f9001a 0xfe01780f30b9a))) (q (q (w 0x110c05b84110fc5 0x42c02f86eb078a 0xbc1f185cd119a 0xe6079803f0072) (w 0xbe01c89af005d 0xe611982cb0539 0xca201fc08f04c1 0x2dc40740a3820a)) (q (w 0x22a41a085f281c3 0x206c2618a7306ce 0x1d1c341802f0efa 0x6c4d4874d0c2e) (w 0x13c2e681970bf2 0x1fea00dc02f10a2 0x26bc40d84d9083e 0x65c25688a9100e)))))) (q (q (q (q (q (w 0x213c15b877d0b9a 0x6c0178851009e 0x23bc5e489908037 0x13e00e88990e82) (w 0xf2c3c387590bf5 0x11742d9805f014a 0x2e7400640a58b9a 0x3605080a50862)) (q (w 0x2d7c1eb806b0f49 0x1d4a035c4550afa 0x19ec02f40a58282 0x264035805f17a6) (w 0x1a54050845d001a 0x6c5e4804f0b9a 0xf040c9845c801b 0x12b43c884d90a52))) (q (q (w 0x1bac35a85e90ab2 0x3462382c50132 0xadc00d85cd1792 0x14bc1ce82e4801b) (w 0x17345e488730142 0x13c035800d056e 0x19dc0fc404f8036 0x13e623804e80d7)) (q (w 0x32423b88d70729 0x14bc5af8ba504a2 0x2f242a888730156 0x343c4804f1042) (w 0x27443d8400d8036 0x1104214401b983e 0x34004404f86a6 0xdfa082c87501e7)))) (q (q (q (w 0x59c16e410b812a 0x1cec30b872f1146 0x4a62258094823f 0x2d1a09dc8ed06ad) (w 0x220a7c857078a 0x16840794155805e 0x59e5308bd70b82 0x245e485cd0131)) (q (w 0xb8c17784c88133 0x694196812504c6 0x28440e8b9316a6 0xbc40d87711032) (w 0x1d0447786490a5e 0x226c3a38677172a 0xadc0b38801104a 0xf3431941718012))) (q (q (w 0xb8c40e81a504c6 0x1d1c33b8b950ee2 0x200447488251136 0x2404c82b702ce) (w 0x23a4412852f11b6 0x93c09280090132 0x1d04477881d16a6 0x226c3a68617068e)) (q (w 0x59c40088e9104a 0x5c418980990012 0x226c3a68617068e 0x206c47485c3104a) (w 0x59c4008009005e 0x43204cc09909ea 0x43625689770446 0x118400580bd01b9))))) (q (q (q (q (w 0x2fc02e4167806e 0xf641fb83fb0602 0x11345fe8a3e817f 0x1cc4486826c82e3) (w 0x64e02f886d0b6a 0x2d4c51d806d0205 0x21b42da872f11de 0x1e140c9808100be)) (q (w 0x24440b886e10076 0x216c2da8731121a 0x5c602f886d0a5e 0x2c620c9c01d1131) (w 0x28540a183370122 0x1a3424182db05ba 0x1cec30b872f11de 0xa94398867504aa))) (q (q (w 0x19b412041979062 0x65e0cb88fc8337 0x5b4048813d0081 0x9541428a150442) (w 0x1a6c34c86770d1a 0x65c2424041854a 0x87407f86e502ca 0x10416e82db1806)) (q (w 0x180c2f485eb129e 0xa94141805f10da 0x3fe0cc81b48123 0x48a0b2c19904bd) (w 0x318c4364197945a 0x1ec2d2419980be 0x3ac20d41ad895a 0x2c1af8276839b)))) (q (q (q (w 0x4b60f281e3025a 0x1cbc0ce83bb109d 0x16dc46589ed05da 0x21b425785250f26) (w 0x1b5a0cec86900be 0x11dc18a41e3879e 0x83604888308417 0x148c2ce84990b3d)) (q (w 0x12f452e420f8486 0x1c8c0c8802c8433 0x2b3416e88690546 0x1cbc39d88ef0c2e) (w 0x128443581890b6e 0x6cc4378b7b072e 0x64602f886d0416 0x147c05580531015))) (q (q (w 0xb641ec885b1332 0xa8c2f285230b1e 0x20c461f806080a7 0x1860c38115050e) (w 0x6e42bc803d0395 0xb6c11d80610fd6 0x82c523849d00a6 0x2dec1dc83b5075a)) (q (w 0x1cdc38e87310d1a 0x1cec30b87390c96 0x21a425e819910de 0x16dc39788ef159a) (w 0x6441de886b103e 0x83201ec05f10da 0x2b34434803d0e8a 0x1cbc477819910de))))))) (q (q (q (q (q (q (w 0x6441de886b0b6e 0x228c5f0805f10da 0x21b440f85b70e5e 0xe1a01ec84f00be) (w 0x14e105884f072e 0xf6428f88bd1015 0x2b3416888690042 0x21bc1058a4710b6)) (q (w 0x1cbc45188ef0332 0x21b440f886b0b6e 0x5dc485402180be 0x17941348c3f05ae) (w 0x82c1688acd10d2 0x23bc0cc886f16f6 0x17c43685b70e5e 0xf4029886b0042))) (q (q (w 0x21ba010c4f7109e 0x17c436886b18c6 0x2ae416387ea807b 0x9c016406182ea) (w 0x184485854f00ba 0x22410381a906b2 0x13dc125820b0532 0x182c0e840278376)) (q (w 0xed407884a101be 0x6ec27b824b00ee 0x18401385e480c3 0x314a013c20b08d2) (w 0xc041dc81751516 0x82c0138c3f1216 0x8340dd84f70496 0x9e010884f007a)))) (q (q (q (w 0x21bc0fa888d1361 0x21b40108027072e 0x86427820b00be 0x9e02f891b10d9) (w 0x84433805310d6 0x243414782d48043 0x174a01ec7311922 0xf44868617183e)) (q (w 0x83201ec7310e76 0x21ac0d9886f009a 0x3dc0a1810a80a7 0xb7412a811f06d2) (w 0x1cc433a82a3187e 0x228c130873b0c2e 0xbcc32c40618e5e 0x47c07b808f031e))) (q (q (w 0x19d437782dd04aa 0x98439d86170e62 0x100203bc72f1146 0x22602c80c10606) (w 0x1064433832702ad 0x22441a8957142e 0x20c406480610e46 0x1e1404884d704c2)) (q (w 0x160412e80210416 0x228c398867516f6 0x21a4427819910de 0x16dc39788ef159a) (w 0x18602f886d00a6 0x2264358acd10d1 0x22439183d90ea1 0x16dc39788ef05da))))) (q (q (q (q (w 0x21bc4278b7b009a 0x17c43680911062 0x21a427c88668113 0x148c0448793177a) (w 0x18440f82490bca 0x21bc026886b16f6 0x1bbc0488831109e 0x17c43685b70e62)) (q (w 0xc2c0b5885a8113 0x12b42ac897b127e 0x213c026886b16f6 0x21042db8737118a) (w 0x20c402f886d0042 0x672010c86f0122 0xa8c01088670daa 0x2dec026886b0112))) (q (q (w 0x18440f884f10de 0x1752010c0911062 0x24343c282b7007a 0x17c43685b70e62) (w 0xf8404040218042 0x27e449383f106ea 0x2e42638256807b 0x5c4029406182fe)) (q (w 0x93c23740898042 0x25432c818f05c2 0x24445ff88ef0f0a 0x1cbc45188bd1396) (w 0x19d439d86170c1e 0x14c42d85b90e62 0x246010805f10da 0x3c63c2853105e5)))) (q (q (q (w 0x1bbc315824f024a 0x272c4888bff11de 0x1cbc451826101aa 0x19d439d86170c1e) (w 0x8442d85b90e62 0x17c43680530122 0x21c07886588217 0x35430780910216)) (q (w 0x19d43778261117a 0x185c5ff872f1146 0x16e439889110e76 0x21b4010805310b6) (w 0x13dc420409180be 0x2c4255897306e2 0x264c264855310ce 0x2a54011833d177a))) (q (q (w 0x300429882fd173e 0x1bbc37087850092 0x185c5ff87370d5e 0x16e439889110e76) (w 0x21b4010805310b6 0x8e048881f00be 0x135c2338b9f067d 0x19d404486e10f0a)) (q (w 0x244439d861717fe 0x8442d85b90e62 0x8e011805f10da 0x119a044cc0305c1) (w 0x264c33080b106e2 0x24617d85c9067a 0x82c3c280c31082 0x1cc448886ef0046)))))) (q (q (q (q (q (w 0x842db87370d5e 0x219a011c05f10da 0x183c1f08023004e 0x19d4399878503f2) (w 0x16dc39d86170e62 0x17c43680530042 0x1bbc26b80908043 0x1abc39886751222)) (q (w 0xf82011c5b70e6e 0x9e2db87310cea 0x14e2d384c51325 0xa4202fc4b1063d) (w 0x164a78029000a 0xb6404a81ed0509 0x2e5406d40f1866e 0x13b206dc2b50166))) (q (q (w 0x78c18b410b86ee 0x55e29b8080823f 0x20e205fc9a1017d 0x18cc2ca416b8346) (w 0x3401841718236 0x5de0f480f282eb 0xd3425e810702e9 0x354171417587b2)) (q (w 0x17a45cd8854830f 0x6ac5f1855308f6 0x1df425e84f50afe 0x264004802f02ea) (w 0x36004800d02ee 0x214c077832b10a9 0x55400488e9001a 0xf7a083c10702ab)))) (q (q (q (w 0xb5c14d4175801a 0xe20c7c24d02ee 0xe627a818f00f2 0x1d42bd81ab04bd) (w 0x2641fd8a9b0072 0x1d54341860709ea 0x174c15189a9087e 0x24340838031003a)) (q (w 0x23a407785e90ea6 0xf640bb800d02aa 0x302c144403982aa 0xe425581d10156) (w 0x41c01889a9087e 0x17a43a9890d0042 0x55447480ef02ea 0x23a4050400d801a))) (q (q (w 0x342e1831302aa 0x3607984f502aa 0xc601080a517a5 0x2a6c21882ad0059) (w 0xf5c5af845506d6 0x68c07980310c0e 0x25a2018c009001a 0xa240a084dd01ee)) (q (w 0x17340d187811012 0x79c004800d056e 0x181c27a80990b86 0x2f2401880f303d2) (w 0x98407b85508063 0xe40f480988073 0x1a6434082ab05ba 0x2400681a30282))))) (q (q (q (q (w 0x343038806801b 0xbc018877d01e6 0x74c12c40098012 0x1d540e382e1129e) (w 0x16ec287400d8d36 0xb3409a402f8a22 0x40438a403183ca 0x146c09685188073)) (q (w 0x1e6126821e80eb 0x24441870310f5 0x28600489808133 0x1cc426982090f69) (w 0x12c42598514814b 0x28e05184e281df 0x215a079c0091025 0x2443140f78012))) (q (q (w 0x4b60048848820f 0x21fa09ac0091105 0x2441341418012 0x5d6004887a82ab) (w 0x22ea0bbc0090f29 0x24378418f8012 0x6660048c728323 0x15520cec009143d)) (q (w 0x2465241a38012 0x6ce00483908353 0x6820e5c0090a81 0x2457941a18012) (w 0x56004801483c7 0x2c4a0a7c009029d 0x6f427240098012 0x9e413941bd8b5a)))) (q (q (q (w 0xfe40db824b01ca 0x29f20dbc3dd1582 0x92c11781cf17f6 0x10e401041cf8376) (w 0x7a621a802083cf 0x73e01b84f7039d 0x5da012c0e50049 0x11c45c840e5932a)) (q (w 0x826345817683db 0x9aa012c2790049 0x12f4356420b897a 0x87e1ea8348841b) (w 0x37a00bc0170aad 0x4c25b40df8496 0x13e1e2804e8027 0xa02111c5f70731))) (q (q (w 0x2bec1794225878a 0x2ee00180ba8457 0x82117c37506e1 0xf6c010423387ae) (w 0x8ee2ba8020846b 0x8211fc3610041 0xd8c01042438922 0x96622a802084a3)) (q (w 0x8212ec4570041 0x116c010426b88b2 0x9ce243802084db 0x8213ac4890041) (w 0x124c01042778916 0x9f622f802084f7 0x82098c1310041 0x4cc010412b8256)))))))) (q (q (q (q (q (q (q (w 0x9fe64280208267 0x82140c4370041 0x123410f40218876 0xa3e1e287e2843f) (w 0x88a021c043045d 0x9b4250422f8466 0x6e42314195832a 0x2f406e85728373)) (q (w 0x9140b382110b3e 0xc6c1918037077a 0x16241b9858c81bb 0x30041b7844e82cf) (w 0x16d43988911071e 0x12d458284da8423 0xa7654688548533 0xaae0ba85250281))) (q (q (w 0xa2c154811b0249 0xd5c04b42ad850a 0x7a404f8020855f 0x9ec121800a813f) (w 0x131c17883f08487 0xf8451280fb0102 0x105c2f4427b816e 0x34606886c28567)) (q (w 0x5aa162c1330041 0x11f408142cb854a 0x14140ec80810be2 0xa1c142811b0232) (w 0x15c2168c68f0eaa 0x12ec2848507088e 0xb4e1e284b90c66 0x129216ac4770501)))) (q (q (q (w 0x6ca16bc3b704ea 0x9b402e42d988d2 0xb4c168425d84ba 0x1342ef816b0546) (w 0x17dc135852b0a5a 0x5d40bb85230366 0x9b616c80f7087e 0x2402053c479014d)) (q (w 0x52c23342d1878a 0x148c13689e28297 0x314c25141b38366 0xa02136cac10472) (w 0xa5400c42d38266 0x10fc210826a8033 0x46406883ec852b 0x6cc15540d1888a))) (q (q (w 0x6ce09580208233 0xaae128827503d1 0x1cb411d825d03d1 0x94428c40a38146) (w 0x35c06a801484a3 0xb66188840e84bb 0xbce28c823f00b9 0x94625e857704a1)) (q (w 0x5f2067c55d019d 0xec2184c3f907ba 0xa2a188c5690362 0x2cfc1ff41db83b6) (w 0xa0446785168627 0x17742f0821303d2 0x1c8c0a883128427 0x20ba0a8c27d0466))))) (q (q (q (q (w 0x2c940d0427d850e 0x23cc511810705da 0x157c2818119096a 0x46448f4315825a) (w 0x3dc1e2843f0a06 0xc5e096826b08d2 0x15242fb83bd1109 0x1bfa18bc31708da)) (q (w 0xc6623685490bee 0x15242fb82450b39 0x15cc0b1802e848b 0x13c456e82450aa6) (w 0x1c1c0b5811902ee 0x78c39086730c66 0x11b407b83c50a06 0xc5c082826b08d2))) (q (q (w 0x11dc5df41638632 0x17dc18a8a81048b 0x5742f2431782c6 0x153c02e89a107f6) (w 0xc7611983fa8633 0x84140837d18b9 0xc8e119831d1536 0xda40c6c18d08dd)) (q (w 0xa8c61f82db05ba 0xb6624082d88653 0x34c23282331331 0xc72195cb4f020e) (w 0x2b34430431d813e 0x1cbc4778bd310be 0x292c61d43378b7e 0x2b5414043418466)))) (q (q (q (w 0x62c0c643438042 0x6365e988088317 0x62e16d818b05b9 0x55407989c7020d) (w 0xd3654d82808693 0x8cc2348b4f04e6 0x2b6459e802086a7 0x11a461f8323119e)) (q (w 0x317414043238466 0x6cc0958b3f06ab 0x2a6c18941b38466 0x17ac23b828103d2) (w 0x1cbc477823308d2 0xa8c46543138b72 0x2ac1fb87970bca 0xcdc1acc3d5169e))) (q (q (w 0x8aa1afc31308d2 0x33c26b82610196 0x23fc2f4881d08fe 0x148c0c68bd30d22) (w 0x11a439185e50272 0x19d4377835f0626 0x1cbc45188ef0e62 0x253c0c5435f8b72)) (q (w 0x1da1b0c18d0d22 0x207402480470a62 0x23bc1c28bd306c2 0x1cec30b872f1146) (w 0x16e439c864b14be 0xd64189835f0546 0x2ac55d431388d2 0x11cc0d9832b02d6)))))) (q (q (q (q (q (w 0xcae0aa84690e46 0x62c07c82f91365 0xcac15182dd04aa 0x5d40a0812d02ee) (w 0x1a6c3aa82d9159a 0x119433a86af0c72 0x1a0434286870d06 0x4b408388bd01a6)) (q (w 0x3e60aa814101e6 0xc0c34c83291481 0x9540e9894f0cea 0x1e5c2f282a30d6a) (w 0x504079815502ee 0xd4c1ea83f70156 0x11a418980f9169e 0xb66119821281f3))) (q (q (w 0x48c0658bdf03e1 0x98412f8abf054a 0x207442f882f080e 0xb645e9818d08fe) (w 0x24242f5894f08ee 0x1cbc33a88ef1146 0x88a065c5b90e62 0x257416c422387aa)) (q (w 0x3cc083834901a6 0x13411180cb02aa 0x11a407c838b0bee 0x266454d83428197) (w 0x34e234823307ee 0x249414040f9866e 0x8cc4cc8a9b05b3 0x2fa189c8ef08d2)))) (q (q (q (w 0x2fa02bc72300ae 0x1da02bc0570582 0x135c60e82a51382 0x6345e9881d105e) (w 0x15c1c285e91212 0x19d407c80cb08d2 0x185c45188ef0e62 0x16dc39783130e76)) (q (w 0xc645d685e480ef 0x264205fcc3f049a 0x180c0c6c5eb135a 0x20cc4ab88368583) (w 0x11dc52388cb054a 0x15c4a887550bd6 0x1dc5a780ab0582 0x95203bc0cb08d2))) (q (q (w 0x266405580570596 0x2b345e981750466 0x1a0434186750eaa 0xb060798469117a) (w 0x2fc0c681c90321 0x2c9417681ed07aa 0x11dc5238104831b 0xa9435a85eb12ae)) (q (w 0x2a6c0c6805702d6 0x5041608107169e 0x11a403b815501e6 0x5645be40778196) (w 0x17dc1de81790952 0x1de23480cb00ee 0x8cc065cb4103d1 0x63605e899882f3))))) (q (q (q (q (w 0xfea03bc3d900ee 0x174103829f1536 0x2a6c20441918492 0x64402d838907fe) (w 0x2f4c61d405b8492 0x1c8a0e4c2330323 0x1d1423483230366 0x2f4c48d885c8367)) (q (w 0x23bc03b82190d22 0x3e40d985b50e5e 0x1cbc47781b30322 0xd520c8c0f90b6a) (w 0x11cc18e8b3f02a2 0x2cfc010415188d2 0x54e0ae815307fe 0xc0c1ff8c5d0699))) (q (q (w 0x54c52085430bba 0x20ba0a8c46902a2 0x1cbc4778bd3068a 0x6440a881538b6a) (w 0x2ac1fd40f981f2 0x23bc0e4846901f2 0x3e60c685b50e5e 0x3e2031c0e300c5)) (q (w 0x29ec02d40e38682 0x11a419181b30bca 0x8f45d0801480b7 0x250c046875505de) (w 0x4640ba89ff16ae 0x41452682190572 0x16c1a584790796 0x41c0a0812d01e6)))) (q (q (q (w 0x544069405b831a 0x5430b8b6681a7 0x2934186875b0966 0x2f4c60580ad0136) (w 0x3cc06983cb00e2 0xa940838141025a 0x150c0ea401582d6 0x1d4c25581e30d1a)) (q (w 0x2cfc04f8bd31816 0x544cc83f70182 0x5ac152810708d2 0xf64071807700b6) (w 0x15c54d80be802b 0x266405e83f70602 0x286c140405788d2 0x54c4cc8a9b08d2))) (q (q (w 0x266405e89990156 0xb6202dc01500ae 0x95433988ef17a6 0xa9405e80ab1536) (w 0x15c02d816b020e 0x5623480151332 0x5202dc279039d 0x166425f401587b2)) (q (w 0x2e0435082cd024e 0xc0c250805907f2 0x92402b8a5d0706 0x11a41ea83f70472) (w 0x5aa02bcb4f1536 0x16623b88ff0382 0xfdc05583830942 0x8e4305805708d2))))))) (q (q (q (q (q (q (w 0x1dc00a8b4f07aa 0x16417584128137 0xfdc05580570136 0xf5411c860b08d2) (w 0x15e00a8b4f00ee 0x5402b80bd169d 0x1c84212827c802b 0x11e44178ae3054a)) (q (w 0x1341c585eb00af 0x23bc398868d002a 0x302a02cc5b90e5e 0x8ba03bc10703c6) (w 0x8bc03b801500b2 0x5202cc0150716 0xfda00ac0590446 0x14c44f440598686))) (q (q (w 0x26e0d2891680ef 0x1a04fcb05000d 0x46c50a40ad8962 0x17ac08a82d4817b) (w 0x1cc43468833142a 0xe8a05fc72f11de 0xb4a069c5530616 0x18423340e38476)) (q (w 0x54620580f281f3 0x277c10a83e108cd 0x1e4417d89f312c6 0x19d448886ef10f2) (w 0x211c42a85b90e62 0x21e20a9c0150b9a 0x21540a983c50eee 0x22c43974153802a)))) (q (q (q (w 0x54c0c6c5b702bb 0x2545a981248323 0x8c17b81d3028e 0x1e342e6802709ae) (w 0x1cbc47787310cea 0x214c0a988450b6a 0x1daa0a9c0150322 0x5407b81cb0c26)) (q (w 0x54c0ba81410232 0x9ac11a81e882a7 0x6ce1a8819184e6 0x706382814f071a) (w 0x7bc0e4cb3105c5 0x22c3358ae5136e 0x264c03381250206 0x2d4c1e18a3b02fe))) (q (q (w 0x62a0e7c2fb129e 0xe42b541d58552 0x7a64e58a9f0073 0x126c22989d109d9) (w 0x7b6423879113f6 0x7b425681e90bd1 0x31d409b8bff08ea 0x1cc448886ef10c2)) (q (w 0x1cbc36788a311de 0xbec2dc873b0c2e 0x171209bc84710aa 0x2ef400d853b05ee) (w 0x1bbc03380390e1a 0x185c39788ef0e62 0x7a617d85b90e76 0x8fc0958c3f0e45))))) (q (q (q (q (w 0x9ac11a81910502 0x88e0e9820784e6 0x2a7c111817b03d1 0x1cdc35785030b9a) (w 0x16e439788a311de 0x4dc2f48403108e 0x1cbc47785030b9a 0x5441288550b72)) (q (w 0x17ac23b80e2826f 0x1e2117c69104d6 0x6ec106800b059e 0x87443982db0546) (w 0x1cec30b82170ad2 0x8bc201822303d2 0x1cbc47785030b9a 0x211c39b86af02f6))) (q (q (w 0x16d439788ef0bd2 0x540a9813710aa 0x4540b0872280f3 0xb6c14581890546) (w 0xe410e822105c2 0x9ac0f680ab095a 0x2ffc23a84830b46 0x17344308c750d22)) (q (w 0x1bbc17d88ff0a06 0x185c398868d1222 0x23bc4a785e90e76 0x211c42a85b50e5e) (w 0x17a410e81c28157 0x7a40b489be826f 0x23fc0558403026e 0x253c2f4873b0c2e)))) (q (q (q (w 0x21542da872f11de 0x140c03c8837108e 0x1e62e6801502a6 0x33a055c26b01c5) (w 0x28ec36b80d505c6 0x1df44268261080a 0x1b5a071c8a311de 0xb8209bc25f0e4e)) (q (w 0x62c2c1808b028a 0xd5c03b829102ca 0x81c09b85a707a6 0x88c09181030cbe) (w 0x20f43be855d0ab6 0x7520a2c4030dde 0xc2c0678005185a 0x514416898f17ea))) (q (q (w 0x228c30b80e30806 0x1cbc39d86af11de 0x156c2de87310e6e 0x214425e883d0efa) (w 0xb342a640058ab2 0x9dc13a800b03ca 0x2a72071c2490156 0x12f43968b5d0376)) (q (w 0xa9c08b8286828b 0x11441bd41178552 0x11c1d7853105f2 0x12c4171835d022e) (w 0x45e36c86b70d1a 0xa9a0b0c54305e5 0x4e4377811700ee 0x28ec067814502c2)))))) (q (q (q (q (q (w 0x185c5e980e3105a 0x1cc4397873b11de 0x140c2e6884d0b6a 0x20f43be855b0aa6) (w 0x45e2ac8851097a 0xad404585d70129 0x5163be80770316 0x10b20b2c4d70129)) (q (w 0xd6c0b2814d027e 0x12c418f8c2d0316 0x1abc30b81450b4e 0x1cec37786750d76) (w 0x201c2da87310e6e 0x11dc35b86a904e2 0x17ac06781230206 0x15742ad85030446))) (q (q (w 0x38c201883d0efa 0x156442884bd1036 0x6dc403413f8aa6 0x5163be82a90316) (w 0xbe4258831f0661 0x1aa40a283af00ee 0x156c2ac80cf0246 0x285203bc4030aba)) (q (w 0x1dc0a2c5eb02da 0x23bc30b813f105a 0x1cec377868d0d5e 0x16d439887370e5e) (w 0x20f4002881b022e 0xfc17189b6800b 0xf0c5ff85a30116 0x5fc2b3407781ca)))) (q (q (q (w 0x1e042e283c505ee 0x8a08bc2fb0206 0x45c0728bff17a6 0x286c055413f8b9a) (w 0x156c09f883f17a6 0x1cc448886ef0aba 0x1cec30b872f11de 0x35c450413f8b6a)) (q (w 0x4e401140d78906 0x217425e896502c2 0x74c51d85cd0f02 0x20fc06b88188273) (w 0x15642a9813f0272 0x35e2da872f11de 0x39403b81cf102d 0x27da03bc103022e))) (q (q (w 0x20fc40c825f0e4e 0x33c091865f00ee 0x2444377855d0ab6 0x228c47787310d1a) (w 0x16d439d86170e5e 0x2fd451d881c80ef 0x140c06b8077027f 0x1cbc45188ef002a)) (q (w 0x26dc42140778b6a 0x38c04584ab097a 0x35e0728bd317fe 0x35c08bc117107d) (w 0x23bc39889110dde 0x16d439d86170e5e 0x132206bc0150206 0xbf40ef89930392))))) (q (q (q (q (w 0x20ac1b282a70092 0x2f4c5ff808b0046 0x244437780e50786 0x1cbc47787310d1a) (w 0x40c2da873b0c2e 0x1cc437781170cca 0x35c2da872f11de 0x154c28185cd019e)) (q (w 0x542ae855b0ab2 0x12f4421402380ee 0x23bc0e9813901c6 0x20ba06bc5b50e5e) (w 0x8c06b8a3b028a 0x1cc434685590aa6 0x1dc2da872f11de 0x54c03c8015000a))) (q (q (w 0x22c4e88ae48047 0x24d417b817f012a 0x1bbc17d85c5078a 0x1cec30b87311222) (w 0xf1409b40778b6e 0x1cbc40c88a30b8a 0x100c2db80770e62 0x48c32f80cf0206)) (q (w 0x163a06bc55b0aba 0x2b4208bc20308de 0x22c08b4137878a 0x45c0a680b4822f) (w 0x9c440281370316 0x38c1e285eb08ee 0x244438e8617097a 0x1cdc39d87791086)))) (q (q (q (w 0x100c2db80770e62 0x2d608086c10206 0xb7422281431355 0x244409b82a9054e) (w 0x16dc39d86170e62 0x4e62e280e3878a 0x100c03b87791056 0x154c06b80b50206)) (q (w 0x15742ad80cf0ab2 0xcc05782e280ef 0x160c19c89b7139e 0x1bbc04482fb0b0a) (w 0x1cdc35787311222 0x1cbc477873b0c2e 0xa43ba40898c36 0x100c00187710002))) (q (q (w 0x1d3c02f89b68003 0x222001c5850b06 0xe00186a70d4a 0x156c2ac800105c2) (w 0x1abc39886ef0806 0x1ce432588a30e6e 0x23bc601873b0c2e 0x98440c40018e5e)) (q (w 0x228c2f5816f0002 0x639788ef0446 0x1bbc2ad85590005 0xe39b86af0e62) (w 0xa014c8b91085 0x1ce432582e114be 0x92c014873b0c2e 0x8d460180011582))))))))) (q (q (q (q (q (q (q (q (w 0x23bc03b81d304e6 0x100c2ac85b50e5e 0x54c00a80050046 0x144c636400180f2) (w 0x2c09881e7047e 0x1632001c5790aee 0x11bc299800589f6 0x447c40238a16)) (q (w 0xa613b800a8003 0x40c02fc08b0a15 0x2a03bc32d02fe 0xf0c03b4079824e) (w 0xa4001407785f6 0x26ea001c5790aee 0x15e42bb800b01da 0x4ac12682c68053))) (q (q (w 0x25940b0800b0586 0x2ac001827704ea 0x159a001c4bd04d6 0x4dc58a808983c2) (w 0x1b1c3698ba107e2 0x1d54112830d0c92 0xc5e9847900e2 0x99a055c3c302ee)) (q (w 0x48c12e865f0e4e 0x23bc4518a3b16a6 0x159a057c4b10966 0x1aac0f08a050086) (w 0x2bc2ed86ed0d86 0x29340bb815502b6 0x12cc0b582a50786 0x18c13740b58962)))) (q (q (q (w 0x2d40dd82791896 0x2eec5db80f30172 0xa9409681070786 0x2e405a824b02d6) (w 0x5ac15283c3176e 0x4b407b81070156 0xf0c5118063802a 0x2d600a80f7020e)) (q (w 0x18c05c846702e5 0xf0c0bb85cd176e 0x41c055816b054a 0x14cc00a812d01ee) (w 0x3dc0e580b50a62 0x400a81530282 0x23c5d0808880c7 0x192436383f1026e))) (q (q (w 0x1c43aa80d1061a 0x18c5e9846508f2 0x5dc0a980ab02d6 0x41c1e181cb0282) (w 0x5400080f7025a 0x28140a583f080c7 0x1bec29985311222 0x15642f68a51182e)) (q (w 0x5dc2e68063020a 0x41c1e181cb0282 0x5400080f7025a 0x229c037829a80c7) (w 0x97a037c2490a86 0x253c5a981d3032e 0x4a038c8ef1146 0x19cc1f881370c1e))))) (q (q (q (q (w 0x12cc1e286c30d2e 0x22625980710962 0x9ec2378b530019 0x19f430a8755088a) (w 0x14cc298847f08fa 0x16a431a863302e6 0x5540448a230f9a 0x832006c3c502ee)) (q (w 0xb340d48327039a 0xb0c06380a88113 0xfe41ee829b04e2 0x1bc014826900ea) (w 0x12f400a82490112 0x72c0a08207001a 0x18c000801501ee 0x3ca014c15309a6))) (q (q (w 0x340db806f9772 0x2bdc0aa400d878a 0x19dc4d380f3036e 0x45450a868f0d1a) (w 0x9ac11a82730502 0x5ac152800d054a 0x72c0a084d30052 0x18c000801501ee)) (q (w 0x15641e2899a801b 0x81c0b54029895a 0x9cc14081151192 0x1564014826b046a) (w 0x5040a9800d020a 0x18c000801501ee 0x3635e81168003 0x93c600823d0bfd)))) (q (q (q (w 0x23bc2c385890ed2 0x1cdc39789110e3a 0x27da014c5b50e62 0x18e43c8855095e) (w 0xf405c80b10455 0x156c51d80cf0206 0x23bc48883c30aba 0x1bbc33a84d70e5e)) (q (w 0x44401ec5b50e62 0x634429407581ca 0x18c19780750052 0x217c0c688608053) (w 0x1f2456640298052 0x41c07b83c30282 0xa6014817503c6 0xcfc0308bd308cd))) (q (q (w 0x21e4296852b173e 0x1cbc47786750786 0x16e439889111282 0x28ec45640638232) (w 0x184477806d16a6 0xf0c29285330a62 0x16e439886750e5e 0xa414e80630232)) (q (w 0x18e2e680150002 0xa40318c4110c1 0xa82014c001002a 0x30bc075823113ba) (w 0xfe44e48497049a 0x18e19280c3091e 0x1444287806903b9 0x258c477843313e6)))))) (q (q (q (q (q (w 0x1cc439786ef0e0a 0x215443989610b6e 0x3274496814110f2 0x7043a940758506) (w 0x5d408280151322 0xa403180750c9e 0x46203ac0150002 0x14cc13d40898c9e)) (q (w 0x22403a408f8a62 0x1d6000802900c6 0x23e430181211939 0x2a61fc80c28113) (w 0x225a055c325092e 0x2740d940b5846a 0x1cc0f1816b03ee 0xa404481750282))) (q (q (w 0xa6000801500ea 0x21ca039c6910005 0x1cc403980758f72 0x31d42dc872f11de) (w 0xa039c029002a 0x5442688511496 0x6d412f881c8113 0x1cbc5cf88a3038a)) (q (w 0x198c5e985b70e62 0xc1e281d300ce 0x156c2ac8553097a 0x19d4030409d8aba) (w 0xf439881030116 0x1e241e185b51476 0x156c2ac809d10ba 0x16d439788ef0aba)))) (q (q (q (w 0xa400085590112 0x1b5a039c8f900e6 0x1f41f94089878a 0x3417e844106da) (w 0x156c06781030ca2 0xcbc112800d8aba 0x50407b83c302ee 0x1d54363810708f2)) (q (w 0x1d5c38e87530d76 0x272c0e2815480fb 0x1564082855300fa 0x41c3aa86830282) (w 0x41425e800317a6 0xa0c01480010ab2 0x5403981070282 0x12b41e186d680fb))) (q (q (w 0x19cc1f0805e813b 0x27438c87210d86 0xf0c5a9824f0206 0x1202fc4ad0ed2) (w 0x5dc02f400582ce 0xa41238003020a 0x17e00a80f70282 0x1b1c09b82250045)) (q (w 0x8e3ab871d0eaa 0x71c2c485330009 0x8c07b4005847a 0x5dc0a0810708f2) (w 0x16c0794023865e 0x8c4e5876f02aa 0x1b4c341810701ee 0x35405640238eaa))))) (q (q (q (q (w 0x554130825f0f9a 0x5a04ec3c302ee 0x2dc49d80cd124e 0x3dc0798055044a) (w 0x1d5436986770d8e 0x27200bc10708f2 0x1a0c011806500b6 0x5c23c84d30eaa)) (q (w 0x41c1e18753173e 0xa4000800301ee 0x41c03e805f002a 0x12b40d1400380e6) (w 0xf0c0a84017820a 0x3da011c0f7020e 0x1d540018015002e 0x1cc083807d00be))) (q (q (w 0x87430b81c28007 0x20dc2da84490e76 0x5e51d84d30a06 0x101413081870dad) (w 0x71440d40559146 0x184045405580aa 0x19d402a83c3007a 0x40c2db87310e5e)) (q (w 0x5c2ad855d019e 0xa425e85530002 0x180c00a80e51476 0x1560e2813e802f) (w 0x15402fc139019d 0x154c2db872f1146 0x20bc2ae855b0f02 0x218442685b71232)))) (q (q (q (w 0x400a84bd002e 0x1d200bc0030052 0x22c01e40558786 0x185c398891117fe) (w 0x157408185b50e76 0x28ec2f580550902 0x2c742da873101ca 0x16d439788ef002a)) (q (w 0x5e47c80171886 0x1560aa80af0e41 0x13241f880b105c5 0x2ffc04582a705fa) (w 0x1b0c34b80618786 0xf0c0bb80550dda 0x12c412e405582d6 0x5402a80f680e7))) (q (q (w 0x156c51d8103019e 0x202ac1410aba 0xa408284bd038a 0x5042ac855300aa) (w 0x984259807280ab 0x71434181550c66 0x41c00a80f70786 0x41402a8755097a)) (q (w 0x154c2ac855b0aba 0x50400180290002 0x21a02ac017020e 0x1c11e862b038e) (w 0x12c406a82e30cb2 0x98445e819f095a 0x5dc0aa89d90c66 0x1d6c30b87550d06))))))) (q (q (q (q (q (q (w 0x40c03040078bd2 0xc2c59a8481024a 0x6ec02d84e70046 0x5040bb84bd09ee) (w 0x1b1c324810701ee 0x1ee408240238da6 0x41c07b83c30046 0x1d6c30b87550ea6)) (q (w 0x19400240238bd2 0x419780070046 0x3dc1e181770052 0x1d5c38e8107002a) (w 0x1542f4875b0c2e 0x5c0a0800302d6 0x97c1cd86d68007 0x1e440318873095a))) (q (q (w 0x1cbc4518731104a 0x44c16e40058b6e 0x88c002400785c2 0xa42db872f11de) (w 0x5442a80010006 0x5e2a980aa800b 0x252011c0010006 0x21543c882970036)) (q (w 0x1cec30b87310dde 0x204458184ad0b6e 0x81c1e281b7006a 0x16dc39c864b10aa) (w 0x15a409281230c3e 0x23bc111802310e6 0xcbc2db80050e5e 0x5400180290002)))) (q (q (q (w 0x11f447d400591f2 0x81c2db80050e5e 0x1712002c0030052 0x15a439888550112) (w 0x16dc39788ef0bd2 0x300c4df4023895a 0x11dc06188730046 0x1cec47786170bd6)) (q (w 0x5420185b70e5e 0x40018005106e 0x40318002800b 0xc9459180a88047) (w 0x20844b1807080ab 0x1cc43978559163a 0x1cbc47785e90b6e 0x203202dc0150b6e))) (q (q (w 0x25bc13884c5067a 0x19d423b808905c6 0x16dc39886ef099e 0xbd41f94061878a) (w 0x10ac214813d06b6 0x1840068047088a 0xcbc2ac8b1d078a 0x1cdc38e86bb1222)) (q (w 0x74c09286b70506 0x51c39788ef16a6 0x16dc39886ef099e 0x16dc39788ef0bd2) (w 0x14281802300b6 0xc1038001002a 0x1dc4071400d8052 0x994067881b102e))))) (q (q (q (q (w 0x32411a81ab03a6 0x12f44a9889709d6 0x8e2a9894f064a 0x17a02dc0e3019d) (w 0x133c58e882117ea 0x1bbc20180231066 0x253c5a988a30e62 0x246c2db872f11de)) (q (w 0x23bc2f585e908ee 0x152011c5b70e5e 0x8d405f4055897a 0x74c02d405f84d6) (w 0x20cc2678b1d00be 0x154c2ac855b00aa 0x1cbc47787310dde 0x254a02dc0150b6e))) (q (q (w 0x17a202fc0550562 0x16dc39788ef00b6 0xc00a80050046 0x1600680010052) (w 0xfe2006c3251539 0x254c00680238af2 0x154011805e801b 0x8d413984128047)) (q (w 0x1a0c5f0800c80ab 0x17a44ec87550356 0x1062006c155002e 0xf14064830b04e6) (w 0x2874319826112f6 0x12b44ab87550d06 0xa40aa800d020a 0x3dc0a080010006)))) (q (q (q (w 0x152006c005002a 0x28744bd830b0112 0x12b42f487550ea6 0x3401181050ab2) (w 0x50400080290006 0x6002801501ee 0x8ec1094003809a 0x17dc006c26b000b)) (q (w 0x42f5805708ee 0x1cc4346800311de 0xa0200bc5b90e5e 0x39a014c13104ee) (w 0x56416b84a504ee 0x9ac2f085dd116a 0x2ae414040578bee 0x21741e280a480b7))) (q (q (w 0x14fa02fc84d103a 0x11b42f18c3f09e2 0x15b429e85f70642 0xa9440b4061897a) (w 0xe410e840705b6 0x185c2f4894f027e 0x1cbc39d88ef1146 0x160426980610b6e)) (q (w 0xe600080170a06 0x1862fb826b0109 0x253c0308bd300bd 0x54484872f11de) (w 0x16dc00087310cea 0x112200bc0170072 0x15201cc407095e 0x9cc0c88bbf12d6)))))) (q (q (q (q (q (w 0x17e520854680ab 0x64402f8b2b0825 0x17dc135823504e6 0x4ec21281da80bf) (w 0x20b42b281230dae 0xe4044868d10a6 0x17a42f5894f03a6 0x1cc439788ef1146)) (q (w 0x18e2db858109a6 0x18c40d84231045 0x5c000805f002a 0x22459c40638006) (w 0x16dc398872f11de 0x17dc135805480cb 0x54496806480ab 0x400b805500cb))) (q (q (w 0x101c224406380c6 0x1c647788a303a6 0x17dc04282050055 0x14f42b684bd0a36) (w 0x1ce00080630057 0x6bc26a813b0e41 0x74c034825f0246 0x228c03885e9129e)) (q (w 0x43c410407191de 0x5444e80711036 0x15403185030b02 0x5e000801700e6) (w 0x10bc222811b0459 0xab40eb850d00fe 0x240402785630aca 0xf0c0b5817708f2)))) (q (q (q (w 0x7645168652809f 0x28541428bdf1636 0xa94130825f15ba 0x19cc3498657009e) (w 0x1c842d486350d02 0x5ac0aa83c30dae 0x4742b18290809f 0x285405e89a7005e)) (q (w 0x1a4c38382a515ba 0x16a431986810ce6 0x17c1e286d70e42 0xc0b5804f020e) (w 0x3dc0bb800109a6 0x5d408c8155002a 0xc52017c01703c6 0x17dc1e18901048a))) (q (q (w 0x1d4c18b404f82c6 0x41c02a83c5029e 0xbc0828009009e 0x5407b800103c6) (w 0x166a017c01702ea 0x4b42a983bd09fa 0x13e23c80a70be2 0x3640f786690c85)) (q (w 0xa140278253023a 0x1d5433e81b10332 0x8a40b886390d1e 0x18cc2d4828d175e) (w 0xa9403083c50c6a 0x414256804d02d6 0x5407b85f70056 0xbc0aa853d0a06))))) (q (q (q (q (w 0x3200bc001002e 0x17dc30185eb08ee 0x165c1d384e8801b 0x177402b83bd0b22) (w 0x6ec278826b0bee 0x8d41398212805f 0x28540d2823680ab 0x19d434686d7137a)) (q (w 0x23e439885630aca 0x214c41684af0b6e 0x12ac36b40578efa 0x1cc42f48553003e) (w 0xf142dc872f11de 0x54026800d00ae 0x12006c0170002 0x1cbc47785eb08ee))) (q (q (w 0x16d400085f704d6 0x7ac17a8012800b 0x10fc236829507da 0x15e4f98080803f) (w 0x16002800d00c9 0x69404984250a01 0x6c50a828504aa 0xa944de85eb0dae)) (q (w 0x21443de804d105a 0x1a3433a850303ea 0x185c39788ef0e62 0x3600a85b90e76) (w 0x2145cf8137003d 0x6e1e289110bee 0x7e1528b791379 0x16d4398801b00c1)))) (q (q (q (w 0x400b8005001a 0x9cc13685e2800b 0x5a006c26b046a 0x17dc02a8001005e) (w 0x14000817502c6 0x129c06989008037 0x5c0838479095e 0x5407b83c50002)) (q (w 0x94037402f800a 0x60409682a505f6 0x5c00d83c5005e 0x5ac0ba801501ee) (w 0x79a00dc0050006 0x143c23b811506a2 0x1a3c3838901142a 0x12d408381a30786))) (q (q (w 0xa4c383402f820a 0xd44560850f01e6 0xbc0c88273046a 0x240b18119054a) (w 0xbe0ba8105096a 0x1360ba84b505a1 0x11dc5df88c10259 0x414004802f009a)) (q (w 0x17dc001816b0036 0x46400a80f7002e 0x140ba800102c6 0x1b4402780608037) (w 0x68c1e187550dae 0x12b429e85f7020e 0x269c079402f820a 0xf142d4867d036e)))))))) (q (q (q (q (q (w 0x5ac152802f001a 0xac08284ad0006 0x1407b801b0a7a 0x5400085f7002e) (w 0xe4ef80568003 0x12bc4b182f10dad 0x95a001c6ef0006 0x12c4002c01300a6)) (q (w 0x244409b84d7173e 0x362dc87310cea 0x18fc5b240159116 0x6e0a68466802f) (w 0xfc42b380b10879 0xbe17184c88057 0x13642280e1139d 0x2b02027c43f0501))) (q (q (w 0xc0264055846a 0xc145c286d68007 0x64c00085b90e62 0x1362dc8731121a) (w 0x7d408c405783ea 0x4d407b80f30f16 0x222a02bc00100ae 0x3ec17883f107d6)) (q (w 0x1cc433a8911016e 0x14a440d405f8b72 0x1df44038859109a 0x20a4452881480c3) (w 0x27da031c00110ca 0x2024400899701de 0xa2402989f680cb 0x2c7c03280b7144a)))) (q (q (q (w 0x243433a88a300a2 0x8242dc87310e5e 0x184000805700c6 0x552029c00100ae) (w 0x3dc07981070fce 0x402b8053026a 0x15e02f808080a7 0x269a02fc2730169)) (q (w 0x277c4f98a190036 0x1cc437789110cea 0x9cc44b884b0b72 0x2dc44583c1078a) (w 0x1e6443e8305102a 0x225c001401b8002 0x24346098273046a 0x1cc415f86ef1222))) (q (q (w 0x7410485b90e86 0x13a001c0530036 0xa3c1fa8c5504fe 0x244456783f907ba) (w 0x16e439884f10416 0x7f440a87a1016e 0x1db412d401b8002 0x14c001801b1402)) (q (w 0x1df412d88588007 0xe00080030037 0x3dc09a817705bd 0xe000800301e6) (w 0x5f2029c01d1361 0x1862118273046a 0x18e13982350829 0x14c000806110f9))))) (q (q (q (w 0xc1a026c003009a 0xdc1a782c91456 0x12f400184ef077a 0x1342029c04d0ada) (w 0x4c0d3825303fe 0x12c405c80b10086 0x2e7c36b86af07e2 0x1cdc37789110cea)) (q (w 0x1e842dc84750e62 0x21945c280531096 0x10e000800301ea 0x10e021820904b5) (w 0x14e278820b0611 0x6c0018043009a 0xec009401b8002 0x1b1c5d084b1034e))) (w 0x15440fc84d90ac2 0x41c1e1813502ee 0x10e000801b01ee 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,253),(1,132506655031448),(2,762607637858675766219084496930),(3,1441319014042550304),(4,128658296471663),(5,13825851550),(6,544989986845007954),(7,1720437187243892823),(8,27985420347),(9,3136288802389140717589),(10,66526561083474),(11,118486167690899165580296210),(12,64684431255922828039733403),(13,132506655031417),(14,15704498285),(15,11585942550809175089198),(16,990907380299677786),(17,1058472920455127223),(18,127008022913177),(19,8120868893),(20,990907379293085786),(21,59157542111498370841010789933262274564),(22,129208120058014),(23,14500744182781242916868),(24,8892402629444485177519),(25,17716936713),(26,17717329929),(28,115463853258982026109181982),(29,1531292598487629901),(30,36574175507462128998719492),(31,170427993464851),(32,11843309647113013018683),(33,132506655047892),(37,1842014031989407748),(39,999914576332693594),(40,208915598581789),(41,1085496718316462233),(42,999917327058411610),(43,299609600168656856947338977284),(44,8634067135526174146650),(45,8191345276104589115482),(46,13691617436),(47,127008023060570),(49,14429634650),(51,222656339492894),(52,25636429871),(53,20737662980),(54,227054990303311),(59,4605604835635325572374007909908783251669106692),(60,8670897558983346995354),(61,1720571877149917263),(64,1747438439814627332),(65,127008023060633),(70,19),(71,102770058370559571914858500),(72,484618589338174626597261366267676960456708),(74,1769956437951479812),(75,1783467236833591300),(76,9298212921440498843690),(77,66527030706211),(79,792312455186284004129456144388),(80,1135035764393836612),(81,4827795387613782640974770279612506),(85,130857387614409),(89,153933574250518),(93,11363572693558177849368),(98,175928102060061),(101,8191345277757145284698),(103,215511863255070),(109,762655699263944317619381968921),(110,72846340961480234409238681),(111,12282282137),(116,14429708439),(117,14429905047),(120,945881093495041116935261749252),(121,10201530392),(123,14228062292),(124,419248481534972314264169962387367631618052),(125,20669816852),(126,1373639670742876164),(127,13135405898152121057319),(128,224855362748446),(130,15436021862),(131,14362280022),(132,70126220951342273326072006),(133,307042983687591145357162283012),(134,108202661236107752769863710),(140,15704457325),(143,8458019849992731988930737840832516),(145,217708537167902),(146,215509513912350),(148,118781573882037241345441796),(150,13422755912),(151,13135613073079688339529),(153,12550627418),(154,16912449656),(160,16107110512),(163,66528037527631),(170,12214796342),(171,14315236411078370099204),(174,25300967531),(175,122060220833975),(181,12483231802),(186,15704457322),(187,983045),(188,999920077851131994),(190,122060220809369),(193,122608902586519),(194,8389599261),(199,100616522104934),(202,999913477022883930),(203,3763487097099068391454),(205,1747458231359619116),(206,138554573111416),(208,116561655300165),(212,927846539149631608),(214,8458710699116233602738718129750020),(220,8892375605648435830942),(222,8523418197379478118575),(223,1135035764393869433),(225,21475319856),(232,124809335447700),(233,25636331551),(238,235231277369251942769885536290),(240,1751936541212688388),(241,15704457315),(248,1787965338231652356),(249,3320792278522405650501),(250,132506923622583),(252,28186746884),(256,1513271052884099148),(261,129208187412655),(263,8892402627797633589357),(264,36573511307567041064845342),(266,841827035144198526891075059716),(268,1058472920119468215),(269,14429659287),(271,127008023158991),(275,208915598630941),(277,14500744182779632386066),(281,14295916634),(282,14430134362),(284,118211594346655),(288,1369155862660497452),(289,122609976328282),(295,210014304919631),(296,1062978720179544154),(300,14832803930),(301,8389599236),(305,1769950939722170372),(313,14967038042),(314,14966972506),(315,14966579290),(332,13209309967487582306351),(341,1058466872805679194),(343,27506124898046812728033284),(345,213880648065054),(354,990907380299948122),(361,999920077649698906),(370,68726725263420),(371,132506655146159),(376,1751946989861617668),(383,11953868503918762827842),(392,6912663599),(397,132504641650841),(409,1769961388371099652),(410,382843903960907794),(413,1837513183423201352),(415,841827035218026043279140995076),(419,175930249306137),(427,1787979085415464964),(444,1085496718383702055),(465,1085498367583764663),(466,563003835665784909),(468,1261041432714747912),(479,68726724976682),(498,14021128846213328314451),(499,128651250049084),(500,229254751756324),(501,1387163117297508421),(508,14967038126),(510,8707921675710759395486),(515,210027525103663),(553,195719647174733),(608,1878069770264944722),(615,23892639749),(619,2523181),(620,68726054076420),(623,93695551441268998171713540),(624,68726724984868),(630,307042983687591149205452980228),(659,93695551441271747756089348),(666,1711436585461522509),(674,1878069771271569412),(680,8388771844),(688,8388902916),(695,132507192090782),(697,132507192058014),(703,68723168034820),(721,544982289659535380),(722,8458710628695492840857334798581764),(727,210028196233247),(728,1751961284318208030),(740,7221379717263090432829185857912836),(759,131407411994782),(765,563006583773519876),(766,28110846098317550266187780),(769,3137657),(775,21477359661),(779,3547457),(800,3252503),(804,3449189),(805,3514649),(818,3219755),(826,3416373),(827,3449141),(831,199019188805706),(833,3449143),(838,3416379),(846,27918164071),(855,3481929),(867,3449173),(869,441403347124789316),(875,27985199186),(884,25636249679),(887,3416421),(898,3416427),(910,3481969),(921,3449209),(942,68727597604893),(959,1720513612228640892),(967,21475860528),(976,1135017065582338117),(988,27985240146),(990,126458065084500),(994,68725651243028),(1019,1135039055815188583),(1093,8120975442),(1101,25502392433),(1105,3383607),(1122,3481959),(1129,68726859587658),(1134,195720318345252),(1143,3383679),(1151,991326),(1155,1040449725718405270),(1156,2523141),(1158,3416445),(1160,3416405),(1173,1720545496387960887),(1177,68727597662268),(1188,1603350194404778020),(1191,3129423),(1200,8121073758),(1201,27985092643),(1230,959353042561581192),(1243,1603340847549161545),(1258,13135216819544397938756),(1277,544989436686442532),(1279,210014305083486),(1294,3449191),(1306,68727597834332),(1309,25636298783),(1315,1040453574143418569),(1323,25300787287),(1332,1657393389933281360),(1344,210013902397534),(1352,101561870416186148748034056),(1354,544997684701659216),(1358,1071985919434211494),(1382,25636511851),(1383,1085496718383702214),(1389,229254751756307),(1419,2580789),(1423,25502392365),(1449,25636511791),(1454,117661368910023),(1467,66526158225433),(1471,76170850031399920573841494),(1474,1135024768069632083),(1482,169328817414163),(1486,8389533799),(1491,1603350193397997645),(1513,25636331607),(1514,27716706391),(1524,229256563843149),(1530,210027525103647),(1537,25635856415),(1541,6577414231),(1558,1477242805352472646),(1565,14295916630),(1574,8892393622248250540207),(1578,1040449724778659998),(1581,21475860512),(1585,8389599345),(1606,11438116350465978597500),(1607,1711499815500619836),(1608,25301065757),(1619,1612345298024849487),(1620,1878054927059312663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2232427 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x78c03184430d95 0x409a80530436 0xc02180830342 0x222a001c01b01ee) (w 0x6e5c28877095a 0x2e9c04082f11115 0x243458f86ef0eba 0x2032021c5b50e62)) (q (w 0x12b401d84c100ae 0x1d744b180430b4e 0x1cc44868b1f1222 0x1cc437784cf0b6a) (w 0x114c1fa404d8b6a 0xd41d48097066a 0xbc40d381f10c36 0x2b6c32583c704aa))) (q (q (w 0x1bbc488867512c6 0x1cc439c888b07d2 0x21dc05b84ad0b6e 0x1340008799102a) (w 0x6a01ac003065e 0x7e200dc0010006 0x1cc439986ef099e 0x258c021404d8b6e)) (q (w 0x14e2df87310087 0x6e001804d0035 0x1544148bf5002d 0xf141e4833304e6) (w 0x258c47788a30dae 0x3d42db87310e5e 0x425687990806 0x13200bc00110ee)))) (q (q (q (w 0xd400d80170006 0x2ddc01940178006 0x1af410a8a91029a 0x172417880470c36) (w 0x1bbc48886d70d5e 0x1cc439b81a5034e 0x12b400dc5b513f6 0x1e6442587a110ee)) (q (w 0x4a019c0010b02 0x24342d1812f163e 0x12cc25886ef1222 0x16d400d87310b4e) (w 0x4e3c4884305f6 0x1cc437784cf0085 0xcc00985b5095a 0x4e2c08003002e))) (q (q (w 0x26a00bc05b0941 0x20435181e105fe 0xf341e7801b8096 0x6c1e880628067) (w 0xcc426808d01d6 0x6142d28bf51036 0x228c58f807b1116 0x24345f488c511de)) (q (w 0x16d439887370e5e 0x442c832f0efa 0x4c00188510f7a 0xce24188fe8037) (w 0x2c7c01981850b49 0x23bc03d8731121a 0x16d439b88c50e5e 0xbbc18783308067))))) (q (q (q (q (w 0x20436081e10402 0x4cc02740358096 0xafc13982351266 0xd1c05d4043844e) (w 0x10c2d2808d006a 0x185c3578be90cea 0x1ec4868b1f0e76 0x1cdc462872f11de)) (q (w 0x16d43988011105a 0x214441e8033109a 0x42c0877d10b2 0xc00987bd0036) (w 0xaf40d384e08027 0x1f12019c5390037 0xd615f844d0172 0xe92021c4ad09b1))) (q (q (w 0x1ac12940478896 0xf1c04b81f1034a 0x5dc15b80430792 0x4d42568047006a) (w 0x409a80330002 0x4c00180f7020a 0x12c401d80048007 0x14a002c5a70966)) (q (w 0x243458f80051212 0x16e439889110cea 0x5407c833e800b 0x24443cc8865170a) (w 0x16dc39889630cea 0x14c440a80250002 0x135c4888799011e 0x16dc39888810cea)))) (q (q (q (w 0xcea009c0010006 0x258454a81010422 0xf40368a3b00ee 0x1cc4488879910ca) (w 0x23bc5a987370e3a 0x5600085b70e5e 0x26dc2e4800d0121 0x54011884b004e)) (q (w 0x1abc48887990026 0x1bbc33a84d70e6e 0x16dc0ae887d0e62 0x3600080031102) (w 0x97c5fa894f032d 0x228c5a9800d1052 0x1cc4397896311de 0x134c00188810b6e))) (q (q (w 0x1dfa002c0050002 0x42db872f11de 0x1ccc37784cf03f2 0xc00285b70e62) (w 0x21646318854800b 0x160008003000a 0x244436b83eb0055 0x14437783e50cea)) (q (w 0x243429a852f0ba2 0xc0a080f702ee 0x360008005026a 0x49406786e914d1) (w 0xbf405883f28027 0xd409480950456 0x16bc00940158666 0x1b1c00a801396a6)))))) (q (q (q (q (q (w 0x1d1c0d281a70c92 0x1d4c15b889b09c2 0x5dc00686990e32 0xc0a0852f01ee) (w 0xe0008005026a 0x1648380e90ae5 0x3040c181d105cd 0xc0402e8195133a)) (q (w 0xdc06e831b069e 0x361de825909e2 0x1e6427682b30101 0x7e200ac00103a6) (w 0x1cc439986751212 0x1600280aa8047 0x541bb83730661 0xc2c40a80c90166))) (q (q (w 0x11dc209817d082a 0x30ec002884b11fe 0x192c26b8a5710ca 0x1ce433a86af11de) (w 0x16dc39887370e5e 0x1600180011102 0x20a200ac67509ad 0x85c203800b01da)) (q (w 0x23411540278002 0x2cc00a8027024a 0x5f420a88150192 0x87c47f847708fa) (w 0x30ec00081d30dde 0x228c3258bd510ca 0x1cc4397873911de 0xc00285b70002)))) (q (q (q (w 0xfe40748414800b 0x13c4567820b18aa 0x16dc0118004802b 0x3a40dc8242800b) (w 0x13c45238325120e 0x17ac65482608047 0x9640bc40279052 0x2d74162402b84e6)) (q (w 0x219401380338746 0x2c5c07840278002 0x90402280490c1e 0xb7410e85b10cda) (w 0x253c02081c30b5e 0xa9430185e90bd6 0xd600087991076 0x8cc12c813300b1))) (q (q (w 0xee0008c8c806f 0xec01bc1f5006d 0x8c2dc872f1146 0xe44144023801a) (w 0x219401980271476 0x228c015800109a6 0x16dc398872f11de 0x96401485730046)) (q (w 0x1401a80030466 0x96411980168047 0x148c626801c802f 0x9dc13a82e50016) (w 0x341de801708ee 0x12f4051400d89e2 0xb94107800a802f 0x5c23b827704ea))))) (q (q (q (q (w 0x341f3856d002a 0x13c40018233056e 0xff2006c0050046 0x148c014801584a2) (w 0x442e98c8f106e 0x9642db8731121a 0xadc00180050466 0x1600680011102)) (q (w 0x27fc007847716fd 0xc94084400d8002 0x2f4c4328c3b043e 0x23bc006887d097a) (w 0xc00285b70e5e 0x14631800109ee 0x3e566887c801b 0x5e000872f11de))) (q (q (w 0x36c1858c2d0129 0x8e440a85ef09d6 0x1e6441481bb004a 0x24ac0008865097a) (w 0x19045ea88651876 0x2d4c0e98123024a 0xc425801709ae 0x1abc3988675028e)) (q (w 0x1cbc45188ef0e6e 0x342db87390c96 0x12006c001000a 0x36006801798c6) (w 0x21f44ea81f30cfd 0xb200ec0010b02 0x7c41d40238052 0x19ac011801f8002)))) (q (q (q (w 0x140c5a98a3b00ce 0x17c432824f003a 0x1bbc11983e31096 0x1cc4382868d0cea) (w 0x142db872f11de 0x4001800d04b2 0x3e000800e803b 0x2d7429080190041)) (q (w 0x20a40dd8249153a 0x5429180ff04be 0x19ac00f80290bde 0x2d4c51d80670cc6) (w 0x19d411984d30806 0x12f428188a30d1a 0x1bbc39788ef001e 0xcbc12c85b70e62))) (q (q (w 0x9cc065400f8002 0x412c823310ca 0x54127800e802b 0x23bc001801d065e) (w 0x1400685b70e5e 0x8cc0114005802e 0x21ca006c00304b2 0x40df400f98c6)) (q (w 0x43429386d6802b 0x231439884ad023e 0x16dc39788a30e6e 0x13340a4810a802f) (w 0x3ec26b825311ba 0x42568799034a 0x1a451d80168033 0x23bc39b88c500f6))))))) (q (q (q (q (q (w 0x5e25685b70e5e 0x74c09183570dad 0x12b403d80690f32 0xb4c01a401d8002) (w 0x30ec00e825904e6 0x160400c801710ca 0x1cc433a86ef0f32 0x1cbc4778737118a)) (q (w 0x1fdc00085030b6e 0x1443b8003002a 0x7ec26540158002 0x96a00bc5390ba6) (w 0x6600a80050f12 0x6b415d80c51265 0x324407e8006803b 0x1cec30b801d1806))) (q (q (w 0x12b4377890d002e 0x2314034873117d2 0x16dc39788ef0e6e 0xc200bc581000f) (w 0x133c00b401d8ade 0x642db87310dde 0x17f200bc015000a 0x114c0d2814d055e)) (q (w 0x28d43dc89490ba6 0x243458f86ef0a5e 0x1c25685b70e62 0x1cc437784cf001e) (w 0xf8c00a80170b6e 0x4d2002c0050006 0x40ce40078002 0x560008098801f)))) (q (q (q (w 0x2a02000c0010141 0xf5410c401783ba 0x8740d3819a8033 0x17a42b085af0b62) (w 0x1a643a985eb0f1e 0x89c0ab40118022 0x1e3c34c890d0ba6 0xd5c0f0866f0482)) (q (w 0x984064806307a2 0x6bc0498683034e 0x15442fd81f90ac2 0x5dc0aa83110afe) (w 0xfe40af401f800e 0x761ea8239003a 0x740ba85450d39 0x440b5810507c6))) (q (q (w 0x7c0bb80070b02 0x1c15b85810006 0x1e200ec005020a 0x7e01481330556) (w 0x1bec3a98299002d 0x234c00a81a50d32 0x400d84e10a8a 0xf8c08c81750012)) (q (w 0x1c15b81770006 0x7a000c005020a 0xc605823304b2 0x41c08284ad02d6) (w 0x16040088001003a 0x140bb8007056e 0x287465384de8003 0x17ec0fc83cd0d06))))) (q (q (q (q (w 0x74083800102aa 0x1c0bb8105095a 0x6f41734001800a 0x87c11c81a90016) (w 0xdc001400987aa 0x5d42a2875317a6 0x2408383e303ea 0x1604008816b0002)) (q (w 0xc0bb8007056e 0xde42bf4009800a 0x27a005c177000e 0x151426c869905d2) (w 0x4640ba81e30992 0x13c40d2803f0016 0x7e42b086490d06 0x240aa857f0aa2))) (q (q (w 0xc1f1800109a6 0x1400382b702ee 0xefc56681de8003 0x11e4006400996a6) (w 0xbc17782e5025a 0x37c0798b9504c6 0x1d1c33b864902ee 0x640838b9d031e)) (q (w 0x240b58acd02ea 0x1d2438e80130cca 0x1d04477874d0c2e 0xadc27081a51136) (w 0x1c0a0852f0036 0x8aa001c0050006 0x95401f8c5b0286 0x185c009800302aa)))) (q (w 0x19dc341871d11de 0x1d243a0874d0c92 0x14bc44d801b0e8e 0xadc0008141001e) (w 0x5000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h25 h26 h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h81 h84 h90 h97 h108 h112 h114 h122 h123 h125
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2232427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4017,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1086 70),(R (R Z2169 u108 108) u122 122),Z3319⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4163,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1424 u90 90) u96 96),(R u63 Z2399 63),Z3574⟩,⟨(R (R Z553 u28 28) u44 44),Z1730,(R Z2694 u114 114),Z3792⟩,⟨(R u71 Z729 71),(R u70 Z1941 70),Z2859,Z3919⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R u7 Z1126 7),Z2280,Z3372⟩,⟨(R u65 Z402 65),(R Z1480 u125 125),(R u112 (R Z2483 u108 108) 112),Z3632⟩,⟨(R Z602 u5 5),Z1777,(R Z2752 u125 125),Z3833⟩,⟨(R u1 Z811 1),(R u71 Z1997 71),Z2909,Z3942⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4104,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1186 u20 20),Z2334,Z3425⟩,⟨Z460,Z1516,(R u50 Z2547 50),Z3696⟩,⟨(R u6 Z642 6),Z1832,Z2783,Z3873⟩,⟨(R u84 Z987 84),Z2064,Z3096,Z3968⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4128,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R (R Z1345 u25 25) u28 28) u31 31) u59 59),Z2362,Z3503⟩,⟨Z504,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2632,Z3746⟩,⟨Z682,Z1886,Z2819,Z3897⟩,⟨Z1034,(R Z2112 u97 97),(R (R Z3207 u122 122) u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1095 70),(R (R Z2191 u44 44) u59 59),Z3324⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1453 u25 25) u61 61),(R u112 Z2410 112),Z3579⟩,⟨Z570,(R Z1745 u114 114),Z2707,Z3806⟩,⟨Z739,(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4075,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),(R Z2297 u61 61),Z3378⟩,⟨Z417,(R u32 Z1484 32),(R u112 (R Z2487 u108 108) 112),Z3645⟩,⟨Z613,(R Z1794 u97 97),(R u50 Z2758 50),Z3840⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),(R u71 Z2003 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4110,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 Z1255 121),Z2339,Z3434⟩,⟨Z474,(R (R Z1530 u90 90) u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3712⟩,⟨(R u6 Z650 6),(R Z1847 u108 108),Z2794,Z3877⟩,⟨(R u84 Z998 84),(R u57 Z2074 57),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4135,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1350,(R u112 Z2367 112),Z3522⟩,⟨Z513,(R u1 Z1649 1),(R Z2645 u123 123),Z3757⟩,⟨(R u7 Z695 7),Z1905,(R u63 Z2824 63),Z3901⟩,⟨(R (R Z1053 u69 69) u81 81),Z2126,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4028,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),Z2214,Z3333⟩,⟨(R u1 Z373 1),Z1460,Z2419,Z3595⟩,⟨(R Z578 u108 108),Z1751,(R Z2722 u61 61),Z3823⟩,⟨(R u112 Z769 112),(R u7 Z1968 7),Z2888,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4081,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),Z2304,Z3385⟩,⟨(R u26 Z431 26),Z1490,(R u57 (R u50 Z2496 50) 57),Z3658⟩,⟨Z622,(R (R Z1820 u44 44) u52 52),(R u50 Z2765 50),Z3859⟩,⟨Z916,(R Z2033 u48 48),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4117,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u26 Z1286 26),(R Z2352 u48 48),Z3443⟩,⟨Z481,(R (R Z1582 u96 96) u127 127),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3718⟩,⟨(R u70 Z664 70),Z1852,(R Z2805 u114 114),Z3881⟩,⟨(R u84 Z1002 84),(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3976⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4153,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1371 u123 123),Z2372,Z3550⟩,⟨Z522,Z1698,(R u84 Z2680 84),Z3778⟩,⟨(R Z709 u31 31),(R u6 Z1920 6),Z2836,Z3909⟩,⟨(R u6 Z1065 6),(R (R Z2141 u44 44) u58 58),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4065,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1113 7),(R (R Z2221 u108 108) u123 123),Z3341⟩,⟨(R u1 Z386 1),(R Z1476 u125 125),(R u112 Z2469 112),Z3615⟩,⟨Z590,Z1763,(R Z2747 u125 125),Z3827⟩,⟨(R u1 Z795 1),(R u7 Z1977 7),Z2903,Z3935⟩⟩,⟨⟨⟨Z189,Z4087,Z189,Z189⟩,Z1158,(R Z2326 u125 125),Z3408⟩,⟨(R u26 Z440 26),(R u32 Z1496 32),(R u57 Z2505 57),Z3668⟩,⟨Z633,(R (R Z1825 u44 44) u52 52),(R u50 Z2771 50),Z3863⟩,⟨(R u84 Z931 84),(R u112 Z2048 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4121,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u112 Z2358 112),Z3470⟩,⟨Z496,(R u32 Z1601 32),(R (R Z2615 u52 52) u59 59),Z3733⟩,⟨(R u70 Z673 70),(R Z1874 u5 5),(R u63 Z2811 63),Z3885⟩,⟨Z1019,(R u121 Z2100 121),Z3198,Z3986⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4158,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u84 Z1409 84),(R u63 Z2394 63),Z3568⟩,⟨Z538,(R u50 Z1705 50),Z2690,Z3784⟩,⟨(R u71 Z721 71),(R u6 Z1925 6),Z2845,Z3915⟩,⟨(R u6 Z1073 6),(R Z2165 u108 108),(R u112 Z3307 112),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4018,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1089 70),Z2170,Z3320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4165,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1428,(R u63 Z2401 63),Z3575⟩,⟨Z554,(R (R Z1742 u97 97) u114 114),Z2700,Z3801⟩,⟨(R u71 Z730 71),(R u70 Z1944 70),Z2863,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),Z2283,Z3373⟩,⟨(R u65 Z405 65),Z1481,(R u112 (R Z2484 u108 108) 112),Z3641⟩,⟨Z607,Z1778,Z2753,Z3835⟩,⟨Z845,(R u71 Z1999 71),Z2910,Z3943⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4107,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u84 Z1196 84),Z2335,Z3427⟩,⟨(R Z468 u90 90),Z1517,(R u50 Z2548 50),Z3707⟩,⟨(R u6 Z644 6),Z1837,Z2787,Z3874⟩,⟨(R u84 Z992 84),(R u57 Z2067 57),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4129,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2363,Z3505⟩,⟨Z506,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2641 u123 123),Z3749⟩,⟨Z686,Z1892,(R u63 Z2820 63),Z3898⟩,⟨Z1039,Z2117,(R Z3208 u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1097 70),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z1454 u25 25) u31 31) u61 61),(R u112 Z2412 112),Z3589⟩,⟨Z574,Z1746,Z2713,Z3813⟩,⟨(R u32 Z745 32),Z1952,(R Z2883 u64 64),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4078,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1146 71),(R Z2299 u61 61),Z3380⟩,⟨Z421,(R u32 Z1485 32),Z2488,Z3652⟩,⟨Z616,(R Z1795 u97 97),(R u50 Z2759 50),Z3841⟩,⟨Z898,(R u71 Z2004 71),(R u121 Z2942 121),Z3951⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4111,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1258 121),Z2346,Z3437⟩,⟨Z477,(R (R Z1533 u90 90) u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3713⟩,⟨(R u6 Z651 6),(R Z1849 u108 108),(R Z2800 u114 114),Z3878⟩,⟨(R u84 Z999 84),(R u57 Z2076 57),(R (R Z3103 u108 108) u123 123),Z3973⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4136,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1353,(R u112 Z2368 112),Z3524⟩,⟨Z516,(R u1 Z1655 1),(R Z2646 u123 123),Z3763⟩,⟨(R u7 Z697 7),(R u6 Z1912 6),Z2829,Z3902⟩,⟨Z1057,Z2135,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4029,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),(R (R Z2217 u108 108) u123 123),Z3335⟩,⟨(R u1 Z377 1),Z1462,Z2421,Z3596⟩,⟨(R Z579 u108 108),Z1752,Z2729,Z3824⟩,⟨(R u112 Z772 112),(R u7 Z1971 7),Z2896,Z3932⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4084,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1153 71),Z2317,Z3386⟩,⟨(R u26 Z433 26),(R u32 (R u26 Z1492 26) 32),(R u57 (R u50 Z2497 50) 57),Z3660⟩,⟨Z625,(R Z1821 u44 44),(R u50 Z2766 50),Z3860⟩,⟨(R Z919 u20 20),(R Z2035 u48 48),Z3052,Z3957⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4118,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R Z2353 u48 48),Z3445⟩,⟨Z484,(R (R Z1583 u96 96) u127 127),Z2594,Z3719⟩,⟨(R u70 Z667 70),Z1860,Z2806,Z3882⟩,⟨(R u84 Z1003 84),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3979⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4154,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1372 u123 123),Z2374,Z3563⟩,⟨Z526,(R u50 Z1699 50),Z2681,Z3780⟩,⟨(R u71 Z714 71),(R u6 Z1921 6),Z2838,Z3910⟩,⟨(R u6 Z1067 6),(R Z2142 u58 58),Z3301,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4066,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),(R Z2222 u123 123),Z3351⟩,⟨(R Z391 u25 25),(R Z1477 u125 125),(R u112 Z2471 112),Z3616⟩,⟨Z596,Z1768,(R Z2748 u125 125),Z3828⟩,⟨(R u1 Z798 1),(R u7 Z1978 7),Z2906,Z3936⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4088,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,(R Z2327 u125 125),Z3415⟩,⟨Z443,(R u32 Z1497 32),(R u57 Z2506 57),Z3672⟩,⟨(R u6 Z635 6),Z1826,Z2777,Z3864⟩,⟨(R u84 Z933 84),(R u112 Z2051 112),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3961⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4123,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u112 Z2359 112),Z3472⟩,⟨Z500,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3735⟩,⟨(R u70 Z674 70),(R Z1875 u5 5),(R u63 Z2814 63),Z3886⟩,⟨Z1022,(R u121 Z2102 121),Z3199,Z3987⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4159,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u84 Z1410 84),Z2395,Z3569⟩,⟨(R (R Z550 u28 28) u44 44),(R u50 Z1707 50),(R u84 Z2691 84),Z3786⟩,⟨(R u71 Z723 71),Z1926,(R Z2856 u127 127),Z3916⟩,⟨(R u6 Z1074 6),(R (R Z2166 u108 108) u122 122),(R (R Z3312 u96 96) u127 127),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),Z2183,Z3321⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1450 u25 25) u31 31) u61 61),(R Z2404 u48 48),Z3577⟩,⟨Z559,(R (R Z1743 u97 97) u114 114),Z2704,Z3803⟩,⟨(R u71 Z732 71),(R u70 Z1947 70),Z2869,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4073,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1139 71),Z2289,Z3375⟩,⟨(R u65 Z411 65),(R u32 (R u26 Z1482 26) 32),(R u112 Z2485 112),Z3642⟩,⟨Z609,Z1780,(R u50 Z2754 50),Z3837⟩,⟨(R u50 (R u26 Z854 26) 50),(R u71 Z2000 71),Z2911,Z3944⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4108,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u84 Z1202 84),Z2336,Z3432⟩,⟨(R Z472 u90 90),(R (R Z1528 u90 90) u96 96),(R u50 Z2551 50),Z3708⟩,⟨(R u6 Z647 6),Z1841,Z2788,Z3875⟩,⟨(R u84 Z994 84),(R u57 Z2070 57),(R (R Z3100 u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4130,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),Z2365,Z3519⟩,⟨Z510,(R u1 Z1644 1),(R Z2642 u123 123),Z3754⟩,⟨(R u7 Z688 7),(R (R Z1900 u69 69) u97 97),(R u63 Z2821 63),Z3899⟩,⟨Z1045,Z2122,(R (R Z3209 u122 122) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4026,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u70 Z1099 70),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨Z368,Z1457,(R u112 Z2413 112),Z3591⟩,⟨(R Z575 u108 108),Z1748,Z2716,Z3816⟩,⟨(R u32 Z751 32),(R u7 Z1965 7),(R (R Z2884 u52 52) u64 64),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1148 71),(R Z2301 u61 61),Z3382⟩,⟨(R u26 Z424 26),(R u26 Z1487 26),(R u57 (R u50 Z2490 50) 57),Z3653⟩,⟨Z618,(R Z1798 u97 97),(R u50 Z2760 50),Z3854⟩,⟨Z909,Z2011,(R u121 Z2943 121),Z3952⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4113,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1261 121),Z2348,Z3439⟩,⟨Z478,Z1571,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3715⟩,⟨(R u6 Z653 6),(R Z1850 u108 108),(R Z2801 u114 114),Z3879⟩,⟨(R u84 Z1000 84),(R u57 Z2078 57),Z3158,Z3974⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4137,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1365,(R u112 Z2369 112),Z3545⟩,⟨Z519,Z1693,Z2678,Z3775⟩,⟨(R u7 Z701 7),(R u6 Z1914 6),Z2833,Z3903⟩,⟨(R u6 Z1060 6),(R (R Z2138 u44 44) u58 58),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4030,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1105,(R (R Z2219 u108 108) u123 123),Z3337⟩,⟨(R u1 Z379 1),Z1468,(R u112 Z2464 112),Z3613⟩,⟨Z580,Z1754,Z2736,Z3825⟩,⟨(R u112 Z778 112),(R u7 Z1973 7),Z2897,Z3933⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4085,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1155 71),(R Z2323 u125 125),Z3388⟩,⟨Z434,(R u32 (R u26 Z1493 26) 32),(R u57 Z2499 57),Z3661⟩,⟨(R Z627 u69 69),(R (R Z1823 u44 44) u52 52),Z2767,Z3861⟩,⟨(R Z921 u20 20),(R u112 Z2042 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3958⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4119,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R u112 Z2356 112),Z3446⟩,⟨Z490,(R (R Z1584 u96 96) u127 127),Z2607,Z3721⟩,⟨(R u70 Z668 70),Z1866,Z2807,Z3883⟩,⟨Z1004,(R u121 Z2093 121),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3980⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4155,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1373 u123 123),Z2380,Z3564⟩,⟨Z527,(R u50 Z1701 50),(R u84 Z2682 84),Z3782⟩,⟨(R u71 Z717 71),(R u6 Z1923 6),Z2839,Z3911⟩,⟨(R u6 Z1069 6),(R (R Z2143 u44 44) u58 58),(R u112 Z3302 112),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4067,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z2276,Z3352⟩,⟨(R u65 Z396 65),(R Z1478 u125 125),(R u112 Z2481 112),Z3619⟩,⟨Z599,Z1769,(R Z2750 u125 125),Z3829⟩,⟨(R u1 Z804 1),(R u71 Z1991 71),Z2907,Z3939⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4102,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1172 32),(R Z2328 u125 125),Z3417⟩,⟨Z451,(R u26 Z1499 26),(R u121 Z2525 121),Z3689⟩,⟨(R u6 Z638 6),Z1828,Z2781,Z3866⟩,⟨Z942,(R u112 Z2054 112),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3962⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4126,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1322,Z2360,Z3498⟩,⟨Z501,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3739⟩,⟨(R u70 Z676 70),(R Z1878 u5 5),(R u63 Z2815 63),Z3895⟩,⟨(R Z1025 u5 5),(R u121 Z2106 121),(R (R Z3205 u122 122) u125 125),Z3991⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4160,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1411,(R u63 Z2396 63),Z3570⟩,⟨(R (R Z551 u28 28) u44 44),(R u50 Z1710 50),(R u84 Z2692 84),Z3787⟩,⟨(R u71 Z726 71),(R u70 Z1938 70),(R Z2857 u127 127),Z3917⟩,⟨(R u6 Z1076 6),(R (R Z2167 u108 108) u122 122),Z3317,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1093 70),Z2188,Z3323⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z1451 u25 25) u31 31) u61 61),(R u112 Z2409 112),Z3578⟩,⟨Z565,(R (R Z1744 u97 97) u114 114),Z2706,Z3805⟩,⟨Z735,(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1142 71),Z2294,Z3376⟩,⟨(R u65 Z412 65),(R u32 Z1483 32),(R u112 (R Z2486 u108 108) 112),Z3644⟩,⟨Z612,Z1789,Z2755,Z3839⟩,⟨(R u50 (R u26 Z863 26) 50),(R u71 Z2002 71),(R u57 Z2926 57),Z3949⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4109,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1213 u96 96),Z2337,Z3433⟩,⟨(R Z473 u90 90),(R (R Z1529 u90 90) u96 96),(R u50 Z2560 50),Z3710⟩,⟨(R u6 Z648 6),(R Z1846 u108 108),Z2793,Z3876⟩,⟨(R u84 Z995 84),(R u57 Z2072 57),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4134,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R Z1348 u25 25) u31 31) u59 59),(R u112 Z2366 112),Z3521⟩,⟨Z512,(R u1 Z1647 1),(R Z2644 u123 123),Z3756⟩,⟨(R u7 Z691 7),(R (R Z1901 u69 69) u97 97),(R u63 Z2823 63),Z3900⟩,⟨(R (R Z1051 u69 69) u81 81),Z2124,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,(R u70 Z1100 70),(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨(R u1 Z370 1),Z1459,(R u112 Z2415 112),Z3593⟩,⟨(R Z577 u108 108),Z1749,(R Z2721 u61 61),Z3817⟩,⟨(R Z761 u48 48),(R u7 Z1967 7),(R (R Z2885 u52 52) u64 64),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1150 71),(R Z2302 u61 61),Z3384⟩,⟨Z425,(R u26 Z1488 26),(R u57 (R u50 Z2493 50) 57),Z3656⟩,⟨Z619,Z1799,(R u50 Z2764 50),Z3858⟩,⟨Z913,Z2023,(R u121 Z2944 121),Z3955⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4114,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1263 u81 81) u90 90),(R Z2351 u48 48),Z3441⟩,⟨Z480,Z1572,(R (R u50 Z2566 50) u58 58),Z3716⟩,⟨(R u70 Z661 70),(R Z1851 u108 108),(R Z2802 u114 114),Z3880⟩,⟨(R u84 Z1001 84),(R u57 Z2080 57),Z3178,Z3975⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4138,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1370 u123 123),(R u112 Z2371 112),Z3547⟩,⟨Z521,(R u50 Z1696 50),Z2679,Z3776⟩,⟨(R u7 Z704 7),(R u6 Z1918 6),Z2835,Z3904⟩,⟨(R u6 Z1063 6),(R (R Z2140 u44 44) u58 58),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4063,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1110,(R (R Z2220 u108 108) u123 123),Z3339⟩,⟨(R u1 Z383 1),Z1471,(R u112 Z2465 112),Z3614⟩,⟨Z586,Z1760,Z2745,Z3826⟩,⟨(R Z786 u96 96),(R u7 Z1976 7),Z2901,Z3934⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4086,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1156 71),(R Z2325 u125 125),Z3390⟩,⟨(R u26 Z437 26),(R u32 (R u26 Z1494 26) 32),(R u57 Z2502 57),Z3663⟩,⟨(R Z628 u69 69),(R (R Z1824 u44 44) u52 52),(R u50 Z2770 50),Z3862⟩,⟨(R u84 Z929 84),(R u112 Z2045 112),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4120,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R u112 Z2357 112),Z3462⟩,⟨Z493,(R (R Z1585 u96 96) u127 127),Z2613,Z3722⟩,⟨(R u70 Z670 70),Z1869,(R u63 Z2808 63),Z3884⟩,⟨Z1013,(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64),Z3985⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4156,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1374 u123 123),Z2382,Z3566⟩,⟨Z528,Z1704,(R u84 Z2683 84),Z3783⟩,⟨(R u71 Z720 71),(R u6 Z1924 6),Z2844,Z3912⟩,⟨(R u6 Z1071 6),(R (R Z2164 u108 108) u122 122),(R u112 Z3304 112),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4068,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),Z2277,Z3353⟩,⟨(R u65 Z399 65),(R Z1479 u125 125),(R u112 (R Z2482 u108 108) 112),Z3620⟩,⟨(R Z601 u5 5),Z1772,(R Z2751 u125 125),Z3830⟩,⟨(R u1 Z808 1),(R u71 Z1993 71),Z2908,Z3941⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4103,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1178 32),Z2329,Z3424⟩,⟨Z454,(R u26 Z1500 26),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3690⟩,⟨(R u6 Z641 6),Z1831,Z2782,Z3868⟩,⟨(R u84 Z981 84),Z2060,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4127,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R (R Z1344 u25 25) u28 28) u31 31) u59 59),Z2361,Z3501⟩,⟨Z503,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2623,Z3743⟩,⟨(R u70 Z677 70),Z1881,(R u63 Z2817 63),Z3896⟩,⟨(R Z1027 u5 5),(R u121 Z2109 121),(R (R Z3206 u122 122) u125 125),Z3992⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4162,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u84 Z1421 84),(R u63 Z2398 63),Z3572⟩,⟨(R (R Z552 u28 28) u44 44),Z1715,(R u84 Z2693 84),Z3789⟩,⟨(R u71 Z727 71),(R u70 Z1940 70),(R Z2858 u127 127),Z3918⟩,⟨(R u6 Z1077 6),(R Z2168 u122 122),Z3318,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
