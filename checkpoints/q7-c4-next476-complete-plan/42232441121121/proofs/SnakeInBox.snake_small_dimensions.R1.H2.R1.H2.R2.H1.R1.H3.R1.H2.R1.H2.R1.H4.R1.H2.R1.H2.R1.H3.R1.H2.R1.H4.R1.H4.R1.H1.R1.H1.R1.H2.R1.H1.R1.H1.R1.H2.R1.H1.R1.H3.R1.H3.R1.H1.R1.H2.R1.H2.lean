import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2232427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630920282) (lf 155653) (lf 155653)) (lf 15906349229) (lf 1531274456545771540) (lf 68726792364093)) (node (node (lf 46731190509587) (lf 128657088397396) (lf 46731190509587) (lf 46731190509587)) (lf 1531963) (lf 14832804045) (lf 3473689)) (node (lf 2214830101) (lf 5704884293) (lf 1071984270166769830) (lf 3293515)) (node (lf 56628540153895) (lf 6241755205) (lf 7584211023) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 117657945423896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 1540282755446259734) (lf 25636487262)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 846779546229620890) (lf 12913148743045081579550) (lf 3375401)) (node (lf 8117414157133615939732) (lf 14430052551) (lf 1117024664621220008) (lf 3359067)) (node (lf 1333088032240467976) (lf 5436465223) (lf 131407411994799) (lf 3441023))) (node (node (node (lf 1417361) (lf 136350717116456) (lf 1417361) (lf 1417361)) (lf 1080961229026295952) (lf 12765561280206010400794) (lf 3350935)) (node (lf 1261025489527685140) (lf 8389107757) (lf 1153043565163184288) (lf 3473717)) (node (lf 12819095703) (lf 1477224663142137864) (lf 1071985919098699946) (lf 3359079)) (node (lf 58827831877675) (lf 16040845519) (lf 141303419363561) (lf 15704342533))) (node (node (node (lf 270353) (lf 126456320278586) (lf 270353) (lf 270353)) (lf 101717107957927) (lf 68725718605853) (lf 3326221)) (node (lf 32437539397651) (lf 21475328032) (lf 7315431461) (lf 3408193)) (node (lf 6644097059) (lf 1486246157188972619) (lf 132507057873101) (lf 3342703)) (node (lf 7315234859) (lf 5704933395) (lf 1728691) (lf 16643981319)))) (node (node (node (node (lf 73733) (lf 15704662122) (lf 73733) (lf 73733)) (lf 3288719399) (lf 120960574963908) (lf 1711436585126035516)) (node (node (lf 5704458261) (lf 119861129461846) (lf 5704458261) (lf 5704458261)) (lf 1414163272302936090) (lf 16980353181) (lf 3195163)) (node (lf 6241361941) (lf 14295867589) (lf 132506789404841) (lf 3342673)) (node (lf 88859811084653856798556166) (lf 13758980293) (lf 61030076833839) (lf 3187075))) (node (node (node (lf 109962438246537) (lf 131951596797976) (lf 109962438246537) (lf 109962438246537)) (lf 1450033) (lf 118211594469526) (lf 17249050865)) (node (node (lf 100615985504407) (lf 136355146301546) (lf 100615985504407) (lf 100615985504407)) (lf 4094124077) (lf 14967038159) (lf 3506473)) (node (lf 6375612447) (lf 127008023060679) (lf 59930565173291) (lf 3277149)) (node (lf 101716705222823) (lf 6375989323) (lf 1080995317645164718) (lf 57349))) (node (node (node (lf 1679533) (lf 116560447045686) (lf 1679533) (lf 1679533)) (lf 169328817504276) (lf 121510733439131) (lf 3514795)) (node (lf 88520954929301) (lf 103916332482716) (lf 843875) (lf 3408183)) (node (lf 1318945) (lf 128107132035269) (lf 8389501035) (lf 3506535)) (node (lf 10994736874783114616866) (lf 62127843418185) (lf 141303419314385) (lf 139271))) (node (node (node (lf 1319057) (lf 138550948364346) (lf 1319057) (lf 1319057)) (lf 855785096552530086) (lf 12839492372788973043740) (lf 3260687)) (node (lf 10404224882845128286226) (lf 1630405) (lf 1603340847549022244) (lf 3547567)) (node (lf 303139) (lf 14698537163) (lf 139104396091597) (lf 3457393)) (node (lf 4094009381) (lf 14430150867) (lf 3080313) (lf 11274616849)))) (node (node (node (node (lf 73735) (lf 16644186232) (lf 73735) (lf 73735)) (lf 7449468967) (lf 990909030104334484) (lf 140754468831420)) (node (node (lf 10470228117) (lf 136353804124246) (lf 10470228117) (lf 10470228117)) (lf 103916399648923) (lf 1826911) (lf 3178785)) (node (lf 12684861595) (lf 47834058006599) (lf 136905372803273) (lf 3473749)) (node (lf 127005875314855) (lf 14832771277) (lf 7449927727) (lf 3416479))) (node (node (node (lf 237573) (lf 102265856147496) (lf 237573) (lf 237573)) (lf 7583703085) (lf 52233044189267) (lf 3187075)) (node (node (lf 100066162573463) (lf 138555109113976) (lf 100066162573463) (lf 100066162573463)) (lf 4094124061) (lf 17248805085) (lf 3260715)) (node (lf 10551960966121102983190) (lf 127008023109831) (lf 13355938164705535475754) (lf 3342687)) (node (lf 101716705222793) (lf 14027448519) (lf 1657386792662171728) (lf 11274616837))) (node (node (node (lf 647185) (lf 128655075131446) (lf 647185) (lf 647185)) (lf 169328817504276) (lf 999920078253801626) (lf 3211529)) (node (lf 101715631349909) (lf 105015911309487) (lf 6913024035) (lf 3522871)) (node (lf 88521357631641) (lf 1044945627757707400) (lf 7584194637) (lf 3441003)) (node (lf 129205167055019) (lf 16174948559) (lf 8892402629997261095088) (lf 12482723847))) (node (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 855784546461073558) (lf 14832853197) (lf 3277077)) (node (lf 120409073901723) (lf 1859783) (lf 1612349146651181126) (lf 3227975)) (node (lf 368677) (lf 1053962173398221003) (lf 1080994218401956012) (lf 3424627)) (node (lf 11611234469) (lf 1761491) (lf 3080313) (lf 12482723857)))) (node (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 52232641470487) (lf 25636487262)) (node (node (lf 47830433718291) (lf 131956025983066) (lf 47830433718291) (lf 47830433718291)) (lf 102816351084699) (lf 6376087631) (lf 3211559)) (node (lf 14832378013) (lf 12027664488512367419398) (lf 1117024664621465800) (lf 3408215)) (node (lf 126456052383911) (lf 15906611405) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 630813) (lf 119858042454056) (lf 630813) (lf 630813)) (lf 132503030849705) (lf 52232909905947) (lf 3252619)) (node (lf 1253401) (lf 499741) (lf 17248690337) (lf 3309873)) (node (lf 14966595743) (lf 1477224663142154308) (lf 1071986469458690250) (lf 3424613)) (node (lf 8560118005452542083208) (lf 14966972619) (lf 1657386792527724592) (lf 14227767301))) (node (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (lf 20804198422) (lf 51133398294605) (lf 3195149)) (node (lf 828746454143238280) (lf 105015844126878) (lf 1925347) (lf 3506491)) (node (lf 725166411895472272) (lf 58829979623499) (lf 8389501005) (lf 3309933)) (node (lf 1417261) (lf 8855378520966094717072) (lf 811091) (lf 14630469639))) (node (node (node (lf 5570256915) (lf 138551887888456) (lf 5570256915) (lf 5570256915)) (lf 136901614182553) (lf 139103053766869) (lf 3277079)) (node (lf 2214830107) (lf 1613893) (lf 131407277777063) (lf 3457353)) (node (lf 30239321546787) (lf 7315497035) (lf 62129856929895) (lf 3252619)) (node (lf 12685025453) (lf 51132995624981) (lf 17181909176) (lf 14228267092))))) (node (node (node (node (node (lf 286725) (lf 15435874321) (lf 286725) (lf 286725)) (lf 8707709976289488486564) (lf 1531270608053633044) (lf 208915598770268)) (node (node (lf 5704425491) (lf 131955623329876) (lf 5704425491) (lf 5704425491)) (lf 33539064422427) (lf 16980353237) (lf 3490073)) (node (lf 4093911069) (lf 11953868503918762827780) (lf 1071983720075411622) (lf 3391821)) (node (lf 56628540137507) (lf 7315497029) (lf 7584210991) (lf 3473785))) (node (node (node (lf 110512261243017) (lf 119856968712216) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 122609976533143) (lf 25636487262)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 855786745484361882) (lf 14967070935) (lf 3408169)) (node (lf 1302559) (lf 15503794375) (lf 1925227) (lf 3391835)) (node (lf 1333091880732508168) (lf 6376005711) (lf 1080995317913796814) (lf 3473791))) (node (node (node (lf 1679505) (lf 138549740404776) (lf 1679505) (lf 1679505)) (lf 12550856883) (lf 12765570287405265141786) (lf 3416479)) (node (lf 1261021641035644936) (lf 8389107741) (lf 140752388227232) (lf 3506485)) (node (lf 14966579351) (lf 114912455614661) (lf 1941613) (lf 3408231)) (node (lf 58827831894059) (lf 8781650092566125297862) (lf 132507192074449) (lf 16107044869))) (node (node (node (lf 401425) (lf 128655343566906) (lf 401425) (lf 401425)) (lf 101717107957911) (lf 68725718556749) (lf 3162383)) (node (lf 50031738724379) (lf 175925887369248) (lf 195720318304324) (lf 3440961)) (node (lf 6644129827) (lf 14698520779) (lf 132507057873069) (lf 3375473)) (node (lf 3288703013) (lf 6107619411) (lf 15168323762) (lf 16912449543)))) (node (node (node (node (lf 172037) (lf 16107044881) (lf 172037) (lf 172037)) (lf 7449485359) (lf 990909030104334484) (lf 141304224653533)) (node (node (lf 5704491029) (lf 126458199326806) (lf 5704491029) (lf 5704491029)) (lf 172627285327898) (lf 139103053717709) (lf 3244315)) (node (lf 6241624093) (lf 117111747322053) (lf 136904835915977) (lf 3375445)) (node (lf 88859811120685952352403462) (lf 14832738507) (lf 7449960527) (lf 3219847))) (node (node (node (lf 237585) (lf 136349643374616) (lf 237585) (lf 237585)) (lf 3288719401) (lf 122060220711062) (lf 17249018097)) (node (node (lf 118208171548823) (lf 138554169589866) (lf 118208171548823) (lf 118208171548823)) (lf 4094124061) (lf 14967038111) (lf 3522857)) (node (lf 2080595991) (lf 14430101703) (lf 61030076801067) (lf 3342685)) (node (lf 101716168335497) (lf 6375989319) (lf 1076488969238724782) (lf 139269))) (node (node (node (lf 112161730035856) (lf 117659958689846) (lf 112161730035856) (lf 112161730035856)) (lf 20670021668) (lf 121510733373595) (lf 3547567)) (node (lf 101715094462613) (lf 138551150198956) (lf 876643) (lf 3424567)) (node (lf 2214846489) (lf 128106595131529) (lf 7315742797) (lf 3539303)) (node (lf 102816082665643) (lf 12396576851988690042896) (lf 132506789224625) (lf 10200743943))) (node (node (node (lf 1450129) (lf 116561655005256) (lf 1450129) (lf 1450129)) (lf 855785096552530070) (lf 12839492372788972978204) (lf 3293455)) (node (lf 10404368998033204142098) (lf 1663173) (lf 195720318058532) (lf 3342661)) (node (lf 3020234789) (lf 15772278987) (lf 139104396091565) (lf 3482023)) (node (lf 7315234853) (lf 14698586323) (lf 3080313) (lf 11275477032)))) (node (node (node (node (lf 188423) (lf 16912449553) (lf 188423) (lf 188423)) (lf 11879702699) (lf 120960574849172) (lf 140754468700348)) (node (node (lf 14228357269) (lf 138552827412566) (lf 14228357269) (lf 14228357269)) (lf 105015911276715) (lf 52232909938767) (lf 3211553)) (node (lf 14832345243) (lf 56630151028807) (lf 136905372803241) (lf 3490133)) (node (lf 127005875364007) (lf 15906513101) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 368645) (lf 109962437656616) (lf 368645) (lf 368645)) (lf 7583703081) (lf 52233044189211) (lf 3195139)) (node (lf 117658348617879) (lf 8389107771) (lf 17248805073) (lf 3309867)) (node (lf 10805829787) (lf 1035945575865450695) (lf 131407546245323) (lf 3514795)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 1657386792662171696) (lf 12214255621))) (node (node (node (lf 647215) (lf 131953610063926) (lf 647215) (lf 647215)) (lf 169328817504276) (lf 990912328639266970) (lf 3227913)) (node (lf 101715631349897) (lf 105015911309471) (lf 7181459491) (lf 3359035)) (node (lf 10805829789) (lf 1044949476249747592) (lf 7584194605) (lf 3457387)) (node (lf 102266259734699) (lf 14027432137) (lf 9445818464107209818288) (lf 13422362631))) (node (node (node (lf 5570207763) (lf 128656283091016) (lf 5570207763) (lf 5570207763)) (lf 101717107875993) (lf 16980353243) (lf 3162391)) (node (lf 102265185861787) (lf 1728715) (lf 1612349146651181094) (lf 3375433)) (node (lf 1376421) (lf 1679437) (lf 1135037413930401964) (lf 3473779)) (node (lf 12684992683) (lf 1794259) (lf 141303956185273) (lf 13422362641)))) (node (node (node (node (lf 40134926082057) (lf 102264782405656) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 1540282755446358086) (lf 3129454)) (node (node (lf 30238650343447) (lf 136354072559706) (lf 30238650343447) (lf 30238650343447)) (lf 855787295844221098) (lf 6376087583) (lf 3227943)) (node (lf 12684861589) (lf 12027736546106405347334) (lf 1117024664621465768) (lf 3424599)) (node (lf 1384489) (lf 8707854109071898132676) (lf 132507192058063) (lf 3359103))) (node (node (node (lf 630829) (lf 126455112319016) (lf 630829) (lf 630829)) (lf 132503030833321) (lf 50033349713947) (lf 3260675)) (node (lf 18143619768341) (lf 1024061) (lf 140752388325584) (lf 3375413)) (node (lf 10671579287) (lf 12101424440460528091144) (lf 1071986469458690218) (lf 3457381)) (node (lf 8560118009301034123400) (lf 16040714443) (lf 132507192107241) (lf 14362001413))) (node (node (node (lf 1695919) (lf 116560715481146) (lf 1695919) (lf 1695919)) (lf 170427993604118) (lf 68725718605909) (lf 3244301)) (node (lf 828750302635278472) (lf 105015575691422) (lf 7315677253) (lf 3522875)) (node (lf 2617548835) (lf 58829979639883) (lf 8389500973) (lf 3342701)) (node (lf 3288703019) (lf 1728595) (lf 24831082578) (lf 15435874311))) (node (node (node (lf 10109185061857406386195) (lf 117661971955796) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 101717040758936) (lf 121510733455517) (lf 3375385)) (node (lf 1946378261) (lf 46734412161093) (lf 1071984270166999238) (lf 3490121)) (node (lf 56627600613411) (lf 5436448837) (lf 7584211051) (lf 3375481)) (node (lf 15906250925) (lf 46734814781461) (lf 16712007864) (lf 14362001425))))) (node (node (node (node (node (lf 286739) (lf 15436226662) (lf 286739) (lf 286739)) (lf 1433647) (lf 12544200348022960848916) (lf 208915598770236)) (node (node (lf 1946361877) (lf 136353669906516) (lf 1946361877) (lf 1946361877)) (lf 172627352576042) (lf 14832803997) (lf 3522841)) (node (lf 6241394717) (lf 13758963909) (lf 136905372803303) (lf 3178833)) (node (lf 56628540203047) (lf 7315628109) (lf 7449960551) (lf 3506553))) (node (node (node (lf 92369178460297) (lf 126454038577176) (lf 92369178460297) (lf 92369178460297)) (lf 16040583343) (lf 122060220809414) (lf 141304224751857)) (node (node (lf 84023517438318590189256710) (lf 138553901154406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548349) (lf 14967070927) (lf 3424553)) (node (lf 2214846491) (lf 118211393167559) (lf 61030211084331) (lf 3490139)) (node (lf 1333091880732491784) (lf 7449747535) (lf 1080995317913796782) (lf 3506559))) (node (node (node (lf 1417373) (lf 102266795671606) (lf 1417373) (lf 1417373)) (lf 12483739827) (lf 122610379350219) (lf 3449251)) (node (lf 1261025489527685128) (lf 139100906021037) (lf 140752254009504) (lf 3522869)) (node (lf 14966841503) (lf 128107132035271) (lf 7584194667) (lf 3424615)) (node (lf 58827831861283) (lf 1712209) (lf 141303419347177) (lf 16643981317))) (node (node (node (lf 663569) (lf 131953878499386) (lf 663569) (lf 663569)) (lf 101717107859607) (lf 68725718556701) (lf 3211535)) (node (lf 50031738740763) (lf 21475229728) (lf 195720318304292) (lf 3473729)) (node (lf 1351717) (lf 15772262603) (lf 139104127639757) (lf 3408241)) (node (lf 4094042157) (lf 5839151123) (lf 2039929) (lf 10200743953)))) (node (node (node (node (lf 303109) (lf 16107315312) (lf 303109) (lf 303109)) (lf 3154468903) (lf 120960574963860) (lf 141304224653501)) (node (node (lf 83418980732527781374738436) (lf 128657222615126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105016045559963) (lf 139103053717661) (lf 3277083)) (node (lf 10805813403) (lf 116561924391109) (lf 136904835915945) (lf 3391829)) (node (lf 100617059377319) (lf 15906480331) (lf 7449960495) (lf 3375485))) (node (node (node (lf 368657) (lf 138548666662936) (lf 368657) (lf 368657)) (lf 7583703087) (lf 999917328870719638) (lf 141304157634800)) (node (node (lf 118209782161559) (lf 136355548954736) (lf 118209782161559) (lf 118209782161559)) (lf 8389107771) (lf 122610245099679) (lf 3195179)) (node (lf 6375596059) (lf 15503843527) (lf 61030076604459) (lf 3277151)) (node (lf 128105521160359) (lf 7449731143) (lf 1974385) (lf 1187845))) (node (node (node (lf 253969) (lf 119858981978166) (lf 253969) (lf 253969)) (lf 20670021652) (lf 999920078253867210) (lf 3383707)) (node (lf 101715631349911) (lf 138551150198940) (lf 811043) (lf 3473719)) (node (lf 2214830105) (lf 1044949476249747652) (lf 7315742765) (lf 3359083)) (node (lf 129204361732267) (lf 12396716465226540220432) (lf 9445818464107210014928) (lf 11274616839))) (node (node (node (lf 1712273) (lf 117661166649416) (lf 1712273) (lf 1712273)) (lf 828762948696850582) (lf 12839492372788570325020) (lf 3326223)) (node (lf 102815008792731) (lf 1859781) (lf 1892455) (lf 3162439)) (node (lf 3020234789) (lf 129207314800843) (lf 1135039063399416012) (lf 3359091)) (node (lf 7315365933) (lf 1745107) (lf 3080313) (lf 12214255633)))) (node (node (node (node (lf 319495) (lf 16912621692) (lf 319495) (lf 319495)) (lf 11879702695) (lf 1761367) (lf 1153060608667254972)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 105015911276699) (lf 6376087639) (lf 3277089)) (node (lf 10805813397) (lf 56630687899719) (lf 132506789159081) (lf 3539285)) (node (lf 100067236446375) (lf 14832738501) (lf 132507192090855) (lf 3473789))) (node (node (node (lf 630789) (lf 116559507521576) (lf 630789) (lf 630789)) (lf 91882494582086001678942224) (lf 51133398278171) (lf 3219847)) (node (lf 117659959230615) (lf 68723570860077) (lf 17248805025) (lf 3178801)) (node (lf 10805829783) (lf 1646665) (lf 131407546245291) (lf 3375461)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 13577312605488510795824) (lf 12482723845))) (node (node (node (lf 9961593105864873607174) (lf 136351656640566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 999919527894007962) (lf 3293449)) (node (lf 720660063086346376) (lf 105015844192430) (lf 15772475619) (lf 3391803)) (node (lf 10805829785) (lf 1044949476249731208) (lf 68727060930637) (lf 3178861)) (node (lf 128654538801323) (lf 16174948557) (lf 9445818464106941382832) (lf 14227767303))) (node (node (node (lf 1812127763) (lf 131954818023496) (lf 1812127763) (lf 1812127763)) (lf 136901614297257) (lf 14832853149) (lf 3211543)) (node (lf 119857371906203) (lf 1859787) (lf 1612345298024710182) (lf 3408201)) (node (lf 1409189) (lf 5167996997) (lf 1135039063399170220) (lf 3506547)) (node (lf 15906218155) (lf 1744981) (lf 17181909224) (lf 13422960712)))) (node (node (node (node (lf 79790579942186610048679940) (lf 109961363914776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226795) (lf 1540282755446358038) (lf 3129438)) (node (node (lf 47830836387863) (lf 138553095848026) (lf 47830836387863) (lf 47830836387863)) (lf 855787295844221082) (lf 6376054863) (lf 3260711)) (node (lf 14832345237) (lf 12027736550504854511622) (lf 1080992019110232232) (lf 3473751)) (node (lf 26940786663461) (lf 1695823) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 128654135607336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 797232803100295312) (lf 12765570287955625001034) (lf 3285391)) (node (lf 18143619768329) (lf 8389107757) (lf 122060556337312) (lf 3391797)) (node (lf 12819095707) (lf 1477220814650114056) (lf 1071986469458493610) (lf 3506533)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 141303419363565) (lf 14630469637))) (node (node (node (lf 113261375897744) (lf 117660227125306) (lf 113261375897744) (lf 113261375897744)) (lf 170427993604118) (lf 51133398294557) (lf 3260685)) (node (lf 828750302635262088) (lf 4094042145) (lf 7315677221) (lf 3350935)) (node (lf 2885984291) (lf 1486237360290627659) (lf 110016824881924623630434348) (lf 3285391)) (node (lf 3020251173) (lf 5839167571) (lf 1859795) (lf 15704342535))) (node (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (lf 136351858475160) (lf 139103053766861) (lf 3408153)) (node (lf 4093878299) (lf 5167980613) (lf 1071984270166999206) (lf 3539273)) (node (lf 30239724216359) (lf 6241787981) (lf 62129856929839) (lf 3408249)) (node (lf 12684992677) (lf 51132995510293) (lf 140754200363192) (lf 14362484822))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15704342545) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 3288719403) (lf 1531274456545656852) (lf 208915598639164)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 172627352576026) (lf 16980353229) (lf 3162395)) (node (lf 4093878293) (lf 14295834821) (lf 132506789404873) (lf 3211601)) (node (lf 88858040197222780681601030) (lf 100344827939109294114947140) (lf 61030076833871) (lf 3539321))) (node (node (node (lf 109961364504713) (lf 128653061865496) (lf 109961364504713) (lf 109961364504713)) (lf 8781505959783715651750) (lf 122060220809366) (lf 17249050873)) (node (node (lf 84023517546408279781031942) (lf 131957099724906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 499771) (lf 14967070879) (lf 3457321)) (node (lf 2214846487) (lf 127007486189767) (lf 59930565173323) (lf 3195229)) (node (lf 101716168335525) (lf 5302214727) (lf 1080995317913600174) (lf 3539327))) (node (node (node (lf 1679517) (lf 109963377180726) (lf 1679517) (lf 1679517)) (lf 4093943829) (lf 122610379350171) (lf 3482023)) (node (lf 1261025489527668744) (lf 139100906021021) (lf 1859683) (lf 3359031)) (node (lf 8191210140627843104918) (lf 114912455614601) (lf 68727060930667) (lf 3457383)) (node (lf 10994520702001000833058) (lf 62127843434569) (lf 132507057856721) (lf 16912449541))) (node (node (node (lf 1187977) (lf 136351925076026) (lf 1187977) (lf 1187977)) (lf 105015642742935) (lf 12839352759550854397980) (lf 3244303)) (node (lf 50031738707987) (lf 175925887369248) (lf 195719646969892) (lf 3522881)) (node (lf 2751766563) (lf 129207314784459) (lf 139104127639725) (lf 3441009)) (node (lf 7315267629) (lf 6107586579) (lf 3080313) (lf 10201735192)))) (node (node (node (node (lf 565253) (lf 16643981329) (lf 565253) (lf 565253)) (lf 7449468971) (lf 117112082825364) (lf 140754468831452)) (node (node (lf 117108525703317) (lf 131955757547606) (lf 117108525703317) (lf 117108525703317)) (lf 103916399648939) (lf 9298154428528259072156) (lf 3408159)) (node (lf 10537361557) (lf 1630279) (lf 128108608430249) (lf 3424597)) (node (lf 127005338443943) (lf 14027432133) (lf 7449927759) (lf 3391869))) (node (node (node (lf 630801) (lf 100066832859176) (lf 630801) (lf 630801)) (lf 3288703017) (lf 1794139) (lf 3162371)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 4094124077) (lf 14967087313) (lf 3244331)) (node (lf 6375596055) (lf 15503909063) (lf 13355938164705535475786) (lf 3318163)) (node (lf 128104447402121) (lf 7449862223) (lf 62129856946225) (lf 10200743941))) (node (node (node (lf 385041) (lf 126456051843126) (lf 385041) (lf 385041)) (lf 20669825044) (lf 999920078253867162) (lf 3178761)) (node (lf 101715094462601) (lf 138551150084252) (lf 7181492323) (lf 3506487)) (node (lf 10625473221738958618640) (lf 936859236700815496) (lf 8389533805) (lf 3391851)) (node (lf 129205167038635) (lf 14027448521) (lf 9445818464107210014896) (lf 12214255623))) (node (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (lf 855785096552431766) (lf 14832853205) (lf 3490067)) (node (lf 120409073885339) (lf 1663175) (lf 61029808365607) (lf 3211591)) (node (lf 335909) (lf 15772377291) (lf 1135039063399415980) (lf 3391859)) (node (lf 11879686315) (lf 14698602707) (lf 3080313) (lf 12215001142)))) (node (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 12819243183) (lf 52232641470535) (lf 139104060407996)) (node (node (lf 30238247673875) (lf 128657491050586) (lf 30238247673875) (lf 30238247673875)) (lf 105015911211163) (lf 52232909938719) (lf 3162407)) (node (lf 12684894365) (lf 56630687948871) (lf 136904835670185) (lf 3359063)) (node (lf 126455515512999) (lf 15906480325) (lf 132507192090831) (lf 3506557))) (node (node (node (lf 368669) (lf 117659019165736) (lf 368669) (lf 368669)) (lf 132503030849709) (lf 52232909905995) (lf 3227907)) (node (lf 117659959279767) (lf 499757) (lf 17248788641) (lf 3244337)) (node (lf 12819112095) (lf 40136939708425) (lf 130307900137643) (lf 3391845)) (node (lf 8560081976655523119240) (lf 13893198023) (lf 1657386792661942320) (lf 13422362629))) (node (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 20804198438) (lf 1810525) (lf 3178765)) (node (lf 828750302635278484) (lf 105015844192414) (lf 1892579) (lf 3440955)) (node (lf 10805813401) (lf 1663051) (lf 68727060930605) (lf 3244397)) (node (lf 128655344124075) (lf 16174948553) (lf 9445818463007429755056) (lf 14362001415))) (node (node (node (lf 5570224147) (lf 136352864600136) (lf 5570224147) (lf 5570224147)) (lf 136901614297241) (lf 121510733455565) (lf 3227927)) (node (lf 1286173) (lf 1017928978064261316) (lf 1612349146650951718) (lf 3424585)) (node (lf 1368103) (lf 6241755211) (lf 1957999) (lf 3539315)) (node (lf 11879686309) (lf 51132995625029) (lf 140754200363192) (lf 14227767313)))) (node (node (node (node (lf 79791760533807327459983364) (lf 116558433779736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 1540278906820018198) (lf 25636487262)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 855787295844155546) (lf 6376054815) (lf 3309863)) (node (lf 14832607389) (lf 13893181639) (lf 1117020816129196200) (lf 3490135)) (node (lf 1333091880732508196) (lf 5436465227) (lf 131407411994831) (lf 3408255))) (node (node (node (lf 1286289) (lf 131952670539816) (lf 1286289) (lf 1286289)) (lf 1080961229026328720) (lf 12765570287955625000986) (lf 3293443)) (node (lf 18143619751945) (lf 8389107741) (lf 140752388325536) (lf 3424565)) (node (lf 14966579355) (lf 1477224663142154248) (lf 1062978719843958954) (lf 3539301)) (node (lf 1400875) (lf 16040714439) (lf 132507192107217) (lf 15435874309))) (node (node (node (lf 139273) (lf 119859250413626) (lf 139273) (lf 139273)) (lf 170427993604118) (lf 68725718605901) (lf 3293453)) (node (lf 1269787) (lf 21475328048) (lf 6644342821) (lf 3375425)) (node (lf 2886000675) (lf 1486246156383649867) (lf 139104396091627) (lf 3309935)) (node (lf 4094009387) (lf 6107603027) (lf 1859763) (lf 16107044871))) (node (node (node (lf 1677893651) (lf 126458065109076) (lf 1677893651) (lf 1677893651)) (lf 136351858360472) (lf 139103053766813) (lf 3424537)) (node (lf 6241361947) (lf 5704851525) (lf 1044962122311188646) (lf 3195211)) (node (lf 56628003282983) (lf 7315529805) (lf 7584211047) (lf 3424633)) (node (lf 15906218149) (lf 1531274456545771588) (lf 2072701) (lf 14630469649))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10a2459c19109fd 0xbac29c48b5815a 0x1e743bd48b785da 0x22e62ed85e90eda) (w 0x180c45dc6450f25 0x22fe3328054917b 0x154319878b0cc9 0x60c0c288c1800e)) (q (w 0x23161b482f69187 0x1812463c3290849 0x232e2a788c98576 0x12a459c5df1165) (w 0x179a2b2c5670aca 0x233e32688cd8ef6 0x1e7436348d18e2e 0x195a46ac77b11a7))) (q (q (w 0x235e01e862f0f12 0xdbc29f48d9800e 0x18bc00348db89b2 0x237631880830c5f) (w 0x196601e86350cb1 0xe3402548df8cca 0x238629d85410402 0x12a471c2c70ac9)) (q (w 0x5c446b48e588fa 0x193438548d7800e 0x23a626a85e291cf 0x23ae32186bd0499) (w 0x107420088e70e2d 0x60412b48ed8112 0x23c604f825891df 0x138c479c6470e75)))) (q (q (q (w 0x23de03e824e91eb 0x1b3447cc76b0e8d 0x28c05088c291f7 0x23fe3c8877c91fb) (w 0xa4422749018e6e 0xe3430749038bc2 0x241e112805c920b 0x1e343a6c79d0e99)) (q (w 0x1524464852f1213 0x1524297490b8996 0xefc483490d8996 0xb8405d8258920f) (w 0x1aec36f86cb049a 0x1e6c3d0864d0c8a 0x24461f48426921f 0x18ce31a8633000d))) (q (q (w 0x176a482c38b1209 0x1324272491387be 0x245e17f84e6922b 0x1aec48cc79d0e81) (w 0x246e0c0824f09ea 0x1ac248ec2b30495 0x2486346891f8eba 0xc00080e9038e)) (q (w 0x13c2491c0330062 0x62c18b84cf0b0e 0xc00087a9014e 0x13fc2ee84288b0f) (w 0xd02492c3290a16 0x1edc493c33d0742 0x1efc2f687c5124a 0x161c04f81810f76))))) (q (q (q (q (w 0x190c3a086f50efa 0x92435d86bd0c9a 0x3c006800b0012 0x14022c3c177012a) (w 0x186c3e185770a0e 0x1dec326879b0466 0xca449287c50be2 0x24ae31585f49253)) (q (w 0x8cc3e1892d8a0a 0x191c37c8926925f 0x24bc3e285f10f06 0x1eec3df89290f6e) (w 0x3c004809f0302 0x1f12494c177012a 0x161c0e449318be2 0x19d434c86b100aa))) (q (q (w 0x1a3431a863d0cca 0x1eac00187a90d12 0x1ee22c3c20d0066 0x2449346b187be) (w 0x24bc3df4927801e 0x23fe47f86bc925f 0xfa421449338bda 0x24de1ef8402926b)) (q (w 0x1edc19489350f72 0x191c38686f9067a 0xc743be87830c86 0x199c31c86f10be2) (w 0x24bc3e2892900aa 0x27c0c087bb0f7e 0x3c00580090f52 0x161c07580950f56)))) (q (q (q (w 0x410689230506 0x186a494c0310256 0x24ee32689398f36 0x24fe2f8893d8ef6) (w 0x139a4a0c4570879 0x1eda4a1c00f001a 0x1cec4a14945924e 0x133c12486c10c8e)) (q (w 0x1ab434e81c90316 0x19d433c86350c7a 0x43d48415014e 0xcc006800b0006) (w 0x1e6c30e4943841a 0x25263bd89478c9a 0x131c2ed494b8be2 0x142c20d830f09fe))) (q (q (w 0x1c5c3b686f5128a 0x1aec35e864d0c86 0x124c4a587c50492 0x1a6c31c866700aa) (w 0xc3d487bf0316 0x5dc3d5800d0016 0x9224a2c3e3041a 0x2536006800b0d76)) (q (w 0xf8c24983170835 0x72426785da8927 0x15433286350d5a 0x193438b876d0926) (w 0x1eec1f18945129a 0x161c07589291286 0x1eac00180010f52 0x248c14180330062)))))) (q (q (q (q (q (w 0x24c2019c12b041a 0x1de43784587924a 0x15418e86671253 0x161c3db8927067a) (w 0x191c32487830df6 0x1ea40d286a70d52 0x1eac007800d0012 0x922498c7bb0f7e)) (q (w 0x69435186430d7a 0x926006800b0012 0x1c6c4a1c7810f41 0x248c1418248928b) (w 0xce019812b041a 0x1cdc20185d909cd 0x24d432187b90e1a 0x2c2c383290efa))) (q (q (w 0x17c2124c00f001a 0x1be4141c6470f06 0x192437d4587924e 0x1e144a7c33d1247) (w 0x18e437885f1063a 0x243d480550cce 0x1edc2c387ab001e 0x6043df87bb0492)) (q (w 0x254095817702fa 0x1b4c16e82848b0f 0x254639b84e68de3 0x24c42c3892f0f89) (w 0x4ac04a818102fa 0xa0c353458782ee 0x253432686f08507 0x2c12746f185ba)))) (q (q (q (w 0x1bc40d2492f801a 0x24bc35e86430d46 0x19d431a868901d2 0x43d48587014e) (w 0x4ac018800d0012 0xb4402e45878066 0x90c13887ad05a6 0x1eb437887b48f5b)) (q (w 0x1934369439d873a 0x3a2498c2850f5b 0x199431a86890de2 0x43d4839d00aa) (w 0x1ecc10480310f56 0x1af4497439d82ee 0x69435186f18c86 0x242c3809f073a))) (q (q (w 0xcc0958095001a 0xe763bc869a8067 0x1ea402a818b0cce 0x139a2c3c7ab0006) (w 0x190c39b894d8992 0x3c00685ed0efa 0x255618984f092a7 0x17b24a9c9530f7d)) (q (w 0x256627389579202 0x24d24adc00f001a 0x100c19e87b9061e 0x190c323870d0df2) (w 0x17b42ec877d0f06 0x2412487b712b6 0x1e6a124c00f0016 0x25763bd895b8f3a))))) (q (q (q (q (w 0x254a4afc57f127d 0x9263dd81770492 0xaec2bf890f0c35 0x189c31587c70f86) (w 0x23cc36049538bea 0x132412784e712c3 0xc3c26384fe92c7 0x1bd439d833d09ce)) (q (w 0x1af436086430c8e 0x340058009049e 0x1efc49287b7001e 0x1e44386492592a6) (w 0x259639986c292a7 0x1dac38849678e26 0x25ae20189698e76 0xf6c4b6c30f0851))) (q (q (w 0x1db437a85db067a 0x1cd439b864d0c86 0x3c006800909ce 0x25c631385f892df) (w 0x1c4a4a8c64312a1 0x13244b749738c92 0x145c28687b70f7e 0x25412487c5124a)) (q (w 0x1eec01987b102ee 0x1e4435e824e8493 0x25be2f6877d124b 0x193436982a70509) (w 0x61c106892f0d76 0x18f4344869d01d2 0x29c33a86790c6a 0xc00087a90492)))) (q (q (q (w 0x926019812b0062 0x17aa31ec95d0bd5 0x25d6321869d8efa 0x192c36249778e1a) (w 0x34005896e8d8b 0x19942c8805492df 0x25ee237844e92f3 0x187424884950f7a)) (q (w 0x3ac249805492fb 0x18d431c86890cce 0x8340c386990d36 0x19343698717050a) (w 0x43d482530d76 0x1eac006800b0006 0xcf43db40018062 0x1434459830f0646))) (q (q (w 0x1efa001c00f0012 0x190c37a80030002 0x1ed415382530d7a 0x1f1413a826d0486) (w 0x5dc006800b12de 0x92a000c7b30f62 0xfac4bd40039266 0x92404f80008927)) (q (w 0x609580950066 0x1b1a019c57709f9 0x124430e4249919e 0x12b6256842c8c6b) (w 0x109a141c2830341 0x190c3a146398922 0x1b4e46986ba8d37 0x34005824f04ae))))))) (q (q (q (q (q (q (w 0x3400481a08f53 0x25464a886a2919f 0x25324bdc4ab084d 0x3436086470e76) (w 0x34005824f001e 0x3c005893692ff 0x9b419788b29303 0x25fc3df81910a1a)) (q (w 0x1a8c0d0497f84ea 0x2412786bd0c86 0x25fc3d8800d0016 0x404a87a90f66) (w 0x1ea63dd896f0f8a 0x1df44bfc7910f1d 0x26162f886071307 0x261e326879b0c31))) (q (q (w 0x1e743b649898d76 0x1a9a4c5c5db0d76 0xab4303498d8c8e 0x1ee41f5897c931f) (w 0x106424a84030f7a 0x190c3cd870d0c3a 0x17ac3bd877d0c9a 0x1ea406f800f0016)) (q (w 0x190c35188ce92fb 0xf7420148cf8d7a 0x264e13a85f89323 0x189c467c8cf0f62) (w 0x2656006800b049e 0x186c16f85af0c09 0x19143cd86e10f26 0x26424cbc64d0c86)))) (q (q (q (w 0x1afa4ccc00f0016 0x94c35d86bd132e 0x1f0c006800b0576 0x94a4cdc62b132f) (w 0x1f1c4cd88cf0576 0x2c4be87c5132a 0x27c3d98001001a 0x160430c40018f52)) (q (w 0x106c1d686188f53 0x25f64a386ba919f 0x1f0a4cac54f1229 0x6943df82330a0a) (w 0x266e00680090302 0x1a22378c6f10cf9 0x3ac33286898f16 0xebc30d466580aa))) (q (q (w 0x1bc4063499d8c3a 0x6000800b0012 0x1bc6322877f0bd1 0x1dfa343c7890d0d) (w 0x1e7436f477f8c8a 0xca4215499f8d8e 0x191436582569343 0x14442fa49a38f42)) (q (w 0x269e2bf861a934b 0x142c4d187c30f7e 0x186a4d4c5f50a22 0x253c3d249ab9286) (w 0x26b630e87b7129f 0x12a341c7330d05 0x1e4439b49af8ad6 0x109a4d8c6f50e6f))))) (q (q (q (q (w 0xf6c3de89b38946 0x18624dac4031302 0x1e4435e49b78c7a 0x26ee1d286189373) (w 0x13c24dec9b90dc1 0x14142fa49bf861e 0x270e37082e09383 0x1724e2c8e70f35)) (q (w 0xca427d42218442 0x272639b86a2938f 0x8cc26489510349 0x142c3d887c30f7e) (w 0x17e42fa82750a22 0x2546007800d0012 0x13ca4e5c19109f9 0x13d24e6c4c90afe))) (q (q (w 0x132427849cf8992 0x1c3a4e9c57f13a3 0x22ec35f49d59176 0x15a62b489ae93af) (w 0x26be007800d1299 0x181a4ecc43f0f79 0x256c39a49db93ae 0x1a963c086a493bb)) (q (w 0x1aaa4efc58f0c31 0x1d044e746ab8c96 0x13a23a0c8cd0c9a 0x1f1c3e184c90a9e) (w 0x193439a86270c56 0xca43df861d0f36 0x13a6248800f001a 0x3c004894f0c39)))) (q (q (q (w 0x124418784e90f6e 0x2541f489110852 0x2c4da44e98f76 0xfc4213494f801e) (w 0x19343cd861d0922 0x13a43dc894f0e16 0x180a274c7bb012a 0x124421549b58a9e)) (q (w 0x6044d449e1861e 0x25443df87b10f66 0x26a62fa850b0a2e 0xc3c0078009135a) (w 0xfa448884290922 0xf6c22b89d8935b 0x10a426284910946 0x52418783c50856))) (q (q (w 0x1bd4063833d0682 0x193432187210cfa 0x2c004870b0e1a 0x26a43db894f001e) (w 0x1eec27489ad0f72 0x1efa000c0950002 0xfbc4d944e9935e 0x253e2ef853a8cfb)) (q (w 0x189c31589970f8d 0x8ac18a8586932f 0x249c19e81a1034a 0x254413a87b70f62) (w 0x1ecc007800d0bf2 0x1a0432386f90d4e 0x161e004800b018e 0x191c3df873b135d)))))) (q (q (q (q (q (w 0x94c3e186c10a0a 0x3400582dd0466 0x120c20387b88d03 0xf143e384c508ae) (w 0x1bec12983410576 0x190c32486bd0e1a 0x1a040d286a30d52 0x254413a87b70f62)) (q (w 0x2c00485f90bea 0x161c0a4800f001a 0x27c04e89970f66 0xacc14340018002) (w 0x154320866c8b0f 0x26ea336c7310c83 0x25bc3e246818746 0x153c30240018002))) (q (q (w 0x13c2354c2ad0d4f 0x1cc626786fb862a 0x1cec30d86470f45 0x254648c8734924f) (w 0x6824d4c2330349 0x1e7438b499b9336 0x1c6e3c0871a935b 0xb7a4d9c9450835)) (q (w 0x1e7439a49bb8466 0x278e3c886a293b3 0x266a4cbc9970f89 0x1a8c2fa800d0012) (w 0x1ec412786bd0c86 0x2c13b82790f66 0x17e400087af001a 0x1e324cbc7c5132e)))) (q (q (q (w 0x2796301899b92b6 0x261e39a857f130d 0x139a4f3c4d509f5 0x27a638886470e76) (w 0x13f24f5c57f0df5 0x1f024f6c4c702ee 0x12d406d49ef8a92 0x27c60bb8502896b)) (q (w 0x1be24f9c577136d 0x25dc20146f98ed6 0x1ee44bb899893eb 0x175c10c85cc93ef) (w 0x27ee11c85d493f3 0x245a35ec9e30d79 0xc9c27d49e38bb2 0x239623f88e493fb))) (q (q (w 0x13ec27f859d0329 0x6440dd49ff865e 0x184424685689403 0xfac2274a038c26) (w 0xb3402282ca940b 0xb364b084e48597 0x38c073835911b1 0x7040e2843f087a)) (q (w 0x19ac397875e940f 0xffa3afc0550b26 0x282617f84e312d2 0x1ce24bac9750f1d) (w 0x28362718a0b917a 0x181a507c0890499 0x25cc2004a118576 0x1e123cbc7971427))))) (q (q (q (q (w 0x15243014a139426 0x285e18a841a942b 0x2322317c6310c5d 0x1df4318c6430f1e) (w 0x25ac2714a198bda 0x287617f84e29437 0x287e1ee80890801 0x9c232bc6570079)) (q (w 0xa9c1254a218322 0x289615382e09447 0x13ca4c8c0891321 0x161430d4a278b0a) (w 0x28ae326879b1453 0x28be2f38a2d8ef6 0x107a518c0a304b1 0x78c16f4a33813e))) (q (q (w 0x15251ac1e903c7 0xae417048df91be 0x53404280c0946f 0x28ee2a284e29473) (w 0x26ac3654a3d8996 0x1812520c257147f 0xc042714a438a92 0x962522c4cb0a96)) (q (w 0xf8446c48d591aa 0x29260c084f4948f 0x183a525c5430c2d 0x293e2a18a4d8c52) (w 0x1ce2528c2fd09c5 0x239c3b648bb9176 0x239e1ef89130806 0x174a529c8bb1485)))) (q (q (q (w 0x16142784a558c56 0x296639a84e494af 0xb84325c64b0dcd 0xbfc4b546e78f4e) (w 0x255c2724a5b943a 0x139252fc4cb14bb 0x11cc3094a618996 0x29961ee88b894c7)) (q (w 0x245a533c3dd0801 0x15ec30c4a6992ae 0x29b64d686ba94d7 0x92a537c3dd07fd) (w 0x12443114a71854a 0x29d617f83fe94e7 0x93253bc2330b65 0x234420e4a6d94da))) (q (q (w 0x29e604f841c91a3 0x1fd253dc9ad0ef5 0xf744684a7d85fe 0x192438f841c94ff) (w 0xf743f782590d9e 0x2a0604a87f90ffa 0x2a0413b809301b9 0x2a060348067007e)) (q (w 0xf7454088ed0fcd 0x115c24880950ffa 0x234440848ed8ff2 0x1ff41ee849111da) (w 0x93a468c0950ff2 0xc3c1a748ed82de 0x8cc0d14a8185f2 0xbe40b7894c9507)))))))) (q (q (q (q (q (q (q (w 0x19c18a87f5069e 0x26a2542c30f00da 0x1fd4406801b02de 0x2a14402850b0a0a) (w 0x2a1e0b78252950b 0x1fac2fa8a850835 0x1cec53c87ef04ea 0x190c32387170d46)) (q (w 0x1c2c38687110c9a 0x191e1ee808914ce 0x1b0c324871314cd 0x1fe43fe816f049e) (w 0x35413c807d0fd6 0x19c25886470fce 0x1fe4248845700d2 0x12c42fc88d10ffa))) (q (q (w 0xbe41a78a7c8c8f 0x1c3420d83ff061e 0x1df432686430e2e 0x191c40885eb0ef6) (w 0x124422b806d00ce 0x191e3fc87fd07ba 0x192638c87910edd 0x1c36326876d0bb5)) (q (w 0x1c5e38f87330d9d 0x14e239dc2a7050d 0x2014404876d89aa 0x29f62bf857b11a3) (w 0x17b2542c4911295 0x25cc1ff4a139426 0x1e9617f861d0f4a 0x5bc1258961122d)))) (q (q (q (w 0x142c3d287f49513 0x1d123d2c3df0bea 0x2a363d08a8b8f02 0x1e84365c7810d95) (w 0x268e4d1861c951f 0x1d142028a8109e1 0x1e8432686450e16 0x1f9c04486190f36)) (q (w 0x15fc036806704ee 0x1a6e34d876e9503 0x1fbc0c085db09e6 0x16b42bf851d1502) (w 0x1fbe0cd88050992 0x245c540c70d0e69 0x203428887f51523 0x2014264816f0fde))) (q (q (w 0x101c4e2861c8fdf 0x1f9c3fa808905fe 0x1fbc3f582790a2e 0x20442fc85f50f4a) (w 0x128c40083df150a 0x1fe424884570962 0x22412746478c8e 0xca428583528f4b)) (q (w 0x1fae2a184e28fcf 0x19143f7c7a10c31 0x276436347f58e8a 0x1fe60b789148d8f) (w 0x24d24e2c2f9081d 0x1f44e24935815a 0xa942a18610938b 0x25b604a896c93b3))))) (q (q (q (q (w 0x191a549c16f0495 0x251c3c646478906 0x2a5e15d8607152b 0x191c40a849108ae) (w 0x2a6625885f88c8f 0x181a54dc9751369 0x1e344da4a9d9336 0x1d8a326c79b0c9a)) (q (w 0x16c454fc79b0f3a 0x1e64362824a9543 0x17d2552c16f1547 0x1e3c5084aa78a26) (w 0x153c30446438c86 0x191435f8a929553 0x276e4ed824a8c8b 0xdbc46d829908a9))) (q (q (w 0x25d45084aab8bc2 0x24264848530955b 0x962557c3e9118d 0x1d1c2784ab1951e) (w 0x1d1e20d871d0ed6 0x1e8430e4ab3862a 0x199e3338054956b 0x23f612c88fd04ad)) (q (w 0x1c2a55bc4951295 0x1c5c12c4ab991a6 0x186255dc09f14f2 0x15fc18a8abd9366) (w 0x2b062a28a60957f 0xffa561c31513a1 0x2594126497792ee 0xfa421247138e26)))) (q (q (q (w 0x2b1631384c292cb 0x10923b4c76b0ed1 0x15dc30d4ac7865e 0x2ab622b8aac9593) (w 0xcbc4024acb902a 0x1e4c3c0874513a6 0x10942a7830f0c06 0x2b2c408862b101a)) (q (w 0x1a4261881508ae 0x2b361f4864700da 0xd5c2bb857f11a1 0x1e6c21e861914d6) (w 0x180c3c6879d0e42 0x20342ba854f092a 0x205402080430c56 0x2adc408479b87c6))) (q (q (w 0x115c56687fd0f36 0x1b403484c31002 0x15dc53e479b8c8e 0x29f6546861c91a3) (w 0x176c30c89430ee1 0x2b363b486e49287 0x1c72122c2450bc5 0x120c3cd4acf91f2)) (q (w 0x20141798ac68f37 0x1ff449f857f11a2 0x182c4068811156e 0x123c2618629158a) (w 0xfc02188010f36 0xfe323806d00d2 0xbfc19c448f88e6 0x1ff617f84068f37)))))) (q (q (q (q (q (w 0x10b2468c5770a75 0x2022568c32f0162 0x15fc2bd880509aa 0x2b4e2a785b0900b) (w 0x1b4256ac36f0a71 0x1b2c12c46d18dd2 0x97256cc79315af 0x123c5654adb8492)) (q (w 0x1bde3c086f69597 0x2b5256ecad91421 0x15ec40288090aea 0x203402080430aee) (w 0x104326861a8083 0x115c261862b101a 0xfc40a806d00d2 0x1063238acb1022))) (q (q (w 0x19fa021c23305c9 0x11cc020464d8f02 0x1e0439c403f807e 0x1e742bd89388083) (w 0x1ce612185e28cff 0x1c3a402c96909c5 0x202617f83ff117a 0x2022387c7810e1d)) (q (w 0x8cc2dc48098a9e 0x24e64f483fe917b 0x19262ed86490835 0x138a4f4c11b0ad1) (w 0x92a4a8c4f112a2 0x23d43b94acb92c2 0x198e3c4866291eb 0xc542ed869b09e1)))) (q (q (q (w 0x27264e481a08d37 0x2b5626484cb113d 0x2b7e22782f308a1 0x2b860b78acb0ff1) (w 0x23d617f88f51225 0x24e2489c3e90819 0xf7c53a493985fe 0x24e61ef893894eb)) (q (w 0x176a4d8c9b10679 0x1324504476f8ede 0x2b8e15688629413 0x2b9602380490591) (w 0x2b9e24384890095 0x2ba6246848b0095 0x186a3a2c9ab0e89 0x127c30e49ab9542))) (q (q (w 0xb5c02b82d495d7 0x444482804a85ab 0x281416bc44d0402 0x2bb61f584790c26) (w 0x2bbe02380450ae1 0x1bb2578c19104d1 0x1242b746ed8f12 0x444470456d8ada)) (q (w 0x1d922b7c2a30536 0x2bce2d9860512fe 0x21f257ac4c909e5 0x161430c4af787c6) (w 0x2bee28b85fc95f3 0x181257ec3d30979 0xa9457fc7910f1e 0x2c0e4cd86049603))))) (q (q (q (q (w 0xd52582c57f10fd 0x15144404b078046 0x2c2e03e824c9613 0x10824a7c94f0535) (w 0x1c5e04f825b0e2e 0x1a9a2a3c5470c09 0x1d9a353c7910f1e 0x176427146f18de2)) (q (w 0x12541f1841a8f1f 0xf4397865e961b 0x2c3e084824c8cbf 0x95a588c4d50a05) (w 0x7d40ea4b138422 0x198e3318054962b 0x12a58bc1cf0535 0x1df258cc5610ac6))) (q (q (w 0x1e443a74aff95fe 0x1afe3c086be8e9f 0x8c06e4b1b8496 0x2bfe57f85ea963b) (w 0x10923a9c76b0ea5 0xdb41e1476b87de 0x2c861218af0963f 0x8fa591c1ef047d)) (q (w 0x1a40ac423f80d6 0x906035824082b3 0xf6211ec06b0479 0x1ac59143d980da) (w 0x7c60f8817480d7 0xf32010c0090041 0x2400e43cd80ca 0x7e004801e803b)))) (q (q (q (w 0xc0a1e5c0650795 0x5c18d4303801e 0xc7600b831c8637 0x62a18cc0170631) (w 0x540c3418b802a 0x62600a8188830f 0x232053c013014d 0x1840a7408d8016)) (q (w 0x8d60318234829f 0x2bea052c0130149 0x15e43984afb84f2 0x230e00a88c28e63) (w 0x23d24a8c4c912a1 0x18dc0034b238996 0x18ee31d80068c6f 0xf2003c63f000d))) (q (q (w 0x196c01e463f8cba 0xf6330803c8cb7 0x15232ec66900a9 0x19bc03d40558cd6) (w 0x4c6347813080f7 0x176a1c3c703070d 0x1dc42ed46618ee6 0x19ae3ba85da8cd3)) (q (w 0x1c7a2edc7770bb5 0x1ccc392466f8e66 0x1ee399807a8d1f 0x1b6a342c6e90d09) (w 0x1e7439046db8dd2 0x1b563c886d48dd3 0xe1a381c7910e45 0x1e443b743878f22))))))) (q (q (q (q (q (q (w 0x19a63c086688e3f 0x1a5a339c7890ce5 0x1e2c35646978f12 0x1bfe3c586fe8d5b) (w 0x194a390c78b0e4d 0x1de433b46538ef2 0x18de3bc86368cef 0x18fa31dc75d0c75)) (q (w 0x1d7432e463f8eba 0x195639786548cbb 0x1a380c72f0e01 0x1cbc02a40078e5e) (w 0xf636e803c80ab 0x72010c0110041 0x4400f401d8022 0x8602f8020803f))) (q (q (w 0x7a00ec05f0039 0x84c035401f80be 0x84e1f88ad080d7 0x245236ec4d713fd) (w 0x7d42a0472382da 0xdbc17b47258a72 0x1cbe28585fa8e4f 0x15d2399c16f1239)) (q (w 0x3ca2bac5390e4a 0x275c302475d808e 0xacc2a787330edf 0xbac18485748ee3) (w 0x103c08e84088ee7 0x208c04f884c8eeb 0xa603380288eef 0xd3a033c4d709f5)))) (q (q (q (w 0x50c0594779860e 0xfb426c85e28f03 0x17042e285388f13 0x153c2a488a68b83) (w 0x1e4626584e28f17 0x2b543cec54909c5 0x2b4609f80f293ff 0x289a2bcc5790a5d)) (q (w 0x141c27d4a27899e 0x150439281d2964b 0x14e2593c05b0772 0x6c0d24b299632) (w 0x2cb62a488509657 0x2a4a0e6c1cd0a79 0x25f64be8b2f854e 0x2cc638f84c91115))) (q (q (w 0x21fa599c4c90e3d 0xc041ff4b358992 0x2ce63628b2e966f 0xe543074b3b8bb6) (w 0x2cf648282f7072e 0x187459fc71f0f3d 0x2d0e3cf861c9683 0x1c8a5a2c6770ccd)) (q (w 0x1aec5974b478a9a 0x2006400805c9693 0x17d25a5c2770bf1 0x39c46c4b4d8a16) (w 0x23431d8670969f 0x19c6265871e811b 0x1e9a5a8c933165d 0x8cc2db4b538c96))))) (q (q (q (q (w 0xf9c07288c096ab 0x2d660c08a2696af 0xabc5adc16b0495 0x2d76056826a855f) (w 0x2d7e42089bb1159 0x9325b0c3c50ba5 0x5ec4604b63854e 0x2b42134b6582fe)) (q (w 0x93a5b4c3e916cf 0x1cdc4dc84e7138a 0x237a5b5c16f138b 0x1d6a5b6c8030fb6) (w 0x18da5b7c55d007a 0x2544884b7187ce 0xf843174b738922 0x2dde3698b2e96eb))) (q (q (w 0xfee2ec83fb09cd 0x186a5bcc6db0f4d 0x116459b4b7b8af6 0xfac23c840c96fb) (w 0x2414568845296ff 0x2bb45bf811b0096 0x184c307820107d6 0x15943084ad188f2)) (q (w 0x183c16b844e95db 0x83c33242d78c26 0x2dfe0b784ea8ccb 0x68a001c16f0005) (w 0x22c1264b818036 0x19a25c2c2b11707 0xf7420e4b8787ba 0x2e2e4de824c9713)))) (q (q (q (w 0x7225c6c4cb1119 0x13aa490c0eb1242 0x20c2014b8f85fe 0x2e4e1ed870c9723) (w 0x9645898b450149 0x2e5606f8286968b 0x2e5e30a844f054a 0x2e661058211033d)) (q (w 0x278e17f89e307fd 0x22a25cdc0df089d 0x18c0d24b9d8996 0xbfc2014b9f80be) (w 0x2b419484289743 0x29663868a589747 0x18e25d2c71314cd 0x18e612c861d012a))) (q (q (w 0x18ca5d3c6c90f3e 0x13343194ba987c2 0x2eb626489169757 0xcf25d7c507138d) (w 0x21c0634bb185fe 0x2ed618088de9767 0x1e4c5dbc6bf0e65 0x12744d989de9773)) (q (w 0x233e24e88ce9367 0x19825ddc50b0bf9 0x20c2004bbd91f2 0x22c1284bbf87c2) (w 0x2f0e29581c89783 0xabc0f089310d75 0x2f164c6819e9263 0x2c00480010185)))))) (q (q (q (q (q (w 0x2f1e29481c88003 0x228a5e4c07d1225 0xf9420e4bcb8b0a 0x18fc3944bcd80de) (w 0x1afc36b4bcf88ce 0xa1c5e9c24d17a3 0x24c45e780ff0212 0xacc4c78605070a)) (q (w 0x2f5e34480ea97ab 0x2f66095807501d5 0x2f6e43f857f1105 0x1c8a5eec55b0c09) (w 0x78414247238ab6 0x23b25efc2b50c0a 0x26e44764be180fa 0x7225f1c77d11db))) (q (q (w 0x2f9e45f8be58d5a 0x2c3a5f4c3850cb1 0x4b43324b0f8562 0x93414382850106) (w 0x2f8e5f185e88ccb 0x6825f5c10f0121 0x4400a81a182de 0x2fbe0c9850297db)) (q (w 0x114a5f8c65d0d29 0xddc2214bf3827e 0x2fcc2264377887e 0x244c5f58a0497e7) (w 0x2fde038828a97eb 0x26ea5fcc4c90cd1 0xf7420d4bfb854e 0x2ffe4bf8ba697fb)))) (q (q (q (w 0x1e7a4ebc9d70499 0x300615986a78d4e 0x83c45f857b17c9 0x267430d8167025a) (w 0xacc353861c9807 0x301635f824c8d4f 0x244c143807d17a5 0x2f1a5e9c4570866)) (q (w 0x2fc40a74bc782c6 0x301e1f4840897e3 0x1042604c07d0821 0xbac2044c0b97d6) (w 0x13440bd84f2981b 0xad42ab860489a3 0x13c42ec841a856b 0x2d7e1538b5e8aaf))) (q (q (w 0x92c1438c030509 0x1afc36a895b055e 0x300e37186e10dbe 0x1e1c37085e916bd) (w 0x2d7e59786c51372 0x303e180855116fd 0x2f0246ec8dd0cad 0xf43844bc18562)) (q (w 0x12fa609c3cb1823 0x1c7a60ac4730946 0x4c20f4c17899e 0x120c3094c19802e) (w 0x1a403684c29837 0x307e2418912983b 0x1a403686470989 0x5bc5cf4647983a))))) (q (q (q (q (w 0x307617f8a3c973f 0x16da610c5830c35 0x2fea611c06500c6 0x27745354c039806) (w 0x20f4613ca3d184b 0x12ac254805c9853 0x30b638283ca9857 0x5a40b8812d17cd)) (q (w 0x1b545118285050e 0xa9c2f4877d1372 0x308430d899d0af6 0x210441f863d0c3a) (w 0x2d7e5af87e90f9a 0x2b024b3c9670805 0x19b42504ac182de 0x2e860448ba08cdb))) (q (q (w 0x2f9e1f5846f0819 0xb22617c2e9081d 0x184c08b8c318402 0x30ce23984bf0c1e) (w 0x22fc295816317c9 0x10e4107822f0e1a 0xa14143861b05be 0x26e43d6895b0dc2)) (q (w 0x126424d8b2f0d76 0x12441408c331132 0xa9c40587df0c4e 0x12fc08a80908a57) (w 0x30d63138483183e 0x244461a80c9097d 0x30d63138483183e 0x2cbc4dc86e117f5)))) (q (q (q (w 0x300a295c52b186f 0x1f8c40988af054e 0x14ae5af897d0a56 0xf62601c3dd1069) (w 0xecc1c785f50692 0x120c20984c5097e 0x6244d14c398c4e 0x2d2c348882f0d2e)) (q (w 0x19a440b814f0992 0x30e441a83dd0112 0x5740a48125045a 0xb8416f807d01f6) (w 0x1afc313824d0496 0xa143d3864b0f42 0x18743cf86d5050e 0x96261dc83f054e))) (q (q (w 0x20bc3398c3d814a 0x205c0a78b4b0d22 0x20dc60f88350112 0x1f407d8071024a) (w 0x189c12682e11876 0x192c3d086cb0d7e 0x1e7c36a82870f4e 0x2fc2339c2a70c3a)) (q (w 0x1b8c3d082e11842 0x30ee11682de8d23 0x1e9c33c864b0cba 0x2d1412c861b014a) (w 0x2d2c41786910d96 0x2e140448083102e 0xa9c3e687e9049a 0x15ec1188be48d23))))))))) (q (q (q (q (q (q (q (q (w 0x186c0b182df117e 0x1c3437082851842 0x1aec4dc87ad12b6 0x30d441a83df0d22) (w 0x126424d8495106e 0xa0461982a71072 0x124431387cd0fd2 0x1a464b9866a82c7)) (q (w 0x58c3394be58806 0x2d7c2958843107e 0x14ae36d879882c7 0x19ce3c686e90879) (w 0x2d7e14285250c35 0x1b6c45f87a71841 0x117c23082870cb2 0xacc4c782b50866))) (q (q (w 0x1e82219c49b0932 0x16e25dbc61d176e 0x1940318c358a9e 0x12545e9888e987f) (w 0x1f0c159898f17aa 0x2ee65dc88831016 0x2d7e36b87a116bd 0x2674096820f117d)) (q (w 0x256c14282870c36 0x196439986bb0f5a 0x181423184651262 0x2302399c2b3131e) (w 0x59c041812d041e 0xa14143861b133a 0x1eb44ad891d049a 0x1ccc3c9878d0d7e)))) (q (q (q (w 0x1f0c3ef8bb90566 0x30a0b3cbb71016 0x3fc5e747338112 0x10cc14385551263) (w 0x1b544c78605056a 0x1e3215ac2b312fe 0x1dc40b344339276 0xc4455e416782c6)) (q (w 0x7740e4493b8b02 0x1acc48e81dd82ba 0xa14143812d00aa 0x1e4c3c686bf0f5a) (w 0x186c4ce857b0d52 0x1a9c15a879f1842 0x1f343d887e90566 0x17ac47f824c856b))) (q (q (w 0x19a247fc0890d4f 0x20c07583df1756 0x1acc0ee82511782 0x197402a88bf0d1a) (w 0x1eb41428287025a 0x1aa43c9878d0d7e 0x308430d899d0af6 0xacc15a8c010c3a)) (q (w 0xad63e687b10fd2 0x20fa346c1dd0509 0x58e0b18167056a 0xad6241846f1139) (w 0x224a354c6290c25 0xf7c21f4abd955e 0x2ee61748428976f 0x277a5e0c59509f9))))) (q (q (q (q (w 0xaec58d4bd38932 0x300603f824c97ab 0x31060c882750371 0x1e7a621c13b0161) (w 0x31162a786318c62 0x31262bf8c478c36 0x2f72625c4cd0e3d 0x5a446b4bdd8582)) (q (w 0x3136266866891af 0x30e2627ca8109c5 0x56261cc1170236 0x4e625d84c50272) (w 0x80461c804b0726 0x30e6241860f0c26 0x11bc5f5836f08a5 0x2b02628c3eb17ce))) (q (q (w 0x1d92629c4cb1502 0x138c62aca770e6e 0x232262bc4cb0af6 0xaec3224c5995b2) (w 0x1bc637885b098b7 0xa8a56cc09f15b1 0x1b2262ec29d03e6 0x317e12c88eb91d6)) (q (w 0x138a630c71f0d91 0x31963c98c638082 0xd4a633c3d70989 0x1c4c2014c6987ae) (w 0xf74635c0890e27 0xb1c1cb804a98db 0x11e4309860f058a 0xe5c3074c6f95a2)))) (q (q (q (w 0x962638cae90096 0xb1c6384c6198c2 0xc5c4604c71858a 0x31d6288835498e7) (w 0x15ca63bc6d104b9 0x29822b9c047008a 0xee42294a6182e2 0x31e6386878c8773)) (q (w 0x22c63dc30111b1 0x31fe28b85fa98fb 0x2d9627a809d16c9 0x256c640c4950c39) (w 0x2aee24a8aba9907 0xb7a642cc830d75 0x8cc643cb1b0dc6 0x29e2645c16f1913))) (q (q (w 0x29b61ee808914da 0x932646c7930c09 0xaec126476f8ede 0x324615d8a92991f) (w 0x100a649c4cd11b1 0x2b2c5bf4c958bb2 0x3266119819e992f 0x259a64dc2790bf1)) (q (w 0xbfc48b824f0bb2 0x254c5d3496782de 0x327e266862e993b 0x2732650c6f70681) (w 0x60412b86cd11f2 0x32960b78a5c9947 0xffa52fc16f14bd 0x136e4a9871f09b6)))))) (q (q (q (q (q (w 0x93a653c595175d 0x137c2014ca987fa 0x25fc26d86029957 0x17a42bb893c89b7) (w 0x32b60e8853a927b 0x92a657cb130c35 0x1812658c171056e 0x127449d4cb3855a)) (q (w 0x8b458985b29277 0x42c0838a66996b 0x4140808a66996f 0x29ba65cccb705c2) (w 0xb7a65dc37b06fa 0x188265ec2e50206 0x100265fc581093a 0x132c45c4cc187be))) (q (q (w 0x331623186029987 0x29e2663c4c90c91 0x332624a86cf0cde 0x11e4665c3eb0821) (w 0x17ac53d841e999b 0x334604d8258999f 0x180a669c07101d1 0x4bc30e4cd58702)) (q (w 0x162c331412f84b2 0x336622b860699af 0x9ea66dc1950a05 0x1e4c5084cdd8a26) (w 0x338612686bf19bf 0x23fa205c46f0815 0x27c46a4ce38576 0x267433648d58bd6)))) (q (q (q (w 0x14342fd4ce58c3a 0x33a604a825899cf 0x33ae24e83110835 0xa825c1c2b91705) (w 0xaec16f4ced83aa 0x33c624a89a299df 0x2a5a679cb330d91 0x33ba67ac45b092a)) (q (w 0x192c1258257033a 0x1e9c0cec6bf0d96 0xb6a67bc2bb0f42 0xe740c44cf9844a) (w 0xeae1d584f099f7 0x140267ec1d10545 0x78c1254cff831e 0xadc5ad41e3856e))) (q (q (w 0xf7c22d840096b7 0x340e22d86069a03 0x2872682c4570975 0x236264ac2ff192a) (w 0xe841e64d0780de 0x1c7a684c341067a 0x82416f4d0b87c2 0x343e0ad824a9a1b)) (q (w 0x1b82688c19704e1 0xaec5794d1392fe 0x2c043a14af38466 0x2c0626384f30536) (w 0x8fa68ac1590985 0x4a430e4d17842e 0x11341e085389a33 0x34761ee841e9a37))))) (q (q (q (q (w 0x183a620c50d1881 0x165c29c4d1f8c4e 0x125420e4d2186da 0xf3634083cc9a47) (w 0x348a692c2290ba1 0x2141294d2387c6 0x126c30e40858586 0xafc23086069a4f)) (q (w 0x2b861538ae09a53 0x8be117816d033d 0x2e2604e84971711 0x1e4a695c4571421) (w 0x34be5088d2d98b6 0x34c61f18495142d 0x34ce15b817104a5 0x259a69ac6270be9))) (q (q (w 0x272a69bc2ff12d6 0x1e4c4644d398a12 0x34f62df84c09a77 0x2ca69fc49514d5) (w 0xaf43024d418276 0x13542d08cac9a87 0x24941fd871e9a8b 0x144c2fe43fb8e6e)) (q (w 0x22469b492584ea 0x3026a4c3dd1a8f 0x5a412740c1813e 0x5fc5cc84f29a97) (w 0x235e18088d69a9b 0x1882304c2bb0c11 0x15dc2814d4f893e 0x354e08880f29aa3)))) (q (q (q (w 0x186211fc1f9047d 0x255c51e4d55892a 0x47c089829e92af 0x356611888de9aaf) (w 0xee61f583b91409 0x186c12b857713e1 0x356e26e824a93e3 0x3576007800d09d5)) (q (w 0x267468c820b117d 0x15645284d5f8c36 0x358e0c784fc9ac3 0xf5c25d4d658a12) (w 0x183c16385689acf 0xb143084d698c26 0x35a42448ae70ad2 0x166c25483c29ad7))) (q (q (w 0xe6408f804a9adb 0x24644d685569adf 0x17641f28b648aaf 0x155c20d84210b1e) (w 0x14ba2abc919135a 0x9d42fb4b658a8a 0x5bc1668b2e9ae3 0x18862bf8620859b)) (q (w 0xd526b9c2ef0a71 0x12f26bac35305d2 0x1b40348d778922 0x36a6bcc03f1296) (w 0x256c3d44d7b816e 0x35f659f8c808f53 0xf745594d7f87c6 0x360e22d86029b03))))))) (q (q (q (q (q (q (w 0x13926c2c54f1419 0x157c5264d878a92 0x362e0f382de9b13 0x140c27d81ad0a41) (w 0x296e0448a5a835b 0x1e926c6c36f0899 0x35dc4a54cab9956 0x2044034848f00da)) (q (w 0x26a2247c6470c4e 0x164430d49a98036 0x26b44ad88ce9aef 0x27424f841c919f) (w 0x363e0448252883b 0x23c2696cd2d1191 0x22415d88eb91d6 0x364e1f985e29b23))) (q (q (w 0x9ba6cac3dd12ed 0x8b46ac4d97832e 0x366613b85fa9ab3 0x366e23182fb07fd) (w 0x367615f84650c0d 0x18726cfc10505c1 0x18ac4068da1988a 0x12f42488d791022)) (q (w 0x123c40a803f0c8e 0x183a01fc06d00d2 0x1d1427940698abe 0x195a036c4c90302) (w 0xfbc39c448f8aa6 0x7960f282348c8f 0xd4a406c30112ed 0x62a408cc7505d2)))) (q (q (q (w 0x2a7430d46998d32 0x31d61ee870c902b 0x138a3c7c78f07fd 0x35e63be84c90e6e) (w 0x368e266815b09c9 0x1e3a1aac51706a9 0xd3a3c7c9530e6e 0xf7440449bf937e)) (q (w 0x369e55286089b4b 0x1d2a6d4c2bb0edd 0x5dc0194c7798ee 0x36ae487861c8067) (w 0x1dba6d6c2ad1375 0xaec125476f8566 0x88601f82209b5f 0x36c642081911145))) (q (q (w 0x27f402ec03f00b9 0x36ce404884693fb 0x35920f0c1e1178d 0x133c52b4bc78b3a) (w 0x2c9e1e08b2694af 0x2db25b2c4cb16c9 0xbb43b94b6d8f7e 0x31ce00b8c728ee7)) (q (w 0x169246bc00d11ad 0x12a2d1c5a300b6 0x29822d2c03f021e 0x148c4ff4a618a9a) (w 0x315e2a28c5693ff 0x20ea0b3c19b02cd 0x2bc2134c5b98b6 0x36d6111805c9acb))))) (q (q (q (q (w 0x1e2a6dbc141120d 0x262a6dcc5430a72 0x9d40cb4dbb87be 0x36fe08d82ce9b7b) (w 0xce26e0c18d04d1 0x132427146f78dee 0x37162a788649b87 0x180a6e3c16f1061)) (q (w 0xc544a84dc998f2 0x295a6e6c2ff1b97 0x132c3ce4dcf862a 0x37462c2806c8f3b) (w 0x32ca6e9c97f1965 0xd5c2a04dd5952a 0x37661de82209baf 0x2542486c3571219))) (q (q (w 0xc3c52b4ddb85fe 0x186c4cd8cb29bbb 0x377e0f7823c9337 0x20226f0ca950c05) (w 0x2c726f1cd850bb2 0x6c40124b1d84f2 0x379640881b1807e 0x379e2a183c50b99)) (q (w 0x334a6f4c5150bad 0x334e220843d025a 0x32d632b8cb50cc5 0x37ae1e482fd0671) (w 0xaf615e823105bd 0x119a192c3250849 0x196439488bf0936 0x358408581e90c7e)))) (q (q (q (w 0x152450a858d09ca 0x562233c4cb1486 0x132450e463f822a 0xcc41e88d6c8e53) (w 0x37b609d80f29adb 0x7526f7c50d09f9 0x2b3c21041d586d6 0x74a1b5c3150e62)) (q (w 0x74a567c53d043a 0x74e29f8539043e 0x12a6f8ca8d15e9 0x37ce01f8481090a) (w 0x139c39a88d304ad 0x37d60c084c902de 0x13f26fbc1131bd9 0xfc13684ff1b6e))) (q (q (w 0x34f62de8d3c9b6f 0x37e601f85650a75 0x5d26fdc62b1349 0x132c6c341fd83fa) (w 0x11ec23b804a9b0f 0x320444e4477807e 0x166c193850088f7 0xf844614dfd8a0e)) (q (w 0x238e01f88e29bff 0x23822b2c03f0ac9 0xfc02548e1807e 0x241e01f89068097) (w 0x92013c03f004d 0xfc4724025807e 0x15a601f856891cb 0x27a2501c03f1405)))))) (q (q (q (q (q (w 0xfc58c49e9807e 0x15be01f856e9633 0x2ba2573c03f15cd 0xfc5944ae9807e) (w 0x2b4601f8ad09653 0x30e216bc03f05ad 0xfc5764c39807e 0x30ae01f8c2a95db)) (q (w 0x31ba638c03f18e1 0xfc6b44c6f807e 0x35ae01f8d6a9ad3 0x231a01fc03f1add) (w 0x15ec4934d6f8bba 0x38060bc8256924f 0x1d7a6c5c1ed1b15 0x2aca3afc61b133a))) (q (q (w 0x15244844e03892a 0x35aa484c4cb1486 0xd6446f4d6b8c52 0x381e162804a9c0b) (w 0x172425f4e09858e 0x2cbc264898a8b93 0x383641b888b1c17 0x222a707c5451119)) (q (w 0x289a708c88f0afe 0x341a3fac5850fea 0x9346878109070a 0x96450888c903c6) (w 0x1b2c4bf864b04ae 0x1e843cf87a70d7e 0x17ea513c2bb0c36 0x384e28b8d0784ea)))) (q (q (q (w 0x2fa258bc2c5162d 0x28440f38d5f020a 0x1e8467782e11192 0x79e15d86e30f26) (w 0x12a513c4ef144d 0x2fa622680ef06ce 0x113a70ac3eb140a 0xe5c0254be997d2)) (q (w 0x385e4898c070236 0x333a70cc19104d9 0x163466b4ccf87ba 0x386e4c1898e99af) (w 0x12f270ecdf30819 0x11c08a8e1f87b2 0x388e08b81589c43 0x1720e9c36f03a5))) (q (q (w 0x2eca712c5a10b3e 0xd5c21e4bb3829a 0x38a610b85d29c4f 0xf62715c3d90989) (w 0x140a716c4c50952 0xa406a4e2f865e 0xaec17040d584e6 0x38ce25884089c63)) (q (w 0x22ce28783231165 0x24271ac18d04dd 0xa1a71bc40f0eea 0x38e61598cb30a56) (w 0x38ee560854518a9 0x3725a7c0e3169d 0xf5c26140dd80fa 0x25d64ba88ca9c7b))))) (q (q (q (q (w 0x38fe208807d0d4d 0x39061f582eb08a5 0x390e1c783950989 0x36322c4c58909e5) (w 0x248c3354d8d87e6 0x248e18a83dd0672 0x95a05bc13b016d 0xfac2f14e459186)) (q (w 0x392670486169c8f 0x392e4478a3d1119 0x39364408c271105 0x22b2727c4a50899) (w 0x297e453883f14be 0x229a728cc57113d 0x215a729c8a10fea 0x395645288431bea))) (q (q (w 0x27fa5e5cbcb1151 0x228c4588a2913ba 0x1e7445849dd9152 0x20f23cec5e71152) (w 0x395e27389ff02de 0x396e0208e5995aa 0xf7442d4e5d956a 0xf744474e5f90ba)) (q (w 0x133c2794e619106 0x399651e88aa9cc7 0x138a733c7371cb1 0x39944574e698f16) (w 0x43c0794e659cd2 0x39ae62488649cd3 0x39b60a2813d08a1 0x14ea737c9470e69)))) (q (q (q (w 0x1b2738c225043a 0x220c43f88350af6 0x2282739c8811092 0x2292728c83b1ca2) (w 0x2772515c8ab1456 0x15144574e75950a 0x399273bc78b1156 0x2b5430e87a10082)) (q (w 0x22ba73cc4911ccb 0x4f45024e7b984e 0x27c1b54e7d828a 0x397672e8e5486d7) (w 0xd261a4838f0619 0x22b23aec75d0619 0x1e2c3024e7f9892 0x22ac51d88ae9d03))) (q (q (w 0x141c2888e749477 0x39d602b875d05f2 0x3ca741c2ed0bc5 0xd2431684c5021a) (w 0x3992742c2eb08a6 0x124417c8e850a16 0x114c22680570eba 0x113473a82eb07e6)) (q (w 0x39d617583f308a6 0x185a742c1111bd9 0x39d402b8e879aa6 0x39d617583f308a6) (w 0x39d41758e6d05b1 0x1e843bf879c9ceb 0x3a0a3cece6f0c3a 0xbac1f98453052a)))))))) (q (q (q (q (q (q (q (w 0xfcc2264e6f9cea 0x12443ce4e7585d6 0x3a2e14a85e29d13 0x322a66dc50d19b5) (w 0x16144524c8b8576 0x39a45f34e8d9156 0x39f67378e7d1c82 0x3a3e4b2832b00b9)) (q (w 0x1132748c2eb0899 0xbb47234e9387d6 0x39bc73e8e41052a 0x207c1b58882852b) (w 0x21ec424886b10fe 0x43d7436b9102 0xc545468a568003 0x22444518e479452))) (q (q (w 0x219a737c8a910ee 0x59c4214e7d850e 0x59c4204e9590d2 0x2d644214e9790ce) (w 0x2d664558857114a 0x73611281cd159d 0xfcc22682ed164d 0xbac73681cd00ba)) (q (w 0x22c473f88a2959f 0x3a6611288b69cff 0x1032567cacf0529 0x3a6e1f5844f1cd2) (w 0x11442ee82970a7d 0xa5c2294e9d889a 0x3a7e29c853d0bba 0x3a7c750c3c100b9)))) (q (q (q (w 0xbac7368e9d1d32 0x20fa14acacf052a 0x153c567c85319ee 0x39b63cf897f0c0a) (w 0x3a66089813d01e5 0x1cdc4bf86031475 0x224c6ca88b09d3b 0x2b545064e9f910e)) (q (w 0x1152751ce77141b 0xa541758e9907e6 0x28ec4c388a49d4b 0x142c56a8ea3115e) (w 0x115c7448511130f 0xc3417c8ea50922 0x224251dc295072a 0x1e0c2f3888514de))) (q (q (w 0x3a8e39e88f312e6 0x28ee14a84731475 0x36164588d851159 0x4f609e82eb08a9) (w 0x3a7274cce9908a9 0x1a7634e8e9d9cee 0x3a9e2158ded08a9 0x28ea714c2251c51)) (q (w 0x17251dc29508de 0x7340a282ed164e 0x28ec14a8ea5088a 0x216c72f8976839b) (w 0x229439888ae9477 0x1cc645588791126 0x2c9e42e809f1035 0x3a964408a2910fd))))) (q (q (q (q (w 0x224a754c16310b5 0x12a755c88707ba 0xdbc74c4ead88ea 0x399c3be4e9987e6) (w 0x23c44164e678bce 0x4f2757c89310ae 0x73c29f413d828a 0x3a2e74584549d63)) (q (w 0x16cc4578a15114d 0x23cc39b87950eca 0xfcc7454eb389c6 0x22a42658d849d17) (w 0xbe47448e8a9b0b 0x3a260e682ed05d6 0x36544548a3d1159 0x2202725cea31c96))) (q (q (w 0x3a8c7258883147a 0xa542398e88947b 0x3a260a28ea09c97 0x39c445b829708aa) (w 0xbb417583f30a7e 0x392e0e68e4b1d17 0x33b6168824319d9 0x3a8610e82170405)) (q (w 0x12c0778e7908a9 0x5cc7504e7991ca 0x3a8e39c82c505b6 0x283474e874316b1) (w 0xf0a75ace7715aa 0x3a8c75a4eb7894a 0xfcc73c84570e72 0xc3428885170a16)))) (q (q (q (w 0x392c14a839505f2 0xfcc09e82ed05d6 0xa5423781cd1d16 0x22842c288a6827b) (w 0x15fc2bd889e839b 0x285457141cd839a 0x28a445542958c0e 0x106438f4ae3914a)) (q (w 0x39e609f8e689c97 0xbac28f85950ed9 0x113473c84528edb 0x28162538a049d17) (w 0xa22751ce8b0819 0x312442942898566 0x9c413980b29d6b 0x3ae602e818d04d2))) (q (q (w 0x20b275dc13301e5 0x3af644988871322 0x3afe29c821f0a7d 0x3b064fa810912ed) (w 0x393a761c08913e9 0x3a142154e4f86da 0x3a1625183ef089e 0x103268dc36d1a35)) (q (w 0xfbc2564ec5811e 0x3b1e0b18862895b 0xb9a764c16310c9 0x2a345714ecb820a) (w 0x128c2264a8d96b2 0x36544494b5987de 0x386c2f34ecd910e 0x3b3e54a898e9c37)))))) (q (q (q (q (q (w 0x215a768cb2f1075 0x229445788431946 0x3a2e1758e8a9947 0x1e42769c19304d1) (w 0xfac7514ed58082 0x3b662bd8e3a9daf 0x20c44308df51089 0x14e475f85a89db7)) (q (w 0x3c425384508b53 0x22046e888489dbb 0x212a76fc87f106a 0x222c41b888d1ba2) (w 0x3b8e6bb88de9dc3 0x151a4ffca5313fd 0x15ec45745478576 0x3b960b7884294a7))) (q (q (w 0x3b9e1de83c10a05 0x1db2774c2c50c2d 0x22c23b6c5070a12 0x18624ffc8a913fe) (w 0x29b44134eeb839a 0x172776c851111a 0xfcc5f98d1b1d7e 0x346c17c879c9a37)) (q (w 0x1e7624882eb05da 0xece1d983c10ba5 0x174c777c2150a05 0x8f41d94ef18b3a) (w 0x285a1d9cef100ba 0x6341134a1787ba 0x22b461287909de3 0x3ba40254c259152)))) (q (q (q (w 0xfcc22980ef0f3a 0x252c7374ee985d6 0x3ba418284910946 0x39be17582ed1a36) (w 0x381e30b83091c0d 0x22a445685451849 0xece31483b2984b 0xeca779c16f1069)) (q (w 0x2fcc1748e6f0a12 0x1e74703834905da 0xbac1f9845301de 0x140a1d9cee90092) (w 0x140a737c21b043e 0x1740c78c2513e6 0x12442908bf3094a 0xc141d9851905f2))) (q (q (w 0xbac68d8ee907e6 0x1812182c2e905da 0x3a1a1d9c607070a 0xc143ce845317e6) (w 0x12f2182c2eb07e6 0x1afc50745c98b92 0x27ce26588aa8f3b 0xbac1f983050899)) (q (w 0xbe439c8e5c860b 0x1414289849105da 0x31d439a4c2587e6 0x395472b8edf1dc2) (w 0x309272bcad50486 0xc1417582ed1d7e 0x309625384a500ba 0x144476b875d08a5))))) (q (q (q (q (w 0x309417583f3094e 0xc14315860f060a 0xa440b982028ebb 0x22046a48826984b) (w 0x3976439883d111a 0x3a1e3c88b7f1079 0x3a1a76bc2191ddd 0x39dc3d08edf8082)) (q (w 0xbe4248861d1dc3 0x3ba42868e649dd3 0xc143ae849105f2 0xc1617582ed1a36) (w 0x223c4298a6d1051 0x3b7c3c9475d9106 0x1294253805c9ccb 0x3ba61e085a69dbf))) (q (q (w 0x354a631cad518c5 0x3bbe2f18d538522 0x3bd630b845317e6 0xbb477a83050899) (w 0x3b7a182c3f305d6 0xbb418284451d7e 0x3bde23783049deb 0x4f417c8e5718b9)) (q (w 0x167477a84a3088e 0x11d402582370ba6 0x145476f84b1095e 0x3bdc1828395061a) (w 0x1e7c4bf8294888f 0x128c2488e9f0c32 0x8dc2e98577088e 0x3bdc77a845705f2)))) (q (q (q (w 0x12c25784b11dbe 0x111e182839508ea 0x36544468c27111d 0x128c2238e4d1b0a) (w 0x1244182845705f2 0xc142398ef71dea 0x21c44778846888f 0x11bc18644af9066)) (q (w 0x111c18283950a22 0xc3475f8986984f 0xbe423782ed1dbe 0x1114248839508ae) (w 0x11cc6138447060a 0x38ec4404445860a 0x6047294447906a 0x261e41f88a110a6))) (q (q (w 0xc32613c1f30a7d 0x142c1864d858a22 0x394e1e88eb69c9b 0x398c27b831510e5) (w 0x22a46ca888089ef 0x20d40c088489caf 0x395e72b888c9deb 0x28ee74f8e1b1475)) (q (w 0x223442581811cc5 0x395270dc8371116 0x398e28a89dd1cce 0x191c731869d1cfd) (w 0x2b54186845705f2 0xbac23a804b1d62 0xc141ca8ef705da 0x399c15d89fe8d3b))))))) (q (q (q (q (q (q (w 0x3ac422b82f91d3e 0xbb417584750096 0xe5418685150d3a 0x3b324ffcef7060a) (w 0x27fc73f8e77141a 0x115c17c8eb10d3a 0x11d402582eb05da 0x1a7618283951dee)) (q (w 0x16a24ffca3b13b9 0x4cc26189ff0b82 0x1a740798ea700b2 0xbb4174845705f2) (w 0x11d417584550692 0xc1477b83f3088a 0x89c1148eb28b83 0x39443a184f302ee))) (q (q (w 0x39dc56a8e9d039a 0xf0c02e81cb0b46 0x3c40258eb10b46 0x4f417c845508ea) (w 0xbac174844508ae 0x36141f9834905da 0xe5418685c10a2e 0xa521e1cef7060a)) (q (w 0x9bc54681cd0866 0x16a40cb84c30be6 0x3cc02c80570266 0x4f422a84751bda) (w 0xbb4175844508ae 0x145c6c283f30692 0xc141ca830d0b82 0x222a09ec3c31dee)))) (q (q (q (w 0x4f21e1c87f1b2a 0x1e4a09ec30508e6 0x395c73b86031daa 0x3a7c23a804b1d62) (w 0xc3428383f3084a 0x115c17c82eb05da 0xe54174813d088a 0x28f2279cef7060a)) (q (w 0x11bc17c830d0a0e 0x37b407984ad08ae 0xfcc17584550226 0x130a256c39505d2) (w 0x1db423783490c5a 0x44c0798133095a 0x13cc1f982eb08aa 0x11cc09e8445060a))) (q (q (w 0x3c422a40f3860a 0x3932089c3f300ba 0x3cc182839508de 0xcac08940f3827a) (w 0x79c45543058396 0x111640387dd0f82 0x1f6c3df81e71149 0x256c2228a291006)) (q (w 0x12b62f4877b0efe 0x1d1a279c36900b9 0x11bc20445a98b0a 0x1a762388eac8b83) (w 0x12a3a3c5991959 0x113c22680ef06c6 0xc8417b476d87e6 0x28364f2861a93ff))))) (q (q (q (q (w 0x28ee43c83151125 0xa8251ec1cd0c35 0x2fa422885e10a6e 0x32b605c80a4951b) (w 0x23426f6c2b30509 0x1e84142861b037e 0x129c56f48d18dae 0x4ac03a88c295bf)) (q (w 0x218a095c73b04b2 0x1132726c8610b0a 0x25fc50a8457121a 0x1a7425d490d8e9e) (w 0x395e2378d669ca3 0x4cc086c10d02b1 0x3b446b588609cc7 0x28bc2f4877d1372))) (q (q (w 0x346451b4e67895a 0x1d543ac86630cbe 0x24fc2c78d8b0aba 0x1e1c325877b12b6) (w 0x1e0c47c898d1a9a 0x1cdc2738ca50706 0x1d560b785e90efa 0x1f743e0889f107a)) (q (w 0x12b42ff8e67100e 0xd72256cad50b5a 0x1564271435d8752 0xc6427a4a378602) (w 0x32dc3034d4d82f6 0x127c45f865908ca 0xbe43f5813c9ccf 0x17061f585c0827b)))) (q (q (q (w 0x362274ec3670735 0x23945f44d8988e6 0x1f543fb81e691cb 0x1df439b89af0efe) (w 0x3a9e5ba871e9d3f 0x196432b86ef1a9a 0x1e0c47c897f1b3a 0x1cdc51b8723135e)) (q (w 0xcd473384c90efa 0x35dc4d7897f12a6 0x1c8c4ce84c9146e 0x1dec4ad877d0e6e) (w 0x5c00a84f49a9b 0x3ab46a68e9e9d5b 0x1d54264878311f2 0x263429185ad173e))) (q (q (w 0x3ab43be8737135e 0x1d56264878311f2 0x1cdc2ac8cd51b85 0x367c3034cd592fe) (w 0x192c3be897f057e 0x11c41cd4d4d8f0e 0xb9274fc56106ce 0x138a759c06300c2)) (q (w 0x164457a4ecd870a 0x1d54256417f82fe 0x1daa3aac5e70a3e 0x13643934af58642) (w 0x8d409482e48e4f 0x19644ce86b9117e 0x25fc6ce8bdd0cbe 0x1e1c325877d19aa)))))) (q (q (q (q (q (w 0x17a43bd895b1aee 0x1fa43e687b10b5a 0x1d563aa8843106a 0x21fc18084630785) (w 0x2f418d8cce8787 0x186c0a782110346 0x1a4c377822b05ca 0x127c1e186591cce)) (q (w 0x1f6c401888b093a 0x1e0c4c689530f7e 0x1e1c325877b12b6 0x25fc5ee887f1b3a) (w 0x124419a8af50efa 0x1d5441d88a50bce 0x252c2568d890a3e 0xf0e07985c0817b))) (q (q (w 0x4545f3451f817a 0x171c58c8477098a 0x2f428f85630b8a 0xdbc4ff40bd895a) (w 0x11dc70a44ad89b2 0x1c8c45d8bdc8a3f 0xb4c168805c8eab 0x163c18b84f09177)) (q (w 0x2bd635f81e693ff 0x1f843e28e158496 0x5bc45882bb101e 0x3624733c0bd1082) (w 0x399e6b58e669dab 0x1e8477bc6bf165d 0x228c45485850c36 0x3b5473388671082)))) (q (q (q (w 0xf5474f40bd817a 0x741bf83409ccf 0x3b560e788da9d3f 0x124476a869d1b19) (w 0x34843a381129dab 0x2f3a3a3c4d906de 0x28442ac85e91a9a 0x45c2604d219192)) (q (w 0x3be6077869d151a 0x229443c8729110d 0x115c1528a8c8e53 0x1ca42a186030c0a) (w 0x179c3be873712fe 0x158c58c851f01de 0x2f428a8ed50a86 0x4b4336451f8922))) (q (q (w 0x3b5600e83408e53 0x101c2ae80891d3d 0x1e3c37c87570c9e 0xf8431b8b7512a6) (w 0x25dc0b4877d0f06 0x132417f8a690bce 0x1f8c4528879110e 0x16b422b8aad0f8e)) (q (w 0x148c05e85150336 0x12446c6475783b2 0x11bc6c647578eae 0x1d5e2488757155b) (w 0x147c3ab84d903a5 0x17142488e5083a7 0x74e0e985630b8e 0x245c17f8247080d))))) (q (q (q (q (w 0x285430388731102 0x91e39b895312fe 0x1944383801d1a11 0xbfc23288ff0cb2) (w 0x201c3e088731102 0x147e2a485590c02 0x1c1e4528a2f1155 0x1d5e43f8a2d1101)) (q (w 0x152450e8a2d10e1 0x28745ee851e945b 0x1d5c1238a2d10e6 0x1e0c39b897f0df2) (w 0x179c3bd8a2b0efa 0x2f428a819b0b5a 0x21c2123c1d315aa 0x162c40187db08ce))) (q (q (w 0x15244868d5d0b0a 0x1cdc1f583f50922 0xfd4690446792fe 0x1f04403877d12fe) (w 0x25fc217846717ba 0x2f42f385150efa 0x74c383824703a6 0x195c5ba870c83a7)) (q (w 0x91e2648d9d02d2 0x101c1ff808b148d 0x171c2b18e508a3f 0x171624887470b8a) (w 0xa1c0968b9101d5 0x1c2c5ba86690dae 0x1f84217824702d2 0x1a1c15982ff0992)))) (q (q (q (w 0x203c6ce87c50cae 0x1b141fc8250848f 0x139c39a873f0e1a 0x13243038463048e) (w 0x91e43382b305fe 0x196c232808b0ff9 0x245c1f081690c6e 0x10438786691ac2)) (q (w 0x203c26482470f26 0x3192123c7c50fc2 0x17141238bdd0ab6 0x145443b888505fe) (w 0x22c445184c9017a 0x1244556424783a6 0xbfc4ee4247848e 0x119c3cf861a8b8b))) (q (q (w 0x221445488a30b0a 0x21dc45882470b8a 0x74e05e851503a6 0x91e2b080f31ccd) (w 0x366a233c1d31295 0x1e6a2e2cd610bb2 0x195a1d2c3ad074a 0x2f746ce81691d4e)) (q (w 0x1cdc4bf8917146e 0x22c44428b430992 0x1f8440788a310ee 0x2f428a84670f8a) (w 0xfac204468783a6 0x1fec18a833e8e8f 0x17023abc06500be 0x18743d08041027a)))))))))) (q (q (q (q (q (w 0x74c45184c90d0e 0x18a416b41d388ce 0x1a1e15382de88cf 0x22423cdcd8903a5) (w 0x194476a4a2b8946 0x291e6b581d2945b 0x14543cd8a2f10e5 0x293c50e4aad817a)) (q (w 0x22042f3877d0e6e 0xfac2334a4f95aa 0x74c2398a4f08cf 0xb9a527caad0f36) (w 0x293a556c06100c6 0xa945af4a4f945e 0x150c43086290c2a 0x1df43bf8737143a))) (q (q (w 0x21c456a887f0bce 0x291c5278467113e 0x14540e9879b08e6 0x2e5a233ca85017a) (w 0x1b543c883db0a86 0x1e843cf80410cd2 0x22a445186291452 0x219c43b888505fe)) (q (w 0x119c2398ad5148e 0x2f428a81d30f36 0x2a2c37d8a2a948f 0x28ae2488af90f42) (w 0x145443b8ad5148e 0x22a44518585017a 0x1d1a523c79b08ce 0x1134175874788f2)))) (q (q (q (w 0x74c523847907d6 0x21dc45485851456 0x1e6c56a84671146 0x212205ec0bd0a2a) (w 0x1cdc09e41d387ba 0x4447208cca88cf 0x280c307856913d2 0xd5c228479b88f2)) (q (w 0x291e10e829c9457 0x183a527cacb09cd 0x312444949e993d2 0x31244434acb911e) (w 0x269c4574b439106 0x25fc4ad8a1116bf 0x39fc2f3877d0ef6 0x38c45af4b9188ae))) (q (q (w 0x1e1c325877b12b6 0x2e4425f81490bce 0x2e4605e862d1cfe 0x2e4445089751149) (w 0x39fc54280bd1cfe 0x1cac2354b91817a 0x229a5cbc03d08d7 0x28f2517c8a1145e)) (q (w 0x1e8c30d4c658c7a 0x34865b28ccb8ea6 0x2e426c4c3d31d39 0xa9c4684e6788e6) (w 0x3a762b2861691a3 0x220c1808b9714cd 0x128c03e808f111e 0x10bc0778a8d0242))))) (q (q (q (q (w 0x11407b87c31016 0x124c4414e9f82ae 0xa1c332849101be 0xa9c30d861d133a) (w 0x370c0b88e9f10ca 0x3dc30b854309ca 0x26e436a895b1d3a 0x1df43bd873712a6)) (q (w 0x1f7c45084c90bd2 0x3a7e2ff842f1016 0x13242bf813d137d 0x3bc5428a8c937f) (w 0xf144df4a8d808a 0x1da447c89bf8b62 0x15fc3be87830e6e 0x3b560478be69d4f))) (q (q (w 0x146c0118ea70bcd 0x482753c0bd0a32 0x1df403e86d5172a 0x218415385e90d4e) (w 0x185c2a18a8d1d4e 0x2f474f8e9d02ae 0x2972546ce671722 0x12445cd4b958992)) (q (w 0x234430e82870bba 0xa946c48e0910ca 0x55c31a84be9737 0x4f45cd860d0aca) (w 0x1dfc39b86d512b6 0x13242f4877d0ef6 0x2e4405e85191142 0x199274fca8d1cce)))) (q (w 0x256c30d861d133a 0x1dec04589b90daa 0x21842f486a70efa 0x199640187db10fe) (w 0x362470485c112be 0x399c5c8842f01e6 0x146474f8a8d054a 0xefb817a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18791727109),(1,8120664105),(3,1823976541990731780),(14,145138219417609),(15,145140366901257),(16,145140367032329),(18,11275534473),(19,13423018121),(20,13423149193),(25,1044962122310475815),(30,15089778950057228369924),(31,130306960498860),(32,3449189),(33,175929444081696),(37,13691617436),(42,14942214005766452543494),(46,13825851550),(51,130857454854342),(52,1153060609002922204),(53,16107577515),(54,60480052191273),(61,15827675724707367387155),(66,1387177407123005465),(70,207984203502536376595909754884),(82,10256777031044749778962),(83,10256777044239291965458),(91,117659959255191),(94,1117025214377279707),(96,10330568524683647590420),(106,60453117100285434277314708),(110,828750302635163669),(121,129758010237125),(134,88521290506392),(137,8191340770308690239662),(149,6369444169503699261784691501563908),(151,210027525103647),(152,15348114425285586403350),(156,1153042464845824152),(158,13135131245652913725538),(167,1297054836638056472),(172,88521290514584),(177,16107503675),(179,16106610729),(191,196819493969961),(195,10846928735012546469922),(196,10847144907794660253730),(197,10847144912193109418018),(206,15976776451999098396713),(208,162730472685576),(214,614090803816416128958354473145),(216,101716705083529),(230,131957100691567),(233,954863182399823926),(234,932356734974263467),(238,1342130966160039973),(240,1342132618984276011),(241,21477359661),(242,11216124833512066236456),(243,1891580564046135300),(248,1400997),(254,1548453),(265,8523395679380804190360),(272,113262516822174),(279,162730741145638),(282,11216124826914795126824),(286,97318457409704),(287,131954080358574),(288,131953275027624),(290,124258908324022),(291,1085496718450712781),(292,2547833),(321,544958097450631176),(324,1414199006430838810),(330,1711496513744511068),(343,169328750469161),(346,121510330073178),(350,175930249977901),(357,16912982202),(358,59380205051945),(362,12819316918),(363,9445872498505571590354),(385,1459212463857270853),(386,549711574064342531236320092331),(396,1468220762757857351),(397,1468229558850879559),(398,1468229559387799623),(402,999917328870793417),(420,128107333427397),(426,9187415407943923081352),(430,1486240109875003467),(437,39881586526911834102938031823738617940),(443,12765570287405265166362),(451,126034501605920164077453380),(462,3252519),(466,1477241706377764937),(469,13208364209366475989071),(473,208915598516284),(476,990912328840634522),(481,129758010237141),(485,1513254010252525640),(486,1720559783125852236),(492,1080978823360118984),(509,229254751756324),(517,986405430476963988),(526,1540278906819698713),(537,3121262),(546,230914355183722),(547,8634031081983633637460),(563,15385634022645479022690),(565,15053101661634119172124),(571,121510733455532),(573,1720513610751377495),(583,117269973957713831009583108),(585,122060489269402),(598,8670956121173477892292),(599,11438017263577595183176),(602,9482630857768951791752),(616,1612349146650714147),(621,1878069770264944722),(628,23892639749),(633,120410147766430),(635,108207494832516212732911654),(655,56494056013015239330133498997078278148),(661,3121467),(675,208915598811243),(683,68623484603344482165669647568469016580),(690,139104127639708),(692,139104396091548),(694,138554573168874),(695,71939757254703061325463722),(697,138554371817629),(698,76171182144862937689981130),(700,109411956125732189210689610),(707,172631714652186),(708,13208350698567593484326),(721,131957436268774),(722,112161730027669),(724,32342566145374960958980166),(736,14698586308),(738,13135613073079688339529),(740,1085495618200895648),(749,28991832146),(772,208915598770268),(784,210014305050718),(791,1751918947952803844),(792,25703719020),(793,1769933346462285828),(794,3129567),(795,1787947744971767812),(796,1720545496387960887),(797,1805962143481249796),(798,3137657),(799,88521290481813),(800,15089787958356128956422),(801,27985420380),(802,28253323305),(803,1017933926738911415),(804,441404446367957062),(805,3547457),(806,3449113),(809,3252489),(810,3318025),(811,14315015698961427202052),(812,14499483139698522718212),(813,14610163604140780027908),(814,14794640053176776130566),(815,14942204997467551956996),(816,28454961234),(817,14351918195407746891782),(818,69521056885064488385724476),(819,14610172612439680614406),(820,28253634642),(821,28723396690),(822,235235811468354868127023104006),(823,3514711),(824,27985272914),(825,14056842373115293614154),(827,3252503),(830,14698602646),(831,27716886635),(832,25636249679),(833,3514649),(834,3547417),(835,21475319856),(836,3219739),(838,94911671576630870917103653),(839,3514715),(840,22884925522),(843,3186983),(844,14462706750640181534754),(845,4058747620859629420617),(846,14832853164),(850,3449129),(851,8120664084),(852,139104395952316),(853,3547433),(854,3219755),(856,116554340130821),(862,2531625),(863,3449141),(866,3547445),(867,2924855),(869,3449143),(872,3547447),(873,2548021),(874,3416379),(877,3547451),(878,8892375605649576738984),(883,25703186464),(884,3383643),(886,3187015),(888,544997684701659216),(891,1896059428487610436),(892,3481929),(893,13208364209366475923529),(895,3219787),(896,3318091),(897,3416411),(899,1135035764393869433),(902,27716763730),(903,3449173),(905,382851052867125268),(907,3468379737511575207961),(909,3449175),(911,27985199186),(912,3219805),(913,1603350193733214249),(914,1071985919098699949),(915,1058466323049791684),(916,235235811468354868126821777414),(919,136904701452472),(920,886441239310459122617369034876),(921,1261054626585821192),(923,3416421),(924,124258908332215),(925,21072666650),(928,66527366266918),(930,2941038),(931,139102919499972),(934,3383659),(935,3416427),(937,3481963),(938,68726389317673),(939,1477298332434505745),(942,594275904210571140567858397244),(943,945820043848148875719020249094),(948,3481969),(949,122060489285830),(950,999920078253678764),(951,68726724976660),(952,68727060521001),(953,9298240007917838966981),(954,117112082825373),(955,8043600154838470156311),(956,959381083329708168),(959,3449209),(960,122609909039255),(964,15772328114),(965,131957099831405),(967,1878060424416108612),(968,195720318378052),(971,1715922041267961876),(973,1153060609002791125),(974,231452902391833),(978,169330495225881),(980,227056735207503),(982,3383611),(1011,9187518998432739565704),(1013,195728975347780),(1015,28186624094),(1018,58830785069094),(1020,195720318345257),(1022,1531274456545697812),(1024,981897980142665818),(1026,187473981096004),(1028,4612194975768520573001),(1030,544986138151632973),(1032,9187564043774862106760),(1034,68726859464764),(1113,1040442027123564713),(1114,968389381894627481),(1115,130857723322565),(1116,8120975442),(1117,113262516986039),(1118,1657386792527724585),(1119,14462598659850004201478),(1120,193132550029958606017521565700),(1121,255039224175588326885526994948),(1122,8338914725097725542596),(1123,1040453574143393993),(1124,25502392428),(1125,25502392433),(1126,3375225),(1127,227054990278735),(1128,1891641601640120379),(1129,3383607),(1130,66526292402201),(1131,25692219484141622464217094),(1132,188180185409898270404082974724),(1133,129758144454826),(1134,1724192996495801884307569709727748),(1135,1582216129875072045039775274549252),(1136,8781708649255677542556),(1137,1139541013624758459),(1138,76473229060259466683310252),(1139,441402796966182932),(1140,129208120131762),(1141,391846156621258772),(1142,27984732180),(1143,170431214968873),(1144,170430141227033),(1145,3481957),(1146,486442641933377609),(1147,20670750756),(1148,3481959),(1149,2941239),(1150,767553957406875626972746137604),(1151,66526158225433),(1152,3088741),(1153,8191345281054270775475),(1154,140754468577483),(1155,131404995747998),(1156,563010433741979690),(1157,68726859587658),(1158,126038708035597594008600683),(1159,210560503701529),(1160,122060220833942),(1161,120960709206164),(1162,195720318345252),(1163,1603335349118509092),(1164,3383655),(1165,31133455732197361558257684),(1166,169333179768868),(1167,3285291),(1168,17614096474918247351157474233877225490),(1169,31133455808775050515521604),(1170,1153058409979240617),(1171,23958790251),(1172,3252551),(1173,16712081640),(1174,16712081639),(1175,2523141),(1176,230284051237417362433620705284),(1177,2531449),(1178,968391031162069145),(1179,1531273906789842964),(1180,3615976219646274117668),(1181,508954592152248393),(1182,1958009),(1183,991342),(1184,12766142246207812681802),(1185,60479716966482),(1186,3137879),(1187,3383390),(1188,3088478),(1189,991326),(1190,195719982514212),(1191,71939794188723605458084010),(1192,495455339551440964),(1193,3416405),(1194,13208364209366475857993),(1195,66528037658692),(1196,66527030706212),(1197,3383679),(1198,3137913),(1199,8121098343),(1200,2924853),(1201,56629412528148),(1202,122060220833990),(1203,1603328201487360020),(1204,2924885),(1205,1607831801718931476),(1206,118211593429015),(1207,991237),(1208,16980582584),(1209,3514709),(1210,8389599345),(1211,544986138151632964),(1212,118478825963331667227705350),(1213,118211594150038),(1214,6308716585),(1215,3416445),(1216,186923084324869),(1217,3121529),(1218,68727597662268),(1219,72544183289032227681075294),(1220,20737540190),(1221,20737441874),(1222,3481897),(1223,208915598639163),(1224,1531271707766587417),(1225,140754199961769),(1226,1603350194404778020),(1227,8053252101),(1228,186922815889413),(1229,68726859595835),(1230,3129423),(1231,2629943),(1232,1040453574143320214),(1233,6308683814),(1234,140754200436937),(1235,25636511847),(1236,10920981438528873594905),(1237,62129789829200),(1238,3383639),(1239,23891599365),(1240,1607825203843858440),(1241,463918595878543430),(1242,208915598811228),(1243,8121073758),(1244,3416373),(1245,175929444237353),(1246,2629941),(1247,4103824460034437625307273074135831412468449383),(1248,140754200436967),(1249,27917778976),(1250,1878118156695519268),(1251,8781695141208057897161),(1252,1607807609510068232),(1253,8781695141208057634985),(1254,196820165517350),(1255,196819494158374),(1256,196819964190790),(1257,196820165517382),(1258,3121493),(1259,25568968724),(1260,140754467790909),(1261,68725651243044),(1262,9298276034515498369092),(1263,210013633888335),(1264,118207567093831),(1265,13135613054937746448420),(1266,210564866211932),(1267,1071985919501590726),(1268,9445872508950931808405),(1269,13208377720165358035017),(1270,1071984270165958695),(1271,128651249950725),(1272,14094708715207343521847),(1273,138554169589859),(1274,544982289659494420),(1275,116556353429509),(1276,9445818463007429755055),(1277,77380144857964063808151721),(1278,71939646596776409353797790),(1279,1612345298024849487),(1280,70126220762173494508462216),(1281,1153060609002741948),(1282,990912328840241306),(1283,470968576149796767899684002923542193684484),(1284,3984960641266122113097),(1285,196271215050844),(1286,68726859595868),(1287,169330495422489),(1288,25502392412),(1289,544986138151632916),(1290,208915598762076),(1291,12618036868861838139465),(1292,8389599340),(1293,3984938119419493122068),(1294,1603340847549161545),(1295,1531274456680013849),(1296,8523251546600273944726),(1297,20670013476),(1298,21475319840),(1299,309516143313903191441576869892),(1300,25636462695),(1301,999920078253408331),(1302,118486831746674119514849304),(1303,1080992568865398896),(1304,170430141227039),(1305,12617964804669589348377),(1306,21475205157),(1307,1603350193397997645),(1308,153933574250518),(1309,9298122893429356421191),(1310,210022828949734),(1311,2547822),(1312,7382425638),(1313,208915598762044),(1314,195720251088973),(1315,6936818042713390014618),(1316,13208332681418425950249),(1317,139102986403949),(1318,139104396083420),(1319,53880633655332),(1320,1603340847549096009),(1321,1135039055815106667),(1322,9187564047075276095664),(1323,196819762864198),(1324,59380205240356),(1325,3984938119419493163033),(1326,66527702040612),(1327,9150666053124642177132),(1328,23891632173),(1329,140754468692156),(1330,66527030861909),(1331,1531274456680013844),(1332,544989436686442532),(1333,210014305083486),(1334,3468379745758248099865),(1335,1531274456680013892),(1336,20671078436),(1337,25637412974),(1338,1531274456948449353),(1339,1657386792662171689),(1340,12617996332616565317657),(1341,3088727),(1342,2941022),(1343,544987237797502998),(1344,23958667346),(1345,1333127614860410888),(1346,1826937),(1347,169328817545236),(1348,441399497625927721),(1349,3449191),(1350,614089292474669662486066831481),(1351,3137847),(1352,441399498230013988),(1353,20670021673),(1354,3121246),(1355,8389378140),(1356,136904164745400),(1357,68727597834332),(1358,210564866080828),(1359,3137905),(1360,1724940787072729168),(1361,25568968740),(1362,25568968745),(1363,140754200436905),(1364,1711436585461579836),(1365,8707921670763829485747),(1366,21475328017),(1367,1040453574143418569),(1368,25703145494),(1369,33249260510085932840009801),(1370,3440734),(1371,8120918103),(1372,2793783),(1373,409875400349900825),(1374,76170850031399920573841494),(1375,4169428083102863474761),(1376,195720653922345),(1377,1612349146651091017),(1378,1139547609822265504),(1379,127008492937426),(1380,3129583),(1381,1135039061854838870),(1382,3023169),(1383,14131286924438918897776),(1384,1153060607526346938),(1385,1657393389933281360),(1386,15705358435),(1387,28253282326),(1388,209462804013081),(1389,66524144779286),(1390,68725651202070),(1391,120960977199258),(1392,59380540596265),(1393,1720513611825987708),(1394,13758865594),(1395,16980353196),(1396,139103053717676),(1397,25636298783),(1398,1153060608599883932),(1399,131957302050973),(1400,8523251547150365376681),(1401,563012083211141161),(1402,1391681005408010244),(1403,981901272838471763),(1404,210013902397534),(1405,1153058407294771353),(1406,999920077314269344),(1407,68727597793340),(1408,37720698501265059875187144618802995238),(1409,210564866211900),(1410,1035944470111969364),(1411,8560226109437798326425),(1412,1053958868621434964),(1413,20670750780),(1414,188022595969094),(1415,169331032285213),(1416,1071985919434211494),(1417,170431751839791),(1418,130307832791211),(1419,9335110951675620638893),(1420,132507057873052),(1421,28253323300),(1422,9187383865151929393300),(1423,71939757236704607144108230),(1424,8523251548799699968169),(1425,486447589735702601),(1426,8892402627248079315142),(1427,7896044216645155479575),(1428,8892402629447102578844),(1429,10920801280799883427865),(1430,1053942376752324662),(1431,20670013481),(1432,1878127502812692562),(1433,27985240146),(1434,126458065084500),(1435,1531274456545771597),(1436,29058621481),(1437,53881573171241),(1438,9445872500703923642566),(1439,25703497810),(1440,6577438802),(1441,1135039061720621140),(1442,51509836397080758250284443574531653638),(1443,1603340298128564265),(1444,27649335337),(1445,140754199961753),(1446,140754200355017),(1447,1845887458651552692312483112730628),(1448,8120655913),(1449,3137857),(1450,1657386792661942313),(1451,15121652085187000624538223610226065412),(1452,120960977658058),(1453,20669898793),(1454,7932955736791659724953),(1455,1720513612227772519),(1456,9445818464107209556049),(1457,20670013460),(1458,1630365194897940554),(1459,999917328870596761),(1460,999917329071923353),(1461,1878118156695519273),(1462,569483248557709473859642834972),(1463,2515296122368746694291070814126084),(1464,14647124667723489001476),(1465,118211794952215),(1466,14351949740946371952644),(1467,20871340073),(1468,3137851),(1469,25636511851),(1470,1531273906789957709),(1471,195720318058537),(1472,10920801280799883444249),(1473,20670226461),(1474,169330495414301),(1475,231453775028309),(1476,12617982821817884336153),(1477,21542436884),(1478,128657222557782),(1479,1603340846676647972),(1480,1135043461177458907),(1481,27717689442),(1482,66527702081572),(1483,307037240588836579333829165060),(1484,1333126515751460900),(1485,38368677849705815508294851862924652323419490590832),(1486,136355146301539),(1487,19864559633),(1488,1531270608053674009),(1489,8523364151435908800665),(1490,414379000178638868),(1491,228712848703543),(1492,14499523693536048365572),(1493,1769969080590188548),(1494,1603338097897578532),(1495,8892402627248079429833),(1496,1477227411921223688),(1497,1261054626854281224),(1498,14124629654013445671652665942165471236),(1499,12765570287955625025562),(1500,118211594461334),(1501,1153058409308299448),(1502,24092885074),(1503,186923151433747),(1504,8892389116999288766630),(1505,90069069184355891866329122),(1506,1914056232663302180),(1507,1085494518957334697),(1508,120960709206037),(1509,1117021365884354671),(1510,1540282755445858323),(1511,230284051237417362433687814148),(1512,2580789),(1513,210013633863759),(1514,28253855780),(1515,14499546182396724600850),(1516,1270064574820999191),(1517,1080990368634101844),(1518,25502392365),(1519,1711540490115440685),(1520,20670750761),(1521,8120508436),(1522,441399498229973012),(1523,14698586260),(1524,71032583247640519694049452),(1525,10403119253),(1526,19864559623),(1527,8781690634857772146863),(1528,193132549993065123368197554182),(1529,990912328639266975),(1530,8191345281056015818904),(1531,1414162721406099475),(1532,28253675602),(1533,175929444229161),(1534,1540282755446382662),(1535,209471395217463),(1536,169328817414163),(1537,954855485818429480),(1538,28253323284),(1539,120960709206212),(1540,990909030104334357),(1541,8117526774614708150424),(1542,120960574963915),(1543,1603343595455750185),(1544,12433447803443052937220),(1545,200569863221943472370722406404),(1546,1153060607526363296),(1547,229255355883602),(1548,188022327492615),(1549,140754468643004),(1550,1603343596932210761),(1551,139102651064468),(1552,25636511791),(1553,202317723713553),(1554,584364222429493580707906519195),(1555,8707921672961711906989),(1556,8633832893362184159272),(1557,14967038126),(1558,1747441190875791432),(1559,117112082849940),(1560,130304812990620),(1561,1153060607727722682),(1562,1657393389933035568),(1563,7583785001),(1564,9445872513350320693400),(1565,175929444237359),(1566,93702007797178550087516178),(1567,202318529044497),(1568,9187518980837935972488),(1569,100065961246871),(1570,25703719025),(1571,8389533806),(1572,8389533799),(1573,27985068067),(1574,28253503523),(1575,59380205240388),(1576,129207314849944),(1577,62129588289577),(1578,1607847196761096233),(1579,62129588174889),(1580,68726724943894),(1581,1896141898235486310),(1582,855786745484386458),(1583,32989040001044),(1584,53881573138454),(1585,1896144101419352132),(1586,131957100691577),(1587,1153054010523590816),(1588,1085495067035615368),(1589,382851052867125273),(1590,391859901389307929),(1591,1153060607526346949),(1592,9445872493556225515707),(1593,2089303612203088261587729672962052),(1594,227055728517205),(1595,197366028484630),(1596,25569280082),(1597,1724175665335251888982071854546948),(1598,1724175665335251857456874462953476),(1599,136902688047273),(1600,25636331607),(1601,27716706391),(1602,20737384535),(1603,4026925092),(1604,62126433837092),(1605,8389533737),(1606,230905831325756),(1607,20670554132),(1608,20670554153),(1609,245135098992517561557031370756),(1610,13135613063733839470612),(1611,486426147178225700),(1612,1333127614860410916),(1613,140754199847065),(1614,187481162661943),(1615,1751954682080706564),(1616,1896059428487593992),(1617,9298240003516235317372),(1618,66527702040617),(1619,8892389116449197318345),(1620,1387159818225623076),(1621,102770058307495982790811668),(1622,10257078803006511833106),(1623,210027525103663),(1624,2523181),(1625,208915598770235),(1626,33617994427942115373695103633691433075283809320964),(1627,1531271707766530077),(1628,1531399801005580317),(1629,1531271707766693965),(1630,21475229725),(1631,210014304919631),(1632,1531274456948449300),(1633,8121049170),(1634,1711436585125978189),(1635,463922444504809542),(1636,11474284689247691005977),(1637,2973806),(1638,1139531116543770772),(1639,544983389372465174),(1640,170427993546777),(1641,7018411948854286449054533474811925),(1642,229256563843149),(1643,14352066847730554765318),(1644,208922041360444),(1645,616566079247609641456335503534),(1646,9187564044323074261144),(1647,28186746972),(1648,68725651243028),(1649,68727597604889),(1650,115455736574465212638429190),(1651,136904701313193),(1652,20804984887),(1653,1540278906820091977),(1654,70729207950471510334210202),(1655,21475860528),(1656,50033617985574),(1657,20871700562),(1658,68725584355413),(1659,210564865777705),(1660,131404458803358),(1661,14647174186978827886626),(1662,8670825501388973662362),(1663,8781695141206178521257),(1664,1531292598890307604),(1665,1711436583985127484),(1666,140752388227165),(1667,136904768413865),(1668,101561870416186148748034056),(1669,229254751756307),(1670,175925887361063),(1671,169328817528867),(1672,69520245214845787197210774),(1673,3121473),(1674,9445732879216380444824),(1675,131954214576300),(1676,25635856415),(1677,8707921672962920112330),(1678,1540278907021344790),(1679,139104932954332),(1680,62129789821002),(1681,188022595969046),(1682,8892402629997261094961),(1683,25636331551),(1684,208915598630941),(1685,25503178877),(1686,8389492777),(1687,8389361705),(1688,1540287703517159497),(1689,20669898772),(1690,16980582632),(1691,382851053202513940),(1692,8892402627248079167657),(1693,28186746988),(1694,8892407134145973289120),(1695,1720437187243892823),(1696,117658147291287),(1697,208915598770221),(1698,1062978720179380399),(1699,382851053202513945),(1700,391859901724696601),(1701,20669816852),(1702,25301065757),(1703,210014103592991),(1704,1040455772025438319),(1705,103915862605979),(1706,210014103625815),(1707,995399983804268701),(1708,2292105426830165765949484571869188),(1709,169332106354748),(1710,23891640325),(1711,14463967755786193600518),(1712,1603350193397932105),(1713,8781695141208057569449),(1714,999917328870596767),(1715,1153054010657964233),(1716,1153060609002799291),(1717,16980517051),(1718,1085494518219399370),(1719,1040456323392266441),(1720,1153058409375260841),(1721,1071986469458690247),(1722,127557309112456),(1723,25636429871),(1724,207265190436932),(1725,64684320570944889677881480),(1726,53882177380434),(1727,6577414231),(1728,33249260510085932840034377),(1729,1711436585126027349),(1730,9187564044324886380741),(1731,195721459228708),(1732,71335294317890093100638404),(1733,21475729453),(1734,129207516233947),(1735,1387155418501120025),(1736,562997787881824281),(1737,15168397490),(1738,544986138285875268),(1739,69520245219352135603650710),(1740,136904768413849),(1741,12544348966810664149065),(1742,208915598581789),(1743,175928102060061),(1744,8389533790),(1745,195720317820963),(1746,4612194975768654815305),(1747,563009333223718953),(1748,8389492756),(1749,51681073487897),(1750,1441220607819079721),(1751,20670554148),(1752,9150409311109021220904),(1753,495231026451139551355619393590),(1754,131405465313438),(1755,574474002033287802400930152614),(1756,8855509136350269907053),(1757,169881123905621),(1758,9187514478338759835815),(1759,138551150084245),(1760,7010591510958326538409),(1761,195720318345284),(1762,1080966173539803194),(1763,102265856147493),(1764,563009333626634322),(1765,4058770141606545268804),(1766,4058770141606545367113),(1767,1612347497383649353),(1768,58830784749609),(1769,229256563884091),(1770,68726725263419),(1771,1071985919098437707),(1772,1004412131129745566),(1773,4058770141606411051078),(1774,196825936912487),(1775,97318457401512),(1776,68726725263452),(1777,4612194975768520499268),(1778,616566985904977267744600105112),(1779,9445818464106940571729),(1780,77380144848943669944123561),(1781,1477242805352472646),(1782,172631714652202),(1783,9187550532427431878822),(1784,210563859537958),(1785,14832804012),(1786,56629412683817),(1787,121508518387863),(1788,9335124487216131555484),(1789,16712081609),(1790,1085494517682479270),(1791,2089298664070889265111775794298884),(1792,170427993628707),(1793,33249260510084283572568137),(1794,145655974592827369775372087065332959723524),(1795,76473265944737115440373916),(1796,139101912670395),(1797,56630352240681),(1798,8486466136591399796795),(1799,1053959968133062742),(1800,1080990368768319574),(1801,136902688039081),(1802,4611956254197313224708),(1803,8744747601068144697516),(1804,8523224525002509721750),(1805,886435798775245876927977603158),(1806,117112082628756),(1807,72543740522151658934304928),(1808,72543740522151658665517205),(1809,103914654646424),(1810,131407411994782),(1811,12766061181414587195474),(1812,9445818463005819003055),(1813,77380107883396829176987808),(1814,633897843891530345502507335840),(1815,1071983720075550886),(1816,21475860512),(1817,1157547714076623044),(1818,7010591510958125162646),(1819,117112082825368),(1820,68726724976666),(1821,62129789820969),(1822,1153054010657808544),(1823,8117526774614707871804),(1824,990912328840552602),(1825,140751247286432),(1826,767553957074730637110783639556),(1827,58830785011785),(1828,1139540462862434491),(1829,1878054927059312663),(1830,1053968769125048378),(1831,1058466873409683663),(1832,1153043565096075436),(1833,8892402620649734488262),(1834,9298194941130742661188),(1835,9445818455309975986377),(1836,13135135749249117954116),(1837,15533212478831359664196),(1838,70730056608792437849260138),(1839,963886880972759098),(1840,1080981572541087827),(1841,10805797016),(1842,1716000112163782724),(1843,1117020816129368283),(1844,102265185853589),(1845,1080966173539754042),(1846,14131286924438918897724),(1847,1040455772025512107),(1848,1062978719843868847),(1849,72544183289048721295474772),(1850,122060556427461),(1851,138554573144173),(1852,122608030015637),(1853,9298239945237085274180),(1854,11585672273259821236250),(1855,1135043461647220856),(1856,1711499815500619836),(1857,14094475442),(1858,8117553798961385939130),(1859,1603410121479520324),(1860,131406606360750),(1861,8117553796212539736213),(1862,1135035764393869423),(1863,999917329071849630),(1864,999920078253867205),(1865,999920078253891786),(1866,1135039059976323196),(1867,1117024661466841208),(1868,8670969635271498784954),(1869,8191345281055881379998),(1870,1139539913106489500),(1871,614089292474669662483717759088),(1872,8707723493685574607012),(1873,8117553797862679724218),(1874,1720503715952754772),(1875,5030614531285236243209754665386087),(1876,1080980471285088340),(1877,1135024768069632083),(1878,196819494387719),(1879,11438116350465978597500),(1880,8707921672961711890605),(1881,2621457),(1882,1080963974516498486),(1883,8781636581767243186374),(1884,64685132263725575643144350),(1885,102265387188379),(1886,102767992790143508155433028),(1887,1062978719843958959),(1888,544982289659494429),(1889,544982289659494425),(1890,990909030104015001),(1891,1080992565912993898),(1892,131953878958192),(1893,1441203012076175389),(1894,1603335349655412804),(1895,68725785722939),(1896,1387235140342431803),(1897,8523251547150365376687),(1898,120410818715801),(1899,1040455772025528495),(1900,7584178217),(1901,8486340043503917629498),(1902,990912328102273183),(1903,14967070894),(1904,14131340999524714086468),(1905,63472726080060526395751056403349946372),(1906,138549740404773),(1907,1040455773703495846),(1908,1080995317913739438),(1909,1720507014756221022),(1910,579420622632206799567699222588),(1911,1017928977191518363),(1912,71938096854073946102120617),(1913,116559507521573),(1914,7822239234750920949799),(1915,28253315113),(1916,5192883713146032141911669723201693),(1917,614089594779925059286475153529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2232427,get4 s2232427 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2232427 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c76a8ea70cc9 0x10bc77d85430aca 0x3a7c54682a51722 0x2e4423986168ccb) (w 0x2a2c3b489be951b 0x26fe3d087a30082 0x8c54685430c36 0x228c2bf85190a36)) (q (w 0x2a3633280bd115a 0xf741878e851121 0x1e84545866913a6 0x170470488850c36) (w 0x15fc26480f31b12 0xf144d54e8588e6 0x18342b28157098a 0x15fc2398e850a86))) (q (q (w 0x1acc0ee824a8c1b 0x1e40af820d000e 0x1b544e68e7d050a 0x1e7c35f8a8b0cd2) (w 0x1f14433861b0f42 0x1e62bf84c90fc2 0x228c456860d1519 0x2e4405e85190cca)) (q (w 0x83605e8c6502bf 0x146c01189bf1451 0x151445181cd0a32 0x834456815f1152) (w 0x3824308415f817a 0xfbc256420d88fa 0x11f605e851901e6 0x256c30b89a71735)))) (q (q (q (w 0x1df43bd877f0daa 0x2e440798e670bce 0x1e92256c0bd0a32 0x26441ee871f09be) (w 0x26e44a985c110fe 0x17a43be847d1116 0x3cc0af84ad104a 0x304a23ec0bd18ca)) (q (w 0x11ac5df44ad8742 0x11ae18088d7007a 0x370c2e081711106 0x1cdc4a9813d122a) (w 0x1f0c3ef85e90efa 0x13242ff842f1016 0x5c41bd84ac827b 0x370c61185b113a6))) (q (q (w 0x1da447c89af122a 0x15fc3be87830e6e 0xcd409e85e7095b 0x11f42a1856501ee) (w 0x4f605e85191722 0x1704306cbeb1c81 0x23f418c466597ce 0x1c1434b86ed030e)) (q (w 0x5a410483a10796 0x16c475689d3139a 0xc401c89150b66 0x1da447c88d30056) (w 0x1e0c3bd84ad0e6e 0x28bc2f384c90efa 0x4f40e685430336 0x146428d833508fa))))) (q (q (q (q (w 0x5c42354031817a 0x254c39b8a5d09c6 0x32aa09ec5e90efa 0x254c044813d0bb2) (w 0x4f62f4877d1372 0x4f443f83070b81 0x200c2a185ff085e 0x3dc41287bf0fb6)) (q (w 0x11f428c815f0aca 0x28f45c88031017a 0x2f42f4877b12b6 0xa9470480788063) (w 0x3cc6c485230c2e 0x228c05e88ad0a32 0x4f65c884730062 0x1e643382a700f1))) (q (q (w 0x148c1f784a311ca 0x287c6998b9688d7 0x11f604489531372 0x8c432b89ff0cc5) (w 0x10744e685b30412 0x11f438c87430eca 0xf7450d83010afe 0x2214104c0890992)) (q (w 0x1f843e285ff085e 0x3dc2a1882b101e 0x29ca23ec8910aca 0x2fac1a58493137e) (w 0x11ac23e8be70b82 0x146409e85430ace 0x22b42bf815f1722 0x4f601888a3017a)))) (q (q (q (w 0x159423f88e30c25 0x2d641ab8d208697 0x5343738a2888d7 0x11ac44882090572) (w 0x1f843e285ff085e 0x1514451857f101e 0x2f409e88ad1152 0x20ac4428b9108e6)) (q (w 0x11cc332815f0062 0x53a018c15f1722 0x154428f40bd824e 0x57e04188d6827b) (w 0x346a104c3f30e4d 0x21aa235c4d906de 0x11f643f887b1586 0x11fe4358c7510d9))) (q (q (w 0x20d2256cb2f1079 0x23bc42a4519965e 0x1b9e2c388608a37 0x228a099c1331cd1) (w 0x287c449451b8a36 0x398438f4727910e 0x4dc0a080da91cb 0x23f615386a681b7)) (q (w 0x15e24d5c36d0e49 0x1a4c0a74579899e 0xefc1dd82f6935f 0x286e1c08ecc937f) (w 0xb8410381251241 0x248607d820785be 0x20fa517c1110095 0x2242539c85311de)))))) (q (q (q (q (q (w 0x1b5c1434a8d970e 0x2840418c5e96b3 0x57e045815e970f 0x1cec2bc80df1455) (w 0x176c33086db0ea6 0x11346fb84548ea7 0x2e460848b969457 0x21ca5cdc5851101)) (q (w 0x1d1437d4c138b0a 0x16144464c5f95aa 0x10941778a2a98eb 0x100a655c3ef0cfa) (w 0x4cc2064b919722 0xfac23784930b92 0x172617f8e588267 0x22045cd85491335))) (q (q (w 0x29ba4cdc88710b6 0x28a25c8c9531722 0x300c41b4a298f3e 0x20d457a8b2e9807) (w 0x346e3dc87f70faa 0x28426c4ca89106d 0x248c3c983c51a0a 0xbfc6c483dd0cd2)) (q (w 0x346c15684c90c56 0x11fc5a44d058a26 0x144c2888d051066 0xaec70a447f8992) (w 0x1f44682cdc71693 0x144c23f87b50fe2 0x1d0a23fc0311956 0x2a3c12e4d89938a)))) (q (q (q (w 0x11fe099847e951f 0x224c1ee8ee51521 0x144443c85131956 0x11fc44380310992) (w 0x2bd476841338266 0x200c3ed87bf10c2 0x4cc45280310a26 0x239436488ee8267)) (q (w 0x11fe624883f10a6 0x1d0c2a985511721 0xf7417f8ac31b96 0x9bc1118d9691cb) (w 0x3a641b78a2b0aea 0x4cc23883f309b2 0x3b246248ca29457 0x130a515c1331456))) (q (q (w 0xdbc1a284551d76 0x147423a83f30412 0xc451585f30266 0x1c9e393882c868b) (w 0x256c33489a71cc1 0x28ae50887930f1a 0x21e4449857f11c9 0x1f1c40988af110e)) (q (w 0x21e4472889295eb 0x1f1c40988af110e 0x31247308dc89723 0x12dc2fc4d978992) (w 0x10cc5084dc981ae 0x15fc4574b919722 0x2e442648a2b1bef 0x10bc1a285171956))))) (q (q (q (q (w 0xd1622b81330062 0x2e467648c491d29 0x21e44498df711c9 0x23963e38813115e) (w 0x145c655899b1b2e 0x39dc018842f1722 0xd161a284570266 0xdfc2328c110799)) (q (w 0x28ac491879f0ab6 0x132417f871f189e 0x202c4418e6110ea 0x2bd4624888f0f86) (w 0x11341778424879b 0x10bc1e6899b87de 0x4cc5c843cd8266 0x11c418683449457))) (q (q (w 0xc45158517079a 0x3a6c1758bf2868b 0xf361f5846f0b82 0x23c2103c169040d) (w 0xf341a248fb91f6 0x11940418c92868b 0xf746d28d9b0806 0x2e3c44584e302e2)) (q (w 0x145c4388cab05fe 0x1e4c020870f02c6 0x1efc018854f1966 0x4cc45088030fb6) (w 0x21fc1a288a510c2 0x2bcc41d4133868a 0x17041758e92868b 0xffa099c13308de)))) (q (q (q (w 0x189c61943cd8d22 0x2232099c0310266 0x29ca348c8371c76 0x20fc43288a116ee) (w 0x132417f83cc9457 0x2bd613c85fa95e7 0x248c27185771bcd 0x198447982ff1586)) (q (w 0x2d02491c3dd0992 0x30140f34bf387ba 0x79a608c089180b 0x19a40f34ad795ae) (w 0x2f7c49882869867 0x248e5de89229263 0x27fc4e78aeb1185 0x1c7c47c87a107ca))) (q (q (w 0x132436486cd0d96 0x18ac09985f49187 0x17542b185aa9927 0x15c6f28d978bae) (w 0x46434e815900b2 0x18ac1eb84c30976 0x38f406988108233 0x21c2069c62b07ae)) (q (w 0x222c41d88251a92 0x2d0e5a1887e9023 0x36444294d9b9926 0x1e4c659854f1052) (w 0x366c64983dd0cd2 0x37966498acb0992 0x2e462fd82751721 0x379664981331bca))))))) (q (q (q (q (q (q (w 0x20946f3c2ad1821 0x37943df87db1006 0x132423f4d9b9b36 0x366c649813315ea) (w 0x11fe6cd81331b32 0x192c6d68af51075 0x22842a78cb30f32 0x324c0998d9b08fe)) (q (w 0x366e735886088ff 0x214a23fcc9308fe 0x1f0c3ef880b15ae 0x324c0998b911892) (w 0x11fc1f78427012a 0x30844ce87289723 0x200c3ed861d0dce 0x1e344ad87ad1142))) (q (q (w 0x2e44450854f1966 0x11fc20a8c93085e 0x46223fcc931b36 0x34e31585fd01a6) (w 0x4661ee84c91245 0x229431580d310f2 0x2cfc5af40d39126 0x132409980d30dcf)) (q (w 0x221c44983dd114a 0x1d144e940d388fe 0x34a23fc8af1bee 0x9e42fb40d39956) (w 0x248e5e286cc8e53 0x436260810d08a1 0x2e5a475c08911d5 0xf943174b918702)))) (q (q (q (w 0x207c4788848978b 0x2b5438f4c9390f6 0x186c5bc873a9957 0x4cc69a80d296f3) (w 0xfe100803e81a7 0xd720eac05b03a9 0xfa4192435d86ea 0xdd61008e16864b)) (q (w 0x388206ac0d501ad 0xc5c4d940d7823a 0x1ea624e87a89367 0x357a6cdc0451df1) (w 0x545134d5f80c6 0x9167048244944f 0x32d2580c5df1601 0x2847224cb59aba))) (q (q (w 0xdd26d6c2590146 0xfc45634375807e 0x30e63138c389bcb 0x2452608c2bb1821) (w 0x22fa70ac55302e2 0x18742c8849f1366 0x1f142ad86590c36 0x1e8445187e1101e)) (q (w 0x263c1c28d9d0cd2 0xf74386878d0c0a 0x219c15388851122 0x132406988b101a6) (w 0x21da4d9c0d31146 0x11cc31481191ace 0x228c2a287528233 0x1d4e456847310ce))))) (q (q (q (q (w 0x4643a980791159 0x22141ee88a30266 0x13244d980d31122 0x1ca203cc0d31146) (w 0x8a45b041198a26 0x283c59788168ea7 0x145c6b849b3854e 0x9340b4808c96c3)) (q (w 0x1b4c477408d8496 0x1fe441f46d3965e 0x25fc36a89309ae3 0x375430e83850f3e) (w 0x1ee444382a71d9e 0xf5c4fc49318fee 0x18da4fcc62b0a22 0xa14128865b02ba))) (q (q (w 0x1b541f083f917be 0x1e7c35f866912fe 0x118c232861d0f42 0x1f5c4498ecf054e) (w 0x24c45f987fb0f76 0x385e03c8491085e 0x19a447883e50119 0x1e8442486bf0d96)) (q (w 0x2b8441a8623124a 0x21ec3dc87d51736 0x285c609861e811b 0x19ac38f866f0f3e) (w 0x318c3d04ae187ba 0x21b463a82ff0c46 0x157c0468c6715c2 0x45c07b82a50a86)))) (q (q (q (w 0x184c30782010592 0x324a046c62708e6 0x21aa570cb1d16c2 0x2fec41a8ae10df6) (w 0x1e9c3658a8b0c96 0x220c2bf86230f42 0x18843ae4ae190f6 0x29ca5b0cb1d16c2)) (q (w 0x2d844d98b4b0c42 0x1c7c35d86d10f3e 0x1886570870d0bb6 0x1afc539ca0f1041) (w 0x187c0b187a1163a 0x18841ee8e610afe 0x234715862715c2 0x2b9416481170236))) (q (q (w 0x183c3098201054a 0x124470b862708e6 0x2322046c079094a 0x27e42a1861f952a) (w 0x18864348e6b10d2 0x216450b871b1569 0x353c5da46218c42 0x256c2718e1513fe)) (q (w 0x1d9c3b180411516 0x21941e2857f0b62 0x1ed43e88c67098a 0x1d8e2a186270fe2) (w 0x216c2af8e4d1b99 0x27ac4324ab58a86 0x285c38e88f9156a 0x3dc08b876310b2)))))) (q (q (q (q (q (w 0x183c30982010592 0x216c31084730c4e 0x23442e805d040a 0x1e425284a70922) (w 0x21fc5f9888a811b 0x23603c8491011a 0x285a310ca2704ad 0x1acc0f04763928a)) (q (w 0x1b545ef8ded0cbe 0x118c232879f12fe 0x8147678dd50c3a 0x1efc401805d114a) (w 0x124421789310992 0x2b52498c4a5094e 0x2bec71549eb80d2 0x1e8435f8a0f104a))) (q (q (w 0x132443f861d02c6 0x2b94164811713d6 0x298c30782a50402 0x124449884730c4e) (w 0x13244304931894a 0x1e603c808d1262 0xf2a046c2731c69 0x215a498c5b70aa2)) (q (w 0x317c43549eb9d6a 0x289e43d887f1736 0x9c255ac4d91b25 0x2b86121826b1b7a) (w 0x2bd258ec36f0225 0x8343074b618a2e 0x2ed611685b2841b 0x321a5f9cc550ff1)))) (q (q (q (w 0xc0c375803d0572 0x8cc264804109ce 0x15fc5f985530aa2 0x212477a82568607) (w 0x18863108c328dd7 0x195c00f816b0349 0x8b4172416b8c9e 0x220476c883498ab)) (q (w 0x8841364c5f9106 0xd2e1a5820c98c7 0xb3a633c3970619 0x310c22a42cf8402) (w 0x214c71d882e9887 0x1b441e4c7590a2 0x1f3446b4d93913e 0x29dc27287911706))) (q (q (w 0x1afc02089870a8a 0x3acc3d187690f42 0x364c68587a70c96 0x31d456a8eeb0f3e) (w 0xb446e04987839a 0xbb41a84c758486 0x22bc71d884286a3 0x1b44224d939156)) (q (w 0x28447464dbd9062 0xbbc6214dc18c36 0x310e1f78425084e 0x1726eac089018d) (w 0xbfc72a4e17815e 0x211a710c88710f2 0x21c4609883300da 0x1dae178876a80db))))) (q (q (q (q (w 0x9c2523ca470541 0x144c57a4e2b8bbe 0x2eb65d688a49c6b 0x38ee11c818d0375) (w 0x2b413b8c6316b9 0x1cec103828498c7 0x20b2103c24b03c6 0x201c46f4e3d8f4a)) (q (w 0x12ea46fc7c10fba 0x298c1068e090726 0x2b7a106c62708e6 0x90c1698c5d0d3a) (w 0x16458e4e4181e2 0x23944524b1d80ae 0x39164f5884e91cb 0xb82726cb3f0c35))) (q (q (w 0x23243984e599a32 0x1e843cf8a8b12fe 0x2ad2398c1cd0c36 0x14746cc4e678486) (w 0x3a16318861a9cd3 0xcca398ce770e61 0xc342ba8209137e 0x13641b78d8d08e2)) (q (w 0x1cc6106873107e6 0x363434e803f1d61 0x391c45549bf86de 0x391e44988a510f2) (w 0x3a4e4128c491051 0x212a565cacb1115 0x18c477541d383a6 0x3a6e35d824a9d33)))) (q (q (q (w 0x204274fc6270695 0x5dc62f8e5d0fea 0x114c14682711d72 0x90c25384a507e6) (w 0x38241c687810922 0x189c309860f1696 0x2392753ce670e62 0x3a9c5a18e771d32)) (q (w 0x1cc4248842f1cce 0x132446588a09d4f 0x1e7c1ee897f0cd2 0x2d0c30e8acb0f42) (w 0x10bc472cb4311ca 0x3ad639884911d3e 0x3ae664d851d0be9 0x21b44238a6d1039))) (q (q (w 0x104776875d183a 0x1e84775436b86d6 0x184c1528eb906d6 0x124475a8ea70c4e) (w 0x3a64723436b8e62 0x124475a836b1cee 0x11cc472436b8e62 0x1cc4248842f06d6)) (q (w 0x1db21b5c5e500f2 0x18ac55347318396 0x2396475882c8ebb 0xdaa536c893110e) (w 0xbfc37b4e478eba 0x1ecc42381e7062a 0x212442787ed0f9e 0x95a37bc84b10ae)))))))) (q (q (q (q (q (q (q (w 0x5d274cc71f0d92 0x2c742d541ff83fe 0x24ac1b54ea780b2 0x210c6a4882c9d6b) (w 0x3526449888710f2 0x3904688c0b31a21 0x3aee31582431696 0x96436487370b91)) (q (w 0x130c04a83c50dee 0x38843158155028e 0x1bde6b58b1d01e2 0x1bdc766c27b0bf1) (w 0x18ac58e806d144e 0x391c1b58edf1d76 0x366e6cd8b188def 0x74c1ee8a491115))) (q (q (w 0x1cd462789191806 0x394c18785c905fe 0x12ec56a844b00ba 0x15cc1678b15053e) (w 0x150c6cd806d144e 0x388476f862b0ba6 0x74c1e8805c83a7 0xbfc72d8cde83a7)) (q (w 0x1b451384bb08ae 0x172c0fc81ef129e 0x1bdc0e9823d03f6 0x3ad43158ebb1c42) (w 0xdac6b58e471dbe 0x90c5a58d1083a7 0x25cc5378e1a8def 0x172439a873d1232)))) (q (q (q (w 0x165c0368a2705fe 0x115c37b8e2100ba 0x15dc2e18ea70976 0x3b7c75a862b03a6) (w 0x74e1b58d6b1c8e 0x112472982f10e71 0x56415084bd0896 0x15cc58a82cf02b3)) (q (w 0x18ac5a582431b36 0xb3e1e88d6b1c82 0x7e402281ef02b1 0xf4416785d3047a) (w 0x90c5a58e4100ba 0x3c456f41598c56 0x8f626c853a83df 0x1e846e042cf839e))) (q (q (w 0x289c17f8e5b0f26 0x115c34e82cf00da 0x74c16d85c703de 0x3b7c75a81591c42) (w 0x130c723836b1ad6 0x18ac0ac82db026e 0x74c1b58e471dbe 0x43423a8d1482b3)) (q (w 0x2d2c720805d0776 0x3ad40ac85c30c56 0x130a086c36b1dbe 0x170c08682db026e) (w 0x3ad431581d302b2 0x34ea086c36b1dbe 0x289c0acc2ff1cb6 0x90c0cc41d380da))))) (q (q (q (q (w 0x174c113803f0536 0x12ec34e81cb046e 0x24343a141ef8c56 0x21b4609887309ee) (w 0x1042e4423790e2 0x21fc5cd847c859f 0x181c3c98a8b059e 0x11341528457046e)) (q (w 0x5dc10d82f50536 0x2cc1f982710e72 0x18ac1218b4b1a92 0x35ac08680571c8e) (w 0x664113423786d6 0xb3c3c98d2b0e62 0x8dc710806d144e 0x7bc2e583490412))) (q (q (w 0xccc723836b1ad6 0x66675a810d00b6 0x38a42a18d9b03a5 0xccc10441d385a2) (w 0x1f740f341ef80b6 0x1b8c2a48eb30f82 0x1b451382cf02b2 0x38840e9834903de)) (q (w 0x18ac75a819905a2 0x434723836b1ad6 0x9c46a082a282b3 0x8220ccc2431696) (w 0x361410441d3861a 0xb3c3d041ef848e 0x38840368a270c3a 0x1fd4408887e844f)))) (q (q (q (w 0x1e0413881771cba 0xdac31582431696 0x7bc11384911c8e 0xdac6b5862b0bea) (w 0x43402d83331c8e 0x18720f7c1590922 0x91c0e942279606 0x1b42e48a2683a7)) (q (w 0x10402d833303a6 0x3884495861d0f42 0x56424881ef05a2 0x434723836b1ad6) (w 0xb3c3d0861a82b3 0x664710806d144e 0x166410f82250446 0x35ac31581590aee))) (q (q (w 0x4360868e4706d6 0x1e20acce8d1b01 0x2c72086c5e5021a 0x65c1344199894e) (w 0x65e709824304ee 0x2b820e9cedf0419 0x65e0cb8e410166 0x364c58083451141)) (q (w 0x1ce473b81cd03df 0x5dc10d83f3156a 0x2d2c13b862704d2 0xf4c09c42378486) (w 0x11cc30982c71c12 0x86c0f742478c4e 0xfcc138873902ee 0x399c73b8e130486)))))) (q (q (q (q (q (w 0x91c73381cd0166 0x384c0cb8057046e 0x150c4f240b3821a 0x15dc0e782030c36) (w 0x2c7c4df84570d3a 0x5cc18f84d91b1a 0x66402e83cf094a 0x2cfc51e41978482)) (q (w 0xf740cb81ef95aa 0x2d0c5b08ca31596 0x65e059810d03a6 0x229439384c91009) (w 0x3a4c56c860283a7 0x74c11bce451596 0x1a7417c8eb10a86 0x13646c6820908ae))) (q (q (w 0x43412380b3063e 0x66402e836d094a 0x12dc56f4199832e 0x3c405a81470bea) (w 0x13cc75b41d3894e 0x74c02e83cf063e 0x65c05981990b46 0x36445654199821a)) (q (w 0x66428b8ca31d26 0x65c1238b431c8a 0x39ca0cbc0b3021a 0xd2c57d8491130e) (w 0x2cc0868627041a 0x35d425c8d7a8333 0x145c011872904f2 0x363401f88da83a7)))) (q (q (q (w 0x15dc506420983a2 0x2aac2a084570a86 0xa6c2ef836f1b1a 0x2b3a104c1d10412) (w 0x906651861d1b42 0x904248820903dd 0x74c6518acb07ba 0x2cc08681991686)) (q (w 0x3a4a0ccc19700ae 0x39145a18a6d11d6 0x2ae447842099596 0x150c11b882d0e4e) (w 0xa6c6c68aab08ae 0x39145658209054a 0x91c0cb81d10166 0x20b211bc10d0332))) (q (q (w 0x25fc2a18a791192 0x1e843cf88db0e36 0x74411b84910c3a 0x391456583dd032e) (w 0x66408682471686 0x2b2c1ee81ef0166 0x4340cc82471686 0x22bc5f988428167)) (q (w 0x7347428197914a 0x7be73381999cee 0x4347098b4b0c4e 0x8dc12381ee846f) (w 0x74a0f7c10d1c26 0x74e011827901b6 0x254c3938b911d79 0x23c415c82b70d92))))) (q (q (q (q (w 0x204c42b882d14da 0x1e7a11bc8930f8e 0x822151ca3d0c86 0x10bc12382370576) (w 0xb6a104c1ef021a 0x30ca123c491163a 0x153c40587df0f86 0xb3e2a18e71098e)) (q (w 0x92c264816f1075 0xaec3c986bf0cd2 0x90412382cf1192 0x2d0c6518acb07ba) (w 0x7bc10481d31d3e 0x114a120c10d0166 0x3824146838d07e6 0x189c23986130c1e))) (q (q (w 0x8240e982410332 0x2ce08680b303de 0x22bc4218ed91155 0x4346fd80b28333) (w 0x436749882c8167 0x1e62f280b300f1 0x2ce43c8ddb1149 0x15042a185771d0a)) (q (w 0x2d0c187876b11b6 0x266c34e8305041a 0x34c1f7842505de 0x2ca0e9c0790946) (w 0x39dc5a182a31d1a 0xc3c4cd845703a6 0x34c10683ef084a 0x432059c0790946)))) (q (q (q (w 0xc84059410d941e 0x1e425183ef084a 0x109417886468167 0x178a0e9c4a307de) (w 0x171c2e582f1184a 0x74c62180cd0986 0x144c34e8455060a 0x17d42fc899b05de)) (q (w 0xfbc21384250c56 0x128c06980b30946 0x11c45f4407980f2 0x9d463a40b38092) (w 0x331a069c05d019b 0xefc27f41d3862a 0xedc27d41ef89fa 0x36d427d42098776))) (q (q (w 0x15ec440424189fe 0xa362d38cda848f 0xa8e286818f09fd 0x13fc27d82230b4d) (w 0xb3e19688c48447 0x3c4182c2ef0481 0x14ba18fc44d089e 0x15ec69043219996)) (q (w 0xd1611285a68667 0x904110890709f9 0x132c2bd83208693 0x1742d085748643) (w 0xfcc0598b1d06de 0x12f2059c20d00f2 0x39b430d43438686 0xdae58d87a08697))))))) (q (q (q (q (q (q (w 0xbfc43a857b10e5 0x80a1c6ce8718be 0x63c2b681731dde 0xede0e58057042a) (w 0x3722224c0571ddd 0x29b442b444b84f2 0xaec11b44b7902a 0x5cc05b844b096e)) (q (w 0x112414d82030486 0x72c22b83f3085e 0x13f410c85770d3a 0xedc106856d00f2) (w 0x115404980570692 0xbbc23a869d0226 0xfcc111832f063e 0x24e059820d00f2))) (q (q (w 0x1e4c020838d0695 0x240c22b81990c0e 0x143415285e30486 0x1e40598e770a16) (w 0x3a8414f40b7841a 0xbbc34e828d0396 0x8342b68455089e 0x3b5a089c50d02e6)) (q (w 0x1db4226820305de 0x8a43258cee8397 0x1a7430182030f32 0xa6402e81cb08ae) (w 0x90c0cc811301e2 0x15b473b80b70bc6 0x2cc049850d02e6 0x24e1f9820d00f2)))) (q (q (q (w 0x2ce0e785630a75 0x24e03c892d0125 0x26ac1f9869d0899 0x17ea05bc36d0b3e) (w 0x44e18683530356 0x364c73b8e650c05 0xbe42bb83b50226 0x11c419682f709f6)) (q (w 0x7bc104844d08ae 0x1e404983f3016e 0x3cc1674113841a 0x2dc10681130ada) (w 0x2de03c809307e6 0x220a089c3310849 0x351c43a41ab848e 0x39840e5c829107e))) (q (q (w 0x7ec728420d9106 0x166c1e885d50b9a 0x24c05b85050c56 0x24e03c84d700f2) (w 0x14341f987390329 0x3b9c1de83c109f6 0x16e049807900b6 0x17ec13c861f046d)) (q (w 0x39dc2518491085e 0x87c27e40b78126 0x12cc2fa41fb8436 0x86410a84fc843f) (w 0x17406680b6842b 0x2de04984a700b6 0x3bc025821f0735 0x115c15284530406))))) (q (q (q (q (w 0x2a540cc86031d02 0x15b473b80930922 0xbbc10a80b702e6 0x90402e81fb05d2) (w 0x1e402d8093094e 0x7441b7854080b7 0x3b7c02d80b78b42 0x232202dc0790126)) (q (w 0x12440cc8a951cee 0x24c03c805b0a1a 0x16c05b8ede80b7 0x16e1f980790126) (w 0x38246a9836308a5 0x178c313847314c6 0x223c730841a816f 0x24c25380b6819b))) (q (q (w 0x13ea02dc3f300b6 0x16a049c3bd0782 0x186202dc079125a 0x24b403c40b7953a) (w 0x17ec067802482e7 0x177419483510852 0x1e426b805a819f 0x7ee2d0854080b7)) (q (w 0xc1210ac50d1a0d 0x364440d42098412 0x2bc210cc85b108a 0x8de0c882751b6e) (w 0x2922123c5a11ac5 0xc540c0809f18ee 0xb3e28b85f4851b 0x2182182cc6f0e8d)))) (q (q (q (w 0x267c718431f9da2 0x5bc6c4434984b2 0x18221a5c4c91492 0x33821a8c2bb13ae) (w 0x30dc43443638576 0xbbc033438d9086 0x22a42a488b08737 0x22bc5b288aa876f)) (q (w 0x112665288428837 0x30c2225cc710c25 0x35e42f3445595de 0x12ee39d8860896f) (w 0x2172261cbc50e3d 0x6d2279c8591586 0x274445241b584fa 0x13de11c8ef084fb))) (q (q (w 0x6da2b1cb9f0fd1 0x115430745738046 0x287443a44558c26 0x168e2878cfe8aeb) (w 0x21646e384cb14d1 0x143412345c790c6 0x132c32445c989aa 0x175615486588b97)) (q (w 0x356432c82a905bd 0xbfc43b42a99d66 0x191e17f89f48c13 0x1f5a37bca3514b9) (w 0x1c9e00b8013199e 0x5c0098d1d0fad 0x16c465d8d588e53 0x1cc661189990b66)))))) (q (q (q (q (q (w 0x196c31b80a104b1 0x1db636a873a8ed7 0x1e0638f89ed04ad 0x8cc0be8bf105c9) (w 0x15562aa8cc48feb 0x2fc2402c3c51179 0x307207cc12501f2 0x182444241258082)) (q (w 0x49e09382589023 0x359a40ac57b16c9 0x1b2c0f348c58c52 0x1e62486c8f11207) (w 0xaec50881e7033a 0x183c1c984c4833b 0x196c5b88bce8727 0x290c50d82c30e3e))) (q (q (w 0x29844bf84cb142a 0x246639b8d8702d2 0x22224a7c07f049d 0xbda4c3c3df07ba) (w 0x21724cdc5df0bc2 0x143411b499f9c72 0x14342fb423789aa 0x26fe15d8c049357)) (q (w 0x184430782c515cd 0x2b9a4f2c62713af 0x123a2b3c6130ace 0xfa471b448f8aa2) (w 0x2856174896493db 0x2ee4513c0b10286 0x326c13a89ed14db 0x2ee253cc3e90bf2)))) (q (q (q (w 0x9644294a9587d2 0x27b45138a94953b 0x2aae0a180b0944f 0x2ae61538b8b1449) (w 0x2aae2148aab0849 0x2dcc12c4ad987d2 0x256c37186cb0c3a 0x189c53c4adf8dbe)) (q (w 0x2b86558861c94f3 0xa72225c4830895 0x224a580cc5d1b7e 0x261c57b499f933e) (w 0x2c0e17f887895ef 0x222258acd010806 0x152444b4b1d8eee 0x2cb442b4b1f913a))) (q (q (w 0x2bdc4c3887a965b 0x348c4a2861a95ef 0xaae15585d496cb 0x136a2eacb1b1919) (w 0x309c0254b8b87be 0x47c26c839505d6 0xfb4206411f807e 0xefe1df83529723)) (q (w 0xae460788dd049d 0x5e402086bf056e 0x18744d187a1190e 0x90246ec23302de) (w 0x28425cfc4230286 0x120457e4bb993aa 0x2bf62488ae08903 0x6c0d04bc5812a))))) (q (q (q (q (w 0x1140e78df897d3 0x300e241840c97e3 0x1a2602c51118d1 0xf7c3864c138906) (w 0x2aee1f18aba984b 0x309e1f18495157d 0x1fc600807b0d85 0x1ee1f180e70132)) (q (w 0x125c04e876d0261 0x23c203fc0e50296 0x238c2b34131947e 0xf5c28a8352892f) (w 0x125e24b89d686a7 0xd522b3c54510e5 0xe5c2d243558046 0x10222d2c409081a))) (q (q (w 0xbd4470476d872e 0x170c2fa42f58a7a 0x26cc23e45c38c4e 0x1d0c362831f09e6) (w 0x98c4bd871f0bb6 0xbcc12285e304ee 0x144428984d90a7e 0x120c24b85c31b2e)) (q (w 0x166402e85950aee 0x7e40f982f50b2e 0x121c244861115ce 0x7e6313855f00d2) (w 0x25ec2e181351589 0x120c1ed8af70956 0x165c02e81f908e6 0x18440f982f50b32)))) (q (q (q (w 0x1a42af848915ce 0x2cbc41c41f98c4e 0x92c4d98ef2848b 0x122457642f3854e) (w 0x132461242f58c26 0xb3c05c8ecc88fb 0x11f443844878c4e 0x17643f5448990de)) (q (w 0x1ff422b84030c1e 0x1e424444f385fe 0x13cc2fc827b0a1a 0x22469a80b907ea) (w 0x25cc35d86c111e6 0xbd41528a0f0d86 0x1fca243c4870c4e 0x1f943f4880f15f6))) (q (q (w 0x20f413a88508913 0x16a624a85a889e7 0x258a2e1c3df1c05 0x300c204807d05f2) (w 0x58a3f5c16f0906 0x1f3a470c5050a1a 0x96e009801504b6 0x258e64089451a45)) (q (w 0x9621a9c02306a5 0x256c469861d0832 0x13fc0bb8a408833 0x15cc0da49b38aee) (w 0x28fe26a8bc0836b 0x10b2562c4951139 0x166c02e4afb9856 0x25844b3459d8b3a))))))))) (q (q (q (q (q (q (q (q (w 0x2f06044816f0f4a 0x30960c88509147d 0x15862b083d50b99 0x169a618c57b1159) (w 0x9020f7c4fd03de 0x15ec4134c378126 0x317e242840c9887 0x2e7e2148b9f0849)) (q (w 0x135c19784250952 0xc8c183834c98d3 0x27564ea8d0098df 0x312c31b4c8d9b06) (w 0x331e2bf8d54998b 0xa724a2c9451a61 0x31244384ccb99da 0x2592667c87510f2))) (q (q (w 0x35a2049c3310126 0x122e70486250916 0x363a66dc2d119f9 0x24fc4584cdf8576) (w 0x283422b8d3c99db 0x4dc0a285770a86 0x33f62cc859700ba 0x1b1e3fc86c711dd)) (q (w 0x16f467e85f519d9 0x16ee2af85770b76 0x16f63bb8c591099 0x1dde26484cd0311) (w 0x9c2339c6730c05 0x2d2a09ac137026a 0x166402e4ced8c4e 0x18ac49245978b2e)))) (q (q (q (w 0x1b6634786d88b33 0xd3a67ec50d15e9 0x1b642204cff8032 0x320444746d98516) (w 0x20f2688c8991a0f 0x126c1ae4d158a92 0x71c359870100aa 0xf045cf41c78752)) (q (w 0xd762858329118e 0xc7a1d4ca93105d 0x2252380c6bf17f2 0x172549c88b092a) (w 0x20da4fdc59d13f6 0x347641e88331b9e 0x20ba690c6250be9 0x122c5014d3b92fa))) (q (q (w 0x27a4601448b8c4a 0x17e24f4ca030906 0x3484289827b0c4a 0x18943cd80789407) (w 0x21fa3cdcd210a0a 0x34f642d88351c16 0x21644198e0b10e1 0x358e706885c9a93)) (q (w 0x2eac1078ceb117d 0x39c1428a89135a 0x12ec15386bb01ca 0x1f6c44a883b063e) (w 0x3b6c0e987bf1006 0x14446a48d3d05fe 0x1e8431186d71ac6 0x14143cd8af70e02))))) (q (q (q (q (w 0x12ee6b58d210a26 0x198647c84c90cc1 0x19841f1824510bd 0x74a330c7431372) (w 0x1324524883907c6 0x12ec2458661062a 0x74e69085130f36 0x211442683e31c15)) (q (w 0x1e6c28981d3105e 0x74e25d848b1a42 0x157c29f84571c4d 0x131c56a81bf00d2) (w 0x1eb4374870d050a 0xc7c1f182a70d76 0x18940e98861112a 0x3484282879b0a26))) (q (q (w 0x222a0e9c4bb0916 0x217442588370da6 0x3484282851303a6 0x33ca0e9c4bb0916) (w 0x21bc43884af07c6 0x141428981d310da 0x74e3cd8d210a22 0x150c4dc8a710c21)) (q (w 0x60412b86c70d92 0x20cc423887102de 0x68419b894c895f 0x13240c08a4902de) (w 0x23e44c686c90e6e 0x7e42fc44bb8d9a 0x12ec3118585107a 0x132469085130c4a)))) (q (q (q (w 0x1fe2330c6cb0f42 0x198441783a913b2 0x144c2828511095e 0x26e439b86251a42) (w 0x377421443a98d92 0x250c3d083db1516 0x7e441e858515f2 0x96447780950bf2)) (q (w 0x74c69085130c4a 0x115c49c86ea83a7 0x13243128d690916 0x20bc0b7879b109a) (w 0x2112330cd210a26 0x12bc0e986611a76 0x348428985050a22 0x74e1d484c90c4a))) (q (q (w 0x18ec13d86791959 0x105470082590bf2 0x35ac4be88608753 0x144c28281d31076) (w 0xa3444a41d39a42 0x21bc41c8823109a 0x23ba146c5d907c6 0x20dc44584af8976)) (q (w 0x289c31dc86d1096 0x1414289879b051a 0x30ba146cd210a22 0x124448889650196) (w 0x198631285f903a6 0x213444a84170695 0x18ec1f181d31072 0x144c282828d0cc2)))))) (q (q (q (q (q (w 0xf6c3cd8d210a22 0x20dc3f5888a851b 0x1fac44a434b87b6 0x144c1a583e31072) (w 0xf6c3cd8d210a0a 0x2a541318e828697 0x2d2c20bc9ed0bf2 0xa341a583db0c4a)) (q (w 0x207c1ef8822851b 0x20e41ef88348697 0x21bc1ef886a8d8f 0x22541ef887e8da7) (w 0x13445a7873a8fd7 0x23e43d68b470a96 0x1aec4408b9b11e6 0xbcc16681f90d82))) (q (q (w 0x21f46b5885b0bf2 0x17643dc87f70faa 0x18945a585050fd6 0x144c3cd828d0d8e) (w 0x25843d241f99a42 0x17640b781f9122e 0x144436985130d8e 0x18945a5834b1a42)) (q (w 0x1baa0fcc79b051a 0x212436382cd8976 0x1fac28886d30a26 0x3484282879b051a) (w 0x12ec12b47ad83f2 0xf7c257884c9273 0x1b4c3f581f90f5a 0x1414289828d0d8e)))) (q (q (q (w 0x7e63cd8d210a22 0x20e442684af1129 0x95c0958eda851b 0x176c36886db1ad6) (w 0x12bc3d887e90932 0x132417f850503f2 0x3b6a257cd210a26 0x12bc4178d6b1c16)) (q (w 0x14140fc851305fe 0x1e6c14681d31a42 0x12be69085130a0a 0xa1c46980e70751) (w 0xc7c15386d70d76 0x35ac24d8edb0e02 0x1f6c427883b05fe 0x7e431284af0f7e))) (q (q (w 0x14143cd828d03a6 0x358a1d4cd210a26 0xa341d48d6b092a 0x3484282851303a6) (w 0x29d21d4c1f90f36 0x1cf46b4897308ae 0x5bc705894d1036 0xea45a582ff1a8e)) (q (w 0x2f92257c1f90c4a 0x132425788170112 0x18941d48b4b05fe 0x12be69081f90a26) (w 0x1b4e41d8d471049 0x12bc41c8d471045 0x348428285130da6 0xea45a581f90f36))))) (q (q (q (q (w 0x35ac6a443a98c4a 0xea428281f90a26 0x35221d4cd210a22 0x141428881f90a26) (w 0x2e8440b44af9a42 0x1e6c54981d28da7 0x1982380cd210a0a 0x1c04330ca0307d2)) (q (w 0xea4690850510fe 0x20d416688488e03 0x3484288851310d6 0xa32166c7010752) (w 0x14143cd863b092a 0x144c288866103a6 0x122c6a482cd1a42 0x14442898505059a))) (q (q (w 0x13ca0e9c1f91a42 0x17e456a85a91c16 0x74c12a848300d2 0x12bc6b183150c4a) (w 0x3484289850503f2 0x2eac1158698851b 0x1ec0d08b2b099a 0x1b14153898d0bb6)) (q (w 0x3b4400d816f0d82 0x1efc3ed883b104a 0x14142898d63051a 0x2d2c12a81f91a42) (w 0xa36257862503a6 0xa3441c8e0b1129 0x1e6c69085050a26 0x14142898d3d03f2)))) (q (q (q (w 0xa361d481f91a42 0x157c5958753067d 0x218c2bb86a10de6 0x12542d48ab30aae) (w 0xc543da87d10fe2 0x2d2c40d8dc70036 0x217c430885d0992 0x1894257828d1062)) (q (w 0x1e6c69085050a26 0xa366b581d303f2 0x144c69e83e9082d 0xea40fc8d210a0a) (w 0x18940e9828d1696 0x7e661c81d39ad6 0x8745f782ef03f5 0xd6c70241fb89aa))) (q (q (w 0x169c02c8212851b 0x38b425f42139dd2 0x189c5738613022e 0x14342fa42cd83a6) (w 0xaec0448ce08753 0x17d466e85f8882f 0x21e46a388428917 0x2d7c45244af910e)) (q (w 0x16a6315851c8aaf 0x2752257c4af1059 0xa9464346258112 0x189c64d463b85ea) (w 0x74c67688528cc3 0x20fc6e888a68d33 0x2d8475c46a183a6 0x1d4e182805a8e03))))))) (q (q (q (q (q (q (w 0x189c568479b8c4e 0x135c10447ad8f36 0x8261dd85a700ae 0xe6a1ddc32f00cd) (w 0x189c22a42098412 0xe6e0e987ad00b6 0xe6a22acae110a5 0x644109439b88e6)) (q (w 0xcbc1dd82a309fe 0x1e2109c4d70a1a 0x232475742a3842a 0x1e843cf86cb12fe) (w 0xe6c73b85770c36 0x169e03c82130546 0x37c4cf8e390431 0xb2c101869d08a2))) (q (q (w 0x16c1cd81a70352 0x6a615d8aa2834f 0x5960b282039192 0x8a44648d1319dd) (w 0x69c0138165037a 0xc8c0c78edf03ae 0x169c6f7805b00ce 0x82410982a309ae)) (q (w 0x39dc2b680790a1a 0x15ec52041658736 0x59445588af10ae 0x135c6f781770736) (w 0x59603c82a30b4e 0x5920d3c0891b51 0x7dc0ba416582e6 0x9c0decc411402)))) (q (q (q (w 0x75e286827518fe 0x271a104c50d1255 0x339c03c421386ba 0x18320b2c16504f2) (w 0xd765f385c108de 0x18360b285a799fa 0x6f628682750379 0x2586248830f12c9)) (q (w 0x11bc2518af517e9 0xd7613c835c933f 0x295a4eac1650bf6 0x27524b0caf912c2) (w 0x5941cd856d0786 0x276671a89ec93ab 0x18ac2fe835d02c9 0x84a1aec9d50a26))) (q (q (w 0x33e28580cf07e2 0x280e1f8832f1169 0x142c19489b3138d 0x26fc22b8bc89367) (w 0xcbc5cf4a279422 0x124404a845494e3 0xfc419784250852 0x135c1094a759406)) (q (w 0x5bc52c4aa38a16 0x5bc3868e9a94b3 0x25a64b48b7e9567 0x2962595c16f1691) (w 0x229c5a3c3e30996 0x279424b88990a86 0xc1444c4b9b8ea6 0x127467580cd07c6))))) (q (q (q (q (w 0x18dc0be86670622 0x380412b8a310142 0x1aec46989ad153a 0x2d24457888f165e) (w 0x1f7c405885302de 0x21d45cd88650f86 0x5bc5a488af169a 0x1f0c2fc8279107e)) (q (w 0x29d4447880b0fbe 0x33f476440cd9696 0xfd422d889900b6 0x2e6e31388ae953b) (w 0xf7406683ff153a 0x33254eca75111e 0x3744df4ba18c4e 0x9e41aa80230972))) (q (q (w 0x33d444c805b1d92 0xbfc43a8ba1115e 0x1f0c1fa8a9d05f2 0x29d4447880b0fbe) (w 0x1f44df40dd819a 0x1f7c3e18be706ab 0x1e243c54a9d9016 0x18725d0c2430baa)) (q (w 0x226424a8ba1159e 0x29d444782bb153a 0x33f441f816f1d92 0x3744418a759736) (w 0x29d406640dd819a 0x1e2c26a88d094eb 0x340c44c805b10ca 0x1e4c46482bb0a86)))) (q (q (q (w 0x189c4578a751106 0x33606e870f019a 0x376309848d15d9 0xb144718ae90c1d) (w 0x1af4117448d81ba 0x7c4e4422f96b6 0x196c5b78653122a 0x68235ec80b0f86)) (q (w 0x2634187839119fe 0x1b0448d8e090c1e 0x2e0c0458aed0aca 0x220c18086bd01ee) (w 0x132419a8523091a 0x37d417c88af02de 0x28ac3508181045e 0x228405c8b4b10a6))) (q (q (w 0x22bc5b0883f019a 0x2262117c8af0c4e 0x1f0c59541338266 0x8bc41f880b0fbe) (w 0xe464818256845f 0x682117cb61045d 0x13245b546a18302 0xfa47198b668d7b)) (q (w 0x3b3c39c8e6a91a3 0x12541f6840908ae 0x226426c88d1111e 0x3ae445788a10b82) (w 0x2262481c22f019a 0xfa41f5888f1afa 0x33445084c907b6 0x28ae2648d7e9393)))))) (q (q (q (q (q (w 0x28ac22b8ea31131 0x29d645088651d9e 0x29d424884950265 0x29d60568a948267) (w 0x223c26c87390265 0x272445782eb14ea 0x4ce06682770bf6 0x4cc73b81cd1b95)) (q (w 0x223c17c88751142 0x1a64066822f14ea 0x240c453413384aa 0x34443d08a8b14ae) (w 0x10540998ced0b82 0x21d406688a1062a 0x23444474699845e 0x4ce0998b4b0d32))) (q (q (w 0x1d1c4478d7f1131 0x115c1b188af14f2 0x2284264840f00fa 0x1a664e48409019a) (w 0x604117893910e9 0x214c06688a1107e 0x109234cc6990266 0x25422a849105d2)) (q (w 0x223a22ac3e9152a 0x33445084551456 0x22ba099c6990266 0x2f9c03e89bf0f5a) (w 0x115640587df0f86 0x2d9a099c1331132 0x223c248869987e2 0x1e344ad8cf50c3a)))) (q (q (q (w 0x1e4c365862110a6 0xf7c450845b1422 0x220c06680791132 0x202c45787df0266) (w 0x1d8c64041338f86 0x8bc75c4747892a 0x4ce0998627019a 0x176430183f709c5)) (q (w 0x1742cf89fc845f 0x1d8e1ee88ce87ef 0x24fa123c24707ed 0x25406c43f79bee) (w 0x304444140d980fa 0x202c45781331052 0x224a467c7c30fbe 0x215c757882d1992))) (q (q (w 0x20a2468caf7113a 0x309c44949038266 0x22bc452889d10f2 0x11641bd89769273) (w 0xbec4bb437b87be 0xd4217dc3df08b2 0x340c41643518112 0x21e24e4c81f1046)) (q (w 0x27f645788431352 0x231252bc24319b5 0xfc463448c58906 0x2a761f88afa94eb) (w 0x2592567c3ed0bc5 0xec61ec83b10952 0x37b20a1c1431c49 0x18ca295ccb30a56))))) (q (q (q (q (w 0x2bb65d584e502d2 0xfea57bc69f0311 0x20c1274afb8bb2 0x108c6a8861896d7) (w 0x2ee450f44238922 0x2e8666a8ee29737 0x124472b4bc99b3e 0xe0c3014bf590be)) (q (w 0x1df44bf84631b2a 0x21c5094c118bd6 0xbfc6fd8858810f 0xf7c3c9870f07fe) (w 0x2e3a61cc85b08b6 0xd020b6c55302da 0x82c3314c418792 0x286c4064c69875e))) (q (q (w 0x5a457d8c4a901b 0x31fe71a8e6a95f7 0x218463f866110d1 0x32b63158b4a98ff) (w 0x1324432857f1c99 0x25e2664c85b07be 0x2f4c30e861b0936 0x156432c86690f42)) (q (w 0x30e43018d9d17ba 0x33240e9886908b6 0x13243da87f10fa2 0x1e442f885b07be) (w 0x1894508497990c2 0x31e4508462588b6 0x31fc6de4c3988b6 0x25e40fc886119da)))) (q (q (q (w 0x21a443088650afe 0x187263cc8611cd6 0x21844228181151e 0xc3c53e89ce951f) (w 0xfa454780950852 0x2184422818112f2 0x25463b89ce94fb 0x12444b28911061e)) (q (w 0x25e4430818114fa 0x31e43ae8831108a 0x2a3e4928d0494fb 0x1fc43e88a7d0c56) (w 0x31e40e988690f6a 0x1fc43e88a8e94fb 0x18ac0e988690f6a 0x32045fa4a8f98f2))) (q (q (w 0x25e453e885d0c3a 0x3a2a5facc790c56 0xfac5f385c108de 0x1d243378d3110be) (w 0x132442c83151492 0x2a3c4228a7d10ba 0x2fd23a4c86112f2 0x21a4418874919ee)) (q (w 0x31e4547884503a6 0x38d4486881a8e93 0x1ed43f887d10e92 0x217463c81d310d2) (w 0x1d26547884514fa 0x1c8c0428c0111b1 0x1cdc6b087371372 0x1f441c840858992)))))))) (q (q (q (q (q (q (w 0x1c8e42287b50fe2 0xca41f784a30849 0x1afc6e38cde91b3 0x8642fd827503ce) (w 0x1ed43f887d11036 0x86669a886907ea 0x1dac30d8b5303c5 0x1afc36584fd0aee)) (q (w 0x2d240bb815b098e 0x21143918c3303ce 0x119423182191b32 0x1fc43e88d3510d2) (w 0x56e1ee87490f6a 0x1d240ad8a7510b9 0x804166856482b7 0x218c17a8ae51a3e))) (q (q (w 0x322c434862718ae 0x143422b82199062 0x216417f850510ca 0xb363a4815b0a16) (w 0x189c629863b10c5 0x397c645823310d2 0x21946e38831059a 0x1d240ad85050a1a)) (q (w 0x22cc11b415b87ea 0x24b46458864859b 0x1d242fa850d1062 0x3741528c888c77) (w 0x217c1f18c5310c6 0x219431d886915a2 0x14346e38831125a 0x56c42d87490bea)))) (q (q (q (w 0xbe410c463b90ba 0x219422b863b180e 0x17d42868b4d125a 0x8663a4815b10b6) (w 0x20c21c7c38f0761 0x32045938cf719fa 0x1b2c42f885d04b2 0x1f40f38be71226)) (q (w 0x8643138869137e 0x1ed43f887d1108a 0x56c42d84570e92 0x18ee64588688433) (w 0x219467e8ced1062 0x1c8e10c8749125a 0x1c8c0ad81f910b5 0x20c449688650c76))) (q (q (w 0x56e3a48219042a 0xa9406e42199a5e 0x371c76c8c8710c6 0x8cc10c88690c4e) (w 0x33f4418892d10ca 0x189c5a642198e92 0x20c4313863a8e47 0x1c8c42c497990ca)) (q (w 0x1d240e988651352 0x26a635582191036 0x28fc43185491b4d 0x18ec15d88650a0a) (w 0x56c3a489a910d2 0x56c50888688c77 0x18ec3cc81f914fb 0x25e42fc463b8432))))) (q (q (q (q (w 0x218c26a85e304c2 0x29f40e988651582 0xfb4418873f0f32 0x6a453e42618e92) (w 0x9844d481a990d2 0x9866e388310c76 0x98413d89710351 0x34d20d4c2191b8e)) (q (w 0x9863a481a90a1a 0x2a5c56e8b7310b9 0x21a410a8845121a 0x1fc43e881a904c2) (w 0x206c0ad87490f6a 0x24b43a441a98432 0x9e467387488433 0x8644328c8b1062))) (q (q (w 0x98469a886884c3 0x56c6e2835084c3 0x206c10c81a910b6 0x9861308d3510d2) (w 0x216417f815b1bc5 0x9840d4885b0a16 0xd4610c88650e92 0x1c3c0ad85d907fd)) (q (w 0xbd415282df0dc6 0x218c1a888690c4e 0x142c42c82ff18ae 0x219411981a910b6) (w 0x98428688310432 0x371c273415b8e92 0xb7c371804102b6 0x21a431382f5054a)))) (q (q (q (w 0xbfc62b886306a2 0x6a442d850b10b2 0x98428688310466 0x56e10c88650e92) (w 0xb346cc80270379 0x9dc39741a98a1a 0xffc5df8c7c8433 0x137c654426194ce)) (q (w 0x18ee15d8d0286a3 0x3672397c58f12a9 0x723a4c5e71306 0xdfc20383410112) (w 0x2dd43278657070a 0x28740b7817102d2 0xd0617f85d912b2 0xdf45768b7f1459))) (q (q (w 0x18a460947b5870a 0x192c5e4877c9037 0x218e3bd895b0f0e 0xeae4ef858f0755) (w 0x195c247817109d5 0x255611d8de88b1f 0x209a07ac13b01e9 0x1524439413b8a92)) (q (w 0x25c62a4888092b3 0x227a4bcc5491119 0x15242ad88071742 0x15242ad88de9307) (w 0x2ac26b8c369353 0x277e1f88429084a 0xeea516c3f10851 0x116c5c54a7d8b3a)))))) (q (q (q (q (q (w 0x2a5e2a4889e951f 0x38ec2d183470ba1 0x50402e859d042e 0x22cc2838af11c32) (w 0x34e20a0c1911bfa 0xd1e3c5821789ae 0x9d4568c93f076d 0x17fc2bb85430282)) (q (w 0x28b20a0c78b068e 0x2bc53e4a2d8652 0x1e2c516c507145a 0x18ac13b8bba94fb) (w 0x2d4e15d8002964f 0x353416f822b1351 0x1dec4ad861d093a 0xe1430087870c96))) (q (q (w 0x34543be897f052a 0x48c53e89790282 0x3b7458f422b8bd6 0x25c46ca845708b6) (w 0xd3463782f905d6 0x25e41db83d70456 0x141c26b824114fa 0x8ae2ff878b0646)) (q (w 0x8ac6028b270049 0x25640a0878b0646 0x166c19380668283 0x1e2c4ac85070282) (w 0x17fc2bb8ad08283 0x1e2a115c78b125a 0x38ac5f74295925a 0x64428043278326)))) (q (q (q (w 0x340c58f459b8a12 0x35b416e897106d2 0x30ac02e81a31d1e 0x135c2818bef02ee) (w 0x6c04a80af018a 0x25fc1f888b50276 0x1a0c3c1898d0efa 0x24b41db85e90f0a)) (q (w 0x166c68a81410bfe 0x30aa0a0c78b0456 0xfc40a0842d064e 0x135c28141418456) (w 0x10a4133c267064f 0xcbc11583f10282 0x2bc1f8897a8283 0x8ae115834686d3))) (q (q (w 0x267430d858d1351 0x1dfc2ff8d4d088a 0x28441c2877b12b6 0x256c575877d12fe) (w 0xa541db85e90ef6 0x5060a089790bfe 0x26742ac812f1351 0x2cb42f7877b11a6)) (q (w 0x234c65785ff0282 0x50459685ef0ef6 0x35bc5d741418bfe 0x50631e8140868f) (w 0x504300cd4d0bdd 0x50414a83b68283 0x262c50741418bfe 0x25ee0a08a96852b))))) (q (q (q (q (w 0x25ec75689ef1305 0x1b224c1c14115aa 0x18ac3c546bd8d7a 0x1d2c3558be89317) (w 0x25ec18a8ad509ea 0x4ea53ec1411a2a 0x262e4c58a7d1696 0x295253eccad0f15)) (q (w 0x1bec11483c50aee 0x1bd43a181a5067e 0x5bc40380850d46 0x27bc3c585430a92) (w 0x25ec18a814115aa 0x29f409d801b0576 0x34544c5801502f6 0x16643c5408592f6))) (q (q (w 0x1e846404085810a 0x38d409d8a330e36 0x2cb44bd83150f16 0x1bd61f185ff010a) (w 0x1bd468a8bbd1491 0xc540a08ad507c6 0x17fc0428b2d12f6 0x17042378e908deb)) (q (w 0x1e41f5861d0922 0xd7468a498b8282 0x262c3d08a8b1492 0x21459686f5163e) (w 0x50456a85ff062a 0xf0c495408592f6 0x5043c5854300f2 0x27b4312897086bb)))) (q (w 0x2c7c04289790276 0x1e2c65685ff06ba 0xf541ca81388deb 0x98c2f14047808e) (w 0xc3454a85f904c7 0x1e2c315804705da 0x25e419a83f10dea 0x47810a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(1,8120664105),(3,1823976541990731780),(14,145138219417609),(15,145140366901257),(16,145140367032329),(18,11275534473),(19,13423018121),(20,13423149193),(24,136355080093915),(25,1044962122310475815),(30,15089778950057228369924),(31,15906611389),(32,3449189),(33,175929444081696),(35,75264266171479465277628489),(37,13691617436),(42,14942214005766452543494),(45,136903896236219),(46,13825851550),(51,130857454854342),(52,1153060609002922204),(53,16107577515),(54,8634112164373743337544),(60,136904634491092),(61,3357699267572028088339),(63,409875398806200345),(66,9187532459746953715785),(67,4464526443738176921625),(70,7010587002960048496790),(73,8560329705974398623951),(82,10256777031044749778962),(83,10256777044239291965458),(89,8892402629447102455981),(91,563010432869826620),(94,1297054836503805975),(96,10330568524683647590420),(102,1121528264113987696),(103,1121523315238314152),(105,9187406393047214530718),(106,7379521876186828554388),(107,8855437067760981745813),(108,828746453202690069),(109,860288694569083016),(110,1153060608600088764),(121,129758010237125),(122,119857237680279),(124,23575750731573682906464262),(134,93096586350329960673747004),(137,1040453574143393999),(140,1153058409979125913),(143,129207448936637),(146,1896077572711293001),(147,170427993563167),(149,6369444169503699261784691501563908),(151,210027525103647),(152,60478978449433),(153,136905305038960),(154,824256599485063327),(156,1153042464845824152),(157,1053925884077907992),(158,462802796568927225704337440744733893771268),(160,128658363621485),(161,1076489519061786775),(167,1297054836638056472),(172,41875428520562003059502789644180430921),(173,16711630906),(175,3136257261247286870022),(177,16107503675),(178,1121524964774281385),(179,16106610729),(181,64473561576999749137483089975401644036),(182,13134590733973237112873),(185,136905372688596),(191,196819493969961),(195,10846928735012546469922),(196,10847144907794660253730),(197,10847144912193109418018),(203,76171182108797300185612396),(204,1135039063197548668),(206,37782326311587244834603012),(208,162730472685576),(211,68726725189657),(212,1121525515335164073),(213,1080992567657357396),(214,614090803816416128958354473145),(216,101716705083529),(218,614088384599497134373885755556),(222,1121523313090568328),(227,15786103801519406409080031750452805638),(229,72542928631195542101860434),(230,131957100691567),(233,16980582641),(234,113813077983403),(235,1121523313090568344),(238,1342130966160039973),(240,1342132618984276011),(241,21477359661),(242,11216124833512066236456),(243,1891580564046135300),(247,72544183298066368863518886),(248,1400997),(252,139104932765848),(253,8781708652004590936239),(254,1548453),(255,1941669),(257,8389492772),(259,6491148592604404979902785710686226),(260,136905372786857),(262,72543445338214381611319408),(265,75264192600716640524058825),(266,136904701305001),(267,1085498367583641769),(268,1121523314298642585),(271,136904768741585),(272,113262516822174),(273,72544183298066368863781062),(275,68726725263420),(277,8634116658626649104493),(279,14021128846213328314451),(282,11216124826914795126824),(283,9187537021625664159913),(286,130857723322538),(287,131954080358574),(288,8560329705973794521246),(290,1387228543272566843),(291,71032952232065437472727198),(292,2547833),(301,20805238791),(304,56494056017969720086877987076185309188),(305,1017928976923287703),(307,8781690619464139595927),(318,13209003790334295916614),(321,544958097450631176),(324,1414199006430838810),(326,17780270328602092265278209970992627716),(330,441399498229907481),(337,1121516717967073449),(340,65304815943805186527084440429212516356),(341,14499483149046451929092),(343,169328750469161),(346,121510330073178),(350,175930249977901),(357,16912982202),(358,9187537021626872160425),(359,140754200109225),(362,12819316918),(363,9445872498505571590354),(377,1387225244738191419),(378,140754468823228),(381,544985588395778121),(385,8539174248719170976786720021938180),(386,140754468692181),(396,1468220762757857351),(397,1468229558850879559),(398,1468229559387799623),(399,1387235141550932070),(400,62129655603274),(402,999917329072120009),(403,130857387475110),(409,7584178250),(416,484618589338167188076434968969396640333828),(417,8191345271159337296032),(418,1080995317913600191),(419,8892402627247810994377),(420,68723167985686),(421,981901277200539672),(424,1387163117297508421),(425,1085478024403820697),(426,671105065028730884),(430,1121524964773568621),(433,8389361684),(436,14429905055),(437,25703186468),(442,130306558042301),(443,12765570287405265166362),(445,544985588395810893),(451,126034501605920164077453380),(454,1135009371954053233),(455,8855405546412485181637),(456,4611933737298688000004),(457,1153060607593390240),(461,139104932937947),(462,3252519),(466,1477241706377764937),(468,140754200354985),(469,1720571877149917263),(472,8855405546412485214408),(473,208915598516284),(475,1135043461243666541),(476,990912328840634522),(477,130857454854359),(479,8818588616709818097800),(481,129758010237141),(485,1513254010252525640),(486,441403346722111556),(492,1080978823360118984),(507,1135039055815188583),(509,229254751756324),(517,986405430476963988),(523,68725651447833),(524,227054990286903),(525,109417084915129651676692554),(526,1540278906819698713),(529,115460939186895265759281303),(537,3121262),(546,230914355183722),(547,8634031081983633637460),(548,9297915686064854237282),(549,1153060607123562683),(554,1121528263309172848),(563,15385634022645479022690),(565,129758144463067),(571,121510733455532),(573,1720513610751377495),(574,227056064094293),(575,1135039055815041094),(576,999916229023572128),(579,9335174026809079144473),(580,9445273437279678038033),(581,1153058409979232408),(582,1153060608600088763),(583,14315182367881767813124),(585,122060489269402),(587,140754468823227),(598,1387237339365720123),(599,76170148956021185508769874),(602,9482630857768951791752),(603,66527702081604),(605,1400676113860452393),(609,126044868703115032014143492),(616,1612349146650714147),(621,1878069770264944722),(628,23892639749),(633,9187532492732100952104),(635,72846562137745039782396073),(652,1387225244737634363),(653,11438098344863561875497),(655,56494056013015239330133498997078278148),(661,68726724976682),(675,208915598811243),(682,1711436585461522509),(683,1720513612228640892),(688,9445818464107142906061),(689,19865600017),(690,139104127639708),(691,1053952271551668296),(692,139104396091548),(694,138554573168874),(695,71939757254703061325463722),(697,70125113921492577663877273),(698,107603253283638882507440213),(700,13355951675504417628234),(707,172631714652186),(708,13208350698567593484326),(711,960749069052707266933582594052),(715,132507192090782),(716,136905372393641),(717,8892402627246200119465),(718,132507192058014),(721,8781690621113876734121),(722,8744747599968431603867),(723,1121523315506847913),(724,9482747978302466097320),(733,1085498917742534847),(734,65893172468455990383820887),(736,14698586308),(737,33249260510084283572592713),(738,13135613073079688339529),(739,70729539982847188329472058),(740,1121525515335098537),(741,481936843014291526),(746,68726724984868),(749,28991832146),(768,8389599261),(772,1117002666804420677),(774,1121524965579645097),(783,8389492830),(784,767560607089197332190422155268),(786,68725584338969),(791,1751918947952803844),(792,25703719020),(793,1769933346462285828),(794,3129567),(795,1787947744971767812),(796,1720545496387960887),(797,208915598630997),(798,3137657),(799,88521290481813),(800,15089787958356128956422),(801,27985420380),(802,28253323305),(803,544982289659535380),(804,441404446367957062),(805,3547457),(806,3449113),(809,3252489),(810,3318025),(811,14315015698961427202052),(812,14499483139698522718212),(813,14610163604140780027908),(814,14794640053176776130566),(815,14942204997467551956996),(816,139104932405401),(817,14351918195407746891782),(818,120960977641624),(819,14610172612439680614406),(820,28253634642),(821,28723396690),(822,235235811468354868127023104006),(823,3514711),(824,27985272914),(825,37782916783066031587999818),(827,3252503),(830,14698602646),(831,27716886635),(832,25636249679),(833,3514649),(834,3547417),(835,21475319856),(836,3219739),(838,94911671576630870917103653),(839,3514715),(840,8634040089182888378454),(843,3186983),(844,122060220588185),(845,4058747620859629420617),(846,14832853164),(848,1333122118241820680),(850,3449129),(851,8120664084),(852,139104395952316),(853,3547433),(854,3219755),(856,116554340130821),(862,1400736596194287657),(863,3449141),(866,3547445),(867,981901278274281512),(869,3449143),(872,3547447),(873,102764893457846124367388712),(874,3416379),(876,27808651527893741491011610),(877,3547451),(878,8892375605649576738984),(883,9298239945236816871506),(884,3383643),(885,11437936188887757807700),(886,3187015),(888,544997684701659216),(890,75264266230043302863675465),(891,1441218408460599341),(892,3481929),(893,13208364209366475923529),(895,3219787),(896,9445854494003337437337),(897,3416411),(899,1135035764393869433),(902,27716763730),(903,3449173),(905,382851052867125268),(907,3468379737511575207961),(909,3449175),(911,27985199186),(912,3219805),(913,139104932913353),(914,1071985919098699949),(915,117655865040903),(916,188030850342919),(919,1612345298024783945),(920,500952138589626941808174621418806397075462),(921,1261054626585821192),(923,3416421),(924,124258908332215),(925,21072666650),(928,66527366266918),(930,2941038),(931,463920795237392457),(932,68727597604893),(934,3383659),(935,3416427),(937,1153060609539662011),(938,68726389317673),(939,1477298332434505745),(942,16712081577),(943,945820043848148875719020249094),(945,227054990303311),(948,3481969),(949,51509349594484518095213526200552046596),(950,1067474072261771469),(951,68726724976660),(952,68727060521001),(953,9298240007917838966981),(954,117112082825373),(955,1324112719359836199),(956,959381083329708168),(959,3449209),(960,126041954748135061550940215),(964,15772328114),(965,131957099831405),(967,1878060424416108612),(968,195720318378052),(971,1715922041267961876),(973,139104932815035),(974,231452902391833),(978,169330495225881),(980,227056735150159),(982,139104932815061),(986,59157298673058875914757674355350618116),(1011,9187518998432739565704),(1013,1035947775290556499),(1015,28186624094),(1018,435580206586405830051904580896596254916614),(1020,195720318345257),(1022,1531274456545697812),(1024,981897980142665818),(1026,1657439569421631529),(1028,4612194975768520573001),(1030,13134626769917887266893),(1032,1117009269243183173),(1034,199019188805706),(1037,139104396075221),(1073,513166580593527811812979454339112868298756),(1113,1040442027123564713),(1114,968389381894627481),(1115,130857723322565),(1116,8120975442),(1117,113262516986039),(1118,1657386792527724585),(1119,14462598659850004201478),(1120,193132550029958606017521565700),(1121,93997782896168256680361988),(1122,1139543211775795401),(1123,1040453574143393993),(1124,25502392428),(1125,25502392433),(1126,3375225),(1127,1135044011402887280),(1128,76170370380024656075882620),(1129,3383607),(1130,66526292402201),(1131,25692219484141622464217094),(1132,127008291610825),(1133,129758144454826),(1134,279802861771451098963998982148),(1135,579387977797812130688010534940),(1136,136904835915835),(1137,1139541013624758459),(1138,76167935004414233964675127),(1139,441402796966182932),(1140,129208120131762),(1141,391859900852396057),(1142,27984732180),(1143,170431214968873),(1144,170430141227033),(1145,3481957),(1146,486442641933377609),(1147,20670750756),(1148,3481959),(1149,197368176107545),(1150,8120655892),(1151,66526158225433),(1152,3088741),(1153,136905304703000),(1154,140754468577483),(1155,131404995747998),(1156,563010433741979690),(1157,68726859587658),(1158,37782141844137711646064644),(1159,210560503701529),(1160,122060220833942),(1161,120960709206164),(1162,195720318345252),(1163,1603335349118509092),(1164,126035128862774859541823492),(1165,31133455732197361558257684),(1166,169333179768868),(1167,3285291),(1168,53171269989661964575387041703240310802),(1169,1400645875143065636),(1170,1153058409979240617),(1171,23958790251),(1172,3252551),(1173,16712081640),(1174,16712081639),(1175,2523141),(1176,911225422852347127722418962480),(1177,2531449),(1178,968391031162069145),(1179,1531273906789842964),(1180,76171182108824794016841852),(1181,508954592152248393),(1182,1958009),(1183,991342),(1184,12766142246207812681802),(1185,60479716966482),(1186,1724935288239349833),(1187,3383390),(1188,3088478),(1189,991326),(1190,195719982514212),(1191,169327206801427),(1192,495455339551440964),(1193,3416405),(1194,77380144848943669944098985),(1195,66528037658692),(1196,1053952272356974664),(1197,3383679),(1198,3137913),(1199,8121098343),(1200,14094924879192491122791),(1201,6107619350),(1202,122060220833990),(1203,1603328201487360020),(1204,187473980850217),(1205,1607831801718931476),(1206,118211593429015),(1207,991237),(1208,1053958869426741332),(1209,3514709),(1210,8389599345),(1211,544986138151632964),(1212,1053959968938369110),(1213,128651249950822),(1214,6308716585),(1215,3416445),(1216,186923084324869),(1217,8458710699120255092061715963297820),(1218,68727597662268),(1219,119861129420883),(1220,20737540190),(1222,3481897),(1223,208915598639163),(1224,1531271707766587417),(1225,140754199961769),(1226,1603350194404778020),(1227,8053252101),(1228,186922815889413),(1229,111063963566259),(1230,3129423),(1231,9187523504231860052137),(1232,1040453574143320214),(1233,6308683814),(1234,140754200436937),(1235,25636511847),(1236,579393721339162456438645964828),(1237,1153058409308160169),(1238,3383639),(1239,1765429197884588056),(1240,1607825203843858440),(1241,9187519004480523280439),(1242,208915598811228),(1243,8121073758),(1244,3416373),(1245,175929444237353),(1246,2629941),(1247,562960949611380740),(1248,140754200436967),(1249,27917778976),(1250,1878118156695519268),(1251,8781695141208057897161),(1252,114857251004304198411452440),(1253,8781695141208057634985),(1254,196820165517350),(1255,196819494158374),(1256,196819964190790),(1257,196820165517382),(1258,1121528264315855017),(1259,140754468831419),(1260,9187564034429348774057),(1261,68725651243044),(1262,9298276034515498369092),(1263,1044962121572991129),(1264,118207567093831),(1265,13135613054937746448420),(1266,139104932954299),(1267,1071985919501590726),(1268,1153060609002741970),(1269,1135039059707355190),(1270,118211795779736),(1271,128651249950725),(1272,14094708715207343521847),(1273,138554169589859),(1274,544982289659494420),(1275,116556353429509),(1276,1121528814205739183),(1277,633898146455076178234317283486),(1278,732936674438918812051645431833),(1279,1612345298024849487),(1280,70126220762173494508462216),(1281,127008022913177),(1282,990912328840241306),(1283,470968576149796767899684002923542193684484),(1284,3984960641266122113097),(1285,196271215050844),(1286,68726859595868),(1287,169330495422489),(1288,25502392412),(1289,544986138151632916),(1290,122060220833989),(1291,12618036868861838139465),(1292,8389599340),(1293,195719647174733),(1294,1603340847549161545),(1295,1531274456680013849),(1296,8523251546600273944726),(1297,20670013476),(1298,21475319840),(1299,114855885922676907884724228),(1300,27918164071),(1301,6912958551),(1302,1085494518219350199),(1303,112162871017627),(1304,170430141227039),(1306,21475205157),(1307,1603350193397997645),(1308,153933574250518),(1309,9298122893429356421191),(1310,210022828949734),(1311,1085496718383702182),(1312,7382425638),(1313,208915598762044),(1314,195720251088973),(1315,846779546229661850),(1317,139102986403949),(1318,139104396083420),(1319,53880633655332),(1320,1603340847549096009),(1321,1135039055815106667),(1323,1058448729051619482),(1324,59380205240361),(1325,3984938119419493163033),(1326,66527702040612),(1327,9150666053124642177132),(1328,23891632173),(1329,140754468692156),(1330,66527030861909),(1331,1531274456680013844),(1332,544989436686442532),(1333,210014305083486),(1334,7933059333877679964312),(1335,1531274456680013892),(1336,8560329705974398599374),(1337,11364158203293996851260),(1338,15571149015),(1339,1657386792662171689),(1340,1139547609352544425),(1341,3088727),(1343,544987237797502998),(1344,23958667346),(1345,1333127614860410888),(1346,1826937),(1347,169328817545236),(1348,441399497625927721),(1349,3449191),(1350,15533275520426828382293),(1351,229256563744853),(1352,441399498230013988),(1353,1035947775424774239),(1354,118211795787926),(1356,136904164745400),(1357,68727597834332),(1358,118210788966550),(1359,3137905),(1360,1724940787072729168),(1361,1121523315238387913),(1362,25568968745),(1363,140754200436905),(1364,1711436585461579836),(1365,968389381894619288),(1366,21475328017),(1367,1040453574143418569),(1368,25703145494),(1369,53881573179433),(1370,15772377266),(1371,8120918103),(1372,3959685140),(1373,50033617985561),(1374,76170850031399920573841494),(1375,4169428083102863474761),(1376,195720653922345),(1377,1612349146651091017),(1378,1135026961187070039),(1379,127008492937426),(1380,3129583),(1381,1135039062929490006),(1382,3023169),(1383,15168348338),(1385,1657393389933281360),(1386,15705358435),(1387,4611933728502594977796),(1388,968391031162060952),(1389,66524144779286),(1390,68725651202070),(1391,176486046408759),(1392,6308683798),(1393,1720513611825987708),(1394,13758865594),(1395,16980353196),(1396,139103053717676),(1397,25636298783),(1398,14500744182777887375364),(1399,131957302050973),(1400,8523251547150365376681),(1401,463921344858964041),(1402,136904768299161),(1403,14905428604010761609250),(1404,210013902397534),(1405,27985092643),(1406,14965727254),(1407,68727597793340),(1408,9298014799895098245269),(1409,1135017065582338117),(1410,1035944470111969364),(1411,8560226109437798326425),(1412,1053958868621434964),(1413,20670750780),(1414,188022595969094),(1415,169331032285213),(1416,1071985919434211494),(1417,170431751839791),(1418,102767992727026588422127636),(1419,9335110951675620638893),(1420,132507057873052),(1421,28253323300),(1422,8043744286523381202967),(1423,1135035763588440154),(1424,8523251548799699968169),(1425,486447589735702601),(1426,8892402627248079315142),(1428,8892402629447102578844),(1429,562972494483472388),(1430,1135035761172521014),(1431,20670013481),(1432,1878127502812692562),(1433,27985240146),(1434,126458065084500),(1435,1531274456545771597),(1436,29058621481),(1437,53881573171241),(1438,9445872500703923642566),(1439,25703497810),(1440,6577438802),(1441,1135039062929473620),(1442,51509836397080758250284443574531653638),(1443,486447589735718953),(1444,562969745704402948),(1445,140754199961753),(1446,140754200355017),(1447,1845887458651552692312483112730628),(1448,8120655913),(1449,8389599273),(1450,1657386792661942313),(1451,15121652085187000624538223610226065412),(1452,230901468848154),(1453,20669898793),(1454,7932955736791659724953),(1455,1720513612227772519),(1456,136902687924377),(1457,20670013460),(1458,60479247147030),(1459,999917328870596761),(1460,999917329071923353),(1461,169330495225875),(1462,569483248557709473859642834972),(1463,2515296122368746694291070814126084),(1464,14647124667723489001476),(1466,14351949740946371952644),(1467,20871340073),(1468,7382458394),(1469,25636511851),(1470,1531273906789957709),(1471,195720318058537),(1472,10920801280799883444249),(1473,20670226461),(1474,169330495414301),(1475,391859900852396051),(1476,12617982821817884336153),(1478,128657222557782),(1479,1603340846676647972),(1480,14765695124),(1481,27717689442),(1482,66527702081572),(1483,307037240588836579333829165060),(1484,1333126515751460900),(1485,563000536795357209),(1486,136355146301539),(1487,70126220951342273326072006),(1488,567654461196480326470068524400491798511620),(1489,8523364151435908800665),(1490,414379000178638868),(1491,228712848703543),(1492,14499523693536048365572),(1493,1769969080590188548),(1494,107603696140611235883851812),(1496,1477227411921223688),(1497,1261054626854281224),(1498,1657386792662171695),(1499,12765570287955625025562),(1500,22885146716),(1504,46734143463449),(1505,90069069184355891866329122),(1506,14966513719),(1507,1085494518957334697),(1509,1117021365884354671),(1510,1540282755445858323),(1511,230284051237417362433687814148),(1512,2580789),(1513,210013633863759),(1514,28253855780),(1515,14499546182396724600850),(1516,1270064574820999191),(1517,1080990368634101844),(1518,25502392365),(1519,1711540490115440685),(1520,20670750761),(1521,8120508436),(1522,441399498229973012),(1523,14698586260),(1525,10403119253),(1526,19864559623),(1527,8781690634857772146863),(1528,9335124487216131694765),(1529,508967238280994857),(1531,1414162721406099475),(1532,28253675602),(1533,175929444229161),(1534,1540282755446382662),(1535,209471395217463),(1536,169328817414163),(1537,139102516822164),(1539,120960709206212),(1540,990909030104334357),(1541,8117526774614708150424),(1542,120960574963915),(1543,1603343595455750185),(1544,563016479713960013),(1546,1153060607526363296),(1547,229255355883602),(1548,188022327492615),(1549,140754468643004),(1550,1603343596932210761),(1551,139102651064468),(1552,25636511791),(1553,202317723713553),(1554,1085496718316200105),(1555,508963388849315913),(1556,8633832893362184159272),(1557,14967038126),(1558,1747441190875791432),(1559,117112082849940),(1560,1117024657037189227),(1561,4612127416271920742404),(1562,1657393389933035568),(1564,563003835598676050),(1565,175929444237359),(1566,93702007797178550087516178),(1567,202318529044497),(1568,12101573061447455899656),(1569,1053925883272618008),(1570,25703719025),(1571,8389533806),(1572,8389533799),(1573,27985068067),(1574,28253503523),(1575,59380205240388),(1576,129207314849944),(1577,62129588289577),(1578,175929444130848),(1579,62129588174889),(1580,68726724943894),(1581,1896141898235486310),(1582,855786745484386458),(1583,117112082505876),(1584,53881573138454),(1585,75263565298804501731590297),(1586,131957100691577),(1587,130306356609221),(1588,117572131562575955409108998),(1589,382851052867125273),(1590,391859901389307929),(1591,1044962121438855369),(1592,9445872493556225515707),(1593,2089303612203088261587729672962052),(1594,842274297670394025),(1597,1724175665335251888982071854546948),(1600,25636331607),(1601,27716706391),(1602,20737384535),(1603,4026925092),(1604,62126433837092),(1605,8389533737),(1606,563009333156814868),(1607,20670554132),(1608,20670554153),(1609,11437945212580626890836),(1610,13135613063733839470612),(1611,486426147178225700),(1612,1333127614860410916),(1613,140754199847065),(1614,187481162661943),(1615,1751954682080706564),(1616,1896059428487593992),(1617,9298240003516235317372),(1618,66527702040617),(1619,8892389116449197318345),(1621,229263879749714),(1622,136905372393625),(1623,210027525103663),(1624,2523181),(1625,208915598770235),(1626,33618507613225018087701479953745158160681485336582),(1627,1531271707766530077),(1628,1531399801005580317),(1629,1531271707766693965),(1630,21475229725),(1631,210014304919631),(1632,1531274456948449300),(1633,8121049170),(1634,15386372531607016882180),(1635,1720437186975457367),(1637,70729097265501269090730138),(1638,1139531116543770772),(1639,1135039062929375304),(1640,170427993546777),(1641,7018411948854286449054533474811925),(1642,229256563843149),(1643,14352066847730554765318),(1644,208922041360444),(1647,1387177410411397145),(1648,68725651243028),(1649,68727597604889),(1650,115455736574465212638429190),(1651,136904701313193),(1652,20804984887),(1653,1540278906820091977),(1654,139104932520089),(1655,21475860528),(1656,50033617985574),(1658,68725584355413),(1660,131404458803358),(1661,14647174186978827886626),(1662,136904701190297),(1664,1531292598890307604),(1665,1711436583985127484),(1667,1720507013413077083),(1668,101561870416186148748034056),(1669,229254751756307),(1670,175925887361063),(1671,169328817528867),(1674,1053934680170930216),(1675,131954214576300),(1676,25635856415),(1677,954855488368574523),(1678,108207494895616089901555752),(1679,139104932954332),(1681,188022595969046),(1682,8892402629997261094961),(1683,25636331551),(1684,208915598630941),(1685,25503178877),(1686,8389492777),(1689,20669898772),(1690,16980582632),(1691,382851053202513940),(1692,8892402627248079167657),(1695,1720437187243892823),(1696,117658147291287),(1697,208915598770221),(1698,1062978720179380399),(1699,382851053202513945),(1701,20669816852),(1702,25301065757),(1703,210014103592991),(1705,103915862605979),(1706,210014103625815),(1707,995399983804268701),(1708,2292105426830165765949484571869188),(1709,169332106354748),(1710,23891640325),(1711,1765621063938744326),(1714,999917328870596767),(1715,1153054010657964233),(1717,16980517051),(1720,13135162736758263480423),(1721,1071986469458690247),(1723,25636429871),(1727,6577414231),(1729,1711436585126027349),(1731,195721459228708),(1733,21475729453),(1734,129207516233947),(1736,562997787881824281),(1737,9298240005714318688366),(1738,544986138285875268),(1740,136904768413849),(1742,208915598581789),(1743,175928102060061),(1745,195720317820963),(1746,4612194975768654815305),(1749,51681073487897),(1750,93695551441268997433196548),(1751,20670554148),(1752,9150409311109021220904),(1753,495231026451139551355619393590),(1756,8855509136350269907053),(1757,169881123905621),(1758,6863008542918494183482),(1761,195720318345284),(1765,4058770141606545268804),(1766,4058770141606545367113),(1769,229256563884091),(1770,1261054627055607816),(1771,1071985919098437707),(1772,1004412131129745566),(1775,97318457401512),(1776,68726725263452),(1778,15503966423),(1779,37782068075175815317340164),(1781,1477242805352472646),(1782,172631714652202),(1783,9187550532427431878822),(1784,210563859537958),(1785,14832804012),(1787,1135039055815106663),(1788,9335124487216131555484),(1789,16712081609),(1791,2089298664070889265111775794298884),(1795,76473265944737115440373916),(1796,139101912670395),(1797,56630352240681),(1799,1053959968133062742),(1800,1080990368768319574),(1801,136902688039081),(1802,195720653889581),(1803,968387181864665239),(1804,8523224525002509721750),(1806,117112082628756),(1807,72543740522151658934304928),(1809,103914654646424),(1810,131407411994782),(1815,1071983720075550886),(1816,21475860512),(1817,1157547714076623044),(1818,136905372278937),(1820,68726724976666),(1822,11364329340082387066916),(1823,8117526774614707871804),(1825,140751247286432),(1826,1135039062929227830),(1828,1139540462862434491),(1829,1878054927059312663),(1830,7382777938),(1831,1058466873409683663),(1834,9298194941130742661188),(1836,210028196233247),(1838,70730056608792437849260138),(1840,1080981572541087827),(1841,10805797016),(1843,129207314636983),(1844,75264487744103924450525337),(1847,1040455772025512107),(1850,122060556427461),(1851,138554573144173),(1852,122608030015637),(1853,9298239945237085274180),(1854,11585672273259821236250),(1855,1135043461647220856),(1856,1711499815500619836),(1859,1603410121479520324),(1860,131406606360750),(1861,8117553796212539736213),(1862,1135035764393869423),(1863,999917329071849630),(1865,1080990364607684632),(1866,1135039059976323196),(1867,1117024661466841208),(1868,53881573138470),(1870,1139539913106489500),(1874,1720503715952754772),(1876,1080980471285088340),(1877,1135024768069632083),(1878,196819494387719),(1879,11438116350465978597500),(1880,8707921672961711890605),(1881,2621457),(1884,9445854494003337691289),(1887,1062978719843958959),(1888,544982289659494429),(1889,544982289659494425),(1890,990909030104015001),(1891,1080992565912993898),(1892,131953878958192),(1893,1441203012076175389),(1897,8523251547150365376687),(1898,120410818715801),(1900,7584178217),(1904,14131340999524714086468),(1906,138549740404773),(1909,1720507014756221022),(1913,116559507521573),(1915,28253315113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2232427 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c186c2e91169 0x2144bc86f507e2 0x5bc71a8d14808f 0x50456a878b149e) (w 0xcdc35043958576 0x345403e898d1236 0xfa44ec840f0d82 0xbfc27089711b5e)) (q (w 0x2b543c5839505f2 0x25e42ff8047165a 0xcde4bd8141010a 0x115c1caca6d180d) (w 0x2ffc30346a187d2 0x284237ac5ff165a 0x19a44b887930d42 0x4ec0a08ad5052a))) (q (q (w 0x1a8437a491b8576 0xaec48d83df12e2 0x2c7c023833707e2 0x17fc042897906ba) (w 0xafc4318606808f 0x1cbc575855b1742 0x23e44ad87571d5a 0x1e0c3bd897f0df2)) (q (w 0x27bc4bc85e70efa 0x11c1db897b15aa 0x13c2042c1410bfe 0x187219bc4f50422) (w 0xafc30384610cda 0x10542ac89a90056 0x3ab43be897f010a 0x2b543c188f90e5e)))) (q (q (q (w 0x1dec4ad8d770282 0x1340f3408592f6 0x1dfc47c8ead010a 0x2b544f785e70f06) (w 0x50402383b712f6 0x12ac6b240478bfe 0xc962548324810b 0xc3c22682eb0699)) (q (w 0x15dc4db84f10922 0xfac17382290ba2 0x115c2308105163e 0xafc6ce860712e2) (w 0x25fc4bd8ad50a86 0x192c3c188f90efa 0x1e2c1eb85e70f0e 0x5042ff804712b2))) (q (q (w 0xb942bb8d24820b 0xeac4c18d190c36 0x50456a8543020a 0x1e0c47c877d12f6) (w 0x1e1c325877b12b6 0x25643c583d70bce 0x34a44c14105808e 0xc41d58b1f1a4e)) (q (w 0x25fc47c895b020a 0x179c3be87830ef6 0x25ec0a08ad50bfe 0x11844c240318bca) (w 0x6c41df85aa820b 0x27e42fe85d70b9a 0x5042a1862b07ae 0x17fc01883b70a22))))) (q (q (q (q (w 0x2e402389590f16 0x2cac5b08d148283 0x1f74023895913de 0x50409d8549100e) (w 0xc62ff8031076e 0x11e13c8d2d105d 0x29dc09dca9f1aa9 0x13541f687388283)) (q (w 0xb9e0b1815a8363 0x22426482ff17c9 0x104c0688392869b 0x12d4213435d9c12) (w 0x29d42a78ca28727 0x12d65ff88c8877f 0x2bd41df8047077e 0x34d42fd8d990266))) (q (q (w 0x29d465143bf87e2 0x34d457a8d99077e 0x10945e28428877f 0x268a278c857065e) (w 0x389428184f582ee 0xcbc21284910956 0x16ae73b84b48a93 0x135c50184f10a92)) (q (w 0x15261f883bf0a3a 0x4cc2a4854f008d 0xefc28e8a0309e2 0x322c417404787e2) (w 0x140c24884f48a93 0x16ac712832f1bca 0x17e41c980ab0a92 0xa409984f1008e)))) (q (q (q (w 0x147450183f109ae 0x153c25a4047877e 0x1e7c77544b58266 0x8746dc85411ba6) (w 0xbc402e826f120e 0xbbc24884a9035e 0x2b445a8b670726 0xfc425a8e45010a)) (q (w 0x11c28682791936 0x39120d7c15b077e 0x1b5445a89cd0256 0xc3c18986cb1516) (w 0x155c23f87a10f3e 0x1f1c4098879114a 0xfc4099815b035e 0x4ae1df80470a1a))) (q (q (w 0x22d404a82591c89 0x22944e9830f0852 0x34a0d7ca8b0d96 0x34e0428b670952) (w 0x18743d088cb035d 0x6be4bf81330922 0x150c2bb88c904f9 0x1740e88ebf0a82)) (q (w 0x2dec22284d90656 0x1b3436588f90f42 0xbbc04a80ab04b2 0x6bc2128427061e) (w 0x34c722813312fe 0x11c28683f10256 0x34c7228ba7077e 0x11c28683f10256)))))) (q (q (q (q (q (w 0xe3c6034047877e 0x307c24180d1098a 0x12a41b840ab8c4e 0xcbc2128b3d05ee) (w 0x275c3cd8c67092e 0x23840ad40d18c4e 0x135c05580d101a7 0x11c31385f91d72)) (q (w 0x27b4023c3f1077e 0x390c1d840ab85d2 0x301c489863f098a 0x3b8421140d1808e) (w 0xbe41768bef0b42 0x12142418091081e 0x9d4132851d01a2 0x10a42fa85f9008e))) (q (q (w 0x109425584a900ba 0x2ac56c83e90156 0x1dbc0ad40ab808e 0xa7c6c980d19cee) (w 0x39bc2bb85a1068a 0x2fac03e851d17de 0x9344de82de8257 0x6cc0ad8229054e)) (q (w 0x17cc0958c75031a 0x20ea095c07d004e 0x17ea0d7cc491916 0xbb40ba812b04c6) (w 0x11408d805d0162 0x10a404884a90956 0x2ac31383e9084a 0x2c60238913180e)))) (q (q (q (w 0x18743d086bf16c5 0x301c17480b08257 0x25940488c2e8163 0x2ac05884b1090a) (w 0x26da055c3e9008e 0x272a058c5810932 0x115402d41758a1e 0x1f0c3ef83548367)) (q (w 0xfa468342639016 0x98c207426592b6 0x10427182f904ca 0xc452187930f1a) (w 0x7e2131c8a70996 0x275476442658266 0x22bc13188990366 0x143c50041b384ca))) (q (q (w 0xbc62f0840884c7 0x2aaa17bc5950a75 0x189c24b431387e2 0x200c3df8b2a8657) (w 0x37dc45243458fb6 0xdc61e185fa86ab 0x20f21c9c0ab1119 0x229c45583b19916)) (q (w 0x734286857b077f 0x108c696883e8847 0x294c0e6850d1cee 0xefe0e6850d077e) (w 0x20cc4368567168d 0x108e43a886f10e6 0x237472e8ced10a1 0x225c446883d092a))))) (q (q (q (q (w 0x15ec3ee87c1100e 0x142c28683bf0736 0x832222c1ab039a 0x142c28684450266) (w 0x4cc0e5420d839a 0x209c023820c888b 0x15ec41e88731a8e 0x143428581ab088a)) (q (w 0x15ec44b420d839a 0x2ac44744459132 0xf8c0e6850b0af6 0xe6c22283df0356) (w 0xf8c0d58393077e 0x11140e6850b07be 0x7e21c9c3bf0736 0x120c2258c1b06ba))) (q (q (w 0x56a1aec6270bf2 0x223424a835d12fa 0xe6c222850b0156 0x20f41c9820d077e) (w 0x992225c1cd0a1a 0x8341df844b0af6 0x189c2fa820d8726 0x22ac15d8e8084cb)) (q (w 0x38c21c9c57b04ca 0xaf446f43bf8296 0x111422f83bf08c2 0xe4c3cc864b0cca) (w 0x99445585810b06 0xaf622b857b1886 0x15ec1328c8b1155 0x112e05d8e308727)))) (q (q (q (w 0xe4c27989bf15ba 0xaf450887990c96 0x1f043ee820d0bf6 0x310c13288ab100e) (w 0x105c45542bd8af6 0x6ac621857b04ca 0x16c0684393857a 0x2241c9845b112e)) (q (w 0x15ec62182651156 0x2bd2068c2bd0356 0x22ac1d880d1041a 0x6ca068c57b04ca) (w 0x340a0d9c0d10576 0x11141ef845b0f2e 0x379c15d886500b6 0x22440587c30fbe))) (q (q (w 0x6cc0d580d11206 0x6cc13288ae8367 0x135c4e340d181a2 0x27404c88c0841b) (w 0x9962198546813b 0x1e215ec8bb0535 0x4ec2db4393860a 0x2de24a80b68277)) (q (w 0xf2a1d8cdfb05cd 0x26c44a644338e12 0x244c0658a94888b 0x15947034455980e) (w 0xfb42068409011e 0x12162828a3e88ff 0x84e28583e90425 0x20da255cb3902b5))))))) (q (q (q (q (q (q (w 0x23c444740438086 0x3782258c82910a6 0x312444e44b58a9e 0x2b2c549849509e3) (w 0x15645058a3689eb 0x5fc2c887448a3b 0x215c09888928a8f 0x41c0634131905a)) (q (w 0x3c450245678206 0xda402e457b88de 0x64e05682710326 0x1e3a1b4cb931c7d) (w 0x1c3209ec953027a 0x351402e45ab899a 0x19961398d408baf 0x3312350ccd30809))) (q (q (w 0xa2237ac7c90f56 0x1a2c35780eb03c2 0x13401586d50dea 0x1c7c4bf8cb3009e) (w 0x20c26e825083c3 0x32cc4dc871f03c2 0x786159845b12fe 0xacc0f083f90499)) (q (w 0x7864bf898f1372 0x94626484350e3d 0x1fec6408be70ffd 0x1b7c4ad8b0b1226) (w 0xacc50882e308ae 0x18c03089b912fe 0x223a0f0c1e10fee 0x13742a787df0986)))) (q (q (q (w 0x115c489891d02ba 0x934005865700fa 0x78415989b91bda 0x1b542c380ff17be) (w 0x25fc4648a11070a 0x220c507890282bb 0xacc0ae88cb0513 0x27220aec97f1372)) (q (w 0xacc2ff82451c6a 0xbda171c9b912fe 0xb8c03c84c389aa 0xacc1fa8a0f1a06) (w 0x572171c9b912fe 0x94418f46af8eba 0x1abc4dc8281048a 0x57401884c30b0e))) (q (q (w 0x150c36a8ded037e 0x9164bf8a111192 0x2f3a128cb0b0819 0x91421786af0f62) (w 0x3fc1c28bdf03c2 0xb8c4dc8b2f0b0e 0x37b40df815d0062 0x284446485430daa)) (q (w 0x1f1446040ff92fe 0x26e448e415d8fc2 0x2f3c21a8286848b 0x1b544dc824d07f2) (w 0xe1426e871f03d6 0x25fc15986071966 0x7860f08245001a 0x25fc1598b0f0c0d))))) (q (q (q (q (w 0x17da0f0c1e11372 0x3ac434e41eb8c4e 0x91626c836f08d6 0xc62159c4d5194d) (w 0x13440bd89cf075a 0x2274586889282f7 0x1354712850285c7 0x10940a184288633)) (q (w 0x50e26a832f0a06 0x158a1d6c0af1c49 0x66c2f48783131a 0x10d631382f487f3) (w 0x204c597832b0fe1 0x1a944dc8767187e 0x202c0cd85630d46 0x11ae1fc880f0a0a))) (q (q (w 0x203a261c1f315cd 0x5dc51f43f987f2 0x1e0c4c681a30b0f 0x18c02f85f78bd2) (w 0x1a760e9880f08d6 0xce61180330345 0x150c2bb8d7309f5 0x1a943b385b91846)) (q (w 0x66c03180650ac6 0x11ac34e880b09aa 0x1a943b480328347 0x18c02f86e30dca) (w 0x202c759846b09aa 0x11ac2fb4033925a 0x18c019880f00be 0x11ac61a880a88d7)))) (q (q (q (w 0x1942f487830ed2 0x203c0d1881300c6 0xc457f40338066 0x1e1c3258eb28347) (w 0xf7c661446b8bce 0x1a7618384088bef 0x1846118acd05c9 0x202c06886af80c6)) (q (w 0xcc235880f125a 0x1b8c35285628067 0x158e0cd82bb155a 0x4ea372c2bb1559) (w 0x4ee2bf806300ca 0x74c405857f0d5d 0xcc5b685631026 0xb4028802b005e))) (q (q (w 0xce1fc804d009e 0x331a1fcc30705e1 0x7d42d2456392b6 0x9a433282708d5f) (w 0x29e46ea87f684e3 0x193436588f10ff6 0x1f943f682e50dc6 0x17c030827904ea)) (q (w 0x1fa4235880f00c6 0x203c28681eb0066 0x18e01987e908d6 0x204c67e84170fc9) (w 0x203c01987e900c6 0x2541a441eb88d6 0x7ac22d87ff0cfa 0x1fb4031881300c2)))))) (q (q (q (q (q (w 0x203c01987e9042a 0x2b7c37241eb88d6 0x8543f681eb0fee 0xcc3f4846b101e) (w 0x1f920f5c0631026 0x1841a4809f19fa 0x11ac40780330fd2 0x7ac3fd80631026)) (q (w 0x18c10a87ec80c7 0xcc3f4846b101e 0x7ae624880a80c7 0xd264058c491025) (w 0x193623585f9101d 0x2db4313862b0691 0x144015802f00c6 0x203c026804f005a))) (q (q (w 0x244a1a4c64d08d6 0x283c03e87f719b2 0x1b8435f897f049a 0x1f9415d86e50dc6) (w 0x11ac407834904f2 0x1fca326c0330fd2 0x237c2a182cf1646 0x1fc419589e50c4e)) (q (w 0x1e404487ff1572 0x19344098a790fee 0x1841a482790fca 0x11ac40780330fd2) (w 0x144015802f00c6 0xd26026804f005a 0x18406385630cf5 0xac0178b6d00be)))) (q (q (q (w 0x134027802d00a2 0x1e43ff83490ff6 0x158e235880f00c6 0xcc31387470911) (w 0x144015802f16da 0x1fec026804f005a 0x1e43ff87f70692 0x1226235880f00c6)) (q (w 0x203c0e9880b0ac6 0x224244456388d6 0x2db2244c7f70ac6 0xac01780630276) (w 0x134027802d00a2 0x4ee40583490ff6 0x158e235880f03a6 0x158c3ff87ad0911))) (q (q (w 0x7aa244c46b101e 0xcc3f487e51c6a 0x18c5b6846b101e 0xb4028802b005e) (w 0x1224409804d009e 0xd2455d87fa8ac7 0x18ac0f5464d8ac6 0x19343f682750bfa)) (q (w 0x18c5b680330fd2 0xb4028802b005e 0x1224409804d009e 0x4ea326c46b101e) (w 0x203c01987e90a26 0x203a09dc64d08d6 0x7ae0f5846b1256 0xcec37e8685018d))))) (q (q (q (q (w 0x17c0308065062a 0x144015802f16da 0x1fec026804f005a 0x2f9c03e85630692) (w 0x18c03c85c105f2 0x4ec3ff846b101e 0x1fcc28b81ea80bf 0x2db4244881300be)) (q (w 0x1fa4235880f00c6 0x13402780510066 0xae016802b005e 0x14ea016c463166d) (w 0x215a017c1f103fe 0x2b1444940339b66 0x22640e9889a809b 0x3b41b2804a809f))) (q (q (w 0x3b474e4051839e 0xb6411281fa80bf 0x17b453d8c1880c3 0x1960d087cc80c7) (w 0xe4a063c4150e51 0x5c3a0413b8c4e 0x1f8a0d0c7e1002a 0x18ac3ef8c490c4e)) (q (w 0x7ee2f387e083d7 0x2d9a0f5c1eb0341 0x7ac2fc41ff8952 0x9d412d41eb8342) (w 0x1d2c36881a103d6 0x1d2c35580651d5a 0x132400a80111d5a 0x85462c87ce80cb)))) (q (q (q (w 0x68603287db0026 0x6840f5cc8b0f99 0x1f7c3f181a18a9e 0x259a16cc62b0c4e) (w 0xb641d4433b8112 0x2aa1a4c0650fb6 0x1f6c16c8b4d1382 0x24b43ef439380ca)) (q (w 0x1bf43558a830753 0xe4c3ea82ff067a 0x2d343e983490f9a 0x54008801705b2) (w 0x31a16cc0650fb6 0xbfc19e86f3135a 0x1f5c3ea8011002e 0xea43ed40c785b2))) (q (q (w 0x2a0c3e6434980ca 0x4438b87cf042a 0xd2403287db002a 0x4c210871d131a) (w 0xe4e00b82d90fae 0xfac5f38beb089d 0x124424a87d908de 0xb643eb80b90726)) (q (w 0x258c3ec4393818e 0x1f5c0098627060a 0x7aa063c0c705b2 0x1f2c03287db19fa) (w 0x31c3f183490726 0x24b40d087de818f 0x1f4c2858d350fc6 0x31e03287db018e)))))))) (q (q (q (q (q (q (q (w 0x686287832913bd 0x2ec20f5c3f1118d 0x1f4a16cc011002e 0x15dc24883471762) (w 0x2a0c3ef861b0c3a 0x1943ed87d5002e 0x26343bd895b0df2 0x5600880150f06)) (q (w 0xc1600880130e65 0x31c3f080150bd1 0x1f5406387e10e4e 0x7ee06381fa802b) (w 0x1ca40d082d90fa5 0x1e0c3bd86f9135a 0x1f343ea80650fb6 0xc1200ac1fb002a))) (q (q (w 0x1f2c2f587850d06 0x31c3f087d5002a 0x1f8449e8500802b 0x1f6c2878191018e) (w 0x1943ed832300ca 0x12f4064841283f7 0xf1424887d908de 0xcfc2108b0d05f2)) (q (w 0x1dec37c89ad067a 0x2b43eb85e70f06 0x1f840088013002e 0x1f62064c015018e) (w 0x18c58683db0816 0x1f8400a80170fae 0xbe403e832f018e 0x26b4341833d0186)))) (q (q (q (w 0x1e0c3bd87850df2 0x5c06487cb0be2 0x1943ed80110026 0x31c3f081fb0fa6) (w 0x104c69587e280c7 0x8aa16cc015183e 0x1f8c31688c9184a 0x1f642378ccd0982)) (q (w 0x1f5c2108b0d0922 0xf1403e814905b2 0xcfc06180c505f2 0x440098017067a) (w 0x25fc00a80650fb6 0x26b43c186f90efa 0x17a43c286830ef6 0x31c3f081fb0fa6))) (q (q (w 0x125423c87d8818b 0x18743eb8e3f0fc6 0xcbc17482a703c2 0x38642f082430fa2) (w 0x256c06287cb04e6 0x18c2f4877d0ef6 0x1f8400a80650fb6 0x30240614063818e)) (q (w 0xcf417c87850d06 0xf6c00887830df2 0x542378013083e 0x1dec4d68b0d0fb2) (w 0x1f4c06387e10bce 0x3862009c01703f6 0x1f2c13980c905e2 0xbe43ec846f0026))))) (q (q (q (q (w 0x1be44d6833d161a 0x5c2f387830ef6 0x5403287db0022 0x31c3f081fb0fa6) (w 0x24d406287ca8023 0x5403180110fae 0x1e0c4c68bec8023 0x1f3406387e10bd2)) (q (w 0x1f84124825b0022 0x116c25a4011818e 0xa2c0ef8bc28027 0x1d4359871f050e) (w 0xebc5a2805500ee 0x187412c8caf025e 0xac00886d50c36 0x5e07a8428802b))) (q (q (w 0x18e28784d5048d 0x139a032c4911285 0x361c44389f31606 0x20ec1a288a480eb) (w 0x224c0ce884a80ef 0xac00887bb106e 0x440158a068187 0x31e0158656818b)) (q (w 0x196a064c02b0cb1 0xac01e40f58056 0x676015865e807b 0x156008802b00a9) (w 0x77e008802b0cb9 0x7ee008802b0c81 0x8ae01580110cc5 0x91e008802b0ccd)))) (q (q (q (w 0x926008802b117d 0x18da12dc0110c5d 0xac5ab42d98022 0x4431943058022) (w 0x1e0088006867b 0xcfe008802b1689 0x2eaa1a2c02b179d 0x445ba43478022)) (q (w 0xe4e0088ba88693 0x235a1d4c02b18e5 0x357a1d7c0110056 0x445b8440b8022) (w 0x11ae0158dfe883f 0x122601580111969 0x12d6008802b19ad 0x79a280c011193d))) (q (q (w 0x2d3a0f3c02b0022 0x1d7a2b1c0110056 0x147a317c02b0022 0x19b228fc02b0022) (w 0x2e5a319c02b0022 0x440af46378056 0xac6f3415f8056 0xac6ac46418022)) (q (w 0xac310464d8022 0x4461946218022 0xac18146578056 0x440158ad68607) (w 0x196e0158dac8cb3 0x2dba0b5c02b02d5 0xac461465d8056 0x198e00887308cbf)))))) (q (q (q (q (q (w 0x199601580110fe9 0x1daa154c0110551 0x3e2333c0110056 0x237207cc0110056) (w 0x2432336c02b0022 0x246233dc02b0022 0x26fa33ec02b0022 0x31ea342c0110056)) (q (w 0x123a355c0110056 0xac155448f8056 0x4401581c68557 0x440158a26838f) (w 0xac0088b488da3 0x4401583908dcb 0xac0088b2a8723 0xac0088ba08deb))) (q (q (w 0xac0088c688dfb 0x1c760088aec8e2f 0xa3601580110519 0x986015801104c1) (w 0x1c9e008802b19c9 0x2722c7c02b0b1d 0x1ed204ec0110056 0xac1a047298022)) (q (w 0x4409e43418022 0xac0ae40118056 0x125427a88988057 0xf8c334413d9596) (w 0x1a14452889d0992 0x265c0e9861d0f42 0x224a0aecae10bca 0x1a1227ac7bb0d0a)))) (q (q (q (w 0x57402684950f7a 0x2afa0aec1d309ea 0x1d1c40e472f827a 0x31a398c8eb1046) (w 0x1b2c310473384b6 0x30c4454474183ce 0x32e065840e8e8b 0x1d123a5c10b0689)) (q (w 0x23c090474581a2 0x1d7e1158c2c8eaf 0x1dae14281bf0a7d 0x182e3058ec50ac9) (w 0xa323b7c9fd1059 0x61a146c1c30382 0x1b420c3c247073a 0x26d444c46d197fe))) (q (q (w 0x227428b8d348f17 0xa941264417882e 0x13c60e8897086a 0x23cc3628bb9113a) (w 0x21bc3fe87110e2a 0x105e04485e5082e 0x2252388cdf10c35 0x9e444e8c4919ce)) (q (w 0x105c4118e351132 0x105e20b88230cc2 0x3162330cc491131 0x85442686850896) (w 0x208c3c587990c96 0x153c330889519fa 0x2272330c8990f7a 0x198631586610c4e))))) (q (q (q (q (w 0x19842fa4715954e 0x2b0c47d884c8f17 0x17e4444857f04ea 0x1e2c28688950156) (w 0x21bc41187151132 0x21f433082cf1936 0xc5432f4417882e 0x2ac44a888911e2)) (q (w 0x9d4289850d109a 0xb3c2fc85f510de 0x308439342cf8f7a 0x3164487809b062b) (w 0x85442682bb0b7a 0x22742a78c49112a 0xb3c31586271132 0x189c278409b8172))) (q (q (w 0x2bd444a85131132 0x26c4118c9b19fa 0xb3e04486848137 0x312444c8e351046) (w 0x26c44e887d0f7a 0x13c4104889489e3 0xebc4c883148413 0x208c6008cdf077e)) (q (w 0x1c3c15d887d08ca 0x1e344ad87930d7e 0x105c46587990c96 0x82444c889d0136) (w 0x13c444a850d15ea 0x1e8409288968413 0x15fc13a861b090e 0x189c38085f91046)))) (q (q (q (w 0x1794027809b10fa 0x145c437820903a6 0x26e1048d35112a 0x26c2868d350411) (w 0x20e476c88968137 0x160412441258136 0x20e43de86f48413 0xcac09243158136)) (q (w 0x173a092c5e5009e 0x227220bc5050b2a 0x1b8a092c125062a 0x13c11982df1dee) (w 0x56c04d88390bca 0xa9409282cb024a 0x10d43b8889c8597 0x26c41c8ed9112e))) (q (q (w 0x496165812502b6 0x49402786f51139 0x26c41c85e50f7a 0x13c2f3889a809f) (w 0xb2e3bf81e6824b 0x252c44d43158bd6 0x1ef41654435809e 0x13c6027889b0bd6)) (q (w 0x7dc0dd45bd913a 0x255c44641b98372 0x6760ce86b88377 0x7de2f4890109d5) (w 0x196a32fc5dd0819 0x2bda330c77b11a6 0x22c3994007800e 0x25ac5c746b98106))))))) (q (q (q (q (q (q (w 0x3446c9470185fe 0x1cce1f688e88e2b 0x9f20cac21b0329 0xa9c0ad421b8e86) (w 0x1dc646c807884fb 0x15ec72782e90481 0x13542e0846f07d6 0x15dc2478a768f17)) (q (w 0x1b2c3c0876904b6 0x1e7c3d181790142 0xf8c6788ae10f42 0x1e2c027804d08f6) (w 0x6646518c870572 0x1f1c2d68233071a 0x105442b8ee51086 0xe3635e88ee82f3))) (q (q (w 0x17d40bc862b115d 0x131c0498a7082f3 0xe344528ba7138a 0x3b940bc889307d2) (w 0x10fa049c8571086 0x1404027804d00e2 0x150c247814301e6 0xbe43b98b7f09f2)) (q (w 0x1f4206840f08ae 0x1c0c4e2824f0bb2 0x22bc3e387371372 0x32fc33241798a0a) (w 0x5dc09381431126 0x1b843cf8c9905ca 0xae40bc86a30d92 0x2e40cc8233190e)))) (q (q (q (w 0x24c28288af1dca 0x50e1f688571086 0x95c28884bb10f1 0x215c45281811946) (w 0x50c04981799086 0xb9c0d887148127 0x24c6cc85050287 0x12ee6f98412871b)) (q (w 0x22bc66383030f41 0x16a43e383350a22 0x13c45288431126 0x9b40a282208607) (w 0x22d40568b5d077a 0xfd418183e916ce 0x24c5a582771b32 0x3a52110cee5071a))) (q (q (w 0x32b404943038c56 0x65c2a18370877b 0x90c11083bd06aa 0x9dc5a5838d0606) (w 0x119c3a140938126 0x224c49c8ac30b82 0xd545b08879008e 0x22942648af50a26)) (q (w 0x39da049c09319fa 0x28ec17c895118a2 0x24c19a80ab0b82 0x1fba0cbc8a506aa) (w 0x124c75784910d96 0x384c28b8beb133e 0x3952110cbe70126 0x170417c8e951cce))))) (q (q (q (q (w 0xd540cb8ccf0442 0x333c1aa82211b26 0x2ac49c4197832e 0x27421b8c1970443) (w 0x2a2c1ed825912da 0x1e7c38f88930d96 0x215c5af8d7f0f42 0x13241aa83711c26)) (q (w 0xdc60cb804f114a 0xe361e5803d0e11 0x1da42db83c50ef1 0x259424886190f46) (w 0x8cc0128355061e 0x24c1b88843115e 0x154461643bd999e 0x349c53b85b70456))) (q (q (w 0x2a2c3d1876717a6 0x22bc119835511f2 0x2d92233c8a50a8e 0xef444989ff013a) (w 0x1f1c23389d109a2 0x13241aa8093105a 0x22940cb8547009e 0x88204ec3711086)) (q (w 0x2760cb809d066a 0x2754128878b04f9 0x320423d82b507d6 0x1b2436589b90f42) (w 0x143410a885711e2 0x224c04e8093105a 0x258c628889c832f 0x20b442b8199013e)))) (q (q (q (w 0x50c0cb88930126 0x1a520a1c197013a 0x142c10f419783be 0x2ac0cccaaf0fce) (w 0x50c04e8093004a 0x87c2868a74843f 0x24b404ec09d0286 0x87e28084e68287)) (q (w 0x21a2110c4b5018d 0x1cfc3628b2f0e72 0x27b417c894d05da 0x3b9404988a507d2) (w 0x18ac49288430286 0xf8c3244251813a 0xbe42e0804f009a 0x9444498a3b088a))) (q (q (w 0x3b9443c88430036 0x20b431589a5124a 0x2294264809d0126 0x5e4495401b8286) (w 0x144c00d809d0286 0x13a00dc09d1256 0x229403c84c911ce 0x100a049c01b110e)) (q (w 0x23441ef83f1193a 0x20b40448b03009e 0x27600d888710ae 0x308455c814b0e4d) (w 0xa9c45788eb121e 0x10bc02d815b1256 0x224421850d013a 0x21e400d88871782)))))) (q (q (q (q (q (w 0x290204ec857105a 0x24a0a1c58302fa 0x6c44381798112 0x221c581882d013a) (w 0x5a435c409d8036 0x116439a8bad02e2 0x1f1c0498af30e1a 0x22942648b0310f2)) (q (w 0x221c03c804f07be 0x65c0a742518036 0x1cfc02d84aa832f 0x17641ef84e7113a) (w 0x9f60b7801b110e 0x95c45781770909 0x27cc37188d317f6 0x2cbc5448b1b0d76))) (q (q (w 0x21e400d8887054e 0x94442b815b02de 0x150c114841686e3 0x26345bf89f3033e) (w 0x1b2436687370e3e 0x1d20cfc16f04ae 0xef645589f31502 0x141451f8177033d)) (q (w 0x303c064419f8c56 0xfc45d382490e6e 0x126c24c82b70572 0x19b40a18c87009a) (w 0xef40cf88af0466 0x9f41b8805b009e 0x221c58187c702de 0x50e12888570036)))) (q (q (q (w 0x9440a18cfd1085 0x150c17b409d813a 0x2fec5bf81bf115e 0x1b5c37188f3050a) (w 0xa9c5978b1b0d82 0x1e44438b0309aa 0x210c772805b02b6 0x50e00d809d0546)) (q (w 0x38f20cfceab0779 0x1cfc362819f1406 0x3b940a188ab00ea 0x6c44380790546) (w 0xf7c1de4075813a 0x6c4438075009e 0x5e20a1c19b1dca 0x221c581882d03ae))) (q (q (w 0x86a0bcc09d0036 0x22d47468cab061e 0x2741f881791406 0x221c03a804f07be) (w 0x50e0a188430036 0x39ea0acc1591149 0x224c0268159125a 0x221c58188790286)) (q (w 0x27cc45580750036 0x348c06c84028287 0x1cd439e89ad12e6 0x2240de809281b3) (w 0x2c0c4168027095e 0x1d402783df013a 0x38d4049c01b110e 0x170c023889282b3))))) (q (q (q (q (w 0x2294264815906aa 0x21e400d8887046e 0x24c0a18075009e 0x39a404e4179813a) (w 0xf7c06c419f8126 0x133435c8d3681b3 0x36460784e702da 0x22bc0cf8a031126)) (q (w 0x13c1ef8b030f8e 0x9dc00d888700ea 0x210c014809d0126 0x14145d6416d90f2) (w 0x2c0c31580d90bfa 0x24c13b8075009e 0x21e400d8887013a 0x36c6ec40d99126))) (q (q (w 0x2d7445a8b6704da 0x5b406c83f1015a 0x9dc0bc80291dca 0x2d2a014c09d0126) (w 0xa412180930606 0x38d40234029813a 0x2292049c0290126 0x27445781a90e5e)) (q (w 0x50c03a804f07be 0x221c04988930052 0xa40ac88790036 0xcd45fc831a8053) (w 0xb8c00d8eab0052 0x1d637787a10e36 0x117420080fb087d 0x1e7c38187a10e1e)))) (q (q (q (w 0xc0422c8a6e8127 0x36670a88ae813b 0x36e2bb89e701a1 0x1c1406d83cb0b69) (w 0x2294285831b0dda 0x3242a9823101b2 0xa419a87c700ea 0x1e8c3b48041115e)) (q (w 0x24c38d82e3061e 0x1c3c04e8eab009a 0x221c449804f0f42 0x2d8409840758036) (w 0x210a04ec029059a 0x229420d809d16aa 0x160418b83a1074e 0x1d3c3b482e300ea))) (q (q (w 0x1e843cf87a30e36 0x13430e8893115e 0x16c15182e6809b 0x2d8415388e480eb) (w 0x215c014815b110e 0x1d474a801b00b6 0x6c026805b1126 0x8cc3828930809b)) (q (w 0x186424d822b14ee 0x1d943cf83ab02fe 0x23b203ac4c90e86 0x312c70a8c0f0d72) (w 0x22941aa80750e6e 0x13c1ef83350f8e 0x210c443804d0ee2 0x33c00d8029115e))))))))) (q (q (q (q (q (q (q (q (w 0x1b9a03ac04d0052 0x131c032409d8992 0xca44d981eb01b6 0xf7c42b809d114a) (w 0x6c4438771009e 0xa402680750a2e 0x349c6a581868037 0x1aec1d589cd1842)) (q (w 0x1c7c38687430f3e 0x384c00d404d8992 0xa200dc02900ea 0x9ea00dc01b1bf6) (w 0x189c2fc8d350a2e 0x1b1447b8c028053 0x314c39f83db0fd6 0x228444f816f1582))) (q (q (w 0x10dc40a40659076 0xec203ac74d0e1a 0x27669a85170656 0x3b1c5f9854313c9) (w 0x145c3918ed9113e 0x74c04e80d11a6a 0x1fe41ef8a8081b3 0x27941ae85431106)) (q (w 0x27456a813b009e 0x74c06c87231142 0x6c69a85170762 0x1b1c044804c813b) (w 0x58c0ad835d106a 0x27441f883b102e 0x13c0e9802904aa 0x34d428b87230276)))) (q (q (q (w 0x1b1c33440298036 0x186c6de87a106ba 0x20ec264857f02c6 0x2fca026c13b03a6) (w 0x279406880650a86 0x74c0b1815b0656 0x33b4099804d0276 0x1c8c69a85170052)) (q (w 0x30a2014c01b03a6 0x1a440a082ff092a 0x3442118543088e 0x34c19589e506ba) (w 0x11c69a8c9b009e 0x74c09986271d72 0x131425283d8809b 0x2b942b28157097e))) (q (q (w 0xe6c3cd8a631a3e 0x13431381d308e6 0x1961ef8a5a809b 0x124404a8ab10c45) (w 0x19204ec4250852 0x206442388490996 0x13cc4d5406590a2 0x296c2658ad5107a)) (q (w 0x264c40b40d39a8e 0x34c413882918ae 0x150c19581d305fe 0x13c1ef825513ca) (w 0xa402686270ea6 0x264c41940d38036 0x74c43a88731db2 0x220c4c9844681b3))))) (q (q (q (q (w 0x74c19580d106ba 0xa406c80d30c4e 0x34e00d86270656 0x122206cc3df0ce1) (w 0x33441ad83590572 0x36440f8321121e 0x1e8c3b480410f3e 0x1e9c32586bf03c6)) (q (w 0x24da06cc7a10d96 0x209c44082ff0112 0x1e8438780d910e6 0x22447340d98c36) (w 0x21d444182ff0996 0x19406c88a71206 0x3442a1804f01a6 0xcac4f2875306ba))) (q (q (w 0xa4026862703a6 0x36ec14440658036 0x12544a140d39106 0x34c055888f07c6) (w 0xe6c453804f0996 0x20fa069c1d301a2 0x1b04479833b1326 0x7e44418289090e)) (q (w 0x74c481887501a6 0x6c014804d0c4e 0x34e032815b054e 0x206206cc6d31065) (w 0xf7c06c8275090e 0xb840a48c15009e 0x25cc3708ba717f6 0xfc415386c31372)))) (q (q (q (w 0x36e31385f9009a 0x20945d3834b1665 0x9d428688190276 0xa9c06d82f3141e) (w 0x17e402683f11a6a 0x2c1430d40db8c4e 0x212413d890f0a1a 0x20d2098c81f054e)) (q (w 0x4c413a8ef31912 0x189c69a85f901b6 0x13a06dc2a7009a 0x4c609d887f184e) (w 0x258c51c8c01040d 0x26e436a86830dc6 0x1b2436786cb013e 0x4c40d48c931092))) (q (q (w 0x207c435887b02c6 0x148c153804d03a6 0xfcc16b413181b6 0x33c4248809b08e6) (w 0x7f40db81771346 0x9c47085c9047e 0x58c31382f5009a 0x1cc4412409b83a6)) (q (w 0x2064410809b0276 0x56c153804d090e 0x1e843ce88248137 0x50e6bf8c810992) (w 0x21b4410834d1115 0x4ec02789870286 0x58a09dc2a7009a 0x4c404d813b0352)))))) (q (q (q (q (q (w 0x26e0ad81d301b6 0x220206dc8e11a69 0x1d3c1ef843b102a 0x2de43d0879f0cd2) (w 0x36c56a81318c36 0x26c068839b009e 0x34c0fc815b03a6 0x19400d8029009a)) (q (w 0x1360b78cde8053 0x19607586890491 0x26e03880fb01d1 0x205a069c0891039) (w 0x1ba45db40db8c8a 0x20a4026883e81d3 0x1e4c35f81af0266 0x16c027845b1422))) (q (q (w 0x29d2026c0cf07ea 0x2d8408640cf8a2e 0xaec3c986bf01d7 0x116c02680cf1422) (w 0x17fc1fa805b009e 0x5bc41b404d9bf6 0x1afc06d8a1f19be 0x284415d87930e1e)) (q (w 0x30c24a8012819f 0x20da009c45b0bfe 0x86400940db9916 0x37ec02d804f0266) (w 0x36a086c3f5009a 0x26d43c6895b1902 0xfd402d804f08b6 0x116c08680ce8277)))) (q (q (q (w 0xfd4026805b009e 0x6bc09980ce821b 0x16c027845b021a 0x33e1fa804d1bf6) (w 0x223c0998b9b1051 0xaec6408a72821b 0x1afc4ad8b61009e 0x4344da87930f1a)) (q (w 0x16c027845b019e 0x1361fa804d1bf6 0x1f0c09986411051 0x3c63687ba819f) (w 0x3e4718410d8c82 0x153c6108e39133a 0x3fc3cf86e1021a 0x13415d815b019e))) (q (q (w 0x3e631a81ea819f 0x256c3c986bf01d6 0x17fc15d8d030f1a 0xfd40678771009e) (w 0x37ec026815b02c6 0x189467a8820809b 0x3ae315848a819f 0x1e344ad81b30c35)) (q (w 0x17fc1fa88cf136a 0x16c0b282e6821b 0x3ac086845b009e 0x23d4027410d87ea) (w 0x46403c8ad500da 0x1341fa862b125a 0x311a036c10d0062 0xfd403688cf0366))))) (q (q (q (q (w 0x5dc6f7406d8bfe 0x2e9c019410d8aee 0x116c067897f07e2 0x17fc02788cb07be) (w 0x153c0d34033809a 0x4340b140cf9032 0x1e7c06782570c36 0x13540ad80ff0d92)) (q (w 0x233c019807900b6 0x4f2019c5ff07ea 0x1e7c673861d00f2 0x56c17380ff04f2) (w 0xcc02385ff07ea 0x1872067c04d00da 0x9e44ad8ce7027a 0x13c46580130f1a))) (q (q (w 0xcc02380cf00b6 0x1342ff83f5119e 0xf7c61c401380da 0x1e403b804f0992) (w 0x17fc1fa892d0232 0x18ac24580130c56 0x4ec17340138026 0x2d2c31580470266)) (q (w 0x3692019c04d0026 0x13c6678acb08b6 0x11c01982a3042a 0xfd45a5862b0266) (w 0xce009804d0bfe 0x116c0448bb91629 0x6f40278e9307be 0x4c1fa85ff0546)))) (q (q (q (w 0x9e0268033004e 0xcc02688090395 0x13c22d83df004e 0x34c2a78c8c808f) (w 0xcc027804710ea 0x16c1734047809a 0x9e1fa8027008e 0x11e01383f502e5)) (q (w 0x278a02dc63b009d 0x337c40e406d82de 0x1afc06c816f00da 0x16c3c980410e1e) (w 0x18ac4928033009a 0x116c1ef80270026 0x174a009c047009e 0x962013c53b1bbe))) (q (q (w 0x224413403380de 0x38d4225834a808f 0x1bac3108add06c6 0x1b2c00987b91092) (w 0x28443cc864b0f26 0x249477989da809b 0x17fc5a1862b009a 0x4c43f80790576)) (q (w 0x349c5e9822a809b 0x1d54063836b00b7 0x1ee441a8ef30a8e 0x117c230887f0576) (w 0x4c03c887d009a 0x195c2188daa80db 0x38d440f85991092 0x17fc5a184c900da))))))) (q (q (q (q (q (q (w 0x1e443e82bb0f72 0x136026801310fe 0x1d0403e83db0819 0x32243d8406d8d0a) (w 0xaec036800d0f86 0x6cc13288a080f3 0x1e4c62d875d113e 0x3472067c0311192)) (q (w 0x34e3fc883d12c2 0x34c6fd8c491ae1 0x1e4c5458041009a 0xc4464878d12b6) (w 0x1d7451e40cf819e 0x23243c6895b019e 0x265c3a040cf8062 0x13c09e83e315c2))) (q (q (w 0x34e2ff8acb0bca 0x34c6288c490265 0x399c74540d98156 0x11bc2e08be707d6) (w 0x46607f879e821b 0x2514027413b8c3a 0x3914086804f1902 0x333c0558acb01b2)) (q (w 0x1343ae80cf0bfe 0xf6c3688aca81b3 0x13243e186570cf6 0x3a4c487861b0afe) (w 0x3647098b611c8a 0xaec02685ff0eba 0x2e9c22b864281b3 0xfa42ff8e4500f2)))) (q (q (q (w 0x56612187888287 0x50e0b1815b0286 0x56c0b2c159019d 0x58e02680d902c6) (w 0x391403c846f01a5 0x1342ff814302c6 0x2c6203cc0d9019e 0x18ac2fa83c31daa)) (q (w 0x1b4005815c81a7 0x20bc3d986f480db 0x115c51580c28287 0x3642ff814300da) (w 0x1e407580d3009e 0x20ba036c04d019e 0x28444bf8ba7154a 0x115c22a40c38576))) (q (q (w 0x3ac03683e90186 0x1e4026862b0bf2 0x124409d406d81b2 0xba439c896502b6) (w 0x2d2c1f489ed05da 0x1e4315804d00da 0x20dc3dd86f480f3 0x13c07f879f1902)) (q (w 0x30c0ac815a8187 0x364036810d00f2 0x132036c0cf009a 0x1afc0f3407982ca) (w 0x18ac492831f0187 0x1e7c640888b0156 0x13c03c815b01fe 0x1efc067804d021a))))) (q (q (q (q (w 0x37ec450407980da 0x1b403c8e13035e 0x12444888a9280f3 0x2f9c62c861f012a) (w 0x1a14450807d0a9e 0x1e403b884f0eba 0x1342ff806d0f7e 0x362c51a8b94809b)) (q (w 0xd6422c843c80db 0x1e6026802880ef 0x11b45b583fd043d 0xdf401e80c70e56) (w 0x292c45e403d8212 0x92c45282a5007a 0x2d6c0b78c8b17c6 0x1e0c39b89b90ed2))) (q (q (w 0x1efc45185e90efa 0xf603c84571142 0x104a067c0791145 0x26e464840d380fa) (w 0x2d4c6b588a481b3 0x24cc0cd803d063e 0x3244d7403d819e 0x2400681a4821b)) (q (w 0x3615f8eca8013 0xb8209dc18115b5 0x192c3bd88d3024e 0x118c06441278f0e) (w 0x576358841e8287 0x58e44283df182d 0x214a0b2cb770a35 0x20bc495816d9916)))) (q (q (q (w 0x5ce69a885704f2 0xa20b6c62b02d9 0x322c06641798026 0x17d401480790a0a) (w 0x189c066cc9b105e 0x5ce0b985fa82ff 0x3340bf816d10ad 0x339c03c416d905e)) (q (w 0x3340b985f302da 0x1d742ff8e44819b 0xcf4124416d8052 0x2f5461081690f52) (w 0x21243d980ab1096 0x30043c6895b0026 0x214c46587930d7e 0xa415d80cd1032))) (q (q (w 0x1ecc0b4833c82e7 0x232c3c986bf1802 0x33440c892d10a6 0x80c014816d0576) (w 0x5b449688530a9e 0x308465f82490052 0xefc3c6895b1096 0x214c46587990c96)) (q (w 0xa40668819125a 0x135c109417f82da 0xefc0b9817f033f 0x214c46587990c96) (w 0xa40098849125a 0x5b60b680cd1032 0x24b401488530a92 0x17fc07589ea82e7)))))) (q (q (q (q (q (w 0xa40b9884f019a 0x273c19b8186819b 0x32dc55441738992 0x25fc6a1417f88ca) (w 0x13c44d85e70efa 0x2bac3b1822a830f 0x179c3bd895b1842 0x61c063804f1136)) (q (w 0x5fc4c3802d0f7a 0x179c3be897f12a6 0x13c44d854f1112 0x61e01888c882ff) (w 0x404205807117ad 0x127c16f82e10e76 0x192c3bd895b0daa 0x1df44dc824d0f0e))) (q (q (w 0x8d20d4c85f054e 0x6a44a441af8d6a 0x1c407d80648353 0xa1439d820f025a) (w 0x1b8435f86d5049a 0x1282032c2a70dc6 0x77c39681250352 0xb8416f8d190416)) (q (w 0x186c30e899d00ca 0xa04027889b0c7a 0x368c0c440fb854e 0x6a66d18256824b) (w 0x226a0d9ccfb048d 0x1bf20dbc04f12ea 0x2a720dec4c90756 0x75402e41bf84ce)))) (q (q (q (w 0x1460e881cf00a2 0x1dec0af836910f9 0x17a43538a5d05f2 0x226c265854512ae) (w 0x3a220afc897009e 0xf9438f41cb844a 0x756248843483a7 0x17420ebc0fb10bd)) (q (w 0x8e42a185cf0966 0x7e626a873883bf 0xa9474e815300c5 0x192c5bd82e1112e) (w 0x17a43bd878712b6 0x231425e88990292 0x754278889d056a 0x208a031c04f1136))) (q (q (w 0x300c305807d0182 0x16e416e83ed1112 0x30615286170a86 0xa1c42f8e0900bd) (w 0x6d202fc14701be 0x20040c785a1005e 0x30416f822900be 0xf140ea8aaf0972)) (q (w 0x1b5415a83d3079e 0x1a0c3c187690efa 0x22743c3864b0f0a 0x2dec44b84d5036e) (w 0x21342f4877b12b6 0x226c03183d71132 0x12340eb402f809e 0x22745bd8897005e))))) (q (q (q (q (w 0x17a43bd895b036e 0x226c03183d71132 0x1dec4698ce9009e 0x13c44d884d0bd2) (w 0x12f42a18804805f 0xb9415281490c2e 0x8cc24181d51376 0x1e0c3c387690c96)) (q (w 0x75446288990bd2 0x227202fc04f1136 0xbc41c805f062a 0x13c44d887d0f7a) (w 0x21f446285bc805f 0x23c4411406383aa 0x225c24b83ed0c16 0x2abc4448b7b05aa))) (q (q (w 0x256c0db889d03aa 0x22642f4877b11a6 0x306027889b109a 0x382416d81370901) (w 0x2dec44b86171a8a 0x227415a81d505aa 0x17a43bd895b036e 0x2264060804f1136)) (q (w 0xbe43e802f00c6 0x20e40db805f1139 0xbc283850f1132 0x25d444e402f90fa) (w 0x17e027889b1132 0x4d47318a471001 0x12043c485708183 0x7d40f885730182)))) (q (q (q (w 0xfe40ea82bd00d6 0x31ba035c1910a1e 0x185a060c50f079e 0x1ae24180c100d6) (w 0xf4c09a8b071c45 0x1ac70484810616 0x143c24183f903aa 0x225a035c1d70322)) (q (w 0x20e444c8ac10e66 0x1ac2f4877d0e6e 0x226c02f848307f2 0xbe017887d009e) (w 0x21f428383d718dd 0x257c44d402f805e 0x1ae44c805f809e 0x1aa060c3ed0d39))) (q (q (w 0xbe017889500c6 0x35344bf83b30689 0x362c30240638efa 0x1e1c031897f0c96) (w 0x35ac0eb40638efa 0x1ae44c84f1113a 0xdcc05d81010219 0x3824170824d024e)) (q (w 0x192c3be89b9054a 0x1dec46982590f0e 0x53c38e8692821b 0x93409380bb00de) (w 0x1df44dc873705c2 0x234c12c87870c96 0xcc406b41278ef6 0x269c489842b112a)))))))) (q (q (q (q (q (w 0x43474e847f163a 0x32c412c885f012a 0xbc0ea87bd01f6 0x26e415a85ad04aa) (w 0x6dc44e88d30efa 0x256c5bd889710fa 0x226c03585e90ef6 0x2dec44b40d7809e)) (q (w 0xfb43ba410d9132 0x256c17c810d1d3a 0xad46b585e90ef6 0x3ec42f889d10fa) (w 0x2252086c04f1136 0x255c6e188970e66 0x90c30b8543021a 0x226415a80d7109a))) (q (q (w 0x217c43e889d1ad6 0x17a43be873701f6 0x244a086c04f1136 0x1bec4448b690122) (w 0x21340ea84c90afe 0x35ac44c82b501ae 0x17a43c188f910fa 0x13c44d802f10de)) (q (w 0x3ec42f810d058e 0x6c40af402f913a 0x434152802f112a 0x227415a8d6b1132) (w 0x217c06b884d10fa 0x18c303402f81f6 0x1df44bf87bd0576 0xbc027889b0bd2)))) (q (q (q (w 0xe045c180c6805f 0x18e5338d330806 0x3b0404584e1049d 0xbc0bf806a8123) (w 0xb9465f864c81af 0x1ef40648693029e 0x28c44a98cb912b6 0x78c3bd88d311e2)) (q (w 0x1df44dc87870c96 0x226c03588890bd6 0x1c7207dc02f009e 0x924086c7bd0aa2) (w 0x256c39b8c55197e 0x234c12c80a11462 0x1df43c3864b0ef6 0x1ac07d88890bd6))) (q (q (w 0x1a4a09ac04f1136 0x3ec09a80bd021a 0x1cdc12c88f10142 0x192c65c877b11a6) (w 0x17ac3be89530f0e 0x226c017806b1112 0x143c43740fb809e 0x20c26389cb0e52)) (q (w 0x27d42718577112a 0x1bc40088ec31b86 0x15441808c4b1072 0x1ef401d8cbb181e) (w 0x1e0c37c8737130e 0x22242f5877d12a6 0x13c44d802f00d6 0x982008c0fb109a))))) (q (q (q (q (w 0x1ef465886371896 0x32e44dc80d7130e 0x1df44a987870c96 0x226c01788890bd6) (w 0x18da008c011009e 0x27d44bb80830e52 0x35e17f83411d86 0x7543de81eb10de)) (q (w 0x1df44a987370022 0xbc2f487830df2 0x2252008c04f1136 0x78c5c1801100be) (w 0x26e43bf87bd03ce 0x17a43c3864b0efa 0x13c44d806b005e 0x1cdc65880d68023))) (q (q (w 0x1be43be89b912a6 0x2e0a017c5e90f06 0x13e2f4877d1372 0x17e2ec84df13e9) (w 0x267400a8005067d 0x3240ed8284800b 0x29a00ac40b05ba 0x1ae15c8a391802)) (q (w 0xea2053c3830cb9 0x156406340fb83a6 0x92c083848e821b 0x4d60b78ca517c6) (w 0x3020a7c57d1769 0x56c43340c195d2 0x3943348b5882a7 0x4c10a8b4282bf)))) (q (q (q (w 0xa20bfc5990036 0x5fe0bf818f8bfe 0x220c0098c8b1069 0x5fc496801b0026) (w 0x13400d417f831e 0x5fe0c7817f036b 0x96012819900f1 0x2ac709832518c6)) (q (w 0x63e1f480850b5a 0x4cc0558e130049 0xbb44f6402582fe 0x92099c62b1696) (w 0xfa439c8133031e 0x3552012c17f0486 0x6c43a241338c62 0x5fc2f280db0266))) (q (w 0x1e42a785ad0022 0x85403c4025804a 0xc2012c02501b7 0x20fc696817f0362) (w 0x9406d8079125a 0x24b410980aa804b 0x1b7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18791727109),(1,8120664105),(2,8458710684608607181976158515478552),(3,30829305680793253087166468),(4,162730942472197),(6,1441220606476812317),(8,1785946),(9,16711131221),(10,945881093495041116935261749252),(11,8043748805519258910875),(13,16913473660),(14,145138219417609),(15,145140366901257),(16,145140367032329),(18,1121516166533537917),(19,5192893617573557370566395716550824),(20,2039932),(21,74957828385990761108455442),(22,1531292598487629901),(23,37481164925490042734084100),(24,15704498285),(25,170427993464851),(30,126450683060265),(31,15906611389),(32,3449189),(33,11806880069860931059744),(35,1053925882802642965),(37,13691617436),(38,16711991421),(39,8120868893),(40,1058457525413044379),(42,222656339492894),(45,1752110268680986670),(46,13825851550),(47,544989986441961492),(48,8671010151173256044702),(49,960744240543708546108982722564),(50,11843309647113013018683),(51,130857454854342),(52,1153060609002922204),(53,762655699263944317619381968921),(54,175929981460525),(58,15237519570472432033883),(59,104576031423285595912945741),(60,2040038),(61,3357699267572028088339),(63,409875398806200345),(66,118211594346655),(67,4464526443738176921625),(70,7010587002960048496790),(72,11363739344889084264477),(73,14130629348859973353501),(77,1270046982769172501),(78,968389381894029367),(82,10256777031044749778962),(83,307042983687591145357162283012),(85,1121528263040737480),(88,66528037527631),(89,8892402629447102455981),(91,4612181464970041155644),(94,1297054836503805975),(96,139102516748460),(97,20737662980),(98,7017978670445036409790575547867140),(99,1747438439814627332),(100,1769956437951479812),(101,7859258839086572707991),(102,16711598134),(103,15436021862),(104,136905305702511),(105,120960574849045),(106,7379521876186828554388),(107,484618589338174626597261366267676960456708),(108,27985420329),(109,1121523315976626389),(110,1153060608600088764),(116,15237433993832704942106),(117,136905372385432),(121,129758010237125),(122,1783467236833591300),(124,210022224814281),(125,8458019849992731988930737840832516),(127,229264885522491),(130,563016479982190621),(134,14315236411078370099204),(137,1040453574143393999),(140,210573187850299),(143,129207448936637),(146,107605245117662175701565479),(147,13909331453325797982212),(149,6308716564),(151,210027525103647),(152,70729982375910297180004411),(154,117277168241966118926098436),(156,1153042464845824152),(157,544992183451983894),(158,9298240003518651613279),(160,4169459615997104939049),(161,118781573882037241345441796),(167,1657386792527945775),(169,12483231802),(172,129206911983799),(173,16711630906),(174,1788045606406217762),(175,3615971711097166585887),(177,126039667234714750282424411),(178,9150620988537844490281),(179,16106610729),(181,7870307809692352189634166256762884),(182,136901412855862),(185,886396200846194710691126198302),(186,8781690634857973473449),(188,2039893),(189,108210888596563415215185955),(191,16711844023),(195,25503285373),(196,10847144907794660253730),(197,10847144912193109418018),(201,69823399110542519071817881),(202,100067035119783),(203,2877899259225504448536),(206,1373639670742876164),(207,1121523315238412489),(208,1040449724912836761),(209,128651250049084),(211,68726725189657),(212,1603451898894409763),(213,1080992567657357396),(214,614090803816416128958354473145),(215,14315177831297999798312),(217,30830486299436118354182174),(218,16913473766),(220,8560118007651766681736),(221,8634040063344364929092),(222,8458710699116233602738718129750020),(223,71939609631215274062962862),(227,235231277369251942769885536290),(229,16040845503),(230,131957100691567),(238,1342130966160039973),(239,72846562326918214364504173),(240,27985420347),(241,21477359661),(242,11216124833512066236456),(243,28186746884),(245,127008492937417),(247,72544183298066368863518886),(251,66527701794852),(252,1058472920119468215),(253,224855362748446),(255,968389382498607257),(260,1765473183785664542),(262,1071984270166909129),(266,136904701305001),(267,1085498367583641769),(272,33551639439835496391606276),(273,72544183298066368863781062),(275,68726725263420),(277,213860246470686),(279,14021128846213328314451),(282,11216124826914795126824),(286,130857723322538),(288,8560329705973794521246),(290,129758144454843),(291,217708537167902),(292,215509513912350),(301,213857293451268),(304,841827035218026043279140995076),(305,69822882502625414641688712),(306,68727060938859),(312,64684541936387270162825371),(321,544958097450631176),(326,264946674236744958718098243588),(330,441399498229907481),(340,7971779290015281558481987357081604),(341,1769956439092584452),(343,169328750469161),(345,1085496718316462281),(350,7600905337914900496554),(357,25301065732),(359,68725181194244),(364,218255339962372),(371,136905305309352),(376,120960574849203),(378,140754468823228),(381,544985588395778121),(386,225330175238654026754770034692),(390,968389381827518617),(393,118210789032088),(394,8389599236),(396,1058472919313989790),(398,1468229559387799623),(403,130857387475110),(409,7584178250),(414,216056316706820),(415,767556375221621368084616118290),(416,7221379717263090432829185857912836),(417,8191345271159337296032),(418,28110846098317549125206020),(419,216060678782980),(420,1751946989861617668),(424,1387163117297508421),(425,1085478024403820697),(430,139104932765883),(433,8389361684),(442,130306558042301),(443,12765570287405265166362),(445,544985588395810893),(451,126034501605920164077453380),(454,24483625881584896529629188),(455,8855405546412485181637),(456,68723168034820),(457,1769961388371099652),(458,8117535783464170078360),(462,3252519),(466,1477241706377764937),(469,1720571877149917263),(470,8818602140153620652183),(471,382843903960907794),(475,1135043461243666541),(476,990912328840634522),(477,130857454854359),(485,1513254010252525640),(486,441403346722111556),(507,1135039055815188583),(509,229254751756324),(524,227054990286903),(526,1540278906819698713),(527,1787979085415464964),(537,1837513183423201352),(548,9297915686064854237282),(565,255041340828965974745089818628),(571,121510733455532),(574,227056064094293),(575,9335110968170039959705),(582,1153060608600088763),(583,1747458785141817348),(598,1387237339365720123),(600,11438062307270450151536),(602,213862461562910),(603,66527702081604),(605,117111143104660),(609,139103053521067),(621,1878069770264944722),(628,23892639749),(634,138552827101204),(635,72846562137745039782396073),(640,213861655527428),(652,1387225244737634363),(654,563003835665784909),(655,841827035144198526891075059716),(661,68726724976682),(682,1711436585461522509),(683,1720513612228640892),(688,9445818464107142906061),(689,27505866567068587129004036),(690,139104127639708),(691,1261041432714747912),(692,139104396091548),(694,138554573168874),(695,71939757254703061325463722),(698,107603253283638882507440213),(700,13355951675504417628234),(701,120410818961567),(707,1085496718383702055),(708,13208350698567593484326),(711,117278939093348055045603332),(715,132507192090782),(717,8892402627246200119465),(718,132507192058014),(721,8781690621113876734121),(722,8744747599968431603867),(723,1121523315506847913),(725,27716632611),(733,1085498917742534847),(736,14698586308),(738,13135613073079688339529),(739,70729539982847188329472058),(741,481936843014291526),(746,68726724984868),(747,8707921675710759395486),(749,28991832146),(763,66527634874453),(768,8389599261),(772,1117002666804420677),(774,1121524965579645097),(783,8389492830),(791,14093816933753324683294),(793,3505286745255513014302),(794,3129567),(795,37480131907816965250711556),(796,1720545496387960887),(798,3137657),(799,88521290481813),(800,562996686625120260),(803,544982289659535380),(805,3547457),(806,34155032438489284604035076),(809,3252489),(810,3318025),(811,68726054076420),(812,68723167903748),(813,11437445244295531913220),(814,307042983687591149205452980228),(815,124809335447700),(816,13909308950172611829764),(817,61151384105179070044943191091162890268),(818,6490650871193495840607651783475224),(819,767549121297665209996901842948),(820,28253634642),(821,28723396690),(822,4169387545756266995716),(823,3514711),(825,37782916783066031587999818),(827,3252503),(829,562997785868312580),(830,1878069771271569412),(831,27716886635),(832,25636249679),(833,3514649),(834,8388771844),(835,21475319856),(836,3219739),(838,94911671576630870917103653),(839,3514715),(843,3186983),(844,122060220588185),(845,4058747620859629420617),(846,120960574963913),(848,471007293728267009061107150070535707639836),(850,3449129),(851,8120664084),(852,139104395952316),(853,25692219515670119061798916),(854,3219755),(855,8744747599968431595675),(860,3136288790293841616900),(863,3449141),(866,3547445),(869,3449143),(874,3416379),(876,27808651527893741491011610),(877,3547451),(878,8892375605649576738984),(882,8388902916),(888,544997684701659216),(890,8388943876),(891,1441218408460599341),(892,3481929),(894,8458710628695492840857334798581764),(895,3219787),(896,3984879570974465622036),(897,3416411),(899,1135035764393869433),(902,27716763730),(903,3449173),(904,7382818854),(905,382851052867125268),(907,1751961284318208030),(909,3449175),(910,1770110373874253828),(911,27985199186),(912,3219805),(914,1071985919098699949),(915,1720424541450518558),(916,7221349935676132313813192670330884),(923,3416421),(924,124258908332215),(925,21072666650),(928,563006583773519876),(930,131957099790447),(931,463920795237392457),(932,68727597604893),(933,28110846098317550266187780),(935,3416427),(939,66498779238544706291056793),(943,2988723862498156331038),(945,227054990303311),(948,3481969),(949,94909384761421351925284923),(950,1067474072261771469),(951,732936674438918812053525200932),(953,9298240007917838966981),(954,117112082825373),(955,1324112719359836199),(959,3449209),(960,126041954748135061550940215),(964,15772328114),(968,195720318378052),(974,231452902391833),(978,169330495225881),(980,227056735150159),(1020,195720318345257),(1022,1531274456545697812),(1030,13134626769917887266893),(1032,1117009269243183173),(1037,139104396075221),(1113,1040442027123564713),(1114,968389381894627481),(1115,130857723322565),(1116,8120975442),(1117,113262516986039),(1123,1040453574143393993),(1125,25502392433),(1126,3375225),(1129,3383607),(1130,66526292402201),(1133,129758144454826),(1135,579387977797812130688010534940),(1137,1139541013624758459),(1141,391859900852396057),(1144,170430141227033),(1147,20670750756),(1148,3481959),(1150,8120655892),(1151,66526158225433),(1154,140754468577483),(1156,563010433741979690),(1157,68726859587658),(1161,120960709206164),(1162,195720318345252),(1163,1603335349118509092),(1167,3285291),(1168,53171269989661964575387041703240310802),(1169,1400645875143065636),(1171,23958790251),(1172,3252551),(1174,16712081639),(1175,2523141),(1181,508954592152248393),(1183,991342),(1184,12766142246207812681802),(1185,60479716966482),(1187,3383390),(1189,991326),(1190,195719982514212),(1191,169327206801427),(1193,3416405),(1194,77380144848943669944098985),(1197,3383679),(1198,3137913),(1199,8121098343),(1201,6107619350),(1203,1603328201487360020),(1204,187473980850217),(1207,991237),(1209,3514709),(1210,8389599345),(1215,3416445),(1216,186923084324869),(1218,68727597662268),(1220,20737540190),(1222,3481897),(1224,1531271707766587417),(1226,1603350194404778020),(1228,186922815889413),(1229,111063963566259),(1230,3129423),(1232,1040453574143320214),(1235,25636511847),(1238,3383639),(1243,8121073758),(1244,3416373),(1245,175929444237353),(1249,27917778976),(1255,196819494158374),(1257,196820165517382),(1259,140754468831419),(1262,9298276034515498369092),(1263,1044962121572991129),(1264,118207567093831),(1265,13135613054937746448420),(1268,1153060609002741970),(1272,14094708715207343521847),(1273,138554169589859),(1274,544982289659494420),(1275,116556353429509),(1277,633898146455076178234317283486),(1279,1612345298024849487),(1284,3984960641266122113097),(1286,68726859595868),(1287,169330495422489),(1288,25502392412),(1289,544986138151632916),(1290,122060220833989),(1291,12618036868861838139465),(1292,8389599340),(1293,195719647174733),(1294,1603340847549161545),(1296,8523251546600273944726),(1297,20670013476),(1298,21475319840),(1300,27918164071),(1302,1085494518219350199),(1303,112162871017627),(1304,170430141227039),(1306,21475205157),(1307,1603350193397997645),(1310,210022828949734),(1311,1085496718383702182),(1312,7382425638),(1314,195720251088973),(1318,139104396083420),(1320,1603340847549096009),(1323,1058448729051619482),(1324,59380205240361),(1327,9150666053124642177132),(1328,23891632173),(1330,66527030861909),(1332,544989436686442532),(1333,210014305083486),(1335,1531274456680013892),(1338,15571149015),(1339,1657386792662171689),(1343,544987237797502998),(1346,1826937),(1347,169328817545236),(1349,3449191),(1350,15533275520426828382293),(1351,229256563744853),(1352,441399498230013988),(1356,136904164745400),(1357,68727597834332),(1360,1724940787072729168),(1361,1121523315238387913),(1369,53881573179433),(1370,15772377266),(1371,8120918103),(1373,50033617985561),(1374,76170850031399920573841494),(1376,195720653922345),(1377,1612349146651091017),(1379,127008492937426),(1380,3129583),(1383,15168348338),(1385,1657393389933281360),(1386,15705358435),(1388,968391031162060952),(1393,1720513611825987708),(1395,16980353196),(1397,25636298783),(1399,131957302050973),(1400,8523251547150365376681),(1404,210013902397534),(1405,27985092643),(1406,14965727254),(1407,68727597793340),(1408,9298014799895098245269),(1409,1135017065582338117),(1412,1053958868621434964),(1416,1071985919434211494),(1417,170431751839791),(1419,9335110951675620638893),(1420,132507057873052),(1424,8523251548799699968169),(1425,486447589735702601),(1426,8892402627248079315142),(1428,8892402629447102578844),(1431,20670013481),(1432,1878127502812692562),(1433,27985240146),(1434,126458065084500),(1437,53881573171241),(1439,25703497810),(1440,6577438802),(1448,8120655913),(1450,1657386792661942313),(1453,20669898793),(1457,20670013460),(1459,999917328870596761),(1461,169330495225875),(1468,7382458394),(1469,25636511851),(1470,1531273906789957709),(1471,195720318058537),(1472,10920801280799883444249),(1473,20670226461),(1474,169330495414301),(1475,391859900852396051),(1476,12617982821817884336153),(1478,128657222557782),(1479,1603340846676647972),(1480,14765695124),(1484,1333126515751460900),(1486,136355146301539),(1487,70126220951342273326072006),(1489,8523364151435908800665),(1490,414379000178638868),(1491,228712848703543),(1497,1261054626854281224),(1504,46734143463449),(1507,1085494518957334697),(1509,1117021365884354671),(1510,1540282755445858323),(1512,2580789),(1516,1270064574820999191),(1517,1080990368634101844),(1518,25502392365),(1520,20670750761),(1521,8120508436),(1525,10403119253),(1527,8781690634857772146863),(1528,9335124487216131694765),(1531,1414162721406099475),(1532,28253675602),(1534,1540282755446382662),(1536,169328817414163),(1537,139102516822164),(1539,120960709206212),(1541,8117526774614708150424),(1542,120960574963915),(1543,1603343595455750185),(1544,563016479713960013),(1551,139102651064468),(1552,25636511791),(1554,1085496718316200105),(1555,508963388849315913),(1557,14967038126),(1565,175929444237359),(1566,93702007797178550087516178),(1568,12101573061447455899656),(1570,25703719025),(1572,8389533799),(1573,27985068067),(1574,28253503523),(1575,59380205240388),(1578,175929444130848),(1582,855786745484386458),(1583,117112082505876),(1584,53881573138454),(1586,131957100691577),(1589,382851052867125273),(1590,391859901389307929),(1592,9445872493556225515707),(1594,842274297670394025),(1600,25636331607),(1601,27716706391),(1602,20737384535),(1605,8389533737),(1607,20670554132),(1610,13135613063733839470612),(1611,486426147178225700),(1612,1333127614860410916),(1616,1896059428487593992),(1618,66527702040617),(1623,210027525103663),(1624,2523181),(1628,1531399801005580317),(1629,1531271707766693965),(1630,21475229725),(1631,210014304919631),(1632,1531274456948449300),(1633,8121049170),(1637,70729097265501269090730138),(1641,7018411948854286449054533474811925),(1642,229256563843149),(1648,68725651243028),(1649,68727597604889),(1652,20804984887),(1653,1540278906820091977),(1655,21475860528),(1660,131404458803358),(1661,14647174186978827886626),(1662,136904701190297),(1664,1531292598890307604),(1667,1720507013413077083),(1668,101561870416186148748034056),(1669,229254751756307),(1670,175925887361063),(1671,169328817528867),(1675,131954214576300),(1676,25635856415),(1677,954855488368574523),(1681,188022595969046),(1683,25636331551),(1684,208915598630941),(1686,8389492777),(1689,20669898772),(1691,382851053202513940),(1692,8892402627248079167657),(1695,1720437187243892823),(1698,1062978720179380399),(1701,20669816852),(1702,25301065757),(1703,210014103592991),(1705,103915862605979),(1706,210014103625815),(1707,995399983804268701),(1709,169332106354748),(1710,23891640325),(1715,1153054010657964233),(1717,16980517051),(1723,25636429871),(1727,6577414231),(1729,1711436585126027349),(1733,21475729453),(1734,129207516233947),(1736,562997787881824281),(1738,544986138285875268),(1742,208915598581789),(1743,175928102060061),(1752,9150409311109021220904),(1761,195720318345284),(1765,4058770141606545268804),(1766,4058770141606545367113),(1771,1071985919098437707),(1781,1477242805352472646),(1783,9187550532427431878822),(1785,14832804012),(1788,9335124487216131555484),(1795,76473265944737115440373916),(1796,139101912670395),(1797,56630352240681),(1799,1053959968133062742),(1800,1080990368768319574),(1803,968387181864665239),(1804,8523224525002509721750),(1806,117112082628756),(1807,72543740522151658934304928),(1809,103914654646424),(1810,131407411994782),(1815,1071983720075550886),(1817,1157547714076623044),(1828,1139540462862434491),(1829,1878054927059312663),(1830,7382777938),(1836,210028196233247),(1840,1080981572541087827),(1850,122060556427461),(1852,122608030015637),(1854,11585672273259821236250),(1855,1135043461647220856),(1856,1711499815500619836),(1859,1603410121479520324),(1863,999917329071849630),(1866,1135039059976323196),(1867,1117024661466841208),(1868,53881573138470),(1870,1139539913106489500),(1874,1720503715952754772),(1876,1080980471285088340),(1877,1135024768069632083),(1880,8707921672961711890605),(1888,544982289659494429),(1889,544982289659494425),(1897,8523251547150365376687),(1900,7584178217),(1906,138549740404773),(1913,116559507521573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2232427 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1702012c0250051 0x90c1f585e305da 0xd8a012c17f004a 0x103c22b813380fa) (w 0x1e241f682eb05e2 0xc2470f417f8036 0x283422b8409060e 0x16ec02c8137028a)) (q (w 0x14fc2bb8cf90a86 0x9400d817f0a82 0x1e2414984d907da 0x2c5c0da405986ba) (w 0x16402585df09aa 0x2cc3b9840e826f 0xfb402581371bf2 0x4de02c8b911aae))) (q (q (w 0x4dc1cc838b0a79 0xd8c00d41379722 0x115c6ab823d0aca 0x4de09b807d00b2) (w 0xfb42ef8c0d0a81 0x2ad209bc789026e 0x11dc02e83b90532 0x5160e881cf0af6)) (q (w 0x5fe09b81cf1be5 0x2b3c0bf82ed0811 0x23c075418f87da 0x187a0ccc5df1652) (w 0x1dcc4cd832d027a 0x514012801b0332 0x4dc29b8543031e 0xfb470e413d86ba)))) (q (q (q (w 0x4f609e8137039e 0x37cc07581510ead 0xc24025835d0ee6 0xa3c0e780251336) (w 0x17429b818f0532 0x3ae09b81d1027a 0xba41f6817f0811 0x1dd402540eb81d6)) (q (w 0x4f629c88b706ca 0x177c0e783ed01d6 0x1db2075c137031e 0x30ac21241458732) (w 0x514025877505d2 0x63c2ef80eb027a 0xfb409b81cf03a2 0x1146ab85a481d7))) (q (q (w 0x4f618380aa826f 0x103a0a2c3e90812 0x51422b813d0266 0x4dc2b28b190036) (w 0x16429a8375053e 0x5a099c3e901d6 0x177c75888db05de 0x5e0e7829b053e)) (q (w 0x4cc00b82910f11 0x2a6209ec05907d2 0x10a421283130196 0x177c758811f05de) (w 0x5c012813d18ba 0x5e02c83e90266 0x32e2ef82eb1d61 0xfa400b84090f12))))) (q (q (q (q (w 0x37cc60340178266 0x5e00b804b0612 0xba456c808f1c39 0x5c1f48775008a) (w 0xed425e4017804a 0x1afc647411f8782 0x51c24886190f42 0x74400d811f00ba)) (q (w 0x45414f8617016a 0x1f408d811d011e 0x5c2bb802518be 0xa205ac05901d6) (w 0x4424a8989191e 0xd7412284f5022b 0x1f400b80eb0aee 0xc24065804a823b))) (q (q (w 0x1e2405a811d081e 0x12c08d840c816b 0x80401f84090612 0x16405a8535053e) (w 0x16409b403f81d6 0x187a05ac03f0532 0x13d408a8d8d0922 0x6c00b80eb0aee)) (q (w 0x2d42b2840d00fa 0x283200bc5430f12 0x355c2b2801b08ae 0x15dc02c8543002e) (w 0xfc3c4829901d6 0xbac08e840e802f 0xa6426c80170a7e 0x5e1f6803f0f12)))) (q (q (q (w 0x150201fc0a1068d 0x2d60ca805985de 0x32e01484ed0099 0x141427d80b509f9) (w 0x220a05ac4d50b2a 0x32c43f80b51916 0x4c00b8835004a 0x311444140b58052)) (q (w 0x37bc2bb8a3f0c36 0x1354286839102ee 0x4c00b80b50f72 0x13401280cd0052) (w 0x1d439a40178052 0x344132888280eb 0xa449680171102 0x32e1ae80b582f2))) (q (q (w 0x95a075c0170c19 0x15e02b81ef02ee 0xba4033811f0481 0x103420480570c7e) (w 0x1b2c67e850d019a 0x6c50884570f42 0x186c3cf897f0196 0x5c05a892d01a2)) (q (w 0x9605a83ed004a 0x197c03e8d7f09e9 0x284422b8025098e 0x25fc00880cb0036) (w 0x344075861b0f3e 0x6e00b80b5125a 0x67c05a892d0155 0x88a00dc0b50036)))))) (q (q (q (q (q (w 0x129426b82e901e6 0x11bc2e08e750ada 0x2d4496835d002e 0x20f45f08412804b) (w 0x115c743867d05f2 0x1afc4bf8d5d0c06 0xfd43d0879f0082 0x223c03a8ac080af)) (q (w 0x35545c6888d106e 0x15e00880570c32 0x344014801b01b6 0x9400b80b5125a) (w 0x24b455180aa80cf 0x34402b802880eb 0x1d40128017125a 0x19c05a801b0bba))) (q (q (w 0x6c01880288037 0xb9c00bc079002e 0x4408c8c808037 0x5c0ad80790b4e) (w 0x270a012c01b0052 0x13d407f86590176 0x17fc0ad87bb1042 0x15e01480170576)) (q (w 0xca410685770139 0x3341f680570156 0x1e410a8cfd0a1a 0x13200dc01b004a) (w 0x6e00d8029125a 0x56c01480131a36 0x2ec3424025802e 0x8540b6404d84b2)))) (q (q (q (w 0x1b2415682e1009a 0x5c0ad80ff0dc2 0x33f440f40178052 0x6c3dc8079002e) (w 0x4e01280290026 0xb944ce8d27032d 0x5e37187a1197a 0x6e298828d0a5d)) (q (w 0x960e882d109ed 0x14e2014c1fb0ec1 0x22a2026c53b00a2 0x14600988b11212) (w 0x2cc202bc01313b9 0x19e3be84ed0cc2 0x13ea03ac4cd0ccd 0x2d44421407985de))) (q (q (w 0x27600988b110d2 0x20aa055c0130a41 0x4c44240b58026 0x32e00988908177) (w 0x22c2066c01310ed 0x4c45640d18026 0x3ae009885481b7 0x1f12079c0131151)) (q (w 0x4c42040ff8026 0x466009862c822b 0x6b208ec01304fd 0x4c6d8411f8026) (w 0x4de0098e968267 0x39fa09ec0131cf9 0x4c54641458026 0x54600983b6828f))))) (q (q (q (q (w 0x18220adc01314bd 0x4c408416d8026 0x5fe0098b9c82f3 0x58a015c0130055) (w 0x4c0b241638026 0x4e0098bca82cb 0x63e056827304d9 0x87411285df00b1)) (q (w 0x30ac0c6808d031e 0x2b41f88b67116a 0x6e468b8af080b3 0x2360c888b304c6) (w 0xcbc71781cb0859 0x64470c826f0bbe 0x63e2288010831b 0x2320cbc44d0021))) (q (q (w 0x632011c0230a1e 0x3fa046c0ad07e2 0x25bc07f40ad93ee 0x236139808c831b) (w 0xaf2089c3e90225 0x135c71741998486 0x3e00786aa833f 0x1da0d6c00b0d71)) (q (w 0x1124068407787be 0x6d631489e88363 0x24a0d0c1a10db9 0x357438e409387be) (w 0x26004816a836f 0x420b5c3810e51 0xfbc00841b987d6 0x74e1f980108397)))) (q (q (q (w 0x420eac3670021 0xdb400841d786de 0x7be237801083b7 0x420f8c4710021) (w 0x11d400841fd88e6 0x81e25180108407 0x42106c4a50021 0x11e40084213894e)) (q (w 0x3c60788010842b 0x42077c0ef0021 0x114c0084219889e 0x44e25481128023) (w 0x5aa0d0cba30341 0x6e40da4035806a 0x16cc1bf85b682d7 0x32ec1bd86328437))) (q (q (w 0x179c3be89530746 0x133c6868588843b 0x88e5848882843f 0x896079854501b5) (w 0xa2c15580e50491 0x107c07a4229850a 0x65c73c80108463 0x68628381a0846f)) (q (w 0x31c27083490805 0x2245c187a51a96 0x8f625a861a8473 0x65a074c0e90e15) (w 0xa9c0a9423f83a6 0x188c24c822a8483 0x38c29281c3018e 0x916143828501ca))))))) (q (q (q (q (q (q (w 0x54c153817f1565 0x94608a80bb07be 0x91636b87a10489 0x14a429385630db1) (w 0x98e1ef866909a6 0x1302132c4910431 0x542133c3d1041a 0x80c025426d8906)) (q (w 0x98c12241f183e2 0x35ac3088153054a 0x18a40fe854b0a9a 0x3cc07f854302a2) (w 0x80e13680bb08ae 0x250a122c495142d 0x42431b426387be 0x150c1018a4c84db))) (q (q (w 0x388c25f415182a2 0x9c2101cb67010a 0x385c135426f852e 0x33040fe426b9da6) (w 0x7f411f427188ae 0x38c07483fe847f 0x84c6a940e388ba 0x8fc00885e30c2e)) (q (w 0x54411240e983fa 0x896077801082a3 0x9d60ed820d032d 0x1c940e981f1032d) (w 0x76c29c407980f2 0x7c60eb801083b7 0xf1c2c08aa1197d 0x28c050802a84ef)))) (q (q (q (w 0x9ee188842084f3 0x92213ec32f13bd 0x9fe4ad876315d6 0xa2629c81d50095) (w 0x76e26a859f03b5 0x1c42104c5830411 0x14e2146c591030a 0xa2a147c1d709b2)) (q (w 0xbac20841c5838a 0x8644828a2e8523 0x183c3098201032e 0x3a7408782908403) (w 0x2172087c2150372 0x301c0bc4215850e 0x1a6c62780cb05f2 0x16142918151099e))) (q (q (w 0x5445044293819a 0x2ec1ef84570a46 0xa5e06681fd0906 0x54438687350ff1) (w 0x120c05d83df0a46 0x255408a84cf03fa 0x2b9c2b5862907ae 0x22ec0c94297852e)) (q (w 0x296408a41ff83fe 0x18a44eb42998a12 0x94214fcae70ad6 0x15ac31485cf0476) (w 0x1674091801a8477 0xa645c2823b0aee 0x1d440a9815101fe 0x5fc38686bb0cd2))))) (q (q (q (q (w 0x2b9c05d83df0a46 0xa5c06781fd0906 0x12446b34123853e 0x18a41498af90477) (w 0x6e420642518246 0x8641c48e32852f 0x6e414b8beb0022 0x5360a6864c8533)) (q (w 0x1e4213dc49d04f5 0xa7e1f4840905f2 0x27c4b181b91805 0x452151cc1f0196) (w 0x8dc14b42ad9db2 0xad61f48394852f 0x32044468b7b111d 0x17c43bd895b056f))) (q (q (w 0x6663578198857b 0x532163c2eb0021 0x3204410414b8296 0xb7c0a582e0829b) (w 0x2d455d80ca8297 0x2fac10c42cd81d6 0x31c4605801085ab 0x120c7048299120a)) (q (w 0x38cc10c42998372 0x89407782eb05af 0x2fac14842258372 0x18742488219032e) (w 0x1dec4ad81b90906 0x25c0db42918bd6 0x212c24d820904b2 0x3204683894b0c36)))) (q (q (q (w 0x120c30b8543029a 0x256c3be87370522 0xb6e2f5877b11a6 0x534683899d0295) (w 0xe42a8812685bb 0x12c464082dd1096 0x192c3bd88d312b6 0x1e1434180010f0e)) (q (w 0xa4416d82a50bd6 0x2d8a093c483056a 0x894151815300fa 0x3ac2418e9d01ba) (w 0x2fc17e8c408523 0xa94170824d0296 0x36c06680ff0522 0x1e8413d8b7b01e6))) (q (q (w 0x26e437c866f0dc6 0x1b3436786cb12c6 0x32c478809f0d92 0x3ac06d80b5019a) (w 0x2fe2418127056a 0xb6213dc1b90401 0xa9c12380971a1e 0x2174657825904ae)) (q (w 0x32040a6849b1096 0x18744ce849104f6 0x26e44ad88d3125e 0x5362f5877d0ef6) (w 0x9ea148c3e90369 0x32c166809f15fa 0xa440a680eb016a 0x120c05f86291ad6)))))) (q (q (q (q (q (w 0x300c5f582c6813f 0x2fe24181b90812 0x114060414d857a 0xb1406040459d3a) (w 0x9041264045808a 0x6e4601807d008a 0x1e845bd8c8101e6 0x23c436486cb1372)) (q (w 0x301a022c0b50906 0x36c02280cb060e 0x27c241812701d6 0x131408b86a8808b) (w 0x11431483d70272 0x65a022c483013e 0x6e420482eb0c6a 0x1dec4ad8483056e))) (q (q (w 0x120c23f409f8bd2 0x49e60681968183 0x1442e41398372 0x4e4640849b1096) (w 0x30430e861b0922 0x27c02280b90906 0x1dec469895b0efa 0x124450a409f8bd2)) (q (w 0x17a43bd895b0c3a 0x27e241809f180e 0x90617582ed0a7d 0x9e213dc2c903e6) (w 0x33413b814f0352 0x1da43d086cb0082 0x32c06d8b7b0f46 0x1e84365825902a2)))) (q (q (q (w 0xa7c06d80f316f6 0x2dec3d0804102a2 0xb820a7c0db01e6 0x321411b42778202) (w 0x102403e82eb049a 0xa9c1f684831806 0x3ac0a780c102a6 0xa7e04f80450906)) (q (w 0x9ee74e856504f5 0x32c4898c07011e 0x3ac0a780c1053e 0x1160228483013e) (w 0x11602283ed0369 0xfb402284830d39 0xa845f5840c808b 0x12e121804b03ea))) (q (q (w 0xe5c2088beb1995 0x126121804b0092 0x120c14c82251d39 0x257c445404b891a) (w 0x1140fc8d071902 0x12c2f3877b12b6 0xb5a04fc3ed029a 0x37414b82eb021e)) (q (w 0xb1c20840c18906 0xb5206ec11b0222 0x183c12084111c66 0x374164856503e6) (w 0x2172060c4830182 0x1dec4ad8c8111fa 0x53404f80c10bce 0x27c03e840c813f))))) (q (q (q (q (w 0x185a04fc3ed0906 0xc2470440c18332 0x4e4008820d0182 0x120c204804505d6) (w 0x37626b87388183 0x18f46aa81bb111d 0x30406e847f039a 0x27c20482f9008a)) (q (w 0x9ec15e40c18906 0x23c17580c1046e 0x27c2418c030812 0x1860548060813f) (w 0x12204fc3ed013d 0xa64025861715de 0x37406740498906 0x36c0668049184e))) (q (q (w 0x150c70340498196 0xbe4067857f1b96 0x300c204808f01ba 0x36c06684830092) (w 0x192c61d40498196 0x24ec3d384cd0056 0x32046bf807f00f6 0x33405a80bf07c6)) (q (w 0x54c15380cb01b6 0x1b542b2876a8097 0x35fc3cf84c702fe 0x23c17582371902) (w 0x120c0258c030812 0x1240a982a70196 0x1a741f6809f008a 0x9cc01140498906)))) (q (q (q (w 0x1261f680488047 0xfa420482ed0e71 0x4ac0a9404b8906 0x12f403dc4911296) (w 0x120c204807d071e 0xfa4042863f0096 0x1fe0228049183e 0x1fc03d83430849)) (q (w 0x120c204807d0096 0x1141f480850c7e 0x1022025c049183e 0x12c24183e9061a) (w 0x852022c0450092 0x2e34153870d0872 0x1874024c49510ba 0x1b540228d6b1036))) (q (q (w 0x17ac3bd895b0efa 0x32c0bf8d7e8097 0x114025816a80f7 0x11440d816b00f6) (w 0x12c14880448097 0xa3c0788596808b 0x13641b285388097 0x1fe2a88a5080f7)) (q (w 0x1cea047cd0d000d 0x37c132409f81ca 0x1b54430873b0c3a 0x2fe3bd895b0efa) (w 0x3062bb830f0b35 0x2d206ec0910c6d 0x2e0c31b410f883a 0x298457d8a450a3e)))))))) (q (q (q (q (q (q (q (w 0x1cdc45387c305fe 0x17ac3be89b912a6 0x1142ff88751106 0xf7c66188a68237) (w 0x46e02288830236 0x17a4095c67f0ef5 0x9220a7c11b029b 0x349c05880c91842)) (q (w 0x13c658802f05f6 0x1df44dc87c10bfe 0x21cc2f3877b12b6 0x1140a788810236) (w 0x5b449387908237 0x36c0a880450176 0x65a08dc11b01e6 0x53e10381fd0396))) (q (q (w 0x58c2bc816b86ae 0x7f430b41978e9e 0x6d65fb83468333 0x1acc5c78a1d03ba) (w 0x154124822b091e 0xf745758ec113ea 0x6ee17f899d1842 0x164a0f9c2ab0295)) (q (w 0x28c458980298052 0x286c51a865c83eb 0x21d43e18a690aea 0x13240fa861a842b) (w 0x33ac65c8d95042a 0x254c39b888f1cc2 0x26b4469895b0efa 0x17ac3c3864b0ef6)))) (q (q (q (w 0x7d643a888305fe 0x1b42ae82fb0e4d 0x15401487591b86 0x1dec4ad877d0e6e) (w 0xbfc2f587870c96 0x3bc7048e9c844b 0x72c0a7821903aa 0x349c11bc20703fa)) (q (w 0x9041d282248483 0x1be429185ff1626 0x1dec469895b0f06 0x186c20a88750bd6) (w 0x256c29185ff03ea 0x214c44185eb0ef6 0x75c11f41f5808a 0x341c30e8491047f))) (q (q (w 0x20fc0c8819e84cb 0x228434c88291702 0x164410582111856 0x15dc3c1898d040a) (w 0x99420a8241044a 0x1dec4ad85230bfe 0x21d43c186f9074a 0x179c3bd895b0c36)) (q (w 0x11408d81f51106 0x37c0908e9c833f 0xb7c1458149054a 0xa4105820f05ca) (w 0x7f410a807d0992 0x32e46ca849f0c8e 0x17fc4478e611a0e 0x1cdc17f894b0a46))))) (q (q (q (q (w 0x192c3be86d512a6 0x256c4ce861b0f0e 0x21d444185e70ef6 0x186c10586868293) (w 0x8940948a2483eb 0x252c0a4841503ea 0x267430d87870c96 0x220c2f3877b12b6)) (q (w 0x148c0cf886510ea 0x4a62ff80450236 0x1c7c05083470411 0x21ec12c841915d6) (w 0x526469895b0f72 0x1e043bb819b0155 0xb920cfc2570e3e 0x52c2d7848f0206))) (q (q (w 0x107c03f833f0352 0x8dc0cf85d907ce 0x904123822b073a 0x1ee42c185810aee) (w 0x21fc20a873710d6 0x37ac0f941038afe 0x4bc1878209000a 0x1054081885b13e2)) (q (w 0x256c469864b0292 0x1e0c3bd87870df2 0x1ee42c085ef0efa 0x15fc43f84d510d6) (w 0x744168856e800b 0x8fc109820d00ba 0x64458841038486 0x135439282ef1d52)))) (q (q (q (w 0xaa407082868293 0x11a41c340e18556 0xe41e4855105fa 0x1b541a3836101c2) (w 0xa22070c7210dfe 0x1fc15441a98aca 0x6a407b873701c2 0x216c57582090292)) (q (w 0x256c3258c810206 0x179c3be877b0f0e 0x15dc29185ff10f6 0x135443587b90b02) (w 0x322070c57f10fe 0x52c15c848f0dee 0x32203fc7b900fe 0x3f422041499962))) (q (q (w 0x52c1af81490216 0x1fc2ec831d1bd6 0x26e438186f90c96 0x1df43c187870e6e) (w 0x24a434c881f0bce 0x91c11584910dfe 0x148c120861d0412 0x21ac3dc85830b02)) (q (w 0x13544248103082a 0x1fe2bb857f10fe 0x52c41a8059103d 0x3f63dc82ab1376) (w 0xf2417e831d0671 0x824123892901fa 0x10542c185810afe 0x1874096873a81fb)))))) (q (q (q (q (q (w 0x1fc42d80fd025b 0x1b5437c895b0c96 0x1df43c1877b0f0e 0x1442480e10bce) (w 0xd1c50e400590d6 0x32e4323848f0066 0x163a03fc0ad07ba 0x1c9c1ef82fb1d82)) (q (w 0x38617f822b0f76 0x2b465c8c81005d 0x8fa07ec5ff01c2 0x3f44368c81150a) (w 0x254c39b85830b02 0x192c3bd895b0efa 0x29fa07ec5e70f0e 0xba051c49f0146))) (q (q (w 0x13545f881a901ee 0x2bac2ff87bb1116 0x28c42341499a4e 0x15dc07e814910da) (w 0x179c3bd895b0afe 0x1fc0dd88448147 0x1fe11580e1015a 0x299465c86650eed)) (q (w 0x21b442388f104ae 0x824123839d00fe 0x254c39b85830b02 0x234c4ad877d0daa) (w 0x179c3c3864b0ef6 0x4bc575884a80ff 0x148c051807f01fb 0x1dec469895b008a)))) (q (q (q (w 0x2874438407f8bce 0x40c24784c709aa 0x28e0568c811972 0x28c070c0e110d9) (w 0x256c3be89530e6e 0x179c3c3864b0ef6 0x138a051c0450456 0xc040e489f5036a)) (q (w 0x21642d582a90076 0x320465c848f005e 0x254c39b80ad07ba 0x1dec4ad877d0daa) (w 0x8ac2f387870c96 0x1df439b80e10d5a 0x28c2f3877b12b6 0x15dc29185ff0412))) (q (q (w 0x1142c185810afe 0x1354438402f80fe 0x256c69381490206 0x2172051c5e70ef6) (w 0xbc0518aeb025a 0x1df436a857f0aee 0x1fc2f3877b12b6 0x46c0948045000a)) (q (w 0x123c51a8b8e805f 0x260417d8ec10192 0x1cdc17f872707be 0x1e1c325877d12a6) (w 0xf7c0cf407f8bd2 0x21c442388d30e4e 0x17a403f877d0ef6 0x8ac2bf8577082a))))) (q (q (q (q (w 0x160c123839d0412 0x19342dc40a38b02 0xf7c5be40e18796 0x52624780e0825b) (w 0x52c0a4810b010d 0x124434c881d025a 0x135408183df0c3a 0x21c44a987690c96)) (q (w 0x1df43c187870f6e 0x8ac20a85e900fe 0x284a043c1fb0e12 0xaa4170845d0202) (w 0x1df44a9812d0556 0xf7c2f487870c96 0x2164081c7270203 0x8ac20a807f0f6e))) (q (q (w 0x15fc2bb80a3010e 0x1fe2c185810412 0x1fc69381d7029d 0xbc2f3877b12b6) (w 0x4a408d8045000a 0x7542998e48800b 0x167c02e80f1031e 0xe342db402f8b42)) (q (w 0x198c326855300ff 0x16002893e810f 0x198a051c21300b9 0x3b041158129891e) (w 0x295c02e414b8f52 0xbfc1ee814a833f 0x167c051802e8297 0x2bc510402f8b42)))) (q (q (q (w 0x9ac02e8193023a 0x1502051c5a10b3e 0x83402e81d103ae 0x7f411f802f0426) (w 0x96c2c7402f89aa 0x100c0968bcd015f 0x104387871b189a 0x320424a87a10126)) (q (w 0x64e1ee80ff005e 0x9e41ce877704bd 0x234c5758c21048e 0x163a0d4c4cd12b6) (w 0x1bcc12d8a6f006a 0x6a45c387350e16 0x24ec07f80eb11d6 0x13340a982a707ba))) (q (q (w 0x6b431b8ba4836b 0x7465086d68377 0xcf406f8651027a 0x1c4c03e80830242) (w 0x2d40ab81bb0792 0x3dc1ee80ff18da 0x313c26682a702e2 0x822090c3dd02a6)) (q (w 0x256c19e861b15d6 0x2e3c38087350106 0x159462784cd0242 0xf7407f85ff0a86) (w 0x184134412183fa 0x6d40c882731c32 0x31b438980b50116 0xa9c06680cb07ba))))))) (q (q (q (q (q (q (w 0x4840cc406182a6 0x33405d80cb0326 0x17840f84121808a 0x1594627811100c2) (w 0x64c0fe83dd0a86 0x48402280bb0196 0x17840eb80e88223 0x32c0c984d500c2)) (q (w 0x18608880450176 0x2ec06583dd189e 0x18dc1e640e9808a 0x17fc38980610116) (w 0x54c15383dd01fe 0x11405d80cb0326 0x59c07485510aa6 0x32c0c98153026e))) (q (q (w 0x46c06d80bb02da 0x2ba030c005008a 0x100c096806f189a 0x1e8407180410e1e) (w 0x1846408963092a 0x3fc08d819302a6 0x32c1ee816d01b6 0x18602280050176)) (q (w 0x254c537826d0805 0x37343a185530aa2 0x33c2bf87471586 0x36c07f85ff00c2) (w 0x33406583dd02da 0x18602280050176 0x13ec08f8b210155 0x14d40e8805d065a)))) (q (q (q (w 0x238c14e829b01da 0x2ae26a82430aca 0x308469381b304ad 0x2be4ad88d3133a) (w 0x100c09681e30359 0xf7c38586df0d76 0x1bc01540e3899a 0x308469382591a6e)) (q (w 0x256c46980af133a 0xae1ef84cd01c6 0x193400bcc21002d 0x25cc3d0845d0472) (w 0x154424d84990d8a 0x19ac33483cd0aa6 0xac6278b410bb6 0xae1ef80ff01d6))) (q (q (w 0x22ec2cf8331037d 0x1ec704406f85a2 0x2ac051804d053a 0xac26a824300de) (w 0x5b406d80cd046e 0x18400280450176 0x2d2026c11b09da 0xac02c806f98d6)) (q (w 0x2e9c075402b87be 0x283c08a80b500b2 0x1b5c36a86bf165e 0x81c10c80df0e76) (w 0x1ee15381fd0396 0xa9c03d802b026d 0x46c276804d02a6 0x2ec0b680db019a))))) (q (q (q (q (w 0xae0308005008a 0x13242bf83df1c99 0x2de411b8152809b 0x72c103821901be) (w 0x33c2bf804d03fa 0x2ec06d811b0056 0x160308005008a 0x1d7a015c7050291)) (q (w 0x353c65f8cbb045a 0x1da44ad85b10b66 0x1df43c1877b12a6 0x132c532404d8bce) (w 0x6da030c8a71106 0x82411580630106 0xf742c1858115d6 0x26e43bd895b12a6))) (q (q (w 0x18e2f3877d0e6e 0x220203dc0ad0356 0x1ec02680a3829a 0x223a026c061066a) (w 0x136026888d029a 0xf7406d8b3f16f5 0x3cc0bf80cb0176 0x320431b404d809a)) (q (w 0x152c62582610122 0x26e41ee88a70a9a 0x254c4cc877b12b6 0x1860a885eb0efa) (w 0x1d8c6108aeb11bd 0x154c2a8809112b6 0x26e43bd83dd0a8a 0x1840a885eb0efa)))) (q (q (q (w 0x114002804d0446 0x383c44740618bfe 0x14022804d00c2 0x1862878a74809b) (w 0x1ee26681ad049d 0x32c4652816f181e 0x26e44ad8b7b107a 0x28c3be877b0e6e)) (q (w 0xab407940a38bd2 0x93a051c15b0146 0x2dac273800f0116 0x1534265816f15f6) (w 0x26e439b88a7107e 0xbe403d84e68157 0x15dc5aa83c5069e 0x6940bb8019064e))) (q (q (w 0x1544119816f1932 0x2ac2a2883d0aa6 0x1cdc4dc8769131a 0x88c2f4877d0f06) (w 0xca403080a302a2 0x14bc6bb81c68033 0x256c25b8a610a62 0x1dec39b874f15f6)) (q (w 0x22844db85e90efa 0x2b5406d88a71106 0x1e7a03dc281039a 0x33c0228a3d032e) (w 0x6403d8c6501e6 0x1ee0228005009a 0x8e2051cc6502a1 0x1ea055c5510aa6)))))) (q (q (q (q (q (w 0x13402280190146 0x3e40e64019800a 0x7aa03dc93f0c7a 0xca42d180a39856) (w 0xccc098816a81c7 0x36c3a2817f02a6 0x64026807b01e6 0xba00cc005008a)) (q (w 0x2ccc450404d9a0e 0x256c3be804d00f7 0x11473085eb0ef6 0x3bcc64c404d8032) (w 0x2adc01740e9906a 0x3b6022887b10fe 0x5d40c482571095 0x2dac19e40f98336))) (q (q (w 0x234c07c883702de 0x1df43bd89b91896 0x1a7c64087bb0bd2 0xf7c693820900aa) (w 0x15fc2bb84d5005e 0x24207cc5830b02 0x1df4115848f1372 0xf742f38aeb00c6)) (q (w 0x15fc07c888b0f7e 0x1dec4ad85830b02 0x142bf80ed0bce 0x13649f804d0032) (w 0x29ba076c3df0e3d 0x101207cc383070a 0xc0422c83770136 0x82411586890056)))) (q (q (q (w 0x24c015c5830b02 0x2ec1ee80ff066a 0x1c3c065849501b6 0x1da43cf87030f42) (w 0x1a5c0c5409b8f46 0x303c65e8c990012 0x5d408a823302de 0x26c5188b8901d6)) (q (w 0x33c2c18577066a 0x1a9402080db0afe 0x1e9c325871b0d96 0x32c1ee87a1189a) (w 0x13540178c810176 0x64002857f019e 0x13406580db0502 0xf7438f4009808a))) (q (q (w 0x2e0c094409b8992 0x1d94386870b0d76 0x308465f822b0136 0x26e2648d4f07ba) (w 0x26a03fc21b00fd 0x355401780cf01fe 0x11405d80db0032 0x4b404980868137)) (q (w 0x1e8c3b487a10e1e 0x4462a9807e810f 0x46e1168cbd0b66 0x32c24a80870175) (w 0x21e19a80ff01b6 0x8cc0a08cbd0221 0x3ac05a8023022a 0xcd40438a311712))))) (q (q (q (q (w 0x32c05d80db01fe 0x1da43d0871b0d96 0x21e3d3864b0f46 0x95c33680a1000d) (w 0x44607f80eb04b2 0x264404c8d33001d 0x2d469180930112 0x1c6c35f870f0176)) (q (w 0x3e06584950f42 0x62c00f86550d3d 0x8cc0b78c99034a 0x44412a8023022a) (w 0x36c19a808700a6 0x13b43d086cb0d4a 0x312c00780b9092a 0x2ec06583dd0f3e))) (q (q (w 0x11400c8005005e 0x13406580090136 0x33c2648146801f 0x32c1ee810e805f) (w 0xbc05d40878176 0x26c3d0800f008a 0x2602680cb0012 0x1e1c105864b0d0d)) (q (w 0x148c43285e70c5e 0x1c7a007caeb09da 0x234c20c8259007e 0xbc0ba8848805f) (w 0x244247402f9d52 0x26e401783dd00c6 0x8ac2f4877d0ef6 0x3c2c085830412)))) (q (q (q (w 0x6426a8577000a 0x18f402280ad15d6 0x34640ba8042801f 0x40c104402f81fa) (w 0x234c325802f007f 0x15dc2f4877b0f0e 0x21742c185810f76 0x223c43d85e912ba)) (q (w 0x1402284d5001e 0x1ea007c0090032 0x123c031402f87ba 0x192c3be89531972) (w 0x160c11585e70f0e 0x2bac30e802f093a 0x2f6c2f3877d015a 0x179c3bd895b008a))) (q (q (w 0x3e49f800f1c22 0xbe07581a90e19 0x138c2018083068d 0x32e424782a90602) (w 0x1c2c36f804387ba 0xf7407f802f0e6a 0x66c09b402f82a6 0x82402280bb005e)) (q (w 0x160c2c08aeb0456 0x5d409b402f81b6 0x33c26a8005009b 0x15fc2bb802f0032) (w 0x133413c402f81b6 0x1b2c075866904b2 0x11405d83dd009a 0xbc3d084d50196))))))))) (q (q (q (q (q (q (q (q (w 0x15fc2c08583019e 0x2400c80050aee 0xbe00780cb01b6 0x8b462a8cbd0179) (w 0x29dc26e81a4809b 0x7c02680070466 0x2841a386510d26 0x96447881610992)) (q (w 0x3fc0758a410cd2 0x1da43d086cb0d4a 0x186c3d3864b0f46 0x9241158042800f) (w 0x21c1878bfd093a 0x143c0c8802309fe 0x2ec06d80ff09aa 0x1c6c38780410196))) (q (q (w 0x10c59980ce8087 0x1e7c06580bb07ba 0x186c3d3864b0f42 0x12741cf89408087) (w 0xa9403f81990c2e 0xb7c65e85430aa6 0x4541198a770b6e 0x1da43cf870301fe)) (q (w 0x186c3d3864b0f46 0x14c08d404d81b6 0xcd4003804d0086 0xf7407f8019000a) (w 0x1da406580450176 0x186c3d3864b0f46 0x36c0048153005e 0x11ac38f4007801e)))) (q (q (q (w 0x18445084c904ae 0x234c3be88530f86 0xa2004c5e90ef6 0x6429184ed195e) (w 0x273c4f0861c801f 0xbe09d8181012a 0x10e17281e505c1 0x22840178009107d)) (q (w 0x256c4698241001e 0x17a43c1877b11f2 0x220c00280070032 0x2e62004c853008a) (w 0x38c014883f02de 0x1c2bb852309da 0x322007c0050032 0x220c3e1880d00da))) (q (q (w 0x1e1c325877d0e6e 0x2ecc017c4c90bd2 0x66c02c80211052 0x1a0c441823707be) (w 0x13632985e90f0a 0x1174509808105b1 0x13441f817b005e 0x8dc1ef87c3082a)) (q (w 0x17a43c188f91106 0x164412482471252 0x256c120800f1142 0x243c1877b131a) (w 0x6400283350bd2 0x2649f8045000e 0x243bd8499128d 0x1c00c82370bd2))))) (q (q (q (q (w 0x220c07687268013 0x256c30d85910efa 0x3e26485e90ef6 0x22840078d191449) (w 0x192c30e849103d6 0x17a43bd878712b6 0x244328045082a 0x1a82004c005000e)) (q (w 0x3a41ef830108b2 0x3dc1ab8d5d01c2 0x14ec6fc85410a86 0x13542818177032a) (w 0x254c39b83351592 0x26343b4877d0e06 0x92434482810f06 0x2c4693822b0e0a))) (q (q (w 0x1dec4ad82371842 0xca400480450bd2 0x1400c800700c2 0xca45f780a2801f) (w 0x13540078ac9005f 0x142f4877b12b6 0x1992007c019000e 0x95c0578347012e)) (q (w 0x2bec0768b8304b2 0x26e42bf8bdb109e 0x9243c3864b11a6 0x1dec4ad8c211a4e) (w 0x1df439b84e90162 0x1dec4ad861b0bd2 0x2092026c0450bd2 0x2dac34c84df1d86)))) (q (q (q (w 0x26e424880ed068e 0x17a43be873709d2 0xd7c21e405387be 0x14c015803908ba) (w 0xcd42bf8bdb07be 0x1e0c3b4870312a6 0x349c12486ff0502 0x2c43bd895b1842)) (q (w 0x17a43be873709d2 0x17a43bd895b0c36 0x24291800f009a 0x1c11b8005008a) (w 0x1ecc080400f8032 0x9741048849108a 0x2540e581771a4e 0x13544d088c70a06))) (q (q (w 0xae2bb899d0652 0xfa026c1010411 0x13a45ed884f025e 0x1cdc20a802b10c2) (w 0x267461088d30efa 0x257c2f4877b12b6 0x256c30e861b0922 0xba015c5e90ef6)) (q (w 0x72c05f402f89aa 0x349c026403f83fa 0x21842748bdb007e 0x15dc2bf8581005e) (w 0x1dec4ad877d0e6e 0x268201fc0450bd2 0x186a026c02f075a 0x17a43bd895b007e)))))) (q (q (q (q (q (w 0x1c02280090056 0x2600780050032 0x30aa007c3291621 0x2684007802b8b42) (w 0xbc015804c807f 0x72c10384248057 0x5bc4918256805f 0x3c08a81770466)) (q (w 0x15dc2bf80cf00c2 0x126424d8664801f 0x19b45c182570f4a 0x3fc030811502de) (w 0x1b2c35f80450176 0x186c3d3864b0f42 0x1406d80eb001e 0x2400c8007046e))) (q (q (w 0x1345fc80ce809b 0xf7c007861b0f42 0x1400c8007046e 0x3ac02280bb01b6) (w 0x38c09b400f8012 0x33a401f404d8aee 0x29043d081770d96 0xfe075804d0c36)) (q (w 0x25418782070855 0x19a412c89d307be 0x269c3d086cb1516 0x3c01f80cf0992) (w 0x14003801901d6 0x2402280bb01b6 0xc3c076802e801f 0x1e843cf8a8b13a6)))) (q (q (q (w 0x33c2bf84c90c36 0x64003800f0056 0x11405d80db000a 0x1e6b580058012) (w 0x7f4004c1d30401 0x1242488629001f 0x1c4ad80050c3a 0x17ac3bd877d0daa)) (q (w 0x3c410982188033 0x130410989fa807f 0x183c2b4811704ce 0x12631481fd0c26) (w 0x212c44583df00cd 0x1424013404d90f6 0x185470483d50ac2 0x18a46a280b315ce))) (q (q (w 0x9e26a85950abe 0x32bc16f82a71089 0x267407e80290416 0x256c469864b0c36) (w 0x9c2f4877b0f0e 0x6429185ad09da 0x7f40344029800a 0x320402640538c52)) (q (w 0x1dec4ad899d00a6 0x1df44dc8045125e 0x6401485e9000a 0x32bc265862e8053) (w 0x53c177802e809b 0x57421c81c4805f 0x216c2c682470e3e 0x13407686d51102))))) (q (q (q (q (w 0x186c30e899d1a4e 0x1df43bd895b11a6 0x1862f485ad09da 0x18442485f710a1) (w 0xa4002802f008a 0x3b47524061800e 0x17a43be877b12b6 0xbc033c04515aa)) (q (w 0x18ba030c0610052 0x256c4698d27195e 0x1a426182f480f7 0x165426a853b0c52) (w 0x14030807f8abe 0x13bc0ae870c8103 0x35dc12b82470306 0x1ec30d899d1a4e))) (q (q (w 0x213a03dc95b11a6 0x233403d884908fa 0x18429185ad008a 0x140148081005e) (w 0x117407282208053 0x70429680c50886 0x1dc2c5858d0452 0x54c07f84951286)) (q (w 0x33ec345406187ba 0xa146878bd90386 0x95c5c28b2f0e76 0x1a3c03082a704b2) (w 0x19ac36486bb0db6 0xf7438f870d0bb6 0xcfa030c15301d6 0x283c00d80e70b16)))) (q (q (q (w 0xa9c5c2873b013e 0x1b2435d86db0ea2 0x1c7c38685db0cd2 0x184065802f07be) (w 0x3fc276800702a6 0x54407580450176 0x6e014817f01e6 0xf744a1823b0525)) (q (w 0x942030c1230c52 0xbc1ef81630f3e 0x33c00980610196 0x2ec002817f0036) (w 0x6e01480f3008a 0x15dc1eb85150b99 0x12541228623019a 0x77448f8678805f))) (q (q (w 0xbc12580e7014a 0x1b140c2813d050a 0x57c33786d70f42 0x176c74c8c61052a) (w 0x14c1ef866b0cd2 0x54c1538165022a 0x1fc06784c91ad6 0x148c02280bb0c52)) (q (w 0xa400d80eb0abe 0x1244007401b800a 0x3e314863d0c3a 0x183c02485bf042d) (w 0xa628481fd0c52 0x1260e582070401 0x288c39d81690609 0x16344dc86d50e3e))))))) (q (q (q (q (q (q (w 0x17a449f877d0b16 0x1ee4440885b0996 0x34e4263871e80c3 0x256c3be861b0aee) (w 0x1de1ef85eb0ef6 0x171c25684cb0e19 0x1df43bd89b907be 0x28b403080770bd2)) (q (w 0x1146b5800f0032 0x22007c01b000a 0x1dec4ad861d0922 0x179c002862903fa) (w 0x9c40ec81ac8013 0x2984063401995ce 0x24007806680c3 0x309428c885a8013))) (q (q (w 0x2482007c045004e 0x9340b480730872 0x1c7c036873b050a 0x216c1538a230c3a) (w 0x3c43f8b351ad6 0x1df436a89b90a46 0x1e1c325877b12b6 0x62007c0450bd6)) (q (w 0x18a40348c4b025a 0x288a00cc3df12a6 0x14a013c2a70d1a 0x3c2f3877d0032) (w 0x26002801b0012 0x72c10382030c29 0x90c0ff400f83fa 0x19e2658b3a8033)))) (q (q (q (w 0xa41ee8b3b0229 0x11405d801b0196 0x124004800502fe 0x1407981230c52) (w 0x452014c00902a6 0x19c2e589430182 0x6c06584950996 0x11405d83df000a)) (q (w 0x23403740498012 0xa9c03382ff022a 0xf7c0248a2d019a 0x11405d801b0052) (w 0x1c0a9800501e6 0xd5c0c740298012 0x1cec297849101be 0xf7436b87511286))) (q (q (w 0x33c26780cb028e 0x2d43ce87508093 0x72c1ab8b670a5e 0xa9c024814f040e) (w 0x133c009812302a2 0x98a024c0f3019e 0x332033c0f3099e 0x19c2488d671646)) (q (w 0xa406780130092 0x6c314800702a6 0x48c0a880450176 0xa600480f3000a) (w 0x1c6408a802f00a5 0xf743d0871f1c16 0x157c31480cb028e 0xbe0a980cf0992))))) (q (q (q (q (w 0x1b1402c8a0f0169 0xf7c70585db022a 0x54c153802f001e 0x1fc06784c9000e) (w 0x2405d80290abe 0x11400286290036 0x1e5228060800b 0x132c57d83490e3d)) (q (w 0x93a003c737000e 0x312c004c1ad00be 0x26e44a9812d1962 0x22e4007c5eb0efa) (w 0xa633a8c3c8037 0x1402017c10b0c6d 0x116201858f0106 0x11e43980471929))) (q (q (w 0x2d9a024c4570431 0x1c02340538396 0x20b477287a4800f 0x3aac38f4047800a) (w 0x142f5877d13e6 0x17ac3be897f030e 0x1a0c00082ca80b3 0x26e461280470f0a)) (q (w 0x11e02c85eb0efa 0x402381e7110d 0x17ac3c2877f0d06 0x25cc6804001800a) (w 0x45454381d30d86 0x69c0a88c2503f2 0xaec320808902a6 0x3fc06880bb016a)))) (q (q (q (w 0x22e2000c0050002 0x352c1a4840306a2 0x1df44dc89530112 0x19ec42440478bd6) (w 0x1ee440f888710f6 0x215c46a882c80c3 0x2992033c0051126 0x208440c8c1100ea)) (q (w 0x13d402f8a6480d3 0x2f7403480890f4a 0x25fc4dc88d31b3a 0x6342f5877d0ef6) (w 0x184002800100ce 0x3aa02fc0050002 0x2ec05a80cb1b22 0x14000805f01a2))) (q (q (w 0x11e02380c68003 0x29843fe802f141d 0x1cdc4a989b9148a 0x231c43c85eb0efa) (w 0x22e41ed83df040e 0x22ac4f9882d0112 0x1a017c0050f8e 0x360c10381cb118e)) (q (w 0xb0c39b895312fe 0x6342f58aff0efa 0x1e000802f0062 0x2f0442185090775) (w 0xacc2ca882d10f2 0x1ebc18a402f800a 0x4003802f19c6 0x1ee418a88868003)))))) (q (q (q (q (q (w 0x60028001000f 0x2ec06880ff059d 0x60028001016a 0x2862017c3f10341) (w 0x72c563405f8062 0x19e2fb8061840e 0x1a610381cb084d 0x19e00280671155)) (q (w 0x1b62f58a8f0ef9 0x16602c805f00cd 0x165426a83231649 0x3e40f6865c80bf) (w 0x245c5c7808b1ab6 0x26e402f88791a6e 0x17b43be873712a6 0x16b461288431dca))) (q (q (w 0x17e00287c70a46 0x7c141817d04fd 0x2dac28083470c9e 0x1df43bd89b90e3e) (w 0x1f1c4218ee50bda 0xc8c1a94067800a 0x405c833500ce 0x1402c805f10ae)) (q (w 0x92c0f684ea80b3 0x20c01a81ad02e2 0x26e462586f90806 0x1df43c1873712a6) (w 0x21e458185eb1b2a 0x2e44498eab00b2 0xc5201ac0050002 0xd601a8059831a)))) (q (q (q (w 0x92c1c281ed0359 0x3b944b38b7f13c6 0x9f202fc0051086 0x2bec02f40678a12) (w 0x254c39b88791606 0x18202fc0051372 0x17b43be805f00da 0x401a802f00ce)) (q (w 0x1bd2003c005000e 0xd600280d101fe 0x5bc2ad82c1192d 0x15644b4802c80c3) (w 0xb40d6406d835a 0x1b943878c4d02e2 0x34407f868503ce 0x1c05d80cb07ba))) (q (q (w 0x1334036406f800a 0x1840b78d371522 0xf7c1038ac680c3 0x334068806107b6) (w 0x452030c005005e 0xbc0bc806100ce 0x1c05d800100de 0x229426488b88003)) (q (w 0xd2445c40079d56 0x1cdc3a48a37018e 0x179c3be897f17ba 0x136c0238824805f) (w 0xbc2ec84c9005a 0x2f744a9874915f6 0x13a42f3877d12fe 0x11e2f3877d0e6e))))) (q (q (q (q (w 0x3d41d78a1b080d 0xb6432780210ace 0x9341a4816f02e2 0x26e457d8d0b0d06) (w 0x22e41fd873712a6 0x13242f4877d0f0a 0x1f1c41688a50112 0x419a8047000a)) (q (w 0x1400080068043 0x1cdc27481e6800f 0x11e2f4877d0efe 0x1df4017cafb005d) (w 0x11c00340618be2 0x4bc01440078002 0xe4c103805310ae 0x234c38f83df07c2))) (q (q (w 0x1df43bd8afb12b6 0x1f1c20a80b90bd2 0x1445280050992 0xa400080468053) (w 0x1e0008021000e 0x342408588ff0039 0xe432787050a3e 0x1c7c37c83410692)) (q (w 0x5a40b8873712a6 0x29a43be878302de 0x2294264801d8bce 0x16b43e388791606) (w 0x2f740d64021800a 0x254c4bf86470b8a 0x1df42ec84cd0e6e 0x21c417f85e7003a)))) (q (q (q (w 0x13a4017401d8f7e 0x179c264877d0e6e 0x40038021003a 0x2c6402540078b5a) (w 0x8610c801d81de 0x4bc42484d90e71 0x22e41ed86010dfa 0x2f7442d88810756)) (q (w 0x19f447c895b11a6 0x1e0c3bd897f03c2 0x221c3dc85e70efa 0x443f8b35000a) (w 0x12c0244007800e 0x2c6410381cb130a 0xa607b8d290586 0xbe16081710ba9))) (q (q (w 0x22c67040478ab6 0x195a024c2c308ca 0x118c28e40538992 0x5a4061824a80cf) (w 0x14c1f080f505b2 0x19c02480ff0576 0x11c00280d10992 0x2ec067800501a2)) (q (w 0x22000c0070002 0x1e2ec84cd005a 0x2f74003892f00c1 0x1df44a989b912fe) (w 0x37413040078bd6 0x1f1c4498eab0036 0x1df457d89b912a6 0x17a004c0050bd2)))))))) (q (q (q (q (q (w 0x20b4004802b011a 0x254c3e380ab0aa2 0x1df445789b91962 0x2600280010bd2) (w 0x1bc40fd821d0865 0x1d8c575814b136e 0x254c3e3889300c6 0x30843c187690efa)) (q (w 0x142f4877b12b6 0xd0400780d68037 0xac43c804f143a 0x254c3e380090036) (w 0x26e465887830df2 0x4ac455877d0e6e 0x1400088af0bd2 0x1a7c60781888013))) (q (q (w 0x2e0c1158055018e 0x215c12b812f133a 0x234c6588c210012 0x1cdc4dc8afb12b6) (w 0x22bc2f4877d0ef6 0x1427680010f8e 0x256c2ab4007800e 0x79c00285e90ef6)) (q (w 0x1df43bf873709d2 0x1e00080070bd2 0x1c44389751105 0x112003c0050002) (w 0x26e44a9871f06a2 0x180c6ce8737045e 0x3fc4bf85550a9e 0x34400080db0176)))) (q (q (q (w 0x2b4a004c005000e 0x3e12482090d02 0x6dc18080830809 0xe4c02481430192) (w 0x308472c800e8037 0x104387801b001f 0x17543c9816902e2 0x1d943cf82bb1196)) (q (w 0x2ec07f80090dc2 0x34400080db0a9e 0x94a000c005000e 0x31a003c1090216) (w 0x349c3e3865d047a 0x9dc5434009800a 0x1df44dc80090572 0x1dec4ad87870c96))) (q (q (w 0x1c416c40098bd2 0x133466984410d16 0xde4273824f0bb2 0x6e01c8383070a) (w 0x192c00d8d8b0011 0xa0439b89b90e06 0x17a404e877d0f0e 0x143e388431dca)) (q (w 0x26e449781e68013 0x2200dc77d0efe 0x2cc25d400980b2 0x2f8c2ca807d013a) (w 0x7dc26389f305f2 0x22bc4218ee50362 0x286400280090002 0x142453a40098012))))) (q (q (q (w 0x22bc3bd8c831126 0x6c00485e9000a 0x1c1a240098bd2 0xbe447b8412800f) (w 0x26e400089f309ce 0x3b942f4877d0e6e 0x1654147401b800a 0x187472582588057)) (q (w 0xac00d402d90ae 0x6e00081ef0a86 0xae17c80d317c5 0x210c772801b03ee) (w 0x6e002800103de 0x1a9c300800b0689 0x156c2ac82bb130a 0x6c50c800107ea))) (w 0x17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,212),(1,8120664105),(2,253),(3,762599175045892566886985793540),(4,127001714098267),(5,1085494515064578138),(6,1441220606476812317),(7,118488825292206566340960316),(8,990907380299677786),(9,128658296471663),(10,945881093495041116935261749252),(11,15496985459102193156120),(12,8523364151434969276569),(14,1085496715363180634),(15,145140366901257),(16,72846451601416128915005530),(17,8855477597407708258457),(18,72846562340409222574235817),(19,11585942550809175089198),(20,940907276308458881707211169821),(21,990909024130605097),(22,1032557456617896679221953839191),(23,8389492781),(24,15704498285),(25,170427993464851),(26,983081),(30,126450683060265),(31,990907379293085786),(32,3449189),(33,11807285363036572155936),(37,8892393622245230207066),(38,115463853258982026109181982),(40,9298212921440498843690),(42,222656339492894),(43,1135035764393836612),(45,1752110268680986670),(46,13825851550),(50,11843309647113013018683),(52,14429634650),(53,762655699263944317619381968921),(60,71939757281747201695662170),(66,118211594346655),(70,1040449723704877209),(71,792312454964833003252394115076),(83,307042983687591145357162283012),(88,66528037527631),(89,8892402629447102455981),(90,10201530392),(91,4612181464970041155644),(97,20737662980),(99,1747438439814627332),(100,1769956437951479812),(101,14362280022),(103,15436021862),(104,16912449656),(106,7379521876186828554388),(108,27985420329),(109,16107110512),(117,12214796342),(121,15704457322),(125,8458019849992731988930737840832516),(127,983045),(130,563016479982190621),(134,14315236411078370099204),(137,127008023158991),(138,11275272232),(140,17249042672),(142,12416516248),(146,107605245117662175701565479),(147,999920077851213914),(153,824250549083619368),(154,117277168241966118926098436),(156,122060556378202),(162,138554573111416),(168,15704457325),(169,12483231802),(172,129206911983799),(185,886396200846194710691126198302),(206,1373639670742876164),(207,8670897558983346995354),(209,128651250049084),(215,14315177831297999798312),(216,1134999473396482146),(219,216077926498322),(220,14295916634),(222,8458710699116233602738718129750020),(227,235231277369251942769885536290),(237,1062978720179544154),(239,72846562326918214364504173),(240,27985420347),(241,21477359661),(243,28186746884),(247,14832803930),(252,1058472920119468215),(253,224855362748446),(259,14967038042),(262,14966972506),(265,14966579290),(267,1085498367583641769),(268,999920077649428570),(271,13209309967487582306351),(275,68726725263420),(277,213860246470686),(280,27506124898046812728033284),(282,11216124826914795126824),(291,217708537167902),(292,215509513912350),(301,213857293451268),(309,69823399110542519138967730),(311,529894860848519807301697454235),(314,1058466872805679194),(326,6912663599),(343,169328750469161),(394,8389599236),(396,1058472919313989790),(414,216056316706820),(419,216060678782980),(456,68723168034820),(469,1720571877149917263),(507,1135039055815188583),(527,1787979085415464964),(628,23892639749),(661,68726724976682),(707,1085496718383702055),(715,132507192090782),(718,132507192058014),(746,68726724984868),(747,8707921675710759395486),(796,1720545496387960887),(798,3137657),(805,3547457),(809,3252489),(813,11437445244295531913220),(814,307042983687591149205452980228),(825,37782916783066031587999818),(827,3252503),(830,1878069771271569412),(833,3514649),(834,8388771844),(835,21475319856),(854,3219755),(863,3449141),(869,3449143),(874,3416379),(882,8388902916),(892,3481929),(894,8458710628695492840857334798581764),(899,1135035764393869433),(907,1751961284318208030),(911,27985199186),(923,3416421),(928,563006583773519876),(933,28110846098317550266187780),(948,3481969),(951,732936674438918812053525200932),(959,3449209),(1117,113262516986039),(1125,25502392433),(1129,3383607),(1148,3481959),(1157,68726859587658),(1162,195720318345252),(1190,195719982514212),(1191,169327206801427),(1197,3383679),(1210,8389599345),(1215,3416445),(1218,68727597662268),(1222,3481897),(1226,1603350194404778020),(1230,3129423),(1244,3416373),(1279,1612345298024849487),(1288,25502392412),(1293,195719647174733),(1300,27918164071),(1333,210014305083486),(1347,169328817545236),(1349,3449191),(1357,68727597834332),(1374,76170850031399920573841494),(1376,195720653922345),(1386,15705358435),(1393,1720513611825987708),(1397,25636298783),(1404,210013902397534),(1408,9298014799895098245269),(1416,1071985919434211494),(1433,27985240146),(1453,20669898793),(1469,25636511851),(1471,195720318058537),(1487,70126220951342273326072006),(1507,1085494518957334697),(1512,2580789),(1518,25502392365),(1536,169328817414163),(1552,25636511791),(1554,1085496718316200105),(1557,14967038126),(1572,8389533799),(1594,842274297670394025),(1600,25636331607),(1601,27716706391),(1605,8389533737),(1618,66527702040617),(1624,2523181),(1631,210014304919631),(1642,229256563843149),(1655,21475860528),(1676,25635856415),(1683,25636331551),(1684,208915598630941),(1686,8389492777),(1695,1720437187243892823),(1701,20669816852),(1702,25301065757),(1723,25636429871),(1727,6577414231),(1743,175928102060061),(1771,1071985919098437707),(1781,1477242805352472646),(1785,14832804012),(1810,131407411994782),(1836,210028196233247),(1856,1711499815500619836),(1863,999917329071849630),(1866,1135039059976323196),(1906,138549740404773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2232427 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x6e10381ef0271 0x1a005c0090015 0x26142ad85591372 0x5bc15d8d2d0efa) (w 0x22bc3e1883f0bd2 0x2400083f50016 0x85c016400b800a 0x52016c0051126)) (q (w 0xdc01d81e317a2 0x82c38b86b5046a 0x1943438e5905c2 0x18f430d861d133a) (w 0x143e38869054e 0x2bac0268856802b 0x13b44498217005a 0x256c469801b000a))) (q (q (w 0x16742f4877d0ef6 0x40dc81ef007e 0x24005819b002a 0xb626a80788037) (w 0x83411381df00b9 0x165401684910426 0xb628482bb0346 0x7bc01f859d042d)) (q (w 0xb400d40378372 0x175a005c00b0012 0x150c01f801b83b6 0x7843028e8110ca) (w 0x7bc2f4877d12fe 0xaec00080090372 0x260058005115e 0x7c4a783470269)))) (q (q (q (w 0x69411582490ca6 0x30841198d27048e 0xcd43e388431dca 0x26343be89b90162) (w 0x17a43bd895b0f06 0x244ba80050012 0x34fc2488abc8017 0x2e7a00fc00514d6)) (q (w 0x224c1f681130652 0x7c45584d51902 0x242f4877b12b6 0x14005850f0002) (w 0x5a005c00912ea 0x3b943b780b90466 0x1e0c4c6877f1086 0x16b42f4877b12b6))) (q (q (w 0x5e002800b0012 0x256c00fcb7b1155 0x322016c0050ef6 0x140c035830f1bd6) (w 0x234042882d1c4a 0x13543e388570322 0xfb431c80051126 0x92433b8c831126)) (q (w 0x32c46108d27048e 0x443c8017005a 0x1be43be89b90162 0x1dec469895b0f06) (w 0x2c2f487850d06 0x22005c0050012 0x2e005801792ea 0x210c000802b16fd))))) (q (q (q (q (w 0x22ac00d8543000a 0x210c74a8ac1007e 0x1df439b85ad0372 0x2c0f780090bd2) (w 0x21a2015c0050002 0x7a013c005004e 0x9bc008401f800a 0x90c58882ef0a82)) (q (w 0x49412b88570322 0xfc712801b0a86 0x15434f86b3004e 0x13b420a8c2115d6) (w 0x234c36a89b90372 0x256c00f84d50a46 0x17a43be87370ef6 0x46002819b03de))) (q (q (w 0x6e44498207024d 0x4200dc00503de 0x4015801b197e 0x2c2f4877b12b6) (w 0xa004c0170012 0x1457140038562 0xc157865c8017 0x1572001c0050f8e)) (q (w 0x460fd875b16b6 0x7bc103804b0431 0x2bac693889307da 0x16b400188690022) (w 0x13241d58d770a86 0x210c772894d0706 0xfdc0028523114a 0x26e447c895b0016)))) (q (q (q (w 0x1df43c1877b0e6e 0x132400085e90362 0xe0028009114a 0x1df43d8867d1079) (w 0xc456a85e9194a 0xc004800107ea 0x31c15f81048017 0x17a43bd895b00b6)) (q (w 0x20ec01e8a108023 0x8ac0d7800c802f 0x20dc5758a110dfa 0x16b406c897f17ba) (w 0x3626483ab1aee 0xa415d8e590379 0x5c00680d91062 0x256c3c188f903c2))) (q (q (w 0x13a43c3864b0ef6 0x1df44bf8bdd0e6e 0x2282006c0090bd2 0x44003401792ea) (w 0x335441f816f1422 0x3400b8c491aee 0x26e4005800107ea 0x1cdc274877b12b6)) (q (w 0x17a43be897f17ba 0x1c1a001c0030012 0x196c0b94007800a 0x23e43be84c901f6) (w 0x17a43bd88d30f06 0x139c08380a68017 0x352c658824b122a 0x1426487c702d2)))))) (q (q (q (q (q (w 0x35dc575800a801b 0x256c3c188f90756 0x2e26485e90ef6 0x349c123841f0e3d) (w 0x13241d58d770f8e 0x8400a4011800a 0xfb400881ef040e 0x16b4006800b1126)) (q (w 0x1df44dc87370f8e 0x1dec4ad878311f2 0xfdc00285230bd2 0xc0cd8001000e) (w 0x1e0028009114a 0x156c30281e909c9 0x243df83148017 0x367c4c2400d800e))) (q (q (w 0x10a008c1bd057e 0x4468c8d4d033a 0x25fc00587870c96 0x1df466a84c90e6e) (w 0x256c3c188f91aee 0x66c005c5e90ef6 0x165c01240118b5a 0x1cdc2748010802b)) (q (w 0x2400685e90efa 0x1d2a006c0070006 0x286c0b4810b0462 0x2a6c59989950c0a) (w 0x25fc5ee87370a9e 0x2c26485e90efa 0x1df439b84e9002e 0x66c003800d0bd2)))) (q (q (q (w 0x2400083f50006 0x1e00280d08007 0x512004c0050231 0x14580400b800a) (w 0x460028050801b 0x2be2002c00500ad 0xfa40fc4017838e 0x5bc0b881ae8037)) (q (w 0x1b9472c87170416 0x1e7c30e8cef0c36 0x43200fc1e10dc2 0x1b844bf86051a52) (w 0x96c35b823519de 0x96404a8069083e 0x60c03986cb02e2 0x1a143a081e70dca))) (q (q (w 0x3ac01a828d0722 0x3a3a010c00701fe 0xfa404280151856 0x3cc33e8a28802b) (w 0x54c06783f5002a 0x3fc00385ad003e 0x34b40ac8150802b 0x40108015022a)) (q (w 0xaec2d6801f02a6 0xc06780ff000e 0x7413a819e802b 0x87c00b401d807e) (w 0x5a437087430f3e 0x175433e890b0022 0x3cc0098005005e 0x3fc00083f502a2))))) (q (q (q (q (w 0xc06780070576 0x6e40f7801c800b 0x12fc09f800c8023 0xb4c054815501aa) (w 0x35fc008400d8486 0x33c26481530002 0x7c00280150196 0x3fc00382bb0b5a)) (q (w 0x27fc32d40058006 0x3ac0f386cb1516 0x132400a80cb000a 0xc00380ff019e) (w 0x135c5e3811c800b 0x21445d826b00ba 0x90c1f481130032 0x320401b80008023))) (q (q (w 0x3094079867d0f3e 0x1400880cb07ea 0xaec2d6801f02a6 0xc00080ff000e) (w 0x1f40618a868023 0x2cc1758df30826 0x54426a85950a72 0x4408a8d2d0a86)) (q (w 0x16b400f81530002 0xc07f80070576 0x161c1c84011800a 0x23a009c0ff000e) (w 0x4c079867d0dc2 0x1b2c28481690066 0x1a140f381150dca 0x4407580350722)))) (q (q (q (w 0x41fa800509da 0xc00382bb01fe 0x14ac5bd81c8800b 0xcb418c40119842) (w 0x9cc0068c7500ba 0x300419e400d8046 0x1afc07f800d016a 0x45462481330f26)) (q (w 0x54c5bd80f31916 0x1da400786ad0022 0x256c3cc864b0f2a 0x17540b488cb0f1a) (w 0x36c2a7802f0576 0x375a006c003000e 0xf8c33981cf0aee 0x7bc6f980b7092a))) (q (q (w 0x3400d80cb08ae 0x2dec07984d502a6 0x3c01786ad0022 0x1e6432587950ed2) (w 0x5a4465878d12b6 0xaec06d854f0baa 0x60008003000e 0x3ac1268033036d)) (q (w 0x256c325800f0002 0x10435f86cb0ed2 0x1e4c3ca878d0f32 0x2c004854f1196) (w 0x1c15d800501b6 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  intro h25 h26 h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h81 h90 h97 h108 h112 h114 h122 h123 h125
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
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2232427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1103 70),(R (R Z2140 u44 44) u58 58),Z3178⟩,⟨⟨Z428,Z4118,Z428,Z428⟩,Z1428,(R u112 Z2366 112),Z3436⟩,⟨(R u6 Z644 6),(R u50 Z1710 50),(R Z2645 u123 123),Z3668⟩,⟨Z907,(R u6 Z1923 6),(R u63 Z2814 63),Z3861⟩⟩,⟨⟨⟨Z164,Z4022,Z164,Z164⟩,(R u71 Z1153 71),(R (R Z2195 u44 44) u59 59),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z490,Z4154,Z490,Z490⟩,(R Z1479 u125 125),(R Z2404 u48 48),Z3508⟩,⟨Z682,(R u97 Z1774 97),(R Z2699 u114 114),Z3733⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1965 7),Z2845,Z3883⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4045,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1214 u96 96),(R Z2301 u61 61),Z3328⟩,⟨(R (R Z550 u28 28) u44 44),(R u26 Z1499 26),(R u112 Z2485 112),Z3568⟩,⟨(R u71 Z729 71),(R (R Z1825 u44 44) u52 52),(R Z2752 u125 125),Z3784⟩,⟨Z1013,(R u71 Z2004 71),Z2890,Z3929⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4084,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1350,Z2339,Z3380⟩,⟨Z586,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u50 Z2560 50),Z3615⟩,⟨(R u1 Z808 1),(R (R Z1878 u5 5) u33 33),Z2782,Z3825⟩,⟨(R u6 Z1067 6),(R u57 Z2074 57),(R u121 Z2944 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4006,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1116 7),(R (R Z2164 u108 108) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u26 Z437 26),Z4123,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1453 u25 25) u61 61),(R u112 Z2371 112),Z3443⟩,⟨(R u6 Z651 6),(R u97 Z1724 97),Z2680,Z3696⟩,⟨Z921,(R u70 Z1938 70),Z2819,Z3866⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4028,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1163,(R (R Z2220 u108 108) u123 123),(R u112 Z3304 112)⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,(R u32 Z1483 32),(R u112 Z2413 112),Z3514⟩,⟨(R u7 Z695 7),Z1780,Z2707,Z3746⟩,⟨Z982,(R u7 Z1973 7),(R Z2857 u127 127),Z3895⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4066,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u26 (R Z1290 u25 25) 26) u28 28),Z2309,Z3337⟩,⟨Z554,(R (R Z1528 u90 90) u96 96),(R u57 (R u50 Z2490 50) 57),Z3574⟩,⟨Z739,Z1837,(R u50 Z2758 50),Z3791⟩,⟨(R Z1027 u5 5),Z2023,Z2902,Z3939⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4088,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1370 u123 123),(R Z2352 u48 48),Z3386⟩,⟨(R Z601 u5 5),(R u97 (R u65 Z1670 65) 97),(R (R u50 Z2566 50) u58 58),Z3620⟩,⟨(R u50 (R u26 Z854 26) 50),(R u97 Z1889 97),Z2793,Z3829⟩,⟨(R u6 Z1074 6),(R u121 Z2093 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),(R Z2168 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z4129,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1460,Z2382,Z3469⟩,⟨(R u70 Z667 70),Z1751,Z2690,Z3712⟩,⟨Z933,(R u70 Z1946 70),(R u63 Z2824 63),Z3875⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4034,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u32 Z1178 32),Z2277,Z3318⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4165,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R u26 Z1487 26),(R u112 Z2464 112),Z3522⟩,⟨(R Z709 u31 31),Z1789,(R Z2722 u61 61),Z3757⟩,⟨Z994,(R u71 Z1991 71),(R (R Z2880 u52 52) u64 64),Z3905⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4072,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R Z2326 u125 125),Z3352⟩,⟨Z565,Z1571,(R u57 Z2503 57),Z3579⟩,⟨Z766,(R Z1849 u108 108),(R u50 Z2765 50),Z3805⟩,⟨Z1045,(R u112 Z2045 112),Z2908,Z3951⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4107,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1374 u123 123),(R u112 Z2357 112),Z3417⟩,⟨Z622,(R u97 (R u65 Z1682 65) 97),(R (R Z2615 u52 52) u59 59),Z3645⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1902 u69 69),(R Z2802 u114 114),Z3837⟩,⟨(R u70 Z1089 70),(R u121 (R u97 Z2104 97) 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R u71 Z1146 71),Z2183,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,Z1471,(R u63 Z2396 63),Z3500⟩,⟨(R u70 Z674 70),(R Z1768 u33 33),(R Z2694 u114 114),Z3718⟩,⟨(R (R Z948 u67 67) u81 81),(R u70 Z1951 70),Z2836,Z3879⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4039,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1196,Z2289,Z3322⟩,⟨Z527,(R u32 (R u26 Z1493 26) 32),(R u112 Z2481 112),Z3550⟩,⟨(R u71 Z721 71),(R (R Z1820 u44 44) u52 52),(R Z2747 u125 125),Z3778⟩,⟨Z1001,(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64),Z3917⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4078,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R (R Z1345 u25 25) u28 28) u31 31) u59 59),Z2334,Z3373⟩,⟨(R Z577 u108 108),(R (R Z1584 u96 96) u127 127),(R u121 (R u97 Z2531 97) 121),Z3595⟩,⟨(R Z786 u96 96),Z1860,(R u50 Z2770 50),Z3816⟩,⟨Z1057,Z2060,(R u57 Z2926 57),Z3961⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4111,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1421,Z2361,Z3427⟩,⟨(R u6 Z635 6),Z1693,Z2627,Z3656⟩,⟨Z900,(R u6 Z1915 6),Z2807,Z3854⟩,⟨(R u70 Z1097 70),Z2124,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4003,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1105,(R (R Z2141 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u26 Z431 26),Z4119,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1436,(R u112 Z2367 112),Z3437⟩,⟨(R u6 Z647 6),(R Z1715 u33 33),(R Z2646 u123 123),Z3672⟩,⟨Z913,(R u6 Z1924 6),(R u63 Z2815 63),Z3862⟩⟩,⟨⟨⟨Z187,Z4023,Z187,Z187⟩,(R u71 Z1155 71),Z2214,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z493,Z4155,Z493,Z493⟩,(R Z1480 u125 125),(R u112 Z2409 112),Z3509⟩,⟨Z686,(R u97 Z1775 97),Z2700,Z3735⟩,⟨(R (R Z976 u28 28) u52 52),(R u7 Z1967 7),(R Z2853 u127 127),Z3884⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4046,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1255 121),(R Z2302 u61 61),Z3331⟩,⟨(R (R Z551 u28 28) u44 44),(R u26 Z1500 26),(R u112 (R Z2486 u108 108) 112),Z3569⟩,⟨(R u71 Z730 71),Z1826,Z2753,Z3786⟩,⟨Z1019,Z2005,Z2891,Z3931⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4085,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1351,Z2346,Z3382⟩,⟨Z590,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3616⟩,⟨(R u1 Z811 1),(R u97 Z1883 97),Z2783,Z3826⟩,⟨(R u6 Z1069 6),(R u57 Z2076 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4007,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R Z2165 u108 108),Z3198⟩,⟨⟨(R u26 Z440 26),Z4126,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R (R Z1454 u25 25) u31 31) u61 61),Z2372,Z3445⟩,⟨(R u6 Z653 6),Z1730,Z2681,Z3707⟩,⟨Z924,(R u70 Z1940 70),(R u63 Z2820 63),Z3868⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4029,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1168 32),(R (R Z2221 u108 108) u123 123),(R u112 Z3307 112)⟩,⟨⟨Z507,Z4160,Z507,Z507⟩,(R u32 Z1484 32),(R u112 Z2415 112),Z3515⟩,⟨(R u7 Z697 7),(R u97 Z1783 97),Z2713,Z3749⟩,⟨Z985,(R u7 Z1976 7),(R Z2858 u127 127),Z3899⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4067,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),Z2311,Z3339⟩,⟨Z556,(R (R Z1529 u90 90) u96 96),(R u57 (R u50 Z2493 50) 57),Z3575⟩,⟨(R u32 Z745 32),Z1841,(R u50 Z2759 50),Z3792⟩,⟨Z1032,(R Z2033 u48 48),Z2904,Z3943⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4102,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1371 u123 123),(R Z2353 u48 48),Z3388⟩,⟨(R Z602 u5 5),(R u97 (R u65 Z1673 65) 97),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3641⟩,⟨(R u26 Z856 26),(R u97 Z1890 97),Z2794,Z3830⟩,⟨(R u6 Z1076 6),(R u121 Z2096 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1139 71),(R (R Z2169 u108 108) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z4130,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1465,Z2393,Z3470⟩,⟨(R u70 Z668 70),Z1752,Z2691,Z3713⟩,⟨Z942,(R u70 Z1947 70),Z2829,Z3876⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4036,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u32 Z1181 32),Z2280,Z3319⟩,⟨(R (R Z522 u67 67) u73 73),(R u26 Z1488 26),(R u112 Z2469 112),Z3524⟩,⟨(R u71 Z714 71),(R Z1797 u67 67),Z2729,Z3763⟩,⟨Z998,(R u71 Z1993 71),(R (R Z2881 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4073,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2327 u125 125),Z3353⟩,⟨Z570,Z1572,(R u57 Z2506 57),Z3589⟩,⟨(R u112 Z769 112),(R Z1850 u108 108),(R u50 Z2766 50),Z3806⟩,⟨(R (R Z1051 u69 69) u81 81),(R u112 Z2048 112),Z2909,Z3955⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4108,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1409,(R u112 Z2358 112),Z3422⟩,⟨(R (R Z627 u69 69) u73 73),(R u97 (R u65 Z1684 65) 97),(R (R Z2616 u52 52) u59 59),Z3652⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),Z1905,(R Z2804 u114 114),Z3839⟩,⟨(R u70 Z1091 70),(R u121 (R u97 Z2107 97) 121),Z3096,Z3991⟩⟩⟩,⟨⟨⟨⟨Z161,Z4018,Z161,Z161⟩,(R u71 Z1148 71),(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z480,Z4137,Z480,Z480⟩,(R Z1476 u125 125),(R u63 Z2398 63),Z3501⟩,⟨(R u70 Z676 70),(R Z1769 u33 33),(R Z2695 u114 114),Z3719⟩,⟨Z951,Z1952,Z2838,Z3880⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4042,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1202,Z2294,Z3323⟩,⟨Z528,(R u32 (R u26 Z1494 26) 32),(R u112 (R Z2482 u108 108) 112),Z3563⟩,⟨(R u71 Z723 71),(R Z1821 u44 44),(R Z2748 u125 125),Z3780⟩,⟨Z1002,(R u71 Z2000 71),Z2886,Z3919⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4079,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2335,Z3375⟩,⟨(R Z578 u108 108),(R (R Z1585 u96 96) u127 127),(R u50 Z2547 50),Z3596⟩,⟨(R u1 Z795 1),Z1866,(R u50 Z2771 50),Z3817⟩,⟨(R u6 Z1060 6),Z2064,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4113,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R Z1422 u90 90) u96 96),Z2362,Z3432⟩,⟨(R u6 Z638 6),Z1704,(R Z2641 u123 123),Z3658⟩,⟨Z902,(R u6 Z1918 6),(R u63 Z2808 63),Z3858⟩,⟨(R u70 Z1099 70),Z2126,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4004,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,(R Z2142 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u26 Z433 26),Z4120,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R (R Z1450 u25 25) u31 31) u61 61),(R u112 Z2368 112),Z3439⟩,⟨(R u6 Z648 6),(R u97 Z1720 97),Z2678,Z3689⟩,⟨Z916,(R u6 Z1925 6),(R u63 Z2817 63),Z3863⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4026,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1156 71),(R (R Z2217 u108 108) u123 123),Z3301⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,Z1481,(R u112 Z2410 112),Z3510⟩,⟨(R u7 Z688 7),Z1777,Z2704,Z3739⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1968 7),(R Z2854 u127 127),Z3885⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4063,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1263 u73 73) u81 81) u90 90),Z2304,Z3333⟩,⟨(R (R Z552 u28 28) u44 44),Z1516,(R u112 (R Z2487 u108 108) 112),Z3570⟩,⟨(R u71 Z732 71),Z1831,(R u50 Z2754 50),Z3787⟩,⟨Z1022,Z2011,Z2896,Z3933⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4086,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1356,Z2348,Z3384⟩,⟨Z596,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3617⟩,⟨Z845,(R u97 Z1884 97),Z2787,Z3827⟩,⟨(R u6 Z1071 6),(R u57 Z2080 57),Z3052,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4008,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1122 7),(R (R Z2166 u108 108) u122 122),Z3199⟩,⟨⟨Z443,Z4127,Z443,Z443⟩,Z1457,Z2374,Z3446⟩,⟨(R u70 Z661 70),(R (R Z1745 u66 66) u114 114),Z2682,Z3708⟩,⟨Z929,(R u70 Z1941 70),(R u63 Z2821 63),Z3873⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4030,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1172 32),(R Z2222 u123 123),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,(R u32 Z1485 32),Z2421,Z3519⟩,⟨(R u7 Z701 7),(R u97 Z1784 97),Z2716,Z3754⟩,⟨Z986,(R u7 Z1977 7),Z2859,Z3900⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4068,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R Z2323 u125 125),Z3341⟩,⟨Z559,(R (R Z1530 u90 90) u96 96),(R u57 (R u50 Z2497 50) 57),Z3577⟩,⟨(R u32 Z751 32),(R Z1846 u108 108),(R u50 Z2760 50),Z3801⟩,⟨Z1034,(R Z2035 u48 48),Z2906,Z3945⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4103,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1372 u123 123),(R Z2355 u48 48),Z3390⟩,⟨Z609,(R u97 (R u65 Z1676 65) 97),Z2594,Z3642⟩,⟨(R u50 Z858 50),Z1892,(R Z2800 u114 114),Z3833⟩,⟨(R u6 Z1077 6),(R u121 (R u97 Z2098 97) 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1142 71),Z2170,(R Z3208 u125 125)⟩,⟨⟨Z474,Z4134,Z474,Z474⟩,Z1466,(R u63 Z2394 63),Z3472⟩,⟨(R u70 Z670 70),Z1754,Z2692,Z3715⟩,⟨(R (R Z945 u67 67) u81 81),(R u70 Z1949 70),Z2833,Z3877⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4037,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1186,Z2283,Z3320⟩,⟨(R (R Z524 u67 67) u73 73),Z1490,(R u112 Z2471 112),Z3545⟩,⟨(R u71 Z717 71),Z1799,Z2730,Z3775⟩,⟨Z999,(R u71 Z1994 71),(R Z2883 u64 64),Z3911⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4074,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,(R Z2328 u125 125),Z3357⟩,⟨(R Z575 u108 108),(R (R Z1582 u96 96) u127 127),(R u121 Z2525 121),Z3591⟩,⟨(R u112 Z772 112),(R Z1851 u108 108),Z2767,Z3810⟩,⟨(R (R Z1053 u69 69) u81 81),(R u112 Z2051 112),Z2910,Z3957⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4109,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1410,(R u112 Z2359 112),Z3424⟩,⟨(R (R Z628 u69 69) u73 73),(R u97 (R u65 Z1685 65) 97),(R (R Z2618 u52 52) u59 59),Z3653⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),(R u6 Z1912 6),(R Z2805 u114 114),Z3840⟩,⟨(R u70 Z1093 70),Z2117,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3992⟩⟩⟩,⟨⟨⟨⟨Z162,Z4020,Z162,Z162⟩,(R u71 Z1150 71),(R (R Z2193 u44 44) u59 59),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z481,Z4138,Z481,Z481⟩,(R Z1477 u125 125),(R u63 Z2399 63),Z3503⟩,⟨(R u70 Z677 70),(R Z1772 u33 33),(R Z2696 u114 114),Z3721⟩,⟨Z952,Z1958,Z2839,Z3881⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4043,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1210 u96 96),(R Z2297 u61 61),Z3324⟩,⟨Z532,(R u32 Z1496 32),(R u112 (R Z2483 u108 108) 112),Z3564⟩,⟨(R u71 Z726 71),(R (R Z1823 u44 44) u52 52),(R Z2750 u125 125),Z3782⟩,⟨Z1003,(R u71 Z2002 71),Z2887,Z3921⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4080,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),Z2336,Z3376⟩,⟨(R Z579 u108 108),(R u32 Z1601 32),(R u50 Z2548 50),Z3613⟩,⟨(R u1 Z798 1),(R (R Z1874 u5 5) u33 33),Z2777,Z3823⟩,⟨(R u6 Z1063 6),(R u57 Z2067 57),(R u121 Z2942 121),Z3969⟩⟩,⟨⟨⟨Z421,Z4114,Z421,Z421⟩,(R (R Z1424 u90 90) u96 96),Z2363,Z3433⟩,⟨(R u6 Z641 6),(R u50 Z1705 50),(R Z2642 u123 123),Z3660⟩,⟨Z903,(R u6 Z1920 6),Z2810,Z3859⟩,⟨(R u70 Z1100 70),Z2135,(R (R Z3103 u108 108) u123 123),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4005,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u7 Z1113 7),(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z434,Z4121,Z434,Z434⟩,(R (R (R Z1451 u25 25) u31 31) u61 61),(R u112 Z2369 112),Z3441⟩,⟨(R u6 Z650 6),(R u97 Z1721 97),Z2679,Z3690⟩,⟨Z919,Z1926,Z2818,Z3864⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4027,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1158,(R (R Z2219 u108 108) u123 123),(R u112 Z3302 112)⟩,⟨⟨Z500,Z4158,Z500,Z500⟩,(R u32 (R u26 Z1482 26) 32),(R u112 Z2412 112),Z3512⟩,⟨(R u7 Z691 7),Z1778,Z2706,Z3743⟩,⟨Z979,(R u7 Z1971 7),(R Z2856 u127 127),Z3886⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4065,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u26 Z1286 26),Z2306,Z3335⟩,⟨(R (R Z553 u28 28) u44 44),Z1517,Z2488,Z3572⟩,⟨Z735,Z1832,Z2755,Z3789⟩,⟨(R Z1025 u5 5),Z2017,Z2897,Z3935⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4087,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1365,(R Z2351 u48 48),Z3385⟩,⟨Z599,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3619⟩,⟨(R u26 Z847 26),Z1886,Z2788,Z3828⟩,⟨(R u6 Z1073 6),(R u57 Z2083 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4009,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1126 7),(R (R Z2167 u108 108) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1459,Z2380,Z3462⟩,⟨(R u70 Z664 70),Z1746,Z2683,Z3710⟩,⟨Z931,(R u70 Z1944 70),(R u63 Z2823 63),Z3874⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4033,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1174 32),Z2276,Z3317⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,(R u26 Z1486 26),(R u112 Z2463 112),Z3521⟩,⟨(R u7 Z704 7),(R u97 Z1786 97),(R Z2721 u61 61),Z3756⟩,⟨Z987,(R u7 Z1978 7),Z2863,Z3903⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4071,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R Z2325 u125 125),Z3351⟩,⟨Z561,(R (R Z1533 u90 90) u96 96),(R u57 Z2499 57),Z3578⟩,⟨(R Z761 u48 48),(R Z1847 u108 108),(R u50 Z2764 50),Z3803⟩,⟨Z1039,(R u112 Z2042 112),Z2907,Z3949⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4104,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1373 u123 123),(R u112 Z2356 112),Z3408⟩,⟨Z616,(R u97 (R u65 Z1679 65) 97),Z2607,Z3644⟩,⟨(R u50 (R u26 Z860 26) 50),(R u97 Z1895 97),(R Z2801 u114 114),Z3835⟩,⟨(R u70 Z1086 70),(R u121 Z2102 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),Z2181,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z477,Z4135,Z477,Z477⟩,Z1468,Z2395,Z3498⟩,⟨(R u70 Z673 70),Z1763,Z2693,Z3716⟩,⟨(R (R Z947 u67 67) u81 81),(R u70 Z1950 70),Z2835,Z3878⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4038,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1193,Z2287,Z3321⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 (R u26 Z1492 26) 32),(R u112 Z2477 112),Z3547⟩,⟨(R u71 Z720 71),Z1803,Z2736,Z3776⟩,⟨Z1000,(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64),Z3915⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4075,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R (R Z1344 u25 25) u28 28) u31 31) u59 59),Z2329,Z3372⟩,⟨(R Z576 u108 108),(R (R Z1583 u96 96) u127 127),(R u121 (R u97 Z2528 97) 121),Z3593⟩,⟨(R u112 Z778 112),Z1852,Z2768,Z3813⟩,⟨(R (R Z1056 u69 69) u81 81),(R u112 Z2054 112),Z2911,Z3959⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4110,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1411,Z2360,Z3425⟩,⟨Z633,(R u97 Z1687 97),(R (R Z2619 u52 52) u59 59),Z3654⟩,⟨Z898,(R u6 Z1914 6),Z2806,Z3841⟩,⟨(R u70 Z1095 70),Z2122,(R (R Z3100 u122 122) u123 123),Z3993⟩⟩⟩,⟨⟨⟨⟨Z163,Z4021,Z163,Z163⟩,(R u71 Z1152 71),(R (R Z2194 u44 44) u59 59),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z484,Z4153,Z484,Z484⟩,(R Z1478 u125 125),(R u63 Z2401 63),Z3505⟩,⟨(R u70 Z679 70),(R u97 Z1773 97),(R Z2697 u114 114),Z3722⟩,⟨(R (R Z973 u28 28) u52 52),(R u7 Z1962 7),Z2844,Z3882⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4044,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1213 u96 96),(R Z2299 u61 61),Z3325⟩,⟨Z538,(R u32 Z1497 32),(R u112 (R Z2484 u108 108) 112),Z3566⟩,⟨(R u71 Z727 71),(R (R Z1824 u44 44) u52 52),(R Z2751 u125 125),Z3783⟩,⟨Z1004,(R u71 Z2003 71),Z2888,Z3927⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4081,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1348 u25 25) u31 31) u59 59),Z2337,Z3378⟩,⟨Z580,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u50 Z2551 50),Z3614⟩,⟨(R u1 Z804 1),(R (R Z1875 u5 5) u33 33),Z2781,Z3824⟩,⟨(R u6 Z1065 6),(R u57 Z2070 57),(R u121 Z2943 121),Z3971⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4117,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R Z1427 u90 90) u96 96),Z2365,Z3434⟩,⟨(R u6 Z642 6),(R u50 Z1707 50),(R Z2644 u123 123),Z3663⟩,⟨Z905,(R u6 Z1921 6),(R u63 Z2811 63),Z3860⟩,⟨(R u70 Z1102 70),(R (R Z2138 u44 44) u58 58),Z3158,Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
