import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2461110 : Store4 := (node (node (node (node (node (lf 286739) (lf 16174686383) (lf 114912791199944) (lf 3309873)) (node (lf 100615985504407) (lf 136901614297269) (lf 8523604059) (lf 3408249)) (node (lf 6375858207) (lf 12819292335) (lf 132507057873069) (lf 131954818023496)) (node (lf 8560118009301034123428) (lf 128107668906181) (lf 7315628093) (lf 8560118009301034123428))) (node (node (lf 1679517) (lf 12282388643) (lf 14564237461) (lf 3162431)) (node (lf 119309428007061) (lf 1531963) (lf 1859683) (lf 3383707)) (node (lf 10805829785) (lf 17248542905) (lf 140203907735727) (lf 10805829785)) (node (lf 837765199746654370) (lf 120410416439491) (lf 140203706269886) (lf 837765199746654370))) (node (node (lf 10134659219) (lf 846777897163571364) (lf 51133398278171) (lf 3424599)) (node (lf 120407194820755) (lf 855787295844221098) (lf 136355549880520) (lf 100066832859176)) (node (lf 1351717) (lf 5033730115) (lf 132507057856689) (lf 1351717)) (node (lf 11879686309) (lf 14027432133) (lf 3178765) (lf 11879686309))) (node (node (lf 10537312403) (lf 855785096552431766) (lf 761947) (lf 3457381)) (node (lf 12684861595) (lf 103916399665325) (lf 1071986469458690218) (lf 102266795671606)) (node (lf 96218610196643) (lf 1630279) (lf 2039929) (lf 96218610196643)) (node (lf 12819243183) (lf 14027448519) (lf 3490073) (lf 12819243183)))) (node (node (node (lf 1597603) (lf 16174686377) (lf 1728595) (lf 3473717)) (node (lf 100066162565266) (lf 101717107875993) (lf 8523604047) (lf 3506553)) (node (lf 14966595743) (lf 17114325151) (lf 1957999) (lf 136354072559706)) (node (lf 1400875) (lf 7969930299079227113608) (lf 2089087) (lf 1400875))) (node (node (lf 647199) (lf 6863008549520194945170) (lf 118761350267028) (lf 3195205)) (node (lf 7969822190145161576584) (lf 11584834534455804051482) (lf 15772442819) (lf 3506559)) (node (lf 2885984291) (lf 12685090977) (lf 1144046262788145326) (lf 2885984291)) (node (lf 3020251173) (lf 981897982156300482) (lf 17249018097) (lf 3020251173))) (node (node (lf 10403111059) (lf 846777897163456660) (lf 122610379350227) (lf 3391835)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 1117024664621220008) (lf 128654135607336)) (node (lf 29140078370853) (lf 13624729795) (lf 8892402629997261095088) (lf 29140078370853)) (node (lf 15906218149) (lf 15906480325) (lf 3293453) (lf 15906218149))) (node (node (lf 12147990677) (lf 31339772813337) (lf 761885) (lf 3162479)) (node (lf 14832378013) (lf 851282596235411612) (lf 1941613) (lf 131953610063926)) (node (lf 95668787273890) (lf 113812943986883) (lf 25233924152) (lf 95668787273890)) (node (lf 16040452267) (lf 16040714443) (lf 3277083) (lf 16040452267)))) (node (node (node (lf 11275534473) (lf 3557187619) (lf 6107586627) (lf 3424567)) (node (lf 31338296188951) (lf 12416622745) (lf 139652943790286) (lf 3375485)) (node (lf 12819095703) (lf 140200551866543) (lf 69826438324303) (lf 2031736)) (node (lf 129204361732267) (lf 8560262142083443753096) (lf 141304358887647) (lf 129204361732267))) (node (node (lf 1695919) (lf 11363464596172608782372) (lf 188021991850006) (lf 3408201)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 195720318304324) (lf 109961363914776)) (node (lf 11476967587) (lf 855787295642878112) (lf 1657386792662171696) (lf 11476967587)) (node (lf 7315267629) (lf 7315497035) (lf 3195139) (lf 7315267629))) (node (node (lf 14161240211) (lf 11437260579666835947542) (lf 122610245001371) (lf 3375457)) (node (lf 4093878299) (lf 4094124077) (lf 13355929156955920744490) (lf 100067638165556)) (node (lf 99517145063587) (lf 1613893) (lf 811091) (lf 99517145063587)) (node (lf 7449485359) (lf 6376005711) (lf 3244303) (lf 7449485359))) (node (node (lf 30238650343447) (lf 66524279136281) (lf 1826911) (lf 3408241)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 7315742797) (lf 1523770)) (node (lf 89462576903014139050622984) (lf 1646665) (lf 141303956054201) (lf 89462576903014139050622984)) (node (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 3408169) (lf 8781505959783715651750)))) (node (node (node (lf 630813) (lf 12550840499) (lf 14698569923) (lf 3391803)) (node (lf 101715094462613) (lf 136901614280857) (lf 6376104017) (lf 3473789)) (node (lf 1318945) (lf 12819341497) (lf 140203907735787) (lf 139653681234026)) (node (lf 102816082649251) (lf 120410416455883) (lf 140754603065534) (lf 102816082649251))) (node (node (lf 1812111379) (lf 101716973740181) (lf 14564270233) (lf 3342667)) (node (lf 102814874558611) (lf 105015911276715) (lf 136905372803273) (lf 131951596797976)) (node (lf 15235080355) (lf 1153025970560958624) (lf 132507192107185) (lf 15235080355)) (node (lf 11879686315) (lf 14027432139) (lf 3449251) (lf 11879686315))) (node (node (lf 29139004497941) (lf 105015642742935) (lf 990912328639266970) (lf 3514795)) (node (lf 6241361941) (lf 11658617006051033448476) (lf 131407411962027) (lf 128654940913716)) (node (lf 98967322140834) (lf 13490495683) (lf 1859795) (lf 98967322140834)) (node (lf 7449468967) (lf 6375989319) (lf 3227925) (lf 7449468967))) (node (node (lf 3691241495) (lf 66524279021593) (lf 1040479) (lf 3391859)) (node (lf 6375612447) (lf 12819325111) (lf 7584194605) (lf 139650460008506)) (node (lf 128105521160359) (lf 128106595147973) (lf 140754200232120) (lf 128105521160359)) (node (lf 97318524526761) (lf 7583965257) (lf 3195179) (lf 97318524526761))))) (node (node (node (node (lf 141841429446674) (lf 11879686313) (lf 131955422773452) (lf 3375413)) (node (lf 86871620378770) (lf 12416639145) (lf 6376087583) (lf 3424633)) (node (lf 10805829787) (lf 12819292319) (lf 131957302051020) (lf 136352864600136)) (node (lf 8560118005452542083208) (lf 128106595131529) (lf 25502253148) (lf 8560118005452542083208))) (node (node (lf 1679533) (lf 12282388627) (lf 14832672917) (lf 3277119)) (node (lf 7969714099905612644488) (lf 33539064487963) (lf 876643) (lf 3408255)) (node (lf 10805813401) (lf 12819243169) (lf 140203773485263) (lf 10805813401)) (node (lf 1053937981860438178) (lf 129206509461699) (lf 141304358969585) (lf 1053937981860438178))) (node (node (lf 10403094675) (lf 846777897163571348) (lf 12765570287955625001034) (lf 3490135)) (node (lf 120409073901723) (lf 855787295844221082) (lf 136355549880488) (lf 102265856147496)) (node (lf 29139809902627) (lf 13356277955) (lf 141303419314385) (lf 29139809902627)) (node (lf 12685025453) (lf 14832771277) (lf 3195149) (lf 12685025453))) (node (node (lf 12147925139) (lf 855784546461073558) (lf 6241869901) (lf 3539301)) (node (lf 14832345243) (lf 103916399665309) (lf 1071986469458493610) (lf 119858981978166)) (node (lf 100616656707747) (lf 4899528771) (lf 3080313) (lf 100616656707747)) (node (lf 16040468655) (lf 14966989007) (lf 3522841) (lf 16040468655)))) (node (node (node (lf 13020446866) (lf 1466419) (lf 745555) (lf 3522869)) (node (lf 1253401) (lf 136901614297257) (lf 8523603999) (lf 3539321)) (node (lf 10671579287) (lf 105015911309487) (lf 69826572574827) (lf 139652607492186)) (node (lf 58827831861283) (lf 8560226109437932765320) (lf 210015244632158) (lf 58827831861283))) (node (node (lf 148439304618014) (lf 1482805) (lf 120960373522580) (lf 3342661)) (node (lf 7969822190145161560200) (lf 11584825526706189451290) (lf 15772442787) (lf 92369177608216)) (node (lf 6644080675) (lf 17248526521) (lf 1144045712696787118) (lf 6644080675)) (node (lf 7315234859) (lf 1053955576194228418) (lf 141304291852528) (lf 7315234859))) (node (node (lf 12013723795) (lf 1499191) (lf 122610379350219) (lf 3440987)) (node (lf 1286173) (lf 1548349) (lf 1925227) (lf 131952670539816)) (node (lf 3020234789) (lf 15235342531) (lf 9445818464107209818288) (lf 3020234789)) (node (lf 15906349229) (lf 15906611405) (lf 3326221) (lf 15906349229))) (node (node (lf 810733705035423890) (lf 66524279136309) (lf 14832853197) (lf 3285391)) (node (lf 12684861589) (lf 1564735) (lf 7584194667) (lf 136351656640566)) (node (lf 100067236438178) (lf 13423403202) (lf 25233924152) (lf 100067236438178)) (node (lf 12819226791) (lf 14966972615) (lf 3178785) (lf 12819226791)))) (node (node (node (lf 13423018121) (lf 3557187603) (lf 1794259) (lf 3506487)) (node (lf 31338296188949) (lf 16711622837) (lf 122610177917086) (lf 3391869)) (node (lf 14966579351) (lf 140200551866527) (lf 69826438324271) (lf 2080894)) (node (lf 102815948431523) (lf 1663051) (lf 141304358887615) (lf 102815948431523))) (node (node (lf 13825851550) (lf 11363464596172608782356) (lf 188022797156374) (lf 3457353)) (node (lf 10404368998033204142098) (lf 103916399648939) (lf 195720318304292) (lf 119856968712216)) (node (lf 15235063971) (lf 1153025970829459632) (lf 1657386792527724592) (lf 15235063971)) (node (lf 4094009381) (lf 7315529805) (lf 3219847) (lf 4094009381))) (node (node (lf 7748434236364146507923) (lf 11437233557518980268054) (lf 999920078253867210) (lf 3408225)) (node (lf 2214830101) (lf 4094124061) (lf 131407546245291) (lf 102266661453876)) (node (lf 99517413499043) (lf 4899512387) (lf 811059) (lf 99517413499043)) (node (lf 4228243499) (lf 7449747535) (lf 3260687) (lf 4228243499))) (node (node (lf 2080579607) (lf 31339638497305) (lf 778331) (lf 3457393)) (node (lf 2214846491) (lf 69823216672815) (lf 7315742765) (lf 128655343566906)) (node (lf 10920724715757726105608) (lf 1477224663142154308) (lf 136904835801273) (lf 10920724715757726105608)) (node (lf 1450033) (lf 1712209) (lf 3457321) (lf 1450033)))) (node (node (node (lf 630829) (lf 12148170915) (lf 14698569875) (lf 3440955)) (node (lf 119307280507029) (lf 12416524441) (lf 193520355475536) (lf 3506557)) (node (lf 2214846489) (lf 12819341489) (lf 132507192090831) (lf 136355548954736)) (node (lf 129204361715875) (lf 120410282221763) (lf 140754602934462) (lf 129204361715875))) (node (node (lf 5570207763) (lf 103915996995733) (lf 16711884953) (lf 3211601)) (node (lf 120407060603027) (lf 105015911276699) (lf 136905372803241) (lf 136349643374616)) (node (lf 12013887651) (lf 1153024871049330848) (lf 141303419363561) (lf 12013887651)) (node (lf 11611234469) (lf 13758980293) (lf 3482023) (lf 11611234469))) (node (node (lf 1243008891927830546) (lf 855785096552530086) (lf 999919527894007962) (lf 3375461)) (node (lf 6241624093) (lf 12685107381) (lf 131407411765419) (lf 131953475846196)) (node (lf 98967590576290) (lf 13758931139) (lf 1859763) (lf 98967590576290)) (node (lf 7449600047) (lf 7449731143) (lf 3277077) (lf 7449600047))) (node (node (lf 10256632915856673923090) (lf 12416639157) (lf 778271) (lf 3424627)) (node (lf 2080595991) (lf 12819325103) (lf 893005) (lf 119860189937736)) (node (lf 128105521160357) (lf 119311039013063) (lf 136904768684216) (lf 128105521160357)) (node (lf 11879702701) (lf 12396716465226540220488) (lf 3309867) (lf 11879702701))))) (node (node (node (node (lf 1335443) (lf 132503030833321) (lf 131955422773448) (lf 3391797)) (node (lf 100065759912082) (lf 12416639129) (lf 69825364451407) (lf 3449251)) (node (lf 10805829783) (lf 17114325175) (lf 131957302050988) (lf 1785946)) (node (lf 8560118009301034123400) (lf 128107668906121) (lf 25502253116) (lf 8560118009301034123400))) (node (node (lf 13691617436) (lf 12550824099) (lf 120960776290500) (lf 3350935)) (node (lf 7969822190145161576596) (lf 34638576115739) (lf 811075) (lf 3441023)) (node (lf 88521290514584) (lf 17248542897) (lf 140203773485231) (lf 88521290514584)) (node (lf 1053944578930204834) (lf 129207314800843) (lf 17249067257) (lf 1053944578930204834))) (node (node (lf 12013707411) (lf 828761849185206420) (lf 12765570287955625000986) (lf 3539287)) (node (lf 120409073868947) (lf 855787295844155546) (lf 131957033337000) (lf 119858042454056)) (node (lf 2751766563) (lf 13624713411) (lf 141303419314353) (lf 2751766563)) (node (lf 15906250925) (lf 15906513101) (lf 3244301) (lf 15906250925))) (node (node (lf 10537345173) (lf 1515577) (lf 6241869853) (lf 3391851)) (node (lf 10805813397) (lf 12685058221) (lf 1062978719843958954) (lf 1490998)) (node (lf 100617059377319) (lf 5302198343) (lf 25233924152) (lf 100617059377319)) (node (lf 11745452199) (lf 16040730831) (lf 3162395) (lf 11745452199)))) (node (node (node (lf 40134926082057) (lf 3691421747) (lf 680003) (lf 3359031)) (node (lf 18143619768341) (lf 136901614297241) (lf 140202699612367) (lf 3187075)) (node (lf 12819095707) (lf 105015911309471) (lf 69826572574799) (lf 1917034)) (node (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 210015244632126) (lf 10994736874783114616866))) (node (node (lf 1433759) (lf 33538661834789) (lf 188022797254726) (lf 3162439)) (node (lf 1269787) (lf 11584834533905444192282) (lf 128658095751330) (lf 98966247473176)) (node (lf 2886000675) (lf 17248526497) (lf 1974385) (lf 2886000675)) (node (lf 3288703013) (lf 1679437) (lf 3162371) (lf 3288703013))) (node (node (lf 14161207443) (lf 34638441930775) (lf 122610379350171) (lf 3490139)) (node (lf 2214830107) (lf 33539064504365) (lf 13355938164705535475786) (lf 136350717116456)) (node (lf 3557105701) (lf 15235375299) (lf 9445818464106941382832) (lf 3557105701)) (node (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 3162383) (lf 8707709976289488486564))) (node (node (lf 1237015) (lf 31339772715033) (lf 14832853149) (lf 3309935)) (node (lf 14832345237) (lf 69823216705591) (lf 7584194667) (lf 139650191573046)) (node (lf 1384489) (lf 13826064583) (lf 141303956185305) (lf 1384489)) (node (lf 16040452263) (lf 16040714439) (lf 3211553) (lf 16040452263)))) (node (node (node (lf 13423149193) (lf 3959873587) (lf 1728707) (lf 3522871)) (node (lf 10330428896601853558792) (lf 101716973658265) (lf 139652943790238) (lf 3416479)) (node (lf 14966841503) (lf 140200551833775) (lf 13503521126143666798638) (lf 131957099724906)) (node (lf 129204227498147) (lf 58829979639883) (lf 140203773386943) (lf 129204227498147))) (node (node (lf 1204243) (lf 11363446580124630417428) (lf 1540282755110715414) (lf 3162443)) (node (lf 102815008792731) (lf 103916399648923) (lf 195719646969892) (lf 1245208)) (node (lf 11476983971) (lf 1153025970829459616) (lf 132507192107241) (lf 11476983971)) (node (lf 7315234853) (lf 6241755205) (lf 3227907) (lf 7315234853))) (node (node (lf 1220629) (lf 11437260579116744491030) (lf 999920078253867162) (lf 3440993)) (node (lf 4093911069) (lf 4094074925) (lf 130307900137643) (lf 119858847760436)) (node (lf 99517413531813) (lf 5167980613) (lf 679987) (lf 99517413531813)) (node (lf 7449468971) (lf 6375989323) (lf 3293455) (lf 7449468971))) (node (node (lf 3691192343) (lf 66524279119913) (lf 8523604059) (lf 3482023)) (node (lf 2214846487) (lf 69823216672799) (lf 925805) (lf 131953878499386)) (node (lf 10920724719606218129416) (lf 1477220814650114056) (lf 140754200363224) (lf 10920724719606218129416)) (node (lf 1369121227842879528) (lf 5436465225) (lf 3522857) (lf 1369121227842879528)))) (node (node (node (lf 147339658756124) (lf 12148170899) (lf 14832836805) (lf 3522875)) (node (lf 119309428007063) (lf 16711622825) (lf 193520355475488) (lf 3539325)) (node (lf 1297054836638056472) (lf 17248542909) (lf 132507192090799) (lf 139654083887216)) (node (lf 129205167055019) (lf 129206375243971) (lf 1153061708313116862) (lf 129205167055019))) (node (node (lf 5570224147) (lf 99517816152213) (lf 136354006106264) (lf 3359063)) (node (lf 120409073885339) (lf 105015911211163) (lf 132506789159081) (lf 139648178307096)) (node (lf 15235113123) (lf 1597507) (lf 132507192074417) (lf 15235113123)) (node (lf 12684992683) (lf 14832738507) (lf 3547567) (lf 12684992683))) (node (node (lf 99516071190675) (lf 855785096552530070) (lf 1810525) (lf 3391845)) (node (lf 10805813403) (lf 12685107373) (lf 129207851638955) (lf 136351522422836)) (node (lf 1368103) (lf 13758963909) (lf 1728691) (lf 1368103)) (node (lf 11879702699) (lf 7449862223) (lf 3211543) (lf 11879702699))) (node (node (lf 87421443301523) (lf 101717107974313) (lf 8523604047) (lf 3252619)) (node (lf 4228112411) (lf 12819325087) (lf 892973) (lf 1638472)) (node (lf 128105521225897) (lf 128107668906183) (lf 1153058409375531192) (lf 128105521225897)) (node (lf 11879702697) (lf 114912858317001) (lf 3178801) (lf 11879702697))))) (node (node (node (node (lf 1597587) (lf 16174686381) (lf 131955422757064) (lf 3424565)) (node (lf 100066162573463) (lf 16711622839) (lf 69825364451359) (lf 3473785)) (node (lf 12819112095) (lf 17114325167) (lf 131957301805228) (lf 131956025983066)) (node (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 25502122044) (lf 8560118009301034107016))) (node (node (lf 385055) (lf 12550824083) (lf 120960776290452) (lf 3547567)) (node (lf 7969822186296669536392) (lf 11584834534455804051498) (lf 811043) (lf 3473791)) (node (lf 1335331) (lf 17248542881) (lf 1080995317913600174) (lf 1335331)) (node (lf 1053944579064422562) (lf 129207314768067) (lf 17249067249) (lf 1053944579064422562))) (node (node (lf 14161191059) (lf 846776247694688404) (lf 12765570287405265141786) (lf 3359067)) (node (lf 837756402579759250) (lf 846779546229620890) (lf 136355079848104) (lf 1376296)) (node (lf 3557072931) (lf 15235326147) (lf 9445818464107210014896) (lf 3557072931)) (node (lf 12684992677) (lf 14832738501) (lf 3260685) (lf 12684992677))) (node (node (lf 12147957909) (lf 31339772813353) (lf 761933) (lf 3457387)) (node (lf 12684894365) (lf 12685058205) (lf 1071985919098699946) (lf 128655075131446)) (node (lf 100617059360931) (lf 1468216364308684866) (lf 25233924152) (lf 100617059360931)) (node (lf 12819226795) (lf 14966972619) (lf 3195163) (lf 12819226795)))) (node (node (node (lf 110512261243017) (lf 3959857203) (lf 679955) (lf 3408183)) (node (lf 18143619768329) (lf 12416622761) (lf 140202699612319) (lf 3219847)) (node (lf 14966579355) (lf 140200551866551) (lf 69826572574767) (lf 1966192)) (node (lf 102816082665643) (lf 8560262142083443769480) (lf 210015244501054) (lf 102816082665643))) (node (node (lf 1695903) (lf 33538930286629) (lf 188022797254678) (lf 3211591)) (node (lf 50031738707987) (lf 105016045559987) (lf 7315677221) (lf 100065759117336)) (node (lf 11208532131) (lf 17248493729) (lf 1657386792662171728) (lf 11208532131)) (node (lf 4094042157) (lf 5436448843) (lf 3187075) (lf 4094042157))) (node (node (lf 12013756563) (lf 11437260579666835947558) (lf 121510733373595) (lf 3318163)) (node (lf 1946378261) (lf 4094124085) (lf 13355938164705535475754) (lf 139649252048936)) (node (lf 95119098552483) (lf 8338874188302428700867) (lf 9445818463007429755056) (lf 95119098552483)) (node (lf 1433647) (lf 5436465223) (lf 3211535) (lf 1433647))) (node (node (lf 1677910035) (lf 66524279136297) (lf 121510666272924) (lf 3375473)) (node (lf 14832607389) (lf 69823216705583) (lf 893035) (lf 119859250413626)) (node (lf 26940786647049) (lf 13826056386) (lf 141303956185273) (lf 26940786647049)) (node (lf 16040583343) (lf 16040845519) (lf 3277089) (lf 16040583343)))) (node (node (node (lf 368669) (lf 12282405043) (lf 1728659) (lf 3359035)) (node (lf 10330428900450345598984) (lf 136901614280873) (lf 139652943691934) (lf 3441021)) (node (lf 8191210140627843104918) (lf 9371806279240076607646) (lf 13503584176538449985582) (lf 136355146301546)) (node (lf 129205167038635) (lf 12175256455500821782594) (lf 140754603065566) (lf 129205167038635))) (node (node (lf 1543675923) (lf 11363464594523139899412) (lf 16711885001) (lf 3195211)) (node (lf 120407194837147) (lf 103916399583387) (lf 195720318058532) (lf 128653061865496)) (node (lf 12013854883) (lf 1153025970829394080) (lf 141303419363565) (lf 12013854883)) (node (lf 7315365933) (lf 7315628109) (lf 3416479) (lf 7315365933))) (node (node (lf 29138736029715) (lf 105015777091735) (lf 999920078253801626) (lf 3490145)) (node (lf 6241394717) (lf 4094074909) (lf 131407411962059) (lf 1474612)) (node (lf 94569275629730) (lf 1459208065542299714) (lf 203416228479026) (lf 94569275629730)) (node (lf 4228243495) (lf 7449731147) (lf 3195157) (lf 4228243495))) (node (node (lf 3691175955) (lf 66524279119897) (lf 778319) (lf 3359091)) (node (lf 4228128799) (lf 11732412989545260630046) (lf 7584194637) (lf 136351925076026)) (node (lf 128104447402149) (lf 1477224663142154248) (lf 140754200363192) (lf 128104447402149)) (node (lf 1369155862660497452) (lf 5436448841) (lf 3162411) (lf 1369155862660497452)))) (node (node (node (lf 1417373) (lf 12550856883) (lf 14832836757) (lf 3277117)) (node (lf 119307817394325) (lf 16711622809) (lf 193520355377184) (lf 3359103)) (node (lf 10805829789) (lf 12819308721) (lf 140203907735759) (lf 139654620758136)) (node (lf 129205167022243) (lf 129207314784459) (lf 1153061708313116862) (lf 129205167022243))) (node (node (lf 5570256915) (lf 103915996881045) (lf 1794139) (lf 3408215)) (node (lf 102815008776339) (lf 102816351084699) (lf 136904835670185) (lf 98967321215016)) (node (lf 8338730055520019054755) (lf 4765294659) (lf 141303419347177) (lf 8338730055520019054755)) (node (lf 15906218155) (lf 15906480331) (lf 3383707) (lf 15906218155))) (node (node (lf 10268876947) (lf 828762948696850582) (lf 6241869901) (lf 3424613)) (node (lf 10537361557) (lf 12685107357) (lf 1071986469458690250) (lf 139650057355316)) (node (lf 30239321546787) (lf 112163609419970) (lf 15168323762) (lf 30239321546787)) (node (lf 11879702695) (lf 14027448523) (lf 3424537) (lf 11879702695))) (node (node (lf 100615582834835) (lf 101717107974297) (lf 8523603999) (lf 3375481)) (node (lf 4228112407) (lf 17114325179) (lf 132507057873101) (lf 128656283091016)) (node (lf 6789194545579406164104) (lf 128107132035269) (lf 1153058409375531192) (lf 6789194545579406164104)) (node (lf 132503030849705) (lf 132505178579145) (lf 3211569) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2390c0670851 0xd1426f47238512 0x16e434b4725868e 0xaa394c5830e4f) (w 0x1a3c2e7472b8b9e 0x1cb6001802b0b62 0xda61b483a1069d 0x1cbe10c82db0585)) (q (w 0x1cc61d2848d08a5 0x1cce2df867f0ac5 0x1702306c6a10c19 0xc00e85ad0d1a) (w 0x12a41d384e48e6b 0x16b62d680028e6f 0x7439cc5b30b85 0x9239ec5cf0e77))) (q (q (w 0x138427381cb077e 0x1d0603a82508e7f 0x12c4330c5bb0cc1 0x31422a47438d0e) (w 0xb0c08a84548e8b 0x1d2634a86808e8f 0xad422a474b8cba 0xefc22c474d8aba)) (q (w 0x1d3e2d18596877f 0x133625184ef0999 0xa3a8c19f09cd 0x16ce2d985b1094a) (w 0x1392172c2e50049 0x3bc23783bd0796 0x83c16782308ea7 0x15a43a486048eab)))) (q (q (q (w 0x190434286a48ad3 0x1d5e14385788e93 0xa9c30bc5bf0c2d 0x1d6e14385768eb3) (w 0x1a7a3aec4610b0d 0x1d8633f875f8d42 0x15ea3b1c56b0b1a 0x1d842b34765852e)) (q (w 0x182e2de860a8ec3 0x1d9e2df869f0b19 0x1da610b827b04b9 0x1cba3b5c4750b1d) (w 0x16942bb476d85fe 0x1dc614985768edf 0x1a043b9c6950d25 0x15ae2b585870eeb))) (q (q (w 0x10923bbc29d0aed 0xe9422d477986b6 0x16ee2dd85f28ef7 0x17ce10b828104b9) (w 0x162a3bec21f04b9 0xb0a3bfc42d07b6 0x1a3c2f347818656 0x1e0e10c82c28bcf)) (q (w 0x1e162c783dd0b19 0x17923c3c4bf0ec9 0x16e434145e58d1a 0x1e2e25c85748f13) (w 0x19722f0c6590bc1 0x1d842c5478d8d2a 0x1e4634a86048f1f 0x162a3c9c2930af1))))) (q (q (q (q (w 0x11f424f879587a6 0x1e662dc86548f2f 0x19423cdc1eb0065 0x1a7a3cec58b0ebe) (w 0x11e42c747338e66 0x1df617c877c8f3f 0x1da23d0c7270c0d 0x5740b947a3860a)) (q (w 0x5ce3af865a82bb 0x160a2dec5bd0be9 0x31422d45f589ea 0x1e9e2ad84e08f4b) (w 0xcc23d4c2cf0551 0x9023d5c28f0412 0x1e523d6c21905b6 0x13d42c2479587a2))) (q (q (w 0x174c33586228f5f 0x18f2311c02b05ee 0x1a14320463d8d42 0x17c634a85f08f63) (w 0x1ece2df869f0f3d 0x1a423a7c5190e9d 0xbb43cf47b58ebe 0x18ce33a86328f6f)) (q (w 0x1ee623c87330b1d 0x16dc3ddc6810ac5 0x1efe3a585628f7b 0x166a2f8c5f10c09) (w 0x14842cf4605860a 0x44419b459f860e 0xa0c12d4105820a 0x1f0e20984548f83)))) (q (q (q (w 0x19b231ac68d0c69 0xac28a85d50c9e 0x1ef63de86928bab 0x1ca432f47c58b06) (w 0x160a3e4c4b10f8f 0x16bc2d647cb89de 0x16be3df84b08b5b 0x72394c7290d05)) (q (w 0xc142cc45c18b82 0x1cf639e802a8f9b 0x12c22d8c68f0b61 0x12c23e7c4a309d6) (w 0x1f4e25187d189de 0x16b23eac4ef0b09 0xd8c1ba47d7881a 0xd54258435386a6))) (q (q (w 0x1f661fc852e86eb 0x1f6e14082170481 0x162a393c7270cbd 0x1f7e28587dd88f2) (w 0x12ca3f0c7270fa9 0x16e634b85b90cbe 0x12ca3f1c4ad0abd 0x197425947e58946)) (q (w 0x19762b386810b6e 0x15da3f3c7bf0965 0x14242cb47e9852e 0x1fb627784b28fd7) (w 0x157a3f7c50b0b15 0x11cc24d47f18266 0x1d421747f387f2 0x1e663cc86828feb)))))) (q (q (q (q (q (w 0x1fde00280070959 0x16fe2df86770aad 0x184e32186590c25 0x1a94308c6850c21) (w 0x1fe61fc849a8cef 0x1e663fc87990ac5 0x157a3fdc4d90591 0x18c12347fd8fee)) (q (w 0x200617585988fff 0x1d42401c21f0581 0x1dcc32947518956 0x15ae167856a900b) (w 0x162a403c7290ac9 0x202e2c188098f6a 0x19ba406c7b50b0d 0x19be297869f0d42))) (q (q (w 0x159434fc4f50e51 0x16dc3498582901f 0x158c27487288b6f 0x204616785868e53) (w 0x195a409c4ed0b05 0x17bc08e46578cb2 0x205601585d30cd6 0x158a40bc5730671)) (q (w 0x1744015469f8d3e 0x184e30982508ba3 0x19ca3f2c4eb0fc9 0xa7426246738cea) (w 0x206e284852e9033 0xb2240ec04f018d 0x169c2cb481f89ba 0x185631386149043)))) (q (q (q (w 0x1e4a411c0d50939 0x16942cb48258b52 0x20a62d28578904f 0x177a415c5a50b35) (w 0x1aa42c545df8d0a 0x197a321c6430cb2 0x16e42c1465f8d0a 0x20b610f855e8b73)) (q (w 0x19a2417c20f0461 0xbfc2d046698d1a 0x1c2421b86fa9063 0x20d61a283aa9067) (w 0x1c322e6c68d0b99 0x83437048378946 0x12ec3bb46e1841e 0x20e618385988eef))) (q (q (w 0xc442cc483b8a42 0x19e42ab483d8a42 0x1fa625d87e88cf3 0x9721e2c3c50801) (w 0x10b241fc3030102 0x11de23b849f079e 0xbd4420c48b0b1d 0x11a441185869087)) (q (w 0xd5a411c6970caa 0x211625984b7094a 0x1ff2316c68d0c59 0x8c28247fd80a2) (w 0x38439f45038a06 0x19c2282c2c90582 0xe22423c5850ee6 0x374092438987e6))))) (q (q (q (q (w 0xd841c448498206 0x212e0cf82c08713 0x1612426c1bb0581 0x1612349c6950d26) (w 0x11842c1484f8f6a 0x4dc09a82c090a3 0x56e098815a90a7 0x19063428641085d)) (q (w 0xb02314c68f0c51 0x1e9c1604855833a 0x7439c85fe8f4f 0x118440945ff83ea) (w 0x16c62d880028e73 0x1f72423c8470a5d 0x1722337c3f90cde 0x8ca2e4c01d0c9e))) (q (q (w 0x93a02cc05905ae 0x720ecc1db03b2 0x160c16b82d508ce 0xb5c2c3424f8b0a) (w 0x1734015464f88d2 0x215e0cb82c08b9b 0x216627f85010049 0x1a0242dc10f0585)) (q (w 0x13c400e46938d26 0x1a3c2e1824f09e6 0x193c288802b0b9e 0x13c606e8334849f) (w 0x181a279c6950cc9 0x1d7c3f745c38d0a 0x3c05545cf8cfe 0x199634985668c0f)))) (q (q (q (w 0x1d02333c6750ccd 0xe941f8467584d2 0x1a14352879e8d27 0xf942a746838d06) (w 0xe94272485d8a8e 0x21861d2845290bf 0x1eb241ac3bb1069 0x6ec0ad48638526)) (q (w 0x167e2d3859e82b7 0x1ff241fc285107d 0x13d42dc47fd809e 0xe2da80028b73) (w 0x722dac5c70039 0x172c00e45c58b8a 0xae2e9802a803b 0x19322abc67b0aad))) (q (q (w 0x189c2f145c78cb2 0x174e313861c8b97 0x18622f1c6a10c8d 0x1a5432446198d2a) (w 0x189e34a86788c3b 0x17da2abc6850aad 0x1a3431045f78d1a 0x175e34785d68c43)) (q (w 0x18da2fcc68f0bf1 0x19f42ec46378d1e 0xe33e80028bb3 0xaa2dac66b0b69) (w 0x189400e402b8cd6 0x189623086ee803b 0x191e26f81bf09cd 0x160a324c3a7069d))))))) (q (q (q (q (q (q (w 0x71c0ab46258c4a 0x18c326c2450486 0x11b432380248cb3 0x5343aa466b8896) (w 0x137c32385068cf3 0x19f63d085848cf7 0x1a1616784f50cf2 0x1966002821d0cb1)) (q (w 0x19ee1a2835b0cf5 0x161416784610da9 0x19aa347c5f50d1b 0x105c2af466b88d6) (w 0x3b42124695843a 0x11bc21246a18852 0x1a342c146ef8d42 0x12ac00546258c4a))) (q (q (w 0x13d4347468d8952 0x92410d81568d1f 0x44c04148658486 0x1054254855e90cf) (w 0x14ec29f84de90d3 0x1254017849090d7 0x12ac10d855e8923 0x14a40168496892b)) (q (w 0xbb42c7486d87de 0x13d4277871490df 0x21ce25184b090e3 0x1c623e8c8370fa1) (w 0x43c063487590e6 0x1ba43f786e690ef 0x13bc38c487990de 0xfac1b7487590ea)))) (q (q (q (w 0x21f61f1840490f7 0xd3a43fc113010d 0x682440c3eb07ce 0x1382441c4e70c8e) (w 0x492442c19f10b2 0x118438548878212 0x9c413786aa9113 0x1b0413c86ae9117)) (q (w 0x1d4219488b9116 0x1a41738242911b 0x1dd63ba87d4911f 0x1c22282c19f0a09) (w 0x644271489188c2 0x11e4239870a9127 0x1afc13586c08e17 0x9bc13a86d08d7f))) (q (q (w 0x1afe2b2826f8d7e 0x1cb244ac40b085d 0x17ac08e4897894e 0x225e25288969133) (w 0x226e08e85b50bdd 0x21bc44ec6270d45 0x22861108168913f 0x228e21d829f0af1)) (q (w 0x229621d828d0af1 0x972453c2750ac9 0xbbc39e48a98ab6 0xbb412848ab85e2) (w 0x15fe14f857e915b 0xb3616681490461 0x229e38888a70d8d 0x117c1fbc3f70935))))) (q (q (q (q (w 0x22be103854a88bf 0x20d2166c20f0599 0x15a441748b187ce 0xe405948b3829a) (w 0x179c2fc818d0556 0x8cc06782a8916b 0x22e60848336916f 0x22ee255819509c1)) (q (w 0x126a45ec89b0939 0x75439e48bf8f2a 0x2306285871683ab 0x16ca461c1350341) (w 0x11f445f45b3894e 0xba4065811c917f 0xce42e681c30bd6 0x126c08c83d3066a))) (q (q (w 0x19e2065c49d0b16 0xf4e34b81c38b86 0x12243bf48c59022 0x6ac3ac86028eff) (w 0x13f42e04759859a 0x23260e186a4918f 0x40608080f70939 0x1cac3ca811d093d)) (q (w 0x232e35286550bda 0x2ca466c4fd0e75 0x8cc2da80390bd2 0x162a467c20f059a) (w 0x17ec23e818d049e 0x1cec2e482ab0e56 0x20bc16688cf0286 0xbbc178820f059e)))) (q (q (q (w 0x186c40884670c9e 0x1a2c45348d18d4a 0x1a2e21f88d10c16 0x229e01d8037085d) (w 0x70c34548d380b6 0x1a5c468468b87a6 0x161432788cc91a3 0x23564088467059e)) (q (w 0xbbc17884791196 0x1caa46bc6970c9e 0x235617782f111aa 0x5c4001812d0555) (w 0x1bc047840d0166 0x7dc0a68433085a 0x17242e285e50c02 0xb3c27e820f0b82))) (q (q (w 0x143424f82ef05e2 0x10fc46a879507b6 0x161440884670c9e 0x11e42c5863d059e) (w 0x182430185bb11ae 0x195434b86a511a2 0x127a037c43f0c36 0x22fc3ca84671136)) (q (w 0x70c037417188fa 0x16c01b843280df 0x16d439585db07b6 0x53427e82370e76) (w 0xbbc178820f006f 0x235c3d885c308f2 0x161440884670c9e 0x103c23b41c3859e)))))) (q (q (q (q (q (w 0x1cac2ed811d00b6 0x8dc39d85b50bda 0x7de139814d09fa 0x1cac08e83f5093d) (w 0x52411b45bb8bda 0x18062eb873b11a6 0x180e21c87030b76 0x19443af81c30b15)) (q (w 0x193c2c2846703ee 0xbc410782cf1022 0x1ec42e1847905de 0x109a0e1c27311ae) (w 0x7de0a6823700aa 0x119c23486030826 0x1d7c32b80cb08ba 0x1ec40e186910d36))) (q (q (w 0x83c16788d70b86 0x99417782f105d6 0x9d413986bb08f2 0x8da301c2a100de) (w 0x13d4422461b829a 0x103c03d84328ca3 0xf3e24f8477079e 0x5c639d81710e55)) (q (w 0x16ea01bc479006d 0x170c3d880370f3a 0x119c27e873b1196 0xb3c408864f0b0a) (w 0x11e417782f1041e 0x11de4698236806f 0x5c42dd81490bae 0x195c065846708d2)))) (q (q (q (w 0x1a6c2e187b10ebe 0x11e401b86970d22 0x1d5c21d84370d62 0xbac10782cf0542) (w 0x1aba01bc2ef05e2 0x9cc13280371146 0xde037860305da 0x20bc23381b502e1)) (q (w 0x195c408864f0b0a 0x1a243b987910ebe 0xb3c2b386810cfe 0xaac0a3818c80df) (w 0x17a42fb824f0166 0x11e42da85c10b16 0x8cc23381b500ae 0x20443278585105e))) (q (q (w 0x1dcc3c886190ebe 0x1bc2b386810cfe 0xbbc178820f059e 0x10b401e807a80df) (w 0x1cac3d883db0866 0x233401ec5dd1196 0xf3a03dc64f08f2 0x17742f6872b023a)) (q (w 0x1cec0da8476879f 0x1ec432b83cf0bae 0x162c35286a90b86 0x193c2c2846700f6) (w 0x11e410782cf1022 0x1ee17782f10f7a 0x1b1a1e7c46707ed 0x83c3ac4037806e))))) (q (q (q (q (w 0x193c3d0805887ef 0x16ee464879e80b3 0x1a442e18617116d 0xfea2eec64f0d2e) (w 0x13b424f8097001a 0x3ec079805b031a 0x17642fd80270052 0x177204bc8cf0c76)) (q (w 0x25a07dc20f059e 0xe439d85c50b92 0x8cc15482a70286 0x170c30c8657105e) (w 0x1a9435186a90bbe 0x119c1fb84790b1e 0x83c16788110b0a 0x25e21f83d301f6))) (q (q (w 0x53411b803900b5 0x6ac1e9c5c50bb2 0x2044327858508ce 0xa9c3b9820f059e) (w 0x1a8c2e186190552 0x9cc23c858f0d4a 0x25e10782cf012e 0xa9c2c681b503a9)) (q (w 0x1e4430c875f105e 0x75610786810cfe 0x1b1a1fbc43b0af1 0x22ca01bc037012e) (w 0x17c40ba4097859e 0x5260a482cd0362 0x5d61fa836506ed 0xdc38941b18e56)))) (q (q (q (w 0x1c7c45286bc806f 0x99c13a82730dda 0xfee23088c486ef 0x11d440887b50b1d) (w 0x25c38444ed88c2 0xebc20884428bbb 0x126c395873b0b62 0x17721d7c475117e)) (q (w 0x34c44c43fb87f6 0x104645f849d0b9a 0x340a4873b0361 0xa1c35985791066) (w 0xedc23086e3114a 0x1a7431288110c9e 0x19e4304860b0c66 0xbb417783fb0ac2))) (q (q (w 0xdc2dd82a105e2 0x127404688948293 0x159c36688a50d56 0x1ec43c486570466) (w 0x1a5c34d86c10b86 0x11d4276881105da 0xb3c0a486c508c2 0x32a046c037041e)) (q (w 0x1a4434d875f0cae 0xbac15088911022 0xdc23c82ef05e2 0x234132827504e6) (w 0x1b8c45286b28293 0xbac15080ca8363 0x1a443af82ef05e2 0x1184408869b0cae)))))))) (q (q (q (q (q (q (q (w 0xdc23c81490362 0x234139826704ca 0x13b40d887088293 0x99c13a82730292) (w 0x32a0a4c08d006e 0x1b1423a826504ee 0x127404888948197 0x32c36688a50d56)) (q (w 0x1b043d8875f0cae 0xbbc34b86910d36 0x204417582f105da 0x1b14230847509da) (w 0xdc150808d0292 0x1b3c44488c4811b 0xdc04686cf06ee 0xf5c44b8556806f))) (q (q (w 0x111422180af054a 0x23634b86910bc6 0xb44048c4fd0b09 0xb441d9873c8197) (w 0x161c2c1849b117e 0x5262c782ef05e2 0x22b201bc0370dad 0xbbc39541b1842a)) (q (w 0x6ac153437785e2 0x10aa0d5c2d10b0a 0x10c03543fb81be 0x43c22c456181be) (w 0x17b6255855e8bbb 0x35c24f45f18442 0x157a06bc3f90ff2 0x16ea2fbc41b0446)))) (q (q (q (w 0x119c0ea45bb8d16 0x1a043b988110b0a 0x11fc2b280fb059e 0x10fc037858f0f0a) (w 0x1b14230856a80df 0x1be3b0809700de 0x9dc135807b0b1d 0x1be037873308f2)) (q (w 0x1b342dd88911189 0x170c3d8860080f7 0xb3c10788d7007a 0x163c17782f10b16) (w 0x9cc234846708f2 0x1bc366807b04ce 0x83c208861a807b 0x195c2c782ef05e2))) (q (q (w 0x204434b869b0b86 0x9cc23c82cf007a 0xf603786cd00f6 0xf435187730385) (w 0x25e03786cd00f6 0x25c0d583d30551 0x1864408864f08ce 0x1a9435185c30ee6)) (q (w 0x9cc167820f007a 0xf603786cd00f6 0x114a037c40b0119 0xde41af407b8bba) (w 0x46c39e408d8686 0x127c06b811c812f 0x1a1438740fb87f2 0xf401b85a904e6))))) (q (q (q (q (w 0x161423388c68237 0x6ae16788110c9e 0x6c00c84a71169 0x185c42284b3046e) (w 0x1a5c348865f0b86 0x18a40a684f50356 0x83c1b883770b9a 0x6e17782f1059e)) (q (w 0x6ae16786970f5d 0xddc2eb814d08ed 0x19420e1c2cf041e 0x1a6c32b87f9029a) (w 0x18a400c84690c9e 0x170c32f83770386 0x162c28681ab0f62 0x662d4870f0b1e))) (q (q (w 0x6320d5c2cf0f5d 0x33411b82ab0286 0x5e00b820f01a6 0x83c35c843b03ed) (w 0x20442c2845d09ea 0x1a9435185c30ee6 0xb3c209811b0032 0x6601e80370b52)) (q (w 0xb3402b8143075d 0x1d7c32b82330eaa 0x1a4434d85c30bc6 0x204417882ef0d2e) (w 0xb3c383846109da 0x166107827300b2 0x33635187730d1d 0x162069c4611021)))) (q (q (q (w 0x1662d482730d0a 0x1a443af806f0b15 0x13b440882f105de 0x642d4870708c2) (w 0x22aa037c037007a 0x193c312846709f2 0x3ea08dc2a11022 0x6c01586fb0bde)) (q (w 0x195c17782f108c2 0x205200dc11b0d36 0xddc2fc849d002e 0x170c30b86570036) (w 0x46c34b86910d36 0x6401b8059059e 0xbbc17887ef007a 0x1bc2c5850d0b1e))) (q (q (w 0x11e400c806f019a 0x66206842c802f 0x1b1a00dc7a10465 0xd8c00c4017802e) (w 0xde00b87128057 0xf622a85610855 0xd1402cc3bb06bd 0xde01b86d680df)) (q (w 0x1612066c8050b05 0x46e16880fb89f2 0xf3c24f8469012d 0x161a04bc3f90ff2) (w 0x160a0a1c46905a6 0x17040e1c46709ee 0x16320eac11b0286 0x19c429741f78a16)))))) (q (q (q (q (q (w 0xbbc287858c859b 0xbbe0b987ee85a3 0x1f921b1c7ef0e19 0x174c34e43af829a) (w 0x118c23288aa87a7 0x11de3b386908823 0x6a609481a90319 0x1092242c4850b15)) (q (w 0x156c44144f986a2 0x9440eb82528ad7 0x16ee140825a83af 0x8c2048c2d50121) (w 0x170c25985538aa6 0x1e3433845d78cbe 0x156427c84b08bbb 0x6f416444f98942))) (q (q (w 0x197c25845ef8586 0xdba300c6970bf3 0x2f422c46038686 0x182e03382428c13) (w 0x1a4230bc3e708b1 0x12fc2bd461b8b7e 0x33606687f88c4b 0x209a314c2ff1055)) (q (w 0x161231dc52f0a12 0x19f411946518d2e 0x129425385ac8cf3 0x45408782c48cfb) (w 0x1a3e0a6865c8d17 0x9d40a684a30cb9 0xbcc0ec858c8cbb 0xbce3de858483b3)))) (q (q (q (w 0x1aae0b2830104c1 0x1abe286847d0b15 0x157a359c2f11081 0x187c16c46fb8942) (w 0x1e421747558b6a 0x1d662d2859880f3 0xe5a3b0c7bd0b0d 0x1d9e1eb83418682)) (q (w 0x1e5605381210111 0x9423cec4130855 0x3ea038c2f500e2 0x14442e640fb85aa) (w 0x1ebe23987f48f43 0x1ed624483650859 0x1f960ce83110591 0xb22413c1e509c1))) (q (q (w 0xc441604833833a 0x1f362d387cc9083 0x16820f5c1eb02d1 0x14ec2cd4845861e) (w 0x3e42c748838b42 0xfbc26f40f981ee 0x10ba44ac4531123 0x166244bc40b08e6)) (q (w 0x12042174899861e 0x15142d5489b8816 0x209a456c3350662 0xd5a413c16903da) (w 0x162401b48b38c56 0x22de0858082916b 0x1cd2463c4bb0af9 0x2520a2c14b028a))))) (q (q (q (q (w 0xf64217416f82de 0x3a409243d98862 0x232607283368863 0x31a465c1bb0341) (w 0x10e403548cd81c2 0x2346240858a919f 0xd7a469c0650879 0x228c03543c98792)) (q (w 0xb1246ac55d0856 0xcc246bc0ef01c6 0xcfc00c48d98142 0x94403a86b48033) (w 0x236e0268866867f 0x185e20986170f85 0x1cf246ec3090b35 0x126c24e83f501aa))) (q (q (w 0x18842e040d5879e 0xbde16782d505ee 0x921bac4fb06e9 0x1aa21fac3cb01de) (w 0xb4c2e045c78b8e 0xb4e2c1858709ee 0x89427bc2270015 0x10b41ed83668c43)) (q (w 0x92216c4790b16 0x1392171c2e105c6 0x7ac12e48df833e 0x1c9402c48e184be) (w 0x12ec145857680b3 0x238e03384268aef 0x222472c2190abd 0x239e05580a90082)))) (q (q (q (w 0x157a054c29b0151 0x1daa026c04d0096 0x83444ec40b113a 0x189c307874091d3) (w 0xf261a383c88c1f 0x11623a0c34706bd 0x1f1c3e848eb818a 0x13d43e447c789de)) (q (w 0x23b627d85828fa3 0x12d2477c0c5058d 0x972478c5630e96 0xdba479c26302f2) (w 0xcac0bf436f8696 0x23d61d384528657 0xf461e883dd0a5d 0x1dfa1eec41b0e89))) (q (q (w 0x157a3a2c63d0ebe 0x13a426f477f8832 0x23de22185830726 0x228612e88a104c1) (w 0x10ba47cc5b70c7d 0x31a47dc58f01fe 0x118c39d48fd800a 0x504120446388ca)) (q (w 0x1f5425984658596 0x16ea47fc4ef0946 0x1c0354901842e 0x228c3c9806a9207) (w 0x19d61068674920b 0x18fa483c1410fcd 0xc143e049098c4e 0x243610682529217))))))) (q (q (q (q (q (q (w 0x169c487c2ff0b31 0x19c30349118a32 0x96a489c2950872 0x10e4213491582c6) (w 0x24660988156922f 0x15fa48dc5a51145 0xb3c2c2457f8b52 0x19c14a8244923b)) (q (w 0x19e61678678852b 0x1d2621987490f3d 0x247e10f830f04b5 0x248623a84610935) (w 0xe4245bc049116d 0x232a1f0c38d07c2 0x79446148cb8262 0x1aae14186aa9187))) (q (q (w 0x19ea46fc4ab11bd 0x9d4347467b868e 0x5e2c480168d1f 0x9217bc2d705ed) (w 0x8ac00b492381be 0x22d60b688b4802f 0x165a0f6c1ed0065 0x149441c49258a46)) (q (w 0x249e08981ec9073 0x100a494c16504b5 0x31a1dcc3df0772 0x38c063492b8092) (w 0x1b0a496c45b08a6 0x186c2c1492f829a 0x24c61de83aa8c37 0x1b4636982150da1)))) (q (q (q (w 0x110c0ed83d70ba9 0x1d7c2f1858f0b16 0x24d61c984cc9267 0x95249bc8090f95) (w 0x184a12ac2ed042a 0x165a309c2ed042a 0x42c49549398a3e 0x24ee00380829257)) (q (w 0x231a49ec2250015 0x682463c29d0b52 0x137c27184ab03ce 0x137c0f481a0927f) (w 0x11ac22c494189ca 0x1d7c31e842c9287 0x16cc252867f0c5e 0x10b647885630aa2))) (q (q (w 0x24aa252c11510b5 0x724124462f81c6 0x123c019485b8396 0x7241234945891a) (w 0x1fb625187ec928f 0x9144a4c1510015 0x252e2ae8415082e 0x2536236846b0049)) (q (w 0x245a4a7c1b70ea9 0x1474019491780be 0x64c16049518a36 0x255617f82c092a7) (w 0x255e16f82dd0049 0xb4a0cdc19b0065 0x121c2e6872b08c6 0x1dcc08d858f0f0a))))) (q (q (q (q (w 0x19fc3af82d10d02 0x10442e682d288c7 0x1212169c2f10236 0xb4423182d30a1a) (w 0x1a0433f87730ebe 0xb4e0a8824085a3 0x2f4208c39f0049 0x104c231c7c308a6)) (q (w 0xb9617382e4890b 0x121e2a2853f0399 0x1e8229fc2850ef9 0x1dcc42845458a26) (w 0x85c13e89288f0b 0x2566165875c8f43 0xc0c4adc3010065 0x4540f7803292bb))) (q (q (w 0x221c19b495f87de 0xb0a4b1c20712c3 0x26c212496585f2 0x1a84035409b8856) (w 0x59413149678852 0x24741e982a892d3 0x6f40d143d3859e 0x43c10f82c9094a)) (q (w 0x25ae2d38598894b 0x10ac02a85690465 0x185c41a84588ad3 0x13d43f3496d8826) (w 0x23d620c88f492df 0x25c6010802305d1 0x25ce08580490111 0x25d6088810b0591)))) (q (q (q (w 0x1c7a4bbc41308a5 0x1a1c2b1871703ee 0x7de32d86610ebe 0x163c330c1730961) (w 0x25e638e87150946 0x19cc2b188c10a61 0x163c35286a70f12 0x7340f981f710ea)) (q (w 0x5040fb84b683e7 0x21c423882eb03e6 0xbac238887112f2 0x114c260835d004a) (w 0x104c17f835111be 0x185c15880bd057a 0x7de10181cc83e7 0x1b2c38d865d0db5))) (q (q (w 0x53c0fb45318e2a 0xe6405e80250986 0x185c15e82b103e6 0x218c473806a83e7) (w 0x73418f832305f2 0x11e438941f7805e 0x109c3f881f68647 0xd7c01283810706)) (q (w 0x2400284530732 0x185c15880bd057a 0x7ce11281f30826 0x1c3c389866106c5) (w 0xb4a0fbc83710e2 0x237c0fb4363852e 0xd440f9847107ce 0x1f4c38b41f385fe)))))) (q (q (q (q (q (w 0x197c3c488c18ac6 0x1c7a4bcc58f0d4a 0x12344bb497b91e2 0x25f632f84b492ef) (w 0x1c7c2b1874b10e9 0x81c3f881cc8e97 0x1a3a4bfc025044a 0xe644bf498189de)) (q (w 0x2f415e841308a6 0x25fe0f986170562 0x152a4c1c2910c15 0x230218fc321063e) (w 0x197c3c4835111be 0x11c4175858f0d4a 0x237c1a882ff0e96 0x1b22460c97f07ce))) (q (q (w 0x12d43e986d9029a 0x197c4c2c83712ff 0x2626352858e930f 0xbac4318713130e) (w 0x114c23888df0976 0x20dc4be498b8826 0x1fc44c5497d9312 0x12e41af83bb12ee)) (q (w 0x89400483511182 0x1d2a0f9c41303e6 0x9ec12047f192f2 0x25e610787a89183) (w 0x12c24c4c78d1309 0x26363c6898b90e2 0x23c24c7c381084d 0x24bc4be49918282)))) (q (q (q (w 0x1be601b86d30df2 0xd7c01080c70c2d 0xbc0f98009000a 0x264e06f80c692fb) (w 0x109a4cac0370de1 0x104c00286171326 0x7cc4be8381005e 0x454086845683e7)) (q (w 0x7bc0f384e092fb 0xdc35f86f6932f 0x266e17d80329333 0x262e352865f1315) (w 0x267618883130065 0xd7a4cfc199027d 0x264c01089a1931e 0x24002896d018e))) (q (q (w 0x265a4d1c02d0826 0x1f0a4d1c9a30956 0xca4d2c115021a 0x268e0f989a51346) (w 0x266a4d3c1530399 0x7ce4d181f3134a 0x1a024cdc8710b09 0x264a4c6c563131a)) (q (w 0xc424b49a38086 0x1c724d5c02d1353 0x1c7c3df87190f9e 0x1f3e18384968f7f) (w 0x2a4d6c27b0c99 0x114c4d7c4190836 0xaec2af49b1891a 0x26d60ac81cc9367))))) (q (q (q (q (w 0x114c1dd83451341 0x25b408689a30826 0xdfc1e084009343 0x12341838032936f) (w 0x25b408689a11373 0x1b4c277865c9377 0xdc37986f70d86 0xc441a84528cbb)) (q (w 0x16a43ab46c38826 0x26fe23887f1137b 0x81c18d88650df1 0x1fc425d85a90a96) (w 0x125c1f783e3063e 0x268423889bf0842 0x26ec4d282eb06a2 0xc424b86c28637))) (q (q (w 0x26ec4d2831b062e 0x1bb413586de8637 0x1d2c4c5879e8d87 0x19843cf46df906e) (w 0xd4441b88710e26 0x24bc369466185d6 0x1bb610b82448da7 0x11c437cc35103ed)) (q (w 0x26ec18d866090cb 0x19861a2800a8637 0xbac497c3510fe1 0x24be238892e9317) (w 0x268600583470abd 0xc6c4b680c50576 0x91a18dc1f30826 0x268c22b49bb85ca)))) (q (q (q (w 0x1c7c45a86cc937f 0x83c1e949c18dee 0x1ffe10e87fe87a7 0x1b0c2b249c385ca) (w 0x106c47546c38e3e 0x271601983e711d7 0x271e1ee866108a5 0x27260f78893127d)) (q (w 0x1f0a49fc023127d 0xe0421389a30f9e 0xc40f789c900b2 0x1f3e18d89a50826) (w 0x115403789a3131d 0xd7a4e5c41308a6 0x250202cc059127e 0x31c010801f0e82))) (q (q (w 0x2a49fc06f08b2 0x104c49f894186b2 0x24fe0f9831b134a 0xfbc4d1898f00b1) (w 0x24fc00380330c2e 0xc6c4d284131396 0x106c22a40598f9e 0xca3e7c10d0016)) (q (w 0x1162430c41b10c2 0x137c2718559057a 0x273625c8528927f 0x23d44e7c3dd0015) (w 0x16418d81f313a3 0x275617d805893a7 0x2504037895f127d 0x27544e2831b03e6))))))))) (q (q (q (q (q (q (q (q (w 0x1664d2805913a6 0x31a0f9c2e3048d 0x1f2218dc0e3021a 0x1c6a3e4c871106e) (w 0x20d422d493f8fa2 0x116a4a0c02f021a 0x250401949a58636 0x169c28f88ae938b)) (q (w 0x1eec43885b693a7 0x20dc4eac93f0b6f 0x274e22e89d313af 0x276611082230015) (w 0xfa422d87fd018d 0x27144e985a50b2e 0xd441af837f060e 0x1644a6846d078e))) (q (q (w 0x26924e2c4131282 0x1644e28007068a 0x4544dc49c58826 0x264424349b9938a) (w 0x27544578711063a 0x121e0f381ef106e 0x54c4c8c6590015 0xc7419081cd132a)) (q (w 0x26524e2c1e103ce 0x121c25f89c50f26 0x253422e835106be 0x26dc1e3841d1372) (w 0x22ba243c0590062 0x1c4d248af8b52 0xc441a8487138b 0xd7a243c0590826)))) (q (q (q (w 0xf1c209806f138a 0x90a4e9c059138b 0xf1c17289d904f6 0x27544a0831693ab) (w 0x121c21184bd0cba 0xd644dc80590826 0xbac1a886df13a6 0x1f1c37944879372)) (q (w 0x54c005465d806e 0xb9432c87c78492 0xd6425f865d0526 0x11741a8848713a6) (w 0x1644a68423078e 0x26e44c544879372 0x90a32ec48708e2 0x22bc37c494185ca))) (q (q (w 0x197424b83e307de 0x26e42438471022a 0xca243c059129a 0x14c005465d8d26) (w 0x262e24a800a8df3 0x113c02949b98d2a 0x272400580870ab6 0x148c01949d3932e)) (q (w 0x23418483070cba 0x121c4e2837f078e 0x88c02949d580b2 0x88e088810d0016) (w 0x256e34988bb12b6 0x26b2111c5f10445 0xc0c01949db842e 0x256e4ad851d0a36))))) (q (q (q (q (w 0x10b24e9c9d3062d 0xdc38986f70da6 0xc7c00580350cb2 0x266218fc94d1176) (w 0x135c4dc87130d06 0x147418b810d08b6 0x12e425e895b063e 0x2534209837105d6)) (q (w 0x25ec3dc893e863f 0x14c12b817f0282 0x12842ad844f0986 0x7844cb89c90016) (w 0x1a4c45d865d0f36 0x217a216c45d05d6 0x6560ca80330956 0x19fc3af858d0e25))) (q (q (w 0x19742b1893e8cbb 0xcec0de84e50942 0xa0c49580a71092 0xe94261845b0406) (w 0x10b428481ef0066 0x10b62d5845d05d6 0x97a32ec69312b9 0xa1c0f5845b1256)) (q (w 0x27340ca83a513b2 0x10b425f865d03de 0x17d438e41eb8446 0x1d7c34087730f3e) (w 0x158c38842238cfe 0x11741758223085b 0x228c19388e68447 0x7bc45d89d3053e)))) (q (q (q (w 0x19764a68413062e 0x2c029821d1329 0x44408689cd1176 0x12fc32e802f005a) (w 0x275418f81eb0446 0x11b4211894d06b2 0xe041c1837f0826 0xf1c0468351138a)) (q (w 0xca046c48700b2 0x88e08a81eb891a 0x9644e1817f1329 0x14c46581b904ae) (w 0x2c1f789d909c6 0xe0c1118497062e 0x113422483c706be 0x4544a681950846))) (q (q (w 0x164046844b1392 0xfbc0194223890e 0x2724111872504af 0x121c04681150896) (w 0x9fc376408d80b2 0x96609f800a8447 0x204436d88130db1 0x1c1d389a4862f)) (q (w 0x121e10e800a863f 0xca18fc419063d 0x1e4a32ec81d0ef6 0xabc0e646838b4a) (w 0xe9429442af8572 0x265c0cb84e109ca 0x7ce10c81f28da7 0x15923c9c9890d01)))))) (q (q (q (q (q (w 0x1a4a3a1c8710e86 0x232349c48d0a46 0x12ac37c479b85fe 0x8940ac47b98ab6) (w 0x1c443c986be9027 0x65c0ca89b48f27 0x31400541958f26 0x6ec0a982c70f27)) (q (w 0x81c0ca821903e6 0xbec17e82f905ba 0x108c04683c706a2 0x54e2618059129a) (w 0x10c20cac4bd06bd 0xb1c19d8973014e 0x1b4c0e6855b02f6 0xb7410186df032e))) (q (q (w 0xd7c1c182fd05f2 0x107404682eb06a2 0x6542d5894d0846 0x1643cd83c702a6) (w 0x5ee0cb84e482a7 0xbfc49789b308b5 0xd1420c808d05d6 0xc440f546df868e)) (q (w 0x116c08a825683d7 0x13944cb8725057a 0x95e1a383450832 0x1b7a3cdc3590981) (w 0x54e046815304ae 0x7860f381e10399 0x204a36fc4b906bd 0x20dc30048138432)))) (q (q (q (w 0x11741a887c890bf 0x1641e381530dbe 0xfbc3d2800a91cf 0x1e9627181ef139a) (w 0x24ae389880d0f3d 0xc36186830b0065 0x113c16382cb1255 0x1b4c2ad84ab0f4a)) (q (w 0x104c4a6819705fe 0x23422e82eb06be 0x1641e381530dbe 0xabc4d046d391ce) (w 0x10641038009000e 0x1644a6808d0da6 0x1e961498242855f 0xb74157881302b2))) (q (q (w 0x253421180090976 0x2340a986d300b2 0x16422e83510f92 0x16604686d304ae) (w 0x236387850b0e19 0x114c4e5802f1069 0x95e100854a82a7 0x220c4a2852112d5)) (q (w 0xf1c22942af80b2 0x1f2a285c06f06be 0x1b4e38c88750e4e 0x1e5605586590f29) (w 0x1a043c687d30e19 0x1592409c7110ac6 0xd4440948e79116 0x24ae08789a29027))))) (q (q (q (q (w 0x91a368c6e10da1 0x22ec00546e19346 0x11544918043127f 0x146402c896a92b7) (w 0x24ac22c496b9026 0x11e43c7498988a6 0x268649f80249333 0x6824d2c0b70182)) (q (w 0x66c27049a99352 0xe9424b49b38956 0x25ac4e584271312 0x26d640984c70702) (w 0x1bac25a817310dd 0x5ce4bd88f10dee 0x144a889a909c5 0xeec285845910ee))) (q (q (w 0x65425e80210046 0x26a64b58813136a 0x265403480631341 0xe7c0ca896b084e) (w 0x26a403d806f0702 0x269c00549a19026 0x1a403182e5004a 0x14f426d8995084e)) (q (w 0x1bc0ca83811342 0x204c4d4807b073e 0x232c4dd49a192d6 0x269e44984e30ad6) (w 0x1be24d4c1910065 0x156c4d68983010e 0xe9422789a909c2 0x253421188bb134e)))) (q (q (q (w 0x10c24d3c3c705ca 0x14ec19b83330522 0x6544098059134e 0xf1c172894d040e) (w 0x5cc23c897a8523 0x5040dd84e10942 0x2c10e89c3135a 0x26e20b9c9951176)) (q (w 0xcdc08281030f72 0xb9414881730a76 0x25340ca8207132a 0x25ac4d083c70846) (w 0x104c409805906a2 0x91a0b9c4c3020b 0xfa441a4195837a 0x25b449584268523))) (q (q (w 0xe04260415382a6 0x25ae22e89d69027 0x9024bdc1fd0665 0x204c0a949a182aa) (w 0x204e082835112d6 0x25ae2d0829108a5 0x1582409c4131025 0x42c08189b90152)) (q (w 0x269e27a870e8153 0x272c4ad84d70151 0xe041ae8383084e 0x114c0b981050982) (w 0x1b5a054c81308aa 0x1bc438789a98356 0x4dc19581cc935b 0x4de101813b029e))))))) (q (q (q (q (q (q (w 0x1a043c689a7096d 0xcbc0bf81410ac6 0x12c027816b022e 0x4dc32e800b13b2) (w 0x168429287110abe 0x2a025c59b0406 0x135c22d80330182 0x1684292804b0956)) (q (w 0x644270404b8d26 0x204436d41378a4a 0x12de34f832b8dea 0x12da4d3c1551375) (w 0x12de2b186810ee6 0x2a4236804b1299 0xde41c1805906a2 0x204c0b984c106fe))) (q (q (w 0xb4294404b820a 0xe9421389cb12b6 0x53c09f40a988a6 0x256e25b8710827f) (w 0x269c243c21b090d 0x1174211894d12b6 0x13041ae83810152 0x41440981730096)) (q (w 0xcc292893e8097 0x109c0318069004a 0x108c4d3894c927f 0x26cc005495b927e) (w 0x269e03080330a4a 0x1ba436d826b0465 0x8cc27a84f88467 0x5940e686d10596)))) (q (q (q (w 0x64409b81f102ee 0x1e44019852503f2 0x943dd80590f1a 0x109c0bbc055134e) (w 0x12c247835d12b6 0xe041bc837f0d26 0x41440981730982 0x13e629288928467)) (q (w 0x8cc374c45d096d 0x1a4c1ae848f12b6 0xe04025837906fe 0x41440981730982) (w 0x109c49f81768467 0x1a4c388835d091e 0xe04025837906fe 0x41440981730982))) (q (q (w 0x253409b803282ef 0x1c44119855b02ee 0x12c247837f0d26 0x204c08284c106f2) (w 0x5de01881a0826f 0x48c303423389c6 0x1bc443786e486f3 0x1d7c49fc7130c0f)) (q (w 0x91c374495b8cfe 0x26224d3c711084e 0x6840de89a70846 0x138c2ad84ab1196) (w 0x125c01883a509be 0xe04025813710da 0x269e08288130982 0x4ec131895b0ac5))))) (q (q (q (q (w 0x12ac45d84e11186 0x138209dc71108e2 0x940d080610f72 0x6e419b47b9805a) (w 0x230e2d584e1037a 0x156c2b188f312b5 0x4ec00587b91186 0x44c084810f0a52)) (q (w 0xd744d3802f005a 0x12c23881370e22 0x41402c81730982 0x7a4272404b9026) (w 0xa3c122410589be 0x12e209804a826f 0x167209dc0410015 0x5ce41a8291091a))) (q (q (w 0xccc19b829b1091 0x28e09180a28523 0xcda3dcc0eb1191 0x38427848138b22) (w 0xaa40e9818c89e3 0x1fd435a48c38556 0x23ce07e80b29193 0x115422c848d1069)) (q (w 0x13840f6825892b7 0x9661d2889083db 0x7320cdc19b03d9 0xe9444a41ed83f6) (w 0x22b40be833683f7 0x1fbe3f786f482fb 0x1c7a448c10b08ad 0x44c448471f88f2)))) (q (q (q (w 0x22562b189c09123 0x1b62024c0490015 0x1b6a4d3c6f3002e 0x1bca4dac6f5002e) (w 0x9023f7c8790fde 0x1b5a120c2e5051e 0x40406a4879923a 0x26e629280328203)) (q (w 0x104c213898902e6 0x157c099864c82e7 0x26ee10b82810dda 0x12344e0c5210065) (w 0x220c4e2c599091e 0x16624e4c5a31107 0x109c3fe85250ada 0x12344c488770066))) (q (q (w 0x841e38943091e 0x104c037835f0a16 0x123c0b98598939b 0x26120b9c59b091a) (w 0x17d434b865f1372 0x1b2c46286da930b 0x5cc22e86f1130a 0x166c2cc848f091a)) (q (w 0x20a42d282650526 0x27244e68381097e 0x5ce02c804b06a2 0x20d4365c02f1345) (w 0x2316209898912da 0x2a4005886d1175 0x1a4012806302e6 0xd741c08413084e)))))) (q (q (q (q (q (w 0xe042098427118a 0x108c3e3894c8153 0xa4c17286590152 0x26541ae804b097e) (w 0x2a60b9804b097e 0x19662098989084d 0x1ff23e3c1a109c5 0x21dc24b80050466)) (q (w 0x114c22c807b10da 0x11e40fb42338826 0xf1c11941f78e26 0x1bc1af80210046) (w 0x1f1a054c1730152 0x143fe80310a36 0x116403d8877092e 0x8401183c708a6))) (q (q (w 0x2a425c86df00de 0x12e025841302e6 0x14a2054c8910105 0xca119c4df020a) (w 0x1f843e94529933e 0x1f863b9899a8f8f 0x2c17189530049 0x864260835d1123)) (q (w 0x267e0c9800a930b 0x1eaa448c2191121 0xd74263898505b6 0x22441dd89431092) (w 0x238c213806900c6 0x1eae025841300b2 0x131c4a48137098d 0xb6c4c141378432)))) (q (q (q (w 0x23ac09b48918432 0x1eac1c0842100de 0x4cc43141378096 0x4dc025841311ca) (w 0x104c21380630016 0x23ac099800a8f57 0x15cc03782450abe 0x4dc3d583810842)) (q (w 0x4de209804b0432 0x2534171884d03e5 0x86409b83c70846 0xb2209bc04b00b2) (w 0xb744a947ab833e 0x2022472c025109b 0x89c2af4949811a 0xeec05e8024930b))) (q (q (w 0x2a4e4c45308aa 0x271c45889cd91d6 0x1c5a4e9c4130096 0x9943a189d58f8e) (w 0x940a781f902fe 0x2f441b835106ba 0x66416082cb02c2 0x30c4b5848d0066)) (q (w 0x13041c1822512b6 0x104c4e980590986 0x1644b5414f8096 0x169c12b47438826) (w 0x1d0c4a282578a42 0xdfe0a784c706fe 0x6640b081ff03e1 0x1bc4bb80330a42))))) (q (q (q (q (w 0x30c0a7837f097a 0x104c025805912b6 0x21344e4414f93a6 0x162a1bfc22503ff) (w 0x1d7c43a8743811a 0x213634b86910cbe 0x64c43ac35d0049 0x266c165895b8582)) (q (w 0x11c41128351109a 0xdfc4588459017a 0x12c4e9841300b2 0x7fa1bfc4c1029e) (w 0x274c112841300b2 0xb7443a41ff8096 0x256c4588459017a 0x274c1128059098e))) (q (q (w 0x7fc4588459017a 0x1c62426c04b0826 0x13bc38647198f8e 0x1dcc4adc58510eb) (w 0x40437f496b8d02 0x1f4c0ed84fd0b02 0x1d7c32b858b0962 0x1a0433f86890f1a)) (q (w 0x25ac080c8370ac6 0x1fc438886ff8ac6 0xd4442684bd0e96 0x7fc238837f029e) (w 0x7fe0b081f0829f 0x65c16e86210581 0x104c025805908c6 0x8943d5437f829e)))) (q (q (q (w 0x116415b84e48f57 0x114427b82c28fe3 0x212e112884a909b 0xb240cb82df0049) (w 0xeec3f8845109ee 0x114440f47f18fe2 0x1fc44e6881f8ab6 0x237c22887aa8fe3)) (q (w 0x12c1bf884d12d7 0x25ac4e6814f00b2 0x164025814f06fe 0x1641bf896b0fe2) (w 0x53e0a784130096 0x12c425884d1399 0x16442589cf00b2 0x13dc2af437f8096))) (q (q (w 0x12c4b58413103e 0x12c4b589cd00b2 0x12ac0cd47f180b2 0x30c0e383a50016) (w 0x114c22a84630e9a 0x12c1bf87f107ba 0x4f42af419b8826 0x273411282c1038f)) (q (w 0x8944a9437f9162 0x1641bf89c71392 0xdfe0cd84130096 0x12ec4c3869712b5) (w 0x53c1bf82cb06a2 0x1a8a09bc19b026e 0x1c64046858b0fc2 0xb2c2388351026e)))))))) (q (q (q (q (q (q (q (w 0x20f209bc37f0336 0x18044cd44638b46 0x118c43882cb06a2 0x4dc2468033106e) (w 0x66c458807b029e 0x4de025837f0826 0x1b7c438885f1335 0xb2c09b84530776)) (q (w 0x104c1a8819b06fe 0x4140194137829e 0x53e20c807b03f6 0x66e1f183ef0a95) (w 0x24ba0fdc359098d 0xd443a587110dfe 0x7ec25e837f88e2 0x4dc1a28347029e))) (q (q (w 0x7b60c781ec83f7 0xeee10185ab0521 0x1c5c38d82ef10e5 0x132402c83ba85df) (w 0x2f41ad802506b2 0x11640fd835b12ae 0xeee09b83450832 0xcc1f1c9b704ad)) (q (w 0xd141dd807b091a 0x4dc3cd81370832 0x1c6c27582ee8777 0x5e40f842ef8e2e) (w 0x239a0bcc1fd0662 0x25cc35280a30f12 0x173c4d340a38fde 0x5f20f8c895136a)))) (q (q (q (w 0x9ec124417d8b56 0x1efc17781f10146 0x13240ab83810706 0x11c4004835102fa) (w 0x21dc06e801f119a 0x1ec02c81fb000e 0xeec1a3814f1312 0x4dc1a2841908b2)) (q (w 0x1ec12b80328147 0x26dc09b8419068a 0x204a0bec0a3091a 0x13220f8c17903fa) (w 0x37446681f106b2 0x116443b801f034a 0x12340198009000e 0x5f420c834500f6))) (q (q (w 0xd1402c814f0146 0x28e1dd8137068e 0x114a06ec8cd0dc1 0x4dc1a284190146) (w 0x5f63dc89048147 0xca0d2c5a91209 0x109a0fdc48d08c6 0x2f40518007034a)) (q (w 0x4dc1a2841908b2 0x125c103819a834b 0xd6c01281a50ada 0x1ec0fd8459017a) (w 0x4dc0518419068a 0x11642788876834b 0x1bca0fdc6590ae6 0x16a40fd42498f8e))))) (q (q (q (q (w 0x10641a280a3034a 0x69602c8137000e 0x7b64ab81ed0049 0x6941a3814f10c9) (w 0x7c20fdc137068a 0x246c26289571092 0x16640f4835906b6 0x7ec24680330b4a)) (q (w 0x1ec0d280a300b2 0x4dc1a2841908b2 0x15b42b984f0834b 0x54e22c815310ee) (w 0x54a0f8c1550481 0x54e1a28419000e 0x54a0fdc8370bf1 0xd1c0a780a300b2))) (q (q (w 0x114c0d28137068a 0x28e09b8419068a 0x4de11281930591 0x4de09b84f70bdd) (w 0x164025844d129a 0x21ac19b41538146 0x6e40de810900b2 0x9640198737129a)) (q (w 0x28c2258347020a 0x16ac19b41a582a6 0x25340de81b9034a 0x123c084873700b2) (w 0xd1c08282590066 0xdfc0a980a30896 0x1d820d2c15306b2 0x4063a587110202)))) (q (q (q (w 0x69424683e31289 0x95e4ab82c4834b 0x69426042ef831e 0x125a0a9c15306b2) (w 0x21ac29e81bd1172 0x164392873704b2 0x25343a086df0896 0x28c0a983c70972)) (q (w 0x255c4518962834b 0xb2c12442598b52 0x56401b8207039a 0x69412c81a7104a) (w 0x12ec02c83511356 0x11b420e86df0012 0x28c0a983c7129a 0x5642d189c482b3))) (q (q (w 0x12a0acc15300b2 0x112c39284e3032e 0x23449b41a58146 0x21b40d287130e1a) (w 0x25340ac847108ba 0x15bc19841a58146 0xbbc01941a7866e 0x8a414588288493)) (q (w 0x96414b882884b3 0xd1c1ac855f098a 0x9240b980070012 0x1642268449078e) (w 0x10740a9848f091a 0x5640d280a3129a 0xb04062899e82a7 0x12c4ab86210586)))))) (q (q (q (q (q (w 0x28c4a683c700b2 0x21ac0de829082b3 0x1e7a0b9c2070e6e 0x19fc3af84790202) (w 0x5cc36987110ac6 0xd1c1ac845b098e 0x1641a88159068a 0x2534209815308ba)) (q (w 0x113c09b41018146 0x1e4c2f7413782f6 0x4dc0acc55b0956 0x58409f4137929a) (w 0x12c09b89d6827f 0xd4408084c106b2 0x406051845d00b2 0x65c0bd844f04ad))) (q (q (w 0xabc0804161929a 0x25340ac81608203 0x13041ac804b13ae 0x117402c83510202) (w 0x69a080c0a3078e 0x14f40de80330206 0x1c9439b81050a36 0x1d0436f894d00b2)) (q (w 0x54c22d80a3078e 0x40425c806f0826 0xccc14f884882b3 0x16a41038957066e) (w 0x26dc29588ae82c3 0x584063802f005a 0x104c02c845b02b2 0x12e4037894d08da)))) (q (q (q (w 0x28c1e386df000e 0x1cda0acc10102a6 0x7dc4a68137032e 0x28c0ac805906a2) (w 0xbc11987c8826f 0xd141a3845b018e 0xd4409b804b000e 0x564236841308ba)) (q (w 0x912025c1530146 0x20ac02540a382aa 0x12e0a980590202 0x106401980c308b5) (w 0x4063a2873c80b3 0x1e0c16381e70345 0x54e1d08032826f 0x10f20acc5ef1299))) (q (q (w 0x586212842b00ce 0x21520b9c2d50b0d 0xda400541a5932e 0x10ac4678424837b) (w 0xf720fbc413129a 0x92124c0c502b2 0x115422980bd0736 0x253421542598832)) (q (w 0x137c1f68232855f 0xbbe20c83a7069e 0x24e21b4c22711dd 0x25343e1437f891a) (w 0xeee10f89648703 0x2a1f1c08d0b19 0x157420c82c7033e 0x24f2224c8eb08b2))))) (q (q (q (q (w 0x13541d382c706d2 0xeea1b4c9570892 0x83c153444992ae 0x1a415742a7859e) (w 0x104c39042af8826 0x1fe03f800a889f 0x1c3a231c439089d 0x1a1c33986fd0fb2)) (q (w 0x1356031879c8993 0x114a27bc2790d6d 0x1dcc3e5845d126a 0x5343f6453d89e6) (w 0x1b1c4c086d68a97 0x64459456f906e 0x25fc23c864f003a 0x19fc3c687730c7a))) (q (q (w 0x13f427d85650d02 0x1b64364868f04ea 0x20dc26383710ade 0x1e343b988fe8033) (w 0x13ec2ae853c89f7 0xd061ea83408adf 0xd04266848b0a89 0x36c00e85c10c72)) (q (w 0x1f2c3ea81b3076a 0x1dcc27987ed0fa6 0x10fc2b186810f1a 0x144445582d88683) (w 0x16d430f858b0b1e 0xed406d873305b3 0x1f4c3e587d50296 0x8ac3c687730fda)))) (q (q (q (w 0x6436383410f76 0x52e0dd89188033 0x1c321a0c46711d9 0x65c01240198032) (w 0x13361db84b087ab 0xf52288c4a90c91 0xf5616182c1017a 0x22aa2a2c2e30432)) (q (w 0x26944c945cf8286 0x1f0c47a84d50f3a 0xd7423583cc8bf3 0xffe27f839f07fe) (w 0x161c0cb82cb0f4d 0x2a300c45d129a 0x156c11384df074e 0xffc4ab83d51096))) (q (q (w 0x162c2c7850905d6 0x223c44385f88c3f 0x9ec172845d115a 0x1bc43038149042e) (w 0x208c2c782eb0a8a 0x1e24284875f0cae 0x15943c7867f0d12 0x118c3b986b504f2)) (q (w 0x187a2a2c04b0f76 0x9d42b2867f0ebe 0x151401b86d70de2 0x131c00c83ff0d8e) (w 0x1a44c7454588f2 0x1a64a68413055e 0xdc37880bd06d1 0x140442c894d00d2))))))) (q (q (q (q (q (q (w 0x131c00c83ff0a8a 0xda64a684848033 0x92200cc0190e21 0x8942824249844e) (w 0x5540e643ff8956 0x8161708205032e 0x121625483a70c8d 0x902263c0910b81)) (q (w 0x90601181550432 0x173a102c5010409 0x104c21245058196 0xbe44ab83d48a8b) (w 0x12f437e43d5843e 0x182442c45cf8032 0x18022fcc04b00de 0xa42280c94d0a02))) (q (q (w 0xf3427182b70a86 0xa4627f839f1286 0x255c198809f0f39 0xa442a2843d0536) (w 0x17e420984bd0412 0x158c34087730a02 0x162c2c7850905d6 0x104c23c8019097a)) (q (w 0x23c21942918e66 0x5c41ed81750f2e 0x50c06583cf0e7a 0x18f432b86f10d66) (w 0x19fc34487730c66 0x76c2b186810d0e 0x173c23c858b0b1e 0x2452047c7330522)))) (q (q (q (w 0x23c38841718442 0x1f9c0d98584811f 0x103c2df429189fa 0x17040a3822d0b5a) (w 0x1f5401580db05b2 0x18f41ba82910f96 0x19fc3c687730ebe 0x13bc2b187e70d02)) (q (w 0x23c41b86fd0e1a 0x1c4400c84bd08f2 0x23e3fb89848033 0xb0a116c18f0581) (w 0x89416341e783ce 0xade21c88e28523 0x90a00cc0190e25 0x1cf216cc0e501ce))) (q (q (w 0x14bc2c281d1035e 0x11a43b986730a66 0x1a04343849908ce 0x11f423f85630d3e) (w 0x117415b41af89ea 0x126627a85830826 0x22b437888490f05 0xbac23382cb0a0a)) (q (w 0x163c35785830b0a 0x1d7c27a8499035e 0x1c3c340867f0ee6 0x130c14784c10e22) (w 0x6be38885630032 0x10bc219840d06cd 0x170439e862d01fe 0x193c048850f08ce))))) (q (q (q (q (w 0x162c2c786af0b06 0x18f427a86d708f2 0x1a0433f87730ebe 0xdc438781af0ac6) (w 0x6600c87110982 0xda207fc85b1299 0x6438941af8c8e 0x126621c84248033)) (q (w 0x14060f2813502d5 0x1442287c9890f39 0x123c2ce44198832 0x1a401245118612) (w 0xabe00f82ae80d3 0x53e25483a7029d 0x150e18883ff0015 0x5622a2c29b0671))) (q (q (w 0x1d9c2684159889a 0x17040c48635099e 0xb2c06d81b30582 0x1f5427787ed076a) (w 0xf322dfc7cb0fa6 0x1fac29e45cf88a2 0x169c41d453d8826 0x174c34e85868bf3)) (q (w 0x18061bf80328ba7 0x1802304c5210b31 0x642d38309060e 0x180600c85a71106) (w 0x16fa0d7c3a5035d 0x16fe3c6877309e6 0x187e16d889112c1 0x18d63e189a30f39)))) (q (q (q (w 0x1f0c3ce810d1345 0xc4c124800a8c73 0x1a84469879c8493 0x56c1c2817e8c93) (w 0x104c02584e30852 0xe141c184288cb3 0x90c32c81c902fe 0xc14190831d02d6)) (q (w 0x31c00282030b42 0x11b44a6881d1346 0x130c209873108b6 0x148c018802f0982) (w 0xcaa1c2c3a50032 0x18041c2432b8bea 0x4f409981cc870b 0x253422d8153095a))) (q (q (w 0xc9418e86390636 0x24b20e6c7f70826 0x7342d0831b87d2 0x104c018802f0fee) (w 0xc9622e8582839b 0x1a043b9863910e2 0x20742af46398ac6 0xfa4229845b08da)) (q (w 0x104c0e686390b42 0x140c025802f0032 0xca0e6c601070a 0x18e618383858612) (w 0xcc232cc9cb0c69 0xadc03488490406 0xb2c36b839f051e 0x161448e87c308a6)))))) (q (q (q (q (w 0x1a0434f877308ba 0x1c3c37884f50ac6 0x13040e684130c72 0x1a600c86010986) (w 0x1f12101c10d0b41 0x18e42d0469d88ba 0x168231cc1cd0032 0x21c434e46d38612)) (q (w 0x149c01686590dbf 0x180403481cd0c72 0x736147894080d3 0xfa4438869d08a5) (w 0x7bc1c284130a46 0x1804034859b0b2e 0xc142d040698032 0x18e61d2864683df))) (q (q (w 0x149e017802d0a4d 0x116a1dac3b50999 0xbc00383a1018e 0x133601083aa818f) (w 0x1c42323c3e90755 0x18bc22d406980d2 0x99c36e462f88a6 0x165c29083848d3b)) (q (w 0x168c370c59b06fe 0x62c2d846f380d2 0x199c21784d1081e 0x18dc34c806d072e) (w 0xbac1bb850504ba 0xd4c0ba83cf0f3e 0x18c431f86530d46 0x85c35a84fb001a)))) (q (q (q (w 0x5d62778293114a 0x1fb41ba81430289 0x197c3b9840d081e 0x85435286a30aae) (w 0xdc0ba86e50c0e 0x1c4c38686fd08f2 0x12e421f86f10d8e 0x1bcc03488370976)) (q (w 0x4ea0a2c0690b52 0x26ec2af88e10952 0x5d61408495042e 0x19c14c843b0f29) (w 0x9b4308833e8317 0xbb410a86b50d4a 0x5d4372818b0c0e 0x1c4c2098479006e))) (q (q (w 0x5143a786f10d8e 0x1a425c84bb002a 0xa062d28604828b 0xb418181690b75) (w 0x2124198433f842e 0x8e411d845b038a 0x21a418f83a705de 0x253424a800b0952)) (w 0x104c2148063084a 0x1a4262843708c6 0x2ef828a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218257487577106),(11,92367500042293),(12,139654621634779),(13,14056689230934203318292),(14,224855228514332),(21,188022797180995),(27,139650057699387),(30,67103500542408131668770968),(36,106663500800151),(37,129758010237125),(38,15167840403),(44,67103463590368790980288686),(52,1117020815592480954),(55,13624737989),(56,93696436745360302324047897),(60,1540282755110592543),(61,990912328639266975),(63,873798943896707223),(70,131957099847791),(71,128656954843283),(72,25501802541),(75,871543943279651033566761287705),(77,990907379897016471),(81,6789217068525815144596),(84,8117553791811473039506),(99,67103463608385938268831900),(101,25501851693),(102,508966137829752905),(105,208913316667445),(106,871538200808198363188136607774),(107,1585329197550215197),(110,56221729135165843711418514),(124,210015244001311),(125,208914793013293),(127,8744752106864849100948),(128,1022576858870105198494740627484),(130,1062978719843958959),(141,208914793062445),(155,579412764798977389192006615194),(157,106663500767381),(159,68310876637341842926805155),(161,25501851677),(162,1085495618200887482),(164,945901050953973756521949388828),(165,11476992165),(167,1062978719441445059),(169,986399931912011934),(172,8228243272801384358066),(173,12080996517),(174,10921224623562902765576),(176,9150575967940103405749),(183,693263348769253145902856716308),(184,855785096552456355),(185,208913383727149),(186,9187537010080792092840),(187,932347388991201442),(188,589329885639443083959662354592),(189,8707921672961711890605),(190,77380439906766959466946706),(197,9187298303356615991432),(202,6678523090535762395284),(205,9445818463006825767088),(210,71335294344894647226482863),(211,9187527991886756577440),(212,1342130966160039973),(213,208914793062453),(215,71939757254720655659229371),(216,11437553315291949621270),(222,559615094194180651796669939858),(225,25502294093),(227,115460667695267),(230,918833841732657300),(234,213330758082619),(235,11437233557518980341782),(236,115463853326510728799469615),(240,8707723493685574607012),(243,6936818042713390014618),(245,9408843900718117511326),(246,8707782039930974535836),(247,140203706269879),(248,918833841732690089),(249,918837140468826260),(251,66196105097823073110032530),(253,231462902005828),(255,71938096822548198619160739),(257,1148548761762652315),(258,8892389092256921264297),(273,824258248618221716),(278,7010609527555859275949),(281,76775645045663053022609610),(288,102816485318825),(292,77077212341196320501153951),(295,114852638836342879890554910),(298,11437553315291882373142),(299,918838790138970266),(300,8191345281054673428652),(311,819754099503210553),(320,140204444467383),(328,846779545692692634),(330,815249400431673497),(339,1414164371814653994),(343,120409678061725),(347,990907380232790169),(358,1873559574775955536),(360,1697926886091087931),(361,6936804533563976655011),(364,828761849185181853),(369,112162871140533),(370,13691756725),(375,5152313941574108749728763899977896),(377,8121057340),(379,22971915137180509363617822),(390,113262516986039),(395,14020606488584768946235),(397,591802442242020157339446001810),(401,2080863),(402,25503178860),(405,1711499812279844956),(415,9187302806956243435679),(416,3113037),(433,9187325324955051434147),(436,1058467972921122988),(439,15235399879),(443,1765480878152605755),(444,65289410679062857379946644),(447,1153061708514418895),(448,122060488933530),(450,140201558532270),(452,7969898771128894758983),(471,1603343596931948585),(474,195719647174733),(476,16107839691),(477,103366643867802),(479,8744747603266966757530),(482,130306155331784),(484,130307363242181),(488,1657386792527847503),(489,486422848576331802),(490,1058466322647048375),(492,188021991923734),(494,999920078253678739),(496,8560262141533687939208),(497,1720507014755377214),(506,130306960498860),(507,140754199969945),(509,990907379897049243),(511,1071985916682657955),(520,1058466322579816604),(524,1058466322244468931),(534,3080440),(536,121506840690840),(548,112162736890010),(551,986407078804758681),(559,1585318751988457545),(561,986398832467550361),(562,828761849184362533),(571,209465488818238),(578,1071985918628880557),(579,13020602547),(584,17047478490),(586,129206710608035),(588,990907380232913049),(594,579423343010606505986220114079),(603,1080966177230889052),(611,1747605567729737756),(612,1697989014336684140),(614,1053955576127045789),(618,990912327699570835),(630,572007184616349749),(632,1153025970560802971),(633,3416427),(635,8633760840166997958697),(636,9408902456310104449197),(637,1878102211831414891),(640,12215214247),(641,16108069098),(642,14020097496057989554235),(645,8191340772507579359426),(647,8117553796212875362490),(648,1153061708313092255),(659,131957436268703),(660,559611164336586053228418064542),(664,74962256307203669542961260),(670,15385737619181005398123),(671,102816619372694),(673,77077802709064273244840082),(674,9445588746436856774809),(677,195720250826793),(681,11363640238757300838436),(683,231453774987314),(688,98966449619093),(692,544757093122765734425450160178),(693,71939757146614470708412578),(695,126038708035583304115535979),(699,1153058409979240617),(703,1121528813937426585),(719,140203907596463),(726,213859441066002),(727,66527702040644),(729,26374594578),(730,220457182003228),(731,131957099798620),(732,62128984391716),(734,3547433),(735,126037527299844095127339098),(736,213310356422684),(737,3449141),(738,217708402933788),(739,3137883),(740,222656205258780),(741,3547417),(742,213860246470686),(743,584375104274696800442441564315),(744,217708537167902),(745,21140045884),(746,4132570630348928827422),(747,15532644931812305838116),(748,3252501),(750,3023205),(751,3449113),(752,3514649),(753,3383643),(754,3186971),(755,3219739),(758,129206710583459),(759,855786745484386458),(760,129206710624419),(761,1121500773102297238),(762,25502294108),(763,124259512279187),(764,17114734767),(767,2804125800877313556508),(768,136355616989403),(769,13826056389),(770,140754602934455),(771,1720477324451766366),(772,1153061708514181295),(773,846777897163571353),(774,3383607),(775,29621708125840470060711961),(776,3449143),(777,12655038424156780027926),(778,3547447),(779,120960977592474),(780,3416379),(781,486442642000461874),(782,3416411),(783,77379480558979887326953628),(784,13020651699),(785,2877975834164675854366),(786,1121515067961442473),(787,229254751731762),(788,140204444467387),(790,3187015),(791,8191340772507713486999),(793,3481929),(794,8191345281054740529310),(796,8781708649257691111597),(797,111230584365541836534415440),(798,3383639),(800,231453506551830),(801,188574767890526),(803,1076488967493869762),(804,74961518369903221572927645),(806,6789217068525479542932),(807,25501802525),(808,28186607676),(811,3514721),(812,8597182658426904723614),(814,4766915968432022352649513250046108),(815,3449189),(816,111613651992722),(818,66527701729336),(820,3187055),(821,8781708649257959661787),(823,572019282465882185),(825,3481969),(826,1396149973036736537),(827,3137847),(828,3984762463089160765460),(829,1080994768224821443),(830,26106159122),(833,140204444418229),(834,508939197244416041),(837,1004406083547381919),(838,15772442770),(839,544994935116832809),(841,9408897943914786971846),(842,15168086163),(846,9150395774467387613225),(847,8121098332),(848,118761350267037),(853,100617059377302),(855,210015244656719),(857,210015244214303),(863,1693453527530406009),(865,13873095594086592053374),(869,113811936993429),(872,102266796671027),(873,140203706269855),(879,131957100617849),(880,1153061708514443483),(884,1080985419087511673),(886,828762948898160788),(887,981903480117100740),(892,63475763668198435427893396),(893,14094319715),(901,17047437407),(911,139654620708959),(913,65288746528717261354745992),(914,1071986469458452675),(915,3121509),(916,15905792092),(917,215509513912350),(918,2877989338365145890834),(919,104466155479194),(920,9408897944465281007823),(922,2804202360970796040210),(923,1062978719374139562),(924,208914793455707),(925,216059135492124),(926,2878034374362090684444),(927,8781708649255677542556),(928,124808261599429),(929,1720507014755377246),(930,227057674633295),(931,544759813722670512407171031194),(932,572008834420686870),(935,1148554810352296158),(936,1071985917487964323),(937,8670987649669941141674),(938,2804179850670448672796),(939,140754200232119),(940,140204444598462),(941,140754200363191),(942,25502113852),(943,3383679),(945,572023680512016440),(946,1121523865061073065),(948,104465887043734),(949,210015244476478),(950,140200283381914),(951,140204444549304),(952,140754200363189),(953,3416445),(954,25300918332),(955,140754200436905),(956,990910679371849923),(957,8670969634171383308442),(958,102816686727318),(959,124259512377522),(960,9482482240632663720090),(962,27985281115),(963,1121515067961417897),(964,3449209),(965,1153058409979510985),(966,3416421),(968,3416373),(969,986394983572717723),(972,544997683627786313),(974,120960977502356),(975,25636626494),(976,855784546662473897),(977,140200014946454),(978,1121499673456427156),(980,11584834533905645584410),(981,1058450378587398298),(982,102816686710948),(983,1540281105843150873),(984,3449175),(985,27717001278),(986,1540300897052647497),(987,210015244214327),(988,1153025970023932053),(990,3121273),(992,855784546461098150),(993,122060556427418),(994,8121057372),(997,25502244956),(998,140203907727543),(999,67103500542399335240056991),(1000,62128984391748),(1002,25502244924),(1003,213860581916690),(1004,1657386792662171721),(1005,1121499673590669476),(1006,25636626542),(1007,210015244656747),(1009,1053957774546190498),(1010,9408897926320587399322),(1011,66527702040612),(1012,1153058409979224233),(1014,23891632164),(1017,1585329197416144969),(1018,1540282755110592537),(1019,15705333907),(1020,1585329197550370889),(1021,72241988714110318246510746),(1022,15704744083),(1023,103366241058963),(1024,140754603065407),(1025,855787295844262058),(1026,3121505),(1027,66527701991480),(1028,209465488818270),(1029,572017633064108124),(1030,25703448636),(1031,66528037535800),(1032,208913383776309),(1034,2877899259225504448536),(1035,77380439983342997478965408),(1036,1121528264248590521),(1037,1657456062096048208),(1039,71032767728592055201939643),(1040,140203907727582),(1041,28186492957),(1042,136905372663989),(1043,8707921672959430025378),(1044,140204444418232),(1046,124258908332215),(1047,11363464597822077575204),(1048,140203706269883),(1049,8670825501388973662362),(1050,128656686538949),(1051,1917027),(1052,140754603040943),(1055,100617260621977),(1056,9408686257138100986026),(1057,210015244181535),(1058,1148548761762881719),(1059,508967238280806460),(1060,10805797016),(1061,1058450378654703779),(1063,25703579708),(1064,25502253147),(1065,855787295844130979),(1067,8670825501939333480621),(1068,132507057873052),(1069,1067454278904684692),(1070,9445818463007429746864),(1072,71032583247640517277892755),(1073,136901748498596),(1075,122605748281490),(1076,15772180658),(1079,1720444882952609847),(1080,16108044397),(1082,1917037),(1084,208919289757755),(1085,14966907074),(1086,131956362322120),(1087,122607761555607),(1088,8338932739496235008195),(1090,72846562340430663319314588),(1091,122606352302232),(1092,139652607492189),(1093,819747501359702073),(1094,1540282754305286169),(1095,101167217918109),(1096,12550840473),(1097,8781713157803979694253),(1099,22951976982),(1100,1153061708312830135),(1101,188025011920918),(1102,572011034853228594),(1103,38387010757986372278476850),(1104,7010591510958058045590),(1105,17181909145),(1106,140754199961753),(1107,188022796754963),(1108,1022421581367271574),(1112,128657827389637),(1114,98964569808937),(1115,10403119255),(1117,1071986469458256035),(1118,871538200808211864640096010264),(1119,1720568580225597519),(1120,846777347407757476),(1121,6369414459848786694579663816376346),(1122,8634067138823836876949),(1123,136905372663977),(1124,1540314641753325623),(1125,102266259726501),(1126,851282594758877330),(1127,8006792250481563574418),(1128,210015244632155),(1130,633900563863835908341704654994),(1131,995399983804268701),(1132,65591236323615140064993429),(1133,122609707712663),(1134,140754602934431),(1135,1062978718233223331),(1136,6789226075724734283926),(1137,990910679371653273),(1138,7527127368818981363868),(1140,4685914397517648683061),(1144,66527030706212),(1145,10404369016175146000402),(1146,1058467972988494019),(1147,7708172375834577498900464073924690),(1148,23019225180),(1149,14094852773211955413023),(1150,837759151493054619),(1152,1121500773102297254),(1153,878300893853974677),(1155,90717830348898),(1156,188572821504050),(1157,1148518522240180390),(1158,11437233557519181594646),(1159,140754603065531),(1160,140203907702971),(1161,905323042246492313),(1163,990907380232560787),(1165,17114800281),(1166,208914457518133),(1167,1148520721666203814),(1168,193522570059856),(1169,112161730027669),(1170,1153061708111790287),(1171,1076482920313839767),(1172,7010591510958326538409),(1173,122608030015637),(1174,67103463608383188885553298),(1176,1053963822665654466),(1177,8376949636931952454022231090675742),(1181,107212988154007),(1182,106665178718354),(1183,1720514708115996766),(1185,986403780874027162),(1186,140202699612334),(1187,8744603467186022228116),(1188,1716003415128006750),(1189,950360688593019028),(1190,14832853164),(1191,4021732515179359797276),(1192,132507192090782),(1194,1148521271623303338),(1195,13691756731),(1196,25502916699),(1198,13825990839),(1199,16040845503),(1203,7969939303528494465170),(1204,7010587004609718722710),(1206,1053963273782206618),(1207,66528037584932),(1208,112712626946228),(1210,842270998262964375),(1212,1414164371814653978),(1213,9445588753034933297321),(1214,990912328102305951),(1217,103366241173657),(1220,8117553796212875280533),(1221,1058461374173585554),(1222,1080992561550344260),(1224,873799494927712418),(1226,139650460450984),(1228,69827109437496),(1229,208923317321788),(1230,140201558532283),(1232,6936804533563976687785),(1236,208919289798715),(1238,208923316928692),(1239,14698569890),(1240,9408830389920309264546),(1241,8781713157804248031390),(1244,1148549312391266462),(1246,136905372663991),(1247,67103500542403732950990997),(1248,1148550412171329694),(1249,112162334081171),(1251,67103500542408131735937186),(1254,8117553791814291906722),(1256,8670969634721742938274),(1258,1117021358501953596),(1261,824258248886730900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461110,get4 s2461110 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461110 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c0e487ff1315 0x12c1ae83590a0e 0x514262841305de 0x1064063836c85df) (w 0x18c051894c863f 0xc7c4c584d5043a 0x12fc14b8413055e 0x108c42d40a380d2)) (q (w 0x12c229835b0a0e 0x28c18fc06f0a16 0xa5c25f8413028a 0x104c18f435380d2) (w 0xdd61e58506863f 0x974212856d11a9 0x2dc060810b00de 0x1f0c32c807b0606))) (q (q (w 0x12c21243978826 0xb3c2e987a8879f 0xa0413386e48833 0x12e636b86c70d0a) (w 0xa4c2b786a30fbd 0x1a4177870d011a 0xbbe0a2870f0e26 0x2341fc856f0599)) (q (w 0xa5c1a986fd0e1a 0x1c4c03482ef097e 0xb360a2870f09ea 0x1fe4145845d072d) (w 0x1d7c32b84790c0e 0x12fc348869b0dfa 0xb3436b8017123a 0x1c3c378806909ea)))) (q (q (q (w 0x1a0a00bc1450e26 0xbbe26282cd886e 0x12fc14b831f0145 0x51400b806905de) (w 0x165c338881a8147 0x1c3427a85a50a7a 0x12fc37e83f90146 0x1c3c034801705de)) (q (w 0xfe431d40a3828a 0x19cc25c84bf0dfa 0x28c36b891d0d32 0x51438786f109ea) (w 0x116a00bc01700d2 0x1a6003841b0c8e 0x1392051c0e9022d 0x1f5a082c1051196))) (q (q (w 0x21742004145881e 0x232437242978a9e 0xc7e41b862685df 0xfd21a9c0391185) (w 0x12ac44243978396 0x1006209894287eb 0xd8a25cc417122d 0x4540f543638436)) (q (w 0x14f6292854283d7 0x14a22a1c20f0cf1 0x4543e74529844a 0x15b621188c48a9f) (w 0x22d20dec9af0379 0xb4252456f8456 0x4de10c8136894b 0x12922d8c55d0cb9))))) (q (q (q (q (w 0x144c12744a5822a 0xc1c2d18608849f 0x16ee2bb80368a27 0xf162a683c50a8d) (w 0x1a922a3c4f50e39 0x77c0b545d383f6 0x1b820efc1870306 0x85444f46078b4e)) (q (w 0x18c6254877e8c13 0x162c175850907fd 0xe9c27346378b1e 0x67429e84a90c77) (w 0xe9c02c453d8a4a 0x166016848f0492 0x1f9232cc0c30f56 0x14f629e8227018a))) (q (q (w 0x96a32cc3130cb1 0x17bc0d1465d843e 0x9405e81368ccf 0x123c124413785c6) (w 0x141c1ba83be8493 0xefe32c803286eb 0x17602e807d00a5 0xf7403ec2590015)) (q (w 0xe944d784588cf3 0x1b8623c87428d0b 0x161a379c5a90eed 0x39c092401b8036) (w 0x24a237fc3390666 0x115238cc21f0616 0x100a390c45b1262 0xe361c7838d0782)))) (q (q (q (w 0xb1a1c7c2250bd9 0x5940c241e783ce 0x1cce4a485828bdb 0x1d2e010801f0a0d) (w 0xc0610083010dfd 0x61a37fc2ff0b35 0xa744bd474d8026 0x6640c7807c8ec3)) (q (w 0x213c2c7407d87ba 0x1dde1cd83cc8ecf 0xb223bfc28b0e31 0x20342c546678cce) (w 0x2c11386668f07 0x16a43ad4227805a 0x114c07180c68eb7 0x123c46e40c788b6))) (q (q (w 0xa1c45040e38b4a 0x144c019478f860a 0x38c2d2837f0a27 0x10dc341896686ff) (w 0x14ba3cac91b06b2 0x1b5c1fc83af0bba 0x21c436386fd0e1a 0x13143b883af8e1e)) (q (w 0x166428487950bbb 0x169401983070016 0x1e56209837f01c6 0x166c19c80e7110d) (w 0x1694183876103fa 0x1e540198761853a 0xca3cac0e31236 0x38c2d287951072)))))) (q (q (q (q (q (w 0xe84314892c8f2b 0x104c3ca848d0016 0x12343bd43a181c6 0x1e5641c80330ef7) (w 0x10ac2148431102d 0x1e5c281804a8f2f 0x10dc1d747978826 0x78c1d7c7970aea)) (q (w 0xc1c2cc87610a12 0x1a541bf891b0066 0x157c0278795008a 0x104c2d280e30742) (w 0x165c23580688d2b 0x1e5434a848d0c2e 0x38c2d283a1009e 0x2492034c4130abe))) (q (q (w 0xe8641c8033091a 0x78c1d787b900d5 0xc1c2cc87610a12 0x86c002837f1236) (w 0x1a41d084130abe 0x165a1d0c5a501c6 0xcc246831b8636 0x1a400282250742)) (q (w 0x38c2d284130abe 0x1e5a1d0c68d00d3 0x177421b838d02fa 0x4428481e306de) (w 0xcc18387610b32 0xdfc071891b0b4a 0xc6a0bec3a100d2 0x104c0be848d0c52)))) (q (q (q (w 0x1fda0bec0e30b4a 0x38c2d280331072 0x1b5a034c17d00d2 0x2b436886f10832) (w 0x1dc44d8845b08ba 0x165c00b82eb07d2 0x123431486050b36 0x104c0be800500d2)) (q (w 0xd3426640698b4a 0x104c215898900d6 0x1bc1e484e680d7 0x1be2071c06f09c6) (w 0x19ac20f855b0952 0x211a0bec413089a 0x1e1a18dc3f909ea 0x12c2bd437f886e))) (q (q (w 0x3fc21d8299089e 0x104c47180670532 0x3143bd40ff8876 0x14f4124800b0066) (w 0x16601780588493 0x12a42468523035d 0x14f420982490066 0x12a43c9405980b2)) (q (w 0x148c1d281af08b6 0x2a0d7c413091a 0x10a4335805f0952 0xe32124c413084a) (w 0x6ec16342998c06 0x6ee10c81f305c2 0x12cc35f814d0db9 0x1c5a1c6c65f0f12))))) (q (q (q (q (w 0xe3434b43a189de 0x1b341d084a30f96 0x18c0dd438d8e2e 0x5e618381788377) (w 0x1f1438180cd0e35 0x211a066c45d10e2 0x1bdc36e83f9059e 0x13242b187030e36)) (q (w 0x30439043a190e2 0x63c3248024875f 0xd3c228839b04ae 0x23c49e43c98826) (w 0x12341b683c90abe 0xf264a280690826 0x106643885af0e21 0x1a441b83c906a2))) (q (q (w 0x173c16143c983d6 0x15a40a082cb03da 0x1b5c106826b046a 0x1b942b186810f22) (w 0x19412e85030e22 0x15421e809b0142 0x104c0b0879d084a 0x156c03481eb10fa)) (q (w 0x2752050c3c9128a 0xb0416588710b5e 0xd441a384ad0332 0xf242ad89450142) (w 0x33403481eb106e 0x21e2050c06908e2 0x1bc40f5c6810ee6 0x58443887110ac6)))) (q (q (q (w 0x28605080690826 0x2841a888370831 0x11c403480cd00d2 0x33616786d68143) (w 0xcc0cc899d0581 0x8041e24199844a 0x180401985210b4e 0x123c246806903db)) (q (w 0x142426440a18142 0x167c43885631062 0x14241d042018142 0x1a40b082010b42) (w 0x104c2298031106a 0x80605083070b3e 0x894019839911c9 0x2f406181530016))) (q (q (w 0x158a112c2ff07ba 0x584378887103d6 0x1154100822500d2 0x1bc050841308a6) (w 0x7ae20980a108a6 0xbfc2ce851f1381 0x28422a80c30b4e 0x166a100c1eb0826)) (q (w 0x43431a42258b4e 0x104c0508455044a 0x284229820100de 0x8920f5c1eb0826) (w 0x2840f586df05fe 0x1bc43de83168403 0x8960f5820108ba 0x169c1038729052d))))))) (q (q (q (q (q (q (w 0x11ac4a6845d044a 0x7ac10080a1002e 0x14441ef892c844b 0xc5e2d3854d078a) (w 0xc241998265100d 0x270c18b851f0066 0x81c14b84e90392 0x104c2db859f0b4e)) (q (w 0x28400b894d08ba 0x7ac23582e50402 0x2860348711044a 0x15220f5c5270405) (w 0xd7c27183c103ba 0x1554154420180de 0x3cc297842f0b02 0x1cf428b80f701ea))) (q (q (w 0x5841a8837306ca 0x75424f86691352 0x195c41184670236 0x186433986330c7a) (w 0x19fc34487890ee6 0x158c37886810d0e 0xfe40e7853d08ba 0x1bf438780330f32)) (q (w 0x28426584130b12 0x1a4247848d08e2 0x3d647982aa81e7 0x123c24681ed01e5) (w 0x3ce034871100d2 0x3de29283070b41 0x16208dc0f30142 0xda417f82dd1096)))) (q (q (q (w 0x1a4a02cc0f30142 0x31c235836b080e 0x2842098731074a 0x1b4c01941cf81e6) (w 0x1640e780f30236 0x1bc4066831a8237 0x46c28486fd0e1e 0x104c01e405980b2)) (q (w 0xe943a881ae807b 0x142c0b040cd8a46 0x104c34f845d11ea 0x28407980590e1e) (w 0x30422d405980d2 0x16428c88208237 0x65202cc0a101e6 0x138c2b580631196))) (q (q (w 0xc41d280c70016 0xefa050c8bb0826 0x3ce29e80c7819a 0xf4a0cac0f70065) (w 0x16438841af89ea 0x233c3ce405980d2 0x7da0e7c413084a 0x8c0108413011e)) (q (w 0x1c320f6c05906ba 0xe4c0c484f309a2 0x158c22c82570d02 0xc4420981cf017a) (w 0x2c1ac883710e2 0x123424789570332 0x104c0f6808f00b2 0x14cc03a816e811f))))) (q (q (q (q (w 0x1adc37386c912de 0x99414785bf0e2a 0xf340ee83f30662 0x1e8c16d84510582) (w 0x1a2433985e10e5e 0x20dc2b186810d0e 0x13543ce886700aa 0x10fc010835d024a)) (q (w 0x21c42818311091e 0x104c02c82b70432 0xb040c7813682df 0x8640b782e30332) (w 0x123c2468311011e 0x23e247848d0066 0x4de010835d039d 0x5be26180110715))) (q (q (w 0x5bc2af86ab0451 0x219c1d583490012 0x1e7421c898900d6 0x23c0348413084a) (w 0x123402c81370806 0xd4441b898c80d7 0x1f8a035c06b026f 0x14209879d008a)) (q (w 0x1bec4c6418f800e 0x63c1a8896d009e 0x21ea027c41300d6 0x784198406b8692) (w 0x8ec11e823903f2 0xd341cd855f004a 0x86c0e3418f8826 0x63c0fe800b03fe)))) (q (q (q (w 0x1ac0b783070826 0xabc4c481250772 0xadc047848f0f3a 0x1a42098059009e) (w 0x1bec483418f8a06 0x2c466821b048e 0x63c1ac856d12da 0x104c02c804f091e)) (q (w 0x2632047c08f10e2 0x87426a86fb06a2 0xcc209804f011e 0x23e36f848f091a) (w 0x63e18a87a113b5 0x77634087731359 0x11ac12b41e18ac6 0x165402781e1089a))) (q (q (w 0xce2027c08f03d2 0xee4035816f051e 0x104c3ce861f1312 0x118c09281e30b2a) (w 0x23c2c8848f055e 0xc94027806900b2 0x21c42b186810ee6 0x3741718198811f)) (q (w 0x2c10d855f0266 0x1b7c22c40dd8ffa 0xd641ae88b101ba 0x1234209804f011e) (w 0x12340198059091e 0x1a4388404f891e 0x4dc0e7404f809e 0x115405e83dd00b2)))))) (q (q (q (q (q (w 0x23e36f8413009e 0x37618980c30bdd 0x23e034808f0e21 0xe6433c82db0331) (w 0x30c229879d1246 0x2102099c41308aa 0x191c418407d80fa 0xb8403e81530333)) (q (w 0x115406181330046 0x23c10c841308a6 0xc44116407d809e 0xf940f8816e8267) (w 0x6f4005834b1062 0x13c02c84630066 0x4cc06e846b00d2 0x86403e894d05c2))) (q (q (w 0x64c4aa40dd811e 0x6ea099c21905c2 0x11ac09980dd018a 0x1f6047807d129a) (w 0xd64209819908a5 0x7ca062c05906ba 0x21c40628423120e 0x13c02c807d06ba)) (q (w 0x104c04782190df6 0xf203ec0690e22 0x18d201ec4130932 0x13c209845503d6) (w 0x1c4409b86df00fa 0x14f4019404f80d2 0x1f6247848d009e 0x2c00f83751365)))) (q (q (q (w 0x10e43ce8561039e 0x25a2047c413084a 0x13d42a140c5862a 0x1bdc37586bb04d2) (w 0x3140f0871b0dba 0x5bc04780450082 0x10e4034848f091a 0xe9c02a8059084a)) (q (w 0x1e744c4806b0772 0x13c292807d0826 0x5944854041928a 0x12ac10d813e808b) (w 0x5bc019800b0322 0x1234027805900d2 0xee40358025091e 0x1e744c483a7073e))) (q (q (w 0x10415b82af09aa 0x1f402780590826 0x19ac25582488083 0x16421c89450a4a) (w 0x12ac335406b809e 0xe1a03ec52502fa 0x11443f807d02f2 0xe5c2ad836f02de)) (q (w 0x14940c884f90cd6 0x13c02c8431128a 0x100c225894d091e 0x1a4246804108d6) (w 0xf4020c04100d6 0x13544c5403d80b2 0x13c20988f5007a 0x3dc027403d8082))))) (q (q (q (q (w 0xbc1d2892c8083 0x1ae0ee842c808b 0x1c6c36e81af0ded 0x2b42d082eb096e) (w 0x104c04385b100a6 0x1f602780c700d2 0x1a043b985f50e1d 0x117403487110ac6)) (q (w 0xe5c4a3403d807a 0x31610e81cc811f 0x14f44a240c780c6 0x376034804f00d6) (w 0x4ce06e8195009d 0x13c099865900d5 0x334022406b80d2 0x13c06e806b0826))) (q (q (w 0x10606e8040808b 0xcc05283a50c5d 0x165c1848321064e 0x104c21c805f0b42) (w 0x1ae02780f300b2 0x29606086e908a9 0x11407987110826 0x33603480dd009e)) (q (w 0x1174236842300f9 0x13c03580cd10c2 0x10401e80dd008a 0x148c052803280d7) (w 0x3cc388841300d6 0x1a406e804f008a 0x46c01940698082 0x7bc2fb852309ae)))) (q (q (q (w 0x13c209804100d2 0x262a020c0dd008a 0xf41ac80410826 0x224a022c04f00b2) (w 0x1a64a6844b011e 0x1ae0e581c90ffd 0x114405d80251126 0x1a425c887f00a6)) (q (w 0x18c0198525031e 0x123c0228005043a 0xd740278413091a 0x14e0208059007a) (w 0x3da034c06b0a0d 0x2532035c04f00a6 0xcc43085230142 0xa64063801080fb))) (q (q (w 0x30422a805d083a 0x1a4035807d005e 0x11410e80f3002e 0xf41ae804100a6) (w 0xf602780590826 0x98a020c9450bf2 0x11618a81670442 0xf2027c1e50581)) (q (w 0xba201ec0410c0e 0x255c17281cb01ce 0x1e2020c3330672 0x1dc1ec405388f6) (w 0x75a02cc5cd0b5a 0x1704001805900ee 0x4bc0b540598b8a 0x1a640886d680bb)))))))) (q (q (q (q (q (q (q (w 0x6a035c0c30e41 0x4842a2401b84d2 0x1f6187859a80f3 0x23e2c88593022d) (w 0x12d2050c40b0f5d 0x2960a081050942 0x60a05dc0070111 0x17b2060c15102c6)) (q (w 0xf400c40c783fa 0x2241e380c48033 0x252c0908429056e 0x10e414d891300ce) (w 0x7341e382b68113 0xa6c033894b0852 0x22604482170872 0x316249803d092d))) (q (q (w 0xa6c0078067014d 0xd3a044c4390112 0x312066c55b0aba 0x16a43c540dd8226) (w 0x3ce4d0802481cf 0x161c1d880d1129d 0x25f42f940f78b06 0x175c32841058152)) (q (w 0x17602e81868237 0x190a073c43701cd 0x1272099c89b0902 0x214209bc8bf102a) (w 0x76c2c7413f89ea 0x253428741538b16 0x210c0a980d482cb 0x1740c2416788ea)))) (q (q (q (w 0x12ec21d85770026 0x255c17e833680bb 0x2de05b845882d7 0xa3c44782e501e5) (w 0x18c20b842a81e7 0x5e617e803282df 0x4920bec19f0521 0x74c311412585b2)) (q (w 0x1d0c1f184890916 0xb2c2c286910ebe 0x13ac150824b0582 0xbe40c484cb0e1e) (w 0x1840054187843e 0x63e23a880a80c3 0x10a20c8c30b1065 0xfa42724193878e))) (q (q (w 0x1b0a0cac55909c2 0x1a443c4875f0b1a 0xbac17285850d2e 0x1744ca41998596) (w 0x255c18c857d086e 0x13a4181819905ce 0x14e429b85350a12 0x1bc4274887880bb)) (q (w 0xa4c3b187108333 0xcec13284770332 0x14dc28482eb05fa 0x13fc02e81070a72) (w 0x216428e851b0066 0x17628c87130a32 0x312083c8050fe5 0x1664293819987de))))) (q (q (q (q (w 0x9b430987f4835f 0x118434f41bb80ea 0x7260168300837b 0x14aa0e5c5a5121d) (w 0x1c120e6c02f005a 0x140b441cf8816 0x74e12e825b10ce 0x13b20eec5231371)) (q (w 0xbc1d741e185da 0x259a0f1c41b000e 0x104c0f1845b0cc2 0x1d7c370871283c7) (w 0xf443885850d22 0xf438941eb8596 0x7b42e986e083db 0x115a0f7c35110e2))) (q (q (w 0x21f420282590d96 0x2c012839b0eee 0x7bc0b7842b055e 0x104c0ef8155129a) (w 0x26fa0b7c0130a06 0x2a4082887d0efa 0x18c005839b0eee 0x90c079894d0842)) (q (w 0x5bc3ed821702aa 0x140c3b2837f01fe 0x25a054c1eb06c6 0x75c446870f06ca) (w 0x83435a826900ea 0xd440fd40978dca 0xb5404b843b084a 0x1ec43b986571336)))) (q (q (q (w 0x1a8c354845d0c22 0x1b8437e87330d4a 0x21c4209871308f2 0x61c2674097807a) (w 0x23441b870d135a 0x1b84351877309e6 0x15ec21b8713012e 0x21c401e80a90dae)) (q (w 0x19bc3874097853a 0x21c4389808d0dfa 0x25c25f803d0153 0x25b41ae8922812f) (w 0x104c4a68425084e 0x55604b84c4820b 0x5be01380290a29 0x15ea0c3c461031d))) (q (q (w 0x77e14f818f8876 0x62a0f5c0670445 0x4e44704015802a 0x2120c5c55b04be) (w 0x16943ab404d809a 0x166c291838483df 0x7c62d288390b2e 0x20a0fbc00f0e45)) (q (w 0x140644083800a 0x2160038084800b 0x2a003c0070191 0x10c0054035806a) (w 0x32620b800a8087 0x2a023c0470015 0x17c005405180a2 0x2fe05f800a80bf)))))) (q (q (q (q (q (w 0x2a05cc0b90015 0x1054064400b80c6 0x32610f819080c7 0x89a0c8c9af138d) (w 0x55400c41f9817e 0x55620981648033 0x1d220b2c51d0401 0x18c2af41fb88f2)) (q (w 0x11fc07c849c83fb 0x7fe09f86f481f3 0x80618282830665 0x14cc1e881d10b99) (w 0x4fa101c3f90fb2 0x168c2bb42078ee6 0x87621d857e8437 0x2a111c43b1205))) (q (q (w 0x4440414225892a 0x12408580068107 0x44408580048223 0x89e24588fa8223) (w 0x1cba114c6770f6d 0x17c053422d8186 0x87425d8014814f 0x182a00ac5a9114a)) (q (w 0x1cc217421d84fe 0x26f2039c40b0906 0x16a445142398876 0x19742de815c8477) (w 0x152c13982f90cc6 0xa1c36b8995029a 0x225c00b870482bb 0x5a4097806d10c6)))) (q (q (q (w 0xbac48085f303a6 0x13ec31f86a30b1e 0x11e4006815d042e 0x57614386b50dfa) (w 0x1c4a124c2f90cb9 0x72437980e702ba 0x1d6c2d482870476 0xfbc06e415d8dca)) (q (w 0x1e3c14087cd04b3 0x7262d482870392 0x1bcc0e4815d0e19 0x1bcc363823b0dca) (w 0x1a94421824e82bb 0x1443f1424f8d2e 0x9fe07582c480a3 0xd4a0b9c46102e5))) (q (q (w 0x80a140c05b0002 0x7d406b85fd08f6 0x14cc0d681d10bfe 0x1a6c33986570a5e) (w 0x17fa0fac3f90d32 0x14bc29981ad03a2 0x7463b5871c835b 0xca101c0c30e8d)) (q (w 0x79c22a845907ce 0x153c40f41e78406 0x32422c86170066 0x20b42f889d10f26) (w 0x80e10f86310826 0x80e101846b07a9 0x197c2a582cd0dad 0xf4382813f0d2e))))) (q (q (q (q (w 0x23425f87130d8e 0xc143ac42838e1a 0xa0e141870e8523 0x1f442dc835503e9) (w 0x1bf43828461027e 0x131400c816d106e 0x5b6141870f10e2 0x41e2308107027d)) (q (w 0x183a0fac0751135 0xa0e2058269041a 0x1c1214cc2930edd 0x5b40c742a988c2) (w 0x28435a42ab853e 0x1a5c3d882ab056f 0xa4437886e500d2 0xaa438281cb0532))) (q (q (w 0x1c4c01e816d0a12 0x2c121408d811a 0xa36146818e82db 0xea2148c30d0581) (w 0xa6627084e507d2 0x109a086c10d0009 0x18842af42a980be 0xb3623a87048557)) (q (w 0x3ac05b83a70df1 0x161a05bc9af01de 0x31422942d59112 0x85c46042d980f6) (w 0x644458845885c3 0x21a40054191935e 0xd64481842885c7 0xb9e21b862485cb)))) (q (q (q (w 0x82421d84370e99 0xba646384bb053a 0xc060d480270165 0x6ae3b981ab0e1d) (w 0xc02181c2e90d81 0xbb430482a7007e 0xbc40c682a68603 0x17c401a80b3004e)) (q (w 0x115423883010606 0x17ec2f488c3015a 0x51c25785c90b6a 0x18641078141029a) (w 0x132c1db864f0eba 0x11740a784130122 0x247427482cf0b0e 0x68407140358ee6))) (q (q (w 0x100403d83ef11fa 0x142c010802305b2 0x10dc1af806f02ca 0x15421584270096) (w 0x104c0a78035046e 0x6ac3c8820f0542 0xb3c2c3845d09d2 0xd63b9891d10ea)) (q (w 0x9cc37185770d89 0x20bc11b828104d2 0x18643c882cf041e 0x53417486c482cb) (w 0x17ec2ed81650282 0xd42e485b50b52 0x193c3ae81ab0122 0x132c1678587076e))))))) (q (q (q (q (q (q (w 0xd63b9891d10ea 0x7b2069c0d30e0d 0xb3c16a414d806a 0xd60a680350ee6) (w 0x62427183e70a25 0x16641758115054e 0x5962d1874f0a32 0x13a40b284f501a5)) (q (w 0x247443a814d0c32 0xa9a01ac0350ee6 0x17ec14040d38352 0x2442da85c90bb6) (w 0x24741db8619041e 0x1dcc167858701b2 0x132c3c882cf046e 0x83c3b9891d10ea))) (q (q (w 0x15c33e84c682cb 0x24741db862702ca 0x8dc3b9858701b2 0x5963c8820f059e) (w 0xedc2ed80910b69 0x1dcc1678587123a 0x16c13b8710831b 0xd40b2803b031a)) (q (w 0x1dcc2c380d9105e 0x1e4410782cf046e 0x9c07e80d2806b 0x1f54461803f0166) (w 0x16d42f48619041e 0x161c1db85c90bf6 0x1dcc48e81b5059e 0x4a42208027806a)))) (q (q (q (w 0xd430c82a712f2 0xee3b982cf0b0e 0x3d201fc7730285 0xec01380010252) (w 0x16d425785e90c4e 0x24742c381b5076e 0x1dcc167820f0eba 0x601f80350c32)) (q (w 0x3ca013c28f0f59 0x47c0784035890e 0x10ac1a880a48077 0x2961ac8428807f) (w 0x201a069c4f10221 0x1dd42b140d990ea 0x4a61ac842481eb 0x59614a815100c5))) (q (q (w 0x2920c6c87510a1 0x260c243855d00ce 0x54c411813680cf 0x4de0878198814b) (w 0x20e12f808304b5 0x1aa432b87f90e1d 0x6a613686c68343 0x1c1435a80750265)) (q (w 0x110c43780f68357 0x192c34b86a5088a 0x6d620586d481ef 0x194c35180a10149) (w 0x189c2ab82f50c7e 0x29212fc40b113a 0xb5c02d40a58caa 0xc0958553046a))))) (q (q (q (q (w 0x9342e885c30bb2 0x8343cf8153014a 0x117c45e405b80ee 0x1dcc32b864f02e6) (w 0x14c02d86a30d52 0x102c01587b5112e 0x16e106846104be 0x1a942c3817302cd)) (q (w 0x18fc3d887730caa 0x10ec358846100b6 0x104c0f3405b886e 0x1b3434e86ea8257) (w 0xf4384416784de 0x255a0b9c71f08e6 0x68c03d868b0736 0x240168413129a))) (q (q (w 0x1eac05b802483cf 0x30c16185ef073e 0xb240e381f8816f 0xbc03581150186) (w 0x1ea035c4130c42 0x4540898159016e 0x1ae03586210826 0x1ac1c082fd0bdd)) (q (w 0x160a035c0c30c42 0x65c12b40b790ea 0xe9c03d8401129a 0xbf403580c30826) (w 0x21d44038710822b 0x16a417280a882b3 0x104c01e8159053e 0x3641c6415984ca)))) (q (q (q (w 0x4240ac8330838f 0x10f414d81c682b3 0x7342a441c784ca 0x16ac0e3837d06f6) (w 0x117420e8571069e 0x6e40b5833102b2 0x112c16e8257037e 0x11744a6846d08d6)) (q (w 0x199c2ad822d0826 0x42417e80c3005a 0x1ac0048115094a 0x23644814159807a) (w 0x255c12b801f0372 0xe6c215842503ce 0x4240ac807b0322 0x1ac00480c30826))) (q (q (w 0x1ee08a82fd045a 0x13404e80990851 0x87c2ad81170662 0x1ac004802d0cce) (w 0x104c22d883505ba 0xe040dc8115005e 0x1ec3e1846b04ae 0x127204cc2fd0186)) (q (w 0x1e2432b856702e6 0x27605b86970d36 0x10dc2b982970151 0x464132832f013a) (w 0x56621b80a88213 0x6020b5c03d0b52 0x27430081670a02 0x424199816b0b56)))))) (q (q (q (q (q (w 0x26408c812103c6 0x95c0df81b902b6 0xe0422e846b05ba 0x199c03d821f0f86) (w 0xf417e822d022a 0x1ac00480c3005a 0x1ae0a880268013 0x109a03dc55d02c9)) (q (w 0x85c10e40998016 0x2c19f893a813b 0x20e11080828213 0xb40624115825e) (w 0x33431041198062 0xbe406983ba82b7 0x72a069c2870efa 0x16943b686ff026e))) (q (q (w 0xd741fe8390826f 0x60c0e0818482cb 0x58c03f80a682cf 0x941f0835902ce) (w 0x29e007828902ca 0xca040c08103ed 0x3c14480a7018e 0x29e14d8378801f)) (q (w 0x29a063c559084d 0xc2403c40a780ca 0x59601e870480f3 0x59e23c84730e26) (w 0x4420b5c41302e9 0x7c4191417381c2 0x13c0b4417588e2 0x92417c82dd0272)))) (q (q (q (w 0x60e11481b0809f 0x249a0c2c8a70cf9 0x1f4124877d07de 0x6460e585a5050e) (w 0x2da0d8c5e70e55 0x2c20dcc08d1012 0x188a01cc039019e 0x110c22280fd07ae)) (q (w 0x178c2c7858b02a6 0x3240b440b18ebe 0x96c16f81110f56 0xa1c17c80d304ba) (w 0x33e0a986228193 0x195c33f875f01f1 0x8340eb40d38d12 0x1dcc30e88f681f3))) (q (q (w 0x253a0b4c5510942 0x160c2c381490766 0x1a5c35288230936 0x34c05241498caa) (w 0x67401940a58f12 0x18843c982c90c2e 0x188a0a7c009029e 0x1a2432b80d3117e)) (q (w 0x266031809881a7 0x109c1ae80610049 0xb02030c063084a 0x8bc2c241bf82e6) (w 0x48404041c18966 0x3e21c80a7001e 0x20603187790131 0x5e204cc6ed022a))))) (q (q (q (q (w 0x5cc16440a785f6 0x48610f8291022b 0x186031812900c1 0x43c002c0e10009) (w 0x162087c84b0f56 0x201c33284690366 0xa3c0ab405380a6 0xb6c10c82470486)) (q (w 0xbfc0d786fe80b3 0x1a043b983408253 0x5bc2c541738ace 0x84c001416f88fe) (w 0x1094111842a82f3 0x118423a81b8835f 0x1241dd41c78e26 0x1a442c382cb1096))) (q (q (w 0x6e420588690162 0x1c4c10f824b0542 0x1184143877d05f2 0x1263828713059a) (w 0x1bcc0ae85a90191 0x12610f824b0092 0xaa2058c6370e85 0x214a064c0630876)) (q (w 0x12208ac135022a 0x8ec45b40498322 0x5c412e8667012e 0x1dfc1458049043e) (w 0x1584095413585f2 0x11743ed842b0136 0x12c405b814106a2 0x196c34882cb0966)))) (q (q (q (w 0x128438987b30ece 0x21d410f84130abe 0x26e024803d02ce 0x24ec14682390031) (w 0xbac32e8139095a 0x157c004818b0136 0x4d4024821f0826 0x10dc02781048033)) (q (w 0x87c209855f0032 0x80c14381350092 0x156c31c40198092 0x255c0cb895f058e) (w 0xe94235894d08b6 0xe3c20980a70d0a 0x11c11240498826 0x21a416d87a502fa))) (q (q (w 0xa0c35a40478432 0xbac02f804f8dae 0x64c064409b8e0a 0x41603180870876) (w 0x1bbc055838306bd 0xa7c21d818f0246 0x1be40828025010e 0xb1c25081970136)) (q (w 0x18c02386210556 0x64372804905fa 0x142427481868137 0xe8c15c84e709ca) (w 0x12438288690952 0x2ae17f8713014e 0xc7418c83f7009d 0x2ac155809b0942))))))))) (q (q (q (q (q (q (q (q (w 0x1c1417580190dca 0x11e03180470092 0x61a027c05d0e95 0xb7c389873f0a12) (w 0x12ac38284e905fe 0x124023817d033e 0x1240ca80a68093 0x11e023838f033e)) (q (w 0x111c30e86a30c6d 0x2b43a883930e16 0x1c4c02387050812 0x13c1c782ff0826) (w 0x104c08680210532 0x21a415e838f0956 0x1b5a024c0470576 0xbfc3d2871311d2))) (q (q (w 0xac417580190dca 0x21a43c987050086 0xaec02481fd0942 0x10dc0714047808e) (w 0xffc03184270856 0x235c2374049808e 0x138a027c0470092 0x13c02ec3cb077a)) (q (w 0x17423740498092 0x9fa027c04711ae 0x109421d89030ac2 0x86431084e7068a) (w 0x11c1ff80630ab6 0xb22027c04f0092 0x12402788690086 0xb22024c04707fe)))) (q (q (q (w 0x1882027c8690f26 0x124027855b0c76 0x18c2024c04707fe 0xf9c30b89cd057e) (w 0x241b4894d0066 0x1242004c19d032e 0x13e1b583f10396 0x31c21584370782)) (q (w 0x2fc01984dd0012 0x65c05c8025033a 0x18c43480430092 0x17602383ff03fa) (w 0xf0c2148437009d 0x94019805d078e 0x65c05c8043017e 0x18c4348009033a))) (q (q (w 0x11c1ff81fd09ba 0x41437c404f8092 0x83400d405d80c6 0x89402f86d70d6a) (w 0x1b94017805d00aa 0xb2c03188690032 0xb0c077802508ba 0xffc0248197009e)) (q (w 0xcb42bc401b808e 0x124408b40558652 0x4ec20f81cb00aa 0x2402782c310d2) (w 0x6c019804707fe 0x10ba02ec049033a 0x17e106840b1212 0x17c0da864101ed))))) (q (q (q (q (w 0x1c1402386e50e5e 0x17e38981750032 0x1be403680dd0b42 0x2422e801b00ba) (w 0x128403188690092 0x11c02783ff03fa 0x176230805e8037 0x1b404381130b42)) (q (w 0x6c064804f0942 0x1c140fe801910d2 0x11c1ff80490012 0x17602e870480bf) (w 0x16e03a805b0d59 0x8940e5871300ba 0x18c372805f0df2 0x6c064804f0942))) (q (q (w 0x1c140fe801910d2 0x11c1ff80490012 0x45c019405d82ea 0x72c02a849107e2) (w 0x1d041e0813b06d6 0x174212842700c2 0x137402782c30036 0x65c031886903fa)) (q (w 0xffc0248009033a 0x15042ba401b808e 0x1c9401285a90f72 0x137a027c35b0cf6) (w 0x109437783cb077a 0x15d42a081a680ab 0x942d4842701d2 0xd6c33d8725009e)))) (q (q (q (w 0x1954490404f80aa 0xfcc20582ef0f62 0x3c408f803307e2 0x10741a28343004a) (w 0xafc382819d06b6 0x12440ba80190e26 0xacc027843b0396 0x2400d855b0c42)) (q (w 0xffc0318049032e 0x23e41774055808e 0x1c14274805d8816 0xacc027843b02ea) (w 0x1240cb80090c42 0x117400c801b0ab6 0xffc03180550856 0x28c019405f808e))) (q (q (w 0x137c1ce83a3004a 0x67402a842b00be 0x1340e58491057e 0x1884159804f0876) (w 0x18c02481970012 0x6c2ad804707fe 0x118402e40558032 0xcc1d184df09d2)) (q (w 0x15448180e5022e 0x1244027843b009a 0x18c00c81cb02ea 0x24382819d032e) (w 0x8642ad804707fe 0x6c15f82b30c42 0xd140bd401b8092 0xaaa024c55b0c42)))))) (q (q (q (q (q (w 0x8ca027c6210ff6 0xa7c2bc857b0a76 0x214017811303e2 0x12a400d80190176) (w 0x15e440c8574805f 0x1560ee8519011e 0x25442c581a10df9 0x1543898491022e)) (q (w 0x11740748175005e 0x1424350842706b2 0x13c25484e50012 0xbe1c780470036) (w 0x142402dc05b0265 0x1b9438587130876 0x2438288690432 0x12a4017838f09ca))) (q (q (w 0x64023801b009e 0x33420e803a80bb 0x1740ee852306da 0x1394159802f086e) (w 0x6c02788690952 0x235c215402f808e 0x13c017834509b6 0xdb2017c0470036)) (q (w 0x56c35083ed086e 0x11c00d804f10d2 0x1b940d587128077 0xd6421080550a12) (w 0x53c02684db0076 0x3b403280e5058a 0xe3c00c802f01d6 0x11c00d804f0952)))) (q (q (q (w 0x260048736805f 0x13943a983450849 0x1cd201dc4a9058a 0x1114253807701a2) (w 0x155c30e81b7086a 0x1a8c40587830f62 0x1b94205858b0d4a 0x246c1b085090e26)) (q (w 0xd6c0ad842508ba 0x65c26d8025075a 0x240c21d81750076 0x864105833d0032) (w 0x24382802f10d2 0xe3c023801b009e 0x56c1f6836c8077 0x6c20e846f073a))) (q (q (w 0x13621b800910d2 0x1261ad80490049 0x124214804d0855 0x21a41c7802f0076) (w 0xbe023801b009e 0x10ac21280eb0445 0xec1ad82568077 0xbc26982c5072e)) (q (w 0x11c02788690432 0x2544283402f8036 0x6c017801f016a 0x1262b883308077) (w 0xcda026c19913a1 0x11c21d88490092 0x126434802f056a 0x69c081804d000d))))) (q (q (q (q (w 0x124213890303be 0xd6c01d8025038a 0x8641c7801b008e 0x960178869056a) (w 0x10ac21280df0445 0x21a410c802f004a 0x11bc40581ec804b 0x235c1e5845d02ea)) (q (w 0x142402384e9004a 0xbc43482bf0036 0xee2e3858a804b 0x2410c846f035d) (w 0x13941a2839d071e 0x21a415f84a9004a 0x235c1fd4009805e 0x9427283450012))) (q (q (w 0x11c43484a9057e 0x16c3894009805e 0x1c1400c85090dca 0x6c05f81dd0e16) (w 0x10c15580c70f26 0xe3c00480c9005e 0x10dc1af802300b2 0xaac021842b018e)) (q (w 0x961c7802f0012 0xb2c389870b0f05 0x774160802508ba 0xaac3c980bf09b2) (w 0xe3c01780090c42 0x2600d8509008e 0x14241c9803b088d 0x18da012c71302ea)))) (q (q (q (w 0x237a017c4e9109e 0x7c4389802f004a 0x1c14204801b02ea 0x212c05682cb021e) (w 0x2403187ab0826 0x16c3724009808e 0x59c04687050032 0xf3c0ef401b8012)) (q (w 0x71a012c4130876 0x1694094402f8012 0x27c092403b8012 0xec00481588087) (w 0x12c1c4888c808f 0x140c35a852f0e0a 0x442628875005e 0x19cc3d886e51122))) (q (q (w 0x1d0c35280470d4e 0xec387808d0e26 0x15ec00c81670012 0x1c12008c293008e) (w 0x1b5c008802f012e 0x10a008c03b0012 0xbac19a82c50206 0x52c259865b0f66)) (q (w 0x5043d2883710ea 0xb6c14988250e26 0x2410c813710c6 0x4436b85a90de6) (w 0x20a417380a88023 0xbe004829d0de6 0xec38980970035 0x24017843b0de6))))))) (q (q (q (q (q (q (w 0x6e200dc0110456 0x2401d871302ce 0x94c0af8002805f 0x103435a80750b8a) (w 0x155c0128267081e 0x83441b85030d8e 0x184400d80190dca 0x1dcc00880fb0d4a)) (q (w 0x1c4c0b387430d46 0x118438280090076 0x193c017845d08ce 0x1d0c35187730022) (w 0xec004871302ce 0xe540d840038e1e 0x19d407c80fd0072 0x18542228443012a))) (q (q (w 0x18fc322861d0b96 0x1c140e784610142 0x93c3ee402580ea 0x57c396402f8d4a) (w 0x834486807101f2 0x15c1b2861104ce 0x1ec404a888d0056 0xf4389802f0bbe)) (q (w 0x1ad40068075004a 0x1c3407388a30dfa 0x2437282a104ce 0x16a40b380110032) (w 0xe00d86c70006 0x4244704009932a 0xb8a006c2170c9a 0x4fc3804011847a)))) (q (q (q (w 0x1dcc379829d05ce 0x2ca00cc8970c7e 0x4b41b382ad0052 0x50c2f2862d028a) (w 0x10bc207840d03aa 0x1ec43b9861904aa 0x7ec35286a30c22 0xf438982ed0b1e)) (q (w 0x1c0403a80190e0a 0x1bcc14e82e70d62 0xc378821502ce 0x1d40d481828033) (w 0x1bc4389801b8d6a 0x1ec415b40258006 0x1a0c230832b0d2e 0xc012803d0e0a))) (q (q (w 0x1bf421b80e70dca 0x1c1200cc6e50032 0x19c07f82cb0eba 0x246c00184bf132a) (w 0x1dcc37e81df0876 0x1c4c176858f0d46 0x1bc437280191236 0x61a00cc1670006)) (q (w 0x16cc30d402589ea 0x11141bb80af054a 0x1a4435185e30f3e 0x143427a813f0f0a) (w 0x1bc42058461004a 0x1f6a012c1670006 0x74c041812f063a 0x3fc00b800d0232))))) (q (q (q (q (w 0x1d5c01b82170af6 0xc37882e703de 0x1c3a00bc437050e 0x1c4c00b8705004a) (w 0x1bf4073843703de 0x194c3f940178032 0x1bc436b870f0002 0x1c1423080170006)) (q (w 0x642d485ba8033 0x962c480030de2 0x9437281e10dad 0x9638280030de2) (w 0xbbc31f877300d1 0x246c00186f10816 0x11840b380250e26 0x86c0e440298e0a))) (q (q (w 0x1c4c48d80290032 0x24c11b4019804a 0x47434b811b0b86 0x119c24f8505035a) (w 0x1abc2e684f50bd6 0x1c3c3fc80d707f2 0x15bc0a9858f0d66 0xb3c32986710d46)) (q (w 0xc378820f029a 0x1b5c01e8713002e 0x22012c01902ce 0x6401286f3007a) (w 0x94428c88008013 0x9b403a831f0c2a 0x1ad4363863f0c8a 0x1b9410a816705de)))) (q (q (q (w 0x542d487e90392 0x1bc400b83710012 0x66382840b0006 0x24cc3ed869112b1) (w 0x1ec40418073025e 0x5740a4800d0996 0x1b1c0dd84610dca 0x8ac00186f10d6a)) (q (w 0x542d487e90a5a 0x1c140b3801706e2 0x2414980190e26 0x572006c7050816) (w 0x16a43f486e502d6 0x1bc200cc00d0012 0x16a43f480030036 0xdc43898009002a))) (q (q (w 0x64006803d002e 0xc2088154801b 0x264200ac009055e 0xa4c0118485006a) (w 0x5dc16c40198012 0x253400a806f01c6 0x19bc28484950032 0x2400184f50152)) (q (w 0x5c1b887130e1e 0x5a001c00d007a 0x26006870f020e 0x2438284130005) (w 0xb0400282c88007 0x7c088400592ea 0x632004c6670346 0x1594006c6810ee6)))))) (q (q (q (q (q (w 0xf43828711002b 0x87c187825d04ca 0x1c9c2a540178006 0x1c5c36686dd0e72) (w 0x240df40198006 0x4543e040098cce 0x6e187821f007a 0x133c364868f0db1)) (q (w 0x20dc2b2868109e6 0x147c43885310032 0xc01e87050a12 0x211414288da8033) (w 0x8406f81f30032 0x4c408581110a52 0x4f42af801b0312 0x45448f8265000a))) (q (q (w 0xf418780170012 0x45448f8781043e 0xf418780170012 0x96403e4005843e) (w 0x1600b80051132 0x4840f481191089 0x1401e8031061e 0x14407080068013)) (q (w 0x1140f282c10592 0x14016800904c6 0x16187821f007a 0x5a43ae82a30c4d) (w 0x1a0430e84450ee6 0x118401e87050ac6 0x11cc28c803d0e0a 0x1c14205803d0e0a)))) (q (q (q (w 0x1c4448886f1007a 0xc26040078006 0x5e00187108013 0x10f200cc0030db9) (w 0xc0b0401b8006 0x7e22987048007 0x1812010c27d0181 0x104c38240238b4e)) (q (w 0xa61cf8704804b 0x1c12016c3a70e09 0xe6c382402f874a 0xd606187048063) (w 0x1c1201bc0bd0e09 0x1e4c382403988d6 0xf622a87048077 0x1a02021c4590e09))) (q (q (w 0x642b18165040e 0x1b6c003800c808b 0x642b18165008a 0x7c4958042801b) (w 0x11623a81488033 0x292023c2750d8d 0x19fc3af847508c2 0x1e343b981c08093)) (q (w 0x1b9413586d68097 0x12a401d82c6809b 0x13400b404f8ab6 0x1460148232809b) (w 0x15601684a909bd 0xdc02a83f50075 0x12ac254816c80ab 0xb4c00540578ab6))))) (q (q (q (q (w 0x12f4009405b890e 0x7a02ec17f0302 0x58c041402f805e 0x10a02fc06300f6) (w 0x89412340618052 0xd44a8406590d2 0xa4021805580aa 0x19e03780188087)) (q (w 0x5e2034c14711e1 0xd4019406f8422 0x10aa01ec02f007a 0x216402a40718032) (w 0xd5c0344037806e 0x742e0862b0b5a 0x1ada00ec40d081e 0x76c2ea405581ea))) (q (q (w 0x1dac46882270f6a 0x1a631e875f0816 0x1d63b5815301a5 0x1d1411381530ba9) (w 0x1d7c205848111a2 0x89c17b40778c7a 0x76c0a3814500a6 0x8d2029c9990f3e)) (q (w 0x1bc02984b3030a 0x17042e284790056 0x18343af87910f1a 0x36c048867f0c7a) (w 0x1a043b985850b06 0x6cc259402b8ace 0x1122029c4fd0b0a 0x92c069845d00c2)))) (q (q (q (w 0x402030c67f0ebe 0x1be31e875f044e 0x1fb40b7858101a9 0x195c3c6801d0056) (w 0x19fc3af81530d12 0x8c42a885c90cda 0xd042e08145028e 0x1e2441187730122)) (q (w 0x15542b386810f22 0xd04048815300de 0x1e243b9875f1046 0x11e42b386810cfe) (w 0x1ee389852d0dae 0x10e01c84ff0085 0xac03785510039 0x193c27a847902a6))) (q (q (w 0x1d7c38781730122 0x1594340867f0ee6 0x7603d87130dae 0x560b280070029) (w 0x203c387800701b1 0x7600e816508c2 0x9402180370891 0xde00e80168057)) (q (w 0x200a03dc67b1101 0x118403a407d85f2 0x1d633f875f08ea 0xaa007c4bd001d) (w 0x437886fd00d2 0x158c33f86810a5a 0x20dc025402b8996 0x158c340802b10ea)))))))) (q (q (q (q (q (q (w 0x3c35a402b8e26 0x11c13b804d0056 0x3e00b86d7006e 0x8c03c819b0189) (w 0x10402a82090b4e 0x82410082cb12e2 0x341328277008e 0xc142d38007000a)) (q (w 0x5c0078037009a 0x7c1f580c4801f 0x12a4016867b069e 0x18422e80350076) (w 0x2c40a980a50a12 0x1e7c23c87dd0e86 0x403a86f1004a 0x158c340867f0ebe))) (q (q (w 0x3c389824b0116 0x40ff401f8dae 0x3c2b186810ee6 0x12a4031807a8003) (w 0x1fc0ee80330b42 0x87c38c853f107e 0xc140b88001000a 0x3c00f8165001a)) (q (w 0x13400e40018536 0x11c36b40018002 0x1ad2000c001003a 0x1b5c000801d04ee) (w 0x1cac0e1873a8003 0x1d1406740058d5e 0x102c240807303ea 0x18f43af86b903a2)))) (q (q (q (w 0x60008016801b 0x2007c2dd10ad 0x13ec386401d8456 0x2c4ed401f8002) (w 0x410b85f110d2 0x85c13d801f0047 0x1184022401f8002 0x76423e873c8057)) (q (w 0x5cc0a186b3042a 0x1dcc06586e5127e 0x1a0433f860d0ebe 0xb637887130aca) (w 0x25742c78471005d 0xfc122402f85d6 0x9401c80290032 0x3cc41340338002))) (q (q (w 0x1b401982611152 0x5142198859024e 0x1403783db0e1e 0x54c2e0873d05d6) (w 0x1f740a181730f3e 0x18f43c6888f08f2 0x1d7c35987730196 0x1a0427d870d0cfe)) (q (w 0x410b827b0aca 0xb4427d8076800b 0x85c2b286810cfe 0x1c4c002800104f6) (w 0x11e449f40058de2 0x16002802c8067 0x1d52015c01d0055 0x54002402d80a6))))) (q (q (q (q (w 0x1dcc09f870e802b 0x140b285650d02 0x940114005802a 0x8e0248712802b) (w 0xd635a82710dc9 0xd6c017807f0ed1 0xe42c2800310ea 0x7ac07982cb02a2)) (q (w 0x22410b805f013a 0x19fc3b9875f0002 0x1413285630d02 0x660188018805f) (w 0xe41ae842b00b6 0x402f821701e6 0x58c00c800a8063 0x10ac018823f00ba))) (q (q (w 0xe402f820906ba 0x2e000821701e6 0x6c00180670131 0x17c07980390016) (w 0x9940178001042e 0x7a001c713000a 0x158c340800b804a 0xac38940038006)) (q (w 0xaa00cc5630f12 0x64001401f8f12 0x19fc3af80328007 0xc018c7130ac6) (w 0x1b3c13c86bc8007 0x5427b86c88067 0x85c132801f09f6 0x5600085630d02)))) (q (q (q (w 0xba00fc7bd10a1 0x22c38985630092 0xa4038402f8062 0x117402f80f306ba) (w 0xac23c87430292 0x158c33f87890ebe 0xc389800504ca 0xa600e8001042e)) (q (w 0x52422e808101e5 0x843c4801b08f2 0x85c38980090ac6 0xbc01480030026) (w 0xbc01a801d0002 0x1edc3724003800a 0x1a0438986f10016 0x158c011867f0ebe))) (q (q (w 0xca004c08b0006 0x14004888b002a 0x7c0b240038006 0x16001800710ea) (w 0x417984650fcd 0x5940de870e8013 0x2244001c0050006 0x36c01640058002)) (q (w 0x2dc41b8665076a 0x1dcc00182a110ea 0x742b286810f1a 0x4e14780008017) (w 0x200ac2db0001 0x814000401b8432 0x7e1208000803b 0x2010c0f30001)))))) (q (q (q (q (w 0x9c000402385c2 0xa60358000804f 0x2015c0590001 0x16c00040118022) (w 0xbe02b8000805b 0x13a000c0650001 0x942af40318956 0x10c01040338036)) (q (w 0xd601280030036 0x69401e835b1101 0xbc01c802d00a2 0xa4010801f0056) (w 0x9400d80150026 0x21d42748003006a 0x9c008802a8043 0x21d4001801d0052))) (q (q (w 0x158c006867e803b 0xa84010801d0a8e 0xaa006c0050006 0x1c387401d803e) (w 0x1e27a8875001a 0x26001801b0011 0xa401380110039 0x20dc004400d8006)) (q (w 0x1e0068013000e 0x5403e814b0045 0x40a580308013 0x9400d80150066) (w 0x3600c8003000e 0x26004888b0015 0xc0068007000a 0x1400480028017)))) (q (w 0x55c0004005800e 0xbfc425800f00c6 0xc005801b002a 0xb8005000e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h51 h52 h58 h59 h61 h62 h64 h96 h107 h112 h114 h115 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u106 := (R (R (R Z4117 u42 42) u51 51) u115 115)
  have good : Claims4 f s2461110 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z1198 96),(R (R Z2059 u72 72) u112 112),Z3550⟩,⟨Z506,Z1405,(R u43 Z2394 43),Z3859⟩,⟨(R u7 Z706 7),(R u96 Z1565 96),Z2783,Z4109⟩,⟨Z999,Z1839,(R u62 Z3178 62),Z999⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1257 121),(R u106 Z2158 106),Z3606⟩,⟨Z569,Z1428,Z2488,Z3881⟩,⟨(R u96 Z771 96),(R u96 Z1620 96),Z2841,(R u96 Z771 96)⟩,⟨(R Z1051 u69 69),Z1889,(R (R Z3263 u123 123) u125 125),(R Z1051 u69 69)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1317 u122 122),Z2283,Z3719⟩,⟨Z619,(R Z1476 u125 125),(R (R Z2694 u114 114) u115 115),Z4033⟩,⟨Z845,(R u1 Z1647 1),Z2898,Z845⟩,⟨(R u70 Z1095 70),(R u70 Z1944 70),Z3372,(R u70 Z1095 70)⟩⟩,⟨⟨(R u106 Z454 106),(R Z1373 u123 123),(R u62 (R u48 Z2332 48) 62),Z3780⟩,⟨(R u70 Z667 70),Z1512,(R Z2748 u125 125),Z4063⟩,⟨Z925,Z1746,Z3052,Z925⟩,⟨(R u71 Z1144 71),(R u71 Z1991 71),Z3437,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1207 96),Z2064,Z3568⟩,⟨(R (R Z526 u67 67) u107 107),Z1409,(R u43 Z2399 43),Z3863⟩,⟨(R u71 Z721 71),(R u96 Z1570 96),Z2806,Z4137⟩,⟨Z1004,Z1847,Z3211,Z1004⟩⟩,⟨⟨(R u7 Z296 7),Z1263,(R (R u106 Z2167 106) u122 122),Z3633⟩,⟨Z578,(R Z1451 u61 61),(R u121 Z2531 121),Z3885⟩,⟨(R u1 Z798 1),(R u96 Z1625 96),(R Z2857 u115 115),(R u1 Z798 1)⟩,⟨(R u6 Z1063 6),(R Z1900 u69 69),(R u96 Z3308 96),(R u6 Z1063 6)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1321 u122 122),Z2303,Z3735⟩,⟨(R Z628 u69 69),(R Z1480 u125 125),(R Z2699 u114 114),Z4043⟩,⟨Z856,(R u65 Z1679 65),Z2908,Z856⟩,⟨(R u70 Z1102 70),(R u70 Z1950 70),Z3378,(R u70 Z1102 70)⟩⟩,⟨⟨(R u106 Z466 106),Z1378,(R u62 (R u48 Z2345 48) 62),Z3818⟩,⟨(R u70 Z674 70),(R Z1532 u126 126),Z2753,Z4073⟩,⟨(R (R Z947 u67 67) u115 115),Z1773,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z947 u67 67) u115 115)⟩,⟨(R u71 Z1152 71),(R u71 Z2000 71),Z3446,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z1225 57),(R u57 Z2081 57),Z3575⟩,⟨Z533,(R u96 Z1413 96),(R (R Z2429 u107 107) u112 112),Z3873⟩,⟨(R u71 Z729 71),Z1575,Z2820,(R (R Z4155 u51 51) u115 115)⟩,⟨Z1034,Z1851,Z3245,Z1034⟩⟩,⟨⟨(R u71 Z313 71),(R Z1291 u58 58),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3653⟩,⟨(R Z601 u5 5),Z1457,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4020⟩,⟨(R u65 Z824 65),(R u96 Z1634 96),(R (R Z2881 u52 52) u64 64),(R u65 Z824 65)⟩,⟨(R u6 Z1073 6),(R u6 Z1915 6),Z3319,(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1345 u59 59),Z2317,Z3758⟩,⟨(R u6 Z641 6),(R u62 Z1490 62),(R Z2725 u61 61),Z4048⟩,⟨Z873,Z1693,(R u57 Z2926 57),Z873⟩,⟨(R u7 Z1120 7),(R u7 Z1967 7),Z3385,(R u7 Z1120 7)⟩⟩,⟨⟨Z480,Z1385,Z2382,Z3827⟩,⟨Z682,Z1550,(R u62 Z2761 62),(R (R Z4084 u51 51) u115 115)⟩,⟨Z972,Z1799,Z3097,Z972⟩,⟨Z1158,Z2005,Z3509,Z1158⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z1249 121),(R u121 Z2107 121),Z3591⟩,⟨Z556,Z1417,(R u48 Z2437 48),Z3877⟩,⟨Z739,(R u96 Z1614 96),Z2834,Z4161⟩,⟨Z1041,Z1880,(R (R Z3259 u123 123) u125 125),Z1041⟩⟩,⟨⟨(R u1 Z373 1),Z1298,(R u106 Z2264 106),Z3670⟩,⟨Z612,Z1465,Z2690,Z4028⟩,⟨(R u65 Z834 65),(R u96 Z1638 96),Z2889,(R u65 Z834 65)⟩,⟨(R u70 Z1086 70),(R u70 Z1935 70),Z3333,(R u70 Z1086 70)⟩⟩,⟨⟨Z433,Z1365,(R Z2327 u125 125),Z3763⟩,⟨(R u6 Z651 6),(R Z1502 u32 32),Z2739,Z4058⟩,⟨(R (R Z895 u66 66) u114 114),(R u106 Z1721 106),(R u121 Z2942 121),(R (R Z895 u66 66) u114 114)⟩,⟨(R u7 Z1129 7),(R u7 Z1976 7),Z3415,(R u7 Z1129 7)⟩⟩,⟨⟨(R u43 Z493 43),Z1395,(R u48 (R u43 Z2388 43) 48),Z3835⟩,⟨(R u7 Z695 7),(R u96 Z1561 96),(R u62 Z2768 62),Z4089⟩,⟨Z986,Z1828,(R (R Z3101 u122 122) u123 123),Z986⟩,⟨Z1190,(R u48 Z2028 48),Z3519,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u96 Z1200 96),(R (R Z2061 u72 72) u112 112),Z3563⟩,⟨(R (R Z522 u67 67) u107 107),(R u96 Z1406 96),(R u43 Z2395 43),Z3860⟩,⟨(R u71 Z714 71),(R u96 Z1566 96),(R (R Z2800 u114 114) u126 126),Z4110⟩,⟨Z1001,Z1841,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z1001⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1258 121),(R u106 Z2161 106),Z3610⟩,⟨Z575,Z1434,(R u57 (R u50 Z2493 50) 57),Z3882⟩,⟨(R u96 Z777 96),(R u96 Z1621 96),Z2846,(R u96 Z777 96)⟩,⟨(R Z1053 u69 69),Z1890,Z3295,(R Z1053 u69 69)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1318 u122 122),(R Z2297 u61 61),Z3722⟩,⟨Z622,(R Z1477 u125 125),(R (R Z2695 u114 114) u115 115),Z4034⟩,⟨Z847,(R u65 Z1670 65),Z2902,Z847⟩,⟨(R u70 Z1097 70),(R u70 Z1946 70),Z3373,(R u70 Z1097 70)⟩⟩,⟨⟨(R u106 Z457 106),(R Z1374 u123 123),(R u62 Z2337 62),Z3783⟩,⟨(R u70 Z668 70),Z1513,(R Z2750 u125 125),Z4068⟩,⟨Z926,(R u43 Z1748 43),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z926⟩,⟨(R u71 Z1146 71),(R u71 Z1993 71),Z3439,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1216,(R u57 (R u43 Z2076 43) 57),Z3570⟩,⟨Z527,Z1410,(R u43 Z2401 43),Z3864⟩,⟨(R u71 Z723 71),Z1571,Z2808,Z4139⟩,⟨Z1022,Z1848,(R (R (R Z3232 u59 59) u61 61) u64 64),Z1022⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1269,(R (R u106 Z2168 106) u122 122),Z3641⟩,⟨Z579,(R Z1453 u61 61),(R u121 Z2532 121),Z4015⟩,⟨(R u1 Z802 1),(R u96 Z1626 96),(R Z2858 u115 115),(R u1 Z802 1)⟩,⟨(R u6 Z1067 6),(R Z1901 u69 69),(R (R Z3311 u112 112) u126 126),(R u6 Z1067 6)⟩⟩,⟨⟨(R u65 Z408 65),Z1322,Z2304,Z3737⟩,⟨Z633,Z1481,Z2700,Z4044⟩,⟨(R u50 Z858 50),(R u65 Z1682 65),Z2909,(R u50 Z858 50)⟩,⟨(R u70 Z1103 70),(R u70 Z1951 70),Z3380,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z468 u66 66),Z1379,(R u106 Z2360 106),Z3823⟩,⟨(R u70 Z676 70),Z1534,(R u50 Z2754 50),Z4074⟩,⟨(R (R Z950 u67 67) u115 115),(R (R (R Z1796 u67 67) u107 107) u115 115),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z950 u67 67) u115 115)⟩,⟨(R u71 Z1153 71),(R u71 Z2002 71),Z3469,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1226 57),(R u121 (R u106 Z2096 106) 121),Z3578⟩,⟨Z539,(R u96 Z1414 96),(R (R Z2430 u107 107) u112 112),Z3874⟩,⟨(R u71 Z730 71),Z1576,Z2821,(R (R Z4157 u51 51) u115 115)⟩,⟨Z1035,Z1852,Z3246,Z1035⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1292 u58 58),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3656⟩,⟨(R Z602 u5 5),Z1459,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4023⟩,⟨(R u65 Z828 65),(R u96 Z1635 96),(R (R Z2885 u52 52) u64 64),(R u65 Z828 65)⟩,⟨(R u6 Z1074 6),(R u6 Z1921 6),Z3320,(R u6 Z1074 6)⟩⟩,⟨⟨Z417,(R Z1346 u59 59),(R Z2323 u125 125),Z3759⟩,⟨(R u6 Z644 6),(R u62 Z1491 62),Z2730,Z4049⟩,⟨Z876,(R u50 Z1696 50),(R u57 Z2927 57),Z876⟩,⟨(R u7 Z1124 7),(R u7 Z1968 7),Z3386,(R u7 Z1124 7)⟩⟩,⟨⟨(R u43 Z481 43),Z1389,(R u48 (R u43 Z2383 43) 48),Z3829⟩,⟨(R u7 Z688 7),Z1552,(R u62 Z2762 62),Z4085⟩,⟨(R Z975 u52 52),(R (R Z1820 u44 44) u52 52),Z3098,(R Z975 u52 52)⟩,⟨Z1163,Z2011,Z3512,Z1163⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z1251 121),(R u121 Z2109 121),Z3593⟩,⟨Z557,(R u96 Z1418 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3878⟩,⟨(R u48 Z746 48),(R u96 Z1615 96),Z2835,Z4162⟩,⟨Z1043,Z1883,(R (R Z3260 u123 123) u125 125),Z1043⟩⟩,⟨⟨(R u1 Z377 1),Z1301,(R u106 Z2265 106),Z3690⟩,⟨Z613,Z1466,Z2691,Z4029⟩,⟨(R u65 Z835 65),(R u96 Z1639 96),Z2890,(R u65 Z835 65)⟩,⟨(R u70 Z1089 70),(R u70 Z1938 70),Z3335,(R u70 Z1089 70)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R Z1370 u123 123),(R Z2328 u125 125),Z3775⟩,⟨(R u6 Z653 6),(R u96 Z1508 96),Z2742,Z4059⟩,⟨(R (R Z896 u66 66) u114 114),(R u106 Z1724 106),(R u121 Z2943 121),(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1130 7),(R u7 Z1977 7),Z3417,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z495 u3 3),(R u96 Z1402 96),(R u48 (R u43 Z2389 43) 48),Z3837⟩,⟨(R u7 Z697 7),(R u96 Z1562 96),(R u62 (R u50 Z2770 50) 62),Z4104⟩,⟨Z992,Z1830,(R (R Z3102 u122 122) u123 123),Z992⟩,⟨(R u96 Z1191 96),(R Z2034 u8 8),Z3524,(R u96 Z1191 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1202,(R (R Z2062 u72 72) u112 112),Z3564⟩,⟨(R (R Z524 u67 67) u107 107),(R u96 Z1407 96),Z2396,Z3861⟩,⟨(R u71 Z717 71),(R u96 Z1567 96),(R (R Z2801 u114 114) u126 126),(R (R Z4134 u51 51) u115 115)⟩,⟨Z1002,Z1845,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z1002⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z1260 121),(R (R u106 Z2164 106) u122 122),Z3613⟩,⟨Z576,Z1440,(R u57 (R u50 Z2496 50) 57),Z3883⟩,⟨(R (R Z787 u72 72) u112 112),(R u96 Z1622 96),Z2847,(R (R Z787 u72 72) u112 112)⟩,⟨(R Z1055 u69 69),Z1892,(R u96 Z3297 96),(R Z1055 u69 69)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1319 u122 122),(R Z2299 u61 61),Z3724⟩,⟨Z625,(R Z1478 u125 125),(R (R Z2696 u114 114) u115 115),Z4039⟩,⟨(R u50 Z849 50),(R u65 Z1673 65),Z2903,(R u50 Z849 50)⟩,⟨(R u70 Z1099 70),(R u70 Z1947 70),Z3375,(R u70 Z1099 70)⟩⟩,⟨⟨(R u106 Z460 106),Z1375,(R u62 Z2339 62),Z3803⟩,⟨(R u70 Z670 70),(R u96 Z1518 96),(R Z2751 u125 125),(R (R Z4071 u51 51) u115 115)⟩,⟨Z929,(R u43 Z1751 43),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z929⟩,⟨(R u71 Z1148 71),(R u71 Z1994 71),Z3441,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z1220 57),(R u57 (R u43 Z2078 43) 57),Z3572⟩,⟨Z528,Z1411,Z2422,Z3866⟩,⟨(R u71 Z726 71),Z1572,Z2814,(R (R Z4153 u51 51) u115 115)⟩,⟨(R Z1027 u5 5),Z1849,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z311 71),Z1274,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3642⟩,⟨Z580,(R Z1454 u61 61),(R (R Z2537 u114 114) u115 115),Z4016⟩,⟨(R u1 Z804 1),(R u96 Z1629 96),Z2859,(R u1 Z804 1)⟩,⟨(R u6 Z1069 6),Z1905,Z3317,(R u6 Z1069 6)⟩⟩,⟨⟨(R u65 Z409 65),Z1328,Z2306,Z3739⟩,⟨(R u6 Z635 6),Z1486,(R Z2721 u61 61),Z4045⟩,⟨(R u50 Z860 50),(R u65 Z1685 65),Z2910,(R u50 Z860 50)⟩,⟨Z1105,Z1952,Z3382,Z1105⟩⟩,⟨⟨Z474,Z1383,(R u106 Z2362 106),Z3824⟩,⟨(R u70 Z677 70),Z1547,(R u62 Z2755 62),Z4076⟩,⟨Z951,(R (R (R Z1797 u67 67) u107 107) u115 115),Z3095,Z951⟩,⟨(R u71 Z1155 71),(R u71 Z2003 71),Z3470,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1229 57),(R u121 (R u106 Z2098 106) 121),Z3579⟩,⟨(R Z551 u44 44),Z1415,(R (R Z2431 u107 107) u112 112),Z3875⟩,⟨(R u71 Z732 71),Z1578,(R Z2829 u51 51),Z4158⟩,⟨Z1037,Z1866,Z3257,Z1037⟩⟩,⟨⟨Z368,(R Z1293 u58 58),(R (R u43 Z2196 43) u59 59),Z3661⟩,⟨Z609,Z1460,(R (R (R u50 Z2565 50) u52 52) u58 58),(R (R Z4026 u51 51) u115 115)⟩,⟨(R u65 Z830 65),(R u96 Z1636 96),Z2886,(R u65 Z830 65)⟩,⟨(R u6 Z1076 6),(R u6 Z1923 6),Z3321,(R u6 Z1076 6)⟩⟩,⟨⟨Z421,(R Z1348 u59 59),(R Z2325 u125 125),Z3760⟩,⟨(R u6 Z647 6),(R u62 Z1499 62),Z2736,Z4054⟩,⟨Z882,(R u50 Z1705 50),(R u57 Z2928 57),Z882⟩,⟨(R u7 Z1126 7),(R u7 Z1973 7),Z3388,(R u7 Z1126 7)⟩⟩,⟨⟨(R u43 Z484 43),Z1390,(R u48 Z2385 48),Z3830⟩,⟨(R u7 Z691 7),Z1553,(R u62 (R u50 Z2764 50) 62),Z4086⟩,⟨(R Z977 u52 52),(R (R Z1823 u44 44) u52 52),(R (R Z3099 u122 122) u123 123),(R Z977 u52 52)⟩,⟨(R (R Z1184 u8 8) u32 32),(R u48 Z2016 48),Z3515,(R (R Z1184 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z1252 121),(R u106 Z2154 106),Z3596⟩,⟨Z563,(R u96 Z1419 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3879⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1617 96),Z2836,Z4164⟩,⟨Z1045,Z1884,(R Z3261 u125 125),Z1045⟩⟩,⟨⟨(R u1 Z383 1),Z1303,(R (R Z2274 u107 107) u112 112),Z3716⟩,⟨Z616,Z1468,Z2692,Z4031⟩,⟨(R u65 Z837 65),Z1640,Z2892,(R u65 Z837 65)⟩,⟨(R u70 Z1091 70),(R u70 Z1940 70),Z3339,(R u70 Z1091 70)⟩⟩,⟨⟨Z450,(R Z1371 u123 123),Z2329,Z3776⟩,⟨(R u70 Z661 70),(R u96 Z1509 96),Z2745,Z4060⟩,⟨Z898,(R u106 Z1730 106),(R u121 Z2944 121),Z898⟩,⟨(R u71 Z1139 71),(R u7 Z1978 7),Z3424,(R u71 Z1139 71)⟩⟩,⟨⟨Z501,Z1403,(R u48 Z2390 48),Z3854⟩,⟨(R u7 Z700 7),(R u96 Z1563 96),(R u62 (R u50 Z2771 50) 62),(R (R Z4107 u51 51) u115 115)⟩,⟨Z995,Z1833,(R Z3103 u123 123),Z995⟩,⟨(R u96 Z1194 96),Z2038,Z3545,(R u96 Z1194 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z1204 96),(R (R Z2063 u72 72) u112 112),Z3566⟩,⟨(R (R Z525 u67 67) u107 107),(R u96 Z1408 96),Z2398,Z3862⟩,⟨(R u71 Z720 71),(R u96 Z1569 96),(R (R Z2805 u114 114) u126 126),Z4136⟩,⟨Z1003,Z1846,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z1003⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1261 121),(R (R u106 Z2166 106) u122 122),Z3620⟩,⟨Z577,(R Z1450 u61 61),(R u57 (R u50 Z2497 50) 57),Z3884⟩,⟨Z792,(R u96 Z1623 96),(R Z2855 u115 115),Z792⟩,⟨(R Z1056 u69 69),Z1895,(R u96 Z3299 96),(R Z1056 u69 69)⟩⟩,⟨⟨(R u65 Z403 65),(R Z1320 u122 122),(R Z2302 u61 61),Z3733⟩,⟨(R Z627 u69 69),(R Z1479 u125 125),(R (R Z2697 u114 114) u115 115),(R (R Z4042 u51 51) u115 115)⟩,⟨(R u50 Z854 50),(R u65 Z1676 65),Z2907,(R u50 Z854 50)⟩,⟨(R u70 Z1100 70),(R u70 Z1949 70),Z3376,(R u70 Z1100 70)⟩⟩,⟨⟨(R u106 Z463 106),Z1377,(R u62 (R u48 Z2343 48) 62),Z3806⟩,⟨(R u70 Z673 70),(R u96 Z1519 96),(R Z2752 u125 125),Z4072⟩,⟨Z935,(R (R Z1769 u3 3) u51 51),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z935⟩,⟨(R u71 Z1150 71),(R u71 Z1999 71),Z3443,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1223 57),(R u57 (R u43 Z2080 43) 57),Z3574⟩,⟨Z532,(R u96 Z1412 96),Z2424,Z3868⟩,⟨(R u71 Z727 71),Z1573,Z2815,(R (R Z4154 u51 51) u115 115)⟩,⟨Z1032,Z1850,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1032⟩⟩,⟨⟨(R u71 Z312 71),Z1280,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3644⟩,⟨Z599,Z1455,(R u50 Z2548 50),Z4017⟩,⟨(R u65 Z821 65),(R u96 Z1632 96),(R (R Z2880 u52 52) u64 64),(R u65 Z821 65)⟩,⟨(R u6 Z1071 6),(R u6 Z1909 6),Z3318,(R u6 Z1071 6)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1344 u59 59),Z2311,Z3756⟩,⟨(R u6 Z638 6),(R u62 Z1488 62),(R Z2722 u61 61),Z4047⟩,⟨Z872,Z1687,Z2911,Z872⟩,⟨Z1110,(R u7 Z1965 7),Z3384,Z1110⟩⟩,⟨⟨(R u43 Z478 43),Z1384,(R (R Z2379 u112 112) u126 126),Z3826⟩,⟨(R u70 Z679 70),Z1549,(R u62 (R u50 Z2758 50) 62),Z4081⟩,⟨Z963,(R (R (R Z1798 u67 67) u107 107) u115 115),Z3096,Z963⟩,⟨(R u71 Z1156 71),(R u71 Z2004 71),Z3472,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z1246 121),(R u121 (R u106 Z2100 106) 121),Z3589⟩,⟨(R Z552 u44 44),Z1416,(R (R Z2433 u107 107) u112 112),Z3876⟩,⟨Z735,Z1586,(R Z2832 u51 51),Z4159⟩,⟨Z1039,(R Z1874 u5 5),(R (R Z3258 u123 123) u125 125),Z1039⟩⟩,⟨⟨(R u1 Z370 1),(R Z1294 u58 58),(R u106 Z2263 106),Z3663⟩,⟨Z610,Z1462,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4027⟩,⟨(R u65 Z832 65),(R u96 Z1637 96),Z2887,(R u65 Z832 65)⟩,⟨(R u6 Z1077 6),(R u6 Z1925 6),Z3331,(R u6 Z1077 6)⟩⟩,⟨⟨Z424,Z1354,(R Z2326 u125 125),Z3762⟩,⟨(R u6 Z648 6),(R u62 Z1500 62),Z2738,(R (R Z4057 u51 51) u115 115)⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z1715 u2 2) u42 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1127 7),(R u7 Z1974 7),Z3413,(R u7 Z1127 7)⟩⟩,⟨⟨(R u43 Z490 43),Z1391,(R u48 (R u43 Z2387 43) 48),Z3833⟩,⟨(R u7 Z694 7),(R Z1555 u32 32),(R u62 Z2767 62),Z4087⟩,⟨Z981,(R (R Z1824 u44 44) u52 52),(R (R Z3100 u122 122) u123 123),Z981⟩,⟨(R (R Z1187 u8 8) u32 32),(R u48 Z2022 48),Z3517,(R (R Z1187 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z1255 121),(R u106 Z2156 106),Z3602⟩,⟨Z566,(R u96 Z1420 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3880⟩,⟨(R u96 Z768 96),(R u96 Z1618 96),Z2840,Z4166⟩,⟨Z1048,Z1886,(R Z3262 u123 123),Z1048⟩⟩,⟨⟨(R u1 Z386 1),Z1312,Z2276,Z3718⟩,⟨Z618,Z1471,Z2693,Z4032⟩,⟨Z840,(R u1 Z1644 1),Z2896,Z840⟩,⟨(R u70 Z1093 70),(R u70 Z1941 70),Z3341,(R u70 Z1093 70)⟩⟩,⟨⟨(R u106 Z451 106),(R Z1372 u123 123),(R u48 Z2331 48),Z3778⟩,⟨(R u70 Z664 70),(R u96 Z1510 96),(R Z2747 u125 125),Z4062⟩,⟨Z900,(R (R Z1742 u66 66) u114 114),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z900⟩,⟨(R u71 Z1142 71),(R u71 Z1988 71),Z3434,(R u71 Z1142 71)⟩⟩,⟨⟨Z503,Z1404,(R u48 Z2392 48),Z3858⟩,⟨(R u7 Z703 7),(R u96 Z1564 96),Z2782,Z4108⟩,⟨Z998,Z1837,(R Z3104 u122 122),Z998⟩,⟨Z1196,Z2049,Z3546,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
