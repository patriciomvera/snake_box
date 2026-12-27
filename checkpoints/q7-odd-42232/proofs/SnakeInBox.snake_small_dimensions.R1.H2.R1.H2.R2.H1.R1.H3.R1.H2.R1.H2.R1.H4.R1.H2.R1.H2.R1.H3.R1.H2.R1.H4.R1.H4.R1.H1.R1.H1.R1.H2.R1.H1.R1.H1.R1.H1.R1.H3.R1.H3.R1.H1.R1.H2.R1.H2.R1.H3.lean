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
private def s2461108 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15704342535) (lf 155653) (lf 155653)) (lf 15906218149) (lf 128656686547147) (lf 25233924152)) (node (node (lf 29138736029715) (lf 136351656640566) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571364) (lf 990910679573217476) (lf 3326221)) (node (lf 4093878293) (lf 105016045559979) (lf 1144036915530023070) (lf 3277113)) (node (lf 3154452519) (lf 1153025970829459616) (lf 131957302050988) (lf 3391851))) (node (node (node (lf 110512261243017) (lf 1736721) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 15906611405) (lf 25502253116)) (node (node (lf 3691192343) (lf 15705210986) (lf 3691192343) (lf 3691192343)) (lf 855785096552530070) (lf 136903761928345) (lf 3408153)) (node (lf 4228128799) (lf 4094074925) (lf 195720318058532) (lf 3293509)) (node (lf 10920724719606218145828) (lf 116561924391109) (lf 69826438324303) (lf 3375481))) (node (node (node (lf 1679533) (lf 109961363914776) (lf 1679533) (lf 1679533)) (lf 16174686383) (lf 14966972619) (lf 1153061708313116862)) (node (lf 10330428900450345598996) (lf 11511308765289750265880) (lf 999920078253867162) (lf 3227943)) (node (lf 12819095703) (lf 69823216705567) (lf 1925227) (lf 3211601)) (node (lf 8560118009301034123400) (lf 44535120453701) (lf 1144045712696787118) (lf 3359103))) (node (node (node (lf 270353) (lf 139649252048936) (lf 270353) (lf 270353)) (lf 12550856883) (lf 1080978823360118928) (lf 3326211)) (node (lf 50031738724379) (lf 136901614280857) (lf 778319) (lf 3309873)) (node (lf 1466539) (lf 140200551866551) (lf 7584194667) (lf 3473761)) (node (lf 3288703019) (lf 8560262138234951729288) (lf 141303419314385) (lf 1736709)))) (node (node (node (node (lf 172037) (lf 10200743953) (lf 172037) (lf 172037)) (lf 3288719403) (lf 5436448837) (lf 141303956185305)) (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 990910679573102740) (lf 3260687)) (node (lf 10537361557) (lf 105015911211163) (lf 6241787937) (lf 3440955)) (node (lf 11745435815) (lf 4765294659) (lf 7584211051) (lf 3309935))) (node (node (node (lf 368657) (lf 15704342545) (lf 368657) (lf 368657)) (lf 16040452263) (lf 5436465223) (lf 208914457788476)) (node (node (lf 100615985504407) (lf 128657491050586) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 51133398278171) (lf 3162395)) (node (lf 6375596059) (lf 12685107373) (lf 196819963920422) (lf 3424585)) (node (lf 10920724719606218129416) (lf 116561924391109) (lf 110621361578709332567638062) (lf 3473785))) (node (node (node (lf 647199) (lf 131951596797976) (lf 647199) (lf 647199)) (lf 16174686377) (lf 8781650092566125297862) (lf 17249067257)) (node (lf 119307280507029) (lf 136901614297269) (lf 1810525) (lf 3424553)) (node (lf 2214846489) (lf 11732696719070832476190) (lf 1630363545496281130) (lf 3424599)) (node (lf 1342104577880981547) (lf 1477220814650114056) (lf 1657386792662171728) (lf 3473791))) (node (node (node (lf 1319057) (lf 14228553780) (lf 1319057) (lf 1319057)) (lf 33538930286643) (lf 745555) (lf 3482023)) (node (lf 120407194837147) (lf 136901614182553) (lf 8523603999) (lf 3424565)) (node (lf 29140078370853) (lf 12819341497) (lf 7315742797) (lf 3391845)) (node (lf 3288703013) (lf 58829979623499) (lf 8892402629997261095088) (lf 16643981317)))) (node (node (node (node (lf 188423) (lf 12080021521) (lf 188423) (lf 188423)) (lf 3154468903) (lf 7315628109) (lf 140754200363224)) (node (node (lf 98966516727957) (lf 139650460008506) (lf 98966516727957) (lf 98966516727957)) (lf 34638307680279) (lf 6375923735) (lf 3195157)) (node (lf 12684894365) (lf 846779546229620890) (lf 193520355377184) (lf 3277119)) (node (lf 100067236446375) (lf 5570617411) (lf 8523751535) (lf 3457393))) (node (node (node (lf 368669) (lf 16643981329) (lf 368669) (lf 368669)) (lf 62125695688745) (lf 7449731147) (lf 210015244632126)) (node (node (lf 18143619768341) (lf 131957099724906) (lf 18143619768341) (lf 18143619768341)) (lf 31339772715033) (lf 12765561280206010400794) (lf 3178785)) (node (lf 86441664369572614550798358) (lf 12685058221) (lf 136905372803273) (lf 3162443)) (node (lf 128105521160359) (lf 5302198343) (lf 140203907735759) (lf 3219847))) (node (node (node (lf 1433745) (lf 100066832859176) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 5436448841) (lf 3162371)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 761885) (lf 3162411)) (node (lf 10805813401) (lf 17114325179) (lf 130307900137643) (lf 3359067)) (node (lf 12550774955) (lf 128107132035269) (lf 132507192107241) (lf 139269))) (node (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (lf 93089501971846011145191444) (lf 6107586579) (lf 3178761)) (node (lf 119857371906203) (lf 33539064422427) (lf 69825364451407) (lf 3359031)) (node (lf 10773132750418941878276) (lf 17248542905) (lf 7584194605) (lf 3539301)) (node (lf 7315234853) (lf 12175256455500821782594) (lf 679987) (lf 10200743943)))) (node (node (node (node (lf 40134926082057) (lf 12482723857) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 14027432133) (lf 1153058409375531192)) (node (node (lf 30238247673875) (lf 131954818023496) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835849238) (lf 188022797156374) (lf 3211543)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 23891640388) (lf 3490115)) (node (lf 22542605918217) (lf 5167947843) (lf 69826572574767) (lf 3424627))) (node (node (node (lf 1417361) (lf 92369177608216) (lf 1417361) (lf 1417361)) (lf 97318524526761) (lf 100949364644900102929465414) (lf 140203773386943)) (node (node (lf 31338296188951) (lf 139654083887216) (lf 31338296188951) (lf 31338296188951)) (lf 66524279119913) (lf 121510733373595) (lf 3178789)) (node (lf 14966595743) (lf 34638576148527) (lf 136355549880520) (lf 3293515)) (node (lf 6789194545579406164104) (lf 647239) (lf 1144046262788374734) (lf 3441021))) (node (node (node (lf 1695919) (lf 119858042454056) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 114912858317001) (lf 3227907)) (node (lf 7969822190145161576584) (lf 12416622745) (lf 1826911) (lf 3309867)) (node (lf 1859749) (lf 17114325167) (lf 1071986469458493610) (lf 3318163)) (node (lf 15772016811) (lf 128107668906121) (lf 132507192074417) (lf 12080021509))) (node (node (node (lf 5570224147) (lf 14228570166) (lf 5570224147) (lf 5570224147)) (lf 11363464594523139899412) (lf 121510599237829) (lf 3195149)) (node (lf 6241361947) (lf 11584834534455804051498) (lf 140202699612319) (lf 3506487)) (node (lf 99517413531813) (lf 17248526497) (lf 892973) (lf 3457383)) (node (lf 15906218155) (lf 129206509478091) (lf 1728691) (lf 12482723847))))) (node (node (node (node (node (lf 548869) (lf 16107044871) (lf 548869) (lf 548869)) (lf 15906349229) (lf 1679437) (lf 25233924152)) (node (node (lf 29139004497941) (lf 139650191573046) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571348) (lf 990910679573217428) (lf 3162383)) (node (lf 6241361941) (lf 105016045559963) (lf 139652943691934) (lf 3309881)) (node (lf 3691323431) (lf 1153025970829394080) (lf 130307833036972) (lf 3441003))) (node (node (node (lf 92369178460297) (lf 1736849) (lf 92369178460297) (lf 92369178460297)) (lf 11745452199) (lf 8707854109071898132676) (lf 25502122044)) (node (node (lf 3691175955) (lf 16107864176) (lf 3691175955) (lf 3691175955)) (lf 828762948696850582) (lf 119311240331416) (lf 3424537)) (node (lf 6375612447) (lf 4094074909) (lf 7449665575) (lf 3342661)) (node (lf 10920688686960707141640) (lf 13691846853) (lf 69826438324271) (lf 3408249))) (node (node (node (lf 112161730035856) (lf 14228324376) (lf 112161730035856) (lf 112161730035856)) (lf 11879686313) (lf 16040714443) (lf 1153061708313116862)) (node (lf 10330428896601853558792) (lf 12416639157) (lf 999920078253801626) (lf 3309863)) (node (lf 14966579351) (lf 69823216672815) (lf 61030211084331) (lf 3342673)) (node (lf 8560118009301034107016) (lf 44535120453641) (lf 1974385) (lf 3383707))) (node (node (node (lf 401425) (lf 100067638165556) (lf 401425) (lf 401425)) (lf 1499315) (lf 1080978823360086160) (lf 3350935)) (node (lf 50031738707987) (lf 12416524441) (lf 1040479) (lf 3326257)) (node (lf 1859755) (lf 140200551866543) (lf 7584194667) (lf 3490145)) (node (lf 3020251173) (lf 8560262142083443769480) (lf 141303419314353) (lf 14630469637)))) (node (node (node (node (lf 303109) (lf 10201735192) (lf 303109) (lf 303109)) (lf 3288719399) (lf 7315529805) (lf 141303956185273)) (node (node (lf 117108525703317) (lf 128655343566906) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 6376022087) (lf 3293455)) (node (lf 12684861595) (lf 855787295844221098) (lf 193520355475536) (lf 3522875)) (node (lf 12282306727) (lf 5033730115) (lf 69826572574827) (lf 3375473))) (node (node (node (lf 237573) (lf 15704662122) (lf 237573) (lf 237573)) (lf 16040583343) (lf 6376005711) (lf 2089087)) (node (node (lf 10604445847) (lf 131956025983066) (lf 10604445847) (lf 10604445847)) (lf 31339772813353) (lf 12765570287955625001034) (lf 3195163)) (node (lf 4228112407) (lf 12685107357) (lf 24025546790) (lf 3457353)) (node (lf 128104447402149) (lf 1630279) (lf 140203907735787) (lf 3506553))) (node (node (node (lf 647215) (lf 136349643374616) (lf 647215) (lf 647215)) (lf 8855234388183685070992) (lf 1712209) (lf 17249067249)) (node (lf 119307817394327) (lf 12416639145) (lf 761947) (lf 3457321)) (node (lf 2214830105) (lf 12819325111) (lf 1630362445917274154) (lf 3473751)) (node (lf 1342130966160048171) (lf 1477224663142154248) (lf 1657386792662171696) (lf 3506559))) (node (node (node (lf 1450129) (lf 119858847760436) (lf 1450129) (lf 1450129)) (lf 31339638579237) (lf 680003) (lf 3514795)) (node (lf 120409073885339) (lf 1531963) (lf 6376087631) (lf 3473717)) (node (lf 3020234789) (lf 12819341489) (lf 7315742765) (lf 3424613)) (node (lf 4094042157) (lf 58829174300739) (lf 9445818464107209818288) (lf 17046683653)))) (node (node (node (node (lf 319495) (lf 12080783412) (lf 319495) (lf 319495)) (lf 4228243499) (lf 14027432139) (lf 140754200363192)) (node (node (lf 116558702772373) (lf 14228717640) (lf 116558702772373) (lf 116558702772373)) (lf 11437260579666835947558) (lf 188022797254726) (lf 3227925)) (node (lf 14832378013) (lf 855786745484361882) (lf 193520221159456) (lf 3309887)) (node (lf 1384489) (lf 11880072519325024026691) (lf 7584211023) (lf 3482023))) (node (node (node (lf 630813) (lf 16644186232) (lf 630813) (lf 630813)) (lf 62125695672361) (lf 6375989319) (lf 210015244501054)) (node (node (lf 13745439023113) (lf 136355146301546) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3211553)) (node (lf 10805829787) (lf 12685058205) (lf 136905372803241) (lf 3195211)) (node (lf 128104984289445) (lf 5302198343) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 1695889) (lf 102265856147496) (lf 1695889) (lf 1695889)) (lf 3557187603) (lf 7583965261) (lf 3187075)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 121510733455565) (lf 3195179)) (node (lf 725166411895472272) (lf 12819292335) (lf 131407411765419) (lf 3391835)) (node (lf 15772000427) (lf 128107668906181) (lf 141303419363565) (lf 1187845))) (node (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782372) (lf 14698586323) (lf 3211529)) (node (lf 1286173) (lf 34638576115755) (lf 8523604047) (lf 3408183)) (node (lf 11611218085) (lf 12819243169) (lf 7584194637) (lf 3359079)) (node (lf 7315365933) (lf 12175328513094859710530) (lf 24830951474) (lf 11274616839)))) (node (node (node (node (lf 79790579942186610048679940) (lf 12483436602) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 15906513101) (lf 1153058409375531192)) (node (node (lf 1677910035) (lf 136352864600136) (lf 1677910035) (lf 1677910035)) (lf 11437260579116744491030) (lf 136903762026697) (lf 3227927)) (node (lf 1302559) (lf 4094124085) (lf 23891640356) (lf 3178821)) (node (lf 26940786663433) (lf 5167980613) (lf 8523735147) (lf 3473779))) (node (node (node (lf 1679505) (lf 98966247473176) (lf 1679505) (lf 1679505)) (lf 11879702701) (lf 14027448523) (lf 140754603065566)) (node (node (lf 31337759301641) (lf 139654620758136) (lf 31337759301641) (lf 31337759301641)) (lf 66524279119897) (lf 122610245066907) (lf 3227941)) (node (lf 10671579287) (lf 34638576148511) (lf 136355549880488) (lf 3342667)) (node (lf 8560118009301034123428) (lf 1638599) (lf 1144046262788374702) (lf 3473789))) (node (node (node (lf 113261375897744) (lf 128654135607336) (lf 113261375897744) (lf 113261375897744)) (lf 12282405043) (lf 132505178595533) (lf 3252619)) (node (lf 7969822190145161560200) (lf 16711622837) (lf 778331) (lf 3178801)) (node (lf 1400999) (lf 17114325151) (lf 1062978719843958954) (lf 3375457)) (node (lf 129205167055019) (lf 8560262142083443769540) (lf 141303419347177) (lf 12214255621))) (node (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 11363464596172608667668) (lf 121510599237781) (lf 3244301)) (node (lf 2214830101) (lf 11584834534455804051482) (lf 139652943790286) (lf 3522871)) (node (lf 98967590600869) (lf 17248493745) (lf 132507057873101) (lf 3506535)) (node (lf 11879686309) (lf 129207314784459) (lf 15168323762) (lf 13422362631))))) (node (node (node (node (node (lf 1161964988953313284) (lf 16643981319) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 8707709976289488486564) (lf 5167996997) (lf 25233924152)) (node (node (lf 10182728842672787832836) (lf 109963645616186) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 828761849185206420) (lf 972894631594852500) (lf 3211535)) (node (lf 6241624093) (lf 103916399648923) (lf 6376104017) (lf 3359035)) (node (lf 3691372583) (lf 1153025970560958624) (lf 131957301805228) (lf 3457387))) (node (node (node (lf 109961364504713) (lf 14630469649) (lf 109961364504713) (lf 109961364504713)) (lf 12819226795) (lf 1695823) (lf 208914457788476)) (node (node (lf 3691241495) (lf 16644735096) (lf 3691241495) (lf 3691241495)) (lf 855785096552431766) (lf 136354006106264) (lf 3473689)) (node (lf 2080595991) (lf 11658617006051033448476) (lf 24025874502) (lf 3375433)) (node (lf 10920724715757726105608) (lf 14228717765) (lf 8523735119) (lf 3424633))) (node (node (node (lf 647185) (lf 119856968712216) (lf 647185) (lf 647185)) (lf 132503030833321) (lf 14966972615) (lf 140203706269886)) (node (lf 10330428900450345598984) (lf 101717107974313) (lf 990912328639266970) (lf 3375401)) (node (lf 14966841503) (lf 69823216672799) (lf 59930564976683) (lf 3359063)) (node (lf 1400875) (lf 1477224663142154308) (lf 62129856946257) (lf 3408255))) (node (node (node (lf 663569) (lf 102266661453876) (lf 663569) (lf 663569)) (lf 1532083) (lf 1080978823225868432) (lf 3416479)) (node (lf 10404224882845128286226) (lf 16711622825) (lf 778271) (lf 3375413)) (node (lf 1017911383730471076) (lf 140200551866527) (lf 893035) (lf 3514795)) (node (lf 4094009387) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 15704342533)))) (node (node (node (node (lf 565253) (lf 11274616849) (lf 565253) (lf 565253)) (lf 4228259887) (lf 6241755205) (lf 141303956054201)) (node (node (lf 117110136316053) (lf 131953878499386) (lf 117110136316053) (lf 117110136316053)) (lf 34638441930775) (lf 6376022039) (lf 3326223)) (node (lf 14832345243) (lf 855787295844221082) (lf 193520355475488) (lf 3277117)) (node (lf 100617059377319) (lf 5570601027) (lf 62129856929871) (lf 3408241))) (node (node (node (lf 368645) (lf 16107044881) (lf 368645) (lf 368645)) (lf 8781505959783715651750) (lf 7449747535) (lf 69826438225983)) (node (node (lf 12215107735) (lf 136354072559706) (lf 12215107735) (lf 12215107735)) (lf 31339772813337) (lf 12765570287955625000986) (lf 3277083)) (node (lf 6375596055) (lf 103916399665325) (lf 196819963920422) (lf 3490121)) (node (lf 128104984289447) (lf 4899528771) (lf 132507192090831) (lf 3539321))) (node (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466419) (lf 5436465225) (lf 17249018097)) (node (lf 119307817394325) (lf 12416639129) (lf 6241869853) (lf 3506473)) (node (lf 10625473221738958618640) (lf 12819325103) (lf 1630363545428901930) (lf 3490135)) (node (lf 102816082665643) (lf 1477224663142137864) (lf 1657386792661942320) (lf 3539327))) (node (node (node (lf 1712273) (lf 128654940913716) (lf 1712273) (lf 1712273)) (lf 33538661834789) (lf 679955) (lf 3547567)) (node (lf 120409073901723) (lf 33539064487979) (lf 8523604059) (lf 3506485)) (node (lf 3557105701) (lf 17248542909) (lf 925805) (lf 3457381)) (node (lf 7315267629) (lf 58829979639883) (lf 9445818464106941382832) (lf 139271)))) (node (node (node (node (lf 581639) (lf 12214255633) (lf 581639) (lf 581639)) (lf 7449468971) (lf 13758980293) (lf 140754200232120)) (node (node (lf 116560313417877) (lf 119860189937736) (lf 116560313417877) (lf 116560313417877)) (lf 11437260579666835947542) (lf 188022797254678) (lf 3277077)) (node (lf 12684861589) (lf 1548349) (lf 1925347) (lf 3350935)) (node (lf 26940786663461) (lf 1613893) (lf 7584210991) (lf 3359091))) (node (node (node (lf 9887797121271134814212) (lf 17046683665) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11215841098488869093392) (lf 7449731143) (lf 141304358887647)) (node (node (lf 31337759301653) (lf 139653681234026) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136281) (lf 122610379350219) (lf 3277089)) (node (lf 10805829783) (lf 851282596235411612) (lf 132506789159081) (lf 3244363)) (node (lf 128105521160357) (lf 598087) (lf 140203773485263) (lf 3391869))) (node (node (node (lf 1433759) (lf 109962437656616) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 7583965257) (lf 3195139)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 121510733455517) (lf 3244331)) (node (lf 1368229) (lf 12819292319) (lf 1071986469458690250) (lf 3440987)) (node (lf 129205167038635) (lf 119310502109321) (lf 132507192107185) (lf 10200743941))) (node (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782356) (lf 14631469267) (lf 3227913)) (node (lf 2214830107) (lf 34638576115739) (lf 8523603999) (lf 3424567)) (node (lf 12148088997) (lf 17248526521) (lf 7584194605) (lf 3408231)) (node (lf 11879686315) (lf 12175328519691929477186) (lf 1859795) (lf 12080021511)))) (node (node (node (node (lf 79791760533807327459983364) (lf 13422362641) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 14832738501) (lf 7315628093)) (node (node (lf 30238650343447) (lf 139651399532616) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 119311307448473) (lf 3277079)) (node (lf 2214846491) (lf 4094124077) (lf 23891312676) (lf 3195205)) (node (lf 26940786647049) (lf 11953832472922519257092) (lf 7449960527) (lf 3506547))) (node (node (node (lf 1417373) (lf 100065759117336) (lf 1417373) (lf 1417373)) (lf 11879702697) (lf 14966989007) (lf 140754603065534)) (node (lf 18143619751945) (lf 66524279021593) (lf 122610245001371) (lf 3162407)) (node (lf 12819095707) (lf 69823216705591) (lf 131957033337000) (lf 3359055)) (node (lf 8560081976655523119240) (lf 1687751) (lf 1080995317913600174) (lf 3506557))) (node (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 132505178579145) (lf 3285391)) (node (lf 1269787) (lf 101716973658265) (lf 8523604059) (lf 3211569)) (node (lf 1466535) (lf 105015911309487) (lf 1071985919098699946) (lf 3408225)) (node (lf 15772115115) (lf 7969930299079227113608) (lf 132507057856721) (lf 12482723845))) (node (node (node (lf 5570256915) (lf 128655075131446) (lf 5570256915) (lf 5570256915)) (lf 103916265447573) (lf 119311307415701) (lf 3260685)) (node (lf 4093911069) (lf 11584825526706189451290) (lf 122610177917086) (lf 3178809)) (node (lf 1368103) (lf 855787295642878112) (lf 132507057873069) (lf 3539303)) (node (lf 12685025453) (lf 129207314800843) (lf 2039929) (lf 1736711))))) (node (node (node (node (node (lf 73733) (lf 17046683655) (lf 73733) (lf 73733)) (lf 1433647) (lf 7315497035) (lf 25233924152)) (node (node (lf 10182836931262867980292) (lf 14228602938) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846776247694688404) (lf 990909030104334484) (lf 3244303)) (node (lf 10805813403) (lf 103916399583387) (lf 6376103969) (lf 3391803)) (node (lf 10846928735012546469894) (lf 1153024871049330848) (lf 1957999) (lf 3285391))) (node (node (node (lf 109962438246537) (lf 14630920282) (lf 109962438246537) (lf 109962438246537)) (lf 16040452267) (lf 5436465227) (lf 208914457788476)) (node (node (lf 84022336846697872777953286) (lf 17047388286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855784546461073558) (lf 1794139) (lf 3490073)) (node (lf 4228112411) (lf 12685107381) (lf 24025874470) (lf 3408201)) (node (lf 10920724719606218145800) (lf 14228750533) (lf 8523735087) (lf 3449251))) (node (node (node (lf 385055) (lf 128653061865496) (lf 385055) (lf 385055)) (lf 16174686381) (lf 16040845519) (lf 141304358969585)) (node (lf 10330428900450345582600) (lf 101717107974297) (lf 999919527894007962) (lf 3408169)) (node (lf 1318945) (lf 11732412989545260630046) (lf 1630363545496281162) (lf 3408215)) (node (lf 58827831894059) (lf 12101424440460528091144) (lf 62129856716849) (lf 3441023))) (node (node (node (lf 1187977) (lf 109963242962996) (lf 1187977) (lf 1187977)) (lf 1482805) (lf 1728595) (lf 3449251)) (node (lf 10404368998033204142098) (lf 16711622809) (lf 8523604047) (lf 3391797)) (node (lf 1351717) (lf 9371806279240076607646) (lf 7315742765) (lf 3375461)) (node (lf 7315234859) (lf 1663051) (lf 9445818464107210014896) (lf 16107044869)))) (node (node (node (node (lf 73735) (lf 11275477032) (lf 73735) (lf 73735)) (lf 7449485359) (lf 7315497029) (lf 136904835801273)) (node (node (lf 117110136348821) (lf 136351925076026) (lf 117110136348821) (lf 117110136348821)) (lf 31339772698647) (lf 5570617367) (lf 3178773)) (node (lf 10805813397) (lf 855787295844155546) (lf 1585318752055590944) (lf 3162431)) (node (lf 12282355879) (lf 5033746499) (lf 62129856929839) (lf 3441009))) (node (node (node (lf 630789) (lf 16107315312) (lf 630789) (lf 630789)) (lf 1450033) (lf 5302214727) (lf 210015244632158)) (node (node (lf 1253401) (lf 139652607492186) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 12765570287955624935450) (lf 3522847)) (node (lf 6375858207) (lf 103916399665309) (lf 196819963920422) (lf 3539273)) (node (lf 101716168335497) (lf 4899528771) (lf 132507192090799) (lf 3187075))) (node (node (node (lf 1302673) (lf 98967321215016) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 7583965263) (lf 141304291852528)) (node (lf 119309428007061) (lf 16711622839) (lf 761933) (lf 3522857)) (node (lf 10805829785) (lf 12819325087) (lf 131407546245323) (lf 3539287)) (node (lf 129204361732267) (lf 128106595147973) (lf 1657386792527724592) (lf 57349))) (node (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 33538930286629) (lf 6107586627) (lf 3383707)) (node (lf 102265185861787) (lf 33539064487963) (lf 6376087583) (lf 3522869)) (node (lf 3557138469) (lf 12819308721) (lf 7584194637) (lf 3506533)) (node (lf 4094009381) (lf 58829979607107) (lf 9445818463007429755056) (lf 1187847)))) (node (node (node (node (lf 1122313) (lf 12215001142) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 15906480331) (lf 136904768684216)) (node (node (lf 1237015) (lf 128656283091016) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 188021991850006) (lf 3162391)) (node (lf 14832607389) (lf 33539064504365) (lf 7315431461) (lf 3547567)) (node (lf 31338833174565) (lf 4899512387) (lf 69826572574799) (lf 3391859))) (node (node (node (lf 1286289) (lf 17046839422) (lf 1286289) (lf 1286289)) (lf 11216124826914795126800) (lf 7449862223) (lf 141304358756543)) (node (node (lf 18143619768329) (lf 136355548954736) (lf 18143619768329) (lf 18143619768329)) (lf 31339638497305) (lf 122610379350171) (lf 3293473)) (node (lf 12819112095) (lf 1564735) (lf 136904835670185) (lf 3260747)) (node (lf 128104984289417) (lf 581699) (lf 140203773485231) (lf 3416479))) (node (node (node (lf 1695903) (lf 14228455464) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 101553901283135817486237712) (lf 3219847)) (node (lf 7969822186296669536392) (lf 12416622761) (lf 121510263619740) (lf 3260715)) (node (lf 1400997) (lf 17114325175) (lf 1071986469458690218) (lf 3490139)) (node (lf 12550791339) (lf 128106595131529) (lf 141303419363561) (lf 11274616837))) (node (node (node (lf 3422740499) (lf 109963377180726) (lf 3422740499) (lf 3422740499)) (lf 11363446580124630417428) (lf 117112149942421) (lf 3178765)) (node (lf 1946378261) (lf 32439015923739) (lf 140202699612367) (lf 3473719)) (node (lf 12148121765) (lf 17248526513) (lf 893005) (lf 3424615)) (node (lf 11611234469) (lf 120410416455883) (lf 1859763) (lf 12214255623)))) (node (node (node (node (lf 79791760605864921497911300) (lf 13422960712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 15906480325) (lf 25502253148)) (node (node (lf 2080579607) (lf 14631469146) (lf 2080579607) (lf 2080579607)) (lf 855785096552530086) (lf 136903762026649) (lf 3375385)) (node (lf 2214846487) (lf 4094124061) (lf 195720318058532) (lf 3227973)) (node (lf 89462576903014139050622984) (lf 117111747322053) (lf 7449960495) (lf 3252619))) (node (node (node (lf 1679517) (lf 102264782405656) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 16040730831) (lf 140754602934462)) (node (lf 10330320810210796666888) (lf 11511025036863824265240) (lf 999920078253867210) (lf 3211559)) (node (lf 14966579355) (lf 69823216705583) (lf 136355079848104) (lf 3178833)) (node (lf 8560118005452542083208) (lf 1646665) (lf 1144046262788145326) (lf 3539325))) (node (node (node (lf 139273) (lf 136350717116456) (lf 139273) (lf 139273)) (lf 1482931) (lf 941365585509941392) (lf 3318163)) (node (lf 50029859676187) (lf 136901614280873) (lf 6376087583) (lf 3244337)) (node (lf 1859751) (lf 105015911309471) (lf 1941613) (lf 3440993)) (node (lf 1417261) (lf 8560226109437932765320) (lf 141303419347121) (lf 13422362629))) (node (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 121510330671253) (lf 3293453)) (node (lf 6241394717) (lf 11584834533905444192282) (lf 139652943790238) (lf 3211577)) (node (lf 30239724216359) (lf 1153025970829459632) (lf 131957302051020) (lf 3359083)) (node (lf 12684992677) (lf 119860593524939) (lf 3080313) (lf 14630469639))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee4270844f0871 0x22f604684848873 0x1e8245fc2d101b1 0x17cc30087950f86) (w 0x230e33387b89183 0x1a1402648c58c3e 0x1a12464c657118f 0x1402686550f62)) (q (w 0x18c2466c1851197 0xc9c18648cf867a 0x13dc25f48d184ba 0x198c3a148d387fa) (w 0x235e3b9852491ab 0x17fa46cc66f076a 0x1bc246dc66f0f42 0xa4c3d088dd8f86))) (q (q (w 0x1ebc33b48df8c0a 0x238600280350ca2 0x149a471c6510009 0x195c33c48e58b12) (w 0x1a14474c03511cf 0x80c20b804291d7 0x235a476c5570aba 0x13dc02d48d78cde)) (q (w 0x60c14948ef89f2 0x23ce050829491e3 0x14643b6c6690ed9 0x51426048f58f52) (w 0x1e4c3bc48f7861a 0x149c47dc6f711f3 0x28c46648fd8526 0x1edc3d148ff814a)))) (q (q (q (w 0x1302481c7691203 0x1312182c5f9060a 0x191c31d4905882e 0x1dfe3e1877e920f) (w 0x15942a349098f66 0x24362b085489217 0x1c6a487c1dd0ab9 0x722488c7310f5e)) (q (w 0xcc402142098412 0x15cc2ba80349227 0x245e3e18772922b 0x2466128831b04e5) (w 0x72435687870dad 0xb4015800101ca 0xee42ce85249237 0xf2421483cc923b))) (q (q (w 0x19bc3b9891c923f 0x2c00482710dca 0xb2415149218172 0x181c3f4492384b6) (w 0x19bc3d089259246 0x2843ed891d0ee6 0x1340e589210fb2 0x195c32e86850dae)) (q (w 0x1f443e786ab0d5a 0x5f405c8097005a 0x240437346d78422 0x2413889018c0a) (w 0x24943ec49218016 0x2437287a104e2 0xee424942718016 0xf22275c46909d6))))) (q (q (q (q (w 0x249e3ef8925876a 0x24a633787950be5 0x2843ed846904e2 0xac00086d701ce) (w 0xbdc0be80b9012e 0x494108891b05e2 0x1d243d387c685e3 0x124c21b852485ef)) (q (w 0x1ea430346d78772 0x19ac396491b8cd2 0x24b63b4851c9257 0x246e0d4891b0d95) (w 0x24be19b82cf0549 0x9da498c2cf0c29 0x944499c00b0012 0x164c1fa8438926b))) (q (q (w 0x1b6c39b8237123a 0x1aa435686530cba 0x1d143b984eb01ce 0x1f4400180010e7a) (w 0x494017802d0056 0x1e8430340038416 0xe001866f005b 0xa9c017c24d0be5)) (q (w 0x148c31787eb06ae 0x11a40be84db0926 0x19bc3a287950f82 0x1aac30380e70f42) (w 0xc02686850cae 0xac3e880010f9e 0x1f6c05c8125012e 0x16a001c20b0142)))) (q (q (q (w 0xd763e9835f06ba 0x2c00380031235 0xd4c02d40038172 0x1f4c16782a506aa) (w 0xd74153435f884a 0x19bc382435d84c2 0x9c421cc2f907eb 0x1aac07282510636)) (q (w 0xd7c02686850cae 0xac3e880010f9e 0x24bc10589230fb2 0x1f62138c17d0fb6) (w 0x18c21afc923126a 0x1a143f5804d0432 0x109432b833706c2 0x9841ae86ab054e))) (q (q (w 0x1b9c1af87dd01ca 0x1b1c33786650f82 0x1fa413881a90d8a 0x1f3c05087db0006) (w 0x1f4400580070002 0x2e409280970056 0x184a001c2f102fa 0x1e7c3604271859e)) (q (w 0xd76332892c85e3 0x2c302835f8f46 0xecc292465d801a 0x1cf626586228e6f) (w 0x1e563d287a70f1d 0x149448dc9170f41 0x24b63e187c0923b 0x181c318892f8f42)))))) (q (q (q (q (q (w 0x1baa49bc591126b 0xb7c30b49398eda 0x96c16282a29277 0x1edc3738276927b) (w 0x2c00486050f46 0x25064978602927f 0x7024a1c7a30c05 0x1bba4a2c2e50492)) (q (w 0x13ac02646ef8cda 0x196c355868701ce 0x61c35f86c10cae 0x1c143a282f90422) (w 0x1f3c13d86e50cde 0x1f4400580090002 0xcdc3ee831b0056 0xa943ec824d04c2))) (q (q (w 0x1fa416989230546 0x1f6c3eb817d0cba 0x19bc3e0863089d7 0xc05084ea8d7f) (w 0xe05c8125012e 0xa82275c249070d 0x18ca4a3c25b0586 0xd44468494989ba)) (q (w 0x253632486129297 0x6924a7c2db0c25 0xb9430b49518d8a 0x19943da862292a7) (w 0x1edc3da49558996 0x188c4acc7a312af 0xb94309495b8c0e 0x257e0d287d692bb)))) (q (q (q (w 0xa824b0c6690d95 0x149a4b1c25b0592 0x259e3d4896591f2 0x1f5a4b4c2610541) (w 0x9241c2419f833e 0xc6c128892092d7 0x18ca490c9470fb2 0xc324b6c603125e)) (q (w 0x984150896f86ea 0x1f6c06e89210fba 0xb2c117819e9243 0x9ec18a83810706) (w 0x1b2c49089470fb2 0x1ea433286690dce 0x2400386030f46 0x67a490c7db0016))) (q (q (w 0x98c150419f835a 0x1fa44b8c2cf035b 0x25b2490c7db1242 0x15b428d496d89c6) (w 0x19343f3800b12e7 0x25de24d892692eb 0x3400386150fc2 0x1c943b3897512f3)) (q (w 0xb3c31987c10cde 0x1fac271896d0fd2 0x51c490833706ae 0x2e400180a10fb6) (w 0x1ec43554003812e 0x248602680e70d0a 0x25b631984370c61 0x180249dc5371275))))) (q (q (q (q (w 0x25ee33389758f4a 0x1e92354c7af0d51 0x166c297497d8cce 0x25fe29886108a5f) (w 0x1eac4c0c7650d4d 0x1da24c1c603018e 0x250431749858f6e 0x26263db86e6930f)) (q (w 0x257a4c5c2db0c29 0x257e00580070a6e 0x14444c6c42d0c5d 0xb2430a498f89ce) (w 0x264e333875e9323 0x31c13d89890d41 0x1a860058009000e 0x18bc4cac92d0eb5))) (q (q (w 0x240038982932f 0x266646d87c09307 0x13cc276820f1241 0x43e786330c62) (w 0x18ca490c02b0fa2 0x19243f5899b89c6 0x184c4af8926933b 0x1c49182c902fa)) (q (w 0x169c026495f801a 0x39c35586570d0a 0x18cc31884f309da 0xac3e880010f9e) (w 0xae1a589688003 0x1a7c33787c10001 0x60038009018e 0x8bc0be819f0c25)))) (q (q (q (w 0xb3c1ab837f054a 0x1a8418a80010fd6 0x1cac4ce895f0fb2 0x19bc33487c10d96) (w 0x1c063869f0d4a 0x149a000c00b0012 0x15b4290419f8b22 0x18cc3e0866f0ece)) (q (w 0x2c32687e709c6 0x14dc49346a1801a 0x24a352c00d000e 0xa04142833312ee) (w 0x1aae006800702aa 0x1c9412d89231322 0x1f5c35286128d97 0x1c9436587d9056e))) (q (q (w 0x14aa3e7c2a9015e 0x14dc3ef8927876a 0x24840d1495f82fa 0x1aac396866b0d9a) (w 0x1f5c0be800b000e 0x248c4c8861312be 0x2486092809704b6 0xed44b4c5910a49)) (q (w 0x14dc29987df0fce 0xadc3eb89778c26 0x1dcc3e089210fb2 0x2bc35087cf0cde) (w 0x2843ed80010552 0x248604b81250006 0xadc309895f0fad 0xa9433787d90ee6))))))) (q (q (q (q (q (q (w 0x19241ab87cf12c6 0x415489210fd6 0x1f6c0018125012e 0x230c37440018142) (w 0x419b89709243 0x605087db012e 0x24f24afc357128d 0xaec3eb87d90316)) (q (w 0x147249ec983057a 0x1da44c1c00d0016 0x26462ff87a30cca 0x1f6c000893d0fd1) (w 0x600180970142 0x1f0433787670a39 0x248431140038c62 0x26764968766927b))) (q (q (w 0x18ba364c7a70d91 0x19b4367499f8b4a 0x19bc3b9852a8cdb 0x1442016c02d0d9f) (w 0x11541e649a189b2 0x26962b6861e9347 0x6ac33789510fad 0x5f431982810f82)) (q (w 0x248c12d833706da 0xb3c0058007128e 0x155a4a8c6490fd6 0xa843f289a78bee) (w 0x7142c3858b0abe 0xbf43178621066e 0x1c143e087b905f6 0x1b94374866f0cce)))) (q (q (q (w 0x2c128831b1232 0x1f644a886168e0b 0xac27187dd0e0a 0x193416787eb0fce) (w 0x1a824a8c7db0c92 0x1c143ec8947066e 0x1fac3f387dd09c6 0x1834324864d0056)) (q (w 0x1f6a350c7db12a2 0x136c25647059262 0x1cb4355495188d2 0x1f5c0d286cd0cd6) (w 0x19bc3f5877312ee 0x96c365835702fa 0x2bc00589471246 0x1a8438282cf000e))) (q (q (w 0x2843ed80970002 0x1b2e18d82fa8d57 0x1b9c332872712f1 0x944005800904ee) (w 0x1f64167802b0fba 0x1f6c00086a10d56 0x18ba000c0970142 0x138c2c88983133a)) (q (w 0x192432687eb0fce 0x1aae19b899a8d43 0x1f044b183570fd6 0x435087cf0cde) (w 0x1c1604b80a10fb6 0x184c352835d0e4d 0xadc3eb800d0016 0xaa435087050fb2))))) (q (q (q (q (w 0x198c34640018002 0x9241be435d809a 0xc9c140466385ae 0x1c4d146a184ba) (w 0xb5c27546a5801a 0x1c1616b896a89d7 0x1ac2396c42b1319 0x18823e7c6970f5e)) (q (w 0xed429249778ada 0x1a243c3871092f3 0x263602683470e23 0x600089910fd1) (w 0x1d124c8c9170ecd 0x1e9c3a449a38f86 0x26a617b84928e93 0x26ae1da84e31336))) (q (q (w 0x266a4d6c7b70d8d 0x241a4d7c66f0f82 0x24b43d949b18b56 0x18524dac61f1367) (w 0xb8430949b78552 0x26ee17086149373 0x249600680071249 0x266a4dec5650fc9)) (q (w 0x1ea42ff49bf867a 0x1caa4e0c72b0cd2 0x25f42ff49c38f26 0x271e4cc8632938b) (w 0x1e8c2ff49c989c6 0x17fa4e6c6651397 0x26b437349cf9206 0x27461ab863e935b)))) (q (q (q (w 0x190e1ac85b30c85 0x17ba4e9c019018d 0xe401d806d0b06 0x275e20e83a693ab) (w 0xa7a1d0c41d0741 0x11cc26049d98596 0x55414e828493b7 0x277620a83a6853b)) (q (w 0x1ed2398c7af0e61 0x278630f89df939a 0x14644f1c8c50ed5 0x205c1ab838493cb) (w 0x27a62b2861e93cf 0x124a4f5c6650f6a 0x194c47149ed876a 0x2326464867891c7))) (q (q (w 0xe0a4f7c9cf0a31 0x23143d249f186a2 0x20bc3018563118b 0xe0c1be864b0552) (w 0x180a4f9c06b00d2 0x17fc41949f58576 0x27e633b803493ef 0x149a4fdc2511035)) (q (w 0xef41ef49fd82fa 0x19c029853513ff 0x1bdc14b4a0180da 0x1de412780a10cd2) (w 0xb7c29488171026 0x161c0be82a905a6 0x17b40de81c3076a 0x19c24f85331016)))))) (q (q (q (q (q (w 0xa1a294c06d00d6 0x160c2f5466988f6 0xe44bc8a038b0e 0x2816036806b0076) (w 0x18143d0866f0ee6 0x207c41185291066 0x281e0b383951402 0x18f2504c17d124d)) (q (w 0xe45014a0b86ae 0x280e036806b0076 0x149c46dc8db0ee5 0x6e40be8a03141b) (w 0x14a44198a070552 0xe54500881f1046 0x59c03580670a32 0x20c13a45298ed2))) (q (q (w 0x181446c87a09403 0x2366419881f0552 0x1ac03482af13cd 0x281e0be8a0c9407) (w 0x14d441988d90372 0x17ac2f785870a66 0x1ac03385290abe 0x20da294c16700da)) (q (w 0x1dcc293859b0c96 0x20cc2ff87a10cde 0x6e40e1817d0c12 0xb5c46cc06b00ce) (w 0x101c1f84a0d9056 0x724238854d0a92 0x61c129833d0be6 0x1b4c39986c1000a)))) (q (q (q (w 0x1a1c32b865b0caa 0x85c097804d0d0a 0xebc1d9862f0c62 0x5f40de8535103e) (w 0x19c02e85270a4a 0x1e043f787d300d6 0x20dc2cd81930f2e 0x2834409816f0c96)) (q (w 0x1e8433787730f82 0x236430688330bfe 0xebe0b3882b0a52 0x82c02e86dd0469) (w 0x195c38e839c880f 0xe2420483c1080e 0x149c29285c90b96 0x19bc33387730f1e))) (q (q (w 0x1f4c2ff87a10f4a 0x14dc4ff44078326 0x14a6036806700a6 0x11542e488d70f15) (w 0x207c32dc3b50caf 0xe72294c3950a52 0x101a32fc65f0e42 0x199c3c785cb03d2)) (q (w 0x14a441985ff0f4a 0x15842c487690a32 0xebe41583af105e 0x21a203c0a1052d) (w 0x28424b45298d1e 0x1c8618a86208d83 0x191246cc8eb0099 0x171e2c385c71342))))) (q (q (q (q (w 0x146232ac7b10ca9 0x159428c48eb8ac2 0x28363e3863093ff 0x188412683150501) (w 0x9542f94a0f8be6 0xd4268861e9423 0x1432886530cee 0x1fbc3e9805d08da)) (q (w 0xe6c1cb82db141e 0x5ac3da879702ce 0xebc407816d1026 0x126c4114a0f8a2e) (w 0x283e507881f1427 0x20aa50ac5650c41 0x1f0c34f4a1793fe 0x285a50cc0c50de2))) (q (q (w 0x205a507c769141e 0x60c2954a178586 0x13241ca84869437 0x287e50a882a943b) (w 0xa14068825b0159 0x1a4033804f011a 0xc543da8a1e81a3 0xa5c0cc80c2943f)) (q (w 0x96c03f88170142 0x287c1408289049a 0x19bc33586f10d4e 0xaf430287a10f56) (w 0x204c0b380d11016 0x20cc1d7880f02da 0x20da068c823141e 0x1254271850713e6)))) (q (q (q (w 0xa5c14c85f1066e 0x3040cc82c3102e 0xf224f9c2a90186 0x146250fc397075a) (w 0x28450b4a218736 0x204c415807f13e6 0x19bc3a286f102da 0x1eac33586a70f42)) (q (w 0x203c06882a90c0a 0x285e5078833075e 0x31432980fb0a51 0x144f981990ca2) (w 0x11ac23680a1052e 0x93412d802f102e 0x1fbc3e98a17050e 0x204c3cb81671056))) (q (q (w 0x19bc3a286f102da 0x1eac33586a70f42 0x203c06882a90c0a 0xbe5078833075e) (w 0x204c01782d91015 0xebc40780d102da 0x189c2338a1c805f 0x206c2b28a110a32)) (q (w 0x9f41618327102e 0x208c068802f062a 0xebc407816d1026 0x20ac3b487970f6a) (w 0x34615e8606805f 0x149a0ccc2c3070d 0x2734017427d8b36 0x14a622a85ce875f)))))))) (q (q (q (q (q (q (q (w 0xa02335c4550b91 0xc544e6c2c904b6 0x230e461876a93e7 0x5f429988e5105d) (w 0x1ac03381b90386 0x285e0ca85ca941f 0x159440785890a4e 0xd5c0c18816943b)) (q (w 0x17ac2c385c10a4e 0x14c0288a1d105e 0x1dd4415806d00d6 0x203c01786650f1a) (w 0x17061d788330c12 0x202a50ec2550529 0x160c2e04a238142 0xec01c8609070a))) (q (q (w 0x20cc507806b00d2 0xbc3328775075e 0x18ba2e0c82b02ce 0x28962c58a0f89c6) (w 0x20dc512864d105d 0x1f142e086130c92 0xbc33283af1066 0x5b4409402f9056)) (q (w 0xbc17282db101e 0x2852017c3af1066 0x283c41b43af9186 0x1dac28d45c18b0e) (w 0x28a63dc8a278cce 0xed4515c59b0a49 0x28be3b3851a945b 0x20aa518c401098d)))) (q (q (q (w 0x1da428d4a338aca 0x28d630187a30cca 0x19da51bc9cf0a35 0x28e601a83f10e62) (w 0x144251dc58712f1 0x13640268a3d8292 0x19dc329863b0d06 0x16342c58035106e)) (q (w 0x172410781eb0b0e 0x281441784550a52 0x20ac3f787d300ba 0x194e32488368b1b) (w 0x281622a85c90b16 0x20bc2f486470b81 0x207c2c68609140a 0x41426788230936))) (q (q (w 0x1e343dc8a150c3e 0x199c3b987c10eba 0x1da43b5866f0cca 0x1b4035851b0ece) (w 0xbc01d80390b06 0xb7c309458d9056 0x28dc2c688328b83 0x20ca502c02f1466)) (q (w 0x1594411849f146e 0xbc4158a051016 0x13642c3863a940b 0x127c2c6880a947f) (w 0x1636411882b0ac2 0x1d9c520c5650a35 0xed429287730cde 0x1b403585eb0b0e))))) (q (q (q (q (w 0xec01c86470b06 0x160e40f802f1056 0x160e2c1858d105d 0x1d9c33787731459) (w 0x160c41b8a330a36 0x160e40f882b005e 0x160a2c6c58b0c5d 0x5642fd45839426)) (q (w 0x28b626d850a9427 0x28424a4a3388aa 0x29164d187a09487 0x1d14337875b0a19) (w 0x292616d8812948f 0x188a525c16d0a39 0x264c3d24a4d862a 0xaa415a89e69327))) (q (q (w 0x1e5a4f3c06b00d2 0x1be2527c7470f6e 0x1dda37cc74d0eca 0x294e3e38a518f4e) (w 0x1f1c52ac7a70de9 0x2966172880e94af 0x149a52dc4550a15 0x264c2ff4a5d8306)) (q (w 0x1462530ca5b14bf 0x1f1c3174a638abe 0x18ba532c7770cce 0x26643174a678b22) (w 0x29ae0b6851a94d3 0x18f2536c3950909 0x1fc5364a6f8b0e 0x29c619b863c94db)))) (q (q (q (w 0x243a539c2610615 0x1ed44d2490f8a2a 0x255c3ae4a758cca 0x29e6286862314ef) (w 0x1ac2f5855f14d5 0xd2c40d4a7b80da 0x29fe2c88a6894fb 0x256a4bdc97b0f71)) (q (w 0x23143004a818636 0x2a164d9862e9507 0x157c2c38a878c3e 0x188a544c5ef0bda) (w 0xc543198a8b9366 0x1a41c28387066e 0x23406d4a8d80d6 0x2a463e1878a951f))) (q (q (w 0x5b43df86ef04e5 0x203c54ac6231527 0xcdc1c182e5062a 0xaa403580690c66) (w 0x286c4074a97849e 0x187c2b6882f0a66 0x19bc33387b30eee 0x29223e0c7c10f8e)) (q (w 0x23123e0c7c1152e 0x2a663008a978ada 0x2a26036806b1511 0x207a54dca99105d) (w 0x13c2814a9d94c2 0x1ed430f4a9f80a6 0x256c4194aa18cca 0xe0c15482cf062a)))))) (q (q (q (q (q (w 0x1ac0348357070a 0x25ee154897a9547 0x2a9641585ab0bd5 0x284553c183052d) (w 0xb94173880f1016 0x25ec33788330de2 0xaa418a86230f66 0x1ac03483850706)) (q (w 0x2a8c40b8813049e 0xb9453d880e9553 0x25ec33388330ed6 0xc6c1c386270f72) (w 0x17ac40d83350abe 0x204c554863906a2 0x1ac0348039006e 0x287440d4a7b80da))) (q (q (w 0x19bc19b83510de2 0x180c18a87a10706 0x202c4bd80a10c46 0xaa416d82d91066) (w 0x249a4bdc06b00d2 0x14c4407881f0306 0x1e8c2ff88330a66 0x1ed433786650ee6)) (q (w 0x17ac2af86250f66 0xe1c31c83150bda 0x205c53d897b070a 0x1b403580691546) (w 0x25ee4d1875a8c4b 0x231250ec06b13a9 0x1892462c5ff0abe 0x2a7c3258a9f0992)))) (q (q (q (w 0x29ee04b84948c4b 0x18dc526ca4d06f9 0x1ac03482a91406 0x19943da8a9f0992) (w 0x2a8e40985ff0f46 0x2a6a554c31b0c45 0x2a6e2648aa30c4a 0xb6406d849d1539)) (q (w 0x13240348067011a 0x1894417882309b2 0x18dc1c34a9d9536 0x18de035806906fa) (w 0x1a41ab82c31499 0xad454c4aa380d6 0x20bc54e880b0992 0x2a8c40b4a9d8c4a))) (q (q (w 0x1e9433387b9153a 0x2a7c2648a9b0bfe 0xd5c16783848ccf 0x2a6e324806b00d2) (w 0x20bc264856d0c51 0x93c54983150c4a 0xb9418a8813101e 0xe141c182a905b6)) (q (w 0x205c324806b00d2 0x2a7c33388331536 0xb9c51182949527 0x296c40f4a238552) (w 0x1d7451186150936 0x1ed433786650de2 0xb6c31b46658f66 0x188c40983150cdf))))) (q (q (q (q (w 0x206c12a86651552 0x1324549833706a2 0x1894417882309b2 0x20cc54d88170c92) (w 0x9ca312ca9f0cce 0x127c5474665927a 0x199e034806705c2 0x146a49ec56d0a31)) (q (w 0xe5428c4a238ac2 0x2a4e1ee881e951f 0x187a54ec9e91055 0x59c28e4a9f8ac6) (w 0x1d8e3b287629547 0x17ea555c59b14d1 0x1ad40a64aad84b6 0x2abe02686890f0e))) (q (q (w 0x2ac63c987790a49 0xed4559c4930e96 0x2ade3078384956b 0xed455cc91d0bfd) (w 0x2a5e54b85fe9577 0xa4a343c6870099 0xf1255ec29511fe 0x1e4255fc3b508aa)) (q (w 0xdb41404ac18f26 0x2b162648a969587 0xf8a497c92f0c5d 0x1b40338053077a) (w 0x2b2647c874a958f 0x3ba53aca750ee9 0xe0a565c04f006e 0x15b42e44acd866e)))) (q (q (q (w 0x2b46325863a959f 0x1bea54ec5ab1539 0x3f428646fb8e2e 0x161c566863095a7) (w 0x188c2af83150bd6 0x1e9c3da87c70c3e 0x1a43d187a50f6e 0x1ca2566c06d00d6)) (q (w 0x19344c54ad58f4e 0x2b66324861495af 0x1f2256dc6490c7d 0x1e9c3514ab19562) (w 0x1d943e5862e8d47 0x1e9c3b54add8e9a 0x28a6514861e95bf 0x17ea570c1c1101d))) (q (q (w 0x2a843c64ae384c2 0x18ec41b4ae58b92 0x2b82573c5870b22 0xf2c295801902fa) (w 0x1ee43d387290eee 0x19c3068609134a 0x29d4292460d80d6 0xed43068ae70e53)) (q (w 0x126c405881f08aa 0x208c31284c9093e 0x29d626489a48c1b 0x19c1d583b51525) (w 0x1ed453a4a9380da 0x29d629287750f6e 0x29d4549839513c9 0x1836264860d0ada))))))) (q (q (q (q (q (q (w 0x2b9a53ac17d0a55 0x189430685910ca6 0x205c1da87c08c1b 0x2a3429882cf103e) (w 0x20dc32684e30bda 0x1b40358587120e 0x2b862af861e8f83 0x283c41b8a9d120d)) (q (w 0x1edc3d387b50f8e 0x2b1a54ec7750eee 0x2a742924ae78a62 0x2b9c40f83b50f82) (w 0x183441786250992 0x241c2d589d48f83 0x2a224eac06b0c8e 0x275441b864d09c6))) (q (q (w 0x20dc2718a8c93ab 0x183c30485831362 0x189426487c113aa 0x9ca306c60d105e) (w 0xcdc32247c184a2 0x1a243c3869c93ab 0x1912544c04d014e 0x27844194a8d86a2)) (q (w 0x17cc5278492953b 0x14944c8851895d3 0x22b424d889495d7 0x24e649c827295db) (w 0x290a577c7af0d05 0x29aa508ca11149e 0x21d249cc16d1272 0x2572527c251049e)))) (q (q (q (w 0xd6431e4af18a66 0x16cc1b1863c95e7 0x23f60c188fc95eb 0x17ca57bc3c10a15) (w 0x14cc2e04af98f2e 0x106e20d845e8b83 0x2bee1aa80a90541 0xa1414081150125)) (q (w 0x16242b185c895fb 0x191c3084aff88aa 0xdd41b6829e9603 0x144421484929607) (w 0x13d43194b0589c2 0x188a584c345160f 0x1ee43af84d115a6 0x2c2e522849895a7))) (q (q (w 0xad40508b0d8c06 0x1344c78435029a 0x18bc10d875f068a 0x1ebc34187c70c66) (w 0x19f43c386b50cee 0xed458585fe961f 0x95419e82fa9617 0x1e9c3bb85269623)) (q (w 0x2c562c88a0e9627 0x2c5e157834b10f1 0x15fe2bf80410b01 0x1ea43c987791411) (w 0xc9c1be45818c0e 0x181e15482af10d2 0xc4c185810b11d9 0x5f404b82a49413))))) (q (q (q (q (w 0x2c6e4ab878c9633 0x2c7e2e58b1d8c42 0xb2c590c18b053d 0x11a444f4b2384c2) (w 0x2c9e2b688a2964b 0x14dc30c4b298c42 0x2a4654887729657 0xc544bb4b2d8b92)) (q (w 0x2cc622583dc965f 0x54a599c6a110d1 0xe7259ac133020e 0x25a42e484090712) (w 0x1dac3bb87910a32 0x1f1c3e487a70f26 0xeac5984b378b22 0x2ce60be81b89663))) (q (q (w 0x172c2938167045e 0x1da43c887790a36 0x1e8c3d487b70f26 0x9cc0b381ba9677) (w 0x8bc18a837e967b 0x16442b685cb0c42 0xc541bb8b3c967f 0x2d060ee830a967b)) (q (w 0x18ba5a1c4dd14d1 0x1c441a44b458b36 0x164c2ca8349809a 0x22942718a688e23) (w 0x21a25a4c591168f 0x7bc11a4b4b849e 0x18842e586df030a 0x1e443cf851b033e)))) (q (q (q (w 0x1c7c3b587770f6a 0x2cdc3d387b70f26 0x283c3e387c50f92 0x164441087e10ada) (w 0x2d360fb830a966f 0x18825a7c4a10c2d 0x18825a8c7b70f6a 0x9744344b539366)) (q (w 0x88c01a830b02de 0x227c3cf88ef0cf6 0xe7426884cb0e3e 0xedc26c84530a1a) (w 0x171c29586450b9e 0x6e459d817d0b0e 0x1e4441087e11046 0x1d7c3d487930ef2))) (q (q (w 0x59c28c87a50f4e 0x1edc3b4856d0a36 0xad406242238f46 0x5c01088430142) (w 0xdf40a382228b8f 0x2cee5a488a68447 0xdf40a385c70446 0x1a9c29a88a3077e)) (q (w 0x22942ff87ab0eca 0x2cbc59188790a6e 0x17fc3d187b70f6a 0x14dc29a88a51146) (w 0x229c59b88a2965f 0xefc0c986490c9a 0x228a5aacb2310f2 0x67a111c64b0446)))))) (q (q (q (q (q (w 0x17fc3d487930ef2 0x235422b4b5782fa 0x143402684cf0d1a 0x2c244cd821b0a22) (w 0x2d5c50784e3131e 0x171c0e08223114e 0x1d943af87c70d4e 0x17fc3d287ab0f4e)) (q (w 0xdf40a38b55114a 0x21e41df88210ffa 0x6ea111cb2f1646 0x9cc14b816702fa) (w 0x1ee43d386e90dea 0x15b405082ad0c42 0x19345a788a31086 0x1a365918879049e))) (q (q (w 0x8437ac0a11085 0x59c0be81c3052e 0x1b9c3788273167a 0x1e8c3d087b70f86) (w 0x1a3445286070bfe 0xc9c1bc8869049e 0x21e45978223062a 0x132c30f42239646)) (q (w 0x23bc46ac89f0d1b 0x15b42e585870c8a 0x1e8c3db87b51046 0x2cbe3d487930f22) (w 0x64c3248b37114d 0x2cde12488a3077e 0x8f41178b2f0c9d 0x22942ff82491146)))) (q (q (q (w 0x2c8c43c8223166e 0x2cbe0ad830a8447 0x14dc5a74b3782ba 0x2943888526967b) (w 0x2d3e14b819f0526 0x6e429a817d1146 0x1bc413981670386 0x1e4c3e186e70ef2)) (q (w 0x1e8c3d487a10f6e 0x2cf445282af0bfe 0xc541938869049e 0xbac41087fd06fe) (w 0x841118b2310f2 0x2d562508618967b 0x23fc24a4b578a6e 0x227c22783b708d2))) (q (q (w 0x23bc2e685270a4a 0x18f431f858709b2 0x20843f087fd1046 0x1e4c3bc87911676) (w 0x1e843e187450f52 0x2d5c59dc8a50bfe 0x8bc124823d1146 0x88c5918879167a)) (q (w 0x2d6629b8612967b 0xa5c2e381671671 0x1b9c37886a704e6 0x1eac3db87c30eca) (w 0x229430287a30f42 0x21a412782ad16b2 0xe1418a8327028e 0x210c050822306fe))))) (q (q (q (q (w 0x171e5918879167a 0x21e259ec22316b1 0x228c59e8b231676 0x171c1178249047a) (w 0x1ec438e42238446 0x1c7603f82748b8f 0x2cee106820b0525 0x19ec38fc79f0e3d)) (q (w 0xe3459ec035073a 0xc8c1908b5b899e 0x2d76310861f0a32 0x290a4d3c9a70615) (w 0x228c26c856d16ba 0x20843f0864b0c8a 0x18b4291849896bf 0x2842c38b5f114e))) (q (q (w 0xd447386dc96bf 0xc845b0c23511cf 0x172431084530646 0x192c451856d0b96) (w 0x229a5b1c8210fc2 0x85c5af8b63168e 0x64c0508297052a 0x93c1718843077e)) (q (w 0x1e8c3db87b50ed2 0x1bc43d487930f22 0x18043d087c30e8a 0x2c8c43c82d710d2) (w 0x88c15482e5114a 0x2d7e2658a9e968f 0x1ebc0628671003d 0x1446686510242)))) (q (q (q (w 0x1264235846d0772 0x1ff431f84d91486 0x194605088210fc2 0x8d4204865f0dc1) (w 0x1232fc5cb0b92 0x194414a46558caa 0x1bc43a286a7052e 0x1e843d587c30eca)) (q (w 0x194612780a10c0a 0x1ed43cb8b5d0be5 0x17fc3d187b70ed2 0x92429a85e70abe) (w 0x20843f085911146 0x197a353c587077e 0x1a9c453465f8712 0x64c1df82a90ca2))) (q (q (w 0x2c8c43c824f168e 0xb8c42182d710d2 0x24bc11182e5114a 0x1944453860509c6) (w 0x22944218869168e 0xaa417282e305ae 0x21e40c983bf0446 0x133c30f42239646)) (q (w 0x1a9e58e85c88ca3 0xab414b86f90931 0x228a37cc24f0142 0x1924453864d0b22) (w 0x1e4c3c88ace8f2f 0x11543cb8a0f0f92 0x192432688a71146 0x195a3cbc2231126))))))))) (q (q (q (q (q (q (q (q (w 0xed42b6863d0b0e 0x1ed43c58b3e8caf 0x1dd43b987b70f86 0xed432b88a712d2) (w 0x88c44985331146 0xe123b9c2e50f2e 0x1e5c4ae492f8272 0x132c44f47738ee6)) (q (w 0x25762b186208f2f 0x160411681db1142 0x8f41be8607062a 0x132c0a3889f11de) (w 0x191426c8a610a22 0x1edc3da84551046 0x1e943d3875f0f46 0x229411188930bfe))) (q (q (w 0x28ec59188790ee6 0x17fc3d487930ef2 0x1dcc45282231126 0x1edc3da89768b03) (w 0x1e9c15789748c0f 0x2c76234849292eb 0x16043274b3f89da 0x19fa5a3c5c30ee6)) (q (w 0xa5a33fc0350eb2 0xd225aeca430be2 0x144424c81490762 0x1394270834896c7) (w 0xa5414b821716c6 0x20843fe84550142 0x1d7c12782a905d6 0x1d1437887a50f4e)))) (q (q (q (w 0x21a44fa87a10f86 0x210c591887905ae 0x88c4498b4705c6 0x23621a4c773114a) (w 0xc8c13a47458686 0x232448a4b478106 0x1dcc5a483489193 0x86c10c82928693)) (q (w 0xc842678034922b 0x2d26310861f0646 0x2d8e26883230c45 0x2d962bb85790069) (w 0x1a143d886791692 0x1f843fe898f009a 0x1f1c584875f1042 0xabc48a87a50f4e))) (q (q (w 0x1e843e186f1049e 0x1e8c3db87b516c6 0x7c41394b678bfe 0x2da6267861d006a) (w 0xd45b5c1ef0a35 0x14445b284510c42 0x1f841938663028e 0x1e8c3db87b50ed2)) (q (w 0x138c5698b0f0ebe 0x1e943d388210ffa 0x229411188930bfe 0x229c59188790ee6) (w 0x1da61a488a30c96 0x2d240a38b691499 0x21a412782af16ce 0x138c5698b0f0ed2))))) (q (q (q (q (w 0x20843f087fd141e 0x1ed432588a70492 0x1f1c3d187b70dce 0x228c2ff87a50f4e) (w 0x21e43b988a50692 0x169402647699646 0x1f0c37887fd122a 0x1e9c3e38b090f42)) (q (w 0x1ebc341824f0f4a 0x1edc3da8b490cee 0x1f8441085ff0f46 0xd0c273804c949b) (w 0x1a0c52686310c5e 0x1ff45a486770f5e 0x1edc3da88210fc2 0x1e9c3e38b090f46))) (q (q (w 0x2d9233bc5ff0f4a 0x1a14341c7b10cf2 0x1f843fe8a4d809a 0x93c48a8b631042) (w 0x187405e8274961f 0x10b421a850b0796 0x1ed45b38b0f09ce 0x1cac3d187b70dce)) (q (w 0x1bc43af87a90f26 0x1f1c58487a10f86 0x93c2ff87a50f4e 0xd0c2738a4c8e57) (w 0x1ff439586310c5e 0x1f1c58488210fc2 0x1ed45b187a50f4e 0x19dc2ff87a30f6e)))) (q (q (q (w 0xb5c42188690cef 0x229c3b482a905c6 0x224c1a488a30c96 0x21e43b988a50446) (w 0x136432043499646 0x1d7c2e685110b0e 0x1e943c987a70f22 0x228c22a85ff0f52)) (q (w 0xe041178249028e 0x88c449832706fe 0x1cae3b988a50692 0xe1432081471341) (w 0x14a42e4822f0b0e 0x1c841bf476988aa 0xd243b488a30492 0x1e443d187b70f6a))) (q (q (w 0x1e9c3af87a90f26 0x21a415786010f4a 0x229459188790e56 0x1c8611188930ee6) (w 0x17ac26c844b0a21 0xe140a38a3b0c82 0x157c2c088a30492 0xd2411188930e42)) (q (w 0x1d7c3d487930ef2 0xabc30087a50f4e 0x2c8c43c872b10d2 0x25e22c0c773114a) (w 0x1e4c3bc834914de 0xb5c43489f50f52 0x229c2c082e31086 0x1dcc45282231126)))))) (q (q (q (q (q (w 0x8bc2c885cc8b03 0x16041a4832706fe 0x2c245b188c88e43 0x1da62c885808e57) (w 0x51c28884e70e55 0x17341178b3b070a 0x93c15787690b92 0x1ff422a872110d2)) (q (w 0x16041a488210fc2 0x1e443d187b70f6a 0x1f1c3af87a90f26 0x1f0c37887a50f4e) (w 0x88c44985ff0f42 0x2c8c43c8773114a 0x1c86577804c8de3 0x2d8c318898f0e89))) (q (q (w 0x188420181f11612 0x93c1578b6704e6 0xca40a388690086 0xe1418a83270656) (w 0x1bc4451824906fe 0x1ed4373875f0f8e 0x1e8c3d287b70f4e 0x1f843fe88230bfe)) (q (w 0xd2459188791042 0xd263b988a50b02 0x10a373c1030c45 0x1602378c57b0afa) (w 0x2c8c43c82a90cee 0xb8c42182d710d2 0x229411188930692 0x4fc18642238ee6)))) (q (q (q (w 0x16065a887a28693 0x2d242b585690069 0x13434287b10cf2 0xe0233bcb630b42) (w 0x1edc3c04679820e 0x1ba63d386e88d0b 0x180a395c02101b5 0x1e4c3c247458b02)) (q (w 0x7bc22a865e8ed3 0x6142e485190c42 0x67c2b6851b12d2 0xab4479465f8b22) (w 0x1ed43c8865e8ee7 0x1edc3c9876b0eee 0x1f1c3e287c90f4e 0x193445185910c62))) (q (q (w 0xcdc0c988210fc2 0xd2c43c8351114e 0xff4224465f8446 0x1e9c3e3899a8ef3) (w 0xcdc4e447818f4a 0x197c4528351114e 0x290c421465f8446 0xd4435588a68f0b)) (q (w 0x1e943d387c70446 0x17223dac8a50bfe 0x1e4428c89690782 0x1e9c3c9876b0eee) (w 0xcdc31887c70f92 0x88c1a888a70b22 0x2d6444947778ada 0x1dde32f82e50eee))))) (q (q (q (q (w 0x18040b38b171665 0x1e9c3b587a50a36 0x164419b856d141a 0x22941118351114e) (w 0x24da3b5c8a30eee 0x229c19b876b0552 0x1ddc452822306a2 0x10fc2f742239146)) (q (w 0x10f42f6443f8bce 0x14cc309476b888e 0xe1a111c2230cbe 0x88c3da465f82a2) (w 0x88c17287b48447 0x1dde1fe855a8447 0x10023c8c02101b1 0x1a459a4793882a))) (q (q (w 0x54e03481528f4b 0x92a0f0c1e10411 0x1b4230420980d6 0x117e036845e8497) (w 0x118a230c06d08c9 0x1b420d446380da 0x119616d86a08837 0x115a00fc007003d)) (q (w 0x1c00d445780ca 0x76003801c8037 0x61a1cec00d0739 0x4405341878026) (w 0x5c60058170814f 0x21a11ac0630469 0x2404240878012 0x536030814c810b)))) (q (q (q (w 0x280a11bc063046d 0x192c32147b58552 0x23261668afa8c87 0x25e249bc2e916ad) (w 0x98c14e498f8b12 0x268624d8ae6853b 0x23fa466c0131199 0x15b451448ff8022)) (q (w 0x1c462c887109393 0x1232cc6590009 0x19f401a40058cc2 0x19ee33d80348cc3) (w 0x13201ac6810069 0x1a2c026467d8d12 0x4c63578130809b 0x17ca1c9c7190725))) (q (q (w 0x1e642f946818f36 0x17ce3ce85f28d13 0x1d5a345c7650e99 0x1d941c946af8eca) (w 0x1c2e38b870a8727 0x1d42098c7170261 0x1edc38347178f86 0x1c663db87528e0f)) (q (w 0x1a223a6c7b715f1 0x1ebc34b46898f4e 0x1af63d786bc8d2f 0x1c3a368c7af0da1) (w 0x1ec4348470f8f5e 0x1b4e3d886d28d23 0x19d2399c7b10e65 0x1e7c34946758f3e))))))) (q (q (q (q (q (q (w 0x1a6e3cf869a8d27 0x196235dc79f0d75 0x1e1c33046598f3e 0x19f63c3867c8cc3) (w 0x1ce235bc7590d6d 0x1d6402647398eb2 0x1b8e38a86e2809b 0xd2002c7150009)) (q (w 0x3c00f40358e2a 0x6e007801a803f 0x7a00ec00f0039 0x17c00d401f80be) (w 0x7602f801c8037 0x222238ac16b0a35 0x7e42ae47518996 0x1d4430f41f98aaa))) (q (q (w 0x12d41d184808ea3 0x1c823a9c47307f6 0x7e40214757823e 0x24623acc4b509aa) (w 0x56c14f476582da 0x15540fc85848f0f 0x1e66247829683f3 0x1e6e0c1874d0a56)) (q (w 0x1d943cec9210c41 0x3523cfc31b0ada 0x132c43540d5811a 0x26943d3c6210636) (w 0x189426987588f5f 0x1d443d3861e8c4b 0x2114050887a8ea3 0x1e9e3b288628eb3)))) (q (q (q (w 0x9a3d7c56d0f5d 0x97c141402780ce 0x17ec0ac82808f63 0x50c05547b784be) (w 0x175c2ed85548f87 0x13fc02b84fa93eb 0x13fe12f85fa89f7 0x1542814a038a2a)) (q (w 0x220a506c4470b7e 0xf2a514c8611436 0x18ca51dc4550032 0x15944584a4d867a) (w 0x4fc0774ae78ada 0x2be62c4854695df 0x146457dc5651169 0x2c5e26588a8961f))) (q (q (w 0x118a222c4450779 0x1bc42ab4463887a 0x8a40b24b2383ba 0x4e40a94b33844e) (w 0x2cee26588ae966b 0x20e25a4c56510f9 0x20f25a8c2b50566 0x2d465a88851057a)) (q (w 0xa0a5abc0a10931 0x28525acc08f0666 0x113c46c495992b2 0x7745044b6588a6) (w 0x2d9e26588ac9413 0xa4a5b4c1cf0ab1 0x136c4574b6d84aa 0xabc4284b6f89c6))))) (q (q (q (q (w 0xae44314b71909e 0x18045b8cb710566 0x2dd6234849496e7 0x227a5bbc6b10299) (w 0x136c4354b7989b6 0x1ea40c1896496f7 0x2dfe3a687a296fb 0x1e6a5c0c6590e69)) (q (w 0x198435a479b84aa 0x29a5c2c14d1707 0x384071814d0f9e 0x1d343e247cf823e) (w 0x18525c4ca4d170f 0x209c02d4b8b85ce 0x1940308510904f 0x2e3e22a83ca971b))) (q (q (w 0x18525c5c49f1715 0x8da5c8c49f05aa 0xcfc46c48e791ce 0xcf414a4b938682) (w 0x186e173861a972b 0x296a5cbc97b14b5 0x27e25ccc591132e 0x115444b4b9b8e62)) (q (w 0x60c13e4b9d9162 0xc5c0b48272973f 0x2e8e0a383829743 0x232a5d2c4510a15) (w 0x5342894ba78302 0x2eae237874c9753 0x262428e8a6d04ed 0x2eb60b68a6d930a)))) (q (q (q (w 0x23a25d7c2470bd5 0x2ec628e88c7081e 0x2e825d9c4710cb1 0x11043c94ba184a2) (w 0x2ede0b68520976b 0x1f025dcc3950a41 0x143a5ddc16d1202 0x169c5d84bbd829a)) (q (w 0x17225d8c16d14d6 0x39a5dfc56f08a6 0x3dc17d4bc180e2 0x74c2ab4bc384ea) (w 0x8c45b24bc58a2a 0x14325e3c5cb0b92 0x14425e4cb8d170a 0x1cb42854bcb8782))) (q (q (w 0x2f3e10a88d8979b 0x2f4610782190341 0x28ba5e9c58b1165 0x139c5e64a2f9252) (w 0xcd4079814c979b 0xe1439081fd0d62 0x142c0a3842d0702 0x1d925eac50d0c5e)) (q (w 0x2f663dc8bd78dd2 0x26a44cf4bdb9552 0x14c430c4bdd89e6 0x2f8647c868097bf) (w 0x1b925f1c2b91775 0x10e65d081e70872 0x1c225f2c57913f1 0xc6c10a82f917ae)))))) (q (q (q (q (q (w 0x2f5c3e3421584a2 0x4bc090850c97cf 0x1cb40a6851097d3 0x19f435884e717d7) (w 0x1f1c3af86ad0d52 0x1acc5f588c697db 0x23a25f5c7c70ebe 0x1ab40734bef8af2)) (q (w 0x2e8413a866100e2 0x1d424a4bf184a2 0x268c0738bf388da 0x2e840f386e505fa) (w 0x9445f68beb11d2 0x138c384833f0682 0x2fd65d088e097db 0x18845b184a717d9))) (q (q (w 0x2fde55484cf0636 0x540088b0d1009 0x2fdc49f87e8961b 0x24fe12884e3161a) (w 0x139c0e586770c5d 0x19fc17e88c70db2 0xc6c5d08bf111d2 0x2d8c19f834104a2)) (q (w 0x1f1c3848aa9099e 0xbf406e89da961b 0x139c46388e903ce 0xd04128831b09b2) (w 0x267c4634bf7867e 0xcfc1a08bf991d2 0x22945fb85790f8e 0x133c2648b630c06)))) (q (q (q (w 0x1c2418d86211552 0x129c58686ef0f5a 0x18bc2a181ca8f5b 0x19fc17e85070db2) (w 0x26045d08bf1018a 0x180c3d187ab1312 0x1eb4008800f100a 0xcfc1a084a704a2)) (q (w 0x133c18d862116c6 0x24fc3e387091552 0x1bb44c080c28f5b 0x2400380011266) (w 0x1eb6128893f0f5a 0x24fe18d8bbb1061 0x2c36039806f0929 0x2f5c3d64bf7810a))) (q (q (w 0x283a3d6cbd9127e 0xbf436881cb0a86 0x24cc5d08bf113f2 0x1c2419f834104a2) (w 0xc6c3108b630f8e 0x150e3dc8aa9099e 0x24fe25387e117d9 0xc6c3108b6317dd)) (q (w 0x1f525f6caa9099e 0x2fac49f8bed1716 0x2d8c19f834109c6 0x2aa4267831b0c42) (w 0x2e2c3f8493f8f72 0x24fe49f8bfb8ffa 0xcfc1a08bed118d 0x26c235865897db))))) (q (q (q (q (w 0x15e433d84990926 0x133c5b18bed086a 0x268c18d86211552 0x40614bed8c5e) (w 0x2fb2000c009000e 0x1262000c00109c6 0x4400780c50a0e 0x260449f8001002a)) (q (w 0x150c37286ed1346 0x129c3dc87c71552 0x133c5c285108003 0x139c5e6872d000f) (w 0x65eb80008a87 0x1b240628b19034d 0x138c5c6875f0d46 0x20541678b8b1012))) (q (q (w 0x18402f80631042 0x1eb419e83370002 0x18842678bee8003 0x2b4c5f5893f9552) (w 0xcfc1a0831b0f72 0x138c41888050fd2 0x21403784989633 0x19844638695086a)) (q (w 0x5b42bc827911d2 0xcfc1a0825100df 0x138c41888050fd2 0x2d8c58c87490dd2) (w 0xc6c3108aa9099e 0x2142368b0497af 0x1acc4638695029a 0x15e413c88e90cc2)))) (q (q (q (w 0x20c440287e902da 0x14425f6c2b9056e 0x231c0a68bfd889a 0x5a413c4bff8d66) (w 0x1a444748bf71803 0x127444d8bff1807 0x24b45eb862e980b 0x18842678bed0eb6)) (q (w 0x94418d8aa916c6 0x1ba4271833f0682 0xae415b8b190e92 0x9e403f848297af) (w 0x22942398bed82da 0x133c2688c050572 0x24b43b18bd50992 0x1d245eb87b30f7a))) (q (q (w 0x94418d8b190dd2 0xaa419f8341066e 0x138c41888050fd2 0xae445282b71096) (w 0x9e2602c2eb0002 0x29c24c4c0782da 0x1444582842908da 0x267c3e58763160b)) (q (w 0x2fac463814d0e92 0x15e447486990d66 0x2aa45b18621099e 0x2fec19f83410636) (w 0x138c19e88210fc2 0x23a42a188c69813 0x29c21a84988a87 0x21434786970e42)))))))) (q (q (q (q (q (q (q (w 0x150c0b48279161a 0x18bc5ea84cf09a2 0x1ba43a4892d0ec6 0x30243dc87b30f7a) (w 0xcdc128831b05d6 0xcf45fd833f0682 0x1a3e27188210fc2 0x1a3a34bc8c30c41)) (q (w 0x1a3e00082b70552 0x2ffa037c4e300dd 0x1ba43a4806f132e 0x133c2bc88e917d6) (w 0xc6c5548b630c42 0x202419f834104a2 0x9e2037c4e30faa 0x5a4348899797ee))) (q (q (w 0x133c268854317fe 0x1d24496876317aa 0x1ee43d987bd0dd2 0x1f5442084e300de) (w 0x24c424f849b1012 0xcdc128831b05d6 0x1be5fd833f0682 0xaa40378b8b1079)) (q (w 0x3014347833d056e 0x7c42a140018002 0x2d8c31087c1099e 0x262449687631552) (w 0x1e8c3d087ab12ae 0x1f5c406831b0c06 0x72c17e406f8fe6 0x1b4433b80e70d1f)))) (q (q (q (w 0x19844fc862f0d5a 0x133c0f8808109c6 0x2d8c31087c104ea 0x2624383892d1552) (w 0x180c3d187a112ae 0xd04128831b00de 0x1fcc3eb880d067e 0x124c03c80a680df)) (q (w 0x1d2421a80a78932 0x2c3634c8beb118e 0x1fcc3eb880d17de 0x2c125f5cb6309c6) (w 0x1a6435988c7029a 0x23a40f889968d33 0x1d243b186990d22 0x18bc3e387cb0dd2))) (q (q (w 0x2d8c31084cf17d6 0x2034128831b1552 0x277c27187f30fae 0xcf434cc33f0682) (w 0x265e253806f0576 0x9d41e580b30931 0x1f1c3748ad50e92 0xec422685a50c5e)) (q (w 0xc6c49f4b0589c6 0x27fa49fc7d7101a 0x78c0e588e90736 0x9d404080e705fa) (w 0x2b7c37483f50f82 0xc6c49f87b90f66 0x2fae3eb880d04a2 0x2fac5a386e915a5))))) (q (q (q (q (w 0x13446386ad0db2 0x94418d8b050cfa 0x2c1627187f3101a 0x1d241e580bb0931) (w 0x169431787c715aa 0x2ee27183b1089a 0x12625d2c4cf1749 0x2d605a8beb876a)) (q (w 0x23a405a816f04f1 0x1ba43a48763174a 0xc6c49f87b90f7a 0x231c27187d704a2) (w 0x2d63f9880d0176 0x2ee3de87630a19 0x2d42688b630296 0x20e442a84e3160a))) (q (q (w 0xb3c30a8b8b0936 0x215c428899710be 0xd0419e833f0002 0x94421c4001894e) (w 0x1c1c5f882fa816b 0x18c43e387c50dd2 0x2d447488c7042a 0xc6c5548621099e)) (q (w 0x85627384e904a2 0x10e65b18921168d 0x2f0a49fcbe71335 0x1ee43d986e907ea) (w 0xe4432c499796c6 0x39c0928499092a 0x27e433d86a917e6 0xbec26785790723)))) (q (q (q (w 0x1c1c5548b630c42 0x1f1c3e2874912ae 0x20843fe84e31336 0x129c128831b0fc2) (w 0x31400c8456960b 0x2140e585630a22 0x11c0248125023a 0x2fc43a086930db2)) (q (w 0x94418d8996823b 0x19ec33f811c932f 0xbe40388b8d11d2 0x1d8c499827505f6) (w 0x1f2c35186e90e0e 0x138c31987c70f8a 0x2aa431084cf016a 0x2d64cb82510636))) (q (q (w 0x21208ec4a717b2 0x1a4c0b6827900e2 0x2d1e3f488310cf6 0x127c5c687d50721) (w 0x79c5a38bfb0c2a 0x2aa45b18621099e 0x255c25382510636 0x1c1c3b182fb05f2)) (q (w 0x1f143e586e90e92 0xadc27186330f8e 0x2c1408e82a90572 0x2f3a08ec2510636) (w 0x1f0417c863103e2 0x1e844c48707125a 0x72a1c8c2510f46 0x1ab40738a15008e)))))) (q (q (q (q (q (w 0x133c33f86610db2 0xbec17c81e300e2 0x1c1c3e082751552 0x1f1c3e286e912ae) (w 0xc6c4cb84e30c66 0x2c163eb880d04a2 0x2faa5e1c49f0c29 0x21545f980e7024a)) (q (w 0x17fc42f86150936 0x133c0f386610d5a 0x2d8c31082fb05f2 0x25f44ab87071552) (w 0x18cc3e387c50e92 0x1f5c58282a909c6 0x408e8857101a 0x625382510636))) (q (q (w 0x6a208ec31b1775 0x5a45d081ed135a 0x15141c985f282d3 0x2fc20f6c2130396) (w 0x14142494393824e 0x1c2456a8749078e 0xeb40f6839305fa 0x20400c8bf508d6)) (q (w 0x126c1ca884d113a 0x1b642418487093e 0x2e8413a867f00fe 0x20d440387eb04a2) (w 0xe5452541ed8992 0x151624f83c78902 0x3121e3c4c9078d 0xf2a384c12b0242)))) (q (q (q (w 0x231c4d6c44d0762 0x85c10681a6960b 0x227400c8709160a 0x151442683c70936) (w 0x20d440387eb11d2 0x26042bc84c9114e 0x1bb43b689611386 0x188426781ed0dd6)) (q (w 0x129c18d8aa916c6 0x2184239811d1176 0x44308bd9114e 0x49403a80e683db) (w 0x30c0a48bc080eb 0x126c44e8019018a 0x220c5c8884d078e 0x19843568075052a))) (q (q (w 0x2aa431081e7099e 0x26043df82fb05f2 0x1bbc3b688dd07ea 0x1d9437586e50dda) (w 0x7b44cb811d1176 0x1fac25382510636 0x229c2398861106a 0x2e4442641ed8002)) (q (w 0xae415b88831176 0x229c0f683c78556 0x2f6a000c00110c2 0x151644f81ed8996) (w 0x26ce55489b30c65 0x22b25ddc4cb09ba 0x2dda0f6c1ed023a 0x2f34286872101f6))))) (q (q (q (q (w 0x23a458240fb971a 0x1854576801902d2 0x21ec5c882cf108a 0x132c3f187ff104a) (w 0x1d445548b630822 0x1bac37789c30f7e 0xcfc0f685fd0eca 0x15141758341067a)) (q (w 0x1efc10a863282d3 0x1d9437286ef125a 0x2eec3f187ff104a 0x5a60008169132e) (w 0x20e428680b116e9 0x180c42f88571722 0x1d244be876304ea 0x1ee43de88510dd2))) (q (q (w 0x13745dd8aa9067a 0xc6c0b488590996 0x2f52058c00104a2 0x5a63ff882516de) (w 0x137441087fd17a9 0x1ef4496876302d2 0xbac3cb8aa90f66 0x5a619f8341066e)) (q (w 0x1ef4496876317a9 0x20144188aa90f66 0xd0419b82eb16ce 0xadc00084e3067e) (w 0x7b605882a90572 0x85643d8b911089 0xcdc1758b8d17a9 0x1ecc496833f0682)))) (q (q (q (w 0x132c55487bd0ec6 0x138c0f68bfb042a 0xaac154800102d2 0x26ca0b4c0b1056e) (w 0x22b410a8b6f0f2e 0xae415b81691776 0x5a605880010556 0x203415482bb17a9)) (q (w 0x7b642c84dd0fe6 0x20e428680b916e9 0x215c0f6885f1722 0x21443a4892d0ec6) (w 0xcfc3dc87b30f7a 0x2aa419b8341067a 0x216426584dd1776 0x417580b102d2))) (q (q (w 0x218459d8bda8163 0x2c443088a7078e 0x102c5d440018002 0x2f3439085430d62) (w 0x2e6409805a8163 0x1a220b4c41308bd 0x1ecc38b84ad05ea 0x60c46f41ed8f72)) (q (w 0x2c652f80b0842b 0x138c3198341067e 0x188c30f831d063e 0x21c440887f50fb2) (w 0x15162bc8620878f 0x237e47486eb863a 0x18bc1a0833f161a 0x13442718a4d0c66))))))) (q (q (w 0x1fd43ec83c7099e 0xf1e43889df1022 0x236246fc8df118d 0x142c5e6831d0816) (w 0xcfc1a086230c3e 0x267c43949b38c66 0xcfc4d984cf11be 0x138c3198ad30682)) (q (w 0x1eac4be89570ec6 0xf1c15e86030f46 0x20443fa87d9109e 0xf1e000887110e6) (w 0x25f446fc5ff10e1 0x41e38b058f8e 0x78f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9445876979011963805749),(1,572017630379491364),(2,1842008532686258180),(3,58487938591320069111708987278722465796),(13,145138219417609),(14,145140366901257),(15,145140367032329),(19,13423149193),(21,102816686727318),(22,66525151559718),(23,128657424261157),(26,15089778950057228369924),(38,14942214005766452543494),(55,3407759286756785858847978723647528),(58,1270064574820999191),(66,1243008891927830546),(67,1243022086335799314),(83,103373414390132628451999768),(88,34894767853310192053954836013112075141179265564676),(90,940872816572354962283599142953),(92,927840490963058740),(93,209463274078240),(104,206716306530329),(106,65289853400927223680278678),(125,63477776521375401448801641810524020742),(142,544967994263380009),(152,130869688240410236721250326),(166,1297054836638056472),(169,88521290514584),(180,114912791191752),(184,1315079681447624741),(195,1324087980348211239),(204,9445579743086698168480),(207,196821105123366),(214,104465954168982),(240,163831125254187),(246,115153652720560485287059515),(252,8855509141299683492042),(260,1080961229026328744),(266,4464391319804625436713),(273,14228611241),(282,1369121227842879528),(283,1369155862660497452),(293,131955422773452),(312,140754200363191),(318,196821105074214),(334,824258248819531924),(376,3252519),(379,3137879),(386,8191345281054270775475),(420,8228103644170304241823),(430,15089787958356128956422),(431,25300598820),(456,2311098318265575939871401695933647669910190134367919063044),(457,28134910155610123484985071313128629893376243793924),(462,1459208065542299714),(464,121510263587013),(471,23958741052),(483,9445877016396165349435),(506,3383611),(515,11437233557518980268057),(525,130306155331784),(540,252230719546564633),(543,9445818463007429746864),(546,1827015),(555,12396716465226540220488),(559,114912791199944),(560,131955422757064),(561,131956362322120),(562,136901748498596),(629,9445818436615727816864),(637,17047478490),(639,15168323765),(660,1657386792527667248),(663,1612358492768223270),(673,4259921471595009711509078536024762669326188548),(674,25501859885),(703,16108069098),(704,25300926524),(705,136904902910097),(710,1720444884228071518),(736,1153058409979224233),(739,3219781),(761,28723265586),(771,27985322044),(774,16711917713),(781,1153058409375531161),(786,71939757254721205549359317),(795,1148540513143947409),(801,140203907596463),(808,25502253133),(809,141303955464318),(810,1769950938648330244),(811,1153061705090998345),(812,1787965337157812228),(813,62129789829193),(814,8120631301),(815,9445579743636118282393),(816,14794631044877875544068),(817,8892186430823445373088),(818,3394471156330082484260),(819,1121513417351569553),(820,66801158380006338719006884),(821,1657386792662171721),(822,3547433),(823,9408960996507251024017),(826,3252489),(827,63140905940658197167665842912078381060),(828,9445588753034933149851),(829,14610163604140780027908),(830,14794640053176776130566),(831,14942204997467551956996),(832,28454830130),(833,1769974578819497988),(834,3416427),(835,14610172612439680614406),(836,28253503538),(837,3514711),(838,25502253147),(839,6369414459848786694579663950675994),(840,3219733),(841,3252501),(843,23958749244),(844,3407759286755789716650850917875736),(845,3252503),(848,102816686710948),(849,3449113),(850,180327490854917),(851,508967238280806460),(852,3186971),(853,25637150847),(855,3514715),(859,3318049),(861,3252517),(862,3186983),(863,227057674862654),(864,1540276157235519513),(868,3449129),(869,11584834533905645584410),(871,27716534310),(872,3186987),(873,3219755),(875,196835533275215),(881,3350833),(883,208911236046869),(884,3449141),(885,25501851693),(887,3547445),(888,1085497818096042128),(890,116558433542167),(892,3468303168071438483481),(893,3547447),(898,9445818437715239444640),(899,3416379),(900,10330460438842279403528),(901,3547451),(903,3187007),(904,34156249865056302080851974),(906,195720317870121),(907,3383643),(908,3416411),(910,11363865418738669363250),(911,3252549),(912,14351918195407746891782),(916,62129789698118),(917,65289410679062857581273236),(918,210015244394575),(920,3187019),(921,3219787),(923,196819963994185),(924,3318091),(926,25502113852),(930,66527701729336),(932,3449175),(934,27985068082),(936,1711487717651939436),(937,71032620136623418419798216),(939,117570913856781912274763782),(940,981884784526180375),(945,3514721),(946,1387141124581662761),(948,3481963),(949,9445818460807802511536),(950,3481957),(953,11437260579116945915929),(955,8707921672962852905130),(956,71939757236704607144108230),(959,3383659),(960,25301082174),(962,12618527793107528466487),(963,855785096552530091),(968,65289410679062857581273238),(969,128656686538949),(970,3088753),(971,14631469149),(972,93694813499436360385576998),(973,126043725959730191338496041),(974,20737523772),(975,508939197244416041),(978,10805797016),(979,93094003535849649007411241),(982,614084452859929271235382779945),(983,1711487717248737339),(984,103366442524820),(986,9445881463366983557173),(987,115461338890421),(992,11363464597822077575204),(993,14966522007),(999,27505239355246035083657239),(1043,981897980142665818),(1118,7969952822025031950489),(1119,65288746528717261354745992),(1120,66525956866098),(1121,3121509),(1122,15905792092),(1123,14462598659850004201478),(1124,100617260621977),(1125,193138595101778536932424335364),(1126,193138595433860469253046665220),(1127,1720444884026351671),(1128,104466155479194),(1129,9408897944465281007823),(1130,208921840746604),(1131,27716862022),(1132,1582216129875072045039775274549252),(1133,2941049),(1134,3383607),(1135,206724830494772),(1136,188186834870841032338734891012),(1137,1751936540138848260),(1138,196820165550118),(1139,277321540198485968529253335044),(1140,14499483139698522718212),(1141,195720653922372),(1142,71939757254702510428618896),(1143,1148540515224240272),(1144,11437260579666835947561),(1145,11437260579666835947545),(1146,25300926532),(1147,544759813722670512407171031194),(1148,3481959),(1149,2941239),(1150,4058562950183015301161),(1151,23576488700422420093337604),(1152,20737630264),(1153,3088741),(1154,8744747603266966757530),(1155,1148554810352320734),(1156,3121515),(1157,199018987479114),(1158,1630365194897940522),(1159,130857655943355),(1160,2711877),(1161,918838239980388496),(1162,11437481256048577101871),(1163,3383655),(1164,1387141124581662756),(1165,3088743),(1166,25300942918),(1167,1477224113386323976),(1168,3121461),(1169,1121496924677259414),(1170,22012305413),(1171,24025571366),(1172,27716632626),(1173,3514697),(1174,3383679),(1175,9445737372922148159647),(1176,140754200232119),(1177,1387139475112869893),(1178,572023680512016440),(1179,1153058407294771353),(1180,3984766966688788135977),(1181,1121515067961417897),(1182,23891681348),(1183,4685752250338474631209),(1184,25703686200),(1185,27918278712),(1186,9187564043772244574344),(1187,104465887043734),(1188,210015244476478),(1189,140200283381914),(1190,140204444549304),(1191,140754200363189),(1192,190221686366234),(1193,136904768684201),(1194,27985141820),(1195,3416445),(1196,25300918332),(1197,66526627987512),(1198,208914793455676),(1199,140200014946454),(1200,3481897),(1201,1121500773102297238),(1202,28522168358),(1203,25300942886),(1204,196821105123398),(1205,9445818437715440771232),(1206,210015244378174),(1207,9482482240632663720090),(1208,136901949841558),(1209,23891681316),(1210,231455318270005),(1211,25502294076),(1212,24025874505),(1213,2892119),(1214,3449209),(1215,1153058409979510985),(1216,3514649),(1217,2916357),(1218,3416421),(1219,572023680512278584),(1220,3416373),(1221,140754200232117),(1222,193137688850243785514731831302),(1223,196820165550153),(1224,2941285),(1225,3088737),(1226,3137889),(1227,279255616248520733),(1228,3137657),(1229,25636626494),(1230,3137893),(1231,210015244501071),(1232,1121528812662235281),(1233,3383639),(1234,25502294108),(1235,71939794188723605458084010),(1236,210562785624134),(1237,69824491888702),(1238,180325209153544),(1239,27717001278),(1240,1148554810352296158),(1241,520014602124716401344517034391482388234244),(1242,25703579740),(1243,140754200231993),(1244,1153058409375244441),(1245,1153058408301502617),(1246,15704367109),(1247,210015244214327),(1248,2695289),(1249,3481929),(1250,3448953),(1251,69827109306430),(1252,7584055332),(1253,3407993),(1254,1121499673590669476),(1255,2924665),(1256,140754602934455),(1257,84627500849882925092773908),(1258,140203706269759),(1259,14832795845),(1260,855784546461098150),(1261,999920078253891738),(1262,14228742341),(1263,3121273),(1264,8121057372),(1265,23958749276),(1266,7248511044),(1267,9445881463366983557145),(1268,25502244956),(1269,27985272924),(1270,188022797254729),(1271,8121057348),(1272,9445881487010913714336),(1273,1121496924677242941),(1274,9482711950605160300746),(1275,25234964625),(1276,14315015698961427202052),(1277,102264312602675),(1278,24026341486),(1279,23891632196),(1280,93089501971846011145134105),(1281,15772303541),(1282,15705251985),(1283,11208171630),(1284,71939757254703061325463696),(1285,140754603065527),(1286,139654084813023),(1287,25636626542),(1288,423383448909439001),(1289,14094319781),(1290,25502244924),(1291,111225344864161877822070821),(1292,11474127033020337799176),(1293,196817279442985),(1294,1153054011463368849),(1295,180324806451208),(1296,195720318132297),(1297,195720653922340),(1298,210015244656747),(1299,28253716516),(1300,13209012771148224512070),(1301,196821105074246),(1302,193520221249616),(1303,59379131236388),(1304,70730351788228314702381210),(1305,1585329197416144969),(1306,66527701696548),(1307,8121057316),(1308,1825610005947136739028914172723204),(1309,12101573059248231096345),(1310,1585318751249883161),(1311,140754602025055),(1312,23891632164),(1313,1540282755110592537),(1314,3088727),(1315,188572553150496),(1316,136901613985844),(1317,195717633581097),(1318,1720444882952609847),(1319,102266795630643),(1320,3449191),(1321,3137895),(1322,3449143),(1323,3137847),(1324,136901613985832),(1325,1585329197550370889),(1326,196819963797545),(1327,2891897),(1328,544997683627786313),(1329,23892697156),(1330,197370860912734),(1331,210015244656734),(1332,69827109437534),(1333,195720317935657),(1334,1032507282617525101353203286052),(1335,140754602672239),(1336,140754603065407),(1337,855787295844262058),(1338,24026341446),(1339,3121505),(1340,51683221012512),(1341,188026622558290),(1342,105015642562618),(1343,69827109462110),(1344,544986136406589493),(1345,66527701991480),(1346,209465488818270),(1347,572017633064108124),(1348,1582161660512826952449269436645382),(1349,25703448636),(1350,140203706269883),(1351,23892369516),(1352,3023207),(1353,118760410325063),(1354,3394471156330082484265),(1355,8121098332),(1356,66528037535800),(1357,140204444147857),(1358,136349173514332),(1359,208914793455708),(1360,27985281116),(1361,23892107332),(1362,633902378027508740759324074090),(1363,11437233557518980292630),(1364,208913383776309),(1365,69827109412958),(1366,124258908299445),(1367,193132549993065123368197554182),(1368,25703596102),(1369,60479448432710),(1370,60479448432713),(1371,77380439983342997478965408),(1372,8121073734),(1373,8121073737),(1374,51509167028041400507472876234195648516),(1375,180327490854980),(1376,3481969),(1377,9482486742582755213476),(1378,14832050289),(1379,127557845983377),(1380,2941271),(1381,12483518609),(1382,13909998085582491738204),(1383,202317723713616),(1384,140203907727582),(1385,28186492957),(1386,3449161),(1387,136905372663989),(1388,140204444418232),(1389,140204444467390),(1390,188574767890526),(1391,3449189),(1392,25503309916),(1393,124258908332215),(1394,508967238280904784),(1395,16108044397),(1396,51682550005810),(1397,60480387858500),(1398,8043757814362546061384),(1399,122608030023835),(1400,140754200436905),(1401,140754603065519),(1402,1153061708514156719),(1403,12986931216838931570757),(1404,1630365194763722826),(1405,139653681234029),(1406,7822248249102035091608),(1407,202317723689033),(1408,1148554810352271576),(1409,1157529020365422758),(1410,210573121191988),(1411,210015244238879),(1412,210015244181535),(1413,66526762311702),(1414,533583855078044811304970601315579166064646),(1415,1603421121025130564),(1416,11585127268431583174682),(1417,28253732902),(1418,25636626545),(1419,128657491050589),(1420,1039944591086548999240182833176),(1421,3121521),(1422,188022797328454),(1423,508967238280642608),(1424,855785096552530089),(1425,72846562340430663319257232),(1426,14631469139),(1427,16107864173),(1428,208923317141564),(1429,9445854480807251869865),(1430,1616854396015837264),(1431,855787295844221095),(1432,7969898771128894758983),(1433,1076484567702298788),(1434,122606352302232),(1435,104466222637223),(1436,6789194545579271716903),(1437,139652607492189),(1438,188188649182078809048271159300),(1439,188025011920966),(1440,1058450378654703794),(1441,69827109437531),(1442,210015244607582),(1443,3434652340621663083224696728335861002176520216),(1444,128655075156022),(1445,116560312590387),(1446,7010609527555859259557),(1447,59489240638144097699440205570995519494),(1448,819747501359702073),(1449,25703579708),(1450,9445854489603344892057),(1451,1540282754305286169),(1452,959367887847833757),(1453,230281935174479653866211246084),(1454,846844682090460359467689254934),(1455,208914793455707),(1456,188181697009966716149051817988),(1457,25501802525),(1458,2292112845403273363680678060802052),(1459,136354072559709),(1460,8781713157803979694253),(1461,195720318001197),(1462,11437260581316170539046),(1463,17047437407),(1464,819754099503210553),(1465,1693453527530406009),(1466,188022797328406),(1468,14631469151),(1469,119858847801396),(1470,207265324261417),(1471,25300713522),(1472,1490727761751359492),(1473,10662560372366935982084),(1474,188180185373013794954013704196),(1475,25703366706),(1476,4685896378171135549490),(1477,140754200207513),(1478,23623090193),(1479,1477242805084012552),(1480,1153058408100192409),(1481,21103076649220553042591711637287256068),(1482,93696436758871651297673238),(1483,1544796800904036425),(1484,572019281392009289),(1485,12212086874558538317828),(1486,1080992566852010065),(1487,1612358492768100393),(1488,11363460092572981370921),(1489,1153025970829393953),(1490,193520355352649),(1491,1582191369562944595469756170027012),(1493,229254281846834),(1494,1032507282617525101353203286057),(1495,9445818464107209818285),(1496,3969705527225467356632533674699582020775886852),(1497,14647124667725636485124),(1498,128657827389637),(1499,1603340845535633449),(1500,195726291075108),(1501,572007184616349749),(1502,871596833784322227835154694168),(1503,202317723713613),(1505,1153058408100200601),(1506,130857723322541),(1507,500914421684394344904658361086213282119684),(1508,7139640941020871595131666516082692),(1509,12986931206393436872736),(1510,1720568580225597519),(1512,10920972421984172711972),(1513,9150638972699784650863),(1514,2341916607500309521508048583067830830914625185698071838726),(1515,940909387943461869870335303721),(1516,1715903897379708969),(1517,414363605069635625),(1518,69824491937862),(1519,9445854494552153989304),(1520,24092753970),(1521,544968544220520489),(1522,14315164335341316472836),(1524,193520221020191),(1525,188022797180950),(1526,6247526916831853575850995367690281),(1527,14499631776078411988996),(1528,28134910155609625004196813818651772151795181289476),(1529,188022796804115),(1530,3434418217380587695146869059711537420290801668),(1531,12618815991593413312533),(1532,519972560056361741245017519915755072700420),(1534,1585318751183118368),(1535,65139311434396155139370812214536699910),(1536,93089501958333562660134932),(1537,35901947813612747682093569762155627446179104686084),(1539,11363464594523139940372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461108,get4 s2461108 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461108 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a45c889bf10c5 0xcfc2bb8bf896ef 0xc7c27186330682 0x1f64311861f063a) (w 0x2e525d4c8110fea 0x15e438a4b9584aa 0x52c22888e91783 0x14342858867118e)) (q (w 0xb3c30a849b179a 0x18cc4318341067e 0x2b7c3b184e3149a 0x20ec5d487b90f7a) (w 0x1fd43ec884f16ee 0x140a228c8691022 0x231c4ed84250272 0xc741c088e90f4a))) (q (q (w 0x15e45fc4b77862a 0x2ea640887f50fb2 0x2f3e39684350795 0x2f3c463871511d1) (w 0x18843dc8adf15aa 0x219c00c8b771752 0x20ec16786150936 0xcdc1a0833f1722)) (q (w 0x2934319862f10c6 0x132426784d109c6 0x1fd43ec884f08a2 0x21cc43483c71022) (w 0x2e2c41d44518002 0xe04167886296ef 0x14aa5e7c337067a 0x113446383b50302)))) (q (q (q (w 0xb3c30a849b10ce 0x23ca5f3c8110fea 0x2f9c43182550562 0x52420588e9179e) (w 0x2ddc286850b028e 0xc5418e831f09c6 0x20443ec86230c3e 0xcfc4634bcf92ae)) (q (w 0x169c2924be78682 0x2fcc0434bf9876a 0x27c0a48131017e 0x1a4c5f38bf9118e) (w 0x26b437588e90cf6 0x185424d88670032 0x1f645c8883b059e 0x21e43488110fea))) (q (q (w 0xc7431081e705f1 0x16841f58546817f 0x238c463861d0396 0x1d40bf82fb05fe) (w 0xa545b6809d0132 0x1aa43688b770562 0xcf405f88e913f2 0x138c043886304aa)) (q (w 0x1d8c5e784cf09a2 0x29444ab87070d0a 0x1a8c52a8ad50e92 0x1f1c3e287cb0f9a) (w 0x213c25383c708a2 0x21a440887f50fb2 0x2c2043c00110e6 0x21c440887f50fb2))))) (q (q (q (q (w 0x18044c989b28133 0x7cc18f8099057a 0x1f6417587510c46 0x21c426588110fea) (w 0x1374319833f0682 0xb345ea409990d6 0xcdc40887f51076 0x25f43b180d10c66)) (q (w 0xcfc04c87b90f7a 0x293431988630682 0x21ac26e84cb05d6 0x213c438899910e2) (w 0x15dc18f8ba88133 0x11a40f687510c46 0xbac3198341067e 0x2c643584dd0996))) (q (q (w 0x29545288763179d 0x2c43e387c50f96 0x21c43584cb0132 0x4439884f10d2) (w 0x94418c8a008003 0x3c5c787fa810f 0x424048400f802a 0x2c60b681a48133)) (q (w 0x1312068cb651779 0x641e44131827e 0x79e07084ac82ff 0x98c17fc5150bf5) (w 0x296c07f85108633 0x114c5c140ff88aa 0x1434285811f029a 0x79e26681e6878f)))) (q (q (q (w 0xe421f5c7ad127d 0x255c5548621099e 0x18044cb831b0f46 0x1bc319896d09d2) (w 0x1fcc3eb880d094e 0x21642658a8080df 0x1be4a0811d00de 0xaec15786990c65)) (q (w 0x1bc4cc82b909c6 0xfac5b38bda80df 0x1d24601411d90be 0x94458c8b0d0dd2) (w 0x20c440287e90636 0x18cc19f83410c5e 0xadc26884cf09c6 0x1bc42f811d0556))) (q (q (w 0x94407d8c068723 0x18cc19f8341100a 0x1ee43de86e90ec6 0x138c18d83911552) (w 0x1bc42f811d056e 0x1f144ab8bd681f7 0x1bc42f811d01f6 0x2fc5a382fa8723)) (q (w 0x2aa45b184cf0722 0x1f1437489570e0e 0xc6c12880fb0f8e 0x1bc42f811d056e) (w 0x3ee23481ec80df 0x300208ec131097d 0x2362098c251062e 0x1a0c5f341ed8292)))))) (q (q (q (q (q (w 0x1f9c416899f1272 0x1e7c401831b04a2 0x18cc12882b70872 0xc5e03780010c9a) (w 0x158c401846b17e9 0xbf436881cb0e9a 0xcfc5c68bf113f2 0x188404084cf0682)) (q (w 0x9d45d08aa9016a 0x255c38387631266 0x1f1c3e287cb0dd2 0x94415b8439062e) (w 0x1bc000864d0636 0x133c5f240b5894e 0xc6c5548b630c42 0x11ac2bb839c862f))) (q (q (w 0x2b7c3448a6b0a3a 0x1c842e383170f72 0xefc4cf816d17ce 0x18cc19f834104a2) (w 0x18821c8c82d0fce 0x2b4c5ff8ba517de 0x1f9c18d875f0f72 0xe5428e43eb905a)) (q (w 0x5b413c807f090a 0x22641f58adf0dd2 0x11cc18d82510722 0x127c319833f0682) (w 0x1ee44bb43919092 0x5b44b943eb8636 0x19341c883eb15be 0xfae18d89768723)))) (q (q (q (w 0xc412880f50d1d 0xe442c8880288a3 0x2fb21c8c64d0c5e 0x13361288849093e) (w 0x13322e3c06516c9 0x2aa431084c90ada 0x1f1c3e286e912ae 0xc6c23980b50722)) (q (w 0x2d603780010c9a 0xe463e289570f5d 0x142a266c4cb1551 0x2aa2341caa914ee) (w 0x22ac2658bbb01f6 0x403780b50c9a 0x3ec1c88a6701f7 0x2c13c40b5816a))) (q (q (w 0x15d42e540fb8012 0x138c05a43918466 0x1a662358492816b 0x16941d98ab1133d) (w 0x1eb62398b6e8d47 0x1ba438383930d1d 0x1b6431787c70f8a 0x15d45c9867f0b2e)) (q (w 0x20843fe88a30ac6 0x188426784cb0fc2 0x10e419f831b1552 0xadc5ec8251056e) (w 0x10e618d8b288727 0x133c5c985971145 0x1714535468f89a2 0x1ad406884510a1e))))) (q (q (q (q (w 0x165c5f3867d0da6 0xcfc1a088a30b1a 0x1a3c317825101f6 0x1ba407d83f515be) (w 0x18bc128831b0f72 0x1d8c41087b3125a 0x2fda068c4390f7a 0x228c2cb8be70d22)) (q (w 0x1ba406880310262 0x24b431787b90e92 0x1ff421c88210f66 0x248413a40318726) (w 0x1934271803081a3 0x1f144ab8b288063 0x1934271831b0c66 0x1bc00080b50062))) (q (q (w 0x2d6533885c8063 0x217405a86070f89 0x432684e30636 0x1a62018c03100de) (w 0x103c2e4406f875a 0xc6c5f140b588a6 0x4c63b1850e81f7 0x143a1c9c0bb1551)) (q (w 0x2b7c535443994ee 0x22e42b686210f72 0xc6c07d88bb0c9a 0x3ee000803110c2) (w 0x11462608099090d 0x2db22cbc4150745 0x1bac5c945c58306 0x2b4c4d984cf0b4a)))) (q (q (q (w 0x25f440887f50fb2 0x1eac3b187a312ae 0x150a303c8710c02 0x2b4c4d984cf0dd6) (w 0x1eac4be89570ec6 0x181c15e85ff0f46 0x21c440887f50fb2 0x24b4317833f0682)) (q (w 0x138c42788df0f42 0x181c58286328c0f 0x181e07d887309c6 0x2f1a347ca770c3d) (w 0xe444d284d10ada 0x1f143e489571582 0x1f641a085910c5e 0x146a348c8110fea))) (q (q (w 0x1ad60cf856d142e 0x1f245608a5115be 0x1a4431987c70b22 0x1ebe2ba86208d23) (w 0x2e944fc47cd863a 0x21ba46fc75f15a6 0x3ec439884f0d22 0x144426881ec8d23)) (q (w 0x7b622a8a5b174a 0x2486268831f0c45 0x27e426785730c3d 0x1a422b9c7cd1242) (w 0x193407d887309c6 0x1d0a000c0010c0e 0x82c11b40fb806a 0x72303c1a9034a))))))) (q (q (q (q (q (q (w 0x18c2348c7210ce2 0x18c2e6458b8b16 0x1db434045cd80ca 0x23ac4ce858c927f) (w 0x25060b68a228b1b 0x25024bbca5112f1 0x1c2c3df499795be 0x1ecc38b84aa8e17)) (q (w 0x1afe35f87b28f7f 0x20720f1c1e30395 0xf36032805f079a 0x244a500c3950901) (w 0x94c13a491396b2 0xeb424b4a178102 0x85c14b43ad88d6 0x4bc4634a23852a))) (q (q (w 0xb643504a818866 0x2a064748a809563 0x2d82582c6dd0469 0x7bc206820b020a) (w 0x187c31085cd0b96 0x14644c1819f0d6a 0x29444ab8ac10a36 0x1f1c3e287c915be)) (q (w 0x164450785910ada 0x1ad600a8a808b9b 0x1512540c2c9053d 0x24fc28c45458642) (w 0x2c36202839c927f 0x72258cc9850f19 0x1e5430042118422 0x23745a74b298b92)))) (q (q (q (w 0x29ac0c18767122e 0x1dd42934b47849e 0x2d96050884c969f 0x14625bbc4e116ad) (w 0x2e3e3dc8b8395be 0x232a5d0c0eb0989 0x14aa5d4c3b70772 0x2ef624b8ac99592)) (q (w 0xb845e3c08d0505 0x2f560b7851a979f 0x14325ebc4410989 0x24a43d94bd9828e) (w 0x2f9629b861697c7 0x2fb6295809f174d 0x2b6a347c68f14b5 0x1ee43104adb86a2))) (q (q (w 0x1e763ce827497df 0x28d25f8c2e90c29 0x2fd615c8a3582da 0x2fde1a189150c61) (w 0x277c3104bf9918e 0x2ffe18d874497f7 0x2c1a600c0a10181 0x88410443418682)) (q (w 0x300e193830a960f 0xacc4b3c9670c01 0x93c3a64c058306 0x12fa603c6050f46) (w 0x13e431f4c0989f2 0x198438683249817 0x1c360528494864b 0xa5a606c6490c79))))) (q (q (q (q (w 0xe2c1f84c0f8df6 0xa1a609c4311823 0x2b260ac28506d2 0x306606b8c17829e) (w 0xa5260dc473090d 0x307e1a28c1d813a 0x187a3d7c3210f5d 0x15dc5db8c21881a)) (q (w 0xa540968632976f 0x1684390412d868a 0x2f7e3268bde9847 0x60c612c3b50df1) (w 0x2d3e0c18b4e984f 0x1492614c4db1485 0x10ac22b4c2b8866 0x4bc4c64c2d8a26))) (q (q (w 0x30c63258a0a985f 0x18fa619c3610c89 0x18ca61ac6450bae 0x191261bc1210246) (w 0x155261cc5b509ee 0x125261dc3fd0b5a 0x18f261ec46909b6 0x19c400d4c3f86c2)) (q (w 0x19c627684948037 0x18c2620c3970a39 0xd540554c438b36 0x19c62348670988b) (w 0x267a623c7230739 0x18ac00044f389e6 0xc8c041827a9893 0x11a426d84929897)))) (q (q (q (w 0x1862627c3b5189b 0xb2c1524c518a66 0x30e0ce80c298a7 0x27c24a81230181) (w 0x67638a88e08247 0x1c5624b84330929 0xe0a089c11302a5 0x42c0774c55821e)) (q (w 0x34e24e80d298af 0x2425bfcb7f0bfd 0x13b43174c59893a 0x317620f83a298b7) (w 0x2d6a46dc8db131d 0x255c3a6861f16c6 0x2d1e1558b4696b7 0x17e42438b8b0121))) (q (q (w 0x124c26d882698bf 0x13c029846708e6 0xe2434c4c6180a2 0x5f40dc880e8d33) (w 0x6f430781b898c7 0xe82307c06b00ce 0x162443643a187a6 0x319e08a809098cb)) (q (w 0x276a634c24f15d1 0x3c25ebc47317ae 0x2c2904c6b811e 0xd6c31f4c6d801a) (w 0x113407e88d898df 0x31c65d2850b0a1a 0x2eca639c5771441 0x45c0214bb388de)))))) (q (q (q (q (q (w 0x1abc3e54c758842 0x11ac2368bec98ef 0x235c24984990b4a 0x10a5f6c9171346) (w 0x156a63cc32d065e 0x2e7c4454c7b83ba 0x1e6263ec8751122 0x15842a347998be2)) (q (w 0x14cc169861298ff 0x320e12485e69903 0xd2c1618b2f053d 0x32162e6882e965f) (w 0x204c643c08d0905 0x169c5f488d89913 0x13cc4cd85790aee 0x1d8c569861f141e))) (q (q (w 0x1eac4be8957125a 0x1f4c2ff87a30f42 0x322e27187ef00ba 0x25245a1821b1751) (w 0x1254413809f0136 0x14c233847318c2 0x174028804f0fa6 0x1e844d1892d0fde)) (q (w 0x115c2884b438bfe 0x30dc647cb0b191b 0x23a43a188c70256 0x13cc4cd85a7006a) (w 0x283c2e68ad30aee 0x1f4c28c851d03e2 0x26144be87ef00ba 0x1d8c3d0892d0f46)))) (q (q (q (w 0x2d0c50085ff0f56 0xb3440b4a019046 0x25c2d280d911fe 0x2a4c24c852b11ae) (w 0x1743e983950d32 0x2d0e4d1806900ce 0x266c32c812b0d0d 0x11b423582190b4a)) (q (w 0x124c24c852b11ae 0x24b43f7805d0fa6 0xb8c59c4c919346 0x2b1c29a882f033e) (w 0x203c64883b5103e 0x59c035806702da 0x67e5a1851d1912 0x207c04b847701a5))) (q (q (w 0x31844f684951526 0x67c034806708ce 0x2614500880b1046 0x268c3d488f90f46) (w 0x34e27185ff0f42 0x34e06984c91915 0x3620cfc25d0bf5 0xb8c06c4477815a)) (q (w 0x2a4e24088229403 0x2b1e2348b871291 0x93c1288a7d102d 0xe141a8833494fb) (w 0x2d0e4c287469673 0x203a5c3c2ab1271 0xb941758817168e 0xb6c05c83351536))))) (q (q (q (q (w 0xe401b80530ada 0x1fbc02e8051009e 0x1a44f84c898c2a 0x324640d89f180d6) (w 0x18541548a590f3e 0x292630a8a491912 0x1ac2af85651549 0xe8c5494a5980da)) (q (w 0x29244178a938a62 0x184430685f50076 0x17d401d8a929493 0x20dc64286110c1a) (w 0x32143268a499492 0x2812329ca490ca6 0x194e3298a498a2a 0x2992549c3a3090d))) (q (q (w 0x29442924aa589c6 0x15944f189fe9913 0x324e2b689e493c7 0x115a64ac74108ad) (w 0x34c41940fb81f6 0x1743e988e081a7 0x1b9c13d4c978fde 0x9ee4c489570646)) (q (w 0x20aa373c5770c3d 0xe5428c85650a2a 0x17d452488230902 0x273e3298833139e) (w 0x15b4417864b14b1 0x20dc3d189570c3e 0x273c2648c8b0bfe 0x17fa329c6531066)))) (q (q (q (w 0x6c4150435f86be 0xdd40dc49cf854e 0x322e0a4850c9493 0x172264cc561146d) (w 0x2b2a215c42b086e 0x194c26085fb04ba 0x27c27a84949597 0x16641a186309937)) (q (w 0x32760ad83128b33 0x327e1da8bed0e49 0x1252650c95f102d 0x27b2651c6330256) (w 0x3ba652c46909da 0x329e027803703ba 0x32a60e181550381 0xa02655c7c90c61))) (q (q (w 0x146c656c31502ce 0x2a02657c565142a 0x11cc4134cb184b6 0x2ff62738bfc9967) (w 0x32d6208840b0a25 0x321265bca8b0c61 0x32124d0c8231342 0x262c0484c858c9a)) (q (w 0xe8c2448cb99716 0x321430680370076 0x1dca65dc9a11046 0x2445494773849e) (w 0x127c30680370076 0x248c5288a749527 0xc9c4cd83670f8e 0xb6c1c28387066e)))))))) (q (q (q (q (q (q (q (w 0x1ac0348051009e 0x243c4fd4a758c56 0xffc34585870be6 0x119c2398c611566) (w 0x2ac53a80b91526 0x14402780530076 0x138c40f83b5093e 0x208c6428cbb0b06)) (q (w 0xe8c24445839342 0x34e2c180d29343 0x27da4fdc167146d 0x1aac1be4a758b06) (w 0x1c82355c06b00d2 0x233c12a89f9122a 0x1fbc02e87d31242 0x329c18549159612))) (q (q (w 0x245440d88d104ba 0xaa41b882c3102e 0x23743b18bcd0d56 0x1e843d58acd125a) (w 0xc54415882f14ea 0x27a42b685770af2 0x1aae4ab861f0c46 0x13fe239865309fd)) (q (w 0x14c35584cb104e 0x272c411804f00a2 0x237a355c5831066 0x2e402e87d30a8a) (w 0x14c028804f0d56 0x29d43d1895712fa 0x1bc3f787d311c6 0x1e844d1849d103e)))) (q (q (q (w 0x245606984e314ea 0x24544d1846d13d9 0x34c24e881f09c6 0x34e4118a750f42) (w 0x1a4165834b06f9 0x1664463491580d6 0xe0c40b8a7d183e 0x133c18a88e9122a)) (q (w 0x15b454b864f0e8a 0x1a402e87d30b86 0x24b431587ef00d6 0x15145b187a111ba) (w 0xaec53a87a312ae 0x14402786ab0172 0x16662c1883300a6 0x29f61278c1f17f1))) (q (q (w 0x133c48a88e9102e 0x1f4c3a2861f062a 0x2d8c15d87ef00ba 0x1fbc02e8a7c922b) (w 0x85c2934a7d8576 0x14aa549c5a70c62 0x1c241e18ab3830e 0x13a4288863308ae)) (q (w 0x29f454988c70292 0x19fc47487430d86 0x166448a8577006a 0x23e43f7805d0fa6) (w 0x1e8446e892d0f52 0x64c3d587631302 0x1e8c4ab854516c6 0x34c40582bb14ea))))) (q (q (q (q (w 0x14402786ab0172 0x16662c1883300a6 0x19fc3898b57068d 0x2f3431784cf086a) (w 0x12402584e712da 0x206c5b185450b32 0x1e8c4ab805d0fa6 0x1d8c3d089a3125a)) (q (w 0x34c4058a750f56 0x14402786ab0172 0x2a4c390404b80a6 0x12c1a084f3062e) (w 0x2e43f7805d0fa6 0x14c028804f0d56 0x1ea447c87a312ae 0x12e53a87a1125a))) (q (q (w 0x7cc0418081192d 0x17c41c6827304ee 0x34c40582bb1312 0x160c419851d081e) (w 0x12c4078a6b02da 0x14402786ab0172 0x29d43d1898500a6 0x5242748510862f)) (q (w 0x14942d28bb108ae 0x238c3a183891882 0x1d344fc803504a6 0x1f4c5b185450b9a) (w 0x23e44ab87ef00ba 0x202c3d587630f52 0x5b428e840f01a6 0x2e4025880f14d6)))) (q (q (q (w 0x14c028804f0d56 0xc5c53a87a3130a 0x34e36d82348097 0xa5a18bca050901) (w 0x55457e440f849e 0x8d22c1c15d086b 0x207a2ccc7230dc6 0x2841ef8bbd076a)) (q (w 0x5742fd8467077a 0x19c029817d0362 0x205c1ca865300da 0x208c04889a08363) (w 0xec0de860f0a6e 0xee0358067006e 0x318a0d8c2d30361 0x295414a829b032e))) (q (q (w 0xc5431080a10f72 0xe1c40d833704aa 0xb6c2328385102e 0x1ac03480671536) (w 0x65e025883702ce 0x17ea307c56d12e6 0x1dec3458c6118be 0x207c25183b50a56)) (q (w 0x6c430986150a6e 0x29ac407803b02fa 0x14c306860f0172 0x194c028804f006e) (w 0xe544b98167015e 0x8d201dc56d0a32 0x23a459486dd0b2a 0x1f4c63984550a52)))))) (q (q (q (q (q (w 0x2aca0d8c56d00ba 0xe740628389013a 0x16542c987210292 0x1ea447c85190fde) (w 0x27e435e87ab1302 0x19cc00f80350e46 0x1f4c02e854511d2 0x1e8c4ab82bb16c6)) (q (w 0x7e2b68a6b0bfe 0x149404ec3890739 0x1f4c01a8723003e 0x23e42b6851900ba) (w 0x255c5b185450f52 0x27c200fc5ff0f46 0x2692307c81b062a 0x14640d8801f081a))) (q (q (w 0x29ac2a287a91582 0x255c15d8b630ada 0x13c05c85ff0f46 0x1e620d8c05300a2) (w 0x290c24c8b290a46 0x28406085070a12 0x13c055895f102e 0x1e844d188dd015e)) (q (w 0x3062ff87ab1302 0x209c239848700fe 0x2a5c26484cb1046 0xec41981b113ce) (w 0x20dc028804f00a6 0x15b428c83950096 0x2ac15a8ca08077 0xefc00f88130182)))) (q (q (q (w 0x1204243807f094a 0x132c411882708e6 0x13c02984c9099e 0x14641ca80af00a2) (w 0x20dc32488330ada 0x20cc54b803b0096 0xec02588370c92 0x17b42d58a1c803f)) (q (w 0x12c41b806d00d6 0xe541de83dc8077 0x31844f587468183 0x11cc41383b50996) (w 0x14c28c8395062e 0x15944118051009e 0x30428c41b19056 0x19c02981b1103e))) (q (q (w 0x19e415856500da 0x1594264860d1539 0xc5432589f080db 0xaec5ff87451036) (w 0xbc03680668183 0xd4431e402f9056 0x16ac036c64b00cf 0xc5e1dc8b768363)) (q (w 0xc9c4f843dd8e42 0x203c2e288168a13 0xe0c27582c3066e 0x23743108315070e) (w 0x17fc3d187a112ae 0x1ac03481971066 0x192c284881b14b2 0x12c41b801f105e))))) (q (q (q (q (w 0x241c27f84fc832f 0x13fe2d5804f00a6 0x13fc41989e7032d 0x20dc325802f1046) (w 0xbe00f882f0096 0x203c29980c11065 0xec01780b902da 0x13c029864b14b2)) (q (w 0x20bc025883700a2 0x296428d402f803e 0xbc325804b106e 0x12c41b801f105e) (w 0x132c6598822803f 0xbe028804f00a6 0x20dc2ff86491065 0x7c3b687a90096))) (q (q (w 0x3062b68b468077 0x20dc2b68a59105d 0x1a5c00f41978096 0x2b2a27fc03b032e) (w 0x3242284c60d0cde 0x209c28480b90636 0xc5430f84cb005e 0x144027805309fe)) (q (w 0x20cc3dd804b106e 0x7c3b687a90bfe 0x1caa00fc03b032e 0xee16e849d011a) (w 0x13fe2ff8a451879 0x20dc3b2860f0c41 0x26244ab81970096 0xdc59c83868a13)))) (q (q (q (w 0x171603580690072 0xb8c40785091285 0x1ed400f880b0b8a 0x14c028804f0172) (w 0x2fea284c04b106e 0x142416c8387062a 0x202c0358069032e 0x155a0cbc833003e)) (q (w 0x1274241450983ba 0x20dc325882e8c1b 0x2b2a0cbc1970096 0xbc18a88270c6e) (w 0x2a5c31084c90996 0xb642ff87a312ae 0x20dc028804f00a6 0x20cc00f880b0096))) (q (q (w 0x205a017c1970ada 0x18841ab87b912ea 0x206c19a831b06fa 0x1ac0348039006e) (w 0x15b4419804b106e 0x13c01780b9032e 0x27da01bc05300a2 0xd441be83150b02)) (q (w 0x20dc0358069006e 0xde0cb856d0096 0x203c40b879f168d 0xdc15482e3059a) (w 0x65c2b6802f0172 0x174028804f00a6 0xbe00f880b0fde 0x171201bc0971879))))))) (q (q (q (q (q (q (w 0x202c025883705ce 0x20dc324802f003e 0x208a01cc02f0096 0x7c405802f0cce) (w 0xd5c14f401f8072 0xe63248b8a805f 0x1df2025c64d0c35 0x1e64521404f981e)) (q (w 0x14e18d862080a3 0x17604682dd0509 0x17ea034c31b0f39 0x96c57e406b88ea) (w 0x126417b899a8173 0x9841b0829e832f 0x1374265850a8b03 0x183e12a874c8b8b))) (q (q (w 0x2c32017c2c3005d 0x145463d46158716 0x18de0308aae8c37 0xc2329c013174d) (w 0x545d440318c56 0xf1e5c683c68ccf 0x16e62dc80590b75 0x16ee00f81090085)) (q (w 0xc22b3c56717a9 0x64c624403184ce 0x16e00f805a8cdf 0x840e042298452) (w 0x1a5e01081c28ce7 0xf841f18419074d 0x16d431d46ab877a 0x1b0e2db8af28d7b)))) (q (q (q (w 0x135a371c1430451 0x131c25f810d083a 0x104c125479d93ba 0x319443744138876) (w 0x1f4e2b6888c8f6b 0x3ba26bc03d09ad 0x1fbe26384bf021a 0x214a3d3c7a710a1)) (q (w 0x1fe4060480b82da 0x2234429881910ea 0x204e5f1861e901f 0x205e432825510c5) (w 0xed440dc59b15d5 0x27e436881c8903f 0x208e1f3890a8393 0x27a2413ca8513d1))) (q (q (w 0x1ec072482b8176 0x20ce2e6886e905f 0x20de19e82550535 0x5a2483c7c5119d) (w 0x16c431d41698876 0x5c60c18170922b 0x19ca4a1c2b510c5 0x166c43646738a6a)) (q (w 0x25d6075831092db 0x31424f3c13b01dd 0x2c524f5c2e50c9a 0x15524f8c8f90f92) (w 0x134c26249f78a2a 0xd260a28348940b 0x1ec604482d90f61 0x80610182010511))))) (q (q (q (q (w 0x244e00f8913178d 0x23ba50ec01f18f1 0xb1c48948ef803e 0x17e40ba8284948b) (w 0x1354269804294b3 0x7cc1924a75803e 0x23b600f88ec94fb 0x92021c01f0085)) (q (w 0x7c0114025803e 0x1bc600f86f08047 0x2c8a504c01f1411 0x7c63a4a9b803e) (w 0x2a760e8830a803f 0x2ba2557c7071621 0xd441854ab3876a 0xcac19480429597))) (q (q (w 0x2bce1ac805a959b 0xa02586c1d900b5 0x299413e4b2382ea 0x14c45804a658b36) (w 0xb4c30b4b018936 0x14f2594c5370936 0x26e64dc89bb0942 0x12fc07583fb0085)) (q (w 0x2d1e23989db1673 0x10a59ccb390981 0x8125d3c3330662 0x16a2f1c5e30bb6) (w 0x2bd431e8ba98b62 0x303e166802a97f3 0x82260fc5a31845 0x255c3464c2383f6)))) (q (q (q (w 0x2ea62d98ba89893 0x19ea628c33302a5 0xd4c02d4c618d76 0x2cd41c14c6386aa) (w 0x31d61a5830c98cb 0x31e624380c90901 0x39263dc31b12b9 0x1c2c17d40e58d52)) (q (w 0x18f2385c31b00a6 0x5e41444c858c96 0x325e12c89289923 0x32862d685af00b5) (w 0x1fc480c90104e9 0x1e4c2624ca7890e 0x142659c47317ae 0x28da028c7470de6))) (q (q (w 0x167c2934cbb8ada 0x10419a4cbd8302 0x4ec0564cbf807e 0x50409d83129983) (w 0x25d650e89749987 0x9742ab857b0de2 0x331e2108554998b 0x1122149c8cd0525)) (q (w 0xe9c1d28419079e 0x212a664c4bf08e6 0x1e8c2ff88810ee6 0x2bfc43e4ccb8de6) (w 0x228a666c87710fe 0x136445388a10b1a 0x186c2dc8cc88b1b 0x186c2c6835113ba)))))) (q (q (q (q (q (w 0x16361a8839513ba 0x17fc459858b1175 0x1d9c3b6892d0f52 0x333e4ce85188b17) (w 0x334e45c8cd18c66 0x2b042ff8bd30b95 0x18cc3e387c912fa 0x814117858b161e)) (q (w 0x59c2c5852097a7 0x2b9c26c833717a6 0xcdc26c8ae719a6 0x12fc29c839f0086) (w 0x11cc1a883950c36 0x2f5c18180eb0612 0x90c10245218b1a 0x22dc5fa886e8b17))) (q (q (w 0x5cc2c54bd390ba 0xfdc07580430a76 0x2f5c18483030a42 0x16e422445218b1a) (w 0x266c453458b8c36 0x22942ff87a1125a 0x334e53388a68b73 0x6460b2834b0321)) (q (w 0x2262668ccd1114d 0x29944584cd5876a 0x11dc0484cd79172 0xdbc1b9834b08ca) (w 0x22e21b7c057040a 0x304441437389c6 0x20d4403886110e6 0xdbe509836e99b3)))) (q (q (q (w 0x10c1e983d70906 0xc2425f83f70746 0x11cc5eb830301d6 0x336e13285210b1a) (w 0x22e44588cd51035 0x2c6457f481b95ce 0x337644e88b5161e 0x206c66e8ccf14cd)) (q (w 0xb7c591481b95ce 0x120c1b78042999f 0x206c1e983d7073e 0x336c26c84410c36) (w 0x3ac1848351072a 0x16342398bd70606 0x24a1b7c2650a42 0x21ca290c2871562))) (q (q (w 0x22ec4308afb17ea 0x2ac64ff88b28b1b 0x2b7c4be8cdb8bfe 0x163466ec6330f8e) (w 0x337c509852099bf 0x22ea670c265066e 0x13dc6704ce386be 0x131425f830309b2)) (q (w 0x16c46644ce18c36 0x25946554ce589ee 0x5940be858d12cb 0x32ae13283370a42) (w 0x32ac0b3800319c5 0x332418483030b0e 0x17d430d83370986 0xfc1d2853519c2))))) (q (q (q (q (w 0x27746728395074e 0xc040c8400386de 0x148466f419184ca 0x99402c83370322) (w 0xc9c188419189b2 0x12ec0c8817b02ae 0x33842fa8ce50006 0xfc020861b0a6a)) (q (w 0xe541d389dd074a 0x2292001c36f04ca 0x14c41d241918bfe 0x22ca001c36f0006) (w 0x240c58743018b36 0x27fa481c8bb0bfe 0x26764598c43133a 0x9941238a130409))) (q (q (w 0x15945fa4cab8086 0x12fc1fb8caa9993 0xc0c075830908e6 0xc0e1b7800317ae) (w 0x336a655c2d9178d 0x2b7c4be83950c36 0x136419b86330f8e 0x186c1ca83511206)) (q (w 0x1262181c3030882 0x22741da8b0f1686 0x21b40b6885a99b7 0x220a66fc51d13fe) (w 0x337a5b2ccdb16ca 0x1f1c3194cdb95be 0x2e2c5b28cdb19c3 0xcdc1a584650c9a)))) (q (q (q (w 0x136430d85330a62 0x33945098473097e 0xc0c29883a3082a 0x11cc1b78265072a) (w 0x337448140038006 0xdbe27b84c28607 0x3bc1b783370b71 0x15c4ee83a7007e)) (q (w 0x2b9c66845b98006 0x130c26c844713ee 0x3bc1b785b90a62 0xe9c4ee83a5007e) (w 0xc02b8337072a 0x16e6161828086df 0x29944504b65974e 0x21b44c7886699a3))) (q (q (w 0x2a465488afe99bb 0x9443654ce3931e 0x339e4c28cde8d97 0x2614674cae70a31) (w 0x33b61e9848299d7 0x2272677c16706bd 0x3bc5eb4927924e 0xc1b783a3007e)) (q (w 0x110c2f54cf180ae 0x21bc4f88cdc99e7 0x4240774cf590e6 0x23c0bb804299ef) (w 0x223267cc26316ca 0x33f64488cfb8b9a 0x33244454cff8002 0x120a680c03110a6))))))))) (q (q (q (q (q (q (q (q (w 0x15c2398bd719ee 0xc1b78cf107a6 0x51409e84c28007 0x18cc30088ba86df) (w 0x1d9c3b6892d0f52 0x26764ce88ba99e3 0x14743b3892d19a5 0x130c579850299a7)) (q (w 0x27741b7803f01de 0x220a681c003074e 0xae443088bb042a 0x85643088bb10e6) (w 0x341611582250aad 0x341e0008b73111d 0x60c3b3891711c9 0x22d445c8883161e))) (q (q (w 0xd3402d4d0990c2 0x343626180ed1a17 0x33a63e38adf19d1 0x277468681451a15) (w 0x16a681cd030006 0x343e1b18d0d86ca 0xe8a688c1d702c9 0x3bc67b803f19da)) (q (w 0x15468184731966 0x344c28a8d049a27 0x51409e89da9a27 0x21fc61388489a2b) (w 0x16a613c85d1132 0xc6818d151a26 0x345e0bb82049a27 0xc6818d151a15)))) (q (q (q (w 0xf3c1d240039a26 0xf4420c83a89a07 0x342e2e688b68753 0x1e8a689cae70c41) (w 0x2294675c5ff19d6 0x346e00088869a33 0x1f1c4be86011561 0x2ac66788b0f0c66)) (q (w 0x33c61e8841908bd 0x219216ec2dd0505 0x222c44788531992 0x19344984cc98002) (w 0x220c15788729a3b 0x226c2b2881e9a3f 0x31ec438481f9166 0x31ee44788b3116e))) (q (q (w 0x33a64818ce91335 0xa12690c80b10c9 0xe541814d2384b6 0x158c4464d25866e) (w 0x294c5154d279116 0x5fe1da817e9a53 0x130a695cba7050d 0xb0c20a8d2319ee)) (q (w 0x19bc42f4d2d96ca 0x852337c88f1176 0x856448888304aa 0x228a63ecc7d10a5) (w 0x211a697c8a112ba 0x5fe44b885b02fe 0x34c645d8d1f0c01 0x33b2685cd0b1175))))) (q (q (q (q (w 0x12fc260859719ee 0xc242624d3388e6 0x34d62aa85590bea 0x22e269bc5310b7d) (w 0x25dc3e34d3999b2 0x34f650e82869a77 0x436086813d01dd 0xa4f2cae713c9)) (q (w 0x1ea40c84d3f93ae 0x22da6a0c51d0eda 0x1e4c2634d439926 0x131a6a2c057027a) (w 0x2eba086c793021a 0x2a826a3c64b0b62 0x350c550c9cb15ce 0x351e2648d471a93))) (q (q (w 0x18ec22180ef098d 0xf440868d470c92 0x135420e83950746 0x11cc6a2800314ea) (w 0x13dc579410d9a7e 0x178a086c10d028a 0x2ebc4ce836d19de 0x89411583371a92)) (q (w 0x8140bb8cfe8bc7 0x87e10f822506da 0x14dc10f898b19fd 0xe541d185e30a62) (w 0x11e40868a750992 0x34fc02c8cf1083a 0x19345d7421f8006 0x2ebe20e83a28bc7)))) (q (q (q (w 0xb0c1414cef8006 0x33c620e8ba704c6 0x33246788d4506cd 0x11cc10f847f0a6a) (w 0x34fc677810d0006 0x43419b839519d2 0x44f1888a843f 0x33c60bb828893c7)) (q (w 0x14dc4f182db174e 0x13241ca821f19de 0x34fc53a847f083a 0x349210fc10d0006) (w 0x33be10f84d9021a 0x206a692cba70505 0xa0c4f1481b872a 0xdb440d853704c6))) (q (q (w 0xd9c2f182cf1262 0x140c02c843d088e 0x87c26c814519de 0x11fc23c8a75021a) (w 0xc26483951a7e 0x2f142da805a821b 0x275c53a835b06b2 0x16a10fc003021a)) (q (w 0x2f142d785ad06aa 0x223c690835e8bc7 0x1e04683481b8002 0x14d42f18a03042a) (w 0x29d423983370a62 0x16c28a8776842b 0x17fc6a145e383a6 0x266c4d288b88eef)))))) (q (q (q (q (q (w 0x1e8449687a312ae 0x1dde26483370eee 0x29d41b3822b1789 0x15469b8bc486cf) (w 0xc643bb836700ae 0x11cc53a821f042a 0xc1ca8baf13ae 0xb1c691410d821a)) (q (w 0x87e12d8b64842b 0x2bfa1b3ccdd10dd 0x226c45b8c7b1636 0x2a7c43647779166) (w 0x229a3c0caa910de 0x187a4f1c8a11886 0x224258dc7811a4e 0x2aa44384b658002))) (q (q (w 0x19244c54baf911e 0xe8623c83a099bb 0x20fc0c184e31849 0x214c4488865110a) (w 0xff42df447990ea 0x34140ea85570ab6 0x33be12e8d3c984b 0x1802673cce70f45)) (q (w 0x1de247acae711ea 0x4323bcc4f70b6a 0x339c5b94d0586a2 0x33ba2f1c5e3133a) (w 0xd3c1a585e302ee 0x107419b8395069a 0x341453a847f021a 0xe8a2f1c0031a7e)))) (q (q (q (w 0x24f445c4ce78a6a 0x330406b8112927b 0x17dc0da8311070e 0x33a40ea8c25040a) (w 0xd3c1a583290486 0xcdc1ca83a307ae 0x29d423f83a1021a 0x10742f18ce70c9e)) (q (w 0x6d60018d3f1a0a 0xe8a1d0c3951a31 0xe544f245e38a62 0x10740da85e30992) (w 0x145461249e58006 0x4341d38a7506a2 0xc20e81b50bc6 0xb6c141400393ca))) (q (q (w 0x16442cd88b0821b 0x34cc02b8792836b 0x9042f549e5897e 0x23bc2d98c84984b) (w 0x2672660c003186a 0x26764478881067a 0x165c1d1841d097d 0x34165a4851899d3)) (q (w 0x1d32693c9ff1115 0x9545268b95091a 0x24b446e8c7d1a0a 0x1ea43d0898511f2) (w 0x34de5a885ff0f46 0xb0c4f2847f0505 0xe7c1318cc9174e 0x27a269ecce90f3a))))) (q (q (q (q (w 0x34fe45a8b0f1186 0x36a69bcd371339 0x34dc16c8c199832 0x132423f8d3f1992) (w 0xe543ce8d3d13ca 0x14d467483d707a6 0x349a69eccc119d2 0x2614693cd05067a)) (q (w 0x17fc5a887a31562 0xcf41588ab09a7f 0x223c42f88811096 0x2e4a558c9031a7e) (w 0x200444584f315a6 0x146400581f113fe 0x24b41e6863306be 0x1e844be89851386))) (q (q (w 0x207c2ff87a30f52 0x24b469386329a7f 0x349e3d187a1130a 0x34fa6a2c99d0bfe) (w 0xe541d189030806 0xfc5774d3f89b2 0x275c1d389dd098a 0x352e1ca89029a8f)) (q (w 0x24b431782c312d9 0x25b615486010f42 0x11fc0478aef1965 0x1f0c1528155050a) (w 0x25b26a6c2631992 0xb0c000496d9a02 0x33224b6c96d111e 0x25b46a68263148a)))) (q (q (q (w 0x13646a3839f1a96 0x340657784c4948b 0x1804154825f1225 0x240c4ce8d271a0e) (w 0x29145588d47073e 0xc1ca8d3f0a6a 0x244e69e84d91982 0x245c46e87990a55)) (q (w 0x1d9c0c182b3127e 0x2bec430888304aa 0x267644888bb161e 0x21e2522c13f19ed) (w 0xb6406c4ab1867a 0x240c66489471a6e 0x130c07789e70266 0xa7c0be8cd0928f))) (q (q (w 0x16a4b6c4d912da 0x240a0c7c29f031e 0x35144ce496d92da 0xfc4a384d912da) (w 0x25b62718a64928f 0xf4c1eb8535128d 0x275c1d383a513ba 0x330448985f908e6)) (q (w 0x205a489c003072a 0x33dc1434817949e 0x13045e285ba928f 0x16ac0018c84933b) (w 0x291426249e79226 0x138c4c34a4f897e 0x4ec0ad82a69983 0x33465e280429993))))))) (q (q (q (q (q (q (w 0x74c2ad4d0781d2 0x27744fb4d278a2a 0x145458685569a6f 0x293c1fe85029a7b) (w 0x279c69b8d330906 0x3284489853f07a6 0xc6c17e4d379226 0x10546808ce89a7f)) (q (w 0x34dc6738535007e 0x206c0478cd09a6f 0x27744f383950906 0x165c1e983fb19ce) (w 0x33464898d37023a 0x23c5d38d170085 0x17642a9881b0906 0x165c67383d319a2))) (q (q (w 0x34dc08e83fb13ba 0x33464f38913072a 0x10746738a031035 0x244c1ca89e719a2) (w 0x161c66088a493cf 0x53c57e4cd18552 0x206c4538cd1070a 0x17642d68157161a)) (q (w 0x15542ad89f50b56 0x11cc1d289dd0a6a 0xe544f385f50bf2 0x14ec40dc9130006) (w 0x279e22187929227 0x27946598a450905 0x27d61e9853893cb 0x12fa668c4c91a91)))) (q (q (q (w 0x277401f8ce79a02 0x8f41bf4d01874e 0x35162e6887e9a6f 0x27926a3c1790501) (w 0xe546688d0113ea 0x279c25f49e59036 0x14c43649f58c8a 0x230c0294cd19116)) (q (w 0x27942398d189a03 0x2624f2c81b072a 0x4ec0998a031402 0x1e741eb84831a66) (w 0x244c40d853907a6 0x812500c9e50982 0x5840b9815d1492 0x145431f85fb0486))) (q (q (w 0x2234554886e82bb 0x34aa6a4ca971493 0x255c6a44d2b82f2 0x29d26a4c5ff0f46) (w 0xf5c0018a0102ba 0x279448985390f3a 0x1542df415d9036 0x120c699899d1403)) (q (w 0x5924cec4bf07fa 0x35246854d4b82e6 0x353412f8d2a9a9b 0x2674264847f14ea) (w 0x14e43ce839f07a6 0x206c4f2891302ba 0x1f4c30e82fc82bb 0x1c1c4c28d490a32))))) (q (q (q (q (w 0x1e7640b85ff0f46 0x13e402d85b71a79 0xf3c1e8877902ba 0xf3e40d89e50a72) (w 0x21c2489c5b716d1 0x18bc49e4b6980a6 0x1e8c3d08985125a 0x1cae0a8872a9a57)) (q (w 0x164443f8a4d1119 0x2614496893d1a9b 0x34ae3d187a11a56 0x283428183fd13ed) (w 0x206c4f2815d079e 0xa9c69585fe9a9f 0x14542ab815b02c2 0x16fc68584d9072a))) (q (q (w 0x353c02b80550286 0x206c001815d079e 0xaec41e415d93ca 0x89c2ad43cf855e) (w 0x111c2614d2b8aaa 0xa126a7c0ef161a 0x1e763ce8d5185ae 0x25404982d701b1)) (q (w 0x4cc09d8cc90f3a 0x229427c84c301ba 0x11cc2fc853b0b7e 0x353c02b8157038a) (w 0xf5c2aa855b1a56 0xe944ee803f07a6 0x17d423989d7074e 0xc1ca89e502ba)))) (q (q (q (w 0x954440415d9036 0x279c27b86408b7f 0xb8c3d2479d8f26 0x315240dc37f0706) (w 0x27b44494115822a 0x279e12a8ae893cb 0x19e262ac9ed10ed 0x24cc3ec46798216)) (q (w 0x33262d586409267 0x21dc43f88db10f9 0x353e07480429a57 0xbf417d82130395) (w 0x131427b87928397 0x8a415242138982 0x155c1148164854b 0x96c162828085f7))) (q (q (w 0xbee58682fa9aa7 0x18ba11dc23b0409 0x4ec2614b0d9a9a 0x355627188ba9a9b) (w 0xa026a6c1431a99 0x172a6abcba705ae 0x166c4504d598ac6 0x356e3d0892d0c5e)) (q (w 0x2cd44e84d5d8322 0x2fa65f48c709abf 0x339a6b0c11d01dd 0xb9c0a94d638bf2) (w 0x13e4583837f0706 0x262c31f863d197e 0xf4c29885370c92 0xe9c1d2803f0082)))))) (q (q (q (q (q (w 0x16a583c00302ba 0x293c3ce8d658b6e 0x21ba3cec4730906 0x284c6914c27984e) (w 0x3ba509c25b0592 0x165c01f8a0509f2 0x11cc29885e3186a 0xfc5778a049acf)) (q (w 0x11cc2cb83a319d2 0x13e43ce863c95df 0x337a3cec63f09ee 0x26943dc8adf1a4e) (w 0x21745ed886e9ad3 0x203c4324bdb9ad2 0x29d425a8bdb101f 0xb3c31f879d0992))) (q (q (w 0x2b6432482a905b6 0x359c57783d30a6e 0xc0ae8395160e 0x11dc6a680d88f3b) (w 0x36616d89bb06f2 0x32cc3c9805719ed 0x218a4ddc473149e 0x2c3a583c84f14ba)) (q (w 0x1ecc56f892d14ce 0x155466b8d130f72 0xa0426c8a0d062a 0x35340be81551a5a) (w 0xe544b1825b1502 0x2bf25edc2db13ba 0xb6c2ad815701b2 0x34144678c7c81b3)))) (q (q (q (w 0x1ecc56f8a51125a 0x2b9c0da86210f72 0x21fa06cc31501b2 0x138c49f8cd304aa) (w 0x119c2ad8cfb15ce 0xa04527816702ae 0x229c6b180d90506 0xfc4ee8bdb05b6)) (q (w 0x17d467340d9872a 0x275c3ce800301b2 0xf4c1d3803f13ba 0xe9429b853107ae) (w 0x14c429b8cff02ba 0x3663ce815d074a 0x2bf64798a6d0de5 0x1e744ce8a0d1789))) (q (q (w 0x11cc241808f0086 0x26ec06c839f07a6 0xf4c06c84730906 0x11fc6788a74933b) (w 0x57416d8ba7133a 0x14dc67f80d9073e 0x120a3cec79d02ba 0x2bba4cec473149e)) (q (w 0x11e23cec0d90f3a 0x107467344798002 0x14c42f18597007e 0x57406c84730f3a) (w 0x576695888081b3 0x148612e83270a41 0x23623cecd1100b5 0x55c6014a0d9526))))) (q (q (q (q (w 0x186c68c4aef84ba 0x2f6e06c89dd072a 0xe9c01f8aef0a41 0xebe1d789fe8a43) (w 0x148606c80030a41 0x10a577c9571a25 0xe7c63eca1d153a 0x31f2669c25d0a72)) (q (w 0xc9c3314c7d84ba 0x1e941cf853f19a6 0x23c63e8415140a 0x11cc0018c870906) (w 0x14fa331c0d90a42 0x97429f81751aa2 0x9741938caa98fb 0xf4c23e8c7c99a7))) (q (q (w 0x198e06c85210cc6 0x211c42d8c9f02fd 0x20a440088970fca 0x67c0ac846482ff) (w 0x198c06c852108e6 0x28745a68cee833f 0x67c20e847f14ea 0x364001825d0a42)) (q (w 0x14860ee8312833f 0x10c331c3291539 0x31f63428548969b 0xeba5edc47317b5) (w 0x24a4450886904da 0xe546a08cdf0ece 0x67c1d2853508ce 0x36430d8bdb08e6)))) (q (q (q (w 0x16f25edc47313ba 0x18fc31e84f71666 0x12ec2c5879c9667 0x17e42fa830d166e) (w 0x17d43248b328977 0x67c001817b0bf2 0x14dc29883a70082 0x162e5ed8473074a)) (q (w 0xa84599cb4b1a09 0x1ee40558adf0d12 0xc541bc862101b6 0x11cc2fc84670976) (w 0x18840da8a849697 0xa8418a84d91a12 0x3b46a6830d0986 0x364001860b1696))) (q (q (w 0x340c4ee83a90bf2 0xfc04a83d707a6 0xe9c020853702f6 0x14c42c58ae7033e) (w 0xe542398bdb074a 0x2b7c5998688812b 0xc5431089310f72 0xc3407684ba9667)) (q (w 0xe5457380951666 0x17e423380d90006 0xf4c68189dd0752 0xe9429b817b0a62) (w 0x162c1d38041033e 0x277430d847317b6 0x10a04ac0d908e6 0x12fc260841501d6)))))))) (q (q (q (q (q (q (q (w 0xe9e1d788b282f7 0x8e40dc82a911ea 0xe841cf804302e6 0xc540c480eb072a) (w 0x13dc02d81d70616 0x99410980ed13ea 0xc29d853907ae 0x27d211cc0d9012a)) (q (w 0x30921d0c0950006 0xe8447785b30c96 0xe8611c853f07a2 0x75c0c4823f0459) (w 0x165c672805b0b66 0x3b411c83a10a6a 0x25406c80030426 0x5ee331817a8427))) (q (q (w 0x6d4317423984ca 0x2b7c4968b0f0743 0x34621d4c7b90f66 0xc2c0e88043073e) (w 0xe541d48d13062a 0x131407584d904ca 0x2540018239176a 0x8e629c821301b2)) (q (w 0x99404a800302f5 0x17fc1d3417b81b2 0xe7c18a84d91ab6 0x3ac1ca83290086) (w 0xea65da84c50b1a 0x744021839f1ab9 0x14fc2c683a90616 0x3ac26c82650006)))) (q (q (q (w 0x2540bd8bb5098a 0xea6109819f01b2 0x238a1e8c3af1169 0x1bc4f688df00f2) (w 0x20043f288971616 0x18841e685650af2 0x25f44ab89c31346 0xf4e3d187a90f42)) (q (w 0x2c4008be9112d 0x27fc10d85790c3a 0xf34317851906be 0x26144e1892d0ec6) (w 0x1e8c3d487a10f56 0x207c2ff83d30bfe 0xea429a89030606 0x136411c8213072a))) (q (q (w 0x624116417b82f6 0xca4132830a8427 0x25459c81d50006 0x1482116c17b01b2) (w 0x9945a0423984ca 0x186c25e82388607 0x364001822d0753 0xc181417b82f6)) (q (w 0xea406c422d81b2 0x145417d43a98006 0xc1407681ff07fa 0xea425f84c11672) (w 0x8b604a80d9045a 0xc2c17dc1630bf5 0x99454e430584ca 0x36400183048753))))) (q (q (q (q (w 0x15940bf4305812a 0x2e2c66d87b90c42 0x14cc1d283d10c9a 0xc5426c83950a62) (w 0x8b40cf817b060a 0x18bc57787c4833f 0xe540cf83d1036a 0xc14116831509b2)) (q (w 0xe963238af4833f 0xe541e6cb8f1a25 0x16c1d28ae7062a 0x4740bd819f09ee) (w 0xc1404a822d176a 0x27c44bc419f81b2 0x22d444b88b1036a 0x178c57383cc87a3))) (q (q (w 0xc540cf84bf082a 0x2541ca822d060a 0x111c2f5409582f6 0x73411d417b887a) (w 0x21a40b68856833f 0x21e42038842845b 0xc1615988788477 0x251a1e6c5651115)) (q (w 0xb2c1be43d398ae 0x45465c43d78492 0x2b340cf8042880f 0xc2c10e837e833f) (w 0x105612e832705b6 0xc3a21ec49f190d 0x7360e684bb959a 0xdf2290c12118e1)))) (q (q (q (w 0x335a1c1c3830c16 0x162e42e887f0306 0xea22f1cacd0605 0x107400180d9159a) (w 0x352a001c09514ea 0x60c43c40d98312 0x275c04a418990ae 0x292c43840038006)) (q (w 0x28ac459409590be 0x135e02084d68753 0x8de39086db046d 0x1204243808d0949) (w 0x198e19086228c17 0x188c28681df0a41 0x1202290c4c914ea 0x11cc53a848718b2))) (q (q (w 0x23d61f384be903f 0x18c24a3ca75090d 0x116c2f549b5936a 0x245627b891493af) (w 0x27761da81890a55 0x31d24faca7513b5 0x7741884a4b84c2 0xc4254ec4c50bf2)) (q (w 0x2a742a88aef84ca 0x154454e4af5959a 0x2b3452545518622 0x214c1598874953b) (w 0xc6c12882f89667 0x11cc04789469673 0x21a41578878928f 0x219c15788769683)))))) (q (q (q (q (q (w 0x22f623988bc9697 0x1da43e44b8f893a 0x2fa61f3854697b7 0x151c4588b9d0b91) (w 0x1e8c3d486851582 0x309615e8846973b 0xd9a63acc630541 0x208c25f4c9f80a6)) (q (w 0x1a144ab89e90992 0x32e60b68a409047 0x30425d8c5a51761 0x1c8c3988035008a) (w 0x7bc08286150e36 0x27a450a890b081a 0x1a1466f8a411306 0x166c4e5898512ae))) (q (q (w 0x3232022c3bf094e 0x1a646234c8d8e86 0x337c2718b63006a 0x1e844c289571346) (w 0x15e42bb86010f46 0x21b442d8bf50572 0xefc02288290fca 0x107c00140458a7e)) (q (w 0xe3c2a64c47974e 0x1d3412c82f30ca6 0x13438983470916 0x1a140c181810026) (w 0x32ba12cc12f0866 0x96440a825b0586 0x166c4b38183130e 0x1e8c4c2898312ae)))) (q (q (q (w 0x310c3d488f91456 0xbce30087a1125a 0x966621859b04b1 0x15364c28957195d) (w 0x28aa389c25b1396 0x23e4496827d04b2 0x26144c187a90f42 0x205212cc9cb0bfe)) (q (w 0xaa455582590e26 0x1ad212cc2f30566 0x310c0f7840d020a 0x27a450a8a2b1526) (w 0x23e44968a4113fe 0x1ea43d0898512ae 0x17e441142f38f46 0xbcc2ff46b58a9a))) (q (q (w 0x3042179c80d0fae 0x7bc082842f1736 0x27fc50a890b081a 0x1f1c56f88271482) (w 0x18bc3e2868512ae 0x9641798a688e27 0xa12cc0450b36 0x1442179c39514c6)) (q (w 0x1d0c4638457186e 0x1b9a413c03511d2 0x2b4c41386e7899e 0x26144ab87631782) (w 0xefc3d187ab12fa 0x267c3f288011052 0x2f1a4b3c62f0b4e 0x211c12d8b8f188e))))) (q (q (q (q (w 0xaa415982bd10fa 0x259a4c3c85b0c02 0x22844c387a1125a 0x11412c885b09c6) (w 0x14aa022c53f0b86 0x146212cc0150026 0x255c4c285771842 0x261e0ea804292cf)) (q (w 0x149a5cdc4110a31 0x144a0c0c1810b4e 0x85c0d04c2188ae 0x2f465e88631041a) (w 0xc3418580eb130d 0x311e50e825d130f 0x144466dc73f08ad 0x33964908b9299bf))) (q (q (w 0x2f040c0899f104d 0x23e4496876315a6 0x1eac4be898512ce 0x17fc3d187a90f42) (w 0xefc2e187fd0fc2 0x2e32673c4e30a7e 0x215c2718ce714be 0x33c625c831099cf)) (q (w 0x1562214c4290a49 0x33c653a81d519e2 0x276c60d8d0719ed 0x194030851299f7) (w 0xe7c26984229a07 0x11762bd83fb08ba 0x188c0ea8315134d 0x209a4d3c4c914ea)))) (q (q (q (w 0x1eac3b1897d15a6 0x259c3d0892d133e 0x2e343d189851782 0x9640c087ab0ec6) (w 0x1ea44c288f91306 0x34161df85ff0f46 0x34122f1c45d0bc5 0x34162e1853f09c6)) (q (w 0x209c0ef89470085 0x24b43b18a93133e 0x25f4569896711f2 0x1e8c3d487a10f56) (w 0x1fcc3eb83bf0bfe 0xcdc2f147f3901a 0x9844c345e38c66 0x1f1c4be8b730696))) (q (q (w 0x44298acd0bc6 0x138c0018d050fe6 0x14fc0228ce708ba 0x23c67647f38b86) (w 0x33b653a8473128e 0x214a57ac0eb15e9 0x157c57a886517ea 0x14fc676800114ea)) (q (w 0x11743f9857d0de2 0x11629f804519ce 0x2d1a3f9c1d31a2d 0xd3c02d4b4794ea) (w 0x2292682c34d19cf 0x1a641ce4d09808a 0x16b46788d349a23 0x28746238d0507fa))))))) (q (q (q (w 0xa0a678c45d04ba 0x220412d82c319f2 0x28f267ccba7149a 0x149251ec8c708ae) (w 0x28f2695c5a50772 0x1d0e01a88e90e86 0x6044908d2b0dce 0x29444ab87631782)) (q (w 0x1f1c3e287cb15be 0x33c44478d5519f2 0x342422e8b8f1096 0x1fa429f83bf0b86) (w 0xc42f8831100a 0x9945044a3d808a 0xd2c4404a098a2a 0x1a24126824f130e))) (q (q (w 0xd4391839d071a 0x2545e08b63176e 0x1f1c3e28adf12ae 0x1fa41df8acd0bc6) (w 0x34246aa845d1062 0x11451e885f10e2 0x11451e866f0a7e 0x310c2198c2e812b)) (q (w 0x1dd43e283a9197a 0x178e4598831100a 0x1c4c3178a530751 0x22cc2cd88310fd2) (w 0x1dd45cf85e28753 0x22cc2cd82eb1046 0x178e25383a909b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139650057699387),(1,129758010237125),(2,1842008532686258180),(3,58487938591320069111708987278722465796),(7,180333329653767),(13,213307940339721),(14,145140366901257),(15,130306960498860),(17,11275534473),(18,13423018121),(19,13423149193),(21,102816686727318),(22,66525151559718),(23,1148518522441580710),(24,92367500042293),(26,15089778950057228369924),(27,22952468571),(28,140204444393625),(29,7859218298442515480729),(33,13691617436),(34,628948502250169389306566664313),(37,1121528813937426585),(38,14942214005766452543494),(39,13245014476742516326422),(40,125731753547593655125327897),(41,208914457518133),(45,13825851550),(46,7859128224800700661913),(51,140754603065531),(52,3984762463089160765460),(53,124259445407922),(54,140203907727547),(55,188022797180995),(58,1270064574820999191),(66,1243008891927830546),(67,11363460092572981239833),(74,5152346130433498389757170711593087),(76,98966449619093),(78,1459208065542316101),(83,103373414390132628451999768),(88,10920724722354997215240),(90,1657386792661917765),(92,7822248250201748045976),(93,209463274078240),(95,14020939660391073857581),(96,34154294474152943808544774),(97,693263348769253145902856716308),(104,14056689230934203318292),(105,1747423596542001192),(106,65289853400927223680278678),(108,8338730058269267935401),(114,14351828114618972332050),(125,2271830445472209030954462866440196),(127,1585329197550215197),(134,1121499673456427156),(137,121506840690840),(138,1153025970023932053),(142,990912328639266975),(145,103373488123058029636821012),(150,115463853326510728799469599),(152,1932095923363119136),(166,1297054836638056472),(169,88521290514584),(174,9150666053126790234166),(180,14027415752),(184,10773146265616138952741),(189,9445818463006825767088),(191,579416390875329325847397777476),(192,196821104582697),(195,1324087980348211239),(196,116560447733799),(199,7600914343464887795870),(200,25234964692),(203,572008834420686870),(204,9445579743086698168480),(206,59152836500852785484785768382091804676),(207,8707782039930974535836),(214,104465954168982),(216,140203907702971),(218,131957099847791),(228,188184417093060850713962348548),(229,777516413555760094553181618202),(230,7527127368818780119194),(240,163831125254187),(241,1342130966160039973),(243,12765570287405265018909),(246,479136349876861461947115259306474276438020),(252,8855509141299683492042),(256,1067454278904684692),(260,1080961229026328744),(264,1342104577746755623),(265,8781505959783715651753),(266,824258248618221716),(271,112162468438180),(273,14228611241),(276,131405465313438),(278,116560313516069),(282,1369121227842879528),(283,277322144661395775843974905862),(284,129205368479898),(285,93699573259359712713261094),(293,131955422773452),(300,2932743),(312,140754200363191),(317,1878031834496139293),(318,196821105074214),(329,421963096293715152957217802118228139442180),(334,824258248819531924),(338,72240918636317558076326038),(366,6936791021115222990996),(376,3252519),(377,195728707903685),(379,3137879),(381,14094319787),(383,15772303538),(384,1117021358972141679),(385,129205368488123),(386,954863184681312297),(395,188021790400537),(396,15772303543),(402,188185324230183448801647394820),(416,210015244214303),(420,1004406083547447455),(430,15089787958356128956422),(431,8120729636),(435,13208949749342891573300),(439,990912328102305951),(441,139654083772511),(449,9187527991886756577440),(456,1657386792661655593),(457,423388946467561504),(462,1459208065542299714),(464,1720507014755377246),(466,1148554810351902895),(467,1117021358501953596),(468,9150638972699784495194),(470,188021387845654),(471,7181205564),(483,7139687983347417645198686195736580),(486,128655343591482),(487,819738703185780789),(488,1144046262452551786),(489,6863004044820049281179),(491,8892186430823579590816),(494,963220715750951934851218014214),(501,208914793062453),(506,3383611),(515,77380439906779604790411413),(519,11437233557519181594646),(521,16107839691),(522,9445854466512661160111),(525,130306155331784),(532,196819964010575),(533,1657386792527847503),(538,7822248249102035116184),(540,1715923141249335328),(542,9187469457737460916377),(543,9445818463007429746864),(546,1827015),(552,549711876443420933127109247128),(555,12396716465226540220488),(558,8892389109851255054537),(559,114912791199944),(560,131955422757064),(561,131956362322120),(562,136901748498596),(571,65288783480752204265234568),(572,76774169080928034744500376),(605,918838790138970266),(614,208913316667445),(619,14832795821),(629,9445818436615727816864),(633,25636626511),(637,17047478490),(639,8120918038),(644,1071986469458690235),(656,4237620742017808836900712793882294824646787076),(660,1657386792527667248),(663,1612358492768223270),(673,4259921471595009711509078536024762669326188548),(674,25501802541),(678,1878102211831414891),(680,586854611130726393883439546522),(691,195720250826797),(697,14316384831183379365892),(703,16108069098),(704,1148520721666203814),(705,954864288220373144),(709,76775645036626712816648286),(710,9372063010806981525630),(715,13624737989),(716,1463696820017659944),(732,846777347407757476),(733,112161730027669),(735,1116992771199557683),(736,1153058409979224233),(738,193522570059856),(739,279798931323641768027426439172),(742,1040497),(753,614088989726615835176078344233),(761,28723265586),(771,752757008528485587979675664392),(773,74961518342881623808704693),(774,8117526774615043678356),(775,229253677801527),(778,178125917454405),(781,129758144315579),(786,71939757254721205549359317),(795,23575750731575332442406918),(801,140203907596463),(808,25502253133),(809,193138594917351635189179219972),(810,1769950938648330244),(811,1153061705090998345),(812,1787965337157812228),(813,62129789829193),(814,8120631301),(815,9445579743636118282393),(816,14794631044877875544068),(817,208913383727149),(818,3394471156330082484260),(819,2619644840543497879556),(820,66801158380006338719006884),(821,1657386792662171721),(822,3547433),(824,188025011920918),(825,72845197051658138817970329),(826,3252489),(827,63140905940658197167665842912078381060),(828,1153025970560802971),(829,14610163604140780027908),(830,14794640053176776130566),(831,14942204997467551956996),(832,28454830130),(833,423388947876896821),(834,3416427),(835,14610172612439680614406),(836,28253503538),(837,3514711),(838,25502253147),(839,508966137829752905),(840,193140408490507962174721302534),(841,3252501),(843,70125113957525223174865049),(844,188022797148227),(845,3252503),(848,102816686710948),(849,69825297244233),(850,180327490854917),(851,508967238280806460),(852,3186971),(853,8560262144282802593928),(855,3514715),(858,126038708035583304115535979),(859,3318049),(861,3252517),(862,1153061708111790287),(863,209465488818238),(864,1540276157235519513),(865,140754603040943),(868,3449129),(869,1414164371814653978),(871,27716534310),(872,3186987),(873,3219755),(875,196835533275215),(881,1076482920313839767),(883,3113037),(884,3449141),(885,25501851693),(887,3547445),(888,132507057873052),(890,116558433542167),(892,3468303168071438483481),(893,3547447),(898,9445818437715239444640),(899,3416379),(900,10330460438842279403528),(901,3984775975537310318618),(902,1540282755110592543),(903,3187007),(904,34156249865056302080851974),(905,314470019386552611748286955524),(906,188021991923734),(907,3383643),(908,3416411),(910,11363865418738669363250),(911,3252549),(912,14351918195407746891782),(916,62129789698118),(917,65289410679062857379946644),(918,210015244394575),(920,3187019),(921,3219787),(923,196819963994185),(924,3318091),(926,25502113852),(929,32154284990970113392250164659425571394690488516612),(930,66527701729336),(932,3449175),(934,27985068082),(936,1711487717651939436),(937,71032620136623418419798216),(939,117570913856781912274763782),(940,981884784526180375),(945,3514721),(946,1387141124581662761),(948,3481963),(949,9445818460807802511536),(950,3481957),(953,1396149973036736537),(955,74962256307214665867755640),(956,9408897943914786971846),(959,3383659),(960,14020606488584768946235),(962,12618527793107528466487),(963,855785096552530091),(968,65289410679062857581273238),(969,128656686538949),(970,3088753),(971,14631469149),(972,11437355163505415086118),(973,126043725959730191338496041),(974,68311909709055914700734622),(975,508939197244416041),(978,10805797016),(979,93094003535909572592468022),(982,139652272644191),(983,208914793013293),(984,103366241001625),(986,1080992565509873716),(987,115461338890421),(991,14056842373115293614154),(992,11363464597822077575204),(993,14966522007),(998,208914793062445),(999,27505239355246035083657239),(1001,131953878474810),(1015,8191340772507713487006),(1017,8707921652069581586605),(1029,837761893560393765),(1031,8855274924978914787386),(1033,59379802587186),(1035,102266796671027),(1037,9445588753034396377243),(1039,66196547842207636906147996),(1041,15385584477001659301995),(1043,285878490687998378445236291917945628822413241615433732),(1045,58830181072928),(1047,10404224894390134603803),(1049,131953475969076),(1051,11437553315291882373142),(1118,8080646798915438813337),(1119,65288746528717261354745992),(1120,66525956866098),(1121,3121509),(1122,15905792092),(1123,14462598659850004201478),(1124,100617260621977),(1125,193138595101778536932424335364),(1126,193138595433860469253046665220),(1127,1720444884026351671),(1128,104466155479194),(1129,9408897944465281007823),(1130,208921840746604),(1131,27716862022),(1132,1582216129875072045039775274549252),(1133,66528037658697),(1134,3383607),(1135,126951526156315762056364036),(1136,188186834870841032338734891012),(1137,1751936540138848260),(1138,196820165550118),(1139,277321540198485968529253335044),(1140,14499483139698522718212),(1141,195720653922372),(1142,8781708649255677542556),(1143,140202699612334),(1144,11437260579666835947561),(1145,11437260579666835947545),(1146,999920078253867083),(1147,544759813722670512407171031194),(1148,3481959),(1149,2941239),(1150,4058562950183015301161),(1151,23576488700422420093337604),(1152,4464382312605236477972),(1153,1144050660498456644),(1154,8744747603266966757530),(1155,1873567271356948535),(1156,3121515),(1157,199018987479114),(1158,1630365194897940522),(1159,130857655943355),(1160,2711877),(1161,9408902456310104449197),(1162,1153061708514418895),(1163,3383655),(1164,1387141124581662756),(1165,3088743),(1166,25300942918),(1167,1477224113386323976),(1168,25501851677),(1169,1121496924677259414),(1170,22012305413),(1171,1612428317998170150),(1172,27716632626),(1173,3514697),(1174,3383679),(1175,9445737372922148159647),(1176,140754200232119),(1177,1387207645035118597),(1178,572023680512016440),(1179,1153058407294771353),(1180,3984766966688788135977),(1181,1121515067961417897),(1182,1603421121427783748),(1183,59379131383858),(1184,1603343596931948585),(1185,6715425557287482589209),(1186,9187564043772244574344),(1187,8080633278769701159069),(1188,210015244476478),(1189,140200283381914),(1190,140204444549304),(1191,140754200363189),(1192,190221686366234),(1193,136904768684201),(1194,27985141820),(1195,3416445),(1196,25300918332),(1197,66526627987512),(1198,208914793455676),(1199,140200014946454),(1200,3481897),(1201,1121500773102297238),(1202,69826370846758),(1203,3416141),(1204,196821105123398),(1205,9445818437715440771232),(1206,8523702310),(1207,9482482240632663720090),(1208,136901949841558),(1209,23891681316),(1210,66196215737755668879589533),(1211,28253732937),(1212,24025874505),(1213,2892119),(1214,3449209),(1215,1153058409979510985),(1216,3514649),(1217,2916357),(1218,3416421),(1219,71032472495102539003814066),(1220,3416373),(1221,140754200232117),(1222,193137688850243785514731831302),(1223,196820165550153),(1224,2941285),(1225,3088737),(1226,3137889),(1227,1896077572711030825),(1228,3137657),(1229,25636626494),(1230,8117553799512148492474),(1231,210015244501071),(1232,8117540287063394943124),(1233,3383639),(1234,25502294108),(1235,7707904980181628924504500736606395),(1236,210562785624134),(1237,69824491888702),(1238,180325209153544),(1239,27717001278),(1240,1148554810352296158),(1241,520014602124716401344517034391482388234244),(1242,572017633064091710),(1243,140754200231993),(1244,9445854494000049094809),(1245,70730278001253668527489173),(1246,15704367109),(1247,210015244214327),(1248,2695289),(1249,3481929),(1250,3448953),(1251,69827109306430),(1252,7584055332),(1253,3407993),(1254,1121499673590669476),(1255,8597038522895112151190),(1256,140754602934455),(1257,84627500849882925092773908),(1258,140203706269759),(1259,77380144857966262764544176),(1260,855784546461098150),(1261,999920078253891738),(1262,1612405227046371401),(1263,3121273),(1264,8121057372),(1265,1720514711337467966),(1266,1540347634215796818),(1267,423383449647669303),(1268,25502244956),(1269,136905372663977),(1270,188022797254729),(1271,8121057348),(1272,24093122673),(1273,1121496924677242941),(1274,999919528095088794),(1275,130857723322570),(1276,14315015698961427202052),(1277,11073953900),(1278,24026341486),(1279,23891632196),(1280,1144046262788145311),(1281,15772303541),(1282,8080633286467893411994),(1283,11208171630),(1284,130857655845051),(1285,140754603065527),(1286,520010942184064508438453529965698366881796),(1287,25636626542),(1288,423383448909439001),(1289,1121511768218574996),(1290,25502244924),(1291,11363464596172608577555),(1292,11474127033020337799176),(1293,196817279442985),(1294,112162871140533),(1295,180324806451208),(1296,195720318132297),(1297,11437233557518980341782),(1298,210015244656747),(1299,28253716516),(1300,13209012771148224512070),(1301,196821105074246),(1302,193520221249616),(1303,59379131236388),(1304,70730351788228314702381210),(1305,1585329197416144969),(1306,544994932298260521),(1307,8121057316),(1308,1825610005947136739028914172723204),(1309,12101573059248231096345),(1311,140754602025055),(1312,23891632164),(1313,1540282755110592537),(1314,122608030015637),(1315,188572553150496),(1316,14020606462196490043484),(1317,103366643867802),(1318,1720444882952609847),(1319,8117553796212875280533),(1320,3449191),(1321,3137895),(1322,3449143),(1323,3137847),(1324,950360688593019028),(1325,1585329197550370889),(1326,196819963797545),(1327,2891897),(1328,544997683627786313),(1329,23892697156),(1330,69826169782310),(1331,210015244656734),(1332,69827109437534),(1333,195720317935657),(1334,1032507282617525101353203286052),(1335,140754602672239),(1336,140754603065407),(1337,855787295844262058),(1338,121510733455532),(1339,3121505),(1340,51683221012512),(1341,188026622558290),(1342,269893900405549592242462785540),(1343,69827109462110),(1344,9187334333254019203238),(1345,66527701991480),(1346,209465488818270),(1347,572017633064108124),(1348,1582161660512826952449269436645382),(1349,25703448636),(1350,140203706269883),(1351,23892369516),(1352,197369921364041),(1353,210030746918959),(1354,3394471156330082484265),(1355,8121098332),(1356,66528037535800),(1357,8892402629447102455964),(1358,112162736890010),(1359,208914793455708),(1360,131957099798620),(1361,23892107332),(1362,24093122670),(1363,11437233557518980292630),(1364,208913383776309),(1365,69827109412958),(1366,124258908299445),(1367,15385156547615750807578),(1368,954863185084014651),(1369,51682550030386),(1370,60479448432713),(1371,77380439983342997478965408),(1372,8121073734),(1373,8121073737),(1374,51509167028041400507472876234195648516),(1375,180327490854980),(1376,3481969),(1377,9482486742582755213476),(1378,14832050289),(1379,69825095778354),(1380,23018913830),(1381,1148521271623303338),(1382,13691756731),(1383,202317723713616),(1384,140203907727582),(1385,28186492957),(1386,3449161),(1387,136905372663989),(1388,140204444418232),(1389,140204444467387),(1390,188574767890526),(1391,3449189),(1392,25503309916),(1393,124258908332215),(1394,508967238280904784),(1395,16108044397),(1396,51682550005810),(1397,60480387858500),(1398,8043757814362546061384),(1399,103366643761306),(1400,140754200436905),(1401,140201558532254),(1402,71637525772793750327091357),(1403,12986931216838931570757),(1404,1630365194763722826),(1405,139653681234029),(1406,35893476559391863290549896977322377241),(1407,202317723689033),(1408,1148554810352115913),(1409,1157529020365422758),(1410,1765437995051483176),(1411,13208688510875542077492),(1412,210015244181535),(1413,66526762311702),(1414,14094393438491462590558),(1415,1603421121025130564),(1416,11585127268431583174682),(1417,28253732902),(1418,25636626545),(1419,128657491050589),(1420,3023205),(1421,14020606488585172320348),(1422,188022797328454),(1423,508967238280642608),(1424,855785096552530089),(1425,846777897163571369),(1426,14631469139),(1427,16107864173),(1428,1121513418693992617),(1429,9445854480807251869865),(1430,1616854396015837264),(1431,846779546565255346),(1432,7969898771128894758983),(1433,6863008542919232012345),(1434,122606352302232),(1435,104466222637223),(1436,1414164371814653994),(1437,139652607492189),(1438,188188649182078809048271159300),(1439,188025011920966),(1440,954863188641259577),(1441,2924887),(1442,210015244607582),(1443,8670969634171584471212),(1444,128655075156022),(1445,7379517383580169338937),(1446,918838790139035804),(1447,228705801003049),(1448,819747501359702073),(1449,25703579708),(1450,9445854489603344892057),(1451,1540282754305286169),(1452,959367887847833757),(1453,8458032221534442851389150054187012),(1454,846844682090460359467689254934),(1455,208914793455707),(1456,188181697009966716149051817988),(1457,25501802525),(1458,1144016572014461054),(1459,136354072559709),(1460,14020642487690947559483),(1461,195720318001197),(1462,11437260581316170539046),(1463,17047437407),(1464,819754099503210553),(1465,1693453527530406009),(1466,188022797328406),(1467,1540274507968077849),(1468,14631469151),(1469,119858847801396),(1470,207265324261417),(1471,8120844338),(1472,1490727761751359492),(1473,28253716548),(1474,188180185373013794954013704196),(1475,3984766966139032322089),(1476,4685896378171135549490),(1477,140754200207513),(1478,23623090193),(1479,8080633281519486935193),(1480,1153058408100192409),(1481,21103076649220553042591711637287256068),(1482,11437553315291949621270),(1483,1544796800904036425),(1484,572019281392009289),(1485,195719311499332),(1486,113950113989786451651166282),(1487,1612358492768100393),(1488,8117553796212875288733),(1489,1153025970829393953),(1490,193520355352649),(1491,13691756725),(1492,140203907735710),(1493,229254281846834),(1494,1032507282617525101353203286057),(1495,14020642490993509072988),(1496,484583194241328158460524240185552246194180),(1497,1787979085415235588),(1498,128657827389637),(1499,1711563576638349353),(1500,195726291075108),(1501,572007184616349749),(1502,45084674670614),(1503,202317723713613),(1504,23891124265),(1505,1153058408100200601),(1506,130857723322541),(1507,7859159753297432559769),(1508,7139640941020871595131666516082692),(1509,12986931206393436872736),(1510,1720568580225597519),(1511,9187437918794227794073),(1512,115463336817676664395079716),(1513,9150666023437828227180),(1514,195720317935661),(1515,990912328840634522),(1516,193524851785820),(1517,3137899),(1518,69824491937862),(1519,1121528812863561912),(1520,24092753970),(1521,25569148978),(1522,1121515067961442473),(1523,118479416146543790858043398),(1524,1630414672921198699),(1525,188022797180950),(1526,8376949631490457861455473792827396),(1527,28186607676),(1528,1153058408301404313),(1529,188022796804115),(1530,66527701671977),(1531,115463853326510728799469615),(1532,9445881516148173267102),(1533,8121057340),(1534,1585336893124976672),(1535,544994932499611701),(1536,10330428913095199105044),(1537,855786745685754026),(1538,66527835906089),(1539,544980638647115829),(1540,9408830389920510591135),(1541,1153061707037786271),(1542,140204444598462),(1543,102816619372694),(1544,12175256455500821782597),(1545,12175351037690066329669),(1546,860287046576799892),(1547,100066363908247),(1548,7969822202239789465736),(1549,990912328840544404),(1550,93694038668630720082337817),(1551,117572721930475793989894150),(1552,871611341558240388942370766880),(1553,1080961229026295973),(1554,8633760840166997958697),(1555,594271671863388846542696611934),(1556,1540281105843150873),(1557,196819964125263),(1558,871611341558253907437834272800),(1560,140203907727543),(1561,1148548761762881719),(1562,1148550411768807614),(1563,210015244001311),(1564,1148547112294277310),(1565,8892393622247847977167),(1566,22951976982),(1567,1153061708312830135),(1568,195717969240100),(1569,210015244607550),(1570,105015642620055),(1571,8670956115124821647541),(1572,27985281115),(1573,11363446580123690835993),(1574,22951977030),(1575,22951977033),(1576,851279846181159064),(1577,855784545857093782),(1578,12618473766404674437174),(1579,103916332368027),(1580,8006846305223574782101),(1581,210015244632155),(1582,15906439365),(1583,633900563863912478331530272924),(1584,10810134324956612395012),(1585,13825990839),(1586,77379480558980436747059352),(1587,103915929665685),(1588,423383449647636533),(1589,8043739782374401204373),(1590,23891640325),(1591,140754602934431),(1592,479133192919794270537443459272923871756292),(1593,23891386441),(1594,927842690590458006),(1595,3137883),(1596,8117526774614708134039),(1597,114857103529442897447780472),(1598,1878061525001658410),(1599,1630365194897940554),(1600,1153058409979240617),(1601,9445818464107210014889),(1602,140203907727550),(1603,8117540287063797440665),(1604,28253732934),(1605,1585318752055189529),(1606,1010265461661490445447026245664),(1607,7140240112765926302170459165425686),(1608,6936804533563641110676),(1609,7584055364),(1610,14462751801482010001480),(1611,227054654545939),(1612,66528037658660),(1613,1540300897052254233),(1614,855786745484337306),(1615,940942637573235625891103342651),(1616,132507192090782),(1617,14094852773211955413023),(1618,188025011920969),(1619,4462657538735940263678972145344562),(1620,1044936280432255112),(1621,959370086871089305),(1622,828761849184362533),(1623,14021128878653821042795),(1624,1121500773102297254),(1625,8634067138824910708890),(1626,193521361985568),(1627,572017631990104124),(1628,195720250826793),(1629,8121098276),(1630,196819762405417),(1631,112712626946228),(1632,69827109437496),(1633,842270998262964375),(1634,596759038692808011505621967018),(1635,8781708649257825312970),(1636,9445881516151193452734),(1637,15348808062099694010421),(1638,13577884630817082622006),(1639,1121499673456427177),(1640,14020579440598725787754),(1641,117110539198617),(1642,131954818023495),(1643,9372026982005398552614),(1644,76773504971112083230695482),(1645,14315177848892333588552),(1646,140204444418229),(1647,960747860090075234451061276704),(1648,230905965428798),(1649,7584178249),(1650,63140905858944785768722167358560452612),(1651,113262516986030),(1652,999919527893991621),(1653,131957099798596),(1654,70428009625833667906863261),(1655,918837140468826260),(1657,77380144848943670346997936),(1658,9372026982011304837172),(1659,102265185853589),(1661,39549320105166630977779450578705350842),(1662,139654084378682),(1663,1144046259231162536),(1664,196270073798709),(1665,23623073809),(1666,13825990843),(1667,71939794188739549450199195),(1669,139654621692024),(1670,1148531167496462510),(1671,140201558532283),(1672,12619032164378748715077),(1673,208923317321788),(1674,990912328840503455),(1675,8707709979038468907178),(1676,1117024664688427076),(1677,1144030866068373672),(1678,136905372663991),(1679,9371765743541136859193),(1680,837768498012176421),(1681,828762948898160788),(1682,918835491201499284),(1683,129758144315565),(1684,210565000421446),(1685,24026013775),(1687,1711499815501332540),(1688,13873095594086592053374),(1689,576947161807529617883995259038),(1691,9445588753034933297321),(1692,76775644802438432681869370),(1693,25703596105),(1694,1071986469458526366),(1695,11584821019808027197466),(1697,1117024657037033540),(1698,131953610186806),(1699,6936804533563976687785),(1700,1080966177230889052),(1703,986400480124199067),(1705,846777347407683748),(1706,139654620708959),(1707,918833841732657316),(1708,1657386792662163504),(1711,9445881484260389650584),(1712,66499000698575874298183835),(1713,8117553791813754970268),(1714,1148549312391266462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461108 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254337cd550751 0x154204ac045094e 0x143a2a8c25d143a 0x29d457a4a3d8242) (w 0x15f4378857b114a 0x178a57ac045012a 0x217c57a88a508e6 0x33b445245e3808a)) (q (w 0x14fc2be86f10002 0x1142f1888f012a 0x11602284a70cde 0x9140ea81790409) (w 0x88c0224095865a 0x9744ba80428bc7 0x25d65b18a0c8cdf 0x81257ac3fb0c35))) (q (q (w 0x25d2617c17303a6 0x1f7443287f91032 0xb8c6338c1a92eb 0x4cc61785d7070a) (w 0xc0778d07027a 0x276c122803d0082 0x16c2d78d3c8baf 0x306a678c5151876)) (q (w 0x27d425f83fb0b76 0x222a67cc47314ea 0x252683c86d0636 0x230c2a240958afa) (w 0x14d44494d098ace 0x1bac6724d2d808a 0x18cc5c688871a6b 0x24b43b1898304b2)))) (q (q (q (w 0x26144ab896711f2 0x1e8c3d487a10f56 0x138c69686a30bfe 0xa2f1c8a50bc6) (w 0x10c18489470aa2 0x154653a8c470cde 0x15442bd80030c15 0x11cc29a809514ea)) (q (w 0x15462398480812b 0x209a337cacd130d 0x18bc2d385ff1326 0x1f7c40e87fb133e) (w 0x259c496854516c6 0x17fc3d187a112ae 0x138c2e1809510ce 0x25602285350bc6))) (q (q (w 0x248467284cf1365 0x1f1c375899f0c66 0x1f7c4e2875f0f72 0x14d4442881d0ff6) (w 0x2562718045012a 0xc2cb8ba10de1 0x2e861da8b569327 0x19402f83b50795)) (q (w 0x29d42be89a6988f 0xc1c2f0881a934f 0xfec50284230ab2 0x33460d45e18af6) (w 0x12941718acd06fa 0x14d412485e10aa2 0x255c4d3899308e6 0x161c19b85ff0f46))))) (q (q (q (q (w 0x11429a862f0c66 0x26642f1847309c6 0x2e344ab85208aa3 0x25c0be8c528a43) (w 0x96429045e18a56 0x18bc319821b1306 0x4ac4ba4521930a 0x34d443285451616)) (q (w 0x260c4ab863312ce 0x23e412c87a3130a 0xbcc305899f0f52 0x2e343d1898508e6) (w 0x1d8c29087ab0ec6 0x1e8c3d487ab11f2 0x138c02285350bfe 0x26642a880950bc6))) (q (q (w 0x161c19b8a08812b 0x138c290c62f0c66 0x91418a8c2e8aa3 0x132453a86230afa) (w 0x2d8c2a288e0848b 0x27b4037887108da 0xbcc63982450c16 0x1f1456f874912ae)) (q (w 0x178c23985510f8e 0x138c41888050fd2 0x25402285351136 0x255c6398d34848b) (w 0x98c5904551930a 0x29c0a58b9292eb 0x1d7434e8ba50a1a 0x169c2a8867d0e8e)))) (q (q (q (w 0x18bc3198a4d0682 0x31c233ec3b50d46 0x188c28685a7023e 0x255c3b189790932) (w 0x1f143e5874914a2 0x29d40ef867d0f8e 0x126233ec3b50992 0x22043a387750bc2)) (q (w 0x18cc52683370aa2 0x1a8c41888050fd2 0x49436545e1876a 0x169c4748871118e) (w 0x126437589210c16 0x15441798c7312f2 0x1d2452889570e0e 0x17843e387c515be))) (q (q (w 0x91444783b50cfa 0x2014418889b0d46 0x178c23980950fd2 0x25627180450a6a) (w 0x15e451b81ef0c41 0x18bc3898d28824b 0x1f7c40e88970b36 0xcdc629887c848b)) (q (w 0x18cc03788ff02fa 0x260c6238a2b0a56 0x270c47c892d1346 0x1e8c3d487a1130a) (w 0xed458585ff012e 0x138c04a82450d46 0xea425380450a6a 0x11625384e3012a)))))) (q (q (q (q (q (w 0x130a04ac77f17d1 0x94449443a981de 0x896112830c8987 0x13142208d050619) (w 0x2bec4f045e181d6 0x3ac3788cf08bc7 0x9941818311027a 0x345c2dd469d83ba)) (q (w 0x33ec2ec85531836 0x12fc1fd89db0006 0x12e469345d988e6 0x1c4e02288a68973) (w 0x14fc16b89fb0501 0x134419249939176 0x7bc58789e9081a 0x1e8c51b898512ae))) (q (q (w 0x218415e85ff0e8a 0x2bec45a89930a6a 0x1c4c669884d0d3a 0x20d4133825d064e) (w 0xbac02288bb0fd6 0x75425c8aee9327 0x29d42f183290afa 0x11445d84c9114e)) (q (w 0x12e62bd8af483ab 0x7222bec69d159a 0x208c5b1854b0b3e 0x17fc3d189570d0a) (w 0x1fac41a89030736 0x342457d82eb1176 0x12fc1f3889d116a 0x163429a88a708e6)))) (q (q (q (w 0x264c43981d50afa 0x157c3f941c9808a 0x255c4f4861f116a 0x91c19885ff0f46) (w 0x445d84c914ea 0x127464341d5808a 0x163637885d88afb 0x152c1c682ed0e99)) (q (w 0x19ec38f8615073a 0x240c3a2861f099e 0x1fac41a8afb116a 0x255c49086851176) (w 0x11745d3858c85db 0x2f0460d808f05da 0xaf43d1898505e6 0x7542be884d0bfe))) (q (q (w 0x14fc4308001077e 0x11cc0e488911176 0x351a2c6c0450e26 0xb5c53a833104be) (w 0x1c4c2cfc4730c16 0x17fc3d1898505e6 0x11445d858d0a6a 0x13242eb8cf88bb3)) (q (w 0x14c554855f15f6 0x255c17985d910e6 0x16342ff87a3130a 0x22ec0e488910e26) (w 0x133c19241c9808a 0x2bec56987450c3e 0x140c2208447121e 0x25f44c289571782))))) (q (q (q (q (w 0x21342ff82bd0f46 0x9741938cd30692 0x13643f5883504ce 0x9ec59e434985d6) (w 0x26144d1851d0d32 0x15dc2bc87a30f42 0x5b415c8bf50c02 0x20d4389834910e6)) (q (w 0x72426c88bb0fd6 0x14fc1df804510c2 0x10c12387f284f7 0x23c22e86f1174e) (w 0xbcc5e08c1b05da 0x17fc15e87a3130a 0x11cc0ea857d109a 0x9ec4488001114e))) (q (q (w 0x22ec29f8861077e 0x1cc04241d5808a 0xb5c0ba86a084f7 0x151447188de85db) (w 0x21cc4f6806f08da 0x201c3f5883505da 0x1e844d1897d09b2 0x22742ff87a312ae)) (q (w 0x11b447143499176 0x1d3446f806f08bb 0x167c43982510a8a 0xbcc45383491122) (w 0x25f44c289571346 0x22742ff87a30f42 0x1fac41a81d50a6a 0x136402288bb100e)))) (q (q (q (w 0x173445140458392 0x43c08882828393 0x34ac5498826821f 0x24b43b18ad3024a) (w 0x25f44ab896711f2 0x1e8c3d487a10f56 0x1f9c40183730bfe 0xefc68585cd105a)) (q (w 0x29d2092c0450a72 0x97c14041d58402 0x255c31083150403 0x17fc65d87a302ce) (w 0x22e42b68d0b05ae 0x18841368b5a8693 0x25cc0b7858d92ae 0xefc3d18985127a))) (q (q (w 0x21cc2b687eb106a 0x22e429d85390692 0x342c2ff8125008a 0x23d463f4045808a) (w 0xd262048b60824b 0x7f60ff81fd0371 0x12022cfc4730c19 0x294413e45d7893a)) (q (w 0x178e2718b448bb3 0x183643282bb107d 0x1b8234ec0990905 0x172a389cc110e72) (w 0x2b042ca85270416 0x22c2cf473991f2 0xd6c27c86408fe7 0x23d648a8af2904f))))))) (q (q (q (q (q (q (w 0x10a481c1750511 0xf44a3493d99da 0x264e1b18a08928f 0x28c24ccc2e30709) (w 0x16cc02d49a781de 0x28c60b6880c9457 0x1cc42a48c130a95 0x7bc18589f9038a)) (q (w 0x342068315020a 0x27fc50a85651482 0xd845fc454b93d2 0x2bd6623881c95e7) (w 0x1d9222ec46b08b9 0x12f42114b218572 0x23342728b0a967b 0x1d34235846d11fe))) (q (q (w 0xacc3cd4b5b84aa 0x23743d488f90f46 0x16cc31e479b8f42 0x304e61a88ef17d3) (w 0x233261ac6f11875 0x2e1a672c46d09ca 0x23d25c3c2550636 0x304c022864b06b6)) (q (w 0x1ee247ac0450c96 0x1a142a54c139912 0x31922a5c98512ae 0x306a632c32719a6) (w 0x33da644c9db19ee 0x33b64ed8c1b027a 0x3ba678c1890475 0x3ba083c133020e)))) (q (q (q (w 0x234c077c4c709aa 0xff4022805708e6 0x29264d28a48898f 0x27da26bc4d711a5) (w 0x33e61fe80450b6a 0xea601f84210751 0x7e42c285f509ad 0xff42638cf90752)) (q (w 0x15c47a80450b6a 0x110c07784be83f3 0x132430f40ef8c8a 0x255c6768ae70753) (w 0x11cc07785ff0f46 0x15fc0018057008a 0x21a2077c8f503f2 0x221c18d85890d6a))) (q (q (w 0xdc445086211146 0x17fc3d1895715ce 0x131e165897486e3 0x23940b8882118c1) (w 0xc74082831b1932 0x228c4438879081a 0x131c450861f0c42 0x1ea44ab88f906e2)) (q (w 0x34642ff800d0f46 0x7e4006cae70a76 0x16a077c0ef11ea 0xdc61ac81f986b6) (w 0x30ba263cd331911 0x188c18a8a750486 0x2b8426487a312ae 0x13242ff87a312ae))))) (q (q (q (q (w 0x7f41ec848089af 0x90c1028375140e 0x154c021800302e6 0x302407483fb0a9e) (w 0x16dc02d84d713b6 0x81623986450b0e 0x8121ecc24306f9 0x14ec29c80ef06e2)) (q (w 0x1912102c04511ea 0x13244f044d7827a 0x1141b886448aa7 0xd6c3224a0781de) (w 0x3026573855295c3 0x281c2de8055098e 0x81647a820501de 0x3492630c3fb198d))) (q (q (w 0xb5c4814cc785ae 0x255c593861e9207 0x172408285c6964f 0x15b412c86210e72) (w 0x2c9c45187cd1306 0x161c02d811b110e 0x2b043d18957130a 0x2c9e2ff87a911f2)) (q (w 0x8140228a070b6e 0x2282077c8f501de 0x187c26488a3024a 0x2b9c4e287830f72) (w 0x3bc102800c824b 0x154c25f400d91ea 0x11cc2da844315ce 0x18fc31d822b03f2)))) (q (q (q (w 0x3be02288f5001a 0x221c43c84670c1d 0x7e2092c9d1024a 0x1e8c09282058b6a) (w 0x161c11580ef0bfe 0x23d4022863f0c76 0xd5c322400d801a 0x221446d888a81df)) (q (w 0x1542de4125911a 0x10345cd405580ae 0x7e60fc863e8457 0x1ff44108abd10f1) (w 0x71c38982348aa7 0x110c20045bd884e 0xe7422985ce8c1f 0x1436f8723046a))) (q (q (w 0x1a241c6846d0cb2 0x64c40287e90e72 0x2b0429c83bf0a76 0x21c40b782510f76) (w 0x187c3dc8adf12e6 0x23d445b856d0992 0x18ec5618644871b 0x2e9c10044538bee)) (q (w 0xe3416b845318c2 0x1ee456f897302ce 0x114264861f1a86 0x22dc2b6888f0a76) (w 0x1c2a100c00d11ea 0x15b4447804513aa 0xe3600688f5116e 0x24f41ad813307b1)))))) (q (q (q (q (q (w 0x22945d382d7098e 0x220412a838d10e2 0x12fc06e83fb01de 0x14ec02282010982) (w 0x3447a888f0a72 0xe3623988a48403 0x16f2100c00d0402 0x25cc57c890d03d2)) (q (w 0x1ee43dd8adf0ed2 0x17246a18a9f0812 0x22cc2c485610b96 0x4cc1be43d9916e) (w 0xc541448cf706b6 0x31ec4ae816705ae 0x1da456f87bb12e6 0x12fc1f3890b0f06))) (q (q (w 0x8bc1ec84c90982 0x129c411878d0b96 0x15842c4888f0326 0xf661c688b71166) (w 0x23d429d80450402 0x98c4e74201801a 0x1494236866688a7 0x1fa440985bd8e72)) (q (w 0x1ee452887bb1062 0x94436fc56d0c3e 0x1c2e47a88b70236 0x134c6ab824d0dbd) (w 0x2b7c4b981670236 0x15b4264861f0f72 0x21c445288f5116e 0x161c29d84c90e16)))) (q (q (q (w 0x1142da85b700b6 0x3447a888f0402 0x29442de86888dbf 0xc5431087b90f76) (w 0x22041218255185e 0xfec2a784530086 0x130425f80e90276 0x20c43f4856d0dbe)) (q (w 0x23d429d888f116e 0x16c1ad811b0b0e 0x3410085b50b6e 0xf64006838d008a) (w 0x3447a80450a76 0x8065f08a1a801b 0x209a1c6c2ab10e1 0x23fc29543d980aa))) (q (q (w 0x16cc48a81f888a7 0x16f632381f98c76 0x166c45346df801a 0x166c44e470b9142) (w 0x1f244f14713912e 0x221a46dc97911f2 0x245c514493d9562 0x27fc57587670b36)) (q (w 0x154446d49cf8aca 0x138c50786a30f8a 0x1ff444988a70e16 0x154644387e11042) (w 0x1c2e00686df0a62 0x166c46dcaa512f1 0x916271824493ab 0x129c006853113aa))))) (q (q (q (q (w 0x60404f872093c7 0x1f1c3a48a510932 0x34d4490899b13f2 0xe6c3b387b31782) (w 0x1f94423817f17da 0xed442d88291002 0x19f4000843d09c6 0x200441484e30d46)) (q (w 0x9144f1888b0fca 0x1b7c3858473094e 0x5fe00685310a66 0x10f64bc86b50ee9) (w 0x5f44918c451501 0x96c2a68775124e 0x6724f1c2db1722 0x26144ab846d1242))) (q (q (w 0x23e41cd83970d02 0x28a44e782550eea 0x201c3f588611106 0x2d944f183b5106a) (w 0x22d457d8891113a 0x34299853102fe 0x34326870b0dbe 0x96c631818e82ff)) (q (w 0x30ec2ee8448831f 0xeec0c783fd0b5a 0x280c25185f51192 0xb6c298893104b6) (w 0x26fc5298a1a831f 0x215c43c8449876a 0x177629888930a66 0x34443817f031e)))) (q (q (q (w 0x26c429988870002 0x34326800d02fe 0x26fc17b8b56831f 0x280c00042f789c6) (w 0x11cc4d885330d03 0x1b7e006817f031e 0x6a2385c4731405 0x31cc5e08b6311ce)) (q (w 0x2fb43b387b30d8a 0x138c1da8019056e 0x286c53687748d8b 0x2e4440b88750556) (w 0x3484362883f093e 0xed42d3870b10ca 0x206442987f911b6 0x14cc2e186df0fba))) (q (q (w 0x19340bf818f08e6 0x1a0444246c5801a 0x11cc4d885330d8a 0x34298817f031e) (w 0xb8424f8c18831f 0x63c4534681811a 0x1b16006817f1362 0x1b142398a0316c9)) (q (w 0x344d88533031e 0x63e0e4817f82fe 0x229c362c64913a1 0x81236fc00d031e) (w 0x192431f863b06b2 0x63c00688a7040b 0x21e435a8b4e939f 0x18ec2c388a110ae)))))))) (q (q (q (q (q (q (q (w 0x273c32482db0d8a 0x1ad6006818f114e 0x161c450843d1125 0x229c4e786490c76) (w 0x1ad429b82df031e 0x724453418f801a 0x228467188928393 0x6d42c488b48d6b)) (q (w 0x134c5d387b6939f 0x1c2c2bf80030902 0x11cc0bf853d0936 0x3416d818f001a) (w 0x22744e7843c8f6f 0x10f412249e39172 0x129c1e889e3036a 0x14dc0c7817f0e16))) (q (q (w 0x91600687b705be 0xa221e8c47319d1 0x5e456c8ba708f6 0x3416f84d314ea) (w 0xb7e0c787b7048a 0x120467686090c7d 0x14dc12283d105be 0x63c239800d0f6e)) (q (w 0x9162108584831f 0x21a216fc17f0391 0x15c50043d18d96 0x1b2e155879e887b) (w 0x1ad23dbc6c50019 0xb7c00688a3040a 0x2e1c43c42df82fe 0x15b4443886910ae)))) (q (q (q (w 0xb7c00685371146 0xb7e0c786df02fe 0xa84240860918bd 0xd54074813b0b2e) (w 0x11cc4ed84c7023a 0x22641b9867c81d3 0x22e43f38803105a 0x11b432a8b048c13)) (q (w 0x1a2456087390b9e 0x1ee43dd825108aa 0x201c439889d072e 0x173464989a50fd6) (w 0x29d40ef86090ada 0x63c67e80e90992 0x5fc29e82d30326 0x2aba074c00d05be))) (q (q (w 0x29344ed87c501ba 0x21bc1b986090636 0x1262304c8b910fe 0x164c47f88cd09ca) (w 0x25e4493846b08da 0x1ee43a48a510d12 0x22744418053076a 0x17343f5883510e6)) (q (w 0xb7c40b86090ada 0x63c074817f19fa 0xed44f8896881d3 0x1dcc47d89788c13) (w 0x18ec42483370b0e 0x3432480390c7e 0x22643db886f10fe 0xb7c074818f02fe))))) (q (q (q (q (w 0x29444fe81fc8cfb 0x269412187b9070e 0x131c08984c914ea 0x18ec012835b0b0e) (w 0x192401c82e50c7e 0x131e68a84c683fb 0x3a40bf81fd0a79 0x3a633e800d05be)) (q (w 0x2124154833715f9 0xe456c863f10fe 0x5b412886490d8a 0x11cc446885d10de) (w 0x14dc3628cfe83fb 0x340bf818f01d2 0x2c1c47d88f08cfb 0x1b7e40b884f10c6))) (q (q (w 0x20e43dc8a550ee5 0xc6c49c862710a2 0x131c2c384c90dbe 0x18fc31d82a9066e) (w 0x34324803915b2 0x15b433e880f102e 0xb7c67f849b03fa 0x63c00680e90a6e)) (q (w 0xadc41e400d82fe 0x2a4443640e98556 0x63e437886706ce 0x7f629e849b19b9) (w 0x346a16fc00d0c25 0x131e16f82db05ca 0x131a33ec2e90c2d 0x42404944c78c9a)))) (q (q (q (w 0x131e26381c88127 0x192416f45bd8b7a 0x1e7c42b42df898e 0x203c36fc8691146) (w 0xb7c15482db05ca 0xb7e26386c50b7a 0x34ac2958b091199 0x23e43e3846b08da)) (q (w 0x1bcc37b8a550e9a 0x16f61648612898f 0x1dca309c6f30ee5 0x24f442189bf14ae) (w 0x1dce453886910f2 0x117e2f7843f08bd 0x1a5a038c0710395 0x80c00f45ef85c6))) (q (q (w 0x1a5e2028c10803f 0x2cba3dbc5151535 0x11cc50248fb84b6 0x276e12f8cce92d3) (w 0x264a4f1c2511a7d 0x13543f949938b6e 0x1a612880688fe7 0x26ea3cec2650f39)) (q (w 0xd3420a49bb88fe 0x8de0318236869b 0x178220ac3b917b9 0x1f842a945e18656) (w 0x676636819c8aa7 0x1d0a4f8cb8d18e1 0x2e344d94743971a 0x29405182929367)))))) (q (q (q (q (q (w 0xcbc47d4293852a 0x23ee2e189ce865f 0x19da3d8c3330f61 0x2c2c645a38b46) (w 0x15c62b88bd48b1b 0x229233bc14f0709 0xedc57449cf85be 0x185428c49fd88d6)) (q (w 0x16244504a018e36 0xd643238be8940b 0x13dc27c8a0780b6 0x294e64080009453) (w 0x99c514864d0ee6 0x140c0a286768ee7 0x412485330ed6 0x19de173864d1452))) (q (q (w 0x29b617384a117bd 0x221c13386770ee5 0x11745008af88cef 0x1eec56f86890ed2) (w 0x158c6718d2f0f72 0x1ff43f088a30636 0x18f42db88a104a2 0x1924443805b06b2)) (q (w 0x1dce27c84f70cee 0x273c3b986770391 0x17b420d85e68cef 0x140c0a2892e8837) (w 0x193417282490ed6 0x1dce1728b2a8ed7 0x296a33bc6771149 0x954559492f94ee)))) (q (q (q (w 0x280651482de939f 0xe141bf84a118a1 0x18f42db82210d6a 0xb6c02d88a306b2) (w 0x13e4500864919ba 0x224a35ac2df09ee 0xa6c37a8a6d13ba 0x6243e38a5514a2)) (q (w 0x21e4124863304aa 0x4e44b18385127a 0xb6c26c81450286 0x123c29541398c9a) (w 0x17743b581890536 0x294452a887904aa 0x229c49e86330f8e 0x1e122eec2df09b2))) (q (q (w 0x1d242ee89e514da 0x24f443c86330f8e 0x177645382df09b2 0x1ec450185f51869) (w 0x24c429884a30aa2 0x4e428185dd04e2 0x193435a82df114e 0x21a435a81c9110e)) (q (w 0x192c0fc41398cee 0x23bc1b88be883f3 0x7e632581f9122a 0x2e2209cc1391149) (w 0x327415342df84aa 0x2722eec2610aa3 0x2764bc8525177e 0x19de1fe85b5121d))))) (q (q (q (q (w 0x19f625085370cf9 0xd9435ac0ed0471 0x440098bbc86cb 0x2cb44c746f5802a) (w 0x9e23b5c58908aa 0x15c40f587710dde 0x8361068b6102de 0x1e166878c0b00b5)) (q (w 0x24f61d28647122a 0x28ea4c7c3b70a49 0x98414f49dd876a 0x161412289049403) (w 0x16c68786b4848b 0x16bc0ed8cc4920b 0xc4425c8a1c83b7 0x33142d6805b01da))) (q (q (w 0x97428a81dd03b6 0x28a61b0897483b7 0xe8251dc2cf0b01 0x264c3c24a8189c6) (w 0x4e40e486490cee 0x6244b647858bfa 0x2a4611188a1114e 0x228c42b80c110f1)) (q (w 0x20843fe822310d2 0x13dc1148a3b05d6 0xd4431f83d90c7a 0x4e43c281c90c92) (w 0x6cc61142298bfa 0xd444a6834d06fe 0xc9c16d81c90c92 0x17f409c822908ca)))) (q (q (q (w 0xd2c25c866e8367 0x8a62fe813904c2 0x283a1a6c64d15e1 0x1f245698bc11762) (w 0x23e45288345130a 0x131c50d85530eea 0x224c4fe83b50d46 0xaac3fe88210fc2)) (q (w 0xf6643c824f09c6 0x2f0452e8b091761 0x261447c87c715a6 0x33c437986f714aa) (w 0x138c12783d914da 0x215c45388790556 0x20843fe822310d2 0x8a42fe81390fc2))) (q (q (w 0x25b445342298366 0xb3c500817d1142 0x17f409c83d98696 0x17f409c8a910452) (w 0x17f409c893d0452 0x294450d42298366 0x21e444987c7076a 0xcdc1a58a6d1336)) (q (w 0x55c188830b0126 0x6cc1118857114e 0x974193828308ca 0x8a416d85fd0272) (w 0xd440ab830a8127 0x97423283270126 0x24e2fe81390452 0x2f92068c0d10c45))))))) (q (q (q (q (q (q (w 0x106412541b385a6 0x1ee2114c3e307c2 0x99417f42d39626 0xf8e2b288a087c3) (w 0x159443644198c42 0x89611283108973 0x8fc0c6c18d0381 0x200441488d8847f)) (q (w 0xf42c244c78fca 0x20cc4394553807e 0x1bde1a8863e8b0b 0x21223c2cd451105) (w 0x940e148338b9a 0x24f61728d3691b3 0xc2a4b6cb530c65 0xed46344a3b843a))) (q (q (w 0x151c5ed86309523 0x2a2e545862e9537 0x31ba552c64d04e1 0x286a557c64909f2) (w 0x60c15880a1009e 0xd5c4b8404f876a 0x192448a8a0692e3 0x2c642e44915955e)) (q (w 0x29aa558c4551282 0x29740c78775130a 0x29ac58c8ccc957b 0x21520c7c18f157a) (w 0x2b9c0c7885b0ed6 0x14f44a7818f984e 0xe140888b34929f 0xd6449e823d0c7e)))) (q (q (q (w 0xa9249ec2e50c92 0xd5c167863d0f86 0xa9655786490d8a 0x2ada55ecb2d12f1) (w 0x44e24384850226 0x11cc089857f0005 0x184424d818e8227 0x13dc35e418f8226)) (q (w 0x242308c6c300b6 0x161c110818f022a 0x18fc31e893d09b2 0x98c48a803906b2) (w 0x184423985fb04be 0x1fba08ac649155e 0x13dc0c7c63b0886 0x17ec132811500b6))) (q (q (w 0x456557864908e6 0x255c3af87cd03d9 0x16542c987470e92 0x7b61da865b16ae) (w 0x44a08ac5150229 0x253c24d8229080e 0x13642c38221077a 0x24f431f863d0046)) (q (w 0x1924152805b06b2 0x45448a8aaf0072 0x13dc56d818e8227 0x2abc32484730226) (w 0x45624d87728227 0x2fc20c7cc67061d 0x126c49d42a5893e 0x1d240288b56880f))))) (q (q (q (q (w 0x672308c7b912ae 0x248437984cf130a 0xac430882970c3e 0x9544fe80a10306) (w 0x185a35eca1108da 0x127c17088bd0006 0x321c04682e103aa 0x1dd20eac49f08e6)) (q (w 0x2b7c4b942e18a9a 0x208c3c68afe8d87 0x8a61de8228922b 0x73249dc5651165) (w 0x73653a84d3096e 0x278444d868f116d 0x21c249ec4c915ce 0x217c44788810d96))) (q (q (w 0x115418d86a68d97 0x226c45b888f10e2 0x253e5738b9d0bfe 0x1b6c56082350a51) (w 0x278630f87210f76 0x17ea557c9c9116d 0x22da55bc47304ca 0x2b0e44d88b30ed6)) (q (w 0x2b6e1ca8ae713de 0xc32578c4f71a1d 0x59c18a819f167a 0x93c1578277194e) (w 0x1ea44c488f906ce 0x2b0c0ae85ff0f46 0x22c1508ae70afe 0x1fc2528c79019e)))) (q (q (q (w 0x11cc3058c1b0902 0x17dc0898af108c6 0xe9a067cab711de 0xc2c18a8ae713de) (w 0x23bc067839503ae 0x44c5788ab70bee 0x33e08984d9127a 0x1ea44ab88f9193d)) (q (w 0x1ddc2ff81250f46 0x44c239860b15ce 0x24f40898adb019e 0xc2a067c4d90226) (w 0x99402d81d71a1e 0x67e2c38aba82bb 0x16cc32582410835 0xe9e47a805b06cf))) (q (q (w 0x33c27c84f70226 0x118e0468288819f 0x17fc54685871739 0x11cc25f83e715ce) (w 0x253a252c0cf0c86 0x182c25286450b0e 0x1643c983e70226 0xd643218473097e)) (q (w 0xfdc5a64059819e 0x3ac076826500b6 0x255c02944a586a2 0x17fc4a787a30f6a) (w 0x44c305812515ce 0x130402c84a507ce 0x165c0678473097e 0x16623980cf097e)))))) (q (q (q (q (q (w 0x192c1a88ba90c81 0x11cc06784c101da 0x192c31f44a580b2 0x1ddc09e8c888eef) (w 0x165c23980cf0982 0x11cc06784bf094a 0xd443bb405980b2 0x129606780591812)) (q (w 0x132409289df0f01 0x117a092c059094a 0x4943258247118a 0x342698a750992) (w 0x49602c84a5019e 0x106c413843b0fdd 0x2a0a20dc64b0bda 0x269c1ad837f0552))) (q (q (w 0x117c2af841b0b62 0x11cc550864b048e 0x3453a84d50992 0x134c5d384a5019e) (w 0x245202cc12500b2 0x22cc0fc88b70b12 0x44c23980591136 0x15426b4059819e)) (q (w 0x49616382a0819f 0x13dc20dc99300b5 0x2dc31b443b89f2 0x238205bc511023e) (w 0x1bc07f846d0f5e 0x22344328ba513da 0x1e8c4ab87dd0ff2 0x1eac3b187a11346)))) (q (q (q (w 0x66c5b0445f8bfe 0xc7422a85290796 0x18845d2892110de 0x157c69e419b80a6) (w 0x24941da852b0336 0x1e8c4ab85b709f2 0x1eac3b188f91582 0x270c57a820708be)) (q (w 0x136421d85ff0f52 0x22120cdc05909ee 0x117e44c886707d6 0x17fc3d189570336) (w 0x13dc02d80590876 0xe54305419b89f2 0x115453083c50992 0x34f2252c88d076a))) (q (q (w 0x13dc239860b18ba 0x1642db811309f2 0x1e062af89128eef 0x132453a84b50c3e) (w 0x1e8c4ab80590eee 0x13dc02d85ff0336 0x13e427b83a709f2 0x164c05b419b8226)) (q (w 0x1d2446b87630932 0xfac3dc87b30f7a 0x1a0c26883b50796 0x1d5c28840b788aa) (w 0x1d842b984990b26 0x270c4ab89a311ae 0x1a3a1d3c7270e4a 0x132453a84b50f02))))) (q (q (q (q (w 0x2dc1ca88710c16 0x136423983a7078a 0x81c41888050fd2 0x23bc4c9888f076a) (w 0x66c44d845500b2 0x23d41b340b78226 0x66c47780b7116e 0x191205bc4f70226)) (q (w 0x1640cdc5b706b2 0xca41814367816e 0x2dc02c8b4706a2 0xeec23087788653) (w 0x16423988d309a6 0xeee570805a874f 0x11861d380b706ce 0x1e8c4ab819f08bd))) (q (q (w 0x67e19484610bfe 0x261a228c47308a1 0xcb4020825d06a2 0x67c02c80b7168e) (w 0x7a435d817088bf 0x1ce428d852b0d0e 0x21d41da84e10a52 0x99c3fc84a50fa6)) (q (w 0x270c56087a3130a 0x11862ff87a911f2 0x12961ca8ac50c15 0x172439c85930e41) (w 0x1a9422a85730ada 0x1e8c4ab8461001e 0x17fc3d489c31582 0x2ddc22e801a801f)))) (q (q (q (w 0x2d6c0c1874d135a 0x335443f852b04aa 0x3c40187e7111a 0x1e844d188f90f46) (w 0x17fc3d489c315ea 0x6e2398318801f 0x11cc007446180b2 0x12962528518801f)) (q (w 0x288c1ee44b58ada 0x22621eec0a1056a 0x1e8c4c2800f096a 0x118408d84730bfe) (w 0x117c1b383a700b6 0x2b42007c19f0226 0x16405b800f0b56 0x264c33b8904801f))) (q (q (w 0xd9e0cd805a833f 0xe9e1d380b700b2 0x2dc23984d70981 0x161c2b6865a88bf) (w 0xe9c44d88b708be 0xbf222fc113001e 0x9540f1831f01ea 0x220436988e90a26)) (q (w 0xfd43b180ef118e 0x1ef42c385930b2a 0x187c572839b0f66 0x77c2b68c93155e) (w 0x150422f84c914ea 0x20143f480b700b2 0x1154194888f1062 0x44c007889b116e))))))))) (q (q (q (q (q (q (q (q (w 0x3e0fc83a70236 0x11cc2408c591835 0x11da05bca8f00b3 0x207a077c37506f2) (w 0x3c1cf8041007e 0x13e4566815c81eb 0x30a07ac0f509ee 0x216c65d85cf0142)) (q (w 0x152c458884710fa 0x112c1be82a905ae 0x12f41858423043a 0x2e34468895f064e) (w 0x1eac56089810ec6 0x1fc2ff87a30f52 0xe7c0a98c1b0f86 0x13e426c84a7007e))) (q (q (w 0x974573857f06c6 0x30e239800f0afa 0x30c17eca1d02b9 0x16c27c84f701ea) (w 0x162061c4f909ee 0xf7a07ac03f073e 0x293a194c53b0046 0x30c2398c1b0802)) (q (w 0x3d627b800f01ea 0x3d41bac39519d5 0x1034204850a81eb 0x84c12f82fa874f) (w 0xca41ac8473047a 0x306c5278413088a 0x3c07a857d0186 0xa1a109c11308e6)))) (q (q (q (w 0x32cc62b825f13f6 0x3d427c82131376 0x130a061c0c315ce 0x30c02d421388ba) (w 0x732061c4f909ee 0x302406141cd86c6 0x127404c818e8187 0x63e23984811836)) (q (w 0x255c573854719a1 0x10bc34b42fb8d0a 0xe7438d873105f6 0x103447c85250712) (w 0x17fc67587a30f52 0x134c25d42fb9542 0xefc25382fb096e 0x3c31c858701ea))) (q (q (w 0xe1207ac0c3044e 0x104c222832905ae 0x11cc60d8c65149e 0x2e3c0a982210c72) (w 0x30c31a84f9128e 0xea407a8113001e 0x2b9c2ff87a312ae 0x56417e83d28187)) (q (w 0x13120acc25f0bf6 0xe7c5da81591812 0x13dc23980f50186 0x1a5a061c00f09f2) (w 0x16a07ac6151222 0x30e27c84f70186 0x332c2e58bbf0419 0x3042a486850f1a))))) (q (q (q (q (w 0x127403f80f3038a 0x306c02c818f1102 0x11cc12682610902 0x21c441888050fd2) (w 0x3ce2c4856105d6 0x11cc07985e100b1 0x44c4778363001e 0x30c4598113116e)) (q (w 0x84c38d40f38226 0x162405a898f073a 0x22dc40287e9075e 0x294456080b58636) (w 0x31ec3dc87bb0f66 0x3c1df80f3111e 0x44c06188711166 0x63e0e688ee81e7))) (q (q (w 0x2b040c780b5111d 0x1ee43dd87b314a2 0xefc07984c913d2 0x30c43888b3001e) (w 0xc541d740b58226 0x13e427b815d01e7 0x2efc5c083f0831f 0xee43bf878d15f2)) (q (w 0x1d9c4c2846d08d6 0x146449f858915d6 0x129c0c7888f04a2 0x22dc2b088050fd2) (w 0x44c06188711166 0x324a05ac0b5072a 0x108c50e418f8992 0x75c189830b097a)))) (q (q (q (w 0x152c3c685c90896 0x129c1b1825d0afe 0x16242b088ef1062 0x73608988b3116e) (w 0x172c49087cd16c1 0x64c3dd878d177e 0x2be419487690d0a 0x293c1f38413088a)) (q (w 0x306c2c481cd111e 0x81c41887e908e6 0x22cc45b856111de 0x3c5c780c30226) (w 0x5242e341cd816a 0x1d8c285850d0296 0x29d40ef89e90f7a 0x2e3c42581cd0992))) (q (q (w 0x20143f484d9001e 0x23bc10388b71166 0x73605a81130186 0x13dc23981591965) (w 0x3c1cf80b509f2 0x7341ca818f039a 0x2d608980c3116e 0x3ac007837500b1)) (q (w 0x30e23980b50982 0x5662a389091a25 0x242a061cc090185 0x324c3dd876901ea) (w 0x2b7c05b418f953e 0xf9c075890b0f06 0x63c26484bf0982 0x208c3c685c9089e)))))) (q (q (q (q (q (w 0x22cc45b85610b12 0x44c23984a70186 0x2de05a800f077e 0x16ec1fb832702b9) (w 0x130407684bf1836 0x183c54640c388e6 0x12fc061804102bb 0x10605a80b708e6)) (q (w 0x97419681d11595 0x10605b804114ea 0xe7c239815d097d 0x27ec67740c3801e) (w 0xe7c57380c308fe 0x2dc05a800f0082 0x5640f583248083 0x132426884bf07ce))) (q (q (w 0x17245df844f031e 0x1624411878d0b96 0x2d400783bf094e 0x11cc05b826705d6) (w 0x22dc2b088310fd2 0x10608980411166 0x2de23985d708a1 0x3222061c2e30f21)) (q (w 0x33e23984c1019e 0xdd46048041016a 0x63c2278ae482b3 0x162406784c90ac2) (w 0x2d400783bf094e 0x1040ac88b3116e 0x25425f40418226 0x324c4ff84c90ece)))) (q (q (q (w 0x1041ca85610b12 0x2d40ac88b3116e 0x106c020c11308e6 0x34f204ac4f909ee) (w 0x26402c803d048a 0x11cc240849d1836 0xf3c4a1883a80b3 0x13e427b8058816b)) (q (w 0x23bc02085b7001e 0x145412f80d880b3 0x44c194805b039e 0x13e427b8041001e) (w 0xfec20984450086 0x15f44a38c1b149e 0x104007847300b2 0x14543124059812a))) (q (q (w 0x16402088ef0b6e 0x2561ee857280b3 0x280c0078059016d 0x10205bc04108e6) (w 0x67c02040cf8336 0x56636588b681b3 0x3412583bd07b5 0x15c1fe87ee82bb)) (q (w 0x127406c815d031f 0x104269800f08e6 0xeea0aec059016e 0x3642398041031e) (w 0x2eba067c059019e 0x67e48e85ff1826 0x1ce437480870691 0xab46498ae5163e))))) (q (q (q (q (w 0xc6c2b687b90f76 0x223c4258baf1102 0x1fa441888b710e2 0xca40c983191a92) (w 0x33c2c3819f0756 0x44c53a81df0992 0x3c06c818f0496 0x11cc020805902ba)) (q (w 0x19a2043c0b709a6 0x5dc0e983db11da 0x13541de851504be 0x6bc0b240cf94ea) (w 0x145412f81d3050a 0x5761ef832902f2 0xeac55c8729116d 0xf6c23d815c82cb))) (q (q (w 0x92c067858702ca 0x11cc06c800d031e 0x134c53a84c90226 0x2e3c0208059016e) (w 0x146202cc00f010e 0x21e438888f1a02 0x16dc69e855f13de 0x10ec27c84f711de)) (q (w 0x44c0208059072a 0x2dc1b38040816f 0x3665318bc4819f 0x1474480831b1a41) (w 0x26145b88817160e 0x2dcc3d488f90f46 0x5b44d2885c82bb 0x167c2648b070a3a)))) (q (q (q (w 0x3642c3815d00fe 0x1ea44c2895711f2 0x840ac8b730f46 0x12743f982290086) (w 0x566006839f072a 0x6f20aecd4f13e9 0x21720b2c1730486 0x60c4068839012a)) (q (w 0x2d4440787a71266 0x120a04ac013102e 0x254264816507aa 0x161c293817d1492) (w 0x23e446e89a301b2 0x1e844c289571312 0x11cc2ff87a30f52 0x574006811b072a))) (q (q (w 0x15b40434095873e 0x44c0ac4087916e 0x33c18c8365016e 0x11cc020800f00b2) (w 0x364048809481b3 0xc640ae803d010e 0x10423980cf06ca 0x16405b839f072a)) (q (w 0x63a007c113001e 0x2dc00784730cee 0x3e020870b0082 0xf61688021047d) (w 0x212a007c1f9001d 0x6542cc40419422 0x172c472809d03d2 0x261456088f911d6))))))) (q (q (q (q (q (q (w 0x158464c87a30f52 0x228445185890bfe 0x2e8a02cc207001e 0x18842888087862a) (w 0x1e8c3d589570ec6 0x44419a40918bfe 0xe145668ba70406 0x112c048409586fe)) (q (w 0x23d42f385ed0abe 0x16cc048c64b0482 0x22941ac84d900b2 0x1660078093001e) (w 0x2941e385c7000d 0x1252003c49916ae 0x1c84052809d88ba 0x1f342b980070772))) (q (q (w 0x255c4d1876315a6 0x1e8c3d087ab12fa 0x136404840078bfe 0x264c09c83590b6e) (w 0x124a048c00f00b2 0x2963fe87e108ba 0x1d4095895f07a1 0xee4390809d012e)) (q (w 0x2b4c2b986a9014a 0x21e44ab87071346 0x1c3d187a112fa 0x221c04888a30bfe) (w 0x129c3f088210ffa 0x3c09c820709b2 0x2a2202cc0591326 0x3c04940758022)))) (q (q (q (w 0x13e402d80590123 0x109c51c405989ee 0x263c26784d103d6 0x34bc57c85cb0b92) (w 0x1a1456088f9153e 0x16243d187a912ae 0x1f8445185ff0ac6 0x1c3204ec8a11042)) (q (w 0x66c04e40a589ca 0x190c0078059094e 0x24c00788a500b2 0x28c38a40b7801e) (w 0x492067c72111c6 0x288a06cc25b0152 0x27e432c80cf0146 0xabc43741138cf6))) (q (q (w 0x161c5be412590fe 0x192c15986410c06 0x21e4111809d10ae 0x129c007805906a2) (w 0x130408384ea82b3 0x119c264831510d2 0x215c30f862100a6 0x1e8c3cd89570e9a)) (q (w 0x192c02c85650bfe 0x21e4007888704aa 0x17ba083c00f1142 0x41c04e415d82aa) (w 0x41e0ac800f094e 0x41c4e8864b0139 0x22940078059094e 0x30e402d409d801e))))) (q (q (q (q (w 0xd4404e86b5016e 0x5660c181a6820f 0x14940a6842d0a21 0x199c2708b770d62) (w 0x11ac0c288cd08ba 0x1c451416588da 0xa6c41383390c96 0x149c247848b0b0e)) (q (w 0x1d8c49081650a56 0x1d3447c88dd1346 0x1ea43d087ab12ae 0x95408d85ff0f46) (w 0x1ff4443887900b6 0x2dc00787e11042 0x5963258cc8800f 0x1a0b9ca971145))) (q (q (w 0x2c9c3224007820e 0x164003835702ca 0x41c04e800f016e 0xce4051829a800f) (w 0x117406788e3030a 0x234a05bc255131e 0x2a5c3a684c908ce 0x221c43c88a304aa)) (q (w 0x192c2ff87a3001e 0x1c02c85b50c76 0x30e41ab809d020e 0x41c09c809d000e) (w 0x1a2c24b4007801e 0x1e0488006801f 0x266202cc6df110d 0xd8431f4091829e)))) (q (q (q (w 0x33e12b88e2813b 0x21c2083c007114d 0x30a2034c88f00d2 0x14c435413988d2) (w 0xb6c5ac41659112 0x5d40c581be82ef 0x10a056c0ad02f3 0x19ca0c7cba71922)) (q (w 0x9240cac53502ba 0x7240cfc2e30337 0x188a0d7c49d034f 0x6f63d189570f2e) (w 0x1c24e84a10322 0x13aa0c8c315035e 0x2d0c61e41cd8c96 0x5cc45b88ad12e6))) (q (q (w 0x59c00380970f2e 0x32c0c881cd0512 0xb8c25080c9093a 0x8f40c64191835e) (w 0xb8c01080ac831b 0x53c01d86aa815b 0x64401080ad00ae 0x268c61e889e815b)) (q (w 0x6be45285ff0f42 0x1120e7c5ff1175 0x25c0d74045800e 0x2b60568537008a) (w 0xee0568c170075 0x1214663841d0af9 0x644171808d14b2 0xee01d825b015a)))))) (q (q (q (q (q (w 0x2b627e80070a05 0x1eac3b187970a19 0x227c2488c4c8323 0x17fc3d081911346) (w 0x7020c8c1af114a 0x84124815d82ba 0x2340c841af85c6 0x51c01082e301ae)) (q (w 0x276a0c8c03b0186 0x6440d9893701de 0xec061814f0042 0x1140d781c88187) (w 0x23406180070126 0x84171803b01ae 0xb8c010815c8077 0x17fc48d852a8187))) (q (q (w 0x1e5c0b988a481af 0x30e29a80c281df 0x1284003819f01dd 0x12740d3803b093a) (w 0x50c056403b8076 0xcdc53d896281df 0x1d1c23484db0c66 0x25c4af415d8f8a)) (q (w 0x1d1c0ae88b9187a 0xb544c28cae82bb 0x5760ae895704b6 0x1aa0c8c08d1145) (w 0x1ae28a825b094e 0x23414281551605 0xb540358bcf1722 0x1ae0ae88b104b6)))) (q (q (q (w 0x17430b81ab1605 0xb545e78b91093e 0x19344bf415d84b6 0x6940598276833f) (w 0x237433686ef081e 0x2ce12787670ee2 0x1c940d3c9a3189d 0x132c497868c8357)) (q (w 0x6ce6a38042835f 0x2c920e8c5651151 0x2fba0e9c8a7000e 0x6ac4ee41d7944e) (w 0x220c003887a8357 0x20d20f5c4e309b6 0x30c20fcc825000e 0x21ec45588a90b56))) (q (q (w 0x16742a34203800e 0x5540e1420787da 0x84e5b58620841b 0x11ac3a642218af2) (w 0x8a624d819e844f 0x251211ec24f009d 0x1a2c627423f8a66 0x2b72121c52b0ef6)) (q (w 0x1432122c67109da 0xa9a125cbcd0c6e 0x14b212bc34b04ca 0xa6e4cf85a50866) (w 0xa0a17dc56d0d19 0x107c24042838592 0xbf650288a28593 0x18ca194c2e312d5))))) (q (q (q (q (w 0x15f210dc62f0436 0x26a44a4432d94ea 0x7d4104433589da 0x2c6c26581648673) (w 0x94654416595ce 0x6ca1a4c533093e 0x6ce16b8b59174e 0x22e444e8b3b0d1d)) (q (w 0x11a419a436396de 0x21fc15a8848866b 0x213415a888286cb 0xdd61a7830a86cf) (w 0x132c1c4c7bf0d19 0x169c19f86308753 0xeae0ee8aee867f 0x2a1a087c10f02a5))) (q (q (w 0x173444c415389ba 0xeee5cb8c4e875f 0xffa1dec41d0909 0xf3e2ab855d082e) (w 0xf462ab84430ab5 0x32dc45343d38bea 0x24b43188d3087ab 0xf6e3dc87b312fa)) (q (w 0xc5419b8ba70c42 0xf563cb83d487bb 0x127c24d834908f1 0x2b341b4861907aa) (w 0xc5419b83dd0666 0x157c00f836f06aa 0x17542e985d10b0e 0xdbc0478796803f)))) (q (q (q (w 0x4dc09e84c90232 0x161c2af8337136a 0x29ac0c180b2811f 0xb9c4058853107e) (w 0x219449a888f05ca 0x1e9a059c2a910ea 0x1df44c486fb11e2 0xc6c49c43338eea)) (q (w 0x213a199c333160e 0x157c199855f00a6 0xb945b443338b0e 0x161c2af89350666) (w 0x205c05986bf0552 0xcdc1a78387011e 0x17542e985870abe 0x15ec00f8355026e))) (q (q (w 0x153c2d785ad00b6 0x339a047c5ab0de2 0x14a059c5af0b5a 0x2e1c43082e507b6) (w 0x2244441833710e6 0x13ac47e88608667 0x2cc44882550666 0x23c44183870552)) (q (w 0x174c2c3855f066e 0x7c1aa81370baa 0x16bc2d6805b0af6 0x7e2d586f10a9e) (w 0x23a2047c25d0621 0x1722059c6550732 0x28ca09bc5930852 0x2cec188c68d14ee)))))))) (q (q (q (q (q (q (w 0x19346404333915e 0xaec15688bb1106 0x3e00785f2869f 0x1541b4c4470159) (w 0xdbe31f80558c7a 0x2dec271800710e5 0x21840188852870f 0x8221ccc3570696)) (q (w 0xc2a104c2611476 0x9841be820903ea 0x2aa40a3831510a6 0x1d7c265850d0c46) (w 0x213c1cc89c50f72 0x21720fac85909b6 0x1c43084e314fe 0x7d61548b7103ea))) (q (q (w 0x216c1be81471055 0x138c021866f048e 0x7d426488610552 0xd2c1308a4b01d6) (w 0x2dc4003800110a6 0x826269885683eb 0x82456641f583ea 0x1c000885303ea)) (q (w 0x8262b2885a83eb 0x140c22383070ab2 0x1c25f84c5023a 0x82208ec55f08e6) (w 0x179208ec11d07f6 0x2fea1bbc5e906ee 0xc545668857023a 0x7d4003800110a6)))) (q (q (q (w 0x1c5558860823b 0x138c08e830310b6 0x2dc400088530696 0x13fa08ec00710c2) (w 0x47442c8c0f012e 0x2dc442782bb1072 0xc5406e830e83eb 0x255c38c8623095a)) (q (w 0x30f43e784ac8733 0x1ee43d987490e2e 0x136c26583931552 0x21640fa885308d2) (w 0x213c15d82af023a 0x19e3248066823b 0x2a420facbb30cf5 0x11a4457439388d2))) (q (q (w 0xf6e234887a87ab 0x2164422804f10f5 0xf762f88469112a 0xa821efc09f0ca5) (w 0x2b244f643ed8f86 0x16d46b243f1876a 0x1006419884c87ef 0x290a206c33d1775)) (q (w 0x2272209c51112f6 0x105e45a88b90ed6 0x1f1c52881b512f1 0x105e20b8a81075e) (w 0x2b9c00386170936 0x105a20dc2e50126 0x14dc003841795ce 0xf9c6b1441b8836))))) (q (q (q (q (w 0x27a42a3825d0992 0x1a144ab85650a9a 0x15142c68a40883b 0x219c56f8b8312ae) (w 0x236c3e387c5103a 0xd2220fc565141e 0xb944f582490936 0x10a620d853c8693)) (q (w 0x78426f847103cd 0x1b4439088e3006a 0xe02216c71b0e46 0x25c338443386a2) (w 0x111659488a28877 0x56c29083990f89 0x98414f817d19ae 0x13b467f84cb0696))) (q (q (w 0x99c17388b908d2 0xb9c56c4399888a 0xe64035886e888b 0xa12035c4a1088a) (w 0xdd407841918322 0x2b1a1ccc327011e 0xe62222c255067a 0x1ec4253819102ae)) (q (w 0x21fc2228cfd04ba 0x2b6445c886f00d6 0x2c20c8c2e70942 0x8da058c1830556) (w 0x68409681810536 0x1b1c37987750f8a 0x2edc0fa41a18306 0x6844c289570e9a)))) (q (q (q (w 0x5b433283210646 0x1f9c33e885d0556 0x22e4127882d1006 0x1284035887f15b2) (w 0x1ae265819105ce 0x60414d812d0d21 0x1b1c0c182ab0162 0x2c63e287750de6)) (q (w 0x2c4096c67d10b9 0xefc057882d1006 0x1ac45580071172 0x24c0ea886f049e) (w 0x2eb2058c06b1156 0x2c4096824f0556 0x75443784730942 0x2c603588ab0126))) (q (q (w 0x2b8c0be851519ad 0xd2c1308373053e 0x2c443f8b2919fe 0x1c049847303aa) (w 0x1ae173806b1156 0xe40358515082d 0x26ac19b89748163 0x2c42fd412d88ce)) (q (w 0x226443f812d04c6 0x14f401c88b905ce 0x18946b140b180d6 0xf842fb800d0ea6) (w 0x2a442c384691156 0x22641b9841711b6 0x21bc05885f91172 0x4b6035849f0072)))))) (q (q (q (w 0x22ac0a9c4cb02a5 0x6462148ae7036a 0x1ac44c84dd0725 0x7d643780391172) (w 0x7d4455847305fd 0x22e40358191025a 0x321a058c0b10072 0x21fc16f8467077a)) (q (w 0x63c446815d09ba 0x7540468cd31156 0x22e4173849f0162 0x2c6035853d0072) (w 0xb9c096c49f0c2d 0x1f1c3a48c4e82bb 0xe0c26e83370c66 0x135408b81b71156))) (w 0x22c0a889a101b6 0x57429e80b1007e 0x226417380391172 0x35c49f00d6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139650057699387),(1,129758010237125),(2,1842008532686258180),(3,2089179),(6,128108004597946),(7,45084674768918),(13,129207314849975),(14,145140366901257),(15,1085498917742534847),(17,11275534473),(18,13423018121),(19,13423149193),(21,102816686727318),(22,66525151559718),(23,1148518522441580710),(24,92367500042293),(26,15089778950057228369924),(27,22952468571),(28,140204444393625),(29,110513066680473),(30,72846340826355751168843929),(32,74959009166789054369849399),(33,13691617436),(34,16644907227),(37,1121528813937426585),(38,14942214005766452543494),(39,328793012723589145),(40,125731753547593655125327897),(41,208914457518133),(42,9445881515601370538174),(44,8855392020768249675832),(45,13825851550),(46,7859128224800700661913),(51,140204444598459),(52,74960263815616339657555988),(53,1121528262906028144),(54,140203907727547),(55,188022797180995),(56,6369414459848786694579663816269843),(58,193134968324319696343904960528),(66,1243008891927830546),(67,1153025970023145505),(71,846779546430947482),(72,9445588746436856766617),(73,16711901396),(74,9445800431013915459760),(76,98966449619093),(78,1153061707239088311),(82,188021991727135),(83,103373414390132628451999768),(86,14966964382),(89,973041726472136837596660678660),(90,819754098429468729),(91,529538852819143264655188558207649564377092),(92,7822248250201748045976),(93,209463274078240),(95,14020939660391073857581),(96,34154294474152943808544774),(97,1085478022927425689),(103,14351864157161429975044),(104,3394471156330082484244),(105,1747423596542001192),(106,65289853400927223680278678),(107,8120746022),(108,855784546662342809),(114,14351828114618972332050),(116,819738698890780713),(119,14966964375),(121,12684451908),(122,405366852450582597),(125,2271830445472209030954462866440196),(127,1585329197550215197),(131,14698578046),(134,1121499673456427156),(135,6789217068525009748120),(137,255943100211847720779744655789321177502344591450357764),(138,1153058408100339881),(142,810740300024061992),(145,103373488123058029636821012),(146,8855256909476933795897),(150,1121523864859771033),(152,1932095923363119136),(155,1657521483037900879),(156,188022595706905),(166,1297054836638056472),(169,69826371223643),(172,10920724723454978629640),(174,136904768659609),(178,14020606488587319853236),(180,14027415752),(184,10773146265616138952741),(185,131955623403612),(187,1121513417351774365),(188,8560118013150130151560),(189,9445818463006825767088),(191,1085495618200887482),(192,196821104582697),(195,1324087980348211239),(196,116560447733799),(198,8560118013149727498376),(202,8892235968219987648665),(203,572008834420686870),(204,9445579743086698168480),(205,1085478023464296601),(206,7220805236920506040623262741954566),(207,136905372664009),(208,69122431924150784943908647102767726598),(211,27716706377),(213,508956790571212825),(214,104465954168982),(215,508966137829744713),(216,140203907702971),(217,959378882964111529),(218,131957099847791),(222,207272573304892),(228,17047617748),(229,777516413555760094553181618202),(230,9408924948468308713632),(231,206725233705086),(232,128657491075162),(233,14228111443),(234,1121516718034165913),(235,7248248868),(237,1085496717510926517),(240,163831125254187),(241,1342130966160039973),(243,12765570287405265018909),(245,12214591542),(246,18777536173453923543995032115274104836),(252,8456454161),(254,77078208559973335213449384),(256,369333656042749993),(257,1148479484744908854),(258,140204444573918),(259,1630362445917413455),(260,128654135631912),(262,8560118009301034131592),(264,1342104577746755623),(265,208931100917805),(266,824258248618221716),(269,210015244501039),(271,112162468438180),(272,25504284717),(273,14228611241),(274,846779546229661850),(275,27984945202),(276,136905372639433),(277,23891517517),(278,116560313516069),(282,1369121227842879528),(284,129205368479898),(285,93699573259359712713261094),(286,328793012924915737),(287,1121528809709158536),(289,50032678584358),(290,69826371084310),(293,63477776521375401448801641810792480774),(299,102816619479190),(300,2932743),(312,140754200363191),(317,1243039128766054421),(318,196821105074214),(321,9187325326054764462228),(329,6287740115727710022884872587182084),(334,824258248819531924),(338,1153058408100077721),(356,8744747601617900683469),(361,25569378342),(366,6936791021115222990996),(367,572008835225968695),(368,1616893433443926123),(374,12550840489),(376,3252519),(377,195728707903685),(379,571995639542898713),(381,25502294107),(382,131957100544111),(384,1117021358972141679),(385,129205368488123),(386,954863184681312297),(392,508966137695526985),(395,188021790400537),(396,15772303543),(402,188185324230183448801647394820),(404,9445818437714434064537),(406,66196547882742782398660761),(407,102816619602077),(409,9371927843440035725385),(410,69825095843902),(412,1080961229026320552),(415,210015244214319),(416,210015244214303),(420,136905372639401),(422,16712081577),(423,76775681637350090681524249),(430,15089787958356128956422),(431,8120729636),(433,9372026973215211372652),(434,8855256894083771007033),(435,9371765728147974070329),(436,16040845470),(439,1153061708447432894),(440,17114448063),(441,139654083772511),(442,846779546229620895),(443,8892402629997261095101),(451,12080373812),(452,3984920108869878431818),(454,9150395774467387613225),(456,1657386792661655593),(462,1459208065542299714),(464,1720507014755377246),(466,1148554810351902895),(467,193520355352645),(468,486440442910097482),(469,129205234262170),(470,188021387845654),(471,131954818146376),(477,508958441114132553),(483,7139687983347417645198686195736580),(486,128655343591482),(487,8781708649257623994538),(488,1062978719843999914),(489,1062978718837366954),(490,139652607492179),(491,8892186430823579590816),(492,9372067514408756535479),(493,119858981920822),(494,8043681236129672265811),(495,1582191369562944572954506946543620),(496,15772303547),(497,15705210989),(501,208914793062453),(502,8228103641971012550808),(504,51682550030374),(506,3383611),(507,140203773485214),(512,139654084100120),(515,1121513418693976233),(518,572007184414990389),(519,11437233557519181594646),(521,3468357225010996445209),(522,8523497551),(523,139654084772040),(524,208922914488380),(525,1121528264315855017),(526,126038597197491223955095659),(527,900818890044325995),(532,9187559541276424233160),(533,1657386792527847503),(534,31608596902251279906222240465889306215096254513156),(537,9445881487010913779872),(538,7822248249102035116184),(540,1715923141249335328),(541,188026622828635),(542,139654084812959),(543,9445818463007429746864),(548,571997288810340393),(553,886388644764656200229536792580),(555,12396716465226540220488),(558,213860581687300),(561,7859159753297432445081),(562,136901748498596),(594,7221151901542528647350972385730668),(604,128654940938292),(611,579387977797812130688010534940),(614,208913316667445),(633,25636626511),(637,17047478490),(639,8120918038),(644,1071986469458690235),(656,1720504262822191198),(660,1657386792527667248),(663,1612358492768223270),(673,4259921471595009711509078536024762669326188548),(674,25501802541),(678,1878102211831414891),(680,7010605021757208477846),(681,16108069021),(691,195720250826797),(696,195720653479981),(697,14316384831183379365892),(702,8117526774615043907737),(703,16108069098),(704,1148520721666203814),(705,954864288220373144),(706,139654084329524),(709,76775645036626712816648286),(710,1032474636417778668382061895696),(715,13624737989),(719,8117553797862075342996),(721,7707630119709252583934787307225092),(732,846777347407757476),(734,1153058409375260853),(735,1116992771199557683),(736,1153058409979224233),(738,193522570059856),(739,279798931323641768027426439172),(742,1040497),(748,231455721349158),(750,855786745819775126),(753,25636626539),(761,28723265586),(771,752757008528485587979675664392),(772,8523751497),(773,74961518342881623808704693),(774,6862999526923884249145),(776,14056842353321668034585),(777,1873531533538009113),(778,178125917454405),(781,129758144315579),(795,23575750731575332442406918),(808,25502253133),(810,1769950938648330244),(811,1153061705090998345),(812,1787965337157812228),(813,62129789829193),(814,8120631301),(815,9445579743636118282393),(816,14794631044877875544068),(817,208913383727149),(819,2619644840543497879556),(821,1657386792662171721),(822,3547433),(824,188025011920918),(825,72845197051658138817970329),(826,3252489),(828,1153025970560802971),(829,14610163604140780027908),(830,136902687924377),(831,14942204997467551956996),(832,9187437915495692705928),(834,3416427),(835,14610172612439680614406),(836,28253503538),(837,3514711),(838,25502253147),(839,508966137829752905),(841,3252501),(843,1486237360290619461),(844,188022797148227),(845,3252503),(846,66498890031626628566835352),(848,102816686710948),(849,69825297244233),(851,508967238280806460),(855,3514715),(859,3318049),(862,267423460419366604382715117574),(864,1540276157235519513),(865,28253757476),(866,140204444467383),(868,3449129),(871,27716534310),(875,196835533275215),(881,1076482920313839767),(883,3113037),(884,3449141),(885,25501851693),(887,3547445),(888,132507057873052),(890,671751),(891,140754602934459),(892,3468303168071438483481),(893,3547447),(898,9445818437715239444640),(899,3416379),(900,10330460438842279403528),(901,129207314849973),(903,3187007),(904,34156249865056302080851974),(905,1144042961635237960),(907,3383643),(908,3416411),(910,11363865418738669363250),(911,3252549),(912,14351918195407746891782),(916,62129789698118),(917,65289410679062857379946644),(918,210015244394575),(920,3187019),(921,3219787),(923,196819963994185),(924,233653805088815),(926,25502113852),(929,3925083617061781419952412678152535570640846852),(930,66527701729336),(932,3449175),(934,27985068082),(936,1711487717651939436),(940,981884784526180375),(945,3514721),(946,1387141124581662761),(948,3481963),(950,3481957),(953,1153058408301666473),(959,3383659),(962,139654084345910),(963,855785096552530091),(970,3088753),(971,14631469149),(972,11437355163505415086118),(973,1697923583932031017),(974,8338856165655434264734),(975,508939197244416041),(978,10805797016),(982,139652272644191),(986,1080992565509873716),(987,1085498367852109980),(992,11363464597822077575204),(993,14966522007),(998,208914793062445),(1031,8855274924978914787386),(1033,59379802587186),(1035,102266796671027),(1037,9445588753034396377243),(1047,10404224894390134603803),(1051,11437553315291882373142),(1118,8080646798915438813337),(1119,65288746528717261354745992),(1120,66525956866098),(1121,3121509),(1123,14462598659850004201478),(1124,100617260621977),(1125,193138595101778536932424335364),(1126,193138595433860469253046665220),(1127,1720444884026351671),(1128,104466155479194),(1130,208921840746604),(1131,27716862022),(1132,70125077064037075755761816),(1133,8523726921),(1134,3383607),(1135,126951526156315762056364036),(1137,1751936540138848260),(1138,196820165550118),(1139,277321540198485968529253335044),(1140,14499483139698522718212),(1142,8781708649255677542556),(1145,11437260579666835947545),(1147,544759813722670512407171031194),(1148,3481959),(1149,139653681127535),(1151,23576488700422420093337604),(1153,103366241099924),(1155,1873567271356948535),(1157,199018987479114),(1158,1630365194897940522),(1159,130857655943355),(1163,3383655),(1164,1387141124581662756),(1167,1477224113386323976),(1168,25501851677),(1169,1121496924677259414),(1171,1612428317998170150),(1172,27716632626),(1173,3514697),(1174,3383679),(1176,140754200232119),(1180,3984766966688788135977),(1181,136355146301549),(1184,1603343596931948585),(1187,986405429537317021),(1188,210015244476478),(1189,140200283381914),(1190,140204444549304),(1192,190221686366234),(1193,136904768684201),(1194,27985141820),(1195,3416445),(1196,25300918332),(1197,66526627987512),(1198,208914793455676),(1199,140200014946454),(1200,3481897),(1201,1121500773102297238),(1202,69826370846758),(1203,3416141),(1204,986405430141468826),(1206,572016532612694076),(1207,9482482240632663720090),(1208,140204444147862),(1209,23891681316),(1210,104465954169001),(1211,28253732937),(1212,24025874505),(1214,3449209),(1216,3514649),(1217,2916357),(1218,3416421),(1220,3416373),(1221,140754200232117),(1222,193137688850243785514731831302),(1223,24025874499),(1224,2941285),(1226,3137889),(1227,1896077572711030825),(1229,25636626494),(1230,8117553799512148492474),(1231,210015244501071),(1233,3383639),(1234,25502294108),(1237,69824491888702),(1238,180325209153544),(1239,27717001278),(1240,1148554810352296158),(1241,63478344985927295086000614549741420548),(1243,140754200231993),(1244,9445854494000049094809),(1246,15704367109),(1247,210015244214327),(1248,2695289),(1249,3481929),(1251,69827109306430),(1252,7584055332),(1253,3407993),(1254,1121499673590669476),(1255,423383449848995895),(1256,140754602934455),(1257,84627500849882925092773908),(1258,8523702345),(1259,77380144857966262764544176),(1260,855784546461098150),(1262,1477242805083775001),(1263,3121273),(1264,153825576292382106096405228882643965313030),(1265,1414162722144469018),(1266,1540347634215796818),(1267,423383449647669303),(1268,25502244956),(1269,136905372663977),(1270,188022797254729),(1271,8121057348),(1272,58487938588842074040215266024526757892),(1273,1121496924677242941),(1275,130857723322570),(1276,14315015698961427202052),(1278,6308782130),(1280,855786745887121574),(1281,15772303541),(1283,1148554810352058526),(1284,130857655845051),(1285,140754603065527),(1286,520010942184064508438453529965698366881796),(1287,25636626542),(1288,423383448909439001),(1289,1121511768218574996),(1290,25502244924),(1291,11363464596172608577555),(1292,11474127033020337799176),(1293,196817279442985),(1295,180324806451208),(1296,195720318132297),(1298,210015244656747),(1299,28253716516),(1300,1148520721666203817),(1301,1148550412171329694),(1302,193520221249616),(1303,59379131236388),(1304,92362533806097),(1305,1585329197416144969),(1306,544994932298260521),(1307,8121057316),(1310,12986931216839401267231),(1311,140754602025055),(1312,23891632164),(1313,1540282755110592537),(1314,122608030015637),(1315,188572553150496),(1316,1711499812279844956),(1317,103366643867802),(1318,1720444882952609847),(1320,3449191),(1321,77380624522854522282213435),(1322,3449143),(1323,3137847),(1325,1585329197550370889),(1326,196819963797545),(1327,2891897),(1330,69826169782310),(1331,210015244656734),(1332,69827109437534),(1333,195720317935657),(1334,136905372541081),(1335,140754602672239),(1336,140754603065407),(1337,855787295844262058),(1338,121510733455532),(1340,51683221012512),(1342,269893900405549592242462785540),(1343,69827109462110),(1345,66527701991480),(1346,209465488818270),(1349,572017632124567612),(1353,210030746918959),(1354,3394471156330082484265),(1355,8121098332),(1356,66528037535800),(1357,4685968450062046019646),(1358,112162736890010),(1359,208914793455708),(1361,23892107332),(1362,136905372795063),(1363,11437233557518980292630),(1364,208913383776309),(1366,124258908299445),(1368,34156213174257078814285865),(1369,51682550030386),(1370,60479448432713),(1373,8121073737),(1374,508967238280806473),(1375,180327490854980),(1376,3481969),(1379,69825095778354),(1380,23018913830),(1382,13691756731),(1383,202317723713616),(1385,28186492957),(1386,3449161),(1387,136905372663989),(1388,140204444418232),(1391,3449189),(1394,508967238280904784),(1395,16108044397),(1396,51682550005810),(1398,8043757814362546061384),(1401,9445881516147971907742),(1402,22013345809),(1403,12986931216838931570757),(1404,1630365194763722826),(1405,139653681234029),(1408,1148554810352115913),(1412,210015244181535),(1413,66526762311702),(1414,14094393438491462590558),(1415,1603421121025130564),(1416,11585127268431583174682),(1418,25636626545),(1419,128657491050589),(1422,188022797328454),(1424,1387175209643450409),(1425,846777897163571369),(1426,14631469139),(1428,1121513418693992617),(1432,7969898771128894758983),(1433,6863008542919232012345),(1435,104466222637223),(1436,1414164371814653994),(1437,139652607492189),(1439,188025011920966),(1440,954863188641259577),(1442,210015244607582),(1444,128655075156022),(1445,7379517383580169338937),(1448,819747501359702073),(1449,25703579708),(1450,9445854489603344892057),(1451,1540282754305286169),(1452,959367887847833757),(1454,846844682090460359467689254934),(1455,208914793455707),(1456,188181697009966716149051817988),(1457,25501802525),(1458,1144016572014461054),(1459,136354072559709),(1462,11437260581316170539046),(1463,17047437407),(1464,819754099503210553),(1466,188022797328406),(1468,14631469151),(1470,207265324261417),(1471,8120844338),(1474,188180185373013794954013704196),(1475,486421199040454697),(1477,140754200207513),(1478,23623090193),(1479,8080633281519486935193),(1480,1153058408100192409),(1481,21103076649220553042591711637287256068),(1482,11437553315291949621270),(1483,1544796800904036425),(1484,572019281392009289),(1487,1612358492768100393),(1488,1540282754506612761),(1490,193520355352649),(1491,13691756725),(1493,229254281846834),(1496,484583194241328158460524240185552246194180),(1497,1787979085415235588),(1500,195726291075108),(1502,45084674670614),(1503,202317723713613),(1504,23891124265),(1505,1153058408100200601),(1507,7859159753297432559769),(1508,7139640941020871595131666516082692),(1509,12986931206393436872736),(1510,1720568580225597519),(1512,115463336817676664395079716),(1513,9150666023437828227180),(1515,990912328840634522),(1516,193524851785820),(1519,1121528812863561912),(1521,25569148978),(1522,1121515067961442473),(1523,118479416146543790858043398),(1525,188022797180950),(1526,8376949631490457861455473792827396),(1529,188022796804115),(1530,66527701671977),(1531,115463853326510728799469615),(1532,9445881516148173267102),(1533,8121057340),(1534,1585336893124976672),(1535,544994932499611701),(1536,10330428913095199105044),(1537,855786745685754026),(1538,66527835906089),(1539,544980638647115829),(1542,140204444598462),(1546,860287046576799892),(1549,990912328840544404),(1550,93694038668630720082337817),(1551,117572721930475793989894150),(1552,871611341558240388942370766880),(1554,8633760840166997958697),(1557,196819964125263),(1558,871611341558253907437834272800),(1560,140203907727543),(1561,1148548761762881719),(1563,210015244001311),(1566,22951976982),(1567,1153061708312830135),(1568,195717969240100),(1569,210015244607550),(1570,105015642620055),(1571,22012305425),(1572,27985281115),(1573,11363446580123690835993),(1575,22951977033),(1576,851279846181159064),(1577,855784545857093782),(1578,12618473766404674437174),(1581,210015244632155),(1585,13825990839),(1589,8043739782374401204373),(1590,23891640325),(1593,23891386441),(1594,927842690590458006),(1595,3137883),(1596,8117526774614708134039),(1598,1878061525001658410),(1599,1630365194897940554),(1600,1153058409979240617),(1601,9445818464107210014889),(1602,140203907727550),(1605,1585318752055189529),(1606,1010265461661490445447026245664),(1607,7140240112765926302170459165425686),(1609,7584055364),(1610,14462751801482010001480),(1611,227054654545939),(1613,1540300897052254233),(1616,132507192090782),(1617,14094852773211955413023),(1618,188025011920969),(1621,959370086871089305),(1622,828761849184362533),(1624,1121500773102297254),(1626,193521361985568),(1628,195720250826793),(1629,8121098276),(1630,196819762405417),(1631,112712626946228),(1632,69827109437496),(1633,842270998262964375),(1641,117110539198617),(1644,76773504971112083230695482),(1645,14315177848892333588552),(1646,140204444418229),(1647,960747860090075234451061276704),(1648,230905965428798),(1649,7584178249),(1650,235233695552968599099492401156),(1655,918837140468826260),(1657,77380144848943670346997936),(1658,9372026982011304837172),(1662,139654084378682),(1663,1144046259231162536),(1665,23623073809),(1666,13825990843),(1667,1053944579466543165),(1668,7181082669),(1669,139654621692024),(1670,1148531167496462510),(1672,12619032164378748715077),(1673,208923317321788),(1678,136905372663991),(1679,9371765743541136859193),(1681,828762948898160788),(1685,24026013775),(1690,7707630109734470919033465816006660),(1692,76775644802438432681869370),(1693,25703596105),(1698,131953610186806),(1705,846777347407683748),(1706,139654620708959),(1708,1657386792662163504),(1711,9445881484260389650584),(1712,66499000698575874298183835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2461108 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a02058c08d0429 0x1c4554027804e 0xed4234820081b7 0x1ae03588a2822f) (w 0x63e07e81050a19 0x6462fb815f0545 0x36e26d80db06e5 0x12544f680a11081)) (q (w 0x192449841b798aa 0x856035884883eb 0x22ac45786091129 0xa6e01088be846f) (w 0x11217fc4730659 0x138c0cb432d8852 0x36c2348a10832f 0x36e00388ab042a))) (q (q (w 0x322a059c0b30a31 0x30dc286437389d2 0x30dc0a6438389d2 0xe6617d888c8727) (w 0xdfa1dec9671419 0x3142214c3570596 0x257c2148705026a 0x1116124864b06ae)) (q (w 0x10ac228c20f0e41 0x117e22a866b0b9e 0x2c22228c43708a1 0xdc431f4461925a) (w 0x1dcc0cf880e88ef 0x11e6324898b03ea 0xf7a1aec0df06b9 0x124c24c852b00f2)))) (q (q (q (w 0x6b203cc74914a2 0x1c8419b811b0156 0x1e43e388df1336 0x1d9c3928bc1143e) (w 0x236c3518bed0b4e 0x22142718019076a 0x8a41678853107e 0x1fe4326834d1716)) (q (w 0x224444387dd1032 0x26445e043df99fa 0x231c42988e91436 0x2b4c5d28b090692) (w 0x20643fc875f0f8e 0xf7c43a88870fba 0x169c27186a3076a 0x11fe4488cfd11b6))) (q (q (w 0x294424c806f08a5 0xed4351847f0e92 0xf7c43a87dd1032 0x22121efc89109c6) (w 0x221c67e83df0452 0x161c618887487bf 0x136c1f88ab50306 0x2214003888908d2)) (q (w 0x2222229c8531602 0x20fc42980070356 0xf7c229888d0072 0x126c23c4453910e) (w 0xf7c4438453110a 0x136c5238c4e88a7 0x11fe4ab82fa88f3 0x2234242c1390e8e))))) (q (q (q (q (w 0x221c01c834d107e 0x114c1ef80071112 0x161c505448b90ea 0x222423484db156a) (w 0x19245948885000e 0x221c1ef84530916 0x114e265847887bf 0x2aa025c49f0095)) (q (w 0x4ac31941418282 0x123e2d287368917 0x12464cf85a51855 0x234425ac13b01e1) (w 0xcbc161834b0056 0x95415988c0865f 0x32c40aa89cc896f 0x12f62b288468977))) (q (q (w 0xaf45a484bb1275 0x130e10484bd0562 0x135610482b10979 0x5fc5de846903a1) (w 0x66226bc3ed076a 0x96c1988247021e 0x2ac49141998c9a 0x108a275c155048f)) (q (w 0x116c23d847d19e6 0x305410f80b906d6 0x347412d84eb139a 0xd4c1aa805b0c9a) (w 0x159426b88968173 0x5f404b84c3064e 0x14c405c8cb112c6 0x2b9c2af864d04e2)))) (q (q (q (w 0x96c15e893b0552 0x12f410482b70972 0x31d21a9c4d51692 0x159444b445b84b6) (w 0xaa45e183e288fb 0x12e415c893b0c9a 0x130e1a98ae70412 0x135612d81910bf5)) (q (w 0x11d426a80c91425 0x193468e8b910126 0x32401383e28193 0xd4c1548ae714da) (w 0x13d465140c98986 0x15e441483bc88eb 0xe541af44d58aca 0x255c31184c9090e))) (q (q (w 0xd7e04685ff0f46 0x11cc151843b03a1 0x59c18a835f02aa 0x2d2412d80b1178e) (w 0xd4c26182090566 0x17fc3d089a30552 0xf8c064893b15f6 0x32141b489d086bf)) (q (w 0x2b9c1af83570c96 0x2d24261825b1192 0x824064893b0566 0xdac4eb40c986a6) (w 0x15e42634353974e 0x41ef435f8aca 0x10ee52b89be86d7 0x2261c34d15cd)))))) (q (q (q (q (q (w 0x135e2618267000e 0x135c0e884cb1529 0x324104831b04a2 0x34d444544c38986) (w 0x15dc40088290fca 0x8a41f144d78aca 0x86c1af44eb95ce 0x13e666983e289ef)) (q (w 0x13de2bb8b0909ed 0x39227ec7490271 0x47c03b89f905de 0x1434681874d095a) (w 0x1c642348495031e 0x268c3b1862303e6 0x1e8c3d087ab12ae 0x26f42bb85ff01cb))) (q (q (w 0x47e00381d10996 0x192c23b418f89b2 0x132c07241f395ce 0x7442ff80e589b6) (w 0x11de4de8577000e 0x3ee56980fb0a21 0x1c84268873f1841 0x13cc07d84e9077a)) (q (w 0x3f431140fb9526 0x3ec61b83bd09a2 0x170c2b285791052 0xefc4de857715ce) (w 0x11dc57d84f312ae 0x23e4496876304b2 0x1ea43d087ab12fa 0x142a07dc5ff0f46)))) (q (q (q (w 0x14940038437162e 0x123c1d9844d15f6 0x16c429f85e48767 0x1bdc68381f3039a) (w 0x142c0a3844b031e 0x1d8c2fe855f0a1a 0xc54573864b0f56 0x1e8c4ab8b170c46)) (q (w 0x63e00380fb0bfe 0x2d2415a818516d9 0x16c4320833706ae 0xf3449081f3098e) (w 0x63c26c84df0dee 0x2b9c003864b03a2 0x23743d189570aee 0x15941d985790f42))) (q (q (w 0x1ea447c87ab0ec6 0x63e07d847d0bfe 0xf0c4c682b5018d 0x31e12c85250c62) (w 0x92410480c913a5 0x112c06385870bd2 0x248431185130202 0x135402284d10296)) (q (w 0x157c26e84e903a2 0x255c2fe89bd15ce 0x20a412c89810f46 0x1eac3b185650766) (w 0x24b40c78afb1526 0x17fc3d488f90f42 0x1e1a063c0fb08fa 0x17942f4830b06f6))))) (q (q (q (q (w 0x2c5c225804506ee 0xdcc5a482610a22 0x13dc19b84d7186e 0x2b4c319858709aa) (w 0x63c57d80c70c5e 0x2b9c2af85650766 0x255c4be85fd137a 0x1d8c3d0892d0f46)) (q (w 0x1ea447c82590f56 0x31e07d847d0bfe 0x18cc080c12b1615 0x63e2ff87a1125a) (w 0x26f426a80fb08fa 0x9643d0892d0f46 0x2b4c57d87a911f2 0x2bec24785ff12fa))) (q (q (w 0x11f42ff87a911f2 0x11f208fc11f01f6 0xf3207dc0fb1576 0x2d8c49084b909f2) (w 0x2bec54984e906be 0x23e43d189570aee 0x17fc3d0892d0f52 0x3ec21b80c7097a)) (q (w 0x3940e840c7823e 0x15dc2ff80c7000e 0x136c0e840c7937a 0x138c57d40fb800e) (w 0x25c5f540fb81f6 0x157c05c825b0542 0x24ec16d80fb15ce 0x2d5c5a4411f818e)))) (q (q (q (w 0xed407d80af023e 0x127c00188bc823f 0x11a425e81d10096 0x3ec2af89ed023e) (w 0x2b9c063893b07c6 0x12c2998026823f 0x32c20e6c64d1722 0x5f40c18b490172)) (q (w 0x157c299852b0412 0xefc0e683b505b6 0x2b9c063893b07c6 0x86c569835e8173) (w 0x2d2457d8b0909e6 0x1f1c05c85bd129a 0x47c3a5874911f2 0xb6c07d864d0aee))) (q (q (w 0x2e657380c71276 0x2e423e849b17bd 0x31c49d8ae705b6 0x13ac49d40b987c6) (w 0x2e2c25e411f818e 0x11f405c84b9047a 0x2d244f58209023e 0xf8c573864d1262)) (q (w 0x8fa0f9c0c71276 0x8f437c820902fa 0x2e425c80fb15ce 0xed424f8025097a) (w 0x31c49d83e303e6 0x12620f9c11f08fa 0x280404b817d1592 0x2d24167834b035a))))))) (q (q (q (q (q (q (w 0xed426183df03e6 0x2e425c811f08fa 0x31c05cc93b01f6 0x3ee1638bc6818f) (w 0x47e29582190a49 0x11a4277809f0929 0x7ce3268b8a835b 0x18fa104c7c50bc5)) (q (w 0x2ad210cc5b11a1a 0x1c23688830b36 0xe5c268887b033a 0x31cc30f868d03d6) (w 0x20544c289570a32 0x261465c423f8fee 0x220c16d88630412 0x966580849b17be))) (q (q (w 0x8fe12c823f10ed 0xb1e0038c4f10f5 0x1d1c16382091105 0x8fe12c8877047e) (w 0x21f411f834910a1 0x96c2a6423f818e 0x166c507841f0f8a 0x341ea4259859e)) (q (w 0x55404b8465177a 0x32c44b183ed02fa 0x14aa163c25b059e 0x91a170c3b505c2) (w 0xb1c1aa82e102fa 0x96444e83b504b6 0x2a940f98229059e 0xd2c5004247847e)))) (q (q (q (w 0x1d940be83df05c3 0x1dc448b86ef0a56 0x21cc65c82b70ece 0x213444e83b5048e) (w 0xb3c0f9822904b2 0x111c0774247847e 0x25c43628c3104b3 0x59c4f9886c86bf)) (q (w 0x1ecc28d8a6b0c42 0x138c1da8bed0ece 0x1f9444b88b5108e 0x31c12388011052) (w 0x7cc11f835f0452 0x21544ea8860848f 0xd341af824710b6 0x168a123c23f0452))) (q (q (w 0xdde3dc87c71612 0x3a441d82b110c5 0x20ec027884e86f7 0xf7a1d9c86310ce) (w 0xf0e18a831b0616 0xa0a1e6c4cb0cc5 0x1c4042428384b6 0x1b6c272845e80e3)) (q (w 0x83c5b0823501fe 0x1d8c2e485cf03d2 0x11543dd87bd1582 0x7a41078b6081ff) (w 0x3521f1c5c90b9e 0x3b447b40d585b2 0x1314220805a883f 0x89620f82250982))))) (q (q (q (q (w 0x11542e2847f0eb9 0x337424d88a0883f 0x1ee456f8a6b10da 0x216c00388a905f6) (w 0x6d42c488b50a6e 0xd5c606443795ce 0x22e422fc587089b 0x284223bc437036a)) (q (w 0x337424d81d309b6 0x19c1ef8b8710de 0x1c455847710fe 0x10dc10a88b910ba) (w 0x161c29b81b515ce 0x19c06d83de886f 0x21fc0da88b90b0e 0x36e0da88b908be))) (q (q (w 0x3fa0dac589112d 0xbec64989c90736 0x1f9441488a9162e 0xcb40c985891002) (w 0x36c0da8ae70a7a 0xe444f40ff886e 0x19c2196c845036b 0x2e9469a44378142)) (q (w 0x24b43b187bb1336 0x117e3b3876f0eda 0x8ce11985750a51 0x2c5a23bc2db1299) (w 0x13f43dc447d8b12 0xf7c3da887d1552 0x161c0338477089a 0x1c454847d01fe)))) (q (q (q (w 0x162442380db11f6 0xe417e40ff81b6 0x36e06d88fb01fe 0x3fe1ea8b6f0825) (w 0x232a16ac2d50259 0x107204fc09f0136 0x21cc1ca82db128e 0x1e3456f89410a32)) (q (w 0xbf62b1866b0f1e 0x1b640f082eb1339 0xe446ac83e70cfe 0x1dfc3c6890b121a) (w 0xe5428c8767130a 0xbf444e849b0902 0x133c239841b10c2 0x27a445784c909a2))) (q (q (w 0x20d43f580db05f6 0x22d445c8563114e 0xd8c20388a683c3 0x106c45a88b90ac2) (w 0xd8e33588b885fb 0x113c07a842d0c29 0x71c1b18d590b92 0xe2c202846507be)) (q (w 0x2904587816702d6 0x21842b0890d18fe 0x22d445c80db05fa 0x2b7c41a87eb100e) (w 0x1eec3b48ac10f72 0x3d60f087b30e2e 0x22e40f089970f71 0xbf607a8873116a)))))) (q (q (q (q (q (w 0x106c12783d51251 0x21844538b291106 0x21cc0f087b305fa 0xd8c44e40f581ea) (w 0x1eec56080db01ea 0x22d445c856303c2 0x156c22183fe81eb 0x4f407841e18aae)) (q (w 0xed40c18bbc827b 0xd8e44182fd8142 0x220c1b185f1009d 0xb54326853c809f) (w 0x34e216ac8a71722 0x229c0138b6505d6 0x9e45381f305aa 0x146a0f9cd1d009d))) (q (q (w 0xb562b6816d0ede 0x22e416a892b13b9 0x213400d804e85ab 0xd8e44e8861004e) (w 0xd8c5b783d50925 0xd8e345889d076a 0x82c2bb857911cd 0x6946258a6b0417)) (q (w 0x1dbc36686ed0352 0x5b416a85c306c6 0x227400c88350fd6 0x2184013884d056e) (w 0x9cc19b808685ab 0x28412788f3018a 0x6a4117864d048e 0x23744c0866d0dde)))) (q (q (q (w 0x32e43b3876f0ee2 0xb5407a88b502da 0x213415b889d0032 0x21e4538861004e) (w 0x10c23d83f90845 0x16b41a981990506 0x91c63183550de2 0x19340f98aa5058e)) (q (w 0xf2445c844b072a 0xed400c89dd0796 0xb6c45381770516 0x9c426804f04b6) (w 0x21c4398861113a 0x248c6228cb0818b 0x1c9448b892702fa 0x21c439804f018a))) (q (q (w 0x218444e8027109a 0x27341b6898a804f 0xa8c21a81550936 0xd54055825b05b6) (w 0x8a450180f4809f 0x21e013809308e6 0x22bc11482fb1171 0x30f43a38957086a)) (q (w 0x258c04b8087115e 0x9c12d804f1962 0x184417d404f85b6 0x3d438588af16de) (w 0x60c45382291172 0x213402788830562 0x24a027c02710c2 0x1a341ca88af171e))))) (q (q (q (q (w 0x15b43b387b30a32 0x229c0ea83d4818b 0xd7439d41779252 0x1ec56f83f3033a) (w 0x12b464987b9080a 0x2dbc59d82fb0752 0xedc2ca8087115e 0x201c29585270772)) (q (w 0x245c2a08861106a 0x3140bb85f10e2e 0x29b407a88b90ada 0x22ba0bbc027009e) (w 0x220c0438923006e 0x268c0bb817d0306 0x13c53688b9018a 0x1ee2027c02710c2))) (q (q (w 0x3362043c2fb0d86 0x22bc3dd80530036 0x15b44b980870eda 0x3d445c886102da) (w 0x21cc453849b033e 0x22aa013c027009e 0x188a027c5cd09ba 0x1e542e740c59676)) (q (w 0x141468841778bfe 0x133c33d83e30e3e 0x139439c85c68333 0xf8c38f839d0d32) (w 0x20d43f588070cf6 0x6760c983bf1582 0x1394228820f01a5 0x10245df83a702ee)))) (q (q (q (w 0x2b044038519033a 0x15b451b816f0326 0x134431440d3906a 0x34c430419d8646) (w 0x261445d8a3702da 0x15b44ab8873033a 0x268c3d487a31172 0x73c3d587630f42)) (q (w 0x1c84118817681a7 0x1a64091842b0a0a 0x1c7c15e839d08ba 0x27e433d819900fe) (w 0x134426781ef090e 0x213454b86210992 0x32ec28c8395171e 0x11cc41a87eb100e))) (q (q (w 0xefc2b6868d115e 0x2b044c288bb01a6 0x26043d089a30f52 0x73c3d189570f56) (w 0x261425240d39172 0x255c34688af08e6 0x73c45d80d30f46 0xf8a091c8b90ada)) (q (w 0x67465d8bf518e6 0x227422a812310e6 0x22ec41a87eb01a6 0x1e8c4ab89850ada) (w 0x22e40e787a91582 0x96c2dc40d3914e 0x35624e80d48247 0xa5c14c82550e21)))))))) (q (q (q (q (q (q (q (w 0x21820cccc050306 0x9a0cec8830566 0x73e003819f869a 0x27820f9ca19081d) (w 0x16542c9868f09ca 0x2f92117c455157a 0x8bc44e82318936 0x201c25381f905ca)) (q (w 0x77c01381930992 0x22e4083856d14ea 0x2e32083c007039e 0x180c3d5876309c6) (w 0x20744e08c46839f 0xaec404859f03bf 0x7e431184c9039e 0x20844ab831b094e))) (q (q (w 0x5de2b68176839f 0x73c41284690e99 0x62c0dd41cf84a2 0x1b540e5422f808a) (w 0x8bc41284a91766 0x15b4416874d0492 0x255c0298623142a 0x17f43f687d10e0e)) (q (w 0x59c1548b21101a 0xabc40a802904f2 0x9440e7807f04ea 0x2032014c9890636) (w 0xe41a68809056e 0x127c1568808839f 0xc464089eb102a 0xc632681cf106a)))) (q (q (q (w 0xfaa0e7c5cd1069 0x2362117c82d12ae 0xb94124849f0936 0x28c4141c9eb0a66) (w 0x8bc018891902ce 0x208401488311312 0x120c154871c8053 0x1e5c55440318c2e)) (q (w 0x39a117c09312ae 0x285c163c1e3008e 0xcf41568b391232 0x1b64356887f1622) (w 0x22ac33f86610036 0x8543f3873d09a2 0xfac2a28a151a26 0xc6c02986230822))) (q (q (w 0xa4383898912ae 0xa0c42842d5845e 0x2ce403e82c686a7 0xd4a163c33d05be) (w 0x130426c82c70632 0x1b6435681cb01ba 0x2c0b6867f0cc2 0xa4383825102ce)) (q (w 0x15042088b630e7a 0x132411784730a8a 0x255c029831b0c46 0xfc6b08968858f) (w 0x120c24d83a30b2e 0xb1c13c807f090e 0x262412882eb08e6 0x188c26482d5045e))))) (q (q (q (q (w 0x255c02980c70636 0x21ec6408858858f 0x9e403882ad056e 0x262418d82510f82) (w 0xa0c42c40718e0e 0x1a54038816702da 0x19fc330864d0db2 0xa42a282c70fc6)) (q (w 0x2d8c39e82d5045e 0x150418d86230822 0x1c64ab8053018e 0xdec42882ad1071) (w 0x1334455422f84ce 0x25c42da80ee858f 0x59c14142d58c7a 0x2134013834f1232))) (q (q (w 0xfac45c434f893e 0x1c44c48957069e 0x12041798030869f 0x9440498473069e) (w 0x41c4c489850636 0x1562018c071000e 0x2ce405681c50882 0xbce31e8337028a)) (q (w 0x1c44ab831b0189 0x110450340718062 0x51459c81c50ab2 0x26c42d5863d066e) (w 0xbcc31d40c58c8e 0x3142b682c6828b 0x31c01887070abe 0x1c6038895700a6)))) (q (q (q (w 0x14c2b6873d1155 0xbe2062c9570636 0xb1e2ac81c514e2 0x16ac2af87070289) (w 0x3144ab8053018e 0x1c062864b000e 0x5160f18b38818b 0x1982179c2510e99)) (q (w 0x104401486950a8a 0x255c18d862300a6 0x13045eb80ac85f3 0x12a407388ad0236) (w 0x229423384c901ba 0x1b640e586610d5a 0x21415d85450cfe 0x1504179807305f2))) (q (q (w 0x1c40148707018e 0x14c20880090f82 0x9e44ab86230206 0x264c482510636) (w 0x39c02381270289 0x94450a81cb00fa 0x1b6433086ad0e0e 0x1044014800b0cfe)) (q (w 0x14c0f8831b0c46 0x2482004c00912ae 0x243a6402992ae 0x255c18d82510e7a) (w 0xc5c67240098052 0x103c36083ad1742 0x28415688dd1346 0x41c60d4029876a)))))) (q (q (q (q (q (w 0xf2c1ca80bd01fe 0x1fc45c8455078a 0x1c9413b8349008f 0xed425180290dca) (w 0x93c3f58835077e 0x227442682ad004e 0x14e44188a70936 0x1c64578b3b1465)) (q (w 0x306c04c82650449 0x2244038810708e6 0xe5413a83150636 0x22e40238455078a) (w 0x93c13380270506 0x59c1da884d055a 0x1b9439280531106 0x126c44e80290eb6))) (q (q (w 0x213444187eb106a 0x15b400d8332808f 0x3d424d889d1172 0xfec0d94053914e) (w 0x1c623984bf04be 0x261456083e312e5 0x1d1c3a584cf09a2 0x1c426c8ba10d1e)) (q (w 0x21cc2b68333020e 0x11540298883008e 0x1fac41a88b901ea 0x127c42680270326) (w 0xd24453849b113a 0x12ba023c8a7004e 0x1c841f980df09be 0xf8c11a86db0e62)))) (q (q (q (w 0x14dc4a9405383d2 0x2afc44e8027008e 0xe5428c876f1256 0x11c08384730902) (w 0x67c45c856d114e 0x1c6c0678882808f 0x22741c586151652 0x2dbc1c488131926)) (q (w 0x22bc59d83d50666 0x1fac403856d008e 0x67c45c88a7004e 0x11e16b86a0804f) (w 0x1432039c0091395 0xe54551407d985a 0x2cfc4554085890e 0x18c0328176817b))) (q (q (w 0x138c01340cf905a 0x18c02f81a281bf 0x19e425a40e782da 0x3fe4ac85fe81eb) (w 0x311c1da86cf0e49 0x2074658817d0207 0x41e32682710a62 0x209424c84d902fd)) (q (w 0x268c4918b3f012e 0x40c1da872502fa 0xd2c1ab8835188e 0x9c4298881d020e) (w 0x40c40e41078c9a 0x40e08388150306 0x138c0498b250825 0x11dc404849b106a))))) (q (q (q (q (w 0x1942988a6d17be 0x205408182db00c2 0x60c0f94103820e 0x202407488150142) (w 0x1842988a6d154a 0xaac0ac40e980be 0x39a02fc06300be 0xb3c1a58a0102fa)) (q (w 0x19b440c805f102a 0x2044393872f0012 0x20440748af50206 0x11fc3c6405f8206) (w 0x18c032856d0b9e 0x17c416862b03f2 0x17e02f882d039e 0x132c031ca5f1a05))) (q (q (w 0x39e02f883103f2 0x1442017c25b005d 0x18403284e314be 0x17c41880e701d3) (w 0x1760ba805c80bf 0x17c406803b03bd 0x144426c807081cf 0x1eac2a687631052)) (q (w 0x209441085ff0f46 0x19403184c90996 0xad440a825b00c2 0x203415480e71012) (w 0x10e4311406380be 0x7e426c83150996 0x18ac32589d10852 0x2034124806100ca)))) (q (q (q (w 0x3a441a407180be 0x2044157881500e2 0x18e30180cf00c6 0x1c626d84e303f1) (w 0x18c3d58763171a 0x924171867280c7 0x27ac2e6882c819f 0x20c424f805f101a)) (q (w 0x2072073c1f900c6 0x184073867d08a6 0x18c418805f101a 0x2082073c8091042) (w 0x205423c881d1652 0x11a403884130996 0x17c406806100ca 0x18607380631062))) (q (q (w 0x283c2c883491059 0x1c45c6875b125a 0x24c0fc805f101a 0x18c4188061104a) (w 0x1ffc23486f480bf 0x1162fe804500c3 0x1ffc0038b15100d 0x23e43e486f508d2)) (q (w 0x18e00a80130a56 0x1fec00a80130485 0x201403188030a62 0x138c24c4045808a) (w 0x1143ff8007100e 0x54295877b0d16 0x1262022c0130022 0x201c2718011002a))))))) (q (q (q (q (q (q (w 0x76c1ef4063800e 0x5437c88370fea 0x1c40380130022 0x4455287f68023) (w 0x299c401804b0fe2 0x1bec3e3852f1002 0x1d2c3a7874911f2 0x4c00a84e300c6)) (q (w 0x24c0038807008a 0x4c00a80d68023 0x460308011100a 0x1d1a009c0c70d19) (w 0x2f8c311401592aa 0x216424484690992 0x2e9c12a82ff073e 0xa14429831503fe))) (q (q (w 0x12740468cd31956 0x215a022c03b05b2 0xec42880450076 0x19c41468948808b) (w 0x11612f80448097 0x5461e4061860a 0x35417f809710f6 0x1141598331062a)) (q (w 0x132405d873c802b 0x7ac244887b028e 0x2341cf82ff002a 0xc545d3833100c2) (w 0x21e200ac0450566 0x97c00a80619956 0x21e200ac0450566 0x1141598015093a)))) (q (q (q (w 0xc5412f8060802b 0x21ea022c01512b6 0x132c43c857d08e6 0x32aa022c0450992) (w 0x13244ad406184be 0xc545d3839f0912 0x18e24e808d00c2 0x2b4c1254065802a)) (q (w 0xd14038c0110436 0x25f449687630c66 0x1e5c30187a10f56 0x19445380af16de) (w 0x1c2032c045002a 0x2ee496846109c6 0x138c4df8521110d 0x35630187a1125a))) (q (q (w 0x1d8c3d0897d0175 0x125205dc6030f56 0x17c4271899b0522 0x337a06bc9a3125a) (w 0x133c2d08c1f0c6e 0x28942718cc109a2 0x228458480d717ee 0x23743b180d50176)) (q (w 0x180c3d087ab125a 0x5405783bf114e 0x2ee02f8011008a 0x2ec17f833100c1) (w 0xc9c219406580ca 0x12543f083c68177 0x1e5c59287cd063e 0x1e844d187a312ae))))) (q (q (q (q (w 0x2de40de87ab0ec6 0x35e0038b7881ab 0xdf2073c21d0671 0xd4418580e717b2) (w 0x35c443832704ba 0x1c3cb88a301aa 0x35630187ab0ec6 0x2ec33c814f01e1)) (q (w 0x1c16c894b06a2 0x136428640bb8c96 0x90402d85b10c82 0xe041bf8147029e) (w 0x192c3d587630f2e 0x35e00381bd062a 0x1d8c31b8b790a19 0x3a600886030f56))) (q (q (w 0x3a401980fd00f9 0x2940c287210e7e 0x237459283bf16da 0x1eac3b187a11346) (w 0x17c21285c30c06 0xd6c02d88870022 0x6f406b833706b2 0x1e5c30180d50176)) (q (w 0x1c01d82d9015e 0x54022806500c6 0x157422083ce802b 0x223c16f88808067) (w 0x16fc44740459176 0x19609f836880c7 0x1f61518141053d 0x18ba06ac32706e9)))) (q (q (q (w 0x173442e40d79a76 0x17c46640e98562 0x40e02f88fe81fb 0x41e008805f0e21) (w 0x23a20a0c05f13f1 0x17c33d414580be 0xd602f803482b3 0x19820bbc05f0cfd)) (q (w 0x17c026417f80be 0x44390404d8022 0x17c343419f80be 0x17c46341a38022) (w 0x4447141bd8022 0x76e0088658839f 0x120efc0110ca9 0x444d940058022))) (q (q (w 0x7c600885c683d3 0x150a0f9c0110c6d 0x2e4a0fcc01100be 0x2f9a0ffc05f0022) (w 0x2ec210ec01100be 0x302120c05f0022 0x199a060c01100be 0x17c2b9424380be)) (q (w 0x9c602f88de8497 0x2fb213ac01113e1 0x2eca13cc05f0022 0x17c53e42838022) (w 0xa8e00887428523 0xc92179c05f0b19 0x4469a42f980be 0x17c5b042ff80be)))))) (q (q (q (q (q (w 0xc96008845c862f 0xa4a03ac05f00e9 0x17c35e429380be 0x440f643318022) (w 0x17c08941ed80be 0x17c05b41138022 0x441de40b78022 0x17c4c6433380be)) (q (w 0x17c03c43398022 0x68600881a080f3 0x2ce02f80110165 0xd3e008805f0859) (w 0xd4e008805f06ed 0x117a105c05f0415 0xf8a1aac05f0022 0x17c04f435980be))) (q (q (w 0x17c5c2409f8022 0x4402f819886bb 0xa602f80288333 0x46008805f00a5) (w 0x14e05082b10531 0xed441c80a1001d 0x3e1ee83b50402 0x20ea02fc1cf0281)) (q (w 0x21aa100c86705fa 0x286c42c429988d2 0x2d5c3a588f90692 0x22540e683b5108a) (w 0x1f1409c80708693 0x1a241a287470eba 0xd8e2348ac70e9a 0xd8a038c75f00e1)))) (q (q (q (w 0x8921b1c24f0996 0xe34440422588e6 0x22b21bacb7110be 0xdde6aa84db000e) (w 0xe2632583570c81 0x105a1c6c0c70c3d 0xabc43e43918936 0x4621d1c8b310da)) (q (w 0x1ccc0de41198116 0xeb62fc805c874f 0xfca07dc25b01f5 0x134428643a7874e) (w 0x1f6131807c8773 0x1c643a3426382aa 0x68c1788186877b 0xbc612e8c02830f))) (q (q (w 0x19aa1e2c5611561 0x22a445580db0ac6 0xb561ab82d48793 0x2bcc0a1813f0bb9) (w 0x86431d43cb86c2 0x22aa10cc3df074a 0x192401343a5934a 0x1a3c51f865a87ab)) (q (w 0x22ac30480270ada 0x22545768be487c7 0x2dbc52d43eb8bfa 0x22ac172864907d6) (w 0x227c1d287bd0ec6 0x4b6174812c874b 0xf8a174c64d0749 0xba408a8895069a))))) (q (q (q (q (w 0xb941f542e9913e 0x22ac1ea83a58c12 0x5021f1c64d07ab 0xd2411b43eb864a) (w 0x145c1ac434996de 0x93c60082770296 0x20c02f4277855a 0x2afc1cb82770102)) (q (w 0x1a7c39285710456 0xa43b3878b0dca 0x21ec1a688ab08aa 0x225417481930fc6) (w 0xa643583e3022a 0xe9401383570cad 0x22540148c811156 0x22aa014c3e3022a))) (q (q (w 0x7b41ef42778cb6 0x1f8c1ab835110f6 0x161c537863b09b2 0xe94013856d04ee) (w 0x225401485c11156 0xf52014c3e3022a 0x2114152812d0a66 0x2a92014c89f0052)) (q (w 0x173401341158a62 0x283c3848240825b 0x1b344c289811336 0x51436e86070d8e) (w 0x1f1c2a28b630dce 0x225400c87e30f72 0x216415b816d0452 0x19345c588450052)))) (q (q (q (w 0x9c44f812d1156 0x312c1058a6a83db 0x1b2437481a50352 0x5b415b81ed15be) (w 0x2e2c42280190fc6 0x225401488590c9a 0x227c09688ab0452 0x21ec1a584ba834b)) (q (w 0x69443583270692 0x4b4455889f0452 0x7fc03c8ce0834b 0x2f046398921143e) (w 0x9e41aa87b30e4a 0x2dbc00c83b50d46 0x227c3f18229112a 0xa442c81a507be))) (q (q (w 0x6a6013812d1156 0x6a4422849f15ad 0x409688ab113e 0x69601481a507be) (w 0xac1a580f51495 0x15e40d040f5859e 0xaac13989391312 0x21ea0d4c16d049e)) (q (w 0x2bc1af83dd05fa 0x14c444a802910b2 0x69419681a508ee 0x6d60da81a483db) (w 0xf2c2c38a5d10f5 0x24641ef821900ce 0x1d9c3b889170dde 0x5b40d286471972))))))))) (q (q (q (q (q (q (q (q (w 0x21640da8845056e 0x82e0f6886b0052 0x18f406283370c25 0x80c0d885ab07be) (w 0x6d4422820b1152 0x21ac0d286470b86 0x17e434e41b583da 0x126c5c584c9061e)) (q (w 0x7141a883150786 0x5944ae88d5071a 0x22543bf87bb121a 0xf143b3876d0c92) (w 0xa442c82671282 0x22a4455856d034a 0x19a0b2c1b501b6 0x19244a586f700ca))) (q (q (w 0x151c398869680cb 0x1a140a08519135a 0xc742678adf15aa 0x2b943c7878d063e) (w 0x11541e480190d4e 0x1f8c5c58aed108a 0x15b401488590bfa 0x22a40da80db1156)) (q (w 0x1941ef8cdd0c92 0x227c0d2816510d6 0x36606c887a82cb 0x21ea0f6c1fd08ed) (w 0xadc3cf82d50182 0x2e2c42281ed10d6 0x6d4455802910b2 0x5940d282050c92)))) (q (q (q (w 0x17fc4564029913e 0x11641f241658052 0x7ec0e041a5873e 0x694021818b037e) (w 0xa6a0d2c02105a2 0x63402d40a98152 0x63601082d1034a 0x2efc2e5834f0c29)) (q (w 0x6d62c48af90a92 0x68a002c0050e45 0xb8c39541bf8d36 0x69c3d041c18116) (w 0x7b60958338834f 0x2420fec2d908c5 0xa3c295409186b6 0x18ec2d883708417))) (q (q (w 0x1c01442198c7e 0x90627184db004e 0x12d213bc70b0125 0x81406f428f8216) (w 0x3143a340df89b2 0x212443f886f0272 0xd5c324836e8537 0xa9416a8204854b)) (q (w 0x2e52152c5310c92 0x67c66d42d18876 0xc7c0ff42d58e5a 0xac22386e285d3) (w 0x1924167809d05c2 0x2a141c6402b80ce 0x49c19c406781b6 0x18cc10d84f3095a))))) (q (q (q (q (w 0x1374093c92d0e2e 0x109c2188ae485c3 0xcac25a823885fb 0xb3c1a580f50542) (w 0xdec117884e81eb 0x12ac1db83a6845f 0x9e40c08d2b1936 0x13b448b89a30e2e)) (q (w 0xd260ed8734865b 0xe021a7c52316ad 0xe0a1aac37d0bbe 0x1eac3b187a1125a) (w 0xd6e171865e86b3 0xf60d2803d00b5 0x188c0f4840b0521 0x1f1c569850b0c3e))) (q (q (w 0x6d20d2c75f0f72 0x6d657c820707de 0x1e12103cb8b10f1 0x21e4103864d0072) (w 0xdbe0038882840f 0x21dc0f583db1732 0xb941a6823110fe 0x2e5c0db437b90f2)) (q (w 0x8c443f81eb10ee 0x21e410382e5069a 0xdbc014437b86f6 0x21fc43b84cb0c12) (w 0xdec172834d0462 0x6ac43f436f90f2 0x1c43d8207107a 0xf7a0d5c36f10a2)))) (q (q (q (w 0x266c0ff83371412 0x287c03c87c715a6 0x1d9c3928bc118e6 0x236c13c86a30b0e) (w 0x1f6c00c83b50482 0xdbc4288207107a 0x1e643c8d45047e 0x351403c822910ed)) (q (w 0x205c559407990f2 0x21dc0d881eb07b6 0x21c43f8b01047e 0x214466e886302da) (w 0x1c43d887906de 0xd221bdc0791106 0x287c4d683f300f6 0x150463984ab095a))) (q (q (w 0x8fc4c287191386 0x6ac57487470e96 0x21dc1da8c4f0032 0xdec24d81eb07b6) (w 0x220c003887b0996 0xdbc428887900f2 0x1e63ed8207107a 0x6ae295811f030d)) (q (w 0x81e4be835900e1 0x1d8c1ac8bcd0671 0xc2c3a8423f8f56 0x1d143d1831512ae) (w 0x4fc2a843498c06 0x9842d8836901de 0x192c04e40ef86c2 0xbca1b4cc3101de)))))) (q (q (q (q (q (w 0x26145fa831718e6 0xdbc29482f286df 0x1e8c3d48ac10e72 0xc8c3f1826f0c02) (w 0x28dc01488ad0642 0x227a1b7c029115a 0xdee0b3831503fa 0x31ac08d87590331)) (q (w 0x11c4a5828710b2 0x48c43d82b504ba 0x11e4228029115a 0x9540cf833b1839) (w 0xad402388890496 0x211446a812310f6 0x1ce446e813706f6 0x59c4ab8ac111f2))) (q (q (w 0x32ec3d187a90f42 0x1f8c1b7886b0bfe 0x22bc01488ad062a 0x36442240478b9a) (w 0x243d1816481b3 0x9bc31041999112 0x28a411b433b8a36 0x23245fc42378b86)) (q (w 0xdbe130834b0c96 0x13cc585821b03d9 0xdbc4578b6f1336 0x24b444482371156) (w 0x17fc3d187a10012 0xa4456889510f6 0x2a60a780a883db 0xf624e85350079)))) (q (q (q (w 0x12740e080a90319 0x1e8c0b782f2831b 0x15b42ff89ef1976 0x704054803d1156) (w 0x22b40f683bf093a 0x227c014887b10d6 0xabc15d8859108a 0xa4456886b0572)) (q (w 0x59c65d403d8552 0xaa401488ad0d42 0x59c28d40a9807a 0x255c31083151aa6) (w 0x17fc2b687a3130a 0xec42282b510f6 0x70601488ad007a 0xd040f6c4910665))) (q (q (w 0xdbe49086eb046f 0x1e844ab88f9125a 0xe0e3d1837b8f52 0xa445687e30bfe) (w 0xc343d283d6874b 0xe9444483270696 0x7044558445115e 0x211415a887b04b6)) (q (w 0xf401488ad0076 0x2344099810e8383 0x2224193834b07ae 0x96c22288af074a) (w 0x5fa1d2c2a9007a 0x1c0449086210af2 0x2f1c15f8889062a 0x99c3f180af19a6))))) (q (q (q (q (w 0x31cc4ab828b0326 0x1e8c4c282a904b6 0x225401488ad0bfe 0xe961d2803d0382) (w 0x2b3c294820f0469 0x5dc37084550ada 0x6cc49087cd0806 0x255c56080a91112)) (q (w 0x22ac2ff87a30f52 0x22b43f1825b074a 0x225401e81930052 0x83c18b40a98382) (w 0x1f345678529099e 0x2b0422a856d152e 0x1e8c4ab89210f52 0x2ee4243420f8bfe))) (q (q (w 0xb740fe85f902ce 0x187c31084c9062a 0x5a42f541fd811a 0x22bc32585ab058e) (w 0x222412a861d137e 0x240a0b4c55f19a6 0x31c0b48623062a 0x83c455824903fa)) (q (w 0x26144ab8707125a 0x22242ff87a30f42 0xad44228cd3011a 0x70444a80a910f6) (w 0xa401e88ad0fc6 0x7e2054c89f0326 0x2b4c37583410436 0x25f44ab892d0ec6)))) (q (q (q (w 0x17fc3d187a10f56 0x100c01788af16de 0x2c44448ba702aa 0x21143f18cd31956) (w 0x5a601488ad04b6 0xaf4159887b113e 0xa445680a910b2 0x98c691403d807a)) (q (w 0x43c09a845a8153 0xb0c12d8c6306fa 0x2bc1618262826b 0xc9464b81da8383) (w 0xb40a08159076e 0x22b43f1817d0af2 0x2bc03e803d0052 0x248410f84030f42))) (q (q (w 0x255c16186a11112 0x22b401e86030f46 0xa0418a86210052 0x255c161825b0382) (w 0x22b401e86030f46 0x6920b4c1690052 0x180c4be87e30f2e 0x70601488ad007a)) (q (w 0x2d720fec5770289 0x83e43d88450eb2 0x310c5a2812f0671 0x4be65e8491173e) (w 0x40a11ac28f0625 0x1bc4bc852b0b3a 0x1ea43d088f91346 0x119c3a6406f876a))))))) (q (q (q (q (q (q (w 0x1e8c004886b1406 0xa4456803d0c06 0xa9c43d82551112 0x5840ec805b0286) (w 0x222428a803302b6 0xcc442c405b9412 0xb0c16b884510f6 0xc54435828105b2)) (q (w 0x22b401e874517fe 0x15542af88890052 0x282426c805b0882 0x1454019816102ae) (w 0x16e2d584fa8067 0x40e223843d0a01 0x2dc24a809b01b1 0x21ac4c78325039e))) (q (q (w 0x23e446e89a30496 0x1ea43d089570012 0x1f8c01e86030f46 0xfdc08d8029115a) (w 0x222402d88ab0206 0xce019858709b2 0x4fc02dc10b01e1 0xcc04dc3030472)) (q (w 0x2de37583328067 0x222419984e90a41 0x1f8c2a2800916c6 0x1ea447c87a312ae) (w 0x18043d0892d09e6 0x36601488ad007a 0x266c29082ff1111 0x3644358a030f5a)))) (q (q (q (w 0x1f8c457896709e6 0x1e8449687a312ae 0xa4456803d0c02 0x1464023862081b3) (w 0x40e45580478ada 0xcc06c86450b56 0x18043d18957130a 0xce01488ad007a)) (q (w 0x1d62085c0d906a2 0x1e6c14a885900ba 0x97c556887b04aa 0x42c44480c510d6) (w 0x36401983370a2a 0x1e8c01e8029115a 0x21ea08dc7a111ba 0x2dfc444825506ae))) (q (q (w 0xcc08d84670216 0x180c01488ad01b2 0xce01488ad007a 0xcc45485e3115d) (w 0xf430187a1125a 0x222206cc029115a 0x1746698859096e 0x119c4af887b0eb2)) (q (w 0x36401488ad0bf2 0x2394455405d812e 0x21ec12b836902fa 0x21ac0628889180e) (w 0x22a424a809700ba 0x23e43d1803308ce 0x180c3d089a30f52 0x36401488ad007a))))) (q (q (q (q (w 0xd240e2854880bb 0x192c2c388ab0ac6 0x22241a886f70c8a 0x1e8c342886b018a) (w 0xa4456803d0c06 0x141c54f40c589b2 0x192c03f88ab1802 0x21ec0ab8845050e)) (q (w 0xbc466983270dee 0x1e8c4ab8351065e 0xf430187ab1302 0x31426c8029115a) (w 0x22a42fc80d900ba 0x71c2a4407f8066 0x92c2b1819f0b1e 0x22ac3258218818b))) (q (q (w 0x139403f8889018a 0x1f8c02e84d909c2 0x1a144ab80331152 0x22b401e86030f46) (w 0x1d1202ec0d90052 0x2a0a03fc56b063a 0x1d12062c4cf0ad2 0x44a06cc56b03de)) (q (w 0xc94052892100fe 0x248403f814104aa 0x48c43d8255044e 0x134418a816705f2) (w 0x285452080d9018a 0x23744d1803d071a 0x1e8c3d0898512ae 0x150413387e30bfe)))) (q (q (q (w 0x2a6203fc029115a 0xf401488ad0f2e 0x1fc45482030066 0x5a40e040338516) (w 0x99c01988af16de 0x27f421282928067 0x95419b837109b2 0x192c444863d0c76)) (q (w 0x22a43f181b10b56 0x1e8446e887b00fe 0x22b401e80330c06 0xd3c107407f8052) (w 0x7044448cd3108a 0x99c5b78cc1137e 0x268c46e892d10f6 0xf401986030f42))) (q (q (w 0x1fc4578029115a 0x1e8c4ab89850206 0xa4456803d0c06 0x255c4c280468067) (w 0x22b401e86030f46 0x3bc04e40478052 0x22ac325887b1862 0x22b401e88c080ff)) (q (w 0x11c03f824f0052 0x22aa062c03310d6 0xbca06cc0470362 0x74452089ef0a8a) (w 0x180c3d18957130a 0x22a401488ad007a 0x3bc0378b0a81df 0x21ac3f180d91152)))))) (q (q (q (q (q (w 0x22b401e86030066 0x1be023807f0052 0x139424680fd081d 0x1bc236846b09c2) (w 0x1e8446e807f018a 0xcc43587e30c06 0x11c014803d115a 0x18cc0958c8e807b)) (q (w 0x5142748c370e82 0x13cc37385450666 0x23e4496876316c6 0x1ea43d087ab12ae) (w 0xf445781650f46 0xcc43587e3008e 0x21ac0cc8029115a 0x15437b40298066))) (q (q (w 0xd74288403386a2 0x259c3d1403d83e2 0x94c0ed40478c06 0x1be65a865080ab) (w 0x325203fc5150a11 0xfa402f40c5828a 0x9c45d40d987de 0x3f61ef888e81df)) (q (w 0xf62081c1210671 0x1ecc311410b8056 0x3d432681c88227 0x24c085802b04c2) (w 0x132c26e80668217 0xc54181411b804e 0x11a409387b30c46 0x9c14582eb00ce)))) (q (q (q (w 0x9c02784cb0696 0x193407a404f8052 0x984145804f048e 0x14841d0404f8216) (w 0x56c11a8b3680cf 0xae015804e81eb 0x121c63c80990449 0x59c1ca84c9139a)) (q (w 0xc5428d8519071a 0x26bc4b687670f66 0x9840858473004e 0xac0038241018e) (w 0xcdc0af8a00809f 0x11cc2fd8191009e 0xb3c01582610216 0xae085802b0036))) (q (q (w 0x154a027c47307c1 0x161c0a9401f803e 0xd44195802711da 0x77428a80290abe) (w 0x3412027c04f0756 0xf840ee804f07a6 0x1c643e28520809f 0x243c1f38b6f0966)) (q (w 0x13c02e846701ba 0xf841a88473004e 0x4f401f81e1003e 0xc241f0851508e6) (w 0x13e504801f809e 0x26605083631075 0x912085c4210591 0x31dc31740998132))))) (q (q (q (q (w 0x37c2c383e70966 0x2d4c2904121804e 0x48430d41278abe 0x37c1028027024e) (w 0x26c02e8467009e 0x11cc18180dd062a 0x7e00f83e10472 0x23c18581090279)) (q (w 0xc9c232810d02ae 0x13e00f809304ba 0x17a02ecc490f89 0x2eac3a686e708e2) (w 0xc8c19081a112ae 0x228c0d880270352 0x8b412782ab0182 0x88c42b804f10d2))) (q (q (w 0xac03c82eb0fc2 0x7e00f80930052 0xa4015809900f1 0x13e00f824101b6) (w 0x46a047cb5f1145 0x1d1c6274099803e 0x7c32480328137 0x306066810e8067)) (q (w 0xcc00f83910391 0xc5988b56819b 0x15fc20085c90052 0x8c29e80c70132) (w 0x2b043a4807919a6 0xe843e380cd0f92 0xcc2c580db004e 0xe0158241003e)))) (q (q (q (w 0x24c450808f113d 0xc30b4023803e 0x255c01182db019a 0xcc01383a10f8a) (w 0xa2001c01f0482 0x161400180990836 0x302001c033003e 0xcdc1c0830f0266)) (q (w 0x55c28d8767135e 0x9c0b3810d018e 0x119419382db15ae 0x193400f825d00ca) (w 0x8042f883b28047 0x21a442782291716 0x1e41a6864d0046 0x105a001c0030056))) (q (q (w 0xb941a68ad90462 0x106c0274023803e 0x127c1a68033004e 0xc133801f0046) (w 0xcc09640238446 0x8c015858a809f 0x13c00f80330482 0x9c3898a0e8067)) (q (w 0x1d343e383dd000e 0x8f414b805114aa 0x93c00f80a10df2 0xc15582410046) (w 0x8a401580790306 0x13e019864d1716 0x3c00389d5004d 0x2e2c02788471082)))))))) (q (q (q (q (q (w 0x1e4127801f0452 0x193400180230056 0x29b411d404f8066 0x1d3408b86f31126) (w 0x13c0498b250052 0xaac019824f0306 0x13e001802b00f2 0x1463e38353141d)) (q (w 0x2e8400380270e92 0x2e2c42a8839001e 0x216c42b87d70452 0x1e4127801f009e) (w 0x90400180230056 0x9d2001c0330c9a 0x139c351400f86e6 0x8e001836a803f))) (q (q (w 0x2ba2015c0070051 0x1d1a019c3b508d2 0xb44013404f8012 0xbec44c4065800e) (w 0xd341728231011f 0x26661e874712ae 0x255c24a83250495 0x18cc3e387c50e92)) (q (w 0xa40038027067a 0x22643ef80a10132 0xd3417282311082 0x26600183df0482) (w 0x196001806507bd 0x30f43a786fb154d 0x28415880650052 0xf7c12a88551082)))) (q (q (q (w 0x19603c80990006 0x100405080e905a1 0x30600183df004e 0x11a42658be31491) (w 0x304003802919ba 0x1e400183df04aa 0x264032849b0452 0x1cf4014406580f2)) (q (w 0x33fc03081d5062a 0x57401c80030a6e 0x255c1d78b8b0c9a 0x193419e86330f8a) (w 0x19401c8b8b004e 0x90400183df00f2 0xe41d7802680c3 0x1ce404f4065869a))) (q (q (w 0x1eec17e838f187a 0xea453787290e8e 0x11a42658c4905f6 0x1c014864906ae) (w 0x17f41d7856d01de 0x26644c87df0482 0x1841a680651082 0xc54196811280cb)) (q (w 0x273423484cb0806 0x1f40aa8029043e 0x9c2a0800104ee 0x210404c835f048e) (w 0xb3c145800307be 0x19442a87df00c2 0x9c32683ae80cb 0x19603280391716))))) (q (q (q (q (w 0x2662c8856d02a5 0x1f40aa836d1399 0x185c0ea800d07da 0x7d4498800104b6) (w 0xb3c00183df0462 0xf3c06d400d8936 0x2ac1228057087a 0x27341b682a1012e)) (q (w 0x1f40aa815f02b6 0x412d80270452 0xf7c11881f51262 0xa424d82cf0006) (w 0x2640354057801a 0x9c006802900ae 0x194114849b03ea 0x2dbc16f400d80c2))) (q (q (w 0x2c94013800307be 0x284442140578126 0x24c592800307be 0x3402b807880c3) (w 0x15c08a81c880af 0x13c5214057801a 0xf7c120884310d2 0x18ac0e984770006)) (q (w 0x13c1738b54809f 0xc02c404f8c92 0x8bc25089b680b3 0x90403040658516) (w 0x1924032805880c3 0x15c02785310a6e 0x26e40304059801a 0x13c29b853100b2)))) (w 0x13e02b8649001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139650057699387),(1,2039995),(2,178675068846084),(3,2089179),(4,27984879669),(6,16711852104),(7,58488607913316497542913359735886651396),(8,18481908567373451606445969399240380330445500562582913209901060),(9,25503285339),(10,905323592807555193),(13,129207314849975),(14,145140366901257),(15,8523472969),(17,139654688309416),(18,13423018121),(19,17047691390),(20,1785946),(21,2089050),(22,66525151559718),(23,140200014946470),(24,1878137948508479541),(25,51683154010162),(26,1842014031989407748),(27,22952468571),(28,140204444393625),(29,110513066680473),(30,58488323959577209720048215986521964548),(32,74959009166789054369849399),(33,13691617436),(34,76775939968359106834317394),(35,8120803384),(37,14094852773211753881655),(38,222656339492894),(39,136902687129655),(40,15495837037896262918148),(41,11437260579116140511257),(42,1787965339506991108),(43,139654688481352),(45,119859452297371),(46,25703579739),(47,2804202360970393305092),(49,1116994974384062515),(51,1720507011601260638),(52,74960263815616339657555988),(53,136905305038960),(54,140203907727547),(55,208930832228384),(56,126951304944017213338402840),(57,8120655925),(58,23576045938027306682605586),(60,16711598134),(62,101167352037528),(63,130857723322555),(66,13135072689511304831124),(67,7584047140),(71,1711499813218639944),(72,9445881480412635848857),(73,16711901396),(74,9445800431013915459760),(77,27918032969),(78,1153061707239088311),(82,188021991727135),(83,103373414390132628451999768),(84,828762948898062484),(86,14966964382),(88,959367338091905177),(89,118790096345330748506652676),(90,819754098429468729),(91,69293758101699968216781717032342355972),(92,15704457325),(93,1148550408681463961),(94,12618653930183193395270),(95,14020939660391073857581),(97,1085478022927425689),(98,277323052425806766473933455364),(99,1917037),(100,128654135631929),(103,1085478022457639065),(104,3394471156330082484244),(105,139654621692030),(106,842272648067367071),(107,69826371108937),(108,32342123319906908749578244),(109,136905305702511),(114,1697916989009920004),(115,131953275003048),(119,17046683768),(121,12684451908),(122,8043636202882848841879),(125,959370087005331609),(126,12483231802),(127,8121049148),(128,544987236857798687),(129,2877975834164675854369),(131,508967785016541214),(133,1067471873238515917),(140,66498779238544706291056793),(142,810740300024061992),(143,24025546799),(145,103366375415972),(146,8855256909476933795897),(151,14094924830806865559593),(152,1932095923363119136),(154,7600905335715743006872),(155,1657521483037900879),(156,188022595706905),(160,1747438439814627332),(162,1769956437951479812),(166,1297054836638056472),(169,69826371223643),(172,1783467236833591300),(184,10773146265616138952741),(185,131955623403612),(187,1823999633479925764),(188,8560118013150130151560),(189,9445818463006825767088),(191,1805985234970443780),(192,196821104582697),(195,2877935295170020171806),(196,116560447733799),(198,8560248627435062763673),(199,572023679438364703),(202,8892235968219987648665),(203,69823686492182),(205,1085478023464296601),(206,9371765736944067092537),(207,213860246470686),(209,217708537167902),(210,15495837030751920357380),(211,25300787273),(213,13208220076033505034270),(214,188022595510297),(215,508966137829744713),(216,140203907702971),(217,959378882964111529),(218,4103829902888339174347881879394970347172626436),(219,12618473766408566849618),(222,215509513912350),(223,153387106943006),(228,17047617748),(229,777516413555760094553181618202),(230,9187564033328964608153),(231,213859440934916),(235,7248248868),(237,218257487446020),(239,216058464190468),(241,1342130966160039973),(243,12765570287405265018909),(244,7748821409414953013427809393278980),(245,12214591542),(246,1032557458388221084472038359044),(249,2877899259225504448536),(252,63477776521369959585503913998972813316),(254,1769974579893338116),(255,314460346836157933512206548996),(256,60452932493190221202358313),(259,14095010399198913462296),(260,27918327915),(261,1612327153331265559),(262,8560118009301034131592),(264,1342104577746755623),(265,208931100917805),(266,136905304703000),(269,210015244501039),(270,1765480878152605755),(271,112162468438180),(272,25504284717),(273,14228611241),(277,23891517517),(278,116560313516069),(281,1657386790178627625),(283,1032557458388221092719315091460),(287,945900135958416569349100191790),(288,2039903),(289,319780864324157444),(291,1121528814071619638),(300,16040845463),(312,15497012470253388922884),(315,136904970035381),(316,124826276771582035145990148),(317,1243039128766054421),(318,196821105074214),(321,218259165700100),(328,32946032764349315459284996),(332,119858847703092),(333,631421962300146392282639851579),(334,824258248819531924),(337,479136183723361989740284750751041939775492),(338,1148554809815146679),(361,25569378342),(362,945824577541238800366258470942),(368,124826276762586383515074614),(372,314460346836157934612724940804),(374,12550840489),(376,104466155479210),(379,571995639542898713),(380,22971841336692315527544836),(381,25502294107),(383,114852638687707050428293124),(384,1117021358972141679),(385,129205368488123),(386,954863184681312297),(392,508966137695526985),(396,15772303543),(402,26106028036),(404,9445818437714434064537),(409,8458710699116307277125022283694084),(410,69825095843902),(412,2877975834164675854366),(413,1711563578718756917),(415,210015244214319),(416,210015244214303),(422,16712081577),(426,8892398101105913299104),(428,207266465415199),(429,9445579739237602009241),(431,140204444623031),(434,8855256894083771007033),(435,9371765728147974070329),(439,126044611718862085066022916),(442,1116992775226982457),(443,16643981407),(445,1878208311078641668),(449,207266465144836),(451,12080373812),(452,1148550412104351927),(454,25503285340),(457,14094609578827983323160),(460,1711499812279115834),(462,1459208065542299714),(464,1720507014755377246),(465,9150639002940380889145),(469,129205234262170),(470,959382731254735001),(476,193520354983965),(477,508958441114132553),(478,2842967),(483,7139687983347417645198686195736580),(486,208913316618285),(488,1062978719843999914),(495,16711630906),(501,373840553466626052),(502,8228103641971012550808),(504,51682550030374),(506,3383611),(512,139654084100120),(518,572007184414990389),(522,8523497551),(524,208922914488380),(525,1121528264315855017),(527,69826572410953),(532,9445881487010645278889),(539,1540300897656430617),(543,9445818463007429746864),(546,9408924945719529644184),(548,571997288810340393),(553,6107504672),(555,12396716465226540220488),(560,227057674412063),(570,1720563082667376671),(571,140204444549301),(575,27985322075),(578,62128514326553),(581,1720444882952380439),(584,210030746918991),(602,119857237680279),(633,25636626511),(639,8120918038),(656,1720504262822191198),(674,25501802541),(678,1878102211831414891),(691,195720250826797),(704,1148520721666203814),(705,954864288220373144),(706,139654084329524),(715,13624737989),(736,1153058409979224233),(748,231455721349158),(753,25636626539),(761,28723265586),(771,752757008528485587979675664392),(772,8523751497),(773,74961518342881623808704693),(774,6862999526923884249145),(778,178125917454405),(814,8120631301),(826,3252489),(834,3416427),(836,28253503538),(837,3514711),(838,25502253147),(841,3252501),(849,69825297244233),(855,3514715),(859,3318049),(875,196835533275215),(883,3113037),(885,25501851693),(888,132507057873052),(898,9445818437715239444640),(899,3416379),(903,3187007),(907,3383643),(908,3416411),(911,3252549),(924,233653805088815),(926,25502113852),(930,66527701729336),(932,3449175),(934,27985068082),(945,3514721),(948,3481963),(962,139654084345910),(971,14631469149),(972,11437355163505415086118),(974,8338856165655434264734),(987,1085498367852109980),(993,14966522007),(1033,59379802587186),(1037,9445588753034396377243),(1047,10404224894390134603803),(1121,3121509),(1127,1720444884026351671),(1131,27716862022),(1133,8523726921),(1134,3383607),(1148,3481959),(1155,1873567271356948535),(1157,199018987479114),(1167,1477224113386323976),(1168,25501851677),(1172,27716632626),(1174,3383679),(1180,3984766966688788135977),(1188,210015244476478),(1189,140200283381914),(1190,140204444549304),(1192,190221686366234),(1195,3416445),(1199,140200014946454),(1200,3481897),(1202,69826370846758),(1203,3416141),(1206,572016532612694076),(1207,9482482240632663720090),(1209,23891681316),(1210,104465954169001),(1211,28253732937),(1214,3449209),(1217,2916357),(1218,3416421),(1220,3416373),(1223,24025874499),(1226,3137889),(1229,25636626494),(1231,210015244501071),(1233,3383639),(1237,69824491888702),(1238,180325209153544),(1247,210015244214327),(1251,69827109306430),(1255,423383449848995895),(1256,140754602934455),(1260,855784546461098150),(1263,3121273),(1265,1414162722144469018),(1266,1540347634215796818),(1267,423383449647669303),(1268,25502244956),(1270,188022797254729),(1275,130857723322570),(1278,6308782130),(1281,15772303541),(1290,25502244924),(1296,195720318132297),(1299,28253716516),(1301,1148550412171329694),(1302,193520221249616),(1303,59379131236388),(1305,1585329197416144969),(1306,544994932298260521),(1307,8121057316),(1310,12986931216839401267231),(1312,23891632164),(1313,1540282755110592537),(1314,122608030015637),(1317,103366643867802),(1318,1720444882952609847),(1320,3449191),(1321,77380624522854522282213435),(1330,69826169782310),(1332,69827109437534),(1333,195720317935657),(1335,140754602672239),(1337,855787295844262058),(1340,51683221012512),(1343,69827109462110),(1345,66527701991480),(1349,572017632124567612),(1353,210030746918959),(1355,8121098332),(1357,4685968450062046019646),(1358,112162736890010),(1369,51682550030386),(1370,60479448432713),(1376,3481969),(1382,13691756731),(1385,28186492957),(1386,3449161),(1387,136905372663989),(1391,3449189),(1395,16108044397),(1403,12986931216838931570757),(1405,139653681234029),(1412,210015244181535),(1413,66526762311702),(1414,14094393438491462590558),(1416,11585127268431583174682),(1422,188022797328454),(1425,846777897163571369),(1426,14631469139),(1433,6863008542919232012345),(1435,104466222637223),(1440,954863188641259577),(1442,210015244607582),(1445,7379517383580169338937),(1448,819747501359702073),(1452,959367887847833757),(1455,208914793455707),(1457,25501802525),(1459,136354072559709),(1466,188022797328406),(1468,14631469151),(1470,207265324261417),(1471,8120844338),(1487,1612358492768100393),(1491,13691756725),(1508,7139640941020871595131666516082692),(1509,12986931206393436872736),(1512,115463336817676664395079716),(1513,9150666023437828227180),(1529,188022796804115),(1530,66527701671977),(1533,8121057340),(1534,1585336893124976672),(1535,544994932499611701),(1554,8633760840166997958697),(1560,140203907727543),(1561,1148548761762881719),(1563,210015244001311),(1566,22951976982),(1567,1153061708312830135),(1568,195717969240100),(1569,210015244607550),(1572,27985281115),(1573,11363446580123690835993),(1575,22951977033),(1577,855784545857093782),(1581,210015244632155),(1590,23891640325),(1593,23891386441),(1598,1878061525001658410),(1601,9445818464107210014889),(1606,1010265461661490445447026245664),(1616,132507192090782),(1618,188025011920969),(1622,828761849184362533),(1624,1121500773102297254),(1628,195720250826793),(1631,112712626946228),(1633,842270998262964375),(1641,117110539198617),(1646,140204444418229),(1649,7584178249),(1655,918837140468826260),(1658,9372026982011304837172),(1662,139654084378682),(1666,13825990843),(1668,7181082669),(1669,139654621692024),(1679,9371765743541136859193),(1685,24026013775),(1693,25703596105),(1711,9445881484260389650584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2461108 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e416782a51299 0x344498057009e 0x21bc004809a801b 0x13e006800307be) (w 0x15e014800d0c12 0xf7c02b864d14a5 0x26aa02bc62b0006 0x1e419e840d0532)) (q (w 0x3400183df00ae 0xd3442740578052 0x1d7c51982010536 0x6dc3a387490012) (w 0xefc00183df08d2 0x15c0778039001a 0xa426582410bfa 0xeec027403980f2))) (q (q (w 0x15c077803906be 0x132c120800d0bfa 0x2de455940398052 0xf7c128800d164a) (w 0xe601c88690006 0xe8467a80310f89 0xefc00183df0482 0xe40038027001a)) (q (w 0x1f1400d8b0c809f 0x24c00183df0062 0x21ba018c007004e 0x3412080310c12) (w 0xe4003804f004e 0xd3400380228063 0xa2011c0390062 0x344518093083e)))) (q (q (q (w 0x3bc2518cdc8063 0x341df85fd0062 0x128c56b40398046 0xe400683bf0046) (w 0xa43cb83108073 0x15b401880ef000e 0xe4035800d0bfa 0x79c0f480268063)) (q (w 0x1c643af87c7005e 0x1d240be818912ae 0x1f844f283f10e8e 0x9040148797164a) (w 0xc432685c10126 0x341df800307be 0x273c1ef40318046 0xd7c03c82410006))) (q (q (w 0xe60148469001a 0x9040018a4d07bd 0x5f41f8404f804e 0x1f1c027807900fa) (w 0xefc0e68ca50e92 0xc412082db001a 0xe401380290046 0x91a01cc02908d2)) (q (w 0xe4011803104ee 0xc1ef8449009f 0xe4003800d004e 0xed4050819680af) (w 0x19342e080571072 0x13c19e8023039a 0xefc013800307be 0xe40038031001a))))) (q (q (q (q (w 0x13e4d5800c8073 0x279c537835700f1 0xed400183df156a 0x15e1208649001a) (w 0x5f412083f10019 0xcdc19e80791962 0xf7c02b8027009e 0xa2027c0230006)) (q (w 0x1e202bc00708d2 0xa420d801b05ee 0xc1ef8469076a 0x15c0138039001a) (w 0x35a00dc04f0062 0x217401382410b22 0x15c006801b0072 0x132c1dd401b809e))) (q (q (w 0x85400380290482 0x32018c00d0072 0x9c01c82150c12 0x6e00d80318062) (w 0x25dc05e827701b5 0x11dc01380390e92 0x13e00683b50046 0x9c4014831d0e79)) (q (w 0xd0410d819f04ee 0x26b402787c70742 0x1f9c13c87b30e4a 0xe400183df0c12) (w 0x9c00d80310032 0xed4011824108ee 0x6c0c9853d001a 0xe01c800d077e)))) (q (q (q (w 0x22cc07180e101b1 0x3600187e9111e 0x6e185805b0625 0x255c00940239986) (w 0x9e30080138f46 0x9c45982d31429 0xc5409f8c330b0e 0x56c59b801b0626)) (q (w 0xa9c0be80070052 0x9841b082a10552 0x230c65c401b8006 0x22cc42f887116be) (w 0x3d44ec40318006 0xe61b08261000e 0x152442d8bf510d9 0xc430087a30d0a))) (q (q (w 0x161c2d88ae717a6 0xc600180070052 0xc461982cd0f85 0x1e7401f810919de) (w 0x7140ab813b096a 0xaa401181630072 0xd8400d80f50b02 0x16044b78261000e)) (q (w 0x1c1b0801b01ea 0x96404e402384c2 0x6e00d8023187e 0x11a41bb8b670955) (w 0x8e00180070052 0xc4408041111d 0xe608f85a88063 0x1cf401fc2ef0e99)))))) (q (q (q (q (q (w 0x1e8c38c84ad12ae 0x132c00380290bfe 0xa426d80070052 0x1c0148469000e) (w 0x1cf42bb82908083 0x255c6248ad3049e 0x17fc3d1897d16fe 0x1f7443a846909b6)) (q (w 0x30c400380290082 0x27da020c1b10b56 0x17cc357802307ce 0x11a42d58c3100c6) (w 0xc02080070052 0x18c409404f8362 0x157c036800316ce 0x1046188469009e))) (q (q (w 0x1e2d580070052 0xe61db8039131d 0x2fcc2f986af0959 0x13e5ba846900ee) (w 0x15e3d180e51891 0x12ac2588129105d 0x16e001853880b3 0x21c2030c0031095)) (q (w 0xc45240658006 0x1b6001889a80d7 0x22da03bc0030c9d 0xc44040798006) (w 0x26600188b28127 0x217a04dc0030fd1 0xc685409d8006 0x286001860a813f)))) (q (q (q (w 0x112034c00300d1 0xc03140458006 0x2ae00180d280c7 0xdd205ec00306ed) (w 0xc1d140c18006 0xe0018300819b 0xa7c16182cb0001 0x16942d381be81a7)) (q (w 0x1e844d188d7014e 0xa2053c5ff076a 0x47404e40d7897e 0x36e32e809a81b3) (w 0x3f206fcd1f01dd 0x2d0403540e19666 0x3a65a5806c81c7 0x5e207ac60d01f9))) (q (q (w 0x97406a4109858a 0x43632589d081ab 0xba2087c17300d5 0x1b9c17f4113863a) (w 0x2ce63680b2822b 0xa2005c00b0021 0xfec014401188e6 0x46e1fe8028822f)) (q (w 0xa2076c0ed0051 0x134c01440eb81d6 0xa62628028823b 0x162078c4a701e1) (w 0x2c2e740598be2 0x99c00480f48017 0xac23f87a281eb 0x4a08fc0650bfe))))) (q (q (q (q (w 0xac08f886f000e 0x178a009c0650bfe 0x47e04c80031a76 0x48606b8a450051) (w 0x24a093c4dd0349 0x4a612780fd0036 0xce05e803300d9 0x362096c2ad00c1)) (q (w 0x49206cc2670572 0xac099c4cb152e 0x834067413b8126 0xaa409d82490a6a) (w 0x24c05a80c10042 0x2d4154819a8043 0x29a2067c0c10126 0x4ee06f859103d6))) (q (q (w 0x24c06781250042 0x24c2b68bfa8043 0x32842ac40cf824a 0x45c01480ed060e) (w 0x132c2af8acd0022 0x188443a84c910f2 0x3344ab80090c46 0x218c2ff80ff0f46)) (q (w 0x24c06783150126 0x13a419940cf862a 0x4041a3413d8fb6 0x23e409e89c70436) (w 0x2ff40a0870f0f52 0x15140a286b30726 0x255c5b186e70fb6 0x1d8c3d0892d0576)))) (q (q (q (w 0x1e8c43180090f56 0x24c01080e90bfe 0x137426582068043 0x3fa074c7a1125a) (w 0xdfc1a888750636 0x220c003864b019a 0x30415482490042 0x86067809310c6)) (q (w 0x4ec01580930266 0x860498021024a 0x924641843f1455 0x132408c40cf8c96) (w 0x3f430f806b01d6 0x1f1418a831b12ae 0x40605e863312da 0xcf41be8acd01f9))) (q (q (w 0x84c01e4119866e 0xd144c289570ec6 0x1eac26884cf0686 0x17fc54b89c70f46) (w 0x4c43987d9070e 0x157c01082af024a 0x255c19d403d815e 0xe7428f4125930a)) (q (w 0x11ac01a826f0e46 0x151431086e716c6 0x4ce4c289570e9a 0x204a09dc03d013d) (w 0x11a4494413d88d2 0xbec3d9802b027f 0x84032824f00f2 0xf409d81438056))))))) (q (q (q (q (q (q (w 0x1e405e81ae807b 0x4b4032413b80da 0x47a05ac021016a 0x654036835b0de2) (w 0x30405a803d0492 0x51c5e5412d8552 0xcdc14683290932 0x24b43b180bd1336)) (q (w 0x1ee43d987bd0e92 0x157c09683150c42 0x84124819500da 0xaa406080b5007a) (w 0x13440fc412d81be 0x12640668af70ace 0x2b7c3a4892d0ec6 0xa341a183450af6))) (q (q (w 0x4643dc87b30f7a 0xc541bc862112da 0xe6c04d855f015e 0x194124819500da) (w 0x30405a803d0042 0x2f409680df0552 0x266c09287c4825b 0x14440a38355066e)) (q (w 0x56e2af82a90782 0xc8419180a300bd 0xd5419b896d032e 0xe5c1cd809b0abe) (w 0x37c05e812d02b6 0x9240ca806d0042 0xf406080650552 0x11b40ed40a3816a)))) (q (q (q (w 0x144684868902b2 0x5441dc86f1019a 0xe6c04d80a3028e 0x9240ca806d072e) (w 0xf40108065049e 0x37c15480c1016a 0xec424c40a3817a 0x86c0a2828d037a)) (q (w 0x11842a28b631336 0x1d6c3a48957125a 0x2f4051875f0eba 0x654036839b0136) (w 0xf401080650492 0x37c15480c1016a 0xac265813c8147 0x194127855f0146))) (q (q (w 0x266c06f40a38042 0x4f43d9802b125a 0x194127855f0c3e 0x9bc28f412d8042) (w 0x37c028896d15be 0x2f409684cb0056 0x26c2af8021066e 0x4b606680a300ca)) (q (w 0x33409680f306fd 0x2d401e82a90492 0x25b2079c0a30182 0xd6c08c8315017a) (w 0x15ec37880df02a2 0x8415480f3000e 0x2d401e82490abe 0x1744cd40f38182))))) (q (q (q (q (w 0x1bc40a881190202 0x1762af82a90af6 0xd0c1a2891f0379 0x70c4b681df002e) (w 0x11b428f816704de 0x1a2456f8ad508d6 0x2f402e80cd00a2 0x3cc32585db01be)) (q (w 0x194127809b0abe 0x9240ca806d0042 0x30405a803d0552 0xd140fc40178146) (w 0x22c24340518686 0x7bc4df82f880bb 0x17437880cd1482 0x38c0088519072a))) (q (q (w 0x188437384c909a2 0x26144ab892d0c3e 0x17fc3d187a101d2 0xf43ec855f015e) (w 0xabc0098873016a 0x7e200bc0170042 0x104426883430af2 0x188431186311612)) (q (w 0x255c3ec80b5015e 0x21cc3d587630f46 0x17fc3d0892d0026 0xcca01ec021055e) (w 0x188c584857909a2 0x255c47c892d0c42 0x17fc3d187a90f42 0x4c439803d0b4a)))) (q (q (q (w 0xf601082af0fb2 0x2bc30e838700e1 0x13440f781f880bb 0x2c2402e861f146e) (w 0x23e449687631526 0x1eac4be895712ce 0x17fc3d187a90f42 0xf405a87d9015e)) (q (w 0x84157801310e6 0x17608d8d04807b 0x22e01e862b013d 0xf4045814301dd) (w 0x28e00489068117 0x33637388c318e5 0xd0c2d3818512c9 0x33c29a803281c7))) (q (q (w 0x33e124864b0122 0x13b42658b0900e1 0x15dc5e440718f8e 0x31243b18b63079a) (w 0x12c3e287cb12ae 0x26c0388749014a 0x37c26584ed08d2 0x5c05a80af019e)) (q (w 0x8401e8065049e 0x126200bc0c10116 0x12e3a48a510416 0x2b4c2a280511335) (w 0x12c3af87b90f8e 0x2bc01083b5019a 0x37c032809b016a 0xac01e806d017a)))))) (q (q (q (q (q (w 0x92405a80c3002e 0x1eda00bc0c10116 0x97c591402181d6 0x6ec29a8024807b) (w 0xbd4256404b8372 0x62c03e40518be2 0x328203ec3ad00e3 0xa4010c02101da)) (q (w 0x165c090408b822e 0x2d62b78a20814b 0x306278842f0955 0x121a061ccd30445) (w 0xe1c53f40cd8242 0x7ec1e88134819f 0x88c44340df83ee 0x159451a885717fe))) (q (q (w 0xae462540eb9142 0x125c0d5807502da 0x93c12982430666 0x268c4c48b7f08ea) (w 0x12443d189570a8a 0x23e43d0892d1526 0x63a03ac5ff0f52 0x88c06c40ed89ea)) (q (w 0x406128812881e7 0x13cc19984e90545 0x8b45e88607003a 0x23e44b0822310ae) (w 0x1d8c3d0892d0f52 0x19d400488870f56 0x15140a286dd02b2 0x255c5b186e70fc2)))) (q (q (q (w 0x229c43486030f46 0xefc2e180eb000e 0x3fc423401d90d2 0x88c039888681ff) (w 0x7600e886901b2 0xd64139861d14d5 0x310400c81f900aa 0x215c116860717a2)) (q (w 0x25844c489850446 0x1d8c3d0892d0f52 0x56400488870f56 0x1f8437381450dba) (w 0x1e8c4ab854516c6 0x1c45388690bfe 0x7444985c301d6 0x2444380f310d2))) (q (q (w 0x1ac43485ff0f46 0xac265810e8033 0x6600c81c9003b 0xbe2039c16f144d) (w 0x3ae467854903ca 0x3ce4a4821b047d 0x46613683250e99 0x3232016c7990059)) (q (w 0xd601a8c3701da 0x8841c38ad303da 0x12444b3898512ae 0x25f42e188730237) (w 0x1e8449687a911f2 0x26144c187ab0ec6 0x312094c6010f46 0x1d8c2e185111616))))) (q (q (q (q (w 0x132c170412d8f56 0x22e08e808a826b 0x30dc319812b0259 0x12445b181ed09d2) (w 0x24b43d488f912ce 0x255c11089830f42 0x4ae30087a3130a 0x1d3436b803900a9)) (q (w 0x1e8c2e1854107d6 0x1e844d187a911f2 0x5dc3c481590c02 0x146c08c86208073) (w 0x11c0a0803915f6 0x884094812b16c6 0x1e8c4c289571306 0xfac03a40398c02))) (q (q (w 0x255c4b3854516c6 0x18043d189851306 0xe601c85850156 0x9e0158007004d) (w 0x255c02380e50d19 0xe401586010f46 0x18043d189851306 0x22c0108a9c8073)) (q (w 0x2b34132830c80ab 0xa203ac08b0042 0x44010807500ba 0x134404180d08053) (w 0x7f202ec31b04a2 0x2b7c05940758af2 0x75c3dc808102de 0x17403a862100d2)))) (q (q (q (w 0x19407e831b0136 0xfd407b81ca80bb 0x2d8c26887b301a2 0xc6c128857900ea) (w 0x278c07b827a8103 0x1ecc0f1868907ea 0x188403481d70f72 0x1a4c36c805d0102)) (q (w 0xd040d1804d037a 0x1dd43e284911526 0x3f412880090636 0x1472026c0650136) (w 0x261402c826d0c2a 0xa0c3a640598e32 0x6f202cc71f00b2 0x17631980c5147a))) (q (q (w 0x1dd43e284911526 0x56426e80590eba 0x61a02cc17f0d5a 0x124413e8a930682) (w 0x28c49c87750f8a 0x1a612880090636 0x29943e2821118f9 0x17643c14081968a)) (q (w 0xf9c54d890b042e 0x139c27480d7037a 0x51436c808109b2 0x27a45b184c902ee) (w 0x2060a98d090dce 0x1f1c279821b00b9 0x314287405d8ebe 0x1a2024c0490292)))))))) (q (q (q (q (q (q (q (w 0x3f402685650b36 0x4402a404d80ca 0x313c02c862280ab 0x1f1c3a480550996) (w 0x15e417585c30a42 0x1665b180750aee 0x1a62798b09033d 0x1a43e383250d11)) (q (w 0x164049824f01c6 0x2e404d8b630282 0x148202cc5770af2 0x164034c7b3125a) (w 0x132401440598172 0xa6034861f0d1a 0x1f1400889570101 0x26400185e302a6))) (q (q (w 0x13417580590052 0x3bc00c80650136 0xe404f8039017a 0x1b9c5b18144809b) (w 0x40409e40598a8a 0x2e4032802b0996 0x1a601c804d000e 0x115405a83970015)) (q (w 0x1a2403d80048017 0x11a44a886150716 0x26c2a0800b0046 0x1ce43d987170996) (w 0x15b409b8a6b0a32 0x25cc52887bb1582 0xac17d87b915be 0x26467181b4800b)))) (q (q (q (w 0x26c39c8519000a 0x1eec3b48ac115be 0x1ee403987b30e2e 0x1e42b6802b05f6) (w 0xe4032804d00d2 0x2e1a58a72800b 0x24b426e84cb01e5 0x248411b404d8f42)) (q (w 0x14d40c6406992ae 0x221407680a680e7 0x13402a407b89c6 0x242ff828b00f6) (w 0x492026c5ff0f46 0x1e8c15d804d018e 0x15457d404d8bfe 0x2462781251122))) (q (q (w 0x1e844d1804d113a 0x31a026c5ff0f46 0x49407a892d0a42 0x138c2ff87a30f42) (w 0x640268073109a 0x1406c82bb002e 0x24b43b1811a809b 0x1e843d5897d11f2)) (q (w 0x1f642ff87a30f52 0x1362e1804d10e6 0x188c02e82690d11 0x15e43d98b6300b2) (w 0x132c23481350aee 0xa2c2e180550052 0x26409282088053 0x407e80290192))))) (q (q (q (q (w 0x26c002801700e6 0xefc00c80ef00ca 0x122c24c405d817a 0x1ee43d98749125a) (w 0x1bf437f819f00b2 0x114c081833480e7 0x64c00080fd00aa 0x1400b828b0582)) (q (w 0x169c03983b501de 0xed408f801f11b6 0x26c00c805d00da 0x13405e80ef00ca) (w 0x11b40ef4001815e 0x87408a87b90d12 0x27f43e28633133e 0x285200fc2510012))) (q (q (w 0x1f144ab813304d2 0xa404c80b90bc6 0x7e04d801f01fa 0x25c0be833718a5) (w 0x1f1424c852b0c66 0x114a014c7470eea 0x3f40de80550292 0xa44ab800900b2)) (q (w 0x47c46d86a30b4e 0x5c00c801f076a 0x1415b809d0136 0x2f4000806100ca) (w 0x2b2000c04d01de 0x192c086809102f6 0x25407f80198492 0x9242148315197e)))) (q (q (q (w 0x4c15482bb01b2 0xd5c32580070036 0x7e0008005002e 0x44404a80191abd) (w 0x9242148385197e 0x1ee456f8a6b013a 0x3f4265831b0c4e 0x192c1ab801f0172)) (q (w 0x6c009802b0552 0x1400b8001000e 0x33f427180668003 0x1e8c3d0892d0012) (w 0x2600080ab0bfe 0x2400dc0cf10dd 0x25d2004c0010156 0x7e171800906ae))) (q (q (w 0x5e00f80170071 0x2ac01c80d90035 0xe200dc0170002 0x5c00d801301b2) (w 0x15d41e38c3c802f 0x2b4c62489a30ec6 0x1e8c3d087ab12fa 0x1f5426585ff09b6)) (q (w 0x401c82bb1092 0x24009802b002e 0x212421b887e8013 0x4004809e8027) (w 0x1ecc135813e802f 0x1e403282fb010e 0x5c0158001000a 0x1613380018012)))))) (q (q (q (q (q (w 0x153445a822100d1 0x260008957130a 0x214c09783191115 0xc6400440179122) (w 0x26144c1825b0586 0x49a004c0170002 0xcdc06940178996 0x280c000401b82fa)) (q (w 0xccc268838d003f 0x24b411084911612 0x1e844c2895711f2 0x224430087a30f52) (w 0x2c42014c7dd10ea 0xe0c300403981f2 0x1564ab836e809b 0x1e8c4c2898306f5))) (q (q (w 0x1d40de40598c02 0x2b4c01a833880bb 0x34ac3ee84e31336 0x24b43b182211526) (w 0x26144ab896711f2 0x1ea43d087ab12fa 0x22442e186010f46 0x260c026828b19fa)) (q (w 0xd630087a3130a 0x45c09080850509 0x1360008011023a 0x10c07d851501bd) (w 0x15c0268ba7043e 0x261405586f1008e 0xb0c2a688b516b2 0x412d86010f46)))) (q (q (q (w 0x18043d189851306 0xd601a88a7006a 0x4401a80590051 0x36c26581a48053) (w 0x24b462d89490c5a 0x1430187a112fa 0xe443c40298052 0xd04199831f0c46)) (q (w 0x260c1108491110e 0x255c38388f9125a 0x1e8c3d487a1130a 0xa601480350c02) (w 0x5c428d801f018d 0x119c01683250d72 0x255c3a688dd0442 0x18043d187a1130a))) (q (q (w 0x1fac448888304aa 0xa600280350052 0x42a00bc005002d 0x640d9807d0196) (w 0x96c32584450e0a 0x44af83570586 0xb611082f88033 0xe22013c0270051)) (q (w 0x5f4293858707da 0xb0c1ab802f0162 0x5542c1800104b6 0xd600082c3005e) (w 0x23a01cc03b0001 0x10e3d18957034e 0x257c000808d0539 0xfc4a8402f805e))))) (q (q (q (q (w 0x1c64265873d08d2 0x1e8c4ab802b0732 0x9e01480270c02 0x2aa014c0110631) (w 0x4c45c403f81d2 0x13627980b68027 0xd044ab89210faa 0xad43ed804c80b3)) (q (w 0x255c490834100b2 0x1ea43d088f9125a 0x1362ff83670f46 0x16600081750161) (w 0x53403786eb0289 0x16444383411242 0x255c49687631306 0x1e8c3d087ab130a))) (q (q (w 0x1bfc38185ff0d6e 0xa2c01380af057e 0x202cc0050326 0x62c025403d807a) (w 0xe7c243803d04fe 0x6cc08e807d0492 0x2a201ec00104b6 0x47401e80a1014a)) (q (w 0x412d807d0366 0xaa402c8070807b 0x31cc0a2404b804e 0xec15f889d0dfe) (w 0x143f58193015e 0xf445340658002 0x255c490822100ca 0x22442ff87a3130a)))) (q (q (q (w 0xa2c01382a90096 0x260088008807b 0x1e8449687a911f2 0x12e01e85ff0f46) (w 0x260c025836f110d 0x26144ab88f9125a 0x17fc3d187a90f42 0x23e400488a68097)) (q (w 0x1e8c3d0892d0f52 0xf601e804b0bfe 0x3124285840b00ad 0x1d8c4c184db0996) (w 0x17fc3d187ab130a 0x5c15e87d68097 0xf202bc97d01d2 0xa34585403d8096))) (q (q (w 0x138c03d8885138e 0xcf405f404b804e 0x1bc15f81f904aa 0xd040cf81f30dfa) (w 0x260c0258921067e 0x261401380af002a 0x1d8c3d1870712ae 0x1e8449684f30f56)) (q (w 0x21d2025c001000a 0x9c026883f056a 0x12e02585fe809b 0x2dfc1108c7307d5) (w 0x2244441892104aa 0x255c025889d1306 0x542ff87a3130a 0x401e8193009a))))))) (q (q (q (q (q (q (w 0x3844c18054809b 0x1ea447c87a3130a 0x6742ff87a1125a 0xf601e804d004e) (w 0x13643082bd1099 0x15340148c2510b5 0x1e8c12d82a900ae 0x1a3202ac0010bfe)) (q (w 0x164055405793be 0x12c0554059807a 0x12e0c98059007a 0x6cc1cf81170199) (w 0x69426481c900fa 0x260c00b84e30742 0x1e844be8985125a 0x9c15485ff0f46))) (q (q (w 0x412d803d0156 0x16c0844059800a 0x12c02c803d004a 0xad420040258002) (w 0x9c02580250f0a 0x26fc3c24025807a 0x1e8c0558cfd0012 0x1e8449687a911f2)) (q (w 0xf401285ff007e 0x1540264009815e 0x94013800916a2 0x2401e81c88013) (w 0x212415e885c8013 0xf61828856804b 0x257c04b84ff0055 0xaa01fc0090002)))) (q (q (q (w 0x12e00380c700ae 0x32b451b404d8012 0x17fa02ac00117f6 0xac01d80438086) (w 0xee000804d0012 0x11a402a824d16fd 0x9c004802b0552 0x13401d83650ada)) (q (w 0x2201dc03f004e 0xbc000401d803a 0xe340208042805f 0x132c2ff87a312ae) (w 0x2401780150056 0x13400e403f8002 0x2a5c012401d807e 0x2401584cb0096))) (q (q (w 0x26013803b003a 0x2419380210755 0x192c40d401d8002 0x924193894b06a2) (w 0x30c00440258002 0x41401640278002 0xe343a2802d8456 0x255c00482eb018e)) (q (w 0x18043d189851306 0xd2c181803b800a 0x40048327002a 0x88463982f8807f) (w 0x10646368893020a 0x10600280c7071a 0x1f84021c017114d 0x241758041003a))))) (q (q (q (q (w 0x1e8c4be8957130a 0x334c01f86050083 0xfe00080090176 0x2fea020c0410bfd) (w 0x84064838d005a 0x255c4c180431496 0x17fc3d1897d130a 0x334c19382eb002a)) (q (w 0x2401380bb007e 0x334c0208001000a 0x8600080090176 0xd2c1bf80e70015) (w 0xb600082d9064e 0x11c26882f917f5 0x43c45182330ada 0x1f8442b803d1126))) (q (q (w 0x1ea4560800905d6 0xb400a80050bfe 0x9c0048cd300ee 0x3c200ac0010042) (w 0xa241be8089029e 0xd44178815701ce 0xb64193802b1296 0x9c00a802d8002)) (q (w 0x200ac0090042 0x96c0004021864e 0xf61618000804f 0x201fc95f0001) (w 0x1534000404199a6 0x11e0d980008087 0x2025c94b0001 0x2ec000404d81f6)))) (q (q (q (w 0x15e06a800080ab 0x202cc1230001 0x14075400185da 0x16e0008008800b) (w 0x84005815700b1 0x15e0ee80568017 0x1fa00ec4cb0039 0x328400e8a830abe)) (q (w 0x240058b5100ae 0x7a00ec01500b6 0x740e480118022 0x60c0838052803f) (w 0x10dc0d6886116fa 0x1e8446e89a30026 0x2c5a887850c02 0x1004004805b05d6))) (q (q (w 0x4e00f8015003a 0x760058b510075 0x24009805b002a 0x5400e80088027) (w 0xd44181401580b6 0x5400480130042 0x4e14189288013 0x310a00ac0090135)) (q (w 0x1dd43e285270036 0xa404c80030086 0x2401e802701de 0x24035800901fa) (w 0x1bac490805e8037 0x11b400ec9570dce 0x26fc4fe80450f8a 0x24c07e80ef017a)))))) (q (q (q (q (q (w 0x54004801b00c6 0x12000c0010037 0xc1c68a1509a2 0x1b9c3c180990172) (w 0x1f1c00480150f72 0x4404c8b9f14a2 0x2c0498001013a 0x1ac004801b01de)) (q (w 0x265451640018012 0x1cfc10e84571336 0x27b41db81cf03be 0x10543a48b1d009e) (w 0x13742658469002e 0x100c004801501de 0x3f42e18027008e 0x743e240038012))) (q (q (w 0x114526847108de 0x3bc26e80030126 0x5400480fd0002 0x1ef40a581308007) (w 0x18cc16a811503fe 0x542bb85790682 0x2484024805c800b 0x1f143e589570ec6)) (q (w 0x542bc8577000a 0x14400981a2800b 0x1f1438b83410c66 0x132c3468c490f66) (w 0x542d385a509ba 0x44c0a58a788023 0x1cf2009c01503fe 0x1f2c4ab8763001e)))) (q (q (q (w 0x1400986330f8a 0x169c00885790aee 0x3f426e84cb0b4a 0x12007c009002a) (w 0xa0c060851d15ee 0x5640c0852502ce 0x294438c876300b2 0x1f2c18a831f15be)) (q (w 0x15e42bb87c70f8a 0x3c0a9862f1516 0x5407e84dd0996 0x1444cd40058012) (w 0x1ecc344892d0e2e 0xc54234873d0f72 0x132c0028061009a 0x27407e80ef09ba))) (q (q (w 0x11a402240058012 0x13742e18003000a 0xe00480ef0002 0xe001800900d5) (w 0x24c09c8749002d 0x54020800b00c2 0x3bc001806b0012 0xca000c0090002)) (q (w 0x6403180310072 0x40158469004a 0x2dd2001c009017a 0xd404b877b0d16) (w 0x4015803f005e 0x8a002c009017a 0x1d540b58951001a 0x2e40318689145e))))) (q (q (q (w 0x2401584cb08d2 0x290c1de89508017 0x154025806101ba 0x27400280930016) (w 0x2f423480070006 0x24000802b0996 0x1e2000c00900d6 0x27a001c0010012)) (q (w 0xfa002c0010012 0xbec3dc8749006e 0x1e00180050056 0x184005c4850005) (w 0x24049802b0072 0x1c002802b0276 0x400180090ada 0x1840168062801b))) (q (w 0xac265800b027a 0x24000856d0126 0x1c00680050006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h51 h52 h58 h59 h61 h62 h64 h81 h96 h107 h112 h114 h115 h122 h123 h125 h126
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
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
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
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2461108 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3969,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1102 70),(R (R Z1901 u69 69) u97 97),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z424,Z4074,Z424,Z424⟩,(R Z1317 u122 122),(R Z2164 u122 122),Z3380⟩,⟨(R u6 Z650 6),Z1456,(R Z2432 u112 112),Z3585⟩,⟨(R u51 Z905 51),(R u96 Z1636 96),(R (R Z2801 u114 114) u126 126),Z3803⟩⟩,⟨⟨⟨Z187,(R Z3993 u42 42),Z187,Z187⟩,(R u71 Z1146 71),(R u70 Z1951 70),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u43 Z484 43),(R Z4118 u42 42),(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1371 u123 123),Z2269,Z3433⟩,⟨(R u7 Z694 7),(R u62 Z1499 62),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3639⟩,⟨(R Z973 u52 52),(R (R Z1741 u66 66) u97 97),Z2820,Z3858⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4020,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 Z1198 96),(R u71 Z1999 71),(R Z3261 u125 125)⟩,⟨(R Z550 u44 44),(R Z1400 u32 32),(R Z2325 u125 125),Z3501⟩,⟨(R u71 Z729 71),Z1550,Z2700,Z3690⟩,⟨Z1002,Z1800,(R Z2858 u115 115),Z3880⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4047,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1255 121),(R Z2061 u112 112),Z3327⟩,⟨Z590,Z1417,(R u48 (R u43 Z2387 43) 48),Z3550⟩,⟨(R u81 (R u65 Z835 65) 81),Z1573,(R u50 Z2754 50),Z3761⟩,⟨(R u6 Z1060 6),Z1849,Z2902,(R Z3917 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3979,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),(R u6 Z1918 6),Z3095⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,(R Z1321 u122 122),(R Z2169 u122 122),Z3386⟩,⟨(R u70 Z664 70),Z1468,(R u48 Z2450 48),Z3593⟩,⟨(R u81 Z925 81),(R u1 Z1644 1),(R u51 Z2807 51),Z3824⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4005,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u7 Z1965 7),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z506,Z4135,Z506,Z506⟩,Z1375,Z2283,Z3441⟩,⟨(R u7 Z701 7),(R u96 Z1509 96),(R (R u51 (R Z2617 u49 49) 51) u52 52),Z3654⟩,⟨(R Z977 u52 52),(R (R Z1745 u66 66) u114 114),Z2830,Z3862⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4028,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1207 96),Z2005,(R u96 Z3297 96)⟩,⟨Z557,Z1405,Z2329,Z3510⟩,⟨(R u48 Z746 48),(R Z1558 u32 32),(R (R Z2722 u49 49) u61 61),Z3719⟩,⟨(R (R Z1025 u5 5) u17 17),(R (R Z1823 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3884⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4052 u42 42),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1270,(R u57 (R u43 Z2076 43) 57),Z3335⟩,⟨Z610,Z1421,(R u48 Z2392 48),Z3566⟩,⟨Z856,(R u96 Z1614 96),(R u62 Z2761 62),Z3776⟩,⟨(R u6 Z1069 6),Z1860,Z2908,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1122 7),(R u6 Z1925 6),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4089,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1334,(R u43 Z2188 43),Z3413⟩,⟨(R u70 Z673 70),(R Z1479 u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3610⟩,⟨(R (R Z949 u67 67) u115 115),(R u1 Z1655 1),(R u51 Z2811 51),Z3829⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4009,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1170,(R u7 Z1974 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,Z1383,(R Z2301 u61 61),Z3469⟩,⟨Z709,(R u96 Z1518 96),Z2690,Z3661⟩,⟨Z986,(R u43 Z1751 43),Z2840,Z3868⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4033,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1223 57),(R u48 Z2022 48),Z3317⟩,⟨Z574,Z1409,(R u62 (R u48 Z2345 48) 62),Z3517⟩,⟨(R u96 Z777 96),(R u96 Z1564 96),Z2736,Z3733⟩,⟨(R u81 Z1035 81),Z1837,Z2886,Z3899⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4060,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1290,(R u57 Z2083 57),Z3351⟩,⟨(R (R Z628 u69 69) u73 73),Z1436,Z2396,Z3572⟩,⟨(R Z866 u17 17),(R u96 Z1620 96),(R u50 Z2766 50),Z3783⟩,⟨(R u6 Z1076 6),(R Z1874 u5 5),(R u57 Z2928 57),Z3943⟩⟩⟩,⟨⟨⟨⟨Z161,Z3987,Z161,Z161⟩,(R u7 Z1129 7),(R u70 Z1944 70),(R Z3103 u123 123)⟩,⟨⟨Z477,Z4109,Z477,Z477⟩,(R Z1347 u59 59),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3424⟩,⟨Z682,Z1487,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3629⟩,⟨Z954,(R u50 Z1699 50),Z2815,Z3837⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4015,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1190,Z1979,Z3257⟩,⟨⟨Z533,Z4164,Z533,Z533⟩,Z1390,Z2311,Z3488⟩,⟨(R u71 Z721 71),Z1545,(R (R Z2694 u114 114) u115 115),Z3668⟩,⟨Z998,(R u51 (R u43 Z1763 43) 51),(R Z2853 u115 115),Z3876⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4039,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1235 57),Z2038,Z3321⟩,⟨Z578,(R u96 Z1413 96),Z2382,Z3524⟩,⟨(R u81 (R u65 Z828 65) 81),(R u96 Z1569 96),(R Z2750 u125 125),Z3756⟩,⟨(R u81 Z1043 81),Z1845,Z2892,Z3907⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z4066 u42 42),(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1294 u58 58),Z2154,Z3373⟩,⟨(R u6 Z642 6),(R Z1450 u61 61),Z2424,Z3578⟩,⟨Z882,(R u96 Z1629 96),(R u62 (R u50 Z2771 50) 62),Z3789⟩,⟨(R u70 Z1093 70),Z1881,(R u121 Z2944 121),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3971,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1103 70),Z1905,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z433,Z4076,Z433,Z433⟩,(R Z1318 u122 122),(R Z2166 u122 122),Z3382⟩,⟨(R u6 Z651 6),Z1457,(R (R Z2433 u107 107) u112 112),Z3586⟩,⟨(R u51 Z907 51),(R u96 Z1637 96),(R (R Z2804 u114 114) u126 126),Z3805⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z3994 u42 42),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1148 71),Z1952,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u43 Z490 43),(R Z4119 u42 42),(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1372 u123 123),(R (R Z2271 u107 107) u112 112),Z3434⟩,⟨(R u7 Z695 7),(R u62 Z1500 62),(R u51 Z2613 51),Z3641⟩,⟨(R Z974 u52 52),(R (R (R Z1742 u66 66) u97 97) u114 114),Z2821,Z3859⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R Z4021 u42 42),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u96 Z1200 96),(R u71 Z2000 71),(R Z3262 u123 123)⟩,⟨(R Z551 u44 44),(R u96 Z1402 96),(R Z2326 u125 125),Z3505⟩,⟨(R u71 Z730 71),Z1552,Z2704,Z3696⟩,⟨Z1003,Z1806,Z2859,Z3881⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4048,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 (R u81 Z1257 81) 121),(R Z2062 u112 112),Z3328⟩,⟨Z599,(R u96 Z1418 96),(R u48 (R u43 Z2388 43) 48),Z3551⟩,⟨(R u81 (R u65 Z837 65) 81),Z1575,(R u62 Z2755 62),Z3762⟩,⟨(R u6 Z1063 6),Z1850,Z2903,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3980,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),(R u6 Z1921 6),Z3096⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,Z1322,(R u43 Z2181 43),Z3388⟩,⟨(R u70 Z667 70),(R Z1476 u125 125),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3596⟩,⟨(R u81 Z926 81),(R u1 Z1647 1),Z2808,Z3826⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4006,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z3211⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z4136,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1377,(R Z2297 u61 61),Z3443⟩,⟨(R u7 Z703 7),(R u96 Z1510 96),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3656⟩,⟨Z981,Z1746,Z2834,Z3863⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4029,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1212,Z2011,(R u96 Z3299 96)⟩,⟨Z560,(R u96 Z1406 96),(R u62 (R u48 Z2332 48) 62),Z3512⟩,⟨(R u48 Z752 48),(R u96 Z1561 96),(R (R Z2725 u49 49) u61 61),Z3721⟩,⟨(R (R Z1027 u5 5) u17 17),(R (R Z1824 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3885⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4054,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1271,(R u57 (R u43 Z2078 43) 57),Z3337⟩,⟨Z616,Z1428,(R u43 Z2393 43),Z3568⟩,⟨(R u50 Z858 50),(R u96 Z1615 96),(R u62 Z2762 62),Z3778⟩,⟨(R u6 Z1071 6),Z1864,Z2909,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z4102 u42 42),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1344 u59 59),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3415⟩,⟨(R u70 Z674 70),(R Z1480 u125 125),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3611⟩,⟨Z951,(R Z1661 u49 49),(R u51 Z2812 51),Z3830⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4010,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1176,(R u7 Z1976 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,Z1384,(R Z2302 u61 61),Z3470⟩,⟨(R u71 Z714 71),(R u96 Z1519 96),Z2691,Z3663⟩,⟨Z990,(R u51 Z1752 51),Z2841,Z3873⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4034,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1226 57),(R u48 Z2025 48),Z3318⟩,⟨Z575,Z1410,Z2360,Z3519⟩,⟨(R Z787 u112 112),(R u96 Z1565 96),Z2742,Z3735⟩,⟨(R u81 Z1037 81),Z1839,Z2887,Z3900⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4062,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1291 u58 58),(R u121 Z2096 121),Z3352⟩,⟨Z633,Z1439,(R u43 Z2399 43),Z3574⟩,⟨(R u81 Z872 81),(R u96 Z1621 96),(R u62 Z2767 62),Z3784⟩,⟨(R u6 Z1077 6),(R Z1875 u5 5),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨Z162,Z3988,Z162,Z162⟩,(R u7 Z1130 7),(R u70 Z1947 70),(R Z3104 u122 122)⟩,⟨⟨(R u43 Z478 43),Z4110,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1348 u59 59),Z2263,Z3425⟩,⟨Z686,(R u62 Z1488 62),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3632⟩,⟨Z957,(R u50 Z1705 50),(R u51 Z2817 51),Z3839⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4016,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1191 96),(R u71 Z1988 71),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z535,Z4166,Z535,Z535⟩,Z1391,Z2315,Z3491⟩,⟨(R u71 Z723 71),Z1546,(R (R Z2695 u114 114) u115 115),Z3670⟩,⟨Z999,(R (R (R (R Z1796 u67 67) u97 97) u107 107) u115 115),(R Z2854 u115 115),Z3877⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4043,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u121 Z1246 121),Z2040,Z3322⟩,⟨Z579,(R u96 Z1414 96),(R u48 (R u43 Z2383 43) 48),Z3545⟩,⟨(R u81 (R u65 Z830 65) 81),(R u96 Z1570 96),(R Z2751 u125 125),Z3758⟩,⟨Z1045,Z1846,Z2896,Z3909⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4068,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1295 u58 58),Z2156,Z3375⟩,⟨(R u6 Z644 6),(R Z1451 u61 61),(R (R Z2429 u107 107) u112 112),Z3579⟩,⟨(R (R Z897 u66 66) u114 114),(R u96 Z1631 96),Z2782,Z3791⟩,⟨(R u70 Z1095 70),Z1886,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3973,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1105,(R u6 Z1912 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z443 u42 42),Z4078,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1319 u122 122),(R Z2167 u122 122),Z3384⟩,⟨(R u6 Z653 6),Z1460,(R u48 Z2437 48),Z3589⟩,⟨(R u51 Z916 51),(R u96 Z1638 96),(R (R Z2805 u114 114) u126 126),Z3806⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3997,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1150 71),Z1958,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u43 Z493 43),(R Z4120 u42 42),(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1373 u123 123),(R (R Z2274 u107 107) u112 112),Z3436⟩,⟨(R u7 Z697 7),(R Z1502 u32 32),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3652⟩,⟨(R Z975 u52 52),(R (R (R Z1743 u66 66) u97 97) u114 114),(R u51 Z2823 51),Z3860⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4023,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1202,(R u71 Z2002 71),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z552 u44 44),Z1403,(R Z2327 u125 125),Z3508⟩,⟨(R u71 Z732 71),Z1553,Z2710,Z3716⟩,⟨Z1004,(R (R Z1820 u44 44) u52 52),Z2862,Z3882⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4049,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u81 Z1260 81) 121),(R Z2063 u112 112),Z3331⟩,⟨(R Z601 u5 5),(R u96 Z1419 96),(R u48 (R u43 Z2389 43) 48),Z3563⟩,⟨(R u81 Z840 81),Z1576,(R u62 (R u50 Z2758 50) 62),Z3763⟩,⟨(R u6 Z1065 6),Z1851,Z2906,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3981,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1118 7),(R u6 Z1923 6),Z3097⟩,⟨⟨Z463,Z4086,Z463,Z463⟩,Z1328,(R u43 Z2183 43),Z3390⟩,⟨(R u70 Z668 70),(R Z1477 u125 125),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3602⟩,⟨Z929,(R u1 Z1649 1),Z2809,Z3827⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4007,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1158,(R u7 Z1968 7),Z3231⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z4137,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,Z1378,(R Z2299 u61 61),Z3446⟩,⟨(R u7 Z704 7),Z1512,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3658⟩,⟨Z984,(R u43 Z1748 43),Z2835,Z3864⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4031,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1216,(R u48 Z2016 48),(R u96 Z3308 96)⟩,⟨Z566,(R u96 Z1407 96),(R u48 Z2333 48),Z3514⟩,⟨(R Z760 u32 32),(R u96 Z1562 96),(R (R Z2726 u49 49) u61 61),Z3722⟩,⟨Z1032,(R (R Z1825 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z3886⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4058,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1274,(R u57 (R u43 Z2080 43) 57),Z3339⟩,⟨Z622,Z1433,(R u43 Z2394 43),Z3569⟩,⟨(R u50 Z860 50),(R u96 Z1617 96),(R u62 (R u50 Z2764 50) 62),Z3780⟩,⟨(R u6 Z1073 6),Z1866,Z2910,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1126 7),(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4104,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1345 u59 59),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3417⟩,⟨(R u70 Z676 70),Z1481,(R u121 (R u81 Z2532 81) 121),Z3613⟩,⟨Z952,Z1693,(R u51 Z2813 51),Z3833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4013,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1184 u32 32),(R u7 Z1977 7),Z3245⟩,⟨⟨Z530,Z4161,Z530,Z530⟩,Z1385,Z2304,Z3472⟩,⟨(R u71 Z717 71),(R Z1532 u126 126),Z2692,Z3665⟩,⟨Z992,(R u51 (R u43 Z1754 43) 51),Z2846,Z3874⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4036,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),(R u48 Z2028 48),Z3319⟩,⟨Z576,Z1411,Z2362,Z3521⟩,⟨(R u81 (R u65 Z821 65) 81),(R u96 Z1566 96),(R Z2747 u125 125),Z3737⟩,⟨Z1039,Z1840,Z2889,Z3903⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4063,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1292 u58 58),(R (R (R Z2112 u73 73) u97 97) u107 107),Z3353⟩,⟨(R u6 Z635 6),Z1440,(R u43 Z2401 43),Z3575⟩,⟨(R u81 Z873 81),(R u96 Z1626 96),(R u62 Z2768 62),Z3786⟩,⟨(R u70 Z1086 70),(R Z1877 u5 5),(R u121 Z2942 121),Z3947⟩⟩⟩,⟨⟨⟨⟨Z163,Z3991,Z163,Z163⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R u62 Z3178 62)⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,Z1356,Z2264,Z3427⟩,⟨(R u7 Z688 7),(R u62 Z1490 62),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3633⟩,⟨Z963,(R Z1715 u42 42),(R u51 Z2818 51),Z3840⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4017,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1194 96),(R u71 Z1993 71),(R (R Z3259 u123 123) u125 125)⟩,⟨Z538,Z1395,Z2317,Z3498⟩,⟨(R u71 Z726 71),Z1547,(R (R Z2696 u114 114) u115 115),Z3680⟩,⟨Z1000,(R (R (R (R Z1798 u67 67) u97 97) u107 107) u115 115),(R Z2855 u115 115),Z3878⟩⟩,⟨⟨⟨Z315,Z4044,Z315,Z315⟩,(R u121 Z1249 121),Z2049,Z3324⟩,⟨Z580,Z1415,(R u48 Z2385 48),Z3546⟩,⟨(R u81 (R u65 Z832 65) 81),Z1571,(R Z2752 u125 125),Z3759⟩,⟨(R u81 Z1048 81),Z1847,Z2897,Z3911⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4072,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1307,Z2158,Z3376⟩,⟨(R u6 Z647 6),(R Z1453 u61 61),(R (R Z2430 u107 107) u112 112),Z3581⟩,⟨Z898,(R u96 Z1634 96),Z2783,Z3792⟩,⟨(R u70 Z1097 70),Z1892,Z3052,(R Z3957 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3977,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u6 Z1915 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z446 u42 42),(R Z4079 u42 42),(R Z446 u42 42),(R Z446 u42 42)⟩,(R Z1320 u122 122),(R Z2168 u122 122),Z3385⟩,⟨(R u70 Z661 70),Z1462,(R u48 Z2439 48),Z3591⟩,⟨(R Z919 u17 17),(R u96 Z1639 96),Z2806,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3998,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u71 Z1152 71),(R u7 Z1962 7),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z495,(R Z4122 u42 42),Z495,Z495⟩,(R Z1374 u123 123),Z2276,Z3437⟩,⟨(R u7 Z700 7),(R u96 Z1508 96),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3653⟩,⟨(R Z976 u52 52),(R (R (R Z1744 u66 66) u97 97) u114 114),(R u51 Z2824 51),Z3861⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4027,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1204 96),(R u71 Z2004 71),Z3295⟩,⟨(R Z553 u44 44),Z1404,(R Z2328 u125 125),Z3509⟩,⟨Z739,(R Z1555 u32 32),(R (R Z2721 u49 49) u61 61),Z3718⟩,⟨Z1019,(R Z1821 u44 44),Z2869,Z3883⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4051,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1269,Z2064,Z3333⟩,⟨(R Z602 u5 5),(R u96 Z1420 96),(R u48 Z2390 48),Z3564⟩,⟨Z845,Z1586,(R u50 Z2760 50),Z3775⟩,⟨(R u6 Z1067 6),Z1852,Z2907,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z3098⟩,⟨⟨Z466,Z4087,Z466,Z466⟩,Z1330,(R u43 Z2185 43),Z3412⟩,⟨(R u70 Z670 70),(R Z1478 u125 125),(R (R u48 Z2459 48) u64 64),Z3606⟩,⟨(R u81 Z935 81),(R u1 Z1653 1),Z2810,Z3828⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4008,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1163,(R u7 Z1971 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z527,Z4139,Z527,Z527⟩,Z1379,(R Z2300 u61 61),Z3467⟩,⟨(R u7 Z706 7),Z1513,(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3660⟩,⟨Z985,(R u51 Z1749 51),Z2836,Z3866⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4032,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1220 57),(R u48 Z2019 48),(R (R Z3311 u112 112) u126 126)⟩,⟨Z569,(R u96 Z1408 96),(R u62 (R u48 Z2343 48) 62),Z3515⟩,⟨(R u96 Z771 96),(R u96 Z1563 96),Z2729,Z3724⟩,⟨Z1034,Z1828,(R (R Z2885 u52 52) u64 64),Z3895⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4059,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1280,(R u57 Z2081 57),Z3341⟩,⟨(R (R Z627 u69 69) u73 73),Z1434,(R u43 Z2395 43),Z3570⟩,⟨(R u50 Z863 50),(R u96 Z1618 96),(R u50 Z2765 50),Z3782⟩,⟨(R u6 Z1074 6),Z1869,Z2911,Z3940⟩⟩⟩,⟨⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u7 Z1127 7),(R u70 Z1941 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z474,Z4108,Z474,Z474⟩,(R Z1346 u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3422⟩,⟨(R u70 Z679 70),Z1486,(R u50 Z2560 50),Z3620⟩,⟨Z953,(R u50 Z1696 50),Z2814,Z3835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4014,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1187 u32 32),(R u7 Z1978 7),Z3247⟩,⟨⟨Z532,Z4162,Z532,Z532⟩,Z1389,Z2306,Z3473⟩,⟨(R u71 Z720 71),Z1534,Z2693,Z3666⟩,⟨Z996,(R u51 (R u43 Z1760 43) 51),Z2847,Z3875⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4037 u42 42),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1232 57),Z2034,Z3320⟩,⟨Z577,(R u96 Z1412 96),(R (R Z2381 u112 112) u126 126),Z3522⟩,⟨(R u81 (R u65 Z824 65) 81),(R u96 Z1567 96),(R Z2748 u125 125),Z3739⟩,⟨(R u81 Z1041 81),Z1841,Z2890,Z3905⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4065,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1293 u58 58),Z2152,Z3372⟩,⟨(R u6 Z638 6),Z1445,Z2422,Z3577⟩,⟨(R u81 Z876 81),(R u96 Z1628 96),(R u62 (R u50 Z2770 50) 62),Z3787⟩,⟨(R u70 Z1089 70),Z1880,(R u121 Z2943 121),Z3949⟩⟩⟩,⟨⟨⟨⟨Z164,Z3992,Z164,Z164⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u43 Z481 43),(R Z4114 u42 42),(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1370 u123 123),Z2265,Z3432⟩,⟨(R u7 Z691 7),(R u62 Z1491 62),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3635⟩,⟨Z972,Z1730,(R u51 Z2819 51),Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4018,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,(R u71 Z1994 71),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z549 u44 44),(R Z1396 u32 32),(R Z2323 u125 125),Z3500⟩,⟨(R u71 Z727 71),Z1549,(R (R Z2697 u114 114) u115 115),Z3689⟩,⟨Z1001,Z1799,(R Z2857 u115 115),Z3879⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4045,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 (R u81 Z1251 81) 121),(R Z2059 u112 112),Z3326⟩,⟨Z584,Z1416,(R u48 Z2386 48),Z3547⟩,⟨(R u81 (R u65 Z834 65) 81),Z1572,Z2753,Z3760⟩,⟨Z1057,Z1848,Z2900,Z3915⟩⟩,⟨⟨⟨Z421,Z4073,Z421,Z421⟩,Z1312,Z2161,Z3378⟩,⟨(R u6 Z648 6),(R Z1454 u61 61),(R (R Z2431 u107 107) u112 112),Z3582⟩,⟨Z903,(R u96 Z1635 96),(R (R Z2800 u114 114) u126 126),Z3801⟩,⟨(R u70 Z1100 70),(R (R Z1900 u69 69) u97 97),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
