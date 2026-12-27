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
private def s2232267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630920282) (lf 155653) (lf 155653)) (lf 7315267629) (lf 52232641470487) (lf 141304157634800)) (node (node (lf 1433759) (lf 128657088397396) (lf 1433759) (lf 1433759)) (lf 1414163272302936090) (lf 6376087583) (lf 3211569)) (node (lf 1253401) (lf 116561924366468) (lf 136355080093896) (lf 3457381)) (node (lf 14966595743) (lf 15906611405) (lf 1080995317913600174) (lf 1089576))) (node (node (node (lf 1351813) (lf 117657945423896) (lf 1351813) (lf 1351813)) (lf 7449468971) (lf 52232909905995) (lf 3383707)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 4094124061) (lf 122060556337312) (lf 3440955)) (node (lf 828750302635278472) (lf 963883583378350214) (lf 1062978719843958954) (lf 3309935)) (node (lf 2885984291) (lf 16040845519) (lf 141303419314353) (lf 15704563818))) (node (node (node (lf 684626317392527492) (lf 16643981352) (lf 684626317392527492) (lf 684626317392527492)) (lf 7583703081) (lf 1810525) (lf 3326223)) (node (lf 5704425491) (lf 138551150198956) (lf 15705358563) (lf 3408201)) (node (lf 1286173) (lf 1044945627757707400) (lf 139104396091627) (lf 3424633)) (node (lf 56628540153895) (lf 5704933443) (lf 3080313) (lf 12483354682))) (node (node (node (lf 1679493) (lf 126456320278586) (lf 1679493) (lf 1679493)) (lf 170427993604118) (lf 121510733455517) (lf 3277089)) (node (lf 47830836387863) (lf 5033730115) (lf 128108608643271) (lf 3408215)) (node (lf 14832378013) (lf 6241755211) (lf 7584211023) (lf 3408255)) (node (lf 58827831877675) (lf 51132995624981) (lf 141304224653533) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 15704662122) (lf 548899) (lf 548899)) (lf 11879686315) (lf 1540282755446259734) (lf 3219847)) (node (node (lf 139273) (lf 119861129461846) (lf 139273) (lf 139273)) (lf 103916399648923) (lf 14967070935) (lf 3424565)) (node (lf 1261025489527685140) (lf 56629748359235) (lf 59930565173323) (lf 3408231)) (node (lf 12819095703) (lf 7449747535) (lf 62129856716849) (lf 12483338298))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 11745452199) (lf 12765570287955625000986) (lf 3293449)) (node (node (lf 10134659219) (lf 136355146301546) (lf 10134659219) (lf 10134659219)) (lf 8389107771) (lf 140752254009504) (lf 3375425)) (node (lf 50031738740763) (lf 1646665) (lf 68727060930667) (lf 3441009)) (node (lf 2751766563) (lf 12396576851988690042896) (lf 8892402629997261095088) (lf 16644087928))) (node (node (node (lf 630801) (lf 116560447045686) (lf 630801) (lf 630801)) (lf 12550856883) (lf 68725718605901) (lf 3211543)) (node (lf 5704491029) (lf 105015911309471) (lf 7315431461) (lf 3539273)) (node (lf 2214830101) (lf 58829979623499) (lf 139104127639725) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 5839151123) (lf 3080313) (lf 14228185172))) (node (node (node (lf 918828892453732484) (lf 138550948364346) (lf 918828892453732484) (lf 918828892453732484)) (lf 855785096552530070) (lf 16980353237) (lf 3260711)) (node (lf 84023517438318590189256710) (lf 4899512387) (lf 127008828350631) (lf 3359067)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 7449960527) (lf 3539327)) (node (lf 10994736874783114616866) (lf 1531274456545771540) (lf 1153060608667254972) (lf 327697)))) (node (node (node (node (lf 9798992004) (lf 16644186232) (lf 9798992004) (lf 9798992004)) (lf 15906250925) (lf 122060220809414) (lf 3285391)) (node (node (lf 1187977) (lf 136353804124246) (lf 1187977) (lf 1187977)) (lf 855787295844221098) (lf 14967038111) (lf 3359031)) (node (lf 101715094462613) (lf 56630687948871) (lf 13355938164705535475786) (lf 3359083)) (node (lf 1318945) (lf 7449862223) (lf 1657386792661942320) (lf 14228168788))) (node (node (node (lf 1237127) (lf 12482723880) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 121510733373595) (lf 3260685)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 1024061) (lf 811075) (lf 3522881)) (node (lf 102814874558611) (lf 1477224663142154248) (lf 8389533805) (lf 3391859)) (node (lf 335909) (lf 16174948559) (lf 811091) (lf 1105937))) (node (node (node (lf 630813) (lf 128655075131446) (lf 630813) (lf 630813)) (lf 20670021668) (lf 12839352759550854397980) (lf 3473689)) (node (lf 117108525703317) (lf 105015575691422) (lf 1603340847549022244) (lf 3342673)) (node (lf 6241361941) (lf 12175328513094859710530) (lf 1135039063399415980) (lf 3391869)) (node (lf 126455515504774) (lf 14698586323) (lf 16712007864) (lf 14630838362))) (node (node (node (lf 647215) (lf 126457259802696) (lf 647215) (lf 647215)) (lf 136901614297241) (lf 139103053717709) (lf 3424553)) (node (lf 100615985504407) (lf 46734412161093) (lf 1071984270166769830) (lf 3342685)) (node (lf 6375612447) (lf 13758980293) (lf 110620845065368920025317422) (lf 1106053)) (node (lf 102266259734699) (lf 120960574963908) (lf 3129438) (lf 12482723857)))) (node (node (node (node (lf 303109) (lf 100065759117336) (lf 303109) (lf 303109)) (lf 3288719403) (lf 999917328870719638) (lf 3449251)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 855786745484361882) (lf 14967087265) (lf 3506487)) (node (lf 101715631349897) (lf 118211393167559) (lf 129207851638955) (lf 3178861)) (node (lf 10805829785) (lf 14966972619) (lf 141303419363505) (lf 14630821978))) (node (node (node (lf 40134926082057) (lf 14630469672) (lf 40134926082057) (lf 40134926082057)) (lf 3288719401) (lf 999920078253867162) (lf 3211535)) (node (lf 1220629) (lf 8389107741) (lf 6913024035) (lf 3162439)) (node (lf 120409073901723) (lf 128107132035269) (lf 68727060930605) (lf 3539315)) (node (lf 30239321546787) (lf 8855378520966094717072) (lf 1728691) (lf 1105960))) (node (node (node (lf 1417361) (lf 109963645616186) (lf 1417361) (lf 1417361)) (lf 169328817504276) (lf 16980353243) (lf 3277083)) (node (lf 1237015) (lf 175925887369248) (lf 1612349146651181126) (lf 3473749)) (node (lf 12684861595) (lf 119860593524939) (lf 1957999) (lf 3506557)) (node (lf 1333088032240467976) (lf 14698569875) (lf 208915598770268) (lf 15704580202))) (node (node (node (lf 1695889) (lf 138551887888456) (lf 1695889) (lf 1695889)) (lf 1531963) (lf 52232909938767) (lf 3195179)) (node (lf 118209782210711) (lf 97926090784102505085681668) (lf 136904835915977) (lf 3514795)) (node (lf 10551960966121102983190) (lf 14832771277) (lf 132507192058063) (lf 1187973)) (node (lf 4094009387) (lf 990909030104334484) (lf 141304224751857) (lf 14228267092))))) (node (node (node (node (node (lf 286725) (lf 15435874321) (lf 286725) (lf 286725)) (lf 4094009381) (lf 1540282755446358086) (lf 3162371)) (node (node (lf 1695903) (lf 131955623329876) (lf 1695903) (lf 1695903)) (lf 172627285327898) (lf 6376054863) (lf 3309873)) (node (lf 18143619768341) (lf 954875284611965060) (lf 136355549880520) (lf 3506533)) (node (lf 10671579287) (lf 1695823) (lf 1080995317645164718) (lf 12214255621))) (node (node (node (lf 1613957) (lf 119856968712216) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 52232909905947) (lf 3178761)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 8389107771) (lf 140752388325536) (lf 3506491)) (node (lf 828750302635262088) (lf 1035941177416278150) (lf 1071985919098699946) (lf 3342703)) (node (lf 2886000675) (lf 8781650092566125297862) (lf 132506789224625) (lf 16107044869))) (node (node (node (lf 900799099506311300) (lf 16912449576) (lf 900799099506311300) (lf 900799099506311300)) (lf 91882494582086001678942224) (lf 51133398294605) (lf 3490067)) (node (lf 1946361877) (lf 138551150198940) (lf 7315677253) (lf 3424585)) (node (lf 1946378261) (lf 1044949476249747592) (lf 132507057873101) (lf 3449251)) (node (lf 56628540137507) (lf 5704933395) (lf 3080313) (lf 13422362631))) (node (node (node (lf 1417373) (lf 128655343566906) (lf 1417373) (lf 1417373)) (lf 101717107957911) (lf 139103053766861) (lf 3162407)) (node (lf 47832447000599) (lf 5570617411) (lf 128108608413863) (lf 3424599)) (node (lf 12684861589) (lf 7315497035) (lf 7584210991) (lf 3441023)) (node (lf 58827831894059) (lf 46734814781461) (lf 140754468831452) (lf 16912449543)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107044881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992683) (lf 122609976631447) (lf 3227907)) (node (node (lf 270353) (lf 126458199326806) (lf 270353) (lf 270353)) (lf 103916399583387) (lf 14967070927) (lf 3473717)) (node (lf 1261021641035644936) (lf 47834058006599) (lf 59930565173291) (lf 3424615)) (node (lf 14966579351) (lf 6375989323) (lf 1657386792662171728) (lf 13422362629))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (lf 12819226795) (lf 12765561280206010400794) (lf 3178765)) (node (node (lf 10403094675) (lf 138554169589866) (lf 10403094675) (lf 10403094675)) (lf 68723570860077) (lf 1859683) (lf 3408193)) (node (lf 50031738707987) (lf 40136939708425) (lf 8389501035) (lf 3457393)) (node (lf 303139) (lf 12396716465226540220432) (lf 9445818464107209818288) (lf 16912449541))) (node (node (node (lf 237573) (lf 117659958689846) (lf 237573) (lf 237573)) (lf 12282388627) (lf 68725718605853) (lf 3227927)) (node (lf 83418980732527781374738436) (lf 105015844192430) (lf 195720318304324) (lf 3195211)) (node (lf 4093911069) (lf 58829979639883) (lf 139104396091597) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 6107586627) (lf 141303956185273) (lf 14362001415))) (node (node (node (lf 253969) (lf 116561655005256) (lf 253969) (lf 253969)) (lf 828762948696850582) (lf 14832803997) (lf 3309863)) (node (lf 84023517546408279781031942) (lf 46734412128323) (lf 1071984270166999238) (lf 3391835)) (node (lf 1302559) (lf 6241755205) (lf 7449960495) (lf 57349)) (node (lf 129204361732267) (lf 1531270608053633044) (lf 139104060407996) (lf 1187880)))) (node (node (node (node (lf 1089541) (lf 16912449553) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 122060220809366) (lf 3293443)) (node (node (lf 1319057) (lf 138552827412566) (lf 1319057) (lf 1319057)) (lf 855787295844221082) (lf 122610245099727) (lf 3408183)) (node (lf 101715631349911) (lf 98530627489893313900199942) (lf 13355938164705535475754) (lf 3391851)) (node (lf 2214846489) (lf 14027448519) (lf 1657386792527724592) (lf 14362001413))) (node (node (node (lf 1368199) (lf 13422362664) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 122610245066907) (lf 3293453)) (node (lf 12013756563) (lf 8389107757) (lf 811043) (lf 3547567)) (node (lf 120409073885339) (lf 1477224663142137864) (lf 7584194637) (lf 3424627)) (node (lf 368677) (lf 14027432137) (lf 24831082578) (lf 1187975))) (node (node (node (lf 630829) (lf 131953610063926) (lf 630829) (lf 630829)) (lf 20670021652) (lf 12839492372788972978204) (lf 3490073)) (node (lf 702645114753925252) (lf 4094042145) (lf 195720318058532) (lf 3375445)) (node (lf 6241624093) (lf 129206509478091) (lf 1080994218401956012) (lf 3416479)) (node (lf 126456052375686) (lf 14295916691) (lf 140754200363192) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 128656283091016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12416630936) (lf 139103053717661) (lf 3457321)) (node (lf 118209782161559) (lf 5167980613) (lf 1071983720075411622) (lf 3277151)) (node (lf 2080595991) (lf 14832738507) (lf 132507192090855) (lf 139269)) (node (lf 128654538801323) (lf 990909030104334484) (lf 25636487262) (lf 13422362641)))) (node (node (node (node (lf 565253) (lf 102264782405656) (lf 565253) (lf 565253)) (lf 3288719399) (lf 1794139) (lf 3482023)) (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 17248805073) (lf 3522871)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 1071986469458690250) (lf 3309933)) (node (lf 10805813401) (lf 16040714443) (lf 141303419347177) (lf 15435874309))) (node (node (node (lf 79790579942186610048679940) (lf 15435874344) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703087) (lf 999920078253801626) (lf 3244303)) (node (lf 1677893651) (lf 139100906021037) (lf 7181459523) (lf 3211591)) (node (lf 120409073868947) (lf 128106595131529) (lf 8389501005) (lf 3252619)) (node (lf 56627600613411) (lf 1728595) (lf 15168323762) (lf 12214255623))) (node (node (node (lf 1679505) (lf 116560715481146) (lf 1679505) (lf 1679505)) (lf 1499191) (lf 14832853149) (lf 3408159)) (node (lf 30238247673875) (lf 21475229728) (lf 1612349146651181094) (lf 3490133)) (node (lf 14832345243) (lf 128656686547147) (lf 62129856929895) (lf 3539325)) (node (lf 1333091880732508168) (lf 981902380739747986) (lf 208915598770236) (lf 16107044871))) (node (node (node (lf 1302663) (lf 117661971955796) (lf 1302663) (lf 1302663)) (lf 33539064422427) (lf 6376087639) (lf 3244331)) (node (lf 6715326495144419672198) (lf 117111747322053) (lf 136905372803273) (lf 3375461)) (node (lf 10805829787) (lf 15906513101) (lf 132507192058031) (lf 10200743941)) (node (lf 7315234859) (lf 120960574849172) (lf 17249050873) (lf 14362001425))))) (node (node (node (node (node (lf 548869) (lf 15436226662) (lf 548869) (lf 548869)) (lf 7315234853) (lf 1540282755446358038) (lf 3187075)) (node (node (lf 1695919) (lf 136353669906516) (lf 1695919) (lf 1695919)) (lf 105016045559963) (lf 6376054815) (lf 3375413)) (node (lf 18143619768329) (lf 1630279) (lf 1925227) (lf 3539301)) (node (lf 12819095707) (lf 5436465223) (lf 1974385) (lf 12214902838))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 50033349713947) (lf 3211529)) (node (node (lf 5570256915) (lf 138553901154406) (lf 5570256915) (lf 5570256915)) (lf 4094124077) (lf 1153043565163184288) (lf 3522875)) (node (lf 1269787) (lf 1035945575462789254) (lf 1941613) (lf 3375473)) (node (lf 6644129827) (lf 1712209) (lf 9445818464107210014928) (lf 16107217008))) (node (node (node (lf 237585) (lf 102266795671606) (lf 237585) (lf 237585)) (lf 132503030849709) (lf 68725718605909) (lf 3227925)) (node (lf 46731190542357) (lf 138551150084252) (lf 7315677221) (lf 3457353)) (node (lf 4093878299) (lf 1044949476249731208) (lf 132507057873069) (lf 3473785)) (node (lf 56628540203047) (lf 6107619411) (lf 3080313) (lf 13422878792))) (node (node (node (lf 1679517) (lf 131953878499386) (lf 1679517) (lf 1679517)) (lf 105015777091751) (lf 139103053766813) (lf 3211559)) (node (lf 47832446984211) (lf 97322144410151951708749891) (lf 131407143526599) (lf 3473751)) (node (lf 14832345237) (lf 5436448837) (lf 7449960551) (lf 3473791)) (node (lf 58827831861283) (lf 51132995510293) (lf 140754468831420) (lf 16912539772)))) (node (node (node (node (lf 1204357) (lf 16107315312) (lf 1204357) (lf 1204357)) (lf 15906218155) (lf 118211661586583) (lf 3252619)) (node (node (lf 401425) (lf 128657222615126) (lf 401425) (lf 401425)) (lf 105015911211163) (lf 14967070879) (lf 3506485)) (node (lf 1261025489527668744) (lf 56630687899719) (lf 61030076801067) (lf 3457383)) (node (lf 14966841503) (lf 6375989319) (lf 1657386792662171696) (lf 13422862408))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 16040452267) (lf 12765570287405265141786) (lf 3195149)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 499757) (lf 843875) (lf 3440961)) (node (lf 10404224882845128286226) (lf 1477224663142154308) (lf 7315742797) (lf 3482023)) (node (lf 3020234789) (lf 14027448521) (lf 9445818464106941382832) (lf 16912523388))) (node (node (node (lf 368645) (lf 119858981978166) (lf 368645) (lf 368645)) (lf 12550824083) (lf 68725718556749) (lf 3277079)) (node (lf 117108257235091) (lf 105015844192414) (lf 195720318304292) (lf 3293515)) (node (lf 6241394717) (lf 58829979607107) (lf 139104396091565) (lf 3219847)) (node (lf 127005875364007) (lf 6107586579) (lf 17181909224) (lf 14362402902))) (node (node (node (lf 385041) (lf 117661166649416) (lf 385041) (lf 385041)) (lf 855785096552431766) (lf 16980353229) (lf 3375401)) (node (lf 100615582834835) (lf 5167947843) (lf 1071984270166999206) (lf 3490139)) (node (lf 2214846491) (lf 7315497029) (lf 7449927759) (lf 1105925)) (node (lf 129205167038635) (lf 12544200348022960848916) (lf 25636487262) (lf 12214255633)))) (node (node (node (node (lf 73733) (lf 16912621692) (lf 73733) (lf 73733)) (lf 8707709976289488486564) (lf 118211594469526) (lf 3350935)) (node (node (lf 1450129) (lf 126458467762266) (lf 1450129) (lf 1450129)) (lf 855787295844155546) (lf 1004422578034032798) (lf 3424567)) (node (lf 101715094462601) (lf 98531217785703672605851654) (lf 131407546245323) (lf 3441003)) (node (lf 2214830105) (lf 14966989007) (lf 141303419363561) (lf 14362386518))) (node (node (node (lf 1630343) (lf 14227767336) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 122610245001371) (lf 3326221)) (node (lf 14161240211) (lf 8389107741) (lf 7181492323) (lf 3490115)) (node (lf 102815008776339) (lf 114912455614661) (lf 7584194605) (lf 3473779)) (node (lf 1351812) (lf 16174948557) (lf 1859795) (lf 10201653272))) (node (node (node (lf 9887797121271134814212) (lf 136351656640566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 20669825044) (lf 14832853205) (lf 3195163)) (node (lf 954848892909928580) (lf 21475328048) (lf 1892455) (lf 3391829)) (node (lf 10805813403) (lf 129207314784459) (lf 1135037413930401964) (lf 3441021)) (node (lf 26940786663461) (lf 14698602707) (lf 2072701) (lf 15436144742))) (node (node (node (lf 1302673) (lf 131954818023496) (lf 1302673) (lf 1302673)) (lf 16644513974) (lf 9298154428528259072156) (lf 3506473)) (node (lf 100615985488019) (lf 5704851525) (lf 136905372803303) (lf 3318163)) (node (lf 6375596059) (lf 15906480331) (lf 132507192090831) (lf 1187845)) (node (lf 1417261) (lf 120960574963860) (lf 25636487262) (lf 13422960712)))) (node (node (node (node (lf 1122437) (lf 109961363914776) (lf 1122437) (lf 1122437)) (lf 7449485359) (lf 52233044189211) (lf 3514795)) (node (node (lf 1812111379) (lf 138553095848026) (lf 1812111379) (lf 1812111379)) (lf 499771) (lf 17248805025) (lf 3359035)) (node (lf 720660063086346376) (lf 127008023060679) (lf 1071986469458690218) (lf 3342701)) (node (lf 725166411895472272) (lf 14966972615) (lf 132507057856721) (lf 15436128358))) (node (node (node (lf 79791760533807327459983364) (lf 15704342568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703017) (lf 990912328639266970) (lf 3260687)) (node (lf 46730922074131) (lf 139100906021021) (lf 7181459491) (lf 3227975)) (node (lf 837756402579759250) (lf 936859236700815496) (lf 8389500973) (lf 3375481)) (node (lf 30239724216359) (lf 5839167571) (lf 2039929) (lf 12214919222))) (node (node (node (lf 1286277) (lf 117660227125306) (lf 1286277) (lf 1286277)) (lf 20804198438) (lf 121510733455565) (lf 3178785)) (node (lf 47830433718291) (lf 175925887369248) (lf 1612345298024710182) (lf 3539285)) (node (lf 10805813397) (lf 1679437) (lf 7584211051) (lf 3359103)) (node (lf 1333091880732491784) (lf 1744981) (lf 208915598639164) (lf 16107233392))) (node (node (node (lf 1433735) (lf 119860995244116) (lf 1433735) (lf 1433735)) (lf 172627352576042) (lf 52232909938719) (lf 3260715)) (node (lf 7895918115861830975622) (lf 112163609419908) (lf 136355549880550) (lf 3391845)) (node (lf 10805829783) (lf 14832738501) (lf 131407411994831) (lf 10201636888)) (node (lf 3288703013) (lf 1761367) (lf 17249050865) (lf 14362484822))))) (node (node (node (node (node (lf 286739) (lf 15704342545) (lf 286739) (lf 286739)) (lf 7315365933) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 927837191354318982) (lf 138552693194836) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916399648939) (lf 12913148743045081579550) (lf 3391797)) (node (lf 18143619751945) (lf 47833655337027) (lf 61030211084331) (lf 3359079)) (node (lf 14966579355) (lf 6376005711) (lf 62129856946225) (lf 12482723845))) (node (node (node (lf 73735) (lf 128653061865496) (lf 73735) (lf 73735)) (lf 16040468655) (lf 12765570287955625001034) (lf 3227913)) (node (node (lf 10109185061857406386195) (lf 131957099724906) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 4094124061) (lf 140752388227232) (lf 3350935)) (node (lf 50031738724379) (lf 1035945575865442438) (lf 7584194667) (lf 3408241)) (node (lf 1351717) (lf 62127843418185) (lf 9445818464107210014896) (lf 16643981317))) (node (node (node (lf 368657) (lf 109963377180726) (lf 368657) (lf 368657)) (lf 97318457409680) (lf 51133398294557) (lf 3162391)) (node (lf 5704458261) (lf 105015911309487) (lf 6644342821) (lf 3490121)) (node (lf 6241361947) (lf 1663051) (lf 139104127639757) (lf 3506553)) (node (lf 88858040197222780681601030) (lf 5839151171) (lf 3080313) (lf 14227767303))) (node (node (node (lf 1679533) (lf 136351925076026) (lf 1679533) (lf 1679533)) (lf 855785096552530086) (lf 14832804045) (lf 3227943)) (node (lf 47832447049751) (lf 1613893) (lf 131407143526567) (lf 3490135)) (node (lf 14832607389) (lf 6241787981) (lf 61030076833871) (lf 3506559)) (node (lf 10994520702001000833058) (lf 1531274456545771588) (lf 140754468700348) (lf 10201735192)))) (node (node (node (node (lf 1204359) (lf 16643981329) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 122609976533143) (lf 3260675)) (node (node (lf 663569) (lf 131955757547606) (lf 663569) (lf 663569)) (lf 102816351084699) (lf 14967038159) (lf 3522869)) (node (lf 88520954929301) (lf 56630687883331) (lf 61030076604459) (lf 3539303)) (node (lf 8191210140627843104918) (lf 7449731143) (lf 13577312605488510795824) (lf 14227767301))) (node (node (node (lf 1122439) (lf 12214255656) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 122610379350219) (lf 3244301)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 499741) (lf 876643) (lf 3473729)) (node (lf 10404368998033204142098) (lf 1477220814650114056) (lf 7315742765) (lf 3359091)) (node (lf 3020234789) (lf 132505178595529) (lf 9445818463007429755056) (lf 139271))) (node (node (node (lf 630789) (lf 126456051843126) (lf 630789) (lf 630789)) (lf 169328817504276) (lf 68725718556701) (lf 3408153)) (node (lf 117108525670547) (lf 105015844126878) (lf 195719646969892) (lf 3178833)) (node (lf 4093878293) (lf 12175256455500821782594) (lf 1135039063399416012) (lf 3375485)) (node (lf 100067236438150) (lf 14430150867) (lf 17181909176) (lf 14630469639))) (node (node (node (lf 647185) (lf 119860189937736) (lf 647185) (lf 647185)) (lf 855784546461073558) (lf 16980353181) (lf 3408169)) (node (lf 118207768879251) (lf 5704818755) (lf 1044962122311188646) (lf 3277149)) (node (lf 2214846487) (lf 7315628109) (lf 7449927727) (lf 1089543)) (node (lf 129205167055019) (lf 1531274456545656852) (lf 3129454) (lf 12215001142)))) (node (node (node (node (lf 172037) (lf 10200875032) (lf 172037) (lf 172037)) (lf 1433647) (lf 122060220711062) (lf 3416479)) (node (node (lf 1712273) (lf 128657491050586) (lf 1712273) (lf 1712273)) (lf 846779546229620890) (lf 17248805085) (lf 3473719)) (node (lf 101715631349909) (lf 98531217821735768159698950) (lf 130307900137643) (lf 3457387)) (node (lf 10625473221738958618640) (lf 13893198023) (lf 132507192074449) (lf 14630469637))) (node (node (node (lf 1122313) (lf 14362001448) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 999920078253867210) (lf 3162383)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 6913024067) (lf 3342661)) (node (lf 120407194820755) (lf 128106595147973) (lf 68727060930637) (lf 3506547)) (node (lf 1368103) (lf 16174948553) (lf 1859763) (lf 327687))) (node (node (node (lf 1286289) (lf 138550679928886) (lf 1286289) (lf 1286289)) (lf 169328817504276) (lf 14832853197) (lf 3244315)) (node (lf 954848893111279748) (lf 21475328032) (lf 61029808365607) (lf 3424597)) (node (lf 10537361557) (lf 129207314800843) (lf 1135039063399170220) (lf 3473789)) (node (lf 1333091880732508196) (lf 14430134419) (lf 68726792364093) (lf 15704342535))) (node (node (node (lf 1433745) (lf 136352864600136) (lf 1433745) (lf 1433745)) (lf 16644513944) (lf 1826911) (lf 3522857)) (node (lf 118209782145171) (lf 5704884293) (lf 132506789404873) (lf 3342687)) (node (lf 6375596055) (lf 14027432133) (lf 132507192090799) (lf 1089553)) (node (lf 3020251173) (lf 117112082825364) (lf 25636487262) (lf 14227767313)))) (node (node (node (node (lf 1220741) (lf 116558433779736) (lf 1220741) (lf 1220741)) (lf 3154468903) (lf 51133398278171) (lf 3547567)) (node (node (lf 5570207763) (lf 128658296356966) (lf 5570207763) (lf 5570207763)) (lf 4094124077) (lf 140752388325584) (lf 3391803)) (node (lf 828746454143238280) (lf 127008023109831) (lf 1071986469458493610) (lf 3285391)) (node (lf 2617548835) (lf 16040714439) (lf 141303419314385) (lf 15704342533))) (node (node (node (lf 79791760605864921497911300) (lf 16107044904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7583703085) (lf 999919527894007962) (lf 3293455)) (node (lf 46731190509587) (lf 103916332482716) (lf 15772475619) (lf 3375433)) (node (lf 981871590655615122) (lf 8560226109437932765320) (lf 110016824881924623630434348) (lf 3408249)) (node (lf 56628003282983) (lf 6107603027) (lf 3080313) (lf 12482723847))) (node (node (node (lf 1417349) (lf 119859250413626) (lf 1417349) (lf 1417349)) (lf 20804198422) (lf 139103053766869) (lf 3211553)) (node (lf 30238650343447) (lf 4765294659) (lf 1612349146650951718) (lf 3359063)) (node (lf 12684894365) (lf 5167996997) (lf 7584211047) (lf 3383707)) (node (lf 1400875) (lf 51132995625029) (lf 1711436585126035516) (lf 16643981319))) (node (node (node (lf 1695879) (lf 126458065109076) (lf 1695879) (lf 1695879)) (lf 172627352576026) (lf 6376087631) (lf 3309867)) (node (lf 7896026205551422750854) (lf 116561655931012) (lf 131957033582792) (lf 3424613)) (node (lf 12819112095) (lf 15906480325) (lf 131407411994799) (lf 327685)) (node (lf 4094042157) (lf 52232641470535) (lf 17249018097) (lf 14630469649))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42459c0f30829 0x1d7c39e48b587ae 0x22de2d985c10e5e 0x176445cc6190ea9) (w 0x22f631c80729177 0x1cc303874d0c71 0x70c0e288bf8016 0x230618e8410838b)) (q (w 0x14c4461c2b10bb5 0x15242a38068918b 0x231e39e85be8a8f 0x232e36f88c98c42) (w 0x1cf4466c75f0d21 0x23462e2825d119f 0x154301874b0c55 0x2a46ac00b11a7))) (q (q (w 0x181406086038c06 0x154304862c91af 0x1a246cc6390c5b 0x1474291821306ea) (w 0x2376126801091b7 0x1a246fc2bd0a8d 0x6cc46948e188c6 0x188436948d38016)) (q (w 0x239625f85ba91c7 0x239e30b868704a5 0x10141f488e30dbd 0x70412e48e3818e) (w 0x23ae071825e91d3 0x10e2476c61b0e01 0x2e412a48ef8276 0x23ce396870c91e3)))) (q (q (q (w 0x1d4c39f48f58d2e 0x10e247cc6fd11ef 0x178a144c5b90512 0xdd421e48fb86ea) (w 0x23fe119808691fb 0x1442388c75f0e21 0x23fa480c4af0a56 0x40c12f48ff873e)) (q (w 0x1aa434a825305ae 0x1d8c31086190d0a 0xf3c20949038eba 0x181c258800a920b) (w 0xdcc47d49078c12 0x242625684cc91f7 0x1c1a485c2f5099d 0x1374342890d8ebe))) (q (q (w 0x24460e08255121f 0x19f2489c2a904a1 0x79c48ac6590e3e 0x12c0018001025a) (w 0x159c26c4917809a 0x3ac0e58311096a 0x159e00180010ed6 0x13e427785b50829)) (q (w 0xe141994919863a 0x24643c5891b865e 0x1e4c3cd85c50f4e 0x1cfc2b380e30382) (w 0x188430b87070d82 0x5412786850d0e 0x36400d8019002e 0x13dc2784567836e))))) (q (q (q (q (w 0x9042f787a30ab2 0x172439e86210eba 0x247618e89190f4e 0x13d448fc5ff0b99) (w 0x248e12087a31243 0x1d1430d86c51235 0x1e2c49187a70b92 0x7043c9879b123a)) (q (w 0x36400d801501c6 0x17243d3491d836e 0x1cc2b381e8924b 0x18e432486650cfa) (w 0x195432c86090c22 0x1343b980030ed6 0xefc3c74567843e 0x6c00a891a8cfb))) (q (q (w 0x248e491879a9237 0x171447bc8f70d0d 0x24a61e78414924f 0x1e3c495c3bf07d5) (w 0xcbc3c5831d1252 0x185c30d86d50d8a 0x172418b873f0e8a 0x1cc31d860d0d7a)) (q (w 0x1e6c49187a7123a 0x1dac07181c10f26 0x6c00b8015000a 0x159c09780d90ee6) (w 0x410f891704f6 0x17ba48ec04b02e6 0x24be310892d8eba 0x24ce2e489318e7a)))) (q (q (q (w 0x24d600d8019099d 0x24d249bc91b0f15 0x93c345861b0e02 0x19a40f481cb096a) (w 0x193430486110cf2 0x1dac1fe80eb0c92 0x6400b80030002 0x17c2308c21f009a)) (q (w 0x1cf4334c6210eba 0x16ca49cc5c9126b 0x100c18284ef0956 0x1cbc360893709f2) (w 0x1a1c31086170dbe 0x24e43d3824f0d0a 0x183431d807308f2 0x1dac3cd81cb0cce))) (q (q (w 0x1dcc00c80170006 0x24de1e2821f036e 0x6400b8685049d 0x11e418884029277) (w 0x12d42d94479878a 0x18e4304867903d2 0x1b7c397847900e6 0xf1449b893b0c42)) (q (w 0x4bc48e86110f26 0xc000876b0ace 0x9ec026804b0ee6 0x1360b9821f122e) (w 0x1af223cc9191249 0xc5c31d85678e76 0x1e2c48d832f00e6 0x18743a286c708f2)))))) (q (q (q (q (q (w 0x77433986750c36 0x6400a80050ed6 0x1e4c3cd87730036 0x185c343824e8c23) (w 0x5c00a81dd0cde 0x1d0c3b1424f8032 0x93a492c6e3123b 0x5cc10f891704f6)) (q (w 0x16c4267404d809a 0x1b5437e824f87d6 0x1cfc49486170f1e 0x6400b8479063a) (w 0x1d142e4427b8036 0x246c36284798c36 0x24a630e86c6922f 0xc5c3a38937865e))) (q (q (w 0x18ec30686bd0b92 0x54002876b00e6 0x1e2c48b87730036 0x7043cd879304f6) (w 0x3640b981b7037a 0x1a74169827c800b 0x183637e84ce84f7 0x184400289230f4d)) (q (w 0x5cc06c81c1037a 0x11e43394005836e 0x24ec310827a88f3 0x5c12a427b85a6) (w 0x9ec0ee46118032 0x184434386170cde 0x19243048655025a 0x43b5800501d6)))) (q (q (q (w 0x5cc0258019002a 0xb1c0434005809a 0x9bc3ba876d0592 0x9ec3c340eb8492) (w 0x1a72075c38301d6 0x1a7613e83838c42 0x182432a827b0259 0x1dac07580730c72)) (q (w 0x86c02587730002 0x1842000c1b70f06 0x19bc025c6170d0e 0x14071800103ba) (w 0x5cc06c8019002a 0x1cec3334001809a 0x1cc0e5863b000b 0x1363b980030ed6))) (q (q (w 0x1bf4075c4ad099d 0x171213dc73f0c2e 0x199e267860991f2 0x1cf435ec75f0eb9) (w 0x1dd62af89328ed7 0x133c48bc8ed0d15 0x1b52491c4ad04aa 0x1be4346493b8ea6)) (q (w 0x1b6249fc6db127b 0xfac4a0c7010e5a 0x25162fd85ce9287 0x1b6a306c6170c19) (w 0x43bf49478c3a 0x1d4c34382548003 0x252e2e2873f1293 0x170a4a6c76b0b85))))) (q (q (q (q (w 0x1b544a7c6170e7e 0x1a3e30f868e92a3 0x252e00c80171295 0x254e31c856f00e5) (w 0x9424aac4550871 0xf444aa4957924e 0x25662ac84ec92ab 0x104c4adc4770be1)) (q (w 0x11e623c81d892bb 0x1c224afc4770825 0x233434249618c2e 0x1836306866e92c7) (w 0x24aa4b2c4910825 0x762495c01b002e 0x95434386170cde 0x1dfc00c8017002a))) (q (q (w 0x1d4c3a840018002 0x17744b4c73f12cf 0x1d742f6496b8b92 0x1cba4b6c6850c42) (w 0x25be2d986850ebe 0x17724b8c61b0ce5 0xef41f549738546 0x25de1d885aa92eb)) (q (w 0x17bc16a85870bb5 0x18643ae86ab0eaa 0x25d24bcc6210c2e 0x1a224bdc01b002e) (w 0x964342868712f2 0x25e600c80170562 0x1d7431087250b19 0x25e64bc87a292fb)))) (q (q (q (w 0x17b24bfc5610bd9 0x1a124c0c403071e 0x13d43d149838cd2 0x7040ee879b0482) (w 0x193a4c2c019002a 0x1d3432a404b8096 0x1cc09786390cab 0x261e14d85e68c73)) (q (w 0x26262f883910bdd 0x5c00a804b0219 0x1d042e040018002 0x18643a0404b8c32) (w 0x262e17d83f08e83 0x9724c6c31d082d 0x263e3b186190d2a 0x17ba4c8c4fb0b99))) (q (q (w 0x24742f749938abe 0x24de49b8766932b 0x194a4cbc5f10f16 0x153403446538df2) (w 0x1bf63a986fc9333 0x1224209499b8d82 0x24ac1dd8797133b 0x25342f6499f87d6)) (q (w 0x1a1a4d1c4771343 0xe242f649a58ea6 0x26a627a85cc934f 0x13aa4d5c22f010d) (w 0x1bf433749ad863a 0x12b430681dc935f 0x1dfc3d1879b0482 0x542e684fb09f2))))))) (q (q (q (q (q (q (w 0x136a306c01b0032 0x13724d8c4ad0abe 0x12b426c49b3895a 0x1b5a4dbc55f136b) (w 0x22e434449b99172 0x26662a589989377 0x26f600d801901d5 0x17724dfc4290f2d)) (q (w 0x1af437d49c19376 0x19c63a186709387 0x19da4e2c56d0bd9 0x14c426846778c3e) (w 0x17fc3d587a3095a 0x1d7431086fb0bf6 0x6418e879b0be2 0x17c2268c4770036))) (q (q (w 0x1e2c00d8015126e 0x105423b830509a2 0x1e4c06c83cf120a 0x6c00b899e89a3) (w 0x11dc45a8412926f 0x1d743b680130be2 0x1e3c49b86d30c42 0x13463c980d909a2)) (q (w 0x265a45ac5310bb1 0xc1400d80150c1a 0xf3c482841508ee 0xeec22089be932f) (w 0x105425484770912 0x64418283a5082e 0x1b04086832f0666 0x188430b86e90c9e)))) (q (q (q (w 0x5c00a86d30daa 0x18343c589370036 0xa4a49bc9970f1e 0x134449b49978536) (w 0x606c80010f26 0x2672268c9bd0f35 0x16dc28e493787aa 0x17fc4bc87aa933b)) (q (w 0xc3402649798bf6 0xcbc0ec81dd0472 0x18343c5877f1236 0x1b14339801b0032) (w 0x5c08686510c36 0x1c044de404d802a 0x1a2c27a861b0f36 0xb4c12082590f46))) (q (q (w 0x1e3a169c019002e 0x12a4220846907de 0xccc15883a50f56 0x1a1c36a86c704b2) (w 0x19bc33a86170c3a 0x1e2c3bf82d303ba 0x5c00a85cd0c1a 0x1340c8801b0032)) (q (w 0x407180e112f2 0x136154827e8003 0xb4e03986150c81 0xe1c4d3460d8dee) (w 0x44a587a68c2b 0x190629885da8003 0xc3426c46518546 0x1d9233ac4b50ce7))))) (q (q (q (q (w 0x1b1e38085ef0c36 0x1bea37bc4f509a1 0x9040ee491b921a 0x26164c281d8933f) (w 0x1b8a4d3c75f0dbd 0x249420146e38e86 0x271e12082d4937f 0x19ba4e4c75f0df5)) (q (w 0x25e43d349cb8ea6 0x6400a898492f3 0x1a1c30b866f0b9a 0x9c43c1877f04aa) (w 0x43bd8019002e 0x25e63d389790b9e 0x13aa4c2c6bd0e9d 0x1c0426749cd897e))) (q (q (w 0x19ca4e7c6d90c36 0x6dc27649d18abe 0x14ac3cf49d38956 0x275e0db84f293ab) (w 0x1b124ecc5591341 0x25441f546c58e5a 0x1e3c4a8897a93b7 0x16bc11385a493bb)) (q (w 0x16be2ac85ec844f 0x242a343c9cb0d0d 0x119447049cb8b62 0x277e01c810c91c3) (w 0x26624f0c37d0601 0x278e2f385e508e6 0xb024f2c3d10871 0xc02160c2c300c6)))) (q (q (q (w 0x245c26642c386e2 0xd341a488d493cf 0x10a421381270256 0x1c824f4c1e103ca) (w 0x1cc2b8863f0dea 0x132c4a083e693d7 0x253c3a849ed85ea 0x27be45d86fe929f)) (q (w 0x17724f8c0c704a5 0x251c1f449f38562 0x1d1a3acc75913eb 0x14ac2ec49f593ea) (w 0x27e6186840293ef 0x230a301c6050c05 0x1cfc302c6170ea2 0xbd426549fb8b8a))) (q (q (w 0xef406383e893fb 0x18ae315805493ff 0xb5a500c29d04a1 0x23243834a03853a) (w 0x25d606389749193 0x136a061c0c304a5 0x15942f74a058aca 0x1cf4310875d140f)) (q (w 0x39c12f4a098b7e 0x28360fe82d49417 0x236403942038406 0x181e3a6860691b3) (w 0x132a507c2af05ad 0x1a52508c4af0a4e 0x285612e8a13932a 0x132a50bc52b0bb5)))))) (q (q (q (q (q (w 0x12bc2968a1985ee 0x233e467825e9437 0x28761e083c311a9 0x178a50fc1c109b9) (w 0xf1c3014a218bfa 0x289617984ca9447 0x136245cc8b90dfd 0x1bec2664a278aca)) (q (w 0x187e30f86b09453 0x1ac64fe82f51285 0x12bc515c6090999 0x28be2fe85aa945b) (w 0x1332518c35b087d 0x11642f34a33895e 0x28de1de88b6946b 0x242a51cc3bd07d1))) (q (q (w 0x15742f64a3b8c12 0x28fe4d38684947b 0x942520c3bd07cd 0xbd41f34a438536) (w 0x1632523c441148b 0x15042d54a498482 0x28fe51f82529497 0x1012465c8cb0809)) (q (w 0x269c39e4a4d81c6 0x294617a87f4949f 0x1012529c3bd1195 0x97c34c861d0dce) (w 0x1fe43fe83bd0fde 0x3540914a5581b2 0x1de452a80ed04e2 0x356049809100ae)))) (q (q (q (w 0xef406a88e30fcd 0x110423b80d90ffa 0x232c40840d58ff2 0x1ff41de847701aa) (w 0x95206ac0d90ff2 0xc1419e48cb8362 0x9040ed48e385ce 0xb9c0d880ea94ab)) (q (w 0x24418687f5067a 0x267a52bc305012e 0x1fd440680390362 0x295c40284f909ea) (w 0x29660d8825894af 0x1fac2e68a570805 0x186c36f866f0e02 0x1b5436c86210c2e))) (q (q (w 0xef40638a390da6 0x187436d8a388c37 0x1ff40d882550d1a 0x47405c87eb0ff2) (w 0x24424b861b0fce 0x1fe423b84410126 0x294206ac0d50ffa 0xf9c18282e7067a)) (q (w 0x185c36f86d50806 0x170c39e873f0c42 0x25c04880d51022 0x1ff41de84770882) (w 0x1d4c39840d58ff2 0x1cbc2d9461b8dc2 0x1be434c461d8c42 0xa7413f46d58dce))))) (q (q (q (q (w 0x1b7e25f851a8db3 0x1574370c8051012 0x11dc49c47018abe 0x27d64fa85c48e5f) (w 0x17c43b3894707cd 0x245c485476785ea 0x1fd2528c1b104a2 0xefc2e684f90ece)) (q (w 0x295e3a1870a8ecf 0x1d0c34a4a5b8ec6 0x17c252ec7630d2b 0x238c26c498f931e) (w 0x1864369870b07da 0x17b43ae87630c42 0x24413887e7018e 0x1cc2471c55f012e))) (q (q (w 0x16cc26d896192c2 0x13fc47187ef0382 0x201425685850abe 0x297e30e86fa91c7) (w 0x13ec3fa8a619216 0x12b40d888e3101a 0x17343b387eb100a 0xefc39788110b9e)) (q (w 0x110424b84891002 0x35606a87f908ee 0xd0a3b3c0c704a9 0x244471c31d09f2) (w 0x1d8c2f64a63812e 0x1a42532c70b0c32 0x6c448446919392 0x299e26085ba9393)))) (q (q (q (w 0x29a605c82e707ed 0x29ae14d85250bc9 0x352536c1b104a1 0x19a43a740d588d2) (w 0x29c615885dd14df 0x205423b8a738882 0x14c440640d581aa 0x18843a788b494eb)) (q (w 0x1d7c3924a778eba 0x1a3c1284a798eba 0x176253dc1b10eb6 0x188638386210e9e) (w 0x185e30b875113e5 0x29b22efc5310bbd 0x94230cc6190d12 0x253c4f947079382))) (q (q (w 0x28c609d8a3094fb 0x97a53fc3cf1181 0x1c3426c4a5d94ba 0x1c3620186e50e5a) (w 0x1d8c2f84a81861a 0x18ee31d80729507 0x97a542c47b1271 0x1b560718a4d0daa)) (q (w 0xc34543c9bf0bd9 0x149c5194a898abe 0x2a3618689b49517 0x94a4a8c95107cd) (w 0x104236dc6db127a 0x23740f8493d879e 0x2a3e2fd84a691bb 0x17ba395c72d0e55)))))))) (q (q (q (q (q (q (q (w 0x110453e4a918ab2 0x2a40084a7d902a 0x201453182fd07ee 0x1d543a1870b136e) (w 0x104429883050bb2 0x20442ff8905101a 0x1de43d9844114fa 0x24c02d84a7102a)) (q (w 0x2a4e1e780d5012e 0xd1c2ac855f0dc1 0x1d7421385ed147a 0x17643a7875f0dd2) (w 0x20342ab853108f6 0x205402c805b0bfe 0x2a1440846e1878a 0x110454987fd0dc2))) (q (q (w 0x25c04984a71002 0x15cc40446e181aa 0x254292852b0b52 0x1564380475d812e) (w 0x17b448e87328e03 0x1cac357491d8b66 0x1b8623486e09527 0x1e402d83590e01)) (q (w 0x178440688111266 0x11d425385fd151e 0x24c02b805b0dc2 0x116402bc0d5012e) (w 0x178617a832c88eb 0x4f2370c2f507dd 0x12fc40447018166 0x2a562af855d100a)))) (q (q (q (w 0x162a54bc5190531 0x237428e4a998a62 0x1acc34d48dd8b76 0x1d5434a825e8d37) (w 0x2a7622a80569537 0x1b0a53ec47514f9 0x18844db46c38e86 0x2a6c4f946218a62)) (q (w 0x20242ab88dc953f 0x16c2ac855d152a 0x1dc02c87790f66 0x17ba02cc80d07aa) (w 0x17fc406805914ee 0x25c0498441094e 0x29f44088057102a 0xb6a02cc0d50ffa))) (q (q (w 0x146421f48dd8482 0x15c22c805894ef 0x29f63a186fe80b3 0x24b63af855d1259) (w 0x14a422085d90e9e 0x202423a8815101a 0x2a8622a87f8952b 0x2a52551c2490b75)) (q (w 0x2a8254ac5cd0bfe 0x1d0c37f84cb05ea 0x15c22085d90eaa 0x2a8629384af102a) (w 0x117c3fc83bd13d9 0x1fd425785271542 0x2a5427a84f9101a 0x16402b84411012))))) (q (q (q (q (w 0xf9c45d86d69013 0x1fe41de88bb85ea 0x11d440a853108aa 0x13d427c880d0fea) (w 0x27b602b80590882 0x2a5625f832109d5 0x22ea36bc7430dad 0x15cc40688bb8a62)) (q (w 0x1e42208329152a 0xef44f683fd0f66 0x116440a84550ff2 0x202602c880900ae) (w 0x20243fa83010689 0x2443bc805b08aa 0x16e4f68057012e 0x164220830d0c41))) (q (q (w 0x202602d8805101a 0x1d0c17386ff0995 0x17641828755067a 0x1fd425685310c42) (w 0x11042ff880d1012 0x16c40280970122 0x35404b8093094e 0x9042c9405b902a)) (q (w 0x16e23a805a8c43 0x1d7237fc9cf07cd 0x1764298880d09ee 0xbd43a987f50ea2) (w 0xef42df89510e7e 0x15c22084550ff2 0x205402d881100b2 0xfe202dc80508ea)))) (q (q (q (w 0x100a3aec01f0046 0x266230dc5b30c36 0x132a404c01f02c6 0x94248dc4d91236) (w 0x1d2c31b49cf922e 0x16cc4b084d88c6f 0x26bc0ec4961861a 0x12b4257889e935f)) (q (w 0x2a560c4841893db 0x2a860d889cf1391 0x1bfa552c3cf07e9 0xefc52246ff85ea) (w 0x7c01183f6948b 0x1bfe1df86fe954f 0xcba4d5c0331355 0x1cc42d9499b9336))) (q (q (w 0x2aa615188628e63 0x2aae0328067057d 0x1a2556c3850805 0x1a2557c46d08de) (w 0x16a2558c47308e2 0x2ace1908393073e 0x137c385c9950e15 0x265624285f089bf)) (q (w 0xb2e16680810595 0x84c0ac88fb00d1 0x117c2f389e5086e 0x18c2a942cd87a2) (w 0x1d2c35c4ab580ca 0x2d605a8a668d73 0x153e2a780670aa1 0xa64148815911b5)))))) (q (q (q (q (q (w 0x176c4b387268aa3 0x12b426d48db8b1a 0x2ade1e2887c94cf 0xa6255cc5650bd9) (w 0x1d442ed4abb8452 0x2afe14d8abd8ea6 0x22024c2c9850bb5 0x2e41294ac18a4e)) (q (w 0x86e10d825c9587 0x2a4cec99d0521 0x14a42ed46078c0e 0x1d4c3a88640958b) (w 0x1d4602587288c83 0x2b1e23d83c50805 0x18ce02a86f50c65 0x13ca564c15104a5))) (q (q (w 0x88c12e4acb897e 0x2b3e10681f2959b 0x1a231bc63700e5 0x1cfa568c5430a8a) (w 0x1d4c3894abd957a 0x1a263a186888e27 0x2af42e14ad384a2 0x1c5e3968716957b)) (q (w 0xd5c25f857d0a35 0x2b5653c85ee8e5b 0xb0a56bc31f09e5 0xdc41ad42c38046) (w 0x8601081b495b3 0xbf20dac0230605 0x8c18042fd8046 0x74601981d08603)))) (q (q (q (w 0x35a0e9c03303a5 0xc407f40d7803e 0x73e01981ce81ff 0x3ea07ec03101f9) (w 0xd447f40fb8062 0x10601780408607 0x91a0cec0930339 0x7c0694095812a)) (q (w 0x91e04b83b881a7 0xbfa021c02f0085 0xd419142ff8046 0xc9601a83248647) (w 0xc9a190c0350641 0x8c4f04327806a 0xfe00a803e8773 0xea1d5c08f0755))) (q (q (w 0x5401e403b802a 0xea604783a8807b 0xc5217cc01b05f1 0xb418b4315805a) (w 0xc4e0168312862f 0x71a0e5c02b0395 0xac0e441c78056 0x32e00b80ca8393)) (q (w 0x90a0cbc08b032d 0xa40744243811a 0x19d62ad867481d3 0x2d247fc3d91461) (w 0xd455940b58166 0x71601581c493c3 0x2a48dc4ad1235 0x183c005460b8c16))))) (q (q (q (q (w 0x2e309800a8c1f 0x152309c63100a9 0x18d402a462f8c5e 0x18c631e807280ab) (w 0x29a039c63f00e5 0x196c0bc40a78c86 0xb9635a82e482f3 0x16ca31ac7350b65)) (q (w 0x1cdc2d9463d8e66 0x16ce39c85b28c7f 0x1bb2321c6f90dcd 0x1be4053465b8df2) (w 0xb9637c82e4814f 0x1ba2352c6b30d49 0x1d4c34f46b38ebe 0x1ad63a986ea8d3f))) (q (q (w 0x18f2373c7530e61 0x1d2c323463d8e86 0x198e3a586628c8f 0x1b2a33cc74d0cf1) (w 0x1cec31346cb8e9a 0x191639d86448c4f 0x182a325c73b0c95 0x1c7c307460b8e76)) (q (w 0x184e38f86128c1f 0x18a2318c71f0c61 0x1bd436646298dea 0x2e37a800a8d9b) (w 0x152039c6f500e5 0xc400840558d4e 0x1fe03f80108063 0x42353c76d0021)))) (q (q (q (w 0xbc0084025804a 0xce0198010805f 0x4201ac0350021 0x1f4008407b80f6) (w 0x1ba63d8801080fb 0x42375c7b30021 0x1f0400846ed8fa2 0x1be63dc80108deb)) (q (w 0x4238fc7d50021 0x1f1400847318f6a 0x1cd63ec80108e67 0x4239bc7e10021) (w 0x1ef400847398fca 0x1d0e3e480108e77 0x423a5c7cd0021 0x3c04340118fba))) (q (q (w 0x21e3b88086801f 0xea01fc027007d 0x9c01e403b804e 0xfe044803e807b) (w 0xf201dc0890075 0x74020403d8112 0x10e00e80428083 0x92353c0130d4d)) (q (w 0x7401740258ede 0x1ba63bb86e8805f 0x21a375c7790dd5 0x1e6437640878ef2) (w 0x1bd63c486f48ddb 0x1c7a37cc7810df1 0x1df4398471f8f3a 0x1cce3c687328e63))))))) (q (q (q (q (q (q (w 0x1cda39ac7a10e69 0x1eb439c47378f52 0x1cee3c2873a8e73 0x1d2a3a1c7910e85) (w 0x1e94008474b8f2a 0x1d360d789088023 0x1d4e28d820d0a45 0xfc23afc4f90ba1)) (q (w 0xf441aa842f05fa 0x1db60d88912885f 0x1dc601a803309e5 0x176a3ccc0650279) (w 0x14c43b687ad9376 0x3dc13447b18552 0xfdc0b283f08f67 0x208c071884c8f6b))) (q (q (w 0x10e04880428f73 0x3f23dec18b01fd 0x166c28d47c18316 0x14ac45347c58b2a) (w 0x12bc26547c98a62 0x132a3e8c7350f9b 0x1f664f687d58a56 0x14423eec1870279)) (q (w 0x12d4502455b8ab6 0x1f961ce83268fc3 0x281601a80310829 0x146a518c4f709d5) (w 0xe40ee4ab395a2 0x2b760c3813e95b7 0x29b256fc1eb0a3d 0x260e4c18ae1853a)))) (q (q (q (w 0x2b8e37384ad1115 0x21fa572c4ad0dcd 0xbdc1f34ae7895a 0x2bae3478ae095d3) (w 0x1b9c3b04aed8b66 0x18ea578c5f115df 0x14bc3a6464b8c96 0x2bd6177831495e7)) (q (w 0x1bb257bc68515c1 0x173a400c801001e 0x13e42e64af984e2 0x1916322862e95f7) (w 0x2b8257ec12b11a9 0x187c3b44aff924e 0x2c0e12085909603 0xf341e58129117d))) (q (q (w 0x2c1e0e087e0960b 0xa94584c1ad04a1 0x2c2e0798268854b 0x2c3642089c71159) (w 0x16aa587c5651341 0xa741294b11874a 0x6fc0dd88be9627 0x2c5e1e586e6962b)) (q (w 0x3cc2094b198976 0x95258ec3cf1637 0x1bf44d284cf14d2 0x200c3e988d894d3) (w 0x14fc02a871c963f 0x2c8e1e6860a9643 0x2c961e083c30c05 0x133a593c96315c1))))) (q (q (q (q (w 0x1da21f1c5b107c6 0x15742f74b298d4a 0x2cb62b984ea9657 0xfd2597c44315d1) (w 0x1f72598c3d108be 0x1a447d843d0156 0x1d741668b3102c6 0x179c2f1821307a2)) (q (w 0xe6456c42cd88be 0x2cd62a385e49667 0x134a31cc2210c71 0x1cfc37e8b378362) (w 0x255e0d889569673 0xca59dc03903b5 0x3241294b3d801e 0x18f25a0c2a7167f))) (q (q (w 0xef42024b43877a 0xf0425d863c968b 0x2d1e257888c8977 0x2456097891503d1) (w 0x18725a4c2f509a5 0x12ec0f44b4b8776 0x2b3432580e8969b 0xbac1f3464b84be)) (q (w 0x88c0eb42eb8782 0x272c1f34b4f843a 0x12bc45449cb85ea 0x22404681dc96a3) (w 0x2d5617a83ea96a7 0x10525abc31f1679 0x18745144b59863a 0x6ec01e81d89453)))) (q (q (q (w 0x18ac31786030c4e 0x257a5adc0c90182 0x1d8412f85f101b2 0xf0c303495f8d26) (w 0x12cc4834b5d8782 0x18ac1758606920f 0x2d7e256890a85d7 0xcba5b0c4f71359)) (q (w 0x36452e4b6385ea 0x2d9e17b88d896cb 0xbae31b82eb1179 0x1d545b4c6890ed9) (w 0x120c4df89c496d7 0x2606241898096db 0x174a5b7c4ad14a1 0x23cc31a4b7189f2))) (q (q (w 0xfa25bac9b116e7 0x2c6a5bbc3c30182 0x32412b4b7987aa 0x2df628681e896f7) (w 0xa940fd869d0d09 0x2dfe06082568d3b 0x13b25c0c97103ad 0x40854b83897e)) (q (w 0x7a2000c017002a 0x15944514b858a16 0x26c1e48404970f 0x32e32280ca9713) (w 0x114622886130ddd 0x184e12986890d41 0x11440a3815104fe 0x25cc2ed836f0d3a)))))) (q (q (q (q (q (w 0x195409746458552 0x5cc050812e8ddf 0x21fc2af88829717 0x23460e088d0971b) (w 0x1d325c7c53d0bb5 0x7ec13e474d8a7a 0x232a5c8c2ab0bb6 0x26944654b938172)) (q (w 0x30a5cac73f1197 0x19e40f440c3854e 0x18b25ccc8bd172f 0xa9c5644b9b86de) (w 0x3040ba86389593 0x18e6129827f04fa 0x34a5cacb950b81 0x7625cec1570156))) (q (q (w 0x9c01581d98362 0x2e860e684f2973f 0x10f25d1c6310cc1 0x61c05b4ba5830e) (w 0x2ea601c832e974f 0xd8621483610859 0x2eae1ec824b0b75 0xd6a5d2cba5086d)) (q (w 0xcdc17e4bad872e 0x2ec604e8282975f 0x271a5d9c4ad0c79 0x13e44d64bb5853a) (w 0x2ee64d386be976f 0x25ca5ddc96712bd 0x19043b049bb9376 0x10f25dec2a90c83)))) (q (q (q (w 0x15745cb4bbf86e2 0x6a40ba8221117a 0x241a5e0c9890bde 0x17c25bfc1b116fe) (w 0x94a320c2a90c82 0x2e43094bc38d12 0x110420e8aa504fe 0x2e160d28b848c27)) (q (w 0xfc25d1cba3032d 0xefc1f34bc5879e 0x2f26186832c978f 0xbf25e5cb9d07f1) (w 0x6ec26d4bcd86e2 0x14e42ed44b98972 0x16c420142ab8556 0xa74586453989b2))) (q (q (w 0x9fc5e0827c961b 0x1a7c35e82a504a2 0x1ab435586a90d12 0x1aac2e08b0c9783) (w 0x2b8434789a50e92 0xbdc2998b36961b 0x235e46b862a979f 0x1b9a5bdc2a716f5)) (q (w 0x11a42f34bd1896a 0x24c04b84a697a7 0x2f5e2348aa497ab 0x24c04b80d50951) (w 0x1e4423483fa81ab 0x2f525ecc01f0046 0xbc419640d581aa 0x2d4e0d88b5297ab))))) (q (q (q (q (w 0x16425edc5630bdd 0x2ed25eec08f011a 0x270c51e4bc19782 0x2f8641e8bdf9422) (w 0x2f8e248848f1679 0x2e625f2c6cf0751 0x9fc0d581b302ea 0x269434f8a0104fa)) (q (w 0x157414e85c10e7e 0x17c45ed85ef1312 0x1edc420883f129a 0xfaa586cb0d0fd2) (w 0x6c45454b99927e 0x183630684869517 0xfd25aac0c716a9 0x2eba5f3c3d108aa))) (q (q (w 0x2fa655283f708ce 0xafa5b1c03916c5 0x179c0af8beb8426 0x2fb622c84a30bc6) (w 0x22f428681a5172d 0x108c110823d0c3a 0x9f413f85ef05aa 0x26941c186bd0d56)) (q (w 0x11fc2408ae10d0a 0x11dc13c8bed1132 0xa7440587db0bf6 0x2a40ae80d28a1b) (w 0x11a45eb89050946 0x43c2514bef8bf6 0x11a45eb890517de 0x1aac5da4bef8bf6)))) (q (q (q (w 0x14345f8cae1134a 0x22bc14e8bc08a1b 0x260c28687e31026 0xef441a450d961a) (w 0x173419c82469783 0x12a4251839506ee 0xe562fd846907f6 0x20bc33181c9131d)) (q (w 0x65c2568af90cba 0xef4063863d102e 0x5b411d8395106a 0x2e40a181a10322) (w 0x94c12882d705aa 0x187c3b186890bf6 0x1a7c13f827d0ed2 0x20fc14e85f10ec2))) (q (q (w 0x2fd6074825e97e7 0x2be432e882f0c8e 0x20d40638817032e 0x2740b6883717ae) (w 0xb5c5f980b90286 0x1a5434485fb04a6 0x9fc3b4861f0ec6 0xa742f887610d3e)) (q (w 0xb5c5ed8ba28c8f 0xb5232ec6ad0ec6 0x187c3188bf38476 0x17bc07487690c9a) (w 0x197434a864b04be 0x30440b8af9105e 0x1fa41298b41018e 0x2e5a32ec29d0f6e))))))))) (q (q (q (q (q (q (q (q (w 0xb5445e855d047e 0x9f45ed85ef034a 0xe0c35e861d0d56 0xefc32e8685134a) (w 0x11ec41b8bef106a 0xa7441c847f0902 0x1edc3f4827917da 0x18fa0d2c4770bf6)) (q (w 0x2e5e1f5865d928e 0x210c41f81a50c8d 0x2f6a0d2cb0d0a1a 0x18b435288bd0ed2) (w 0x1074224844b04fe 0x11fc15489730556 0x2da43b1450d8902 0x14c42c946478be2))) (q (q (w 0x2da6047808d161b 0x191423d8613111d 0x202c3d182a912e6 0x22f2309cb6b1106) (w 0x2624322c1750442 0x1af413e827f0bde 0x18b43b686850706 0x176c226844f0d3a)) (q (w 0x2d3234ec2a912e6 0x18ec039860b0cfe 0x6a406081750442 0x9f413f85ef1312) (w 0x1af44898253054a 0x1d543a786890706 0x1f6c30982a90d3a 0x6a6323880b0f46)))) (q (q (q (w 0x14dc309c14708a1 0x176c155850d04fe 0xaa44b3869f12e6 0x14365bf88bc8557) (w 0x6a2323c92f0e9d 0x2a1a0d4c1a50f62 0x7a234ec5610616 0x244c0fbc1a103ee)) (q (w 0x9fc0ba80730cfe 0x1d3c344838304fa 0x26242ae86510eaa 0xaac3b08bdb0bde) (w 0x1dfc3f482a90c82 0x23dc12942ab8f6e 0x23de06386418b86 0x4bc1df89070c79))) (q (q (w 0x7dc12b8b7b0182 0x1cc45e86590cfe 0x9f413f81750c62 0x1d543a786890706) (w 0x17bc4c4855d0ca2 0xaac5de85f117b6 0x1edc3bf87e90552 0x6960d281a9107e)) (q (w 0xaae23484551139 0x34a32cc5fd0bcd 0xb9c1f8492f8152 0x10541ce8322950f) (w 0x7c01183fa969b 0x2dee2b984ec96d7 0x2f125bfc47f1389 0x2ec1294bbd85f6))))) (q (q (q (q (w 0x2fde0c180fa97df 0x14c4302c6050ec1 0x2fee2af85ef17f3 0x2e3a5fec4b30dcd) (w 0x12fc5964b8f856e 0x234e0d588d2965b 0x132a5ffc4b30c79 0x58c1ca4c0194be)) (q (w 0x6040ce439582be 0xdec0c0c49f0952 0x179c109839500d2 0x10f21cac4690bc6) (w 0x11545ce8439085e 0x2a2a217c3d117ce 0x1c9a601c4af14be 0x132c602ca490dfa))) (q (q (w 0x132a603c4af0aba 0x2a1e25585b5150e 0x1282604c2b10c31 0x1d442c54c0b82f6) (w 0x30361588aa08ea3 0x303e149820b0531 0x97c473c8e70d25 0x304e10682969823)) (q (w 0x132a60ac6e70d25 0xedc2544c1794fa 0x306e1db83429833 0xaec15e837f00d1) (w 0xb3422f85e70bc6 0x1a41bf85e2983b 0x307e15d82bd1562 0x308636988cd04bd)))) (q (q (q (w 0x982611c4fb0689 0x18c2aa4c258d36 0x6cc519455580ca 0x309e2dc8aa69467) (w 0x10f2614c249057d 0x18743a74c2b8732 0x30be2988010985b 0x30c617b82ef11a9)) (q (w 0x2dbc3c64c338192 0x13d427d871f0df2 0x24fc1f34b6f801a 0x38458a493f84a2) (w 0x251c4ff4b1589ba 0x1be261ac3bd0c7e 0x300c37c4c378362 0x30e600684f50022))) (q (q (w 0x1af461dc47b0be1 0x1bb417a83e70da6 0x1e441de800d08b2 0x30f6220879508d2) (w 0x12b43c281c116e9 0x9c461a873096eb 0x12b41de800d16ea 0x13ec38f80110df2)) (q (w 0x30f439985cd15f6 0x11042348791128a 0x2dd62fd8795001a 0x30a236ac47b0da9) (w 0xb52614c05f00ba 0x90461acad30d5a 0x293261fc1b1187b 0x28fe1de80c7147e)))))) (q (q (q (q (q (w 0x23b43c682f5166d 0x9443ce868b15f6 0x3437c81b11542 0x14942dc875d0f22) (w 0x2dd42f3829b0bc6 0x2fec38f475d8bf6 0x9240d28788949b 0x47c2ff819901fe)) (q (w 0x7c00e85cf0246 0x30fc0084123801a 0xac437c85ff16eb 0x343ae87391883) (w 0xb7430c86ac9887 0x1ce415886f90482 0x2932622c00d0eba 0x129c041824709f2))) (q (q (w 0x64408e87bd01fe 0x17345b78011188a 0x48c13882b11886 0x1ce400f801d00c2) (w 0x3461387910eba 0x1d74158873881ff 0x1d542ed4123801a 0x1eb63d682528f7b)) (q (w 0x1d7439c85310246 0x1e4407f8731018e 0x1282091c00d184e 0xe9423b84410322) (w 0xcc44fc83e913be 0x1b144d389470ca6 0xef434586850d1a 0x9541868039018e)))) (q (q (q (w 0x1c7c3c686f90362 0x31c00684f509f6 0x48c3d285ff0b9a 0x309c3c880ff0e62) (w 0x29b207fc00d0f2a 0x48e00686f90562 0x14f425884b311a9 0x27cc59b8a51089a)) (q (w 0x30406486f90562 0x1ddc3b78013001a 0x23b4613879105ea 0x48c34487550d16) (w 0x16c41f5475d8f1a 0xbd40d8824e93bf 0x93e61387910f1a 0x122421c8bf70825))) (q (q (w 0x1d7412787809887 0x1a2c34688ed128e 0x126c20941238246 0x6c4488873b04c6) (w 0x3fc2dc800d0df2 0x243c128424f895a 0x1e140d882b10382 0x31c3be82710df2)) (q (w 0xc7438f84ad049e 0xd142e685d1060a 0x7400681230682 0x3fc61387910046) (w 0x48e526801081ff 0x6c4127c9cf166d 0x2dbc00885310df2 0x1e4417a80ff001a))))) (q (q (q (q (w 0x1be2131c2b1184e 0x230c3aa875d9812 0x34620490f8a62 0x2dbe2988c0c949b) (w 0x1ccc27c84fb0245 0x3fe00680ff04c6 0x1e1412081c103ad 0x954063877d04e2)) (q (w 0x309c3c886770d1e 0x303612081d684c7 0x1e1434581c112e2 0x179414d8c2904a2) (w 0x98c38289c90a4a 0x1be438f80110362 0x1ce427c84fb0b9e 0x24fa131c00d01fe))) (q (q (w 0x178c2f284410536 0x2cdc48585250b62 0x1bb249fc1b105ea 0x179c2208459178e) (w 0x251c34782510536 0x6c449f87030e0a 0x3407f87390df2 0x1e34613879105ea)) (q (w 0x11042f3426384c6 0x9542d88b98927f 0x2e660d882f51216 0x1ce42fd82630b99) (w 0x180a07fc00d01fe 0x26c2131c4b10966 0x70412e869711e6 0x30a649c8736978f)))) (q (q (q (w 0x46a620c00d01fe 0x97c16b80d90322 0x1cf43a488cd0c3e 0x1cdc00f801d0b86) (w 0xbaa08dc00d01fe 0x8840ba8639083a 0xb5406081a103fa 0x9fc2f785f11312)) (q (w 0x94c1288b4104fa 0x269434f86bd0c3e 0x1cfc39e87491276 0x1ddc3b780130b86) (w 0x7f600680ff0e6e 0x46c39d82490f12 0x3fc39b88f70efa 0x6c4515411b801a))) (q (q (w 0x15645b0879c85d7 0x17bc50387330e96 0x1b9c35e89fd077a 0x16dc39f873d0dfa) (w 0x1e7220ec00d095e 0x10742e04639863a 0x179429285410f42 0x46c14d82b10e72)) (q (w 0x46e00680ff0e6e 0x3407f85bf0e6d 0x28b60d88a2c883b 0x3408d8c270e85) (w 0x1b9c26183e68237 0x15cc5b044c39276 0xf961f2825496c3 0x130e4b384c30bb1))))))) (q (q (q (q (q (q (w 0x31162e085591261 0x9243c48ae10f01 0x46c07f8274988f 0x107439f89a5188e) (w 0x1d0c22f83f881ff 0x341e283bd0dda 0x46e2dc8023003e 0x17ba623c1ef0a39)) (q (w 0x18b43224c49959a 0x9f416b814d089a 0x25cc5c8898904fe 0x1dbc00982a30bde) (w 0x81446c46458eee 0x17bc4c4816f0446 0x94416b814d089a 0x27cc461825f04ba))) (q (q (w 0x1bd412487850562 0x1ddc3b780130c8a 0x1a7c4d28967001a 0x1cf446686bd0e7e) (w 0x310420e87490c3e 0x191455387428c8b 0x942322c5b9001a 0x7f2625c1b3055a)) (q (w 0x17f439c41fd853a 0x3fe00680ff0c8a 0x1072626c4130e95 0x233c20e4c4f8e92) (w 0x1cf435e895c98a3 0x1d2c06c85b9083a 0x2576628800d01ca 0x304129868f189d)))) (q (q (q (w 0x7c14e83f70f22 0x9243c485b90046 0x2576006895d0e76 0x1a72627c2a30bb5) (w 0x191439c469d8906 0x2b342c64645801a 0xa1c0f84c518476 0x310623b8c4098a7)) (q (w 0x4411f82ad05a9 0x10743a4861f01fe 0x6f43c04c55801a 0x340738c4c98af) (w 0x104a62cc0d90b72 0x53c51c4c5b8b72 0x52451c4c5d82a6 0x317e62e82d7029a))) (q (q (w 0x31861b283671481 0x18ac31b83871559 0x4c08d8c5f18c2 0x24ec32287770ede) (w 0x1d2430f89a70e7e 0x3164613879118aa 0x107439e88cd04be 0x3642dc8c4d1882)) (q (w 0x107439e88cd04be 0x97462b8c41001a 0x46e20e873d119a 0x191611d8acd0b21) (w 0x3407f85610021 0x2ab4498841c955b 0x1dbc009862b0c6e 0x97c62c8c550eee))))) (q (q (q (q (w 0x233408d86451882 0x10743a2872b0e7a 0x24c600680ff0022 0x3407f85330021) (w 0x28664838a18989b 0x31344ae876f0026 0x31342c58aad117a 0x1cfc37e87770ede)) (q (w 0x97c62c8c270f22 0x233408d86451882 0x10743a2872b0e7a 0x3fe00680ff0022) (w 0x46e16d814b05a9 0x24c462f8c5b0e95 0x24ec613879101fe 0x31043a4861f0e7e))) (q (q (w 0x1cf4466825f01b2 0x17d207fc00d083a 0xfa220ec5610906 0x11643768645877e) (w 0x1e22498c00d0882 0x309c3c8824903fa 0x3fe00680ff0e76 0xd3a0fec4af116d)) (q (w 0x11342ec42e185c2 0x2576256861a869f 0x1b9a553c3cf154d 0x24ec1df83eb098e) (w 0x309e1e883f8955b 0x3106011801f08be 0x8c00e83b70689 0x170c5278406989b)))) (q (q (q (w 0x37e06f825e949f 0x176262ac09d0259 0x5dc2f84c5786d6 0x15a431b4c5984be) (w 0x48e27c812298b7 0x17ec631c2730b9d 0x3132633c10118cb 0x177c3d28c6989f6)) (q (w 0x1d5400686e10e66 0x94c3468689128e 0x319c39c82b1018e 0x23140084c6b801a) (w 0x319c39c8c630bfe 0x40400686890eaa 0x1ce42fd85e698cf 0x31b6006829b0562))) (q (q (w 0x31c6368c6704a5 0x2a9c3c88c6b0882 0x1e440638c1098cf 0x38c011801f07f6) (w 0xac43c28c670f2a 0x31c36d89fe9823 0x30442208a9e8db7 0x1e14633879501c6)) (q (w 0x24c2608c00d0e72 0x1e140718c6d1842 0x1e546088bd9018e 0x6442514c2198ce) (w 0x110434686530212 0x28fc36d825308ee 0x17ec5ec80c71842 0x319c3ca80e31822)))))) (q (q (q (q (q (w 0x1d544f941098f0a 0x28fe12986890db7 0x2f5c39c8bbb13e5 0x7c23d874b079e) (w 0x30a2608c785001a 0x3046608800d0212 0x1bb41e8845507e5 0x34011801f1822)) (q (w 0x308615888f69823 0xeec1de8c430e95 0x1164063810113ea 0x30443c88c210e72) (w 0x310e00681090e6e 0x310c37683bf13e9 0x1cdc6088791018e 0x233a608c00d0212))) (q (q (w 0x1e54467c5c301c6 0x23dc3a18aa51887 0x1832633c01f001a 0x1dbc635c5f11312) (w 0x31c12a8aad0eee 0x38c3a58aa50f22 0x2334628825f01be 0x1cf44d2872b0d7a)) (q (w 0x442e0873f0e8a 0x179c2f585fd0a4a 0x1104633829b003e 0x1e1408487371822) (w 0xf3c1f940df801a 0x1d0c6218023003e 0x1cdc06f87391842 0x3044220800d0212)))) (q (q (q (w 0x30dc12840df8f0a 0x1104158800d1382 0xf745ec873916d6 0x64416b4109801a) (w 0x1e1406c825e87e7 0x27041f9811c9383 0x7400687390562 0x233406f877d003e)) (q (w 0x170c3a4861f0e7a 0x22f450c862c87e7 0x17ac0088525083a 0x286651a84590bfa) (w 0xb441158297027e 0x1dbc02e8013001a 0x1e82556c0ff0eee 0x17ac00885171656))) (q (q (w 0x11642fe849d086e 0xa4c148813f146a 0x394073821b155a 0x97c62f82db055a) (w 0x3fc02e800d05ae 0x64408487910f0a 0x2ab606f877d0332 0x644556829b05ad)) (q (w 0x340c88a030dea 0x2ab44e0811c955b 0x1af4466861f07e6 0x1cf43a486fd1276) (w 0x7c00e85c30e7e 0x3439b80df0efa 0x86c50c873887e7 0xb6c14d82b1055a))))) (q (q (q (q (w 0x39c08e819105ae 0x97c62f80d901ca 0x24ec35e88cd0c3e 0x1cfc39e87490dfa) (w 0x4c1f983db0b86 0x1ddc3b7801f003a 0x1e141fe80df0efa 0x4243c8800d0e6e)) (q (w 0x120c18584028437 0x28661578b3e87e7 0xb52556c1f3052d 0x11ec4c74b3f8562) (w 0x1e1437c81bd1823 0x31b416a4c37801a 0x1ce461b86ed08b2 0x97434a86ad167e))) (q (q (w 0x1be43c28239037a 0x29b261bc00d0436 0x11646368693134a 0x1e744d48b749887) (w 0x31b4621825d0382 0x1e1400686f908b2 0x1cd25bac21b0bf6 0x342e68c3911ca)) (q (w 0x2b943494c3981fe 0x1c7c0e0825d1887 0x17ec5ba83db1872 0x1be40848791077a) (w 0x1e14006821b07fa 0x111423d8a708437 0x9740ea8b3e87b7 0x1a2434a861f04a2)))) (q (q (q (w 0xac43b1876914e3 0x259c462857096eb 0xb5c35686ab0976 0x39408e86070322) (w 0x74009825f1382 0x22f42f782b1003e 0x26244ca80730e42 0x6e43bb876f16ea)) (q (w 0x1df437c87850382 0x1b9a390c00d01be 0x4c34989a50a1a 0x14363bb876f0562) (w 0x2654286872104b9 0x86c39c8b751312 0x4243c883bd0f0a 0x42661b800d0df2))) (q (q (w 0x47420b81990605 0x86e3bc801f003a 0x97c34a87631521 0x280a286c78501b2) (w 0xa643b487890c3e 0xe7c043822d0bde 0x86c0c88199027e 0x143408e8937082e)) (q (w 0x17400f801d0ab2 0x34084874b01fe 0xc8a10dc0df0efa 0x148a1cfc9911352) (w 0x18f4257873503de 0x6a416d86f50d5a 0x1be41cf80110482 0x7221cfc085001a)))))))) (q (q (q (q (q (q (q (w 0xe7c13a450d800a 0xe7e030808506b2 0x15943d28a4b0e69 0x2540e084df0abe) (w 0x1e1402f800d0df2 0x21c18f83930e3e 0x16d41dd8305073e 0x104c20b81910332)) (q (w 0x7408e811f126e 0x34084874b003e 0xe7e10d80df0efa 0x15040e782290a39) (w 0x129c042824689bf 0x173c5db8113039e 0x13cc26f85c10f52 0x12b4257879d0e6a))) (q (q (w 0x16d41dd840d0dce 0x34084874b00c2 0x1a4c10d80df0efa 0x36412f869b0e92) (w 0x16ea10dc785073e 0x170c3d485cd09c2 0x12ac50f440d81fe 0x3fc00685bb0df2)) (q (w 0x1044182840d0e3e 0x1a6c47987490436 0xe7c06c825f0d2e 0x1e1400681090e96) (w 0x36413a811e8437 0x170439e88cd04be 0x7410d85fb0e6e 0x37c3be800d003e)))) (q (q (q (w 0x261c16b421b8f0a 0x36408e81910932 0x1da434a861f04be 0x7c00e85f10ec6) (w 0x11dc3c280df0efa 0x2d9408e439f8436 0x11dc1cf849d0be2 0x1e1400f801d0436)) (q (w 0x236210dc0df0efa 0xdbc0a6821d02e2 0x17c42f78989040a 0x27cc1288b3f05ae) (w 0x269435687631186 0x4c349869512ce 0xe7e15887770ede 0x262462c809b0c95))) (q (q (w 0x1a2435e82530bde 0x64416b86ad0d52 0xe7c12f80d9023a 0x1ddc3b7801f003a) (w 0x37c3be81090f0a 0x3410d87390562 0x37e1c684d8803f 0x1ce2084c1ef0531)) (q (w 0x2834128421b93e6 0xab4584438d855a 0xefc22283e8873f 0x126622285dc881b) (w 0x27f224ec441093d 0x235226fc2f513be 0xe141d547218136 0x1b9a3bcc333065e))))) (q (q (q (q (w 0x67c12847858786 0x9bc079827691ab 0x261e00f80ff04ce 0x2b724e0c1d104dd) (w 0x10ce02e800d0866 0x236e12082b111b5 0x136c1488abf0e11 0x8bc0e842918956)) (q (w 0x28360ce84a693bf 0x17c2525c0f3126d 0xef42034abf82e2 0xc1418f879515bb) (w 0x3fc13584f301b2 0x17ec2f14b09803e 0x86a5dbc44116cb 0x86e5b5844117b2))) (q (q (w 0xf742df873f12ce 0x11ec2024c37801a 0x3461b87369873 0x2f645268738986f) (w 0x30dc2e7800d07ba 0x44006890e949b 0x243e00685cf0bfe 0x3448789450e71)) (q (w 0x21c2be8b08921f 0x12fc13382c9058e 0x75c39a86f5036e 0x6c41208a8b15c2) (w 0x3fc2c286f909fa 0x1bf45268791003e 0x1d144b8873f134a 0x1cdc2e4873d134e)))) (q (q (q (w 0x235a4a2c00d121e 0xdbc1f58a19073e 0x2cdc2d884b30962 0x4c17a890b1396) (w 0x2c260d887770ede 0x9541cf80c716b5 0x6c43bb876f0026 0x3ac17b8b5b85de)) (q (w 0x2c2439984f70e3e 0x1e0461bc00d0362 0x29343c889450f4a 0x1cfc4d2893b0dfa) (w 0x1cdc2e4874512e2 0x2f224a2c00d121e 0xe941db878d05ea 0x269458487809793))) (q (q (w 0x172439f86fd1276 0x243c39b8a4d0f22 0xb1c0434b09801a 0x1cca628c01f0592) (w 0x25140068b09189a 0x1cdc4ab8780989b 0x1e24006829d121e 0x36418d826918a2)) (q (w 0xc144db84070f3a 0x1cf44d3801f01fe 0x442e4874511e6 0x344878737189a) (w 0x101e5268791077a 0x157c39a89cd0f39 0x164c58185270ab2 0x74006833f074a)))))) (q (q (q (q (q (w 0x1d2a19fc2410046 0xc1420389b70c72 0x1d1439588f3067e 0x313400886f90b92) (w 0x344878737128a 0xcfc584878c867f 0xba425884ce867f 0x18e61e28c38880f)) (q (w 0x2702487c4810be1 0x7c07f808101f2 0x261c55d81d0928b 0x9624c3c4d501fe) (w 0x1cc43c880c7132e 0x6c44c38271154e 0x1be419f801f01fe 0x2edc39c4987801a))) (q (q (w 0x31c1df840d07d2 0x9c455387310f22 0x251c39f85c90f52 0x14944c3868d134a) (w 0x4fc376833f003e 0x3402e84d5128a 0x261c48b89c8932f 0x4fc4cb800d0df2)) (q (w 0x3426a805d128a 0xad422585dc928b 0xec461b85a8930f 0x11dc2ac8b1d0f22) (w 0x25c435e85f10bde 0x1e9437e893b134a 0x1dd439f87450e7a 0xcfc39b82770b7e)))) (q (q (q (w 0x265e006801f0df2 0x25da526c3bf15c9 0x15642af87a50bfe 0x1e4452687610bde) (w 0x25de2928997154e 0x31c12c893118d9 0x230c39887910e72 0x1a3c3ab8271154e)) (q (w 0x1c1447687a9128e 0x25dc48482eb0e06 0x314416380950362 0xcfc00f805f128a) (w 0x3437686f9095a 0x24c614e8aa08f53 0x18741df8aa70e85 0x12b40068ae10d0a))) (q (q (w 0x1be437687a90f12 0xdb45ad4789801a 0x1e9463487328f53 0x1c2408589b70072) (w 0x36418288cb0c9e 0x1e442098411018e 0x1cc437c8277154e 0xf542448a4b001a)) (q (w 0x42e19f801f0f12 0x8c00e8bc91845 0x1f940418a0c8c9f 0xd1419e85cb064e) (w 0x1e2602e8023003a 0x1e241d2855f0b21 0x135432780110482 0xcfc13b810b0f2a))))) (q (q (q (q (w 0x31c46587270d82 0x193e00686f90e62 0x1cca3c4c30d16c5 0x232c36087890c9e) (w 0x42c3ca86f9018e 0x75a085c00d0e62 0x1ea2327c23d035e 0x1cfc075890b134a)) (q (w 0x1cdc2df82eb0362 0x12b419f801f04e2 0x2d12360c00d0df2 0x9da3c4c0e108fa) (w 0x1d0a3cac33f0202 0x259c37e86c10436 0x16fc3a289710e7e 0x1cc210dc00d0e6e))) (q (q (w 0x86e006821b0f2a 0xcfc10d82710215 0xedc3d2410b803e 0x1b0660487548437) (w 0x1ce4220879593e6 0x42c3a18bd916d6 0x962085c00d0df2 0xd023d4c2ad0366)) (q (w 0x17ec2e647e5863a 0x8c00e87e4928b 0x6dc5c147e589f2 0x16440eb87350ab2) (w 0x1e7400682411516 0xe9410d81b10216 0x19bc011801d068a 0x1a2c47689490e4e)))) (q (q (q (w 0xbd439984f904aa 0xcfc0808277001a 0x1e040d8810b0f3a 0x2e643c6401d818e) (w 0x1d2c34587e511da 0x6c400683bd04aa 0xbd44a18b988047 0x8c00e83ea8437)) (q (w 0x1e0419f810104ee 0x76085879d018e 0x7436e868f04a9 0x7606387810362) (w 0x2542d483b713c1 0x13d459684ed039a 0x7c02f8277154e 0x1e9439a84bf0ae6))) (q (q (w 0x3429285310a56 0x17e006875c8047 0x17c1a2c7551185 0x42c3ce833f0046) (w 0x8c5ec87388047 0x3400e87430202 0x8e0c180fc803b 0x16ea02fc2b30bb5)) (q (w 0x12fc07f82930866 0x1bd4085879d1486 0x172439f89a51402 0x9c439b86f90362) (w 0x7c19f801d0efa 0x6c45214433801a 0x1be42e4873f134a 0x1df413886dd8e6e))))))) (q (q (q (q (q (q (w 0x3400f833f003a 0x150446187388ebb 0x15cc3c0c51b0a4a 0x6dc0eb82410f4a) (w 0x20c078835904de 0x1843ae8293027e 0x25c44b380ff00ba 0x42c3ce84bf0e8a)) (q (w 0x1cfc4d28a010dea 0x6c413887370b92 0xcfc00e877d0df2 0x235a02ec00d003e) (w 0x9543c882af05ee 0x12c4620839f04a2 0x133426987390966 0x1dbc009800d1186))) (q (q (w 0x63a009c1b10eee 0x1bd407881390332 0x1cfc4d281b11402 0x9c439b86f90b92) (w 0x743be800d067e 0x15fc6234061803e 0x18404340f1897e 0x4c292872d01e2)) (q (w 0x42c3ce843300ba 0x280437a89670dfa 0x1cdc2e4873f134a 0x1df437c81b104e2) (w 0x3400f833f003a 0xe5c3c085028027 0x15f427984ed0636 0x12fc009826518a2)))) (q (q (q (w 0x1bd44b3810b0f3a 0x172439f89a51402 0x1be40d882710e6e 0x7c19f801d0efa) (w 0xf8c3734013801a 0x2f6402ec6fd1292 0x12bc175852b0e72 0x172439f80130f42)) (q (w 0x9c439b86f90362 0x3419f801d0efa 0x26ec489400d803e 0x76063821a8027) (w 0x6ac12a401f877a 0x6fc5a784da80c3 0xbdc17788d2810f 0x42e24285f481ff))) (q (q (w 0x15642af87710e3d 0x11a4510413f801a 0xcfe0ac813c831f 0xa262dc84390512) (w 0x25b41f1c29b1585 0xa2423b8be7027e 0x63c00885b700f6 0xf8a144c00d0bd6)) (q (w 0x82c62943e3924e 0x1cb61b883588867 0x1cb42908a110e69 0xb9c2df873f0dfa) (w 0x1fc39b83e307f2 0x63c00885b90b6e 0x1f42f584330512 0x11a42f185fb001a))))) (q (q (q (q (w 0x16e44c58552831f 0x2cdc37c42898426 0x10ce23d85ec87c7 0x1d142df85fb0e6d) (w 0x58c2f383e311da 0xfc417383f50a4a 0xf8e0c785b908d2 0x1cdc396c6091421)) (q (w 0xa2439a85e70bf6 0xf8c4cc85470022 0xfc4173837f05fa 0x11a40c785b90dd6) (w 0xdfc17e418f801a 0xf8e00688de8513 0x1a22a3c00d0a8d 0x344704069801a))) (q (q (w 0x1d7600689988dd7 0x2b423b7c00d13c5 0x342a84777801a 0x1df60068aae8aa3) (w 0x28123c0c00d1561 0x343b8478d801a 0xd600680348ee3 0x1fa019c00d0065)) (q (w 0x34018407f801a 0x1ee006807a8063 0x1f23c8c00d1565 0x3459e407d801a) (w 0x1e860068b568f3b 0x2cd21cac00d0729 0x345f147a5801a 0x234e0068c1e8fcb)))) (q (q (q (w 0x2362006c00d1839 0x3c39848df847e 0x2c43e047318fce 0xf4461589e48163) (w 0x9742ac89d68fcf 0x131412848e18bde 0x6c00c84d2924f 0x2afc10e88bc9287)) (q (w 0x1cea4a4c5ef1312 0x28923f7c7ef001e 0xedc24f496d8a76 0x178c15e875c92ef) (w 0xaec2f2498b8bce 0x262c237877d0eba 0x26661e58b22932f 0x59e1c0816700d1))) (q (q (w 0x14e648689a70a71 0x16c41e383c91629 0x14e420184090ada 0x9a229cc90d134e) (w 0x14424ddc26b13be 0x279c57049d78a4e 0x256c25049df8362 0x278e193834293c3)) (q (w 0x1af404b809313c1 0xc9c19e49e18e7a 0xf9c17382f50fea 0x15c22a87f9077a) (w 0x25c04880790882 0x1cfc49d84d507fa 0x128202bc5bf13c2 0x25c049809188ee)))))) (q (q (q (q (w 0x15c02d83279272 0x16e35e897e80af 0xf144bfcaef1875 0x279e09d843c93c3) (w 0x28162fd8bfb1029 0x1332525c4450bb1 0x25c2504a4d8a56 0x4ec14b4aa18126)) (q (w 0x2abe2a08a20954f 0x161c2f5829b05a9 0x80416a4ab18a4a 0x1ac606386b09567) (w 0x11d404b80911271 0x3542fd88110126 0xace15982d48123 0x11d639780591541))) (q (q (w 0x201453188bb0fe9 0x3542ff880d140a 0x11141df8091102a 0x204425084891002) (w 0x1e43fe805908ea 0x25c049807700ea 0x267a02cc091102a 0x15bc2f740758072)) (q (w 0x1e61ec88ee80ef 0x11d64d386bd1301 0x101607084850809 0x16212cc0c704b1) (w 0x1b04461405780ae 0x20542ff8a7480b3 0x20543f580590122 0x15e02b88110122)))) (w 0x31c15888e711d5 0xd83 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790686725),(2,3252519),(5,14942159955973048942596),(6,9445872496855834206352),(7,927837191354343568),(8,16107323504),(9,68725651234852),(14,382851053202513945),(15,391859901724696601),(16,165),(17,963855542610223250),(18,1196039),(23,1196169),(24,1237138),(25,1368210),(26,1630354),(29,145138219417609),(30,145140366901257),(31,145140367032329),(32,10201727113),(33,1638537),(37,3448953),(38,172631714652186),(42,15089778950057228369924),(43,17248165973),(44,8389492777),(45,227056735207503),(46,229254751756324),(47,208915598770221),(48,20669816852),(52,112161730035856),(57,14942214005766452543494),(58,10920981438528873594905),(59,25636429871),(60,999920078253678739),(61,1302674),(62,1433746),(63,1695890),(67,108209781791925588034134052),(72,2072721),(74,11879694508),(83,15827675724707367387155),(88,1004420378809008279),(90,128658296758419),(97,169328750338073),(101,1703910586891928834940339568640004),(105,85772108734610),(106,2097297),(107,116558702772373),(111,13208364209366475989071),(116,10256777031044749778962),(117,195719982514212),(120,1062978720179380399),(125,819742003801809042),(126,963857191877664914),(127,210470662014088171226866434052),(132,8670825501388973662362),(133,210014103592991),(141,21475229725),(145,9187559540724520337533),(159,124254612758639),(179,1067474620406661264),(188,15348114425285586403350),(192,1153042464845824152),(199,139102516568210),(203,1297054836638056472),(206,88521290514584),(210,1966139),(212,16106610729),(218,116561924391109),(226,2089281327771555914135819929124868),(227,10846928735012546469922),(228,10847144907794660253730),(229,10847144912193109418018),(231,12215238823),(232,15436464295),(233,15436529831),(236,162730472685576),(251,1342130966160039973),(254,8121049170),(257,21475205157),(269,382851053202513940),(275,9445818463007429755055),(289,11216124826914795126824),(291,1080978823360118984),(295,486426147178225700),(300,1387155418501120025),(305,1751954682080706564),(317,207264854605860),(324,15906439365),(328,37720698501265059875187144618802995238),(338,169328750469161),(341,121510330073178),(345,175930249445421),(352,16912982202),(353,14228742341),(357,12819316918),(358,9445872496855834116240),(361,15089787958356128956422),(368,12175256455500821782597),(370,129660910084843282132140099),(373,66527702040617),(380,11953868503918762827842),(382,13691846853),(383,14228717765),(384,14228750533),(385,1076469725167599760),(393,12027664488512367419458),(394,12027736546106405347394),(395,12027736550504854511682),(400,117661570236615),(401,126457663258823),(402,126458200129735),(403,14765138041),(415,851282594758877330),(418,28186746988),(423,1711436585125978189),(432,12765570287405265166362),(449,3383611),(454,21477359661),(458,77380587629365827120332944),(463,20669898793),(468,1513254010252525640),(469,1513271052884099148),(476,14832795845),(493,68725584355413),(497,9335119983614021296272),(498,1387159818225623076),(505,1540278906820091977),(514,1540278906819698713),(515,195717969240100),(518,1531292598890307604),(526,210014304919631),(535,1058466323251134616),(537,210014103625815),(552,230284051237417362433687814148),(570,227054990278735),(572,544958097450631176),(588,1711436583985127484),(590,140752388227165),(604,1612349146650714147),(605,231454378991683),(609,1878069770264944722),(616,23892639749),(623,13135613063733839470612),(646,14647174186978827886626),(668,68623484603344482165669647568469016580),(675,1139541013624488080),(679,138554573168874),(680,589330491430527478378198810768),(682,138554371817629),(685,109411956125732189210689610),(691,3252551),(727,25637544030),(729,28991832146),(751,1711436585461579836),(752,1477227412391010374),(769,14351864145614343290884),(770,25703719020),(771,14499438098204019703812),(772,2924665),(773,14647012050793696116740),(774,235235811468354868127023104006),(775,14794586003383372529668),(776,2523141),(777,230284051237417362433620705284),(778,25636249679),(779,27985420380),(780,28253323305),(781,441404446367957062),(782,27716763730),(783,3547457),(784,1657386792527724585),(787,3252489),(788,3318025),(789,14315015698961427202052),(790,14499483139698522718212),(791,14610163604140780027908),(792,14794640053176776130566),(793,14942204997467551956996),(794,28454961234),(795,14351918195407746891782),(796,188022595969046),(797,14610172612439680614406),(798,28253634642),(799,28723396690),(800,8120664084),(801,3514711),(802,1531274456948449300),(803,3121262),(805,51509836397080758250284443574531653638),(807,162730741145638),(808,208915598811195),(809,3514649),(810,3219739),(812,139104395952316),(813,3514715),(814,22884925522),(817,3186983),(819,66527030706212),(820,3383390),(824,3449129),(825,13208364209366475923529),(826,13208377722364716834889),(827,3547433),(828,3219755),(830,116554340130821),(835,2531625),(836,3449141),(839,3547445),(840,2924855),(842,3449143),(845,3547447),(846,508954592152248393),(847,3416379),(850,3547451),(851,1196037),(856,3984938119419493163033),(857,3383643),(858,3416411),(860,3187015),(862,3383679),(864,562997787881824281),(865,3449161),(866,3481929),(867,2924654),(869,3219787),(870,3318091),(874,409875400349900825),(875,3449173),(876,21072666650),(877,28186746972),(878,16644546706),(879,1071986469458731210),(880,1531274456545697812),(881,3449175),(883,27985199186),(884,1196049),(885,1139532216457855120),(886,14630928474),(887,14499546182396724600850),(890,12483444794),(891,1603418372716699653),(892,1196072),(894,3416421),(895,3615976219646274117668),(896,837767947586076827),(899,68725651243044),(901,2941038),(902,33249260510085932840009798),(904,3383659),(905,3416427),(907,3481963),(911,15436234854),(912,12629004707939542162535598595466379268),(917,3481969),(918,66528037658692),(919,1826937),(920,927837191354384408),(921,13422968904),(922,15704670314),(923,16644194424),(924,16912629884),(925,12215009334),(928,3449209),(929,14228275284),(933,14362493014),(934,1603350193733214249),(936,544997684701659216),(937,1071985919098699949),(940,1715922041267961876),(942,1139543212781961360),(943,136904701452472),(947,169330495225881),(949,3137913),(950,169333179768873),(951,9445872508950462038160),(952,130857387704466),(954,8121098343),(955,1085497818096042128),(956,101561870416186148748034056),(958,139103053381776),(960,1139532216055201936),(962,229254751756307),(964,12617982821817884336153),(966,14430126226),(968,72846562340430664325890192),(970,8389361705),(972,923340188796805266),(974,927837191958413456),(976,69823399079008524513296528),(978,9445872505650249171088),(980,20669898772),(982,68726724984852),(984,68727060521001),(985,7932955736791659724947),(986,117112082825373),(988,8043600154838470156311),(990,230905831325756),(992,1004420374849577106),(994,9482711950605160300746),(996,131957099831405),(998,195720318378052),(1000,1603410120003125316),(1002,1603350194002083908),(1004,13135135749246232125508),(1006,1004404981955256466),(1008,196819762864166),(1010,1004420926081917072),(1011,990912328840634522),(1015,927841590474686518),(1024,981897980142665818),(1028,9335137999112042094736),(1113,968389381894627481),(1114,208915598811228),(1115,8120975442),(1116,3121509),(1117,4612194975768520573001),(1118,14462598659850004201478),(1119,1582191371073917402547305542893572),(1120,1040453574143393993),(1121,25502392428),(1122,25502392433),(1123,3375225),(1124,2941049),(1125,27984732180),(1126,3383607),(1127,66526292402201),(1128,66527366144041),(1129,77380587467212599424671888),(1130,169328817528867),(1131,14124589081765993300745836561944330244),(1132,1582216129875072045039775274549252),(1133,563012083211141161),(1134,175929444081696),(1135,18776927656592718544963001768453652484),(1136,14094708715207343521847),(1137,9187518998432739565704),(1138,129208120131762),(1140,170431214968873),(1141,170430141227033),(1142,3481957),(1144,20670750756),(1145,3481959),(1146,2941239),(1147,66526158225433),(1148,3088741),(1149,140754468577483),(1150,8744747603266966757530),(1151,70730351788226115544768659),(1152,1630371791967707210),(1153,210560503701529),(1154,122060220833942),(1155,1769969080590188548),(1156,195720318345252),(1157,1603335349118509092),(1158,3383655),(1159,25636331551),(1160,31133455732197361558257684),(1161,169333179768868),(1162,17614096474918247351157474233877225490),(1163,2924853),(1164,9187518998432269516950),(1165,495455339551440964),(1166,60479716966482),(1167,16712081640),(1168,16712081639),(1169,56629412528148),(1170,3137879),(1171,169332106354748),(1172,3514697),(1173,186923084324869),(1174,27716886635),(1175,85772108750997),(1176,59380540596265),(1177,991342),(1178,3088478),(1179,14698602646),(1180,991326),(1181,3416405),(1182,122060220833990),(1183,140754468438109),(1184,2924885),(1185,23891640325),(1186,16980582632),(1187,3514709),(1188,14463967755786193600518),(1189,991237),(1190,3137657),(1191,3121273),(1192,544986138151632964),(1193,118478825963331667227705350),(1194,122060489269402),(1195,8120664105),(1196,1044962122310926447),(1197,3129567),(1198,463922444504809542),(1199,228712848703543),(1200,4058747620859629420617),(1201,2548021),(1202,118211594150038),(1203,3416445),(1204,3121529),(1205,68727597662268),(1206,1603350193397932105),(1207,20737441874),(1208,3481897),(1209,208915598639163),(1210,1531271707766587417),(1211,1153054010657964233),(1212,8053252101),(1213,186922815889413),(1214,1724940787072729136),(1215,53882177380434),(1217,6308716585),(1218,210564866211900),(1219,208915598630941),(1220,3129423),(1221,9445872508950931792016),(1222,1040453574143320214),(1223,6308683814),(1224,140754200436937),(1225,25636511847),(1226,25636298783),(1227,1153060609002528912),(1228,14647124667723489001476),(1229,1607825203843858440),(1230,71939794188723605458084010),(1232,8121073758),(1233,14966268014),(1234,3416373),(1235,3383639),(1236,140754200436967),(1237,927846537807249552),(1238,8781695141208057897161),(1239,1607807609510068232),(1240,196820165517350),(1241,196819494158374),(1242,196819964190790),(1243,196820165517382),(1244,3121493),(1245,1035929081647349910),(1246,23891599365),(1247,1724930340168548422),(1248,8486358058452854882454),(1249,3137893),(1250,210013633888335),(1251,175929444237353),(1252,195720318345257),(1253,13135613054937746448420),(1254,1071985919501590726),(1255,23958356004),(1256,13208377720165358035017),(1257,1071984270165958695),(1258,128651249950725),(1259,13355951676603929215050),(1260,16040009822),(1261,544982289659494420),(1262,116556353429509),(1263,59380205051945),(1264,6577414231),(1265,70126184003807081819349128),(1266,999920078253891738),(1267,8117553796212875288723),(1268,470968576149796767899684002923542193684484),(1269,2271904730338006148787891343589382),(1270,15705358435),(1271,196271215050844),(1272,169330495422489),(1273,25502392412),(1274,544986138151632916),(1275,208915598762076),(1276,12618036868861838114889),(1277,8389599340),(1278,1603340847549161545),(1279,1531274456680013849),(1280,20670013476),(1281,21475319840),(1283,25636462695),(1284,8121049191),(1285,170430141227039),(1286,9445732879216380444824),(1287,21475098653),(1288,195720653922372),(1289,2547822),(1290,7382425638),(1291,208915598762044),(1292,20670226461),(1293,195720251088973),(1294,1724210337328127398455371941068804),(1295,13208332681418425950249),(1296,139104396083420),(1297,117571246064808974679588868),(1298,1603340847549096009),(1299,1612347497383739462),(1300,59380205240356),(1301,66527702040612),(1302,66527702114345),(1303,9335137999664952508592),(1304,8892402627248079315142),(1305,195720318378029),(1306,140754468692156),(1307,66527030861909),(1308,1531274456680013844),(1309,544989436686442532),(1310,210014305083486),(1311,68725651243028),(1312,1531274456680013892),(1313,20671078436),(1314,1531274456948449353),(1315,1531345375045763145),(1316,1657386792662171689),(1317,1711436585126027349),(1318,1603350194002083876),(1319,544983389171138582),(1320,441399497625927721),(1321,544987237797502998),(1322,1333127614860410888),(1323,3449191),(1324,169328817545236),(1325,3137895),(1326,25703145494),(1327,23958667346),(1328,441399498230013988),(1330,24092983390),(1331,196819964190758),(1332,1878118156695519268),(1333,140754467790909),(1334,20670021673),(1335,3121246),(1336,15976776451999098396713),(1337,14832083038),(1339,71032767724088456044175514),(1340,3137905),(1341,25568968745),(1342,3449189),(1343,1040453574143418569),(1344,33249260510085932840009801),(1345,3440734),(1346,8120918103),(1347,1603406276679344236),(1348,4169428083102863474761),(1349,195720653922345),(1350,1612349146651091017),(1351,1139547609822265504),(1352,3129583),(1353,3023169),(1354,8191322758108935610527),(1355,71032767638504118662086810),(1356,1657393389933281360),(1357,25568927766),(1358,14832803985),(1359,68725651202070),(1361,124258908332215),(1362,120960709206164),(1363,8080520683831013228691),(1364,1053944575775555645),(1365,13758865594),(1366,70729097265498520043225242),(1367,139104396075228),(1368,11807055738833701036141),(1369,175929175801901),(1370,131957302050973),(1371,981901272838471763),(1372,210013902397534),(1374,68727597793340),(1375,25635856415),(1376,1053958868621434964),(1377,20670750780),(1378,1711436585461702716),(1379,188022595969094),(1380,169331032285213),(1381,1071985919434211494),(1382,170431751839791),(1383,130307832791211),(1385,28253323300),(1386,3022958),(1387,8781690634858913194150),(1388,128656686538949),(1389,10920801280799883427865),(1390,1540278907021344790),(1391,8781713157803979694253),(1392,20670013481),(1393,1878127502812692562),(1394,27985240146),(1395,126458065084500),(1396,1531274456545771597),(1397,29058621481),(1398,53881573171241),(1399,25703497810),(1400,6577438802),(1401,1603340298128564265),(1402,98531217817232168599478341),(1403,27649335337),(1404,140754199961753),(1405,140754200355017),(1406,123875410563966681466545386598760192196612),(1407,8120655913),(1408,3137857),(1409,1657386792661942313),(1410,15121652085187000624538223610226065412),(1411,1612347497383387177),(1413,7932955736791659724953),(1414,1657393389933035568),(1415,66527634972766),(1416,9445818464107209556049),(1417,20670013460),(1419,229254751805507),(1420,229255355785283),(1421,999917328870596761),(1423,4665206772184756009858194104090628),(1424,2515296122368746694291070814126084),(1426,14351949740946371952644),(1427,20871340073),(1428,3137851),(1429,25636511851),(1431,1531273906789957709),(1432,139102919499924),(1433,128657827389637),(1435,195720318058537),(1436,207265190150185),(1437,10920801280799883444249),(1439,21475860528),(1440,169330495414301),(1441,231453775028309),(1443,128657222557782),(1444,1603340846676647972),(1445,27717689442),(1446,8486506694834891849878),(1447,1333126515751460900),(1448,136355146301539),(1449,19864559633),(1450,1531270608053674009),(1452,1040449725517078678),(1454,14499523693536048365572),(1455,1603338097897578532),(1456,8892389116449197318345),(1458,139104932954332),(1459,14124629654013445671652665942165471236),(1460,202318529044497),(1462,463918595878543430),(1463,68727060881449),(1464,1153058409308299448),(1465,24092885074),(1466,210564865777705),(1467,186923151433747),(1468,999919528229396633),(1469,8892389116999288766630),(1470,90069069184355891866329122),(1471,210013633863759),(1472,1914056232663302180),(1474,10994750414719189090347),(1475,1117019159479050347),(1476,1540282755445858323),(1477,1270064574820999191),(1478,1080990368634101844),(1479,25502392365),(1480,1711540490115440685),(1481,20670750761),(1482,8120508436),(1483,441399498229973012),(1484,1603328201487360020),(1485,118780983586204341577580548),(1486,10403119253),(1487,19864559623),(1488,8781690634857772146863),(1489,193132549993065123368197554182),(1490,990912328639266975),(1491,67405362877754689415446675),(1492,12101392913613734617113),(1493,124259512279187),(1494,128656552321223),(1495,128106796474565),(1496,1414162721406099475),(1497,28253675602),(1498,175929444229161),(1500,2810185),(1501,209471395217463),(1502,990910129817362633),(1503,8117553796213076697242),(1504,116554071695400),(1505,28253323284),(1506,120960709206212),(1507,62129319632937),(1509,8117526774614708150424),(1510,13624737989),(1511,1603343595455750185),(1512,229255355883602),(1513,140754468643004),(1514,12101446962307425443910),(1515,139102651064468),(1517,25636511791),(1518,202317723713553),(1519,62129588387908),(1520,1053904441520455720),(1522,1747441190875791432),(1523,14698586260),(1524,8597151129380618559636),(1525,130304812990620),(1526,1153060607727722682),(1527,169328817414163),(1528,7583785001),(1529,175929444237359),(1530,93702007797178550087516178),(1531,819740354534367378),(1532,25703719025),(1533,8389533799),(1534,27985068067),(1535,28253503523),(1536,59380205240388),(1537,62129588289577),(1538,1607847196761096233),(1539,508966138701971497),(1540,28253855785),(1541,999920077515251867),(1542,1333127614860410916),(1543,855786745484386458),(1544,50033617985574),(1545,8744603470484557111450),(1546,20871659602),(1547,231454446207044),(1548,1153054010523590816),(1549,1085495067035615368),(1552,68727597604889),(1553,9187564030580252770440),(1554,238047958712342),(1555,990912328840544404),(1556,16644194398),(1558,25569280082),(1559,131951194251373),(1560,1724175665335251888982071854546948),(1561,1724175665335251857456874462953476),(1562,4026925092),(1565,25636331607),(1566,62126433837092),(1567,7583793193),(1569,20871700562),(1570,1958009),(1572,210027525103663),(1573,2523181),(1575,208915598770235),(1578,10404224882845128286229),(1579,1711436585125912645),(1580,210027525103647),(1581,117572131616617501670113286),(1582,1531271707766530077),(1583,1531399801005580317),(1584,1531271707766693965),(1585,140754199953560),(1586,139104932511896),(1589,115455736574465212638429190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2232267,get4 s2232267 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2232267 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254202bc05701a9 0x74413647eb877a 0x1ff611d88de8feb 0x17c2402c2710ba1) (w 0xbc41f348df96ea 0x113c2ee48e7889a 0x2a743fc48ef856a 0xc9e193805780ae)) (q (w 0x17c23fcc14d05ad 0x17fc406898197f2 0x128423b83271022 0x24440a805701aa) (w 0x178a02bc0970126 0xa3c2dd40918a82 0x25e56a8a488127 0x12b40e0870b09b5))) (q (q (w 0xa3e29a862a81ab 0x72a193c2f712a1 0xef430e46658cca 0x12b437e84ca901b) (w 0x67c26648118e7e 0xac43d6419f8966 0x267e612870e902b 0x271a4acc1b712b1)) (q (w 0xaa43d64a058546 0x26ae02b89aa94c7 0x29d602b800f0ee1 0x211a011c0af0045) (w 0x3c38f4a9d9176 0x12fc39a4aa180ae 0x2b460578bf69577 0x7c256ac3970645)))) (q (q (q (w 0x7ec5c24b098452 0x2c562da878c83f7 0x275a513c4b5144d 0x1e6c58f49d7895e) (w 0x3fe00c80fe963b 0x28ca3d9c24b0f65 0x14143ec4a338a5e 0x2c7e2938c068fb3)) (q (w 0x1e72591cc091075 0x3e4209479d80ae 0x2cd6118879c965b 0xd041a183770601) (w 0x15c00787388683 0x2cf60b182c48687 0x132a361c6c30659 0x3c0184b45895a))) (q (q (w 0x2bc09e4b5780ae 0x1db63b6882e815f 0x21825adc1b11061 0x2d8e432883116de) (w 0x246a1adc37306b5 0x2dae17a891b861a 0x1f525b7c30d144d 0x159406a47d5895e)) (q (w 0x2e165378c4e9707 0x24025dbc39d1355 0xc145134901868e 0x2f6610480949793) (w 0x1025f1ca6f0bb1 0x2fde4f1804180ae 0x2fe629283a50b49 0x3152603c189016d))))) (q (q (q (q (w 0x3026215842702ea 0x30761d382f30659 0x16a260fc3190821 0x5740ce4c25844a) (w 0x2be0c180ae9857 0x2e9a0c1c39706b1 0x2e9e2db85b50316 0x30de28f822b03e1)) (q (w 0x30e602b800f0de9 0x148428d822d03e1 0x119c23580689883 0x233412e4c4780ae) (w 0x12b40d884cf0df6 0x2a407d4c4d8382 0x56e0ad80ae81f7 0x314602b85470a39))) (q (q (w 0x91a629c5ff1321 0x315625184a706f2 0x1a2526c4af1499 0x117602b846108ba) (w 0x1e74007803509e1 0x30ec44e446180ae 0xf8e02b83e298cf 0x1a22a3c0570a8d)) (q (w 0x15c181406980ae 0x1bae02b86ea8607 0x1dba3aec0570eb9 0x15c404476f80ae) (w 0x1dde02b87769013 0x1df22a8c0570aa1 0x15c3c0477d80ae 0x3e02b800e8f03)))) (q (q (q (w 0x1e823c8c0570f21 0x15c16647a180ae 0xe5602b8394859b 0x1f923d2c0570f49) (w 0x15c46947e580ae 0x3602b800c91a7 0x265a4c5c0571315 0x15c0b3499780ae)) (q (w 0x59e06683f480af 0x31a62ba8577001d 0x972363c55d0d8d 0x81c5594c6d8372) (w 0x17bc4c489ea9567 0x265e2fe899693d7 0x31be1e783d30e95 0x1a2638c34911b1))) (q (q (w 0x128a639c2bd0576 0x12b44b7459f8b3e 0x20dc4458c7595c2 0x31e6293888c98ef) (w 0x31ee447855f1115 0x1f862b28a650fc1 0x23540a8836f0e41 0x27cc461838d04a6)) (q (w 0x259c30f825d04be 0x1d843b486890d2a 0x1c8615885ef0ec6 0x8044a4814d1735) (w 0x2cfc16b88c313e6 0xac435687550ec6 0x135c25b8720829b 0x4cc1aa80688403)))))) (q (q (q (q (q (w 0xf444f28721886e 0x1c86390843894cb 0x16862d0859b0429 0x2f525cdc3bd149d) (w 0x15ac62d4bd598c2 0x57412384a098b7 0x16d420c4c7d80ca 0x11862308a7509c2)) (q (w 0x6723a5c00f0e95 0x3c01a4c7f82be 0x15f45ab4c81863e 0xd1c2134c838afe) (w 0x321e11285aa990b 0x3226254848f048d 0xfc2645c2b105ad 0x1ed40694c8d892e))) (q (q (w 0x149c6024c8f87ee 0x14a446d4c919516 0x2bf60938afc9927 0x231264ac3b7094d) (w 0x2e4320494f929e 0x2b6421e4c9787f2 0x12a264cc3d10fce 0xa6264dc37706fa)) (q (w 0x23245334c9d849a 0xcb4494863e9193 0x1e42494c30d077a 0x9723c8c06906aa) (w 0x7fc2284c9f838a 0x176c2ec83a702a6 0x1c7a0ffc58d0b16 0x4fc2af855d1576)))) (q (q (q (w 0x328619c849e827f 0x328e21d82850bd5 0x22aa652cc730bd5 0x199a653c8af17be) (w 0x270c2654ca9895e 0x28b44564cab8be2 0x229a516c8a7107e 0x215a656c8a10fc2)) (q (w 0x32be4528843189a 0x199a658c1c10fc1 0x2e1c4544cb38362 0x281c4e187d8970f) (w 0x270e45488a31162 0x16fc45487d51161 0x1f640d8883c8fab 0x29f465ac9ed099e))) (q (q (w 0x21741de885a996f 0x220c1de888e9973 0x136e25a84da9977 0x132a508ca111155) (w 0x28444574cbd8f92 0x55c09e4a11997a 0x32fe5fd8864997b 0x33060c681850875)) (q (w 0x1472661c6690df5 0x352662c2330456 0x220c43f88350aba 0x22a2663c8811092) (w 0x16fc4568841163e 0x33262f887630e82 0x22ba4e1c72f1385 0x332e3e488ab0a4e))))) (q (q (q (q (w 0x17c43b18a7d1421 0x6144f24a1193da 0x1f246554ccd831a 0x334619b82fe999f) (w 0x6d619c83770369 0x1f2669cbfb1159 0x13ec4e14cd587b2 0x335e17f82e709ee)) (q (w 0x13f427984ab199d 0x11dc66882e7194e 0x2842653c2c3086e 0xb9c6538a1189f2) (w 0xbfc23b822f0466 0x329e1618cd5086e 0x329a65ec0ab1979 0xb0c66a843719ae))) (q (q (w 0x28bc1738cc8994f 0x11dc1128233036a 0xb0c66a8ca7086e 0x2d419f85ea945f) (w 0x20417f8a2f09f2 0xb0c66a843d194e 0x3c3cc8300816b 0x1e661ec807e867f)) (q (w 0x2d41618cc1059d 0x1d8c3a087d4816b 0x1f23eaccc30be2 0x335421e8a2f8276) (w 0x1f62653c0b50586 0x1cd427b85bf11f2 0x1e417f87390e6e 0x11dc3ea47d985ce)))) (q (q (q (w 0x1f6617387d90fab 0x1cdc39a872d0021 0x42664c0791987 0x3c667c73517be) (w 0x332423b8cd18916 0xb0c66082e70fb2 0x1f6427d82fe8fb3 0x1ce2664c0b5194e)) (q (w 0x48e03c82ff0246 0xbfa66bc00f0021 0x48c23b82e71422 0x329c05a87d91992) (w 0x33423ecca210247 0x1f6465184771982 0xb0c0918ca705ce 0x1cb443240b5816a))) (q (q (w 0x30fa091c86310ce 0x159445247d98562 0x32f45f34a119156 0x30fe05a8ccd1932) (w 0x32aa651c3370641 0xd0c39a84af0a56 0x32ae03f8ad8994f 0xb9c163848b194d)) (q (w 0x1f41684ca788ee 0xa142f58ccd194e 0x326409d8cab086e 0x2d605a83d1187e) (w 0x289a61fc0010ef5 0x329e503830d14b6 0x1a2664c1a510b9 0x334606782c1042a))))))) (q (q (q (q (q (q (w 0x210a66cc27f10cd 0x210266dc8690352 0x29d20d4c8670352 0x2c1c4214cdd8b02) (w 0x2c1e4558857114a 0xe644f3c3d913cd 0x32ac21b4cdf801e 0x2b7c61b4cab80f2)) (q (w 0x19c6204adf8466 0x10f418085b519c3 0x30da19fc2c3067e 0x10dc1d0830100ce) (w 0x330456f833f0f32 0x9dc135433f8586 0x228a117c0a9045e 0xb2a61bc8b119a6))) (q (q (w 0x2f0c3b1422f845e 0x8bc1fa42cb8be2 0x17ec668422f87a2 0x33c11780210302) (w 0x1f419c816707ea 0x2b7c5e685b706aa 0xf441158225198a 0xfd20b3c0b5067e)) (q (w 0x8961e88439197a 0x2d419f8ccd059d 0xf6421c416782ce 0x1482117c18500f6) (w 0x10dc21d85b5051a 0x16d4146843c867f 0x160a56fc51b0a3e 0x30a4660c4fb09f2)))) (q (q (q (w 0x2b7c23b82ff00fe 0xb0c4f3833f00fa 0x4219fc167016a 0x133c29881a70b42) (w 0x24cc39b41a7950e 0x1f403f85591982 0x25dc30481a6950f 0x2fec00884fb0e6e)) (q (w 0x147425584bf1542 0x2f342f58343150e 0x1f403f81ed050a 0x1e453289e5086e) (w 0xf440b380b505ce 0x21520d3c33f199a 0x32bc49c884111be 0x214c5ba883e8c13))) (q (q (w 0x259c2ed853114cb 0x13ec65785f10ec2 0x33c03482bb0c12 0x2f3414b829b07ea) (w 0x2b7c2db813b06aa 0xb1c66280f100fa 0x2d417382330456 0x11dc19f83d102ce)) (q (w 0x1e343a54609834e 0x17dc3b18a570ce6 0x1ccc25584bf1542 0x15641d0828d0a42) (w 0xf445e68adf087a 0xa366668cdf08ee 0x2a82543c4771851 0x13e456fc01117f6))))) (q (q (q (q (w 0x1fc39c8a8709f6 0x182466f80b5051a 0xcfc6668167034e 0xa145df8068816b) (w 0x2d42f582bb057a 0x2d60b3833f07a2 0x8cc64341678772 0x2d422a8166834f)) (q (w 0x22c44688842816b 0x1ea0b3c857114a 0x11541dc428d816e 0x229433a88ae867f) (w 0x182645588791126 0x19d64408a0710fd 0x224a5dfc1a510b5 0x1a2643c887077a))) (q (q (w 0x16dc1464ccd88b6 0x16ec126878c851b 0xb1c1248aac99a3 0x334e27d82fc955b) (w 0x229a1d1c48b0745 0x227a671c8a10aca 0x338e671855f0aba 0x2aa62ee89f71551)) (q (w 0x2b62654c1b11951 0x2b6621b82250106 0x10da672c45f0771 0x339e5e682fd06fa) (w 0xb0a674c69f0099 0xcfc56cc43715b2 0x229450388aa99d7 0x33ac17387d499db)))) (q (q (q (w 0x33ae55585ea8fab 0x33be3ea8ce505fa 0x2cc4678c1871979 0x2cc2dd4b319932) (w 0x1943ee84f70982 0x2cc418082c3087a 0x1f546728ad919de 0x10ec605813c8167)) (q (w 0x33ce018826899df 0x288403289c319dd 0xbfc0da82c309ee 0xf441ec83b90602) (w 0x33ca059c2e70166 0xfd406880cf04ee 0x1cda4e1c0650602 0x33de1518cf592ae))) (q (q (w 0x92c39c86f90dea 0x1cdc468873a99f3 0xfd4067871f0df2 0x1ea468c0650602) (w 0x33ee21c82250156 0x3c37c8cf71871 0x147c584826e99ef 0x1f7438080af18d2)) (q (w 0x19c21b843d030e 0x61e18082c300ca 0x2f3428085730dbd 0x10dc678843c8dbf) (w 0x2c2607b80308fbb 0x33c03e4cfd882a 0xd0a0f8c06903e2 0x14740f881eb19ee)))))) (q (q (q (q (q (w 0x7c66348c2883d7 0x91408781170fe9 0x168410a84a90302 0x14644e1802100d2) (w 0x11dc0f881eb0582 0xd5c17d8339044a 0x2d40c383f50fba 0x2cc36f84f719f2)) (q (w 0x842468cfa8043 0x2cc05a818707ea 0x18f46748cb88043 0x10542f887630ec2) (w 0x11dc09280af0956 0x19421b843d0a36 0x43e0b383010586 0x74c03482450469))) (q (q (w 0x7ac28c88d119ee 0xbec1fa87dd06ae 0x59c19b80b5021e 0x2cc36f84f70042) (w 0x1fbc0e088c8821f 0x15d437c8aa10e6e 0x43c2ac857718d2 0x8405986df09ee)) (q (w 0x5ec09080d2821f 0x10e40ab80ab015e 0xb0c1fa8275091a 0xcec010810f174a) (w 0x1fba010c0b30dbe 0x4dc03d40d381aa 0x4de24689e4821f 0xcfc010410f821e)))) (q (q (q (w 0x1054054878c8043 0x61e154828082cf 0x74e18082c319c1 0x840f5c5b507a2) (w 0x339455740218166 0x214a010c0b30042 0x180465040b397f6 0x122c66a8cdc83e3)) (q (w 0x16d427e8cef091a 0x6d4161806507b2 0x1f541e883b90602 0x12fc0e942158042) (w 0x3c56f834283a7 0xcfc0f88ce6846b 0x8a427941f18042 0x91625f857f0a3a))) (q (q (w 0x328c122800f150d 0x8540f884890916 0x146c1168520848b 0x9143978c3684eb) (w 0x302a0f8c02103e2 0x123467384390672 0x7ac19f81f1048b 0x33ac18041eb842a)) (q (w 0x339456c8b3103e3 0x2a4018421583d6 0x840e984fc8503 0x2e41654021842a) (w 0x89414d847717ce 0x7ac67280210bd6 0x860f58ce5048a 0x841e88ce503e1))))) (q (q (q (q (w 0x5444a8402183d6 0x31c4ed41d393b6 0x16e4019826e83d7 0x147403e858283e3) (w 0x8960d286f4842b 0x69443142458496 0xcde0d288648597 0x9b20f8c3d903e1)) (q (w 0x33b2136c79d16ae 0x10da19dcb0714b6 0x25ca28cc3d50912 0x2e9438045a194de) (w 0x20ea300c5b9087a 0x9c40c0470195c2 0x9142dd47d58b96 0x218c2af8c92848b))) (q (q (w 0x694418886110ca 0x210c5e388568feb 0x33ca464c8a5115e 0x9a4057843d07b2) (w 0xcea057c7d50c02 0x2bc2057c0af0fea 0x332421b83bd08ee 0x2efc28c84ab0b6a)) (q (w 0xee405a80af1882 0x19c03282c3036a 0xbfc27c84fb0602 0x6945b140af8042) (w 0xa044dd43019192 0xc043ea82450b6e 0xce45f3833f07a2 0x8d2122c021015e)))) (q (q (q (w 0x1284245848d00fa 0xcfc12280cf02ba 0x91619c80af17ce 0x914180cbcd0fb9) (w 0x2bc5f3833f07a2 0x91427d8300848b 0x2bc5f3833f07a2 0x73413342458042)) (q (w 0x91427c83008673 0x2bc1e8833f17ce 0x1ec11a40af8042 0x3242122c07d00fe) (w 0x3134422433b8aba 0x2d921dcc83110c2 0x8601080af19ca 0x1fc28d82750b05))) (q (q (w 0x9d603b88d8815f 0x32ac008847717bd 0xac456245198e6a 0x1f562ae88ae8c03) (w 0x1f403f807b19b9 0x16fc2988b388fbb 0x1cdc39c80110df2 0x13dc1ec82e70feb)) (q (w 0x1be2468c3d105fe 0x1b742f549bb99ea 0x91236ec3d911a2 0x270e36e88d187b2) (w 0x279639b8cb30df1 0x210a52dc3d905ce 0x27b452d4a878362 0x268c24f4a5b8dba)))))))) (q (q (q (q (q (q (q (w 0x146c3e287370ab2 0xf642da89c314b6 0x6d61e882c3036a 0x2bc1ec82e71985) (w 0xf4416183d90b6a 0x32a439a40af8dba 0x2ba36ec7370df2 0x2be01081b5132e)) (q (w 0x23420dac4f905fd 0x2bc0da82ff09f6 0x2be0578b6507a2 0x279c21b8477199d) (w 0x2bc01082e70586 0x146617385188f8b 0x268e1ce83a109e5 0x25f651e855d12f9))) (q (q (w 0x1f1464c813b0a31 0x1b7228cc0af0042 0x13dc5e689e705ce 0x1be228cc0210a32) (w 0x337c3f7834311be 0x1e43fa47c588ee 0x4409f89a08feb 0x9342dd48df8e6e)) (q (w 0x237e23b88df1387 0x12fc05782e70fea 0x1cda3fac5190042 0xaec2f54a5b93b2) (w 0x2bc0108721158b 0x843fa88df15b3 0x1fd628c84bf015e 0x14643fa84f70dbd)))) (q (q (q (w 0x1c7c58787348a33 0x11dc59989e70e6e 0x146405780211956 0x1fd667185ec8dbf) (w 0x9ea46fca87099d 0x1c7c37c85c10362 0xb9c03c827b8e6e 0x148256fc0210a32)) (q (w 0x1472583c43d0516 0x934143873713b2 0x279c52d851a93b3 0x934143821494b7) (w 0xa4c126827a842b 0x11dc1738a5b086a 0x2b7c36f8021016a 0x4ec4f242878a32))) (q (q (w 0xa1c25585b70526 0xa1e01080b505ce 0x337a2d7c5af0f21 0xa640f7827b021e) (w 0x2c1c21a847713b2 0x43e1738b070586 0x9ee2db8435152d 0x43c13d89e71375)) (q (w 0x2b7c28c80af0536 0xa1c05a80210dbe 0x16dc13787c4821f 0x19c03280b50b5e) (w 0x339c23b8ba519a6 0x1f40188033015e 0x3ac37d86bd00fe 0x13d438f82e70362))))) (q (q (q (q (w 0x13ec5e689e70df2 0x17ac143c10f0042 0x13e412682448587 0x146621a8bcd0526) (w 0x91425f80930a41 0x2bc28c89e7087a 0xb0c05a8021021e 0xb0e6608bcc8127)) (q (w 0x1f403f81ed133a 0x24c03c84370e42 0x2bc01080b50bd6 0x341434093821e) (w 0x10f4145851f0b2a 0x8427d8bcd05fe 0xa1e049810f015e 0x2f3427c82150b75))) (q (q (w 0x43c057839904f6 0x91205ac0b50042 0x279c5838215897e 0x24c01080af016a) (w 0x2d60878b65050e 0x1f416182150a39 0xa2c1b88cd306ae 0x1e421b843915b2)) (q (w 0x2bc0108093016a 0x32c439d4093821e 0x1cd438f86f91546 0x11dc27a89e70982) (w 0x1c9c0ff40b59666 0x1bf439983dd0eae 0x1f4427c81b511da 0x442ae8529048a)))) (q (q (q (w 0x1cd435386e90e72 0x2ccc4f382e70836 0x2bc0878093016a 0x149c4be40b58042) (w 0x43c5b280b4836b 0x2bc01080931956 0x24e1de89f88043 0x176a057c1b11069)) (q (w 0x128205ac5dd06de 0x12bc455410f8b3e 0x220400f882683ff 0x856439883d111a) (w 0xa1e3e68b371079 0x82145c9ed182d 0x23a44234021867e 0x2202161c83310e2))) (q (q (w 0x4a17fc8351922 0x20fc45788650362 0x214c0e08cac8027 0x105a28cc83f1142) (w 0xe8a294c0350062 0x70442443a38762 0x70426d4595906a 0x20dc445888d1096)) (q (w 0x21fc3f5888a89b7 0x1e7c0a688aa8b3f 0x22922d7c8070fae 0x200c3e9879b029a) (w 0x1d0435e85af140e 0x1c322d7c5c10e7a 0x11541f846df8aca 0x115e22b8ccc8e1b)))))) (q (q (q (q (q (w 0x115a38fc00f0e6d 0x1cde09d8079181e 0x9723abc24d154d 0xc34449479191ea) (w 0x338c2f747c590f2 0x16e428b82968fa3 0xeaa28bc7210876 0x23d6197833106ca)) (q (w 0x9f2074c10101d1 0x1b4447a49bb8552 0x12dc26c48f585a6 0x2796076803093b3) (w 0x97c0b980a10389 0x159443141738db2 0x240421b41c590c2 0x1c4c4b389f70882))) (q (q (w 0x27e622b849e9203 0x5ec0aac1550339 0x1c044cb886094b7 0x28242e0873f134a) (w 0x2afc5074a098b5e 0x1c6438d86370c66 0x24cc2b68ab30a7e 0x1d2430f873d0d7a)) (q (w 0x1d144798971010e 0x1bf426782eb06da 0x21e0d885c10e7e 0x1f5c3cf889f107a) (w 0x16bc2ea8a09100e 0xb822d7c9ed0b0a 0x14ec26542e18716 0xc4c26e471985ee)))) (q (q (q (w 0x1772504c0090376 0x22f4316844f18ba 0xf443864a0f890a 0xace11e82b28e1b) (w 0x53254bc459155d 0x26f43a087c70fee 0x1b9a553c73f0dfa 0x18ac35d8a09164a)) (q (w 0x23cc4b388ef0c5a 0x1c643a689bd0e8a 0x283c256873f0dfa 0x26f44b3893b0652) (w 0x2624256871900ee 0x1af439f86fd0e9a 0xac26e4a098e7a 0x282455344dd805a))) (q (q (w 0x12b43a288f309ba 0x14142c28b53010e 0x1cfc37e89bd12e2 0x12b43a288f309ba) (w 0x14ec62b8b44810f 0x17724dec9670dfa 0x1cfc4b382b50ff2 0xb6a15ac7490c3e)) (q (w 0x132a3fcc08d0116 0x15bc5334a0986de 0x21c2d741bf837e 0x14a2043c5bf0a02) (w 0xf5407bc41301ee 0x90c0b882da8a53 0x18b44c48683117a 0x259c4778b8f0c66))))) (q (q (q (q (w 0x1d2430f873f137a 0x170439e86bd00ee 0x1fa43db877f0b0a 0x21e0438843106a) (w 0x21fc17b844d0b3d 0x276c57a8b9a8b3f 0x88c0ed8107020a 0x8e416d85ef032e)) (q (w 0x18b4507865f0d76 0x120c24283bd0b3e 0x1e6c3e988031116 0x1af43a289711276) (w 0x23bc3a4861f0e7a 0x1cfc4b38b8f10fe 0x1af462c860c820b 0x2624566873d119a))) (q (q (w 0xff4294884f0bde 0x11dc194841b020a 0x233435e87d31006 0x20ec45285bf0e7a) (w 0x16bc54b8501010e 0x3c37c40879272 0x1406010870c820b 0x5745f34529810e)) (q (w 0x16743bb845d0952 0x21c29485450b36 0x22e45c740878b5e 0xb1c38f415d8e9a) (w 0xc4426c445d8592 0x1a240a644d98ada 0x1e9c2cdc2510a53 0x1cda2cfc80f0fbe)))) (q (q (q (w 0xac42cf45af849a 0x21c42081b11162 0x167a341ca970b3f 0x1a24570459f932e) (w 0x15942f787630e9b 0x219c42088a31152 0x21e04386830b3e 0x93439b8c07001d)) (q (w 0x145c0af84a48b3f 0x183228bc13308ae 0xec199468382ea 0xf9c0648a1c8e6f) (w 0x16c447348b987de 0xe242f048e792da 0xf441f84389871e 0x287614e82d4941f))) (q (q (w 0xb72312c6250e6d 0x283a16ec08b011a 0x13044e1473788be 0x299e1de8848941f) (w 0x20240ac8c99184d 0x1dbc04885e30eba 0xd1c21d475d88be 0x2a9e1158292952f)) (q (w 0x178a4e7c9cf099d 0x2fec44948099012 0x2fec4434aaf911e 0x264c4574ad99106) (w 0x154378845295bf 0x1bc64a687d088a7 0x275c38b87650bdd 0x2c1e2a385ea95eb))))))) (q (q (q (q (q (q (w 0x13f2587c0d117cd 0x12b45154087810e 0x19fc0fb825089fb 0x2940d1821f0016) (w 0x26dc1718cd904fa 0x295c31e869f1362 0x17bc3b187610d12 0x12b43ef87a710ce)) (q (w 0x31cc2f240a58abe 0x7b43ab41a388c6 0x219c14e80a4843f 0x11941f185e6814b) (w 0x30407f42e38a8e 0x1196077803088c7 0x2cc628e85b70531 0x16d409d8a770ead))) (q (q (w 0x21ac406886c94ef 0x2ce6570883c901b 0x21525cdcae11069 0xdcc21f4ba591d2) (w 0x301e0268860978f 0x228a0bdc17b1979 0x32ec3734ba5974a 0x305e0078c2e9817)) (q (w 0x4860bf81890241 0x1d4a613c29d0c81 0x12d42ad475386ae 0x30a632f81968ab7) (w 0x2452504c36b1411 0xb5416b821902da 0x564034416d8286 0x214c474883e8433)))) (q (q (q (w 0x2d0e5a18890922b 0x2a5a231c0c908c5 0x1c5c36c855b024a 0x1c5e2d986350d4a) (w 0x56e21b815b087d 0x220254bc15108a5 0x15944394c2f8aca 0x27b43858672986f)) (q (w 0x315e2b2888c9883 0x24dc2088ad502b5 0x2a5c1f5415b87aa 0x43c0bd83f4926f) (w 0x43e1e8845512aa 0x29020bdc2f51969 0x20da49bc93b126e 0x14a45704a979782))) (q (q (w 0x1e3c3fb87c7106a 0x31a652888369783 0x1d541d2849d13e5 0x31a41de863d1252) (w 0xa8c25685ff05ea 0x203457b449d9782 0x12b427d849d1066 0x166e158859a893b)) (q (w 0x1e1c3f887bf16b6 0x13ec0ad849d101b 0x29a4384449d810e 0x1276087849c95ef) (w 0x224c1de8a8714c1 0x12b427d887902b6 0x43c24e8887010e 0x21842948700821f))))) (q (q (q (q (w 0x229440187d30f36 0x1a4c474410f821e 0x2fec41f88531816 0x14d42998936893b) (w 0xbd4546891b0e12 0x153c2804529877a 0xe061c085568a9f 0x336a48dc55f115d)) (q (w 0x14a249bc33717f6 0x22bc43c88931236 0x24da294c7ab1026 0x43c0d24bc1821e) (w 0x20ea087cbc110c2 0x9040da4bc191b6 0x197632e83e6836b 0x2fb2605c29d1205))) (q (q (w 0x43e043810f0bf6 0x2fb641b8c911119 0x21944508b271229 0x15645fc4915907e) (w 0xbd454689290996 0xef4256863511da 0x31a61de8af097f3 0x31c5e1cbc30299)) (q (w 0x326631e814c9927 0x9fa60acc1511d1 0x2fe2309cb910c26 0x43c2e64b7396e6) (w 0x20c5fb4bf98bfe 0x129c24f8161033a 0x308a5fbc5ff076e 0x325424f8119067e)))) (q (q (q (w 0x67208cc5ff076e 0x129c24f816102fa 0x7c43841618232 0xcfe445883b104a) (w 0x2fe456ccad910fd 0x24de5fc89369847 0x2094151c2a31925 0x24dc3cd87d31006)) (q (w 0x12b424e4c239846 0x308c087880517f2 0x187c502883a893b 0x22842988c4f0eb6) (w 0x2fe45b18bf9093a 0x2f6c4c48682893b 0x200c3e985f1180e 0x1d3c35e83831142))) (q (q (w 0x24dc4508531189e 0x12741fe8bf90836 0x2fda24ecbf916c6 0x4662ff85d30232) (w 0x1a0e1de84ad16e5 0x22942ff811910f2 0x2bbc56f41199126 0x2294256810f0232)) (q (w 0x12744438893077a 0xedc0b085d28233 0x1c2c4db41618bfe 0x56a49bc8af1236) (w 0x2294087893702c2 0xf5420883050826 0x1a5a08cc49d0232 0x55421d415b9702)))))) (q (q (q (q (q (w 0xf245114155894a 0x21cc528883c82c3 0x17bc59486d8893b 0x43c4a28118894b) (w 0x15e10980568233 0xb82058c40b0161 0x7343d042e186be 0x102e1e78c1e86bf)) (q (w 0x8ba146c5b50519 0x59463e422f831a 0x11865ab846082cb 0x2db23d0c5b70fb9) (w 0x120c02d43118622 0x145e031851680b7 0x80249bc08d1291 0x4ec2cf42018056))) (q (q (w 0xa462db82908b3f 0x97c07380e5193d 0x1e8612687a09293 0x324a1cac5fb0729) (w 0x6cc4844a058562 0xc4445e4a238a6a 0x17bc2f8856f090a 0x203c3d3853d0c5a)) (q (w 0x18f43b188a30fbe 0x176c4b9836f11de 0x22441de861d0e9e 0x464433829d110a) (w 0x228c25681191162 0x25dc43b43118232 0x1a0e22c85fd0d06 0x219c45185270e2d)))) (q (q (q (w 0x22b238bc8ad08b2 0x43c3418717014a 0x224444283bd1146 0x228c25683110232) (w 0x8dc58840a58232 0x27c45708816821f 0x3c3994311853a 0x2b844b188e88d07)) (q (w 0x1cce00787428e2f 0x184a4b1c9c9107d 0xdbc3b089670d3e 0xa742d08b850be2) (w 0x184e3fb878f110e 0x17fc27d83b7044d 0x18bc0d0860a844f 0xf845c8827d04ae))) (q (q (w 0x259c34f83c30782 0x1d8c3b086890c7a 0xa74226844f0be2 0x1e4c3e588930b42) (w 0x106c3098c690ff6 0x20d2588c0a508ee 0x30dc2f949319262 0x1b9c32187610126)) (q (w 0x1d8a594c3bd0c7e 0x315c17a85f70516 0x24c460c8b2910da 0xafc0af85250a82) (w 0x11642f385e30426 0x11dc58881a50bf6 0x29bc461428b814a 0x32fc43482270a4a))))) (q (q (q (q (w 0x1b8c541422790d2 0x89c42c89318126 0x13640858b66844f 0x295c35e84cb1446) (w 0x162c394872514fa 0x12a443283a50abe 0x1fc43c387bf1832 0x2daa392c5250bf6)) (q (w 0x149442d8541038a 0x7144e88864838b 0x216404986e511e6 0xafc0a0815f0e4a) (w 0x17ec2f185e70426 0x85c42d822708b2 0x11dc145885d1872 0x716052848b091a))) (q (q (w 0x71443f8c691115 0x9720e2c0a508ee 0x249404942018402 0x18cc33f81fa8127) (w 0x259c34f8b911376 0x17c4226844f0ec2 0x229410b85a1170a 0x12b43cd88031542)) (q (w 0x123423b841b0c26 0x2444f642278916 0x89c22c85fb034a 0x89c2568860844f) (w 0xea2052c0a5038a 0x215a0e2c5910a66 0x310443540b38166 0x89e43d887f185e)))) (q (q (q (w 0x178a145c2491381 0x13045d541a38346 0x168660289c8857f 0x1adc02a82af1869) (w 0x133c4db82df05f2 0x9042568a7d14ae 0x157c2d085350a66 0x21242ca825c85bf)) (q (w 0x8061008c988b2b 0x18ac01e81ad03b9 0xc3c4ec41ad8c46 0x7ce60781f2861f) (w 0xe062ab838111f9 0x220c440833b1069 0x124c19184148aaf 0x124e1ea8b7901e6))) (q (q (w 0x184e018803304d5 0x68a319c9ab04d5 0x84c1c042e385c6 0xb1610982c48703) (w 0x1b9616382c90469 0x20ba392cad1087d 0x23f642888531922 0x274644f80d51079)) (q (w 0x1f3450c87b701fd 0x14642938a49099a 0x1cac3b1868914fa 0x1da430f87f90eca) (w 0x1fd43b089d10f0a 0x146667188fd13da 0x22ac4578c911085 0x10fc1ad843891fb))))))))) (q (q (q (q (q (q (q (q (w 0x20c406a884486b7 0x17bc4f98a1093a3 0x104c56a872493b3 0x2d5a392c3d50822) (w 0xbd46574a1181f2 0x1052541c88710f2 0x3544234ad181de 0x2c464388c371066)) (q (w 0x2292553caa7052d 0xb3c1364b2996be 0x9c43198b0a84db 0x1d9c416463381e6) (w 0x1f5c40388d896bf 0xdec24f48d98f3e 0x116451a81a318e6 0x16bc03d41a38bf6))) (q (q (w 0x22925b3c2c916c7 0x2cc42745298a52 0xa6c05c8a3e8167 0x2dce57785ee96db) (w 0x18225bccabf05ad 0x1d8452b89671186 0x182667185ef0ec6 0x16bc21f83570dc9)) (q (w 0x2012372c2450276 0x18142f74b8189fe 0x68c46886e4970b 0x182666586089757) (w 0x17725d5cbab0346 0x2e405b80d91536 0x29dc54dc29b147e 0x4ec03c85bb0882)))) (q (q (q (w 0x2b642948245049a 0x182405988d10836 0x1c82304c1a31756 0x329c455472188ae) (w 0x234644988a510f2 0x29de4128bfb1051 0x212a557caaf1115 0x18143fa4a6794ce)) (q (w 0x2eae34282508feb 0x22825fbc5fb05c5 0x259c31e84ad118a 0x2abc3b18761077a) (w 0x2b642948ad90be2 0x182423b8bf70836 0x2fe627f85cc8a53 0x1fd44684c058bf6))) (q (q (w 0x11dc2948c051996 0x14a62de80a50c12 0x1b0a058c0b103e1 0x211c0a6830d05ea) (w 0x213c3f687bb0f06 0x182642588571092 0x1a0c39989311541 0x2e0c39a46c38e96)) (q (w 0x4140698aa08f77 0x1fb648f852881a7 0x1d2c341801f0e65 0x1b0a00fc731020a) (w 0x1b0e23b848b091a 0x2d9c3fac0fd1381 0x16bc2ff824915f2 0x24c63618b6291a3))))) (q (q (q (q (w 0x1fba28bc5170eed 0x1eee0828aa10f76 0x299c1de8a1f1115 0x1bec600890d152e) (w 0xe8c182817b05ea 0x127c4f684310f76 0x15541628acf052a 0x149428b8b11044e)) (q (w 0x1b0c2d785ff0b56 0xbd449449c19506 0x1a0c3998aa1095a 0x27041d283b10e96) (w 0x83c10482948e67 0xbd465b86da852b 0x2c44113849f0882 0x168c1078209133a))) (q (q (w 0x24c439980950422 0x1fb42ff88d11506 0x168e29489970d86 0x1b6e1248af90fe9) (w 0x24344a38a4109b5 0xbd40bd86fb0e06 0x34c2ba8b11044e 0x127c22086db1506)) (q (w 0x168c2ac859716c6 0x1b0c3f685ff0b5e 0xe8a069c529132e 0xa5c2508431064a) (w 0x2b3c1628325833a 0x2be412485170aaa 0xec44cb8b670bfe 0x18c1048324858b)))) (q (q (q (w 0xb142d58095041e 0x2be45b3801f0762 0x1ea162c5ff0492 0xef464c432580f2) (w 0x21b43e187f30f16 0xa345b682968747 0x7b4218c51d0b6e 0x1d8c4ec449f9506)) (q (w 0x89c17a8cb70eaa 0x110422b849f1622 0x62409c859d064a 0xb1454180d305a2) (w 0x14a44cb86c30fda 0xb14168817f094e 0x34c29486c30bfe 0x55422d8a0c858b))) (q (q (w 0x2be45b3801f0736 0x1fb416285970bfe 0x129a0aac5290d86 0x165c0aa82d102fe) (w 0x1fb42ff80d3058a 0xd12069c5290d86 0x89c0aac2f5196e 0x29f40bd417f9622)) (q (w 0xb162608aa282f7 0xc9606985af00f9 0x69c292851702fd 0x110454d417f858e) (w 0x16dc09d80790eae 0xd1628e8cd500fa 0x1fe43cf87d70299 0x5ec0aa86ad0a56)))))) (q (q (q (q (q (w 0x18241a28b11044e 0x2a0c0bf83a50b3a 0x1fb419282c70456 0x34c29489970bfe) (w 0x9bc011829882ab 0x1f2011c24915f2 0x5fe3bb8133193a 0x7bc0bf8a2f1661)) (q (w 0x17c40bd876282ff 0xc965418b11044e 0x8543f0833f10fd 0x283c3e0826f036e) (w 0x17fc1248af90162 0x5fc19284770a52 0x11dc0698529132e 0x26142f8417f82aa))) (q (q (w 0xcfe3ab807c864b 0xd1629285db0536 0x90c0b781d504c1 0x18b432f8681032e) (w 0x14f43fc82d505ae 0x29f41d1890b089e 0x1da430f87630d2a 0x1d844b385dd06de)) (q (w 0x21fa0eac3250be2 0x4040ea42438b2a 0x173c3ab82730536 0x85c28e84ab00fa) (w 0x7540bd8b1083ab 0x69c1d286090486 0x1a544b386f7068a 0x17c43b1876114fa)))) (q (q (q (w 0xb1c1158a83123e 0x16140aa847702fe 0x34c29489970bfe 0x5ec3b185ee82ab) (w 0x8c5418b11044e 0x15dc11682330462 0x265c2ff81550ab2 0x16f405280d30a52)) (q (w 0x34e2468b668047 0x99a0aac3ad0941 0x5ee124827103a2 0x68c17180b10589) (w 0x3f414540b18bf6 0x34c11a848b0b5e 0x2282058c17b0162 0x34e47e82911782))) (q (q (w 0x17ec13480ed0489 0x3b61248af904e2 0xaf463983b30301 0x5ee2fd84590bce) (w 0x9240f78a2f0531 0x6dc11480d282ff 0x9240f8826f1546 0x3f2069c17f1996)) (q (w 0x5fc67180d3057e 0x2c404080ed02f6 0x3c3dd40b18046 0x68c171848b091a) (w 0x16bc12240d38bf6 0x11dc28c8cc681db 0x2c42fd81a305c6 0x17c44c08a6481fb))))) (q (q (q (q (w 0x11dc076417f9192 0x2c605880fd02fe 0x229445785a11085 0x1b9207ecb8501db) (w 0x338c07e417f8f32 0x122c0bf80fd9996 0xb2457c85fb046a 0x8d20d3c0b1058e)) (q (w 0x3f416482c702fe 0x69c0bd82350916 0x2c401182c9058e 0x5fe292843082f7) (w 0xa452087f908c5 0x1a2430f87ad04a2 0x1d6c54f82b10dae 0x7b40bf85d90eaa))) (q (q (w 0x160c117844108ae 0xb4404181390312 0x1f6c3d18c9882ff 0x331425585311016) (w 0x6c441d41898a4a 0x1a2431e8251095a 0x62446182b10eaa 0x232455783bd02fe)) (q (w 0x5ec5fb80b315b2 0x335421e417f8162 0x34c639828506ea 0x17ec22c85e70bc6) (w 0x2c40bd817f01fa 0x210c19d88aa8163 0x314c05840d3915e 0x29dc41640238046)))) (q (q (q (w 0x16f401180a48163 0x4ec0d182448047 0xf542088ad5087e 0x29601184890232) (w 0x1a4c4d289f10161 0x167c553825f0536 0x2cc126813b01de 0xf5437282450502)) (q (w 0x283c01a40b181b2 0x2b6405283190162 0x68c1ea84130822 0x29601184890232) (w 0xc8c52d83b1094d 0x2b5421f85ff0926 0x12241ea841118a6 0x129c1d883228163))) (q (q (w 0x173c05887250226 0x104c20885ff18a6 0x8c052848907aa 0x296186895c8047) (w 0x2c62778b3509d5 0x21ca07ec55d1101 0xd427741139692 0xf644e141198066)) (q (w 0x5fe2ae8af482f7 0x2c44d5830309d9 0x69e1ec87dc8313 0x4ec03c8bc711fd) (w 0x7564e1807a83a3 0x41460b88db0021 0x1dc42ac857f0686 0x3c02b80f083e3))))))) (q (q (q (q (q (q (w 0x7540f88079043e 0x15e01181a30e42 0x1be42ac8531012d 0xf643b880110e72) (w 0x15e0d1802300ae 0x1d8a04bc3350941 0x7443ee41d595a6 0x8c0d3802300ae)) (q (w 0x2934089405780ae 0x151428e41138aae 0x248402b41a783da 0x115c21b40578046) (w 0xd5c2be87530f32 0xbd40d8883283e3 0x1d5453e82870226 0x155c66580d30bb2))) (q (q (w 0x7c43d085ba8227 0x7c601180570f32 0x21d207ec0fd1105 0x87e414883f003a) (w 0x27e2113c8831976 0xec42d685a50422 0x7c427a85ff0af2 0x174202bc02300ae)) (q (w 0x44a0f8c4f104ca 0xe6c1cb81f109f2 0x1e421f82d10882 0x21403f813b0b5e) (w 0x15c25f85b50106 0x412089c1a30046 0x4fc48087271492 0x1f403d80110e72)))) (q (q (q (w 0x16d408981d11576 0x15c25f81a31996 0x15e01189210046 0x268c3cc8aa3039d) (w 0x44e02b8023010a 0x17320d1c4970b99 0x7cc14c41d18936 0x7ce19280d283e3)) (q (w 0x34c5378ccb1185 0x236a108c05708ee 0x4140088559182e 0x12340078a750686) (w 0x10d41c0833e845b 0x3c42bf81ef0a46 0x44c02b8211045a 0x335411642118046))) (q (q (w 0x84408980570046 0x8c0bd87dc8227 0x32ec201417b97ee 0x5ec0894211911e) (w 0x7c2089c0231242 0x206040807b049a 0x2aec37c81b50021 0x31cc47d89e682f7)) (q (w 0x7ca0dac5fb08b2 0x11dc14d81b51996 0x15c0118113097e 0x5ec09d800f154e) (w 0x8c08985b708ee 0x8a0bdc0570916 0x5ee0bd81b59242 0x10542e881150081))))) (q (q (q (q (w 0x4562da831d0682 0x2020f8c1cd09e1 0x12fc0bd8139031a 0x15e01180570226) (w 0x46427884bf0b01 0xce01a803300fa 0x704071899f143d 0x3439b4113861a)) (q (w 0x861448020801b 0xfda08cc70110c1 0x6c457b417b819a 0x21a20f9c4ad143e) (w 0x22c2116c84317e2 0x210a118c8a90a56 0x234c2f3423385d6 0x90e55a8bea846b))) (q (q (w 0x2182133c8110b7d 0x152456242858db2 0x584373428b88be 0x1a4145813c82c3) (w 0xa2e5a987e8827b 0x90e2f382430bc5 0x28ea148c9fd10e9 0x218c42c8b5b095e)) (q (w 0xb1614f862c857f 0x1ff4316829f05a9 0xbd443b429f8ff2 0xb8e17a89da85a3) (w 0x1f2a18cc2031455 0xcd6016802915ba 0x16342c58c610ff9 0x97a19fcbdd12f6)))) (q (q (q (w 0xd06317860b01ca 0x9721a2c69f0db1 0xb6a1bac6e713a6 0xe0612081bd1746) (w 0x1cd21a7c537069d 0xe943104397801e 0xe8e16888848737 0x46c2c883850701)) (q (w 0x5be0b7825e875b 0x25da1d9c55d13ad 0x1a540a644318bfa 0x1d6a21fc8eb086b) (w 0xac44f9814d14e2 0x178c1bd84a888af 0x18bc4cc845086f7 0x285c50482b90dce))) (q (q (w 0x28cc4b384af13ee 0x116e37e8a4d0356 0x2222249c0bb04a9 0x2f0a24dc3bf077a) (w 0xaec3be449f8562 0x17ec253c5e50bc6 0x179c2a4877c89b7 0xa3e299828e8a2f)) (q (w 0x24120bdc3d302f5 0x323c0548519969a 0xbf2054c3cf07ee 0x14a607d83f508e2) (w 0x20c0c583231279 0x1462294c3cf0a52 0x97c4294519879e 0x2a429485188a6f)))))) (q (q (q (q (q (w 0x18ac13184ca8a53 0x152652e85f08a8b 0xa4a11ac4690469 0x3ea2aacc0f167a) (w 0x20e28c83230106 0x21e207dc49b156d 0x1ee4444432385ea 0x227429588968aaf)) (q (w 0x160e54884f08b03 0x3ee07d849b10f5 0x167631c89250bdd 0x1ef2150c2a10589) (w 0xdf41fa42c595a6 0x168e1df84c28b3f 0x2f3c12a84b111ad 0x1a2431e82ad055e))) (q (q (w 0x1d8c61a81b914fa 0x9040d885f1131e 0x103c0c580b08b5b 0x62e23b85488163) (w 0x16be03181ed18a1 0xfd2277cb1509dd 0x66c08e460988d2 0x13ec60d411d81a2)) (q (w 0x1a063ec83428c43 0x9b2361c3cf0f19 0x9b600786130492 0x9b2309c4690121) (w 0x188434146db84e2 0xff4310801e8dcb 0x3c36d8035005e 0x1e7427a84ee803f)))) (q (q (q (w 0x1a0a277c00f006a 0x20041df81050436 0x8c4c8800f0e86 0x31c00f874b09de) (w 0x3c3a186db0e62 0x5341a1401f8bfe 0x2b841378689031e 0x2d5c3ce86f5059e)) (q (w 0x3c37486a7004a 0x265c2cd8342831f 0x7c08281b1031e 0x3c37486a7004a) (w 0x63e1df861c803f 0x7c3f78c150209 0x20041df8aa1095a 0x1d0c48f84f50046))) (q (q (w 0x1e4450f42cf801e 0x7c3f781050382 0x1d2c4d48aa1061a 0x12b400782cf0d86) (w 0x7e2ff89a91542 0x1b92167c3c50da9 0x3c01a802f003e 0x2a8406a86f8803f)) (q (w 0x4fc5ab879d1232 0x356007801f0022 0x14941c680c10a89 0x110c39c85fb0bc6) (w 0xf9c1f58445088e 0x1ba4353802505ea 0x20041dd86c30e86 0x29f4007878d07aa))))) (q (q (q (q (w 0x187c3b186890dae 0x105c23b85f50ed2 0x4409f803516ae 0x354341800f003e) (w 0xcc4a2824489df 0x13ba019c00f003e 0x1b5c06a8683148e 0x1b0c3a185f50ec6)) (q (w 0x2d5c20b84770776 0x443c6813f006a 0x1ce206ac00f003e 0x2cfc1f4829b127e) (w 0x1b5c30f85cb05aa 0x1d8c3b480330482 0x1cc42f98105018e 0x35439d826b0c66))) (q (q (w 0xeec36187430f3a 0x2d5c20b84770b72 0x7c008813f006a 0x2a22019c00f0f1a) (w 0x1a3206ac3c508f6 0x37405d8bef014e 0x5e2053c3c50256 0x64c23e80e1068a)) (q (w 0x284c47540bb8252 0x8920bcc0330e96 0x34340422580ae 0x7c0828011044a) (w 0xeb42014225801e 0x39c371872b0c3e 0x16743b187650ed2 0xf1423d8c3b1822)))) (q (q (q (w 0x4fc0bc82251002 0xcc3a586e9004a 0x3c00f80110482 0x27fc3a14179820a) (w 0xa6c2f383950882 0x187c59f82d50e72 0x9043b187690dae 0x17bc39d82710022)) (q (w 0x9b409f82710e62 0x4408281790e76 0xcc3a5800f003e 0x17bc5808b3e8067) (w 0x440828241027e 0x17ec1a1800f003e 0xf8c28b401f8066 0x7c2df871e8067))) (q (q (w 0x5e655d8770827f 0x89600784bf0ee1 0x105a019c033094d 0x23d2122c03516ae) (w 0x3c122426d8072 0x8f416d424588ee 0x317c5ea81970c56 0x1d14362873f1276)) (q (w 0x8f62e487490c3e 0xd540a6813d0e71 0x11541e88437023a 0x1cc411e874312aa) (w 0xbc3538b5704da 0x11dc3a286c50e82 0xe5c61d86ed0c6e 0x12143188661140e)))))))) (q (q (q (q (q (q (q (w 0x17c43ba82450e96 0x262400780250dd2 0x1cf435e85ef0ade 0x7c38f81050b92) (w 0x1a0c1db89e2823b 0x21c66b802f023a 0x9143a58c3b0dda 0x1cf435e87750be2)) (q (w 0x7c007871f0b92 0x306c341411d89aa 0x1bb4043811d061a 0x335c122874b1876) (w 0xd401787750be2 0x172439e86bd09aa 0xbe007801f0e3e 0x1d7436e82f50e85))) (q (q (w 0x1d2c61d86ed0bfa 0x1a0c2f8847708c2 0x15742788cd709ee 0xd41cb85ef0ab2) (w 0x7c09f873d0d7a 0x3c3ce802f1542 0xbc1128aa0810f 0x1cf435e8a91010e)) (q (w 0x12bc4b64087827e 0x335c31584f70d06 0x1a9c0128b2b18b6 0xacc39f86fd0dd2) (w 0x41415a87490c3e 0x1d2c242803509e2 0x11dc2f7855908c2 0x1e740178aa10be2)))) (q (q (q (w 0x16fc39e86bd001e 0x7c38f80870686 0x1af42f7855902f2 0x1c7c00785bf0e7a) (w 0x3e0178aa1003e 0x7a012c52710e5 0x7e03f807d00f6 0x147c2d583b106b1)) (q (w 0x17ec2cb85cc805f 0x296c0be828c810f 0x7c5d38a8f0332 0x2e44b78252803f) (w 0x21c007829b003e 0x82c01785750aee 0x11642f2877d041e 0x17ec2a0809108da))) (q (q (w 0x7c1ac8520803f 0x83c105802f0aea 0x11b422c85e50efa 0x7e2fd85410122) (w 0x2594043817d151d 0x11a41dd80fb0922 0x15d4007801f08b2 0x83c105802f0aee)) (q (w 0x11b43be84590bca 0x7e2fd80910a82 0x2ba043cae11071 0x41614e82510622) (w 0x4762f3846f0f49 0x1b7a09ec4ad031d 0xb9c491413f88f6 0x11a430483f10172))))) (q (q (q (q (w 0x13d40d241798362 0x63e359874e82fb 0x184128814f0195 0x30ea065c1ab000e) (w 0x18e20ccc47b137e 0x97a112cc3b124a 0x1af446685f10802 0x91625f8b7a847b)) (q (w 0x2272136c31b1461 0x1f9420c428d88f6 0x15ec2bc800e8567 0x1d9c48b8b988623) (w 0x16921a1c0c70362 0x3a1a2c543076a 0x1ee03d807f00fa 0x22b203ec3c50331))) (q (q (w 0x63454a407f8aba 0xd661ec807a8333 0xd427981991355 0x105405884108333) (w 0xe5e25b8b168163 0x292c1d6c9b90819 0x1e603c807a8763 0x182a067c0cf00f5)) (q (w 0xdcc0c143d997fa 0x10062af843286e7 0x21c2201caad0525 0x106643a887917f6) (w 0x31cc2fc84711315 0x426163810888c3 0x1ea12cc2b104b1 0x15f456b43d787ae)))) (q (q (q (w 0x272434888e888db 0x181c176862c88df 0x12b425981c885db 0x12de2fd8af888fb) (w 0x13be2ba8577001d 0x1a8a126c24d00f5 0xdc19e45178cb6 0xa0c28b842a8a87)) (q (w 0x151661d888e8a2f 0x2eba2bac52b1079 0x120417045779936 0x79c33f86cd00e6) (w 0xe8405841e78716 0x2c627c831d1182 0x462170ca6d105d 0x22521c5c6891766))) (q (q (w 0xc22bdc88b08f6 0x2dc03d403181ea 0x20cc5b78836816f 0x17e42e640f5907a) (w 0x16964c1882e8b2f 0x11862fc84610edd 0x1dbc23488090c11 0x9cc2fc85ce8b73)) (q (w 0x17e43ae80228be7 0x21fa2fac59709ea 0x1a0642d883518ea 0x21644198c7510e1) (w 0x1a4663b885c8d07 0x241c11083f31179 0x4ac13e8a51134e 0xa1414e86850252)))))) (q (q (q (q (q (w 0x1f4c44a883b0232 0xee4052879b1006 0x13ec341868105ea 0x1d8c2fb86a10d22) (w 0x13d42fa80fb0716 0x18d207dc9970b2e 0x217a142c8f3095a 0x269414283c5010e)) (q (w 0xf1405242858e12 0xc342568a1f1072 0x17d407d8461050a 0x21341e28c74814b) (w 0x17d4052882f108a 0x3212052c0fb08c2 0x2442a085210882 0x9f425589ed03be))) (q (q (w 0x1a141c186b30c3a 0x225408c83c5053a 0x17d42fc80a510c2 0x3ec230859709ea) (w 0x20dc38b888a814b 0x13d4052885d1096 0x29607d84610b2e 0x21c416183c51885)) (q (w 0x13d4052886d10de 0x2962fa859709f6 0x14944d28a430bc9 0x70412e846f0d26) (w 0x20cc42388710362 0x76419580ea81f7 0x12b40e08a1f0362 0x23cc4b886930dfa)))) (q (q (q (w 0x7c41e42858d2e 0x12b414285f70aca 0x2722161c6950ec6 0xb0c41782e114d6) (w 0x165c27a84fb01f6 0x1a4c4d286fd0bf2 0x295c5e484148587 0x2ae448e87630776)) (q (w 0x36400f883d0aca 0x296052825f11d2 0x118422086ff0b29 0x213425685f91316) (w 0xb8641781b10bea 0x29417085a51089 0x165c27a84fb01f6 0x29616184ad0bf2))) (q (q (w 0x183c139864d01d1 0xff4636825f0b9e 0x265c4c1886081d3 0x165c27a80a51076) (w 0x21340898894814b 0xf1443788391046 0xa1447440fb8b62 0x212c41b888b0227)) (q (w 0x3ec29482c390da 0x165c27d84f50bea 0xfdc2388bae81f7 0x241449e811107ea) (w 0x17e42e780a508ee 0xffc0f942e18b2e 0x29441c884d112a 0x3ec17082c3078a))))) (q (q (q (q (w 0x17d42cb84fb09ea 0x5e444540fb8776 0x22520f9c3bb106e 0x7cc1e2883902f2) (w 0xeec2fa859709ea 0x1dbc55582fc82f3 0x2be4054846103e7 0x17e42cb84f509f6)) (q (w 0x208a07dc0fb02f2 0x20d20bcc81f077e 0x21aa195c839077e 0x21fa1ffc86f077e) (w 0x1b62237c895077e 0x2bcc29684b915fa 0x30bc47688f30706 0x7c34586851102))) (q (q (w 0x265c42d810513be 0x1fdc3e3887d0796 0x13d423785b10f1e 0x3ec19585f915f2) (w 0x1d9a082c5970bea 0x6c4082890b122e 0x13ec1ff832b0b62 0x17e457c81790b2e)) (q (w 0x1652082c5f501f6 0x21241958179850a 0x3ec23784fb07fe 0x4142cb84f50bea) (w 0xefc089884c8707 0xffc23781050706 0x13ec27a80fb0656 0x225207dc5f50b2e)))) (q (q (q (w 0x41641c884d0226 0x1274184834d05c9 0xee414e8173003e 0x1a6c352899704ba) (w 0x1fa423f85b30c7e 0x3ec27d81130efe 0x165c25682f509ea 0x265c63a83b8803f)) (q (w 0x3ec17a801f105e 0x414052859709ea 0x7e2cb84f50bea 0x2334258812b01d1) (w 0x1a8434289cf04fe 0xee41c58119053a 0xbd44cb81b10902 0x1e6c3e9884f1076))) (q (q (w 0x29407d85f9003e 0x165c27a85f5020a 0x265c23d8690803f 0x13d40528105003e) (w 0x7e07d85f50b2e 0x262c4a384411489 0x31d4075881b0e06 0x2be417a801d0362)) (q (w 0x3a607d85f9003e 0x3a440b80c7172d 0x7c57c82f5095a 0x2092074c0fb0bf2) (w 0x208a089c83b003a 0x44c0748839003a 0x3ec2fa859709ea 0x7e2fc801f15f2))))))) (q (q (q (q (q (w 0x13d407d89970d05 0x7e2cb84fb003e 0x13d427d80fb0d05 0x2d5440b40e98b2e) (w 0x17d42bd80a48227 0xb820b9c59709ea 0x5cc170c5f3079e 0x7c2cb84f510fe)) (q (w 0x20d40bc884882e7 0x7c2cb84fb10d6 0x11ec082417382e6 0x29427a85f50586) (w 0x5cc2cb84fb05c2 0x13d40b984610d06 0x29607d859709f6 0x27b409f8c751079))) (q (q (w 0xc342fc84690122 0x13d407d80e90d22 0x8e433241058b2e 0x76456d84b3120e) (w 0xa744b885b3014e 0xe40d8868b0d1e 0x1f4c41d88250e02 0x13d434881050f36)) (q (w 0x2be412d80fb0b2e 0x41607485f9014a 0x41441c8c751129 0x3ec2fa859709ea) (w 0x3ec2cb84f50d02 0x43c1984105803e 0x19b435f854115b6 0x2a0429c88630ab2)))) (q (q (q (w 0x1efc3f8847b027e 0x2d6c01c830d0f0e 0x21742568af91036 0x414418885f10c2) (w 0x165c27a85f901d2 0x265c05280fb0bea 0x1a040f980a881d3 0x3ec2cb84fb09ea)) (q (w 0x2940748af9003e 0xe5400fc9970bf2 0x3a61a58c70814b 0x179c0af8c890945) (w 0x3ee00f85fb0efa 0x13fa082cadf1149 0x63c214410f8bfe 0x5ce06383ac827f))) (q (q (w 0x5e608e829b1869 0x7c41f8b83114d 0x7ce0068056831f 0x17ec16642c38bf6) (w 0x17ec12142e18586 0x116400f82e100ae 0xb9606388148487 0x24f2058c0b11359)) (q (w 0x2ae45138477060a 0x4541eb80b08663 0x6340c4411589f2 0xc0c12581988313) (w 0xc7c58d818d0c66 0x1ecc01a41999166 0x6642db8632806b 0x22cc18f8035031a))))) (q (q (q (w 0xd61eb82711636 0x6661eb8cd1066d 0x166c2708945115d 0x1ec07781b1082a) (w 0x1f6c3d1883f0332 0x2b42077c3d71016 0x33440ccc07b09c2 0xd362328b588697)) (q (w 0x2eaa1c1c1b11451 0x2cda1c5c1b10c3a 0x6c42cd43959282 0xf142578382875b) (w 0x226429288a70707 0xee60f984db0066 0x8441e2800d1131 0x18ec185848307e6))) (q (q (w 0x282c072860b037a 0x101c29b8c6d04ba 0x1a1447688cd134e 0x22bc4478ae10d16) (w 0x202c42981b10b36 0xee443287a30fb6 0x166c4578afb10ea 0x1f6c3d1883f0362)) (w 0x2be4077888f1016 0x423 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18790686725),(2,3252519),(5,14942159955973048942596),(6,140754468692181),(7,13825851550),(8,16107323504),(9,1135039059975864412),(14,382851053202513945),(15,16980582641),(16,128107803115717),(17,136904634491092),(18,1053952271551668296),(23,5192893617573557370561997401620650),(24,12282224791),(25,140754468823227),(26,1121523315238166681),(29,145138219417609),(30,145140366901257),(31,145140367032329),(32,1245321),(33,1638537),(37,3448953),(38,172631714652186),(42,15089778950057228369924),(43,136903896236219),(44,8389492777),(45,227056735150159),(46,229254751756324),(47,208915598770221),(48,20669816852),(52,13691617436),(57,14942214005766452543494),(58,10920981438528873594905),(59,25636429871),(60,122060556427451),(61,146),(62,6107619398),(63,1117024657037189227),(64,1053946778959995034),(65,569517405693293017511102709909),(67,169339421147195),(72,1153060609002922204),(73,14130669882906021371977),(74,11879694508),(75,8191345271159337296032),(82,139104932765848),(83,3357699267572028088339),(84,8486470664937690136728),(87,14227767333),(88,75264192600716640524058825),(89,1135039062929227830),(90,208915598516284),(91,945853788618670228),(93,409875398806200345),(97,169328750338073),(101,762596454446109433381049729028),(103,14295474325),(105,138554573144188),(106,508963388849315913),(107,116558702772373),(111,13208364209366475989071),(116,17780270328602092265278209970992627716),(117,195719982514212),(118,9298240003512342528108),(119,9187559539625948291184),(120,1062978720179380399),(122,13208922716750010441768),(123,122060220809399),(125,76473745537560086150742173),(126,1080992567657357396),(127,25692219484141622464217094),(130,1720513612228640892),(132,8670811988391068295322),(133,210014103592991),(135,1157562009070125256),(137,12544470564000603119656),(138,1121523315238404297),(140,169340227240038),(141,21475229725),(142,140754468823228),(144,860288694569083016),(145,9150666053125849776186),(155,990912328840241306),(158,227056064094293),(159,14056842373115293614106),(166,1891580564046135300),(170,999920077448487072),(173,1400645875143065636),(174,68726389317673),(176,126044868703115032014143492),(178,8855437067760981745813),(179,118211594469525),(182,53171269989661964575387041703240310802),(183,170427993563167),(185,1715940183612497945),(188,1153060608598736932),(189,117111142949011),(190,136904835915835),(191,7584178250),(192,1153042464845824152),(193,119860459299015),(195,1414199006430838810),(196,8560329705974935437503),(197,14965727254),(199,9335174026254625857591),(203,1297054836638056472),(204,8597223194671573516441),(206,88521290514584),(207,195720317820963),(209,136904768741597),(210,1966139),(211,8892402629447102455981),(212,136355549495416),(214,64473561576999749137483089975401644036),(218,136905372688596),(223,196819493969961),(226,911225422852347127722418962480),(227,10846928735012546469922),(228,10847144907794660253730),(229,10847144912193109418018),(231,12215238823),(232,136904768741585),(233,544982289659494429),(234,25703186468),(236,162730472685576),(243,15786103801519406409080031750452805638),(245,544982289659494425),(248,8781695141206178586799),(249,1153060609539662011),(251,1342130966160039973),(253,1342132618984276011),(254,8121049170),(255,138554169589859),(256,767560607089197332190422155268),(257,21475205157),(264,9445854494003404415088),(266,8634040113377983004778),(268,112162871017627),(269,382851053202513940),(271,8855337958876459475026),(274,6107619350),(275,8855401042262497624176),(278,138550948364401),(279,120960977461407),(280,1135043461243666541),(281,1134975283939344482),(282,1153060607123562683),(286,227054990286903),(289,139104932937947),(290,1085496718383702182),(291,1080978823360118984),(294,1532083),(295,486426147178225700),(300,1387177410411397145),(305,1751954682080706564),(307,66527702081604),(310,8892402627248079364297),(314,63472726080060526395751056403349946372),(317,71032767728592055201939643),(320,1237141),(322,1400676113860452393),(323,195728774103108),(324,15906439365),(325,2424849),(326,1135026961187070039),(327,14315182367881767813124),(328,107603253283638882507440213),(330,855786745417277594),(335,65304815943805186527084440429212516356),(336,14499483149046451929092),(337,37782068075175815317340164),(338,169328750469161),(341,121510330073178),(345,7933045816480184459414),(346,25301065757),(351,8633977048684246507578),(352,16912982202),(353,139104932815035),(354,68726724984868),(357,131957100331114),(358,1153060607526346938),(359,50033617985561),(360,1117002666804420677),(361,15089787958356128956422),(366,21475328017),(367,8539174248719170976786720021938180),(368,139104932815061),(369,544982289659535380),(370,68726725189657),(373,66527702040617),(374,7971157823259966379557825250639876),(380,11953868503918762827842),(382,13691846853),(383,1053958868621443156),(384,66499000698574775524999317),(385,131404995747998),(391,1612349146651091011),(392,132507192058014),(393,12027664488512367419458),(394,12027736546106405347394),(395,12027736550504854511682),(396,1441218408460599341),(400,117661570236615),(401,1135017065582338117),(402,68726725263420),(403,544986138151632973),(405,119860995186728),(408,14094924879192491122791),(410,188030850342919),(411,16107651184),(412,8523251547150365376687),(413,7584178217),(415,500952138589626941808174621418806397075462),(416,421964591878044410241768450850870073016324),(417,46734143463449),(418,9445818464107142906061),(421,8597223188074168017049),(422,1040449725517078681),(423,1711436585461522509),(428,1794259),(429,8634076146023964197018),(431,8523364145387386757278),(432,12765570287405265166362),(441,121510666264775),(442,126041954748135061550940215),(445,1153060607593390240),(448,435580206586405830051904580896596254916614),(449,486447589735718953),(452,1477241706377764937),(453,53881573179433),(454,21477359661),(458,187473980850217),(459,229255087349827),(461,1657439569421631529),(463,20669898793),(465,1117009269243183173),(468,1513254010252525640),(469,1513271052884099148),(470,562972494483472388),(472,563009333156814868),(473,199019188805706),(491,1761491),(492,126045163778951071383207940),(493,68725584355413),(497,1139541013624758459),(498,1387159818225623076),(505,1540278906820091977),(512,1720437186975457367),(513,70729097265501269090730138),(514,1540278906819698713),(515,195717969240100),(517,999917329072120009),(518,1531292598890307604),(524,1135039062929375304),(526,210014304919631),(535,1058466323251134616),(536,1139543211775852745),(537,210014103625815),(538,1400688204662751236),(543,37782141844137711646064644),(552,230284051237417362433687814148),(553,307037240588836579333829165060),(555,37782326311587244834603012),(557,126035128862774859541823492),(558,9150512907099087233144),(561,3136257261247286870022),(562,14429659287),(566,8671010170416655884454),(567,1035947775290556499),(570,227054990278735),(572,544958097450631176),(574,1324112719359836199),(585,169327206801427),(588,1711436583985127484),(589,119861129420883),(591,562960949611380740),(594,7382458394),(595,140754468831419),(603,139104932520089),(604,1612349146650714147),(605,231454378991683),(609,1878069770264944722),(616,23892639749),(620,1612345298024849487),(621,139104932954299),(622,196819494387719),(623,13135613063733839470612),(631,132507192090782),(638,66527702081572),(640,129758010237141),(646,14647174186978827886626),(651,27808651527893741491011610),(652,1035946126091026582),(673,936859236700815369),(674,1720507013413077083),(675,139104127639708),(676,6308683798),(679,9298240005718681542869),(680,71939757254703061325463722),(682,9298014799895098245269),(683,8043744286523381202967),(685,13355951675504417628234),(691,3252551),(698,128651249950760),(699,1153049611067760800),(701,1035947775424774239),(704,1135035763588440154),(705,1720502616508121254),(717,562969745704402948),(718,60479247147030),(719,959382183109763220),(720,508967238280994857),(721,1878069770264993877),(726,2292145043632723589957199327182852),(727,9335124487216131694765),(729,28991832146),(732,1153060609002741970),(751,1711436585461579836),(752,1477227412391010374),(768,208915598811243),(769,14351864145614343290884),(770,25703719020),(771,14499438098204019703812),(772,139102516822164),(773,14647012050793696116740),(774,235235811468354868127023104006),(776,2523141),(777,1153060609002922197),(778,25636249679),(779,27985420380),(780,28253323305),(781,441404446367957062),(782,27716763730),(783,3547457),(784,1121528811856904328),(786,118486831746674119514849304),(787,3252489),(788,3318025),(789,14315015698961427202052),(790,14499483139698522718212),(791,14610163604140780027908),(792,14794640053176776130566),(793,75263565298804501731590297),(795,14351918195407746891782),(796,188022595969046),(797,14610172612439680614406),(798,28253634642),(799,28723396690),(800,8120664084),(801,3514711),(802,1531274456948449300),(803,3121262),(805,51509836397080758250284443574531653638),(807,162730741145638),(808,208915598811195),(809,3514649),(810,3219739),(812,139104395952316),(813,3514715),(814,441403346722111556),(817,3186983),(819,66527030706212),(820,3383390),(824,3449129),(825,13208364209366475923529),(826,1720503715952754772),(827,3547433),(828,3219755),(830,116554340130821),(835,2531625),(836,3449141),(839,3547445),(842,3449143),(846,508954592152248393),(847,3416379),(850,3547451),(856,3984938119419493163033),(858,3416411),(860,3187015),(862,3383679),(864,562997787881824281),(866,3481929),(867,23958790251),(869,3219787),(875,3449173),(876,21072666650),(880,1531274456545697812),(881,3449175),(883,27985199186),(885,139103053766828),(887,14499546182396724600850),(888,131957100691577),(894,3416421),(899,68725651243044),(901,2941038),(902,14698586308),(904,3383659),(905,3416427),(908,1603350193397997645),(917,3481969),(918,66528037658692),(919,1826937),(928,3449209),(934,28253315113),(936,544997684701659216),(940,1715922041267961876),(943,136904701452472),(947,169330495225881),(949,3137913),(950,1387208749177331766),(954,8121098343),(955,132507057873052),(956,101561870416186148748034056),(958,16980353196),(960,139103053717676),(962,229254751756307),(964,12617982821817884336153),(970,8389361705),(978,1153060608599883932),(980,20669898772),(984,68727060521001),(986,117112082825373),(994,9298122893429356421191),(996,131957099831405),(998,195720318378052),(1000,210022828949734),(1002,1135039055815106667),(1004,8389533737),(1011,990912328840634522),(1013,544986138285875268),(1020,2621457),(1022,2292105426830165765949484571869188),(1026,136904768413849),(1030,12483272762),(1113,968389381894627481),(1114,208915598811228),(1115,8120975442),(1116,56494056013015239330133498997078278148),(1117,4612194975768520573001),(1118,14462598659850004201478),(1119,1582191371073917402547305542893572),(1120,1040453574143393993),(1121,25502392428),(1122,25502392433),(1123,3375225),(1124,1135039062929227900),(1125,27984732180),(1126,3383607),(1127,66526292402201),(1129,9445872493556225515707),(1130,169328817528867),(1132,579387977797812130688010534940),(1134,175929444081696),(1135,1603420014131298372),(1136,14094708715207343521847),(1137,9187518998432739565704),(1138,129208120131762),(1139,13135613073079688339529),(1141,170430141227033),(1142,3481957),(1143,208915598581789),(1144,20670750756),(1145,3481959),(1147,66526158225433),(1148,3088741),(1149,140754468577483),(1150,1135039063197188206),(1153,210560503701529),(1154,122060220833942),(1155,1769969080590188548),(1156,195720318345252),(1157,1603335349118509092),(1159,25636331551),(1160,31133455732197361558257684),(1161,169333179768868),(1162,1080990366889853040),(1165,1135039055815106663),(1166,60479716966482),(1168,16712081639),(1170,3137879),(1171,169332106354748),(1173,186923084324869),(1174,27716886635),(1175,85772108750997),(1177,991342),(1178,3088478),(1179,1765621063938744326),(1180,991326),(1181,3416405),(1182,122060220833990),(1185,23891640325),(1186,16980582632),(1187,3514709),(1188,767553957406875633022677417988),(1189,991237),(1190,3137657),(1191,8389599345),(1192,544986138151632964),(1193,118478825963331667227705350),(1194,122060489269402),(1195,8120664105),(1196,1044962122310475815),(1197,3129567),(1199,228712848703543),(1200,4058747620859629420617),(1201,1603413416256307303),(1202,118211594150038),(1203,3416445),(1204,3121529),(1205,68727597662268),(1208,3481897),(1209,208915598639163),(1210,1531271707766587417),(1211,1153054010657964233),(1212,8053252101),(1213,186922815889413),(1214,508966138702184496),(1215,53882177380434),(1217,6308716585),(1219,208915598630941),(1220,3129423),(1222,1040453574143320214),(1224,140754200436937),(1225,25636511847),(1226,25636298783),(1227,16980517051),(1228,14647124667723489001476),(1229,1607825203843858440),(1232,8121073758),(1234,3416373),(1235,3383639),(1236,140754200436967),(1237,113262516822174),(1239,1607807609510068232),(1240,196820165517350),(1241,196819494158374),(1242,196819964190790),(1243,196820165517382),(1245,172631714652202),(1246,229256563843149),(1250,210013633888335),(1251,175929444237353),(1252,195720318345257),(1253,13135613054937746448420),(1254,1071985919501590726),(1256,837769593631858746),(1258,128651249950725),(1261,544982289659494420),(1262,116556353429509),(1264,6577414231),(1266,12282175639),(1268,470968576149796767899684002923542193684484),(1269,945820043848148875719020249094),(1270,15705358435),(1271,196271215050844),(1272,169330495422489),(1273,25502392412),(1274,544986138151632916),(1277,8389599340),(1278,1603340847549161545),(1279,1531274456680013849),(1280,20670013476),(1281,21475319840),(1282,4612068838140683534340),(1284,195719647174733),(1285,170430141227039),(1288,968387181864665239),(1290,7382425638),(1291,208915598762044),(1292,20670226461),(1293,195720251088973),(1294,21475319856),(1296,139104396083420),(1297,195720653889581),(1298,1603340847549096009),(1301,66527702040612),(1302,1117024664687607916),(1304,8892402627248079315142),(1305,23891632173),(1306,140754468692156),(1307,66527030861909),(1308,1531274456680013844),(1309,544989436686442532),(1310,210014305083486),(1311,68725651243028),(1312,1531274456680013892),(1316,1657386792662171689),(1317,1711436585126027349),(1318,195721459228708),(1319,544983389171138582),(1320,441399497625927721),(1321,544987237797502998),(1322,1333127614860410888),(1323,3449191),(1324,169328817545236),(1327,23958667346),(1328,441399498230013988),(1329,68726724976660),(1330,1725010610893070448),(1332,1878118156695519268),(1337,14832083038),(1339,1080990364607684632),(1340,3137905),(1341,25568968745),(1342,3449189),(1343,1040453574143418569),(1345,9298194957625565036668),(1346,8120918103),(1347,16912449573),(1349,195720653922345),(1350,1612349146651091017),(1352,3129583),(1353,3023169),(1356,1657393389933281360),(1358,495231026451139551355619393590),(1361,124258908332215),(1362,120960709206164),(1363,846779546229661850),(1364,1711496513744511068),(1365,13758865594),(1367,1135039062929490006),(1368,11807055738833701036141),(1369,21475729453),(1370,131957302050973),(1372,210013902397534),(1374,68727597793340),(1375,25635856415),(1376,1053958868621434964),(1377,20670750780),(1379,188022595969094),(1380,169331032285213),(1381,1071985919434211494),(1382,170431751839791),(1385,28253323300),(1386,126457461932231),(1392,20670013481),(1393,1878127502812692562),(1394,27985240146),(1395,126458065084500),(1396,1531274456545771597),(1397,29058621481),(1398,53881573171241),(1399,25703497810),(1400,6577438802),(1404,140754199961753),(1405,140754200355017),(1406,15121510078609214046209153087049875460),(1407,8120655913),(1409,1657386792661942313),(1410,15121652085187000624538223610226065412),(1411,1139539913106489500),(1412,14429905047),(1413,7932955736791659724953),(1414,1657393389933035568),(1415,120410818715801),(1417,20670013460),(1420,229255355785283),(1421,999917328870596761),(1422,569483248557709473859642834972),(1423,62129588174889),(1424,2515296122368746694291070814126084),(1425,231462633709670),(1426,14351949740946371952644),(1427,20871340073),(1428,107603696140611235883851812),(1429,25636511851),(1430,999917328870596767),(1431,1531273906789957709),(1433,128657827389637),(1435,195720318058537),(1436,169340495020091),(1437,10920801280799883444249),(1440,169330495414301),(1441,15533275520426828382293),(1442,195720318345284),(1443,128657222557782),(1444,1603340846676647972),(1445,27717689442),(1447,1333126515751460900),(1448,136355146301539),(1453,12482723877),(1454,14499523693536048365572),(1455,11364329340082387066916),(1456,8892389116449197318345),(1458,139104932954332),(1460,202318529044497),(1461,4058770141606545367113),(1464,1153058409308299448),(1465,7382777938),(1466,210564865777705),(1467,186923151433747),(1468,210028196233247),(1470,90069069184355891866329122),(1471,210013633863759),(1472,9187559539075186090137),(1475,1117021365884354671),(1476,1540282755445858323),(1477,1270064574820999191),(1478,1080990368634101844),(1479,25502392365),(1480,1711540490115440685),(1481,20670750761),(1482,8120508436),(1484,1603328201487360020),(1485,169339018444859),(1486,10403119253),(1487,19864559623),(1488,8781690634857772146863),(1490,11438098344863561875497),(1492,12101392913613734617113),(1494,128656552321223),(1496,1414162721406099475),(1497,28253675602),(1498,175929444229161),(1499,1004412131129745566),(1500,2810185),(1501,209471395217463),(1502,990910129817362633),(1503,131955623936084),(1506,120960709206212),(1509,8117526774614708150424),(1510,13624737989),(1511,1603343595455750185),(1512,229255355883602),(1513,140754468643004),(1515,139102651064468),(1516,11879694507),(1517,25636511791),(1518,202317723713553),(1519,62129588387908),(1520,1053904441520455720),(1521,68726725263452),(1522,1747441190875791432),(1523,14698586260),(1524,8597151129380618559636),(1526,1053959968133070934),(1529,175929444237359),(1530,93702007797178550087516178),(1532,1153058409912516808),(1533,8389533799),(1534,27985068067),(1535,28253503523),(1536,59380205240388),(1537,62129588289577),(1540,7018411948854286449054533474811925),(1541,210560436592665),(1542,1333127614860410916),(1544,50033617985574),(1545,8744603470484557111450),(1549,1085495067035615368),(1550,1477242805352472646),(1552,68727597604889),(1554,72846562344937562891083951),(1555,8120655892),(1556,1765429197884588056),(1557,88521290481813),(1558,25569280082),(1560,1724175665335251888982071854546948),(1561,1724175665335251857456874462953476),(1562,4026925092),(1565,25636331607),(1566,62126433837092),(1567,18791727109),(1570,1958009),(1571,14832804012),(1572,210027525103663),(1573,2523181),(1574,56629412683817),(1575,208915598770235),(1576,9335124487216131555484),(1577,16712081609),(1578,9445813951709476094112),(1580,210027525103647),(1581,14352066847730554765318),(1582,1531271707766530077),(1583,1531399801005580317),(1584,1531271707766693965),(1585,140754199953560),(1586,139104932511896),(1587,1720513610751377495),(1589,115455736574465212638429190),(1591,14295916630),(1593,139101912670395),(1594,56630352240681),(1596,1053959968133062742),(1597,1080990368768319574),(1599,103914654646424),(1600,1040449724778659998),(1601,1076489519061254295),(1603,1135024768069632083),(1605,21475860512),(1606,1157547714076623044),(1611,8117526774614707871804),(1612,4612127416271920742404),(1613,140751247286432),(1618,1139540462862434491),(1621,70730351792736862400454843),(1623,1135033562149388356),(1628,963886880972759098),(1629,1080981572541087827),(1631,1080966173539754042),(1637,138554573144173),(1640,124259244064955),(1645,138554572750972),(1649,131957100691567),(1654,1720513611825987708),(1656,122608030015637),(1662,118211594469559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2232267 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee644c8057066d 0x8421ffc5fb115d 0xf6c1dc44618bf6 0x223c1ee8461115e) (w 0x2e424f43b981de 0x1f6c3d18be708c3 0xf4c03d449d9016 0x14a625f8aa307a7)) (q (w 0x17c229bc2c50f92 0x226423d853714ca 0x3bc44782b1093a 0xffc41f81b1066e) (w 0x3be10883b91106 0x8462f384730f49 0xaec1f187810bc5 0x1a1c32743b98422))) (q (q (w 0xf44d743ff873e 0x18bc59086271212 0x762239c80b0f46 0x25c418283790a86) (w 0x1a2c4888c730bc6 0x286406487a50a8e 0x220c17b84730282 0x12b419485050772)) (q (w 0x313417388af0362 0x24540c781c107fe 0x22840808af910a6 0x17ec457883f01de) (w 0x1e8c1d6418f915e 0x63c41f880b0fb6 0xde621a825c831f 0x22620bdc17b0021)))) (q (q (q (w 0xf3c1e8888f12fe 0x3bc45084ad0776 0x10d625689e087ff 0x4417e80cd0b3d) (w 0x460bd818f07fe 0x2e424f82e1115d 0x202c3ed87a317ce 0xb861eb8b1a82f7)) (q (w 0xf6c2f8888f08ee 0x804429874f0d7a 0x11144f987550d2a 0x8c44c83bf1142) (w 0x1f6c008888301de 0x463d1880b115e 0x24e23d80931875 0x17ec077818f17f1))) (q (q (w 0xf7c26540118022 0x11d2077c5b10bb2 0x246c499418f877a 0x2e406c811e87bf) (w 0x20a45028882823f 0x1f6c40588af0022 0x4441443ff8f46 0x21e406a889288e7)) (q (w 0x11d645788a5113a 0xefc221836512a1 0x110c178895086cb 0x1d443c42f1877e) (w 0x1ea03ac8af1086 0x92c03d40998132 0x2ae055807a8497 0x1ea056c0ad00f5))))) (q (q (q (q (w 0x33403d413b8276 0x4d609a807a819b 0x42203dc13100f5 0xf5c07b41098492) (w 0x4c6234843081ef 0x59a218c3591955 0x4d4040416787ae 0xace1eb82b28103)) (q (w 0x91c1c9848f1279 0x132c0d582ec8727 0x722176c907099a 0x16c402e449d8cd6) (w 0x14de0608254899b 0x176213ac9bd04e9 0x259c22687eb06da 0x27d229cc5c30e7e))) (q (q (w 0x314c42c40c5818a 0x1d5436b83e705ea 0x150e42d8445077e 0x6be29a81af1691) (w 0xc9a2cac3a70665 0x13345fe43279412 0x17fc57c44cd8356 0x21942af8b728b2f)) (q (w 0x167e42d83bf095a 0x17c42f7848112a5 0x18b431e876316fe 0x17644778b8f0a76) (w 0x7c43484450a86 0x1e1c3f887bf0b3e 0x217c42d83bf095a 0x27ca2a1c8610046)))) (q (q (q (w 0x27ca0b9c44502e6 0x27422cfc445185a 0x150c0528861096e 0x21a443088650abe) (w 0x21a22a1c861197e 0x150c2d2c01f101a 0x17ce5ba88308a87 0x12ac27685590bde)) (q (w 0x5341f081b70c7a 0x1efc422849f06f2 0xde62a187870fe2 0xc741ea84890821) (w 0x1a245ad82588beb 0xde4402881b029a 0x21a43c387f10f7e 0x3ec2a34379928a))) (q (q (w 0x4745558b650426 0x21a42fd8b1f10c6 0x110407dc8310fb2 0x216417a84f510ca) (w 0x17e62a1837909f2 0x17ec601817910c5 0x32e43ec824110d2 0x21945ad88310bf2)) (q (w 0xf742a1837909ea 0x24843ec886482f3 0x30f21bcc5431062 0x300c43182110536) (w 0x21a4166885f078a 0x20c4490886506f2 0x5e442d854316b6 0xb9c07d42cd90ba)))))) (q (q (q (q (q (w 0x219422082cd178a 0x5e442d8afb1242 0xddc1c940fb8a86 0x21742f98c3a859b) (w 0x2e45f38aa510be 0x3ec2fd8869093e 0x1e1c3f887bf108a 0x3ee0bc885b0882)) (q (w 0x20c42f9c7d910d1 0x150c4908865096e 0x29442d40fb81f6 0x9ba07dc0fb02f2) (w 0x3ec2f9417986be 0x150c418892110ca 0x8422f9c79501f7 0xcec61a88630536))) (q (q (w 0x17cc43485fb16b6 0x20c449088650482 0x17ec57d45f38a86 0x183e23b8a7e8bf3) (w 0x18d61bc894510d1 0x1b5c07d85b107cd 0x47414d82d50d5a 0x218c1bc88690bf6)) (q (w 0x13e442c82f5163e 0x219412085f310b6 0x150c31a88310b4a 0x3ec5ad84ce81f7) (w 0xa6c16a86ad14fa 0xde443485fb023a 0x216417a8b1f10c6 0x9042f9885b09f2)))) (q (q (q (w 0x21942a186351062 0x9c43af40fb8b4a 0xf9c5bb8c3286f3 0x131c1f245439472) (w 0x1696158849887cb 0x17ce2df896911dd 0xfbc19980c70075 0x188c315836f06d2)) (q (w 0x6c40d981ab164a 0xbd42d8866713fa 0xbb459b86248c6b 0xd9e029836f06ce) (w 0x37a309c5fd0c25 0x134a06fc9c50ada 0x15b6315828f0366 0x21ca312c52b104d))) (q (q (w 0x14ac440464d8a56 0x1996295888c8c9f 0x19b6295853d11b1 0x1a061eb84650829) (w 0x168a20ac3d70829 0xc7420a45a3888a 0x10460d44159612 0x1a0e3e484f713ca)) (q (w 0x193c2c0828117cd 0x293c2ea83bd078a 0x2484118468781b2 0x1a0c18286870d23) (w 0x105433285d50f92 0x40c2eb89f48d07 0xef452782db05aa 0x1a1e2e487490c3e))))) (q (q (q (q (w 0x16040c884550941 0x1a1c3278a8505b6 0x8dc2e487490c3e 0x24841188c450b52) (w 0x19942ea84f70a4a 0xedc3128305082a 0x1cbc34846258f92 0x19343e485d50c4a)) (q (w 0x17fc1388b708c4b 0xc44612800e8c9f 0x8c415889568d0f 0x15d43e486250c9e) (w 0xa52312c64d0baa 0x7340078095026a 0xd6a14ac24b04de 0x614542858106b2))) (q (q (w 0x10543328269031a 0x2484118824b0d06 0x160a0c2c5d50f92 0x8e4336426584ca) (w 0x17c424182b505aa 0x1d2430f873d0d7a 0x259c554836f0bae 0x19942ba82398e7e)) (q (w 0x994040816b082a 0x6142e4873d0d7a 0x13dc2ea89210462 0x7c400740818f92) (w 0x13dc31280810622 0x102040c7c90c9a 0x193418d86210c9e 0x16020c2c7c90102)))) (q (q (q (w 0x82414b813b1876 0x172204ac095041e 0x15d44ca80950472 0x8c44a685d50b6e) (w 0x9b41d785a9030a 0x199404080850af2 0x175432684f7082a 0xaca040c7c90a4a)) (q (w 0x1a1a042c4f1039a 0x214274826f12ca 0x16d43e485251612 0xb2414a40858b6e) (w 0x17140b580310472 0x13c40e68575001e 0x166404286650642 0x17fc11880810652))) (q (q (w 0x992040c5d50f92 0xc4135826f129a 0x16a418884e509ce 0x8c429285b70102) (w 0xc62ea87c90bfe 0x2062478491001d 0x21607c83d712c9 0x60204ac2b50b8d)) (q (w 0xbf403283b506fa 0x6162488b2c82d7 0x15d20f8c48f0815 0x201c3eb89d5075a) (w 0x16441742098a56 0x292453c84328473 0x9b60d280fa84cb 0x31cc1fd811706f5))))))) (q (q (q (q (q (q (w 0x1a244af876c822f 0x336c328875512ce 0x334214ac01101f6 0x14c44644311897e) (w 0x230a18dcccb0622 0xc6c11c831b1776 0x25144028011052a 0xc44069423987ae)) (q (w 0x201414a82391192 0x13fa11cc3d7128a 0x9b41eb82390696 0xa5623284128473) (w 0x6620bec17d01f5 0xbf41fb41998b6a 0x138405685ba8623 0x17341e782390106))) (q (q (w 0xc6e1e78be88107 0x336c009853114c5 0x2f12009c44108d2 0xb1c07d80130aee) (w 0x3c125840f04de 0x30ac18f84e318aa 0x2e4041818509fe 0x17341e782390636)) (q (w 0x12a464d83928027 0x8e45e28aa51856 0x119c0b383108107 0x4c20884910106) (w 0x1f6441d4013879e 0x59c552408397f6 0x147c0188a628643 0x8ac0c48cdb01f6)))) (q (q (q (w 0x9bc2e582c70606 0x123c2fd835f04d6 0x9b41e78cd08063 0xc413985d109c2) (w 0xf3c4b28aa50172 0xddc1448bcd120a 0x25946408013015a 0xbf41408519079e)) (q (w 0x2f141908aa50472 0x1d8c3448b128063 0x24bc18840ad8be2 0x125c233846b120a) (w 0xf3c11c80130062 0x158423f89a08027 0x2f9c5ce85548063 0x5ee0bd80568313))) (q (q (w 0x202c3d187db08c1 0x1af41e785448457 0xa0411583f68503 0x1d3c53e84cb05ce) (w 0x12bc1048a170eaa 0x44052422b914e 0x22640bd83368503 0x5ee14088af0456)) (q (w 0x1472115c2ef099d 0x17ec01943038ae6 0x3c117827a8067 0x4ec084843d0fce) (w 0x1e61e88aa300f2 0x1f4c401879b0759 0x9ee48d88a4845f 0x2232188c5010ba1))))) (q (q (q (q (w 0x1f6441e43378026 0xd6e453834b9156 0x16441f435f8aba 0xd6c3ea8ccb06be) (w 0x21b4012838286b7 0x21d443788731066 0x85425b8850804b 0x223441e847b0b5a)) (q (w 0x1f5c3cf8807112e 0x13e41ad82430aba 0x89a10ac0fd19c6 0x338c27c82150022) (w 0x89e008821e842b 0x7441382390429 0x89c2ae883d10e6 0x85667184f901fa))) (q (q (w 0x89e44c855d112d 0x13e42ae8013111d 0xefc07e83c519c6 0xcdc1ad8243044e) (w 0x13e41df83c501fa 0xd6c121822719c6 0x2f4c08b80a4866f 0x17ec2e78469046a)) (q (w 0x2944c180fa814b 0x13e4009888d08f6 0x8541ad8243044e 0x45e671883d066e) (w 0xd6c08b855d0501 0x17ec2e68337042a 0x8561828ac6822f 0x101211ac1931915)))) (q (q (q (w 0xd2a140c995124a 0x5ea19bc55d022e 0x12620bdc3370562 0x89c1df84450eb2) (w 0xa8c158886500ae 0x31c40587a30fb6 0x5ec07e833708e6 0x5ec08b88ae82f7)) (q (w 0x37445f4117866e 0x191c30040e181c2 0x89e006802282f7 0xea219bcc5304d9) (w 0x266c075434b8da2 0x2a94088851886b7 0xd7e27a82448223 0x2c627c83cf0161))) (q (q (w 0x3ea1bbc24d0b75 0x237441b437b95d6 0x214c475888e86fb 0x14c45f143839052) (w 0x11ec5fd889c8727 0x1c621d7caaf0af6 0x1c2a202c53b13de 0x432205c1bf0ade)) (q (w 0x4da086c14b029e 0x3a09bc4550272 0x3cc13781cd010a 0x7365a58c96810b) (w 0x10f2137c4b30c39 0x103e1ac84311666 0xf62218cc0907d9 0x1b9c3d787730962)))))) (q (q (q (q (q (w 0x4bc0fd818687b3 0x1a7c1ec86570cf6 0x313c036806b008a 0x95a0c3c6e712ce) (w 0x1b9c0c380c1098a 0x11144b38c4f134a 0xf8412941878552 0x25cc4d282a9030e)) (q (w 0x107c373418792ce 0x2f9c3ff41fb895a 0x2b0c55287fb1876 0xb6422086a90d7a) (w 0x26944b382a913e6 0x61c3fb808d0116 0x1f6c0b0888e830f 0x244c0d084c50a62))) (q (q (w 0x18ac05c8441154a 0x26944dd8253002e 0x51c5c881870552 0x27cc1b7869f009a) (w 0x11ca0b0c9671186 0x584462888313e2 0x5864b389a50552 0xc0a0d0c9a5010d)) (q (w 0x6840118257897e 0x259c15483dd0932 0x21c0fd81188343 0x95c02689a504f2) (w 0x26ec0ef81610412 0x27cc46185250d3e 0x1dfc228408792ce 0x2e440c380870836)))) (q (q (q (w 0x2b84026814706de 0x58410481a1134a 0x149434f89bb03be 0x1364b389f31186) (w 0x22fa043c3990a3d 0x244a08cc7df0f4e 0x2c2405b4147934a 0x114420f827e816f)) (q (w 0x1a7c4d2825307c2 0xdbc26286e7040a 0x259c15485dd189e 0x51e0c381470032) (w 0x259c1548ac90bb9 0x2d820a3c147134a 0xe3c1894161897e 0x61e25c81bb1366))) (q (q (w 0x68644e8ac71125 0xa2a07cc0f91905 0x6ee2e0874512e2 0x1fc20fdc5fb0239) (w 0x2da44098ae10066 0x19bc33889a50e52 0x203c27a880b0516 0x82c3be42058376)) (q (w 0x95e0dd880e8417 0x25c40ed81b70489 0x224154c5c10e8a 0x7c4078205011a) (w 0x2f744ac81da85b3 0x146c375837283b7 0x15642d785eb09d6 0x2f743f8829b0a4a))))) (q (q (q (q (w 0x1ca457082dd0b26 0x25c433889a50d5e 0x234047828b0cde 0x81416c880b097e) (w 0x19c439581da85b3 0x23404486ad0d5e 0x202c3fc8205097e 0x81415441db9242)) (q (w 0x2340ed880f0112 0x224586880a8113 0x23c2e087450e56 0x203c16c8813011a) (w 0xefc0fe408983b6 0x2f7454982da811f 0x45c045c08d0116 0x6ec40789211016))) (q (q (w 0x19c414540898112 0x23615882dd0d5a 0x7c405855f0115 0x22458e808d1026) (w 0x11c03780450092 0x11612b806b00da 0x1fa2023c07b00d1 0x11345744045808a)) (q (w 0x1ae54e88568093 0x226a036c28d1125 0x1eda037c899003e 0xff419a408983b2) (w 0x2362fd82268117 0x137438786770111 0x226256802b004e 0x1f8c0ddc7d90f6d)))) (q (q (q (w 0x7662ff85fb0fb6 0x76457d89a90025 0x1f6a0edc0890fa6 0x19dc52a82059242) (w 0x1f1c17a832f0d92 0x2bec3e187b703b6 0xac013802d03b2 0x22a015c0890fa6)) (q (w 0xbd419786bf134e 0x1f2c3e38027005a 0x8143e940278056 0x8943e7402d8112) (w 0x1f2c01485fb001a 0xb2006c0270056 0x3600687e30376 0x1f8c49081bb0fb5))) (q (q (w 0x343e184f9128a 0x1a02006c0890fa6 0xf5c4604027863a 0x1d144b88b9e8053) (w 0x1edc00687df0b82 0xae2228392801b 0x9fc14181f916f9 0x28c050867f0dce)) (q (w 0x31641c8864b00e6 0x17bc2f8825f1892 0xb6022800d0d3e 0x133a044c16b07e1) (w 0x293444381ff0646 0x20ec11788a48117 0x224c22b884a8143 0x1140068793106e)))))))) (q (q (q (q (q (q (q (w 0x6ee1d084948147 0x766006804513d1 0x18b20edc0450c55 0x11431741f9808a) (w 0x1560228054840b 0x1ce006804500e5 0x89e00680450c61 0x8be006804505a5)) (q (w 0x95e022800d0c6d 0xa2e00680450c75 0xa3600680451179 0x182a154c00d0c05) (w 0x11458242d3801a 0x3430342d9801a 0x2e006800a85bb 0xc4e00680450c95))) (q (q (w 0x241a197c04508a1 0x345924335801a 0xe3e0068b5c86e7 0x3fe006804501fd) (w 0x26621c8c00d126d 0x11462d4393801a 0x341314399801a 0x114006814c84c7)) (q (w 0x340228afc829b 0x11400689ea8743 0x11400688b887b3 0x114006860c87c3) (w 0x107e02284528837 0x1146022800d08c5 0xa8e00680450545 0x114e00680450ff9)))) (q (q (q (w 0x80600680450401 0x115e022800d1931 0x252216fc04505bd 0x1140d64461808a) (w 0x118e0228b20835b 0xe0219fc00d067d 0xa7a1c0c045001a 0x1141a0429f801a)) (q (w 0x342d64341801a 0x3421f4465808a 0x3422d443f808a 0x11424f445b808a) (w 0x1146184473801a 0x114065448f801a 0xa3e022828e8197 0x79a150c0450541))) (q (q (w 0x166a0f3c00d008a 0xeb2248c045001a 0x9d21d6c045001a 0xbb213ac045001a) (w 0x3a2176c045001a 0x150a074c045001a 0x31aa24ac045001a 0x15b224bc00d008a)) (q (w 0x1140704499808a 0x1141b340e1801a 0x11431a4367801a 0x11408c400d801a) (w 0x11ec1d78898808b 0x3544194119955e 0x20dc41c883b107e 0x12b41e2863c875f))))) (q (q (q (q (w 0x1d8c23988a5113a 0x16f44bc801f0be2 0x11cc449449f8a92 0x1e5c23944c58f26) (w 0x131424f806d08f6 0xaa40ed449f803e 0x53434a820089bb 0x45c03f88a88403)) (q (w 0x103e09d840e80ff 0x1482270c25717c9 0x20b2271c27d03be 0x784074407580ea) (w 0x152c2f440e983c6 0xa2c00281c689cb 0x139e0638472838f 0x13a641c833b112d))) (q (q (w 0xeb227bc5610519 0x13a228cc8390f2e 0x13a62de806f0066 0x147e27a85730b4d) (w 0x13a627485191139 0x90416a874d0d59 0x3ec41c85bd00de 0xa6c27482c109d2)) (q (w 0x7ec3d8889c8583 0x3ec41c833b112e 0x22720fdc2c109d2 0x1e5c0fd806f075a) (w 0x226a037c8390b7a 0x5320fdc06f0b7e 0x13a62e182c18e82 0x148603789391135)))) (q (q (q (w 0x14ae2e088f909a5 0x11822a1c5b507e9 0x1cfc39e8397119a 0x2e005849c872f) (w 0x118606080c909b9 0x239224ec11711f9 0x8a40e744dd87a6 0x8a62fa8022839f)) (q (w 0x152e25f83d106ed 0xaa42ac828f1491 0x39434a83750e56 0x1d843b281b90962) (w 0x30444f085490ec6 0x1bc0368c67078a 0x232461a82af0a96 0x1614120822d01a6))) (q (q (w 0x215c54388430f56 0x17fc45741b987fa 0x21a20dcc5cd0372 0x29a457084ab06ee) (w 0x224c1e7895f134a 0x215c4218a870372 0x336c25f83768373 0xf4c0dc84f501a6)) (q (w 0x13ec1428878845b 0x22940e088c904ba 0x8b40dc884310ae 0x9b4294849c8383) (w 0x70440284f5045b 0x127662383fa850b 0x22bc20082df0ec5 0x43c3d5832909f6)))))) (q (q (q (q (q (w 0x1bc45288431126 0x9ac0c689aa821f 0x22cc0798b0b073a 0xf7408783cf1636) (w 0x70457c8271100a 0x336a087ca87050a 0x165c0e0418d8bfe 0x3b4292831085bf)) (q (w 0x92408782df04f6 0x9c457c8285031a 0x1e465740ed8382 0x1c34173845519b6) (w 0x11d2087c27b11fa 0x15436841c18026 0xc1467e42858752 0x2f9216fc3cf1192))) (q (q (w 0x29242c882570a66 0x1d943948b7f121e 0x90413d88f314ae 0xc46452840b115e) (w 0x136418780e10b39 0x26d425c82df1126 0x3b441687ab0622 0x102c03784ad04f6)) (q (w 0x38642188a5021e 0x43c07083290381 0x894217889c81c3 0x34c07181b909f2) (w 0x384076882d10ae 0x34e070822d1126 0x742087c2270cc1 0x6e653f88e309f2)))) (q (q (q (w 0x38407680410026 0x38649080d381a6 0x2a20e0c39903b5 0x264407680a982d6) (w 0x5ae06985ff01c2 0x1bc03683c50c35 0x1f141ad82e70e1a 0x210c01c816b1126)) (q (w 0x17fc4c88a8710f2 0x12b406980ed105a 0x210a01cc0e1114a 0xe444380d38686) (w 0x2852070c82d10f2 0x2a0a076c563037a 0x43c0cb416b8072 0x1c1402b837a821f))) (q (q (w 0x16c41df84cf113a 0x7460d88039110e 0x97445781b706bd 0x7fc35688cd176a) (w 0x2b845288ad30d0a 0x21e401c8887053a 0x5ac42b80fb0362 0x149411b851e845b)) (q (w 0x25c459b81ff03ae 0x1a4c34b86fd0dce 0x22a0ebc1b104ba 0x8de45581ff14be) (w 0x13d412281b703ad 0x2f3c0fc41d78bfe 0xf5c4af828d0dfa 0x120423f82ad055e))))) (q (q (q (q (w 0x11940768c3500da 0x8dc0eb88af0482 0x744116805700de 0x221c19187ab0362) (w 0x210c0b588570072 0x22bc292830281db 0x9f45da8b3703be 0x1a2c35086ad11da)) (q (w 0x12fc14e8ae115a6 0x3ec01188870646 0xe44218a8700ae 0x746643823682d7) (w 0x1a3c0e8803516bd 0x5ac455808b0e0a 0xe44438023150e 0x47c1f5408b81da))) (q (q (w 0x1c0c4d389470c72 0x2e04076411f8df6 0xefc08f416b81c2 0x12cc230821a823f) (w 0x2f3c2678407035e 0x5ac01a8893023e 0xefc19187ab115e 0xe4443808b00de)) (q (w 0x10c07680e104e2 0x2ca201ac8791086 0x17fc08f85d309ea 0x9c4045806f0646) (w 0xe444380ed01c2 0x2eda045c89310f2 0x22cc58d826b0242 0x22c1eb80f31616)))) (q (q (q (w 0x9c40218a87006a 0x2be201ac0ed01c2 0xd412480e1031a 0x12c446f403581da) (w 0x221c5d9831505de 0xe464380350652 0x1d8c37181a114fa 0x50c21440438d76)) (q (w 0x1d8c36b844707d2 0x2902045c7610d6a 0x22ba070c2f70886 0x12c426540ed9446) (w 0x29f401c888705de 0x15644e6811681e7 0x47c1d4858e823f 0x3cc18a86b90d9e))) (q (q (w 0x8fc07688a509f2 0x1eac02181f90a6a 0x29f445780350652 0x68418287650e56) (w 0x321c036808b0dc6 0x1bc3b186d701c2 0x10e01c88871126 0x15841c28b031085)) (q (w 0x1b8c39581a10086 0x17c445787630eca 0x15c136404380da 0x10c02b8cda80db) (w 0x1b3c0e240438072 0x120412b8a490482 0x1d8406f81bf0bda 0x38625687090e4e))))))) (q (q (q (q (q (q (w 0x2f3c17784611195 0x1bf45fe80eb1446 0x1eac452827b01c2 0x8a403783bf0652) (w 0x22bc42188870086 0x45401c8035150e 0xe602180350072 0x2f6c4878061038d)) (q (w 0x1d8434280df1362 0x12b4373861d0e12 0xe462980348087 0x1a3c4788608806b) (w 0x300c38283bb08de 0x228444f81b11516 0x10841d940399076 0xcda070c7110c3a))) (q (q (w 0x149426d40ed8066 0xcec44f82cb0b42 0x7c07681170bf2 0x27241df8a5e81e7) (w 0x136c05285251106 0x3b44f6808d00de 0x7c07985f91142 0x10a076c035066e)) (q (w 0x29441a832b018e 0x20ec40b81a501f6 0x319412d80ed107e 0x17e4046806f003e) (w 0xcac31e4043806a 0x17bc4e88763014a 0x20ec256855f034a 0x1682076c08d003e)))) (q (q (q (w 0x136c08b80390a4a 0x7c0d280fb0066 0x12dc00880ed011a 0xd400f85f90086) (w 0xbd423d8be08073 0x149417f8bed04ca 0x136c0528117004a 0x2514037817d0066)) (q (w 0x442fd8bf90472 0x122c1234025803e 0x151c0cd84a30952 0xb0c51a8b651556) (w 0x17ec00f84590486 0x12bc41e4025804a 0x205a00ec01d0d62 0x744138829163e))) (q (q (w 0x1494019801f05ea 0x7cc03783bf09b6 0xd401c80250bf6 0x21cc19d8832803b) (w 0x220a012c01f10ea 0xcc08b80a505fe 0xe4012801d003e 0x20ca00ec0350066)) (q (w 0x7c0d240258226 0xecc440401f81f6 0x18f438983bf084a 0x17bc25287630ec2) (w 0x7400f80348067 0x7e0d88258803b 0xe609786550519 0x10e04e81430259))))) (q (q (q (q (w 0x205a046c0c71039 0x7c41f40ed8c32 0x1a2404180111052 0x1bc22289f30eaa) (w 0xf7408a83dd00ae 0x6c441b401f98a6 0x1a2407689ff04b2 0x27cc15887550dae)) (q (w 0x28c23d802a81db 0x20da015c4450baa 0xde401540f38fb2 0x314c02b806f0022) (w 0x3ca089c3dd003e 0x22d43a786bd1876 0xf7402b806f088a 0x111408980ec822b))) (q (q (w 0xf7400f805700de 0x20c00880ec8227 0x15c03784450226 0x7e1ee801f18a6) (w 0x9b2041c95b0051 0x208200fcc53003e 0x318a076c17307b6 0x257c03541138bfe)) (q (w 0x1114076896707ae 0x175403788c5077e 0xf741ff806d003e 0xac037406b8baa) (w 0x1ac11c826d00ae 0x7c2ea83dd07fe 0x12b41df859e8057 0x248401180a100de)))) (q (q (q (w 0xae01585d507ba 0x8e4008811504d9 0x7c0158af90bfe 0x7c45d821e8057) (w 0x1bc22283bf0056 0x23429883b080d7 0xac037806b10ea 0x1ae1ee806d003e)) (q (w 0x1ae03583dd0369 0x272a036c5a500dd 0x96440e408d8362 0x1a2401281b1011a) (w 0x1b43aa8a7d0dae 0x11141df802b003e 0x16aa00fc06b00de 0x97a012c51d17b2))) (q (q (w 0x31c413402b8136 0xac4057870680d7 0x2dfc12b406d803e 0x5740ed81d5121e) (w 0x1e3c41a80af0816 0x1124225887f0562 0x7c011887d00da 0x2e41dd83f48047)) (q (w 0x1dfa036c4730402 0x1b400c87a3187a 0x2c8c3aa408d8562 0x3d2076c2091186) (w 0x3d64e4883d0662 0x3d46298bfb12c5 0x1d5452b8a7d0046 0x824461874f0d7a)))))) (q (q (q (q (q (w 0x25e410040ed81da 0x1bc08c83c50a92 0x3d62ea8aaf0b7a 0x2f9c1e880790601) (w 0x185a08ac4550e1a 0x2cc046895f0882 0x68a08fc3cf0baa 0x4245ce8aa50636)) (q (w 0x3dc007863319fa 0x7c408f8249030a 0x69407d8013079e 0x110409f89f281ef) (w 0x2ac0378543078a 0x21a055c1250276 0x3c0dd81ed0a4a 0xbec1648069064a))) (q (q (w 0xfc403c80cf0aaa 0x2ac0848a7307ea 0x92415885d508ee 0x6740aa40879546) (w 0x33c2aa82c9001e 0x46453983f5019a 0x9242ea89550212 0x4ec08c80aa823f)) (q (w 0x2ea2055c5d5155e 0xfc41738ac71772 0x20145398a77075e 0x13fc0378119061a) (w 0x2abc08f89550832 0x3dc55180ab0baa 0x8c0d280fb01da 0x17c44928ac68157)))) (q (q (q (w 0x106408a830d00de 0x2abc0558477010e 0x69407d85d501ee 0x8c1e9802301da) (w 0x23422a80f4810f 0x175407b80870166 0x1dda043c0ed0046 0x17fc2e68501161e)) (q (w 0x1b400b849e811b 0x20bc3c183ac80db 0x110421a80a28157 0x1bc2ea80ab00da) (w 0x3b40438113011a 0x29ec417406d8046 0xac44f9896712be 0x2342208110811b))) (q (q (w 0x173c089806d079e 0x21c62980230bfe 0x2be462980a880db 0x17fc011806d011b) (w 0x1e4c1d640a3810e 0x1343b08c3b106e 0x13bc017404d80de 0xa6414b82c9041e)) (q (w 0x1ddc0f683f7173a 0x119c2358c4705fa 0x4542ff8af90112 0x13407d83d30492) (w 0x314c03681150146 0x8e0768023010e 0x282017c6890299 0x13f2011c5d50046))))) (q (q (q (q (w 0x109a026cab30406 0x72036c3490886 0x22645180878046 0x30a2050c0b907f5) (w 0x640ee40a383f2 0x5bc16b4015802a 0x1d2430f873d119a 0x2a622681f88033)) (q (w 0x2f42055c67d0725 0x2e92059c885077e 0x7c00e40ed964e 0xbec067806881eb) (w 0x33e1e983f107ea 0x3de2278c5d0bbd 0x16fc39f896700bd 0x95a02fc06f1136))) (q (q (w 0x1af45ed8995031e 0x1bc44d85bf0e7a 0x1243cb805f03b6 0x259c49d80f70936) (w 0x14c444485bf0e7e 0x230a02fc06f1136 0x27437740f78412 0xb5c36c81490722)) (q (w 0x1af434f848505aa 0x94c3a4861f0e7a 0x217c14e873f134a 0x50c01c4111926a) (w 0x1b641108175013a 0x1a2434f825304fa 0xe614e86ad0d56 0x1bcc0fd8111090d)))) (q (q (q (w 0xb5455f821d044e 0x17c44c4803905ae 0x1bc44d894d0bde 0x97201cc29d04f2) (w 0x14341454111833e 0x1bc4a7889a8227 0x46658482b2822b 0x4d40078353008d)) (q (w 0x21f2023c1ef03da 0xb9c39e8451039a 0x1cb42e086411456 0x1bc44d84af0a4e) (w 0x11dc290411f912e 0x4b601c885e8243 0xe6a097c4bf1545 0x6442f584a10a4a))) (q (q (w 0x4844e382db0536 0x1cac30f824108d2 0x22642e087450e92 0x1bc44d81210262) (w 0x4c4274889c8263 0x226c43e87971072 0x1dd444d413180de 0x2d4197413580de)) (q (w 0x2d639f82b512ce 0x259c30f8ab30bb5 0x2d639f8749016a 0x146444e89970259) (w 0x524051412d9132 0x94c00c835d0206 0x269414d8c7305ae 0x97c3a4861f0e7e))))))))) (q (q (q (q (q (q (q (q (w 0x197a051c73d119a 0x40c04d819705da 0x1bf416b82530032 0x1d2430f873f134a) (w 0x6639e88cd04be 0x19406882fd07f5 0x225418f81648207 0x155c4c98aa5082e)) (q (w 0x3640518b070206 0xe4625825f10be 0x96c09881210f2e 0x1cfc4d282ab0b0a) (w 0x21f408a889d119a 0x1cf435e8b2b112e 0x1bc44d812d0b82 0x226459588968147))) (q (q (w 0x2c1c1e987b48207 0x1cf435e82e70206 0x21f415589970b82 0x226c01c885f113a) (w 0x137444a410380de 0x40c3968b45112e 0x213412485eb0a4a 0x265c44c82ab0146)) (q (w 0xe442f887d113a 0x226c2e0873f0dfa 0xc84444410380de 0x157c4db8673060a) (w 0x265c44c82ab095a 0x17043a288f310fa 0x1bc44d813110de 0x45644e803910be)))) (q (q (q (w 0x45444a8529023d 0x265c44c81030536 0x213443e889d0556 0xe601c885f0146) (w 0x1e5c15880b50bb9 0x226c2e0873f12ce 0x76a01cc03900de 0x1ea41f5836b1432)) (q (w 0x132412a40a39472 0x4b205ac1d30192 0x20e202fc03900be 0x170c39f86fd179e) (w 0x1bc44d8039025a 0x107c5fe84948207 0x17c24d87971896 0x1d2430f8c5f134a))) (q (q (w 0x22242e1873f1276 0x40c037889b0072 0x40e55f82da80bf 0x25440608367083d) (w 0xbd400681eb13b6 0x1e5c014886f022b 0x24ec37e805f0242 0x17043a286c50e7e)) (q (w 0x17e037889b0072 0x286402f81351129 0x1d043cb814d071a 0x1d2430f873f134a) (w 0x226c09680390b82 0x312c08a403980de 0x1cfc4d2893b0dfa 0x17e2e087450d8a))))) (q (q (q (q (w 0x170439f89a51431 0x16c426389da80df 0x4862588316823f 0x262401680070625) (w 0x9440a7828e800f 0x4b60d882eb172a 0x219a067c781019d 0x175400e40fb81f6)) (q (w 0x7c3ec88348263 0x248401a801f1106 0x8c01a41358262 0x4c60988135006b) (w 0x10602081b9010d 0x161400981f10c66 0x4a09ac3cf030a 0x4609880110082))) (q (q (w 0x10649085ff0119 0x92402081350021 0x181421940118262 0x104294807e8083) (w 0xe409885bd01e6 0x4404385310b0a 0x4c429482088023 0x21c490883f00b2)) (q (w 0x2c400940118022 0x4400e40419242 0x1c3401085d08023 0x153a010c1310022) (w 0x4c401085d109f6 0x1f9a010c0110486 0x2e745f3405988aa 0x4dc163800f00b2)))) (q (q (q (w 0x8400882710262 0x4c401082710312 0x8600882430492 0x44010845500f1) (w 0x29401a40118262 0x861e98377097e 0xd60e781830a45 0x16600e84d50045)) (q (w 0xd14275803509d9 0x12fc2b985ff09ea 0xd43ec8882806b 0x4402b805910fe) (w 0x7400f8021106a 0x8607086fa803f 0x220408b817b1105 0x3d400e8921003e))) (q (q (w 0x1154207870c806b 0xfea02bc035003e 0x116c173883d1726 0x250c2ec8441050e) (w 0x1d8453e868912ce 0x2a2a02cc3dd0ec6 0x223441b888f0042 0x1642f68433168e)) (q (w 0x7402080218072 0x7c01a8921022e 0xd34139404180ae 0x4e49080130ebe) (w 0x248408b80210039 0x16d40098057003e 0x460208011006a 0x7c00882090039)))))) (q (q (q (q (q (w 0x8a008c26d010e 0x46008801d1242 0xb6c4c4890f021d 0x4e35687630236) (w 0x7628980e90a21 0x146a00fc22f0e45 0x2b8a010c51d008e 0x8e39f84d5072e)) (q (w 0xd625884b30681 0x22c44348aff1085 0x4428140418022 0x15e008882a808f) (w 0x224202cc0111109 0x4443b40798022 0x23600888b0810f 0x2152052c0111159))) (q (q (w 0x4445440b18022 0x3a600887a681c3 0x9da079c0111081 0x440d440f58022) (w 0x45e0088122821f 0x1172091c0111685 0x4411841318022 0x4de0088a2c826b)) (q (w 0xe8a09fc01105a1 0x445a8414f8022 0x116008804482ab 0x3b2059c0110165) (w 0x445c340ed8022 0x57621d80388023 0x3a20b2c4370071 0x11c45de416b93ba)))) (q (q (q (w 0x5ce4a580e882df 0x123a0bdc4bf08d9 0x5c230401b8036 0x1b61df806c82fb) (w 0x16e20c1c2330119 0xefc04541898bfa 0x6364a182ec8117 0x61a065c0030195)) (q (w 0x540d640098012 0x61e1b58366802b 0xe20cbc3d10071 0xd6401c419b87aa) (w 0x67e1aa8038833b 0xe20d0c3570071 0x116401c41a388aa 0x6a62448038834b))) (q (q (w 0xe20d6c48b0071 0x117c01c41af891a 0x4e609c8038836b 0xe2099c1330071) (w 0x10e401c413b8276 0xe621e80388373 0x622027c04f030d 0xda42c84187832e)) (q (w 0xd9420d41bb8b1a 0x1cfc49d838718c2 0x2b0444141bf8b7e 0x38429380a4838b) (w 0xa84094828c838f 0xe20e6c27d0506 0xfaa0e8c16519e2 0x1840ed84c906e6))))) (q (q (q (q (w 0x7560638a190ece 0x3ea0ebc3990bdd 0x11fc12b41df853a 0x141c0f181db0bee) (w 0x9fc13e8129024e 0xa740aa838a824f 0x3cc02c83bf01f6 0x1a843b1812683db)) (q (w 0x14241d08516824f 0x12ec31e84bd0a16 0x11dc0dc41f1877e 0x7ee234813483e7) (w 0x3ec14d81f1024d 0x14b429789970bca 0x149409a85fd034a 0x16422080e101d2))) (q (q (w 0x54420f412783f6 0x14940938a2082a3 0x31fc2514127826a 0x6e209acb1b030a) (w 0x284413441f18276 0x19140d241fb8672 0x49c0e342018882 0x71e0998038824f)) (q (w 0x10220d0c1a10a35 0x2654146420f8616 0x1a210fc6bd031e 0x682113c51b033e) (w 0x13da0d0c4bf0afa 0x79414142298ac6 0x8b65e683f883cb 0x5940dc88fb0431)))) (q (q (q (w 0x84e2f185e70426 0x65c58381570459 0x9fc42e4157836a 0xb9c5e2814e836b) (w 0x12d44b08c0100f2 0x21c2b28505024e 0x15342fe84a68433 0x14140f642318efa)) (q (w 0x7b611881a508d2 0x2ae4118c47712ed 0x8ce0f685fd0432 0x1e041fa81630bd5) (w 0xfd211bc55300d2 0xdc46464239832e 0x8e45ce80390372 0x654229423f832e))) (q (q (w 0xb5416b835d032b 0x83a121c29b18e6 0x65c304420f8906 0x2f5c03c80e3044a) (w 0x91e19d80f2848b 0x223a11cc1d10471 0x1af461d888d1656 0x31ba12cc5c90e7a)) (q (w 0x6e2134c197150a 0x652135c0391666 0x30ec41041938326 0xb540c982d6832b) (w 0x15c16780788327 0x2e740dc426d8162 0x11a45eb81a904e3 0x2f2c01c4273832e))))))) (q (q (q (q (q (q (w 0x31cc11f88fb11a6 0x6e211fc19708d2 0x4cc5e68277991a 0x8b20e3c197038e) (w 0x11dc0dc8165173a 0x1af40cb84690be2 0x1902116c5c30e7a 0xfc414485eb0536)) (q (w 0x9ee1e78bd70172 0x9fe116846904b2 0x312c12f80db0319 0x17bc42584810452) (w 0x65461d85451272 0x2c1c2f581410a4a 0x1bf413f822d08d2 0x233435e873f134a))) (q (q (w 0x64a13fc5c30e7a 0xa660ca85451312 0x14c02885330031 0xe0c61d82991096) (w 0x187c39e88cd0d7a 0x1d1c3298c3f0e92 0x8b413f829b0b86 0x2c4a116c46904f6)) (q (w 0x71c12280fb0172 0x2c42348b070422 0x41c1798594848b 0xa6c16b82530326) (w 0x29404380e9048a 0x1d8c1078b2b01c2 0x269436286430d5a 0x1a5c34c8695044a)))) (q (q (q (w 0x1e447580e30d26 0x2c40528057010e 0x1aac1218aaa820f 0x243c4c489a505fa) (w 0x17ac14d890304a6 0x15c05880e90512 0xf3c1f880b9014a 0x8b40838bd704e6)) (q (w 0x65c109410788d2 0x36c46a82d2841f 0x97458c829d0516 0x223442e8c4904be) (w 0x30ec0ca84811096 0x17c44c48477041e 0x269435e88cd0c22 0x8962e1873f0e7a))) (q (q (w 0x83a0c4c3cf0311 0x1e413680e30316 0x62411280b100ae 0x41c30985fd132e) (w 0x2e7413540e388d2 0x11a40cb83f10c12 0x6e20c5c259020f 0x18245ce820f92b6)) (q (w 0x89635e8469032e 0x18e5838063019d 0x18e03182bb019d 0x2ac414e80c30031) (w 0x30ec425885d1896 0xe0c2f78611032a 0x62c071846900c6 0x233435e873f134a))))) (q (q (q (q (w 0x1cf411287490c3e 0x304c2f540198b82 0x30e639824d046e 0x33e2f8860f0fa1) (w 0x264c4324195929a 0x29fc320829d10c2 0x12c3b185f108ee 0x2f5c05c819500c6)) (q (w 0x6607184690032 0x2e403181df04a5 0x30ec07081970c12 0x1a544d287631656) (w 0x15c23488eb0d26 0x33c60581168097 0xb9c0b783cf0186 0x29fc04440cf978a))) (q (q (w 0x240c2f8899308ee 0x33c03180fb053a 0x12c03c8bd7173a 0x640588057014a) (w 0x196200cc0e308d2 0xedc0c084a902be 0x11a407180190bfa 0x12e0a482d68033)) (q (w 0x64067c0cd0c11 0x2e741fa401987a6 0x924034820d052e 0xfe45ce840280d3) (w 0x924034806706fe 0x1a661d8c6e80cf 0x71c58340e3832e 0x45e1dc8469047e)))) (q (q (q (w 0x151461d87751115 0x1cf435e8019025e 0x1a40c581170b7e 0x16fc39e86bd022e) (w 0x55c13b40698316 0x11a41088239179a 0xfe45e6803882af 0x9c201cc16302b2)) (q (w 0x178c17e83f9191a 0x55c01c8aab0a8e 0x309c42e403988d2 0x16fc39e86bd1876) (w 0x62c034803902af 0x1a405c83f480d3 0x1cf435e80e308d2 0x1a613480cf0b7e))) (q (q (w 0x45c2f58ab500cd 0x112033c469047e 0x1d8c174823b17fe 0x28f45ef897d0132) (w 0x4bc140812701c2 0x11ec1e280890d3a 0x21c02b806701aa 0x19e0678079014a)) (q (w 0x2fca01cc039020d 0x1da425980450c3e 0x2ec053869d060e 0xf1403e8c3b13c2) (w 0x29404380570072 0xe607d829d00f2 0x55434f854709c5 0x30ec4f087610956)))))) (q (q (q (q (q (w 0xfc40688bcd03a2 0x1e423480390c12 0x6403380fb053a 0x30a01cc3d300d2) (w 0xfc417d8063173a 0x18e2348609019a 0x2e74234872f0371 0x182405c81570c12)) (q (w 0xe40318609019a 0x1af461d820e80cf 0x2e45ce82530d0a 0x3ec03c829d019a) (w 0xe4304806300ce 0x130201cc3d308d2 0x59c163810902f2 0x12840328081125e))) (q (q (w 0x18c55182cd05fa 0xf3c1f881850492 0x18e5eb8b9d08d2 0x11dc49c80ad01f5) (w 0x2e416684a100cb 0x30ac031846907e2 0xe45eb83cf030a 0x25c20840678032)) (q (w 0x2e4031806700ca 0x614615846907e2 0xe45eb8019079e 0x640668bd68033) (w 0x108c0da40198072 0x21745a3829d0c3a 0x184c2f8803988f6 0x1cfc34f8019132e)))) (q (q (q (w 0x18e2e1873d0d7a 0x19603c815513c1 0x19400c8063030d 0x18e00c8613030e) (w 0x6603181890031 0x199a031c5331449 0x12c400540658356 0x19e09486d88017)) (q (w 0x1b642f8812503e5 0x1af439f869f10c2 0x6740f840698e7a 0x29e05a841e812f) (w 0x286c1f08a19083d 0x1e8c17a8a33099a 0x269449d86fd114e 0x21d444185c30e7e))) (q (q (w 0x229a056c0190baa 0x220c05683bf03fa 0x24b439e40ad8032 0x2b4061c5c10177) (w 0x7e45ed828c819b 0x17c178890f0062 0x1e7c2ea806f1896 0x1cf435e873f134a)) (q (w 0x220405688730b7e 0x1f32056c019019a 0x6402c813f0d8e 0x2b407080a5024e) (w 0x6940cd8164815b 0x33e1a380cd8352 0x34638980b30ab6 0x7dc06acbb10669))))) (q (q (q (q (w 0xa3c33f8b4913fa 0x276c039828d04ae 0x2f6c1de899503a6 0x64a071c2f51312) (w 0x7c2b841078542 0x4265058acd003f 0xa44504820308c5 0x45e43a87a31476)) (q (w 0x45c25681090bdd 0x32ec1f98c5f0fd6 0x1cfc49d86fd111e 0x1cf44d388cd0d7a) (w 0xbd42e187490c3e 0x125a084c8751106 0x2d14026853f05e2 0x1bf4039801f0e36))) (q (q (w 0x187c39e86bd0e7e 0x55e17a85c30e92 0x67c0998c73160d 0x6940cd80cd0372) (w 0x57e48781598352 0x2b340af838902ad 0x1d1436285050baa 0x170c39e88cd0d7a)) (q (w 0x4242f783fd10ea 0x1cf435e85050baa 0x6442988830b86 0x17c423b80968213) (w 0x20fa0b1c545034a 0x20417088291676 0x25c410b821d0446 0xff40af81570e8a)))) (q (q (q (w 0x1af428285d502c6 0x1d1436283890e7a 0x1cf435e85ef10ea 0x2b408488830b7e) (w 0x5a458341098032 0xa0c0c8829b024a 0x87411082db05aa 0x45c05c84ad003e)) (q (w 0x1fac24282e3034a 0x223c65d854518be 0xbd449c85050baa 0x1cfc34f893b0dfa) (w 0x26242f787490c3e 0x220c2df873d0d7a 0x87450e411790ea 0x5c450141638bde))) (q (q (w 0x45c1fe816302ae 0x17bc3a4861f1272 0x16fc39e86bd1312 0x42443288751106) (w 0x175400c80ad0a0a 0x45e0d280968213 0x1b9c07283350451 0x21ec12f823d132a)) (q (w 0x55e46686bd0f1e 0xb6a023c04706e9 0x64c2c3828f0296 0xe4c03183130222) (w 0x56402385b1079a 0x15640af828b04ae 0x21ac3c785630ac2 0x157c43f83fd0dfa)))))))) (q (q (q (q (q (q (w 0x1c60e81068223 0x238462c83050452 0x55c1fe811110b6 0x1b1435e88cd0c3e) (w 0x1cfc3a2873d0e92 0x21ac3c785610b8e 0x1e2af887f097e 0x3c0f782c70aa1)) (q (w 0x92408b81af035a 0x4462a38226820f 0x1af461d8107177d 0x156443d85bf0e7a) (w 0x52e2af887f097e 0xabc147831903f1 0x55e3c780630326 0x10aa0b1cc4b03f1))) (q (q (w 0xd440b18153028a 0x12c418b8c1d0326 0x1b1430f81570b62 0x1d2437e89a50d6a) (w 0x207c2df873f0e8a 0x11dc365856705c2 0x17c4114828b04ae 0x158c2b0850502be)) (q (w 0x41c1fe886b0f1e 0x157c43f84bf1092 0x271c41a41458ab2 0xcb20abc78f0542) (w 0x18c17984b1062e 0xa2c2b38157074e 0x158c2b0855f0452 0x5d436c406387fa)))) (q (q (q (w 0x216c03181578be2 0x1b1435e861f028a 0x1cf43a486fd0d3e 0x52c2df873f0e8a) (w 0x1e43580071092 0xa3c015833513f9 0x5ac1de8c5f05c6 0xbc40e984988057)) (q (w 0x95c3c98497077e 0x30ec02f406385ea 0x1754031816b18be 0x30ec3978116828b) (w 0x158c2b0814510da 0x1af439f893b0dfa 0x16fc3a4861f0e7a 0x12140738a52828b))) (q (q (w 0x4440a0805e81cf 0x1e4c44584bf0b5e 0x52e48789950baa 0x52c43680e7108d) (w 0x1af42af8559028a 0x2112073c5bf0e7a 0x18c0b5802b01c6 0xe0423e402b84ae)) (q (w 0x23ac12e8a3718be 0x14015886d108e 0x158c2b082290516 0x1cfc34f893b0dfa) (w 0x187c39e88cd0d7a 0x212a002c5bf0e92 0x14015cc59132a 0x1af400c850501ce))))) (q (q (q (q (w 0x162df873d119a 0x12ac25f89fd10e1 0x30ec62f8107051e 0x18c43640e382d6) (w 0x24ec37e80e300c7 0x187c39e86bd0e7e 0x6412b85bf0e92 0x276c06a84ca81c7)) (q (w 0xa7c02982f703d2 0xa3c02f885904de 0x5ac1de8c3b18be 0x1cfc34f893b0dfa) (w 0x1d2430f873d0d7a 0x18c33c82570b7e 0x1cf435e873f0dfa 0x175411480e30b7e))) (q (q (w 0x15842af85590a0a 0x14e00280190ac6 0x52c08384bf10e1 0x16fc39e86bd121e) (w 0x26540ab885c80bf 0x157c2ac805300be 0x1cf435e873f0d3e 0x6400380050b7e)) (q (w 0x2d22002c0ad0212 0x74c0fc828f0406 0x125c1df892b05e2 0x1cfc49d86fd05ea) (w 0x14e2e087490c3e 0x233424b83bf008d 0x1cfc39e8871108e 0x15641fe85c100a6)))) (q (q (q (w 0x158c11482570abe 0x114c2c940478ac2 0xefc597405f8752 0x356147805e80c7) (w 0x64c06a81530189 0x11dc170881d00c6 0x12fc08383bf0be2 0x21c449d872b0c3e)) (q (w 0x1cfc3a287490f16 0x95c1fe85c100a6 0x27d2062c22f0da2 0xa7c16b84470292) (w 0x1cfc49d80630542 0xefc2e087490c3e 0x2164073c49701c7 0x95c1fe80530f16))) (q (q (w 0x157c2ac8047018a 0x11e2b185610452 0x137c01d80bd0669 0x161c120833313fa) (w 0x1bf408182f50b12 0x1d14362873f1276 0x1cf435e87490c3e 0xb43c340538c46)) (q (w 0xff400187830002 0x178409089fc8003 0x14a001c5890b0e 0xe00186bb0d72) (w 0x15842af800105b6 0x1b1439f86fd07fa 0x1d1c32988cd0e8a 0x1af455f87490c3e)))))) (q (q (q (q (q (w 0x97c42340018e7a 0x23342f881770002 0x639e86bd02be 0x1bf42b0855f0005) (w 0xe3a286c50e7e 0xa016c8e510e1 0x1d1c32982db187e 0x92c01687490c3e)) (q (w 0x66c55f80011636 0x1af4023890f0352 0xff42af85bf0e7a 0x2b400c8007000a) (w 0x145465240018212 0x3c09c815d033e 0x1642001c57f0afa 0x44994005850a))) (q (q (w 0x1e0d7800e8003 0x95c016c28f067d 0xbd41de805b03a6 0x15f40038002808f) (w 0x21407a40038afe 0x2a9a029c57d03f6 0x3c15e8133049a 0x6bc0d685af0222)) (q (w 0x12fc0d281170006 0x2e2415484988007 0x1b8c5ff83eb00c6 0x22c1838a7d0dae) (w 0x30ec23d807d0ec6 0x43c1de80e90006 0x29402c813f00f2 0x400c80ad010e)))) (q (q (q (w 0x29040a883ea801f 0x1c2429a85331276 0x157c0498a8d16d6 0x3a42ea800f0112) (w 0x1e41de813f014a 0x640008059010e 0xf8c03d8292801f 0x97202dc2490a8e)) (q (w 0x26245ed890f0226 0x5f203dc6bd119a 0x1a141f58063071a 0x12cc1df86d30d52) (w 0x26c022407d8962 0x2f6c487825f0436 0x1af4466807b1312 0xefc25984b100fa))) (q (q (w 0x4e5ed8012808b 0x1d8c22381d508a6 0x120423f868f128e 0x18f432e85350a66) (w 0x300457885b30c7e 0xefc07480b1008a 0xc7c08c817a808b 0x2da03ec2c70262)) (q (w 0xa4c17082bd01ae 0x3c4010808107ae 0x92403e805b00a6 0x56402284bf0032) (w 0x16409f80a5010e 0x135400780010032 0x86000810f015a 0x12b42af83bf16e5))))) (q (w 0x12940ac80fa808b 0x66c0d481b9024a 0x2242af8045034a 0x16405280ad0042) (w 0x600780010032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508872),(1,1139539913844678746),(2,61146779990761728292828561327259877380),(3,122609372348506),(4,108210888596563415215185955),(5,252569690625533658360627478532),(6,7221379717263090432829185857912836),(8,128658296471663),(9,15496985459102193156120),(10,960730933800335960648701935640),(12,2072789),(13,3136257265096450080786),(14,60149798141751235799932432834730622980),(15,33854018603831621241389086),(17,933471470952965261770256474116),(18,633898146676459639961718227118),(19,127008023060633),(20,127008492937417),(21,1720545496320622623),(22,528179384845401674364427561663048859222020),(23,20737662980),(24,66528037527631),(25,70729982375910297180004411),(26,767552748481047005146195918852),(28,124833176484448724918722651),(29,145138219417609),(30,145140366901257),(31,145140367032329),(32,16912957564),(33,1270046982769172501),(35,4605604835635325572374007909908783251669106692),(36,1531292598487629901),(37,175925887213589),(38,175929981460525),(39,881512443319840370335840141330),(42,1842014031989407748),(43,10201530392),(44,14228062292),(46,229254751756324),(47,61151302975540049868497496819049398276),(48,20669816852),(49,186923084324941),(50,66527030706211),(51,172629432950815),(52,113949744991860085335310426),(53,1053925882802642965),(54,12765628835850292469837),(55,8120868893),(57,222656339492894),(58,89469808891469580475531300),(59,25636429871),(60,14362280022),(61,124825760298788314109247522),(63,131957099790447),(64,14967038126),(65,210022224814281),(67,13422755912),(68,15436021862),(69,1724930340437008413),(70,16912449656),(71,66527634874453),(72,1153060609002922204),(74,8389599261),(75,122060556165210),(76,19),(80,120960574849045),(81,960744240543708546108982722564),(82,16107110512),(83,419248481534972314264169962387367631618052),(84,118781573882037241345441796),(85,1788045606406217762),(87,14227767333),(88,12214796342),(89,15385539386572647751771),(90,11363739344889084264477),(93,25300967531),(97,8121098347),(101,11363572693558177849368),(102,139102650974298),(103,139102650056779),(104,8458391267370209733472758673530983),(105,1134975281523138585),(106,64475022554232425082764701673269198852),(111,1720571877149917263),(112,15704457322),(113,7971286589880125633021337906954244),(115,534987353890965356783128076429880117673988),(116,983045),(117,195719982514212),(118,1035927977906888745),(119,14021128846213328314451),(120,1062978720179380399),(121,983080),(123,25503285373),(124,8818602140153620652183),(125,12483231802),(126,1080992567657357396),(127,382843903960907794),(130,1720513612228640892),(133,210014103592991),(134,1261041432714747912),(135,16107651192),(138,484618589338174626597261366267676960456708),(141,21475229725),(142,140754468823228),(143,544989986441961492),(145,1896133098921017429),(147,15704457325),(150,117277168241966118926098436),(151,1058472920119468215),(154,77379443800615123838017719),(155,131957099724908),(157,12550627418),(158,227056064094293),(163,27985420347),(166,28186746884),(167,116561655300165),(170,15704457315),(172,1139539912770936922),(173,1400645875143065636),(175,14094452012226868371487),(176,1085496718316462281),(181,14227791877),(182,53171269989661964575387041703240310802),(185,5),(190,3136288802389140717589),(191,7584178250),(193,138546787483746),(198,14500744182779632386066),(199,227054990303311),(204,1049465722005807257),(205,14430134362),(206,1728602),(208,1062978720179544154),(209,14832803930),(210,16980353114),(211,8892402629447102455981),(212,14967038042),(220,999920077649428570),(221,1657386792661917744),(223,36573511307567041064845342),(224,33551639439835496391606276),(226,1080992567657341012),(228,10847144907794660253730),(229,10847144912193109418018),(230,777453850611649426959425159172),(231,12215214247),(233,544982289659494429),(235,213880648065054),(236,7017978670445036409790575547867140),(237,1747438439814627332),(242,1414189110826131482),(243,235231277369251942769885536290),(245,544982289659494425),(246,1139543211707924587),(248,999920077649698906),(252,1769956437951479812),(255,138554169589859),(256,1531362976358637588),(258,1783467236833591300),(260,15704498285),(261,139103053521067),(265,9445872498505571516506),(266,188029843759191),(268,8117468178335555969106),(269,382851053202513940),(271,1860202156222226478),(276,215511863255070),(277,1603335349118459940),(279,224855362748446),(280,1153054010523590751),(281,115461750911131871293005906),(282,175930249306137),(291,8053989483),(293,1499315),(295,486426147178225700),(299,213860246470686),(305,213861655527428),(306,4169459615997104939049),(307,66527702081604),(314,8458710628695492840857334798581764),(323,195728774103108),(325,217708537167902),(326,215509513912350),(327,1747458785141817348),(330,122060220809369),(337,562996686625120260),(338,169328750469161),(340,1751936541212688388),(351,8633977048684246507578),(352,25301065732),(354,68726724984868),(361,1787965338231652356),(364,225330175238654026754770034692),(366,1769950939722170372),(368,122060220588185),(369,544982289659535380),(370,68726725189657),(373,66527702040617),(380,11953868503918762827842),(393,767556375221621368084616118290),(401,1135017065582338117),(403,13134626769917887266893),(407,28110846098317549125206020),(410,216060678782980),(421,1837513183423201352),(423,1711436585461522509),(432,12765570287405265166362),(441,1751946989861617668),(446,1441269536086736928),(448,6490650871193495840607651783475224),(455,1769961388371099652),(458,187473980850217),(463,20669898793),(469,1513271052884099148),(470,8388943876),(492,14093816933753324683294),(495,1135039055815188583),(496,841827035144198526891075059716),(498,1387163117297508421),(514,563003835665784909),(515,195717969240100),(518,1531292598890307604),(522,127008023060663),(526,210014304919631),(527,37480131907816965250711556),(536,471007293728267009061107150070535707639836),(537,210014103625815),(543,562997785868312580),(555,68726054076420),(561,307042983687591149205452980228),(562,34155622774850183575707652),(569,8388771844),(572,544958097450631176),(584,8388902916),(585,169327206801427),(586,841827035218026043279140995076),(587,1720424541450518558),(588,117278939093348055045603332),(590,117111143104660),(609,1878069770264944722),(610,138552827101204),(614,27985092643),(616,23892639749),(623,13135613063733839470612),(624,2988723862498156331038),(626,9445872508950931939516),(627,68725181194244),(628,8389599236),(646,14647174186978827886626),(661,66527701794852),(667,169330495225875),(668,563016479713960013),(674,1720507013413077083),(691,3252551),(721,229256563744853),(729,28991832146),(761,68727597604893),(776,2523141),(778,25636249679),(782,27716763730),(783,3547457),(787,3252489),(788,3318025),(796,188022595969046),(798,28253634642),(799,28723396690),(800,8120664084),(809,3514649),(810,3219739),(813,3514715),(817,3186983),(820,3383390),(824,3449129),(826,1720503715952754772),(836,3449141),(842,3449143),(847,3416379),(850,3547451),(858,3416411),(862,3383679),(864,562997787881824281),(866,3481929),(869,3219787),(875,3449173),(876,21072666650),(880,1531274456545697812),(881,3449175),(883,27985199186),(888,131957100691577),(894,3416421),(905,3416427),(908,1603350193397997645),(917,3481969),(928,3449209),(936,544997684701659216),(947,169330495225881),(949,3137913),(954,8121098343),(956,101561870416186148748034056),(958,16980353196),(962,229254751756307),(964,12617982821817884336153),(980,20669898772),(1000,210022828949734),(1013,544986138285875268),(1115,8120975442),(1120,1040453574143393993),(1122,25502392433),(1123,3375225),(1126,3383607),(1127,66526292402201),(1130,169328817528867),(1132,579387977797812130688010534940),(1138,129208120131762),(1139,13135613073079688339529),(1143,208915598581789),(1144,20670750756),(1145,3481959),(1147,66526158225433),(1157,1603335349118509092),(1159,25636331551),(1166,60479716966482),(1171,169332106354748),(1177,991342),(1180,991326),(1181,3416405),(1185,23891640325),(1187,3514709),(1190,3137657),(1191,8389599345),(1195,8120664105),(1203,3416445),(1205,68727597662268),(1208,3481897),(1210,1531271707766587417),(1211,1153054010657964233),(1213,186922815889413),(1219,208915598630941),(1220,3129423),(1222,1040453574143320214),(1226,25636298783),(1227,16980517051),(1232,8121073758),(1234,3416373),(1235,3383639),(1243,196820165517382),(1246,229256563843149),(1253,13135613054937746448420),(1270,15705358435),(1272,169330495422489),(1274,544986138151632916),(1277,8389599340),(1278,1603340847549161545),(1280,20670013476),(1281,21475319840),(1284,195719647174733),(1285,170430141227039),(1292,20670226461),(1293,195720251088973),(1294,21475319856),(1304,8892402627248079315142),(1305,23891632173),(1307,66527030861909),(1309,544989436686442532),(1311,68725651243028),(1312,1531274456680013892),(1317,1711436585126027349),(1323,3449191),(1324,169328817545236),(1328,441399498230013988),(1342,3449189),(1346,8120918103),(1347,16912449573),(1352,3129583),(1356,1657393389933281360),(1365,13758865594),(1369,21475729453),(1374,68727597793340),(1375,25635856415),(1381,1071985919434211494),(1386,126457461932231),(1392,20670013481),(1394,27985240146),(1395,126458065084500),(1398,53881573171241),(1399,25703497810),(1400,6577438802),(1409,1657386792661942313),(1412,14429905047),(1421,999917328870596761),(1429,25636511851),(1435,195720318058537),(1436,169340495020091),(1440,169330495414301),(1444,1603340846676647972),(1447,1333126515751460900),(1468,210028196233247),(1477,1270064574820999191),(1478,1080990368634101844),(1479,25502392365),(1482,8120508436),(1484,1603328201487360020),(1485,169339018444859),(1488,8781690634857772146863),(1494,128656552321223),(1503,131955623936084),(1511,1603343595455750185),(1517,25636511791),(1530,93702007797178550087516178),(1534,27985068067),(1535,28253503523),(1540,7018411948854286449054533474811925),(1542,1333127614860410916),(1552,68727597604889),(1565,25636331607),(1567,18791727109),(1572,210027525103663),(1573,2523181),(1576,9335124487216131555484),(1580,210027525103647),(1583,1531399801005580317),(1584,1531271707766693965),(1591,14295916630),(1593,139101912670395),(1594,56630352240681),(1596,1053959968133062742),(1597,1080990368768319574),(1603,1135024768069632083),(1629,1080981572541087827),(1649,131957100691567),(1654,1720513611825987708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2232267 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1382007c6cf01a9 0x42c20e8c610476 0x1cac35e858b0b1a 0x1cfc3a2873d1276) (w 0x12bc51b40218b7e 0x632022c8a71106 0x95c05180c90182 0x158c2b089950452)) (q (w 0x1cf435e893b077a 0x1cfc37e89a51896 0x5ac07e80538b7e 0x1f6061888080b7) (w 0x114194805b0042 0x2234061888e8043 0x2bbc59540218042 0x1e402c83bd014a))) (q (q (w 0x8601080e102aa 0x125405a8c3b083d 0x229c297852d17fa 0x1cf435e89a5077a) (w 0x170c39f893b12f6 0x265446c4045824e 0x2d435e818f17b6 0xef429385350a66)) (q (w 0x170c39f89a50e7a 0x840e28045024e 0x1162ea80190002 0x840228c79111d) (w 0x952010c0010032 0x2f3c17784b302fa 0xa1c62582eb0362 0x269435e8b2b107a)))) (q (q (q (w 0x1f439f873d0dfa 0x91c07040458b82 0x952022c137008a 0x14dc267801b0192) (w 0x14bc25781b1099a 0x269437e88a7107e 0x664035825480b7 0x5f203ec4f109e6)) (q (w 0x133c12a84b30962 0x2c0c1d2833d05ce 0x6dc01b807d0ab2 0x9040d88c0d03ba) (w 0x149c41e85350a66 0x2694395897100b6 0x170439f87450dfa 0xc740228127038a))) (q (q (w 0x144403b81e6806f 0x1af41338a330a26 0x1cf437e8713099a 0x22844d085c10e7e) (w 0x27b405288a71106 0x1d82022c27919c6 0x22400c87d101a2 0xdc02286f101c2)) (q (w 0x11600c80010042 0xdc02286f1024d 0xde00080210032 0x24cc4a6808319c5) (w 0x16e0408028808b 0x3ec0bf8033019d 0x384052807f02aa 0x6401b8021008a))))) (q (q (q (q (w 0x151400140218002 0xde57288a08067 0x1cf435e873f0066 0x8400c8cbb0b86) (w 0x20d40578c0c8067 0x21fc5428002808b 0xb7203ec01910f6 0x6c429b83350456)) (q (w 0x1bf44d28bfd106e 0x30ec3c985c10e7e 0xc1df890f0452 0xa3c4d280b480ff) (w 0x2654029873f04ae 0x222c3cd83bd0b7e 0x158c2b0855f00fe 0x1f42df873d0d7a))) (q (q (w 0x24cc01980210abe 0x1f61df86e68067 0x1fe1b6836f1481 0x110c1b0804307d9) (w 0x95c32a800f05ee 0x3e2b185610452 0xef407483290116 0x1e423d80a500b2)) (q (w 0x1d8435a87630dae 0x72a021c7650e56 0x46c60680150cc6 0x3cc12081b1179e) (w 0xca40218a0b0f12 0x29f4052855f0ac6 0x187c37186950ce2 0xef43b18bff0ed2)))) (q (q (q (w 0xc61d805900f2 0x84000855f0112 0xcc03c80a504f2 0xef437340158032) (w 0x28640164043895a 0x1c9c30e86d30d0a 0x2f6c20e82570086 0xb6256810b077a)) (q (w 0xb2002c1bb0009 0x10cc001808901d2 0x6402c80a50042 0x46c29a8004805b) (w 0xca4079824104ca 0x1cac03c80a501d2 0x163b4861f0eca 0x119457880e50015))) (q (q (w 0x3a4058825f04ba 0x1ea400d400b877a 0x22c063897501ba 0x1b5c02c80570c72) (w 0x11ec3b186e30d12 0x18a4335401b80f2 0x30340ee81cb007a 0x96c07982410362)) (q (w 0xca400280710016 0x1d8c34a8671014a 0x6c080847b09aa 0x1e41de876117fa) (w 0x84000800300b2 0x1e400a802d0032 0x12b409140038066 0xc00c80590112)))))) (q (q (q (q (q (w 0x1e400a802d0ec6 0x187c50e40038066 0x16fc1ec8749043a 0x265426a850510ca) (w 0x14c05a828e800b 0x1cfc4d28bbf077a 0x15842b182570b82 0x5ac4ca8021000a)) (q (w 0xdf2002c94d0032 0x39c114400b957e 0x1d2430f800b002b 0x158c2b087930b82) (w 0x21ec2e0876b10ba 0xc00c8005111e 0x2e1de8036800b 0x24ec62f828f00a5))) (q (q (w 0x16fc3a4861f0e7e 0x2c241856304ae 0x1cfc0b589950be2 0x1af400c8b8d0b7e) (w 0x1463d85bf0e7a 0xc08740059266 0x6c45a74003800a 0x141426a801f107e)) (q (w 0x1340fc40058042 0x1bf444187a3064e 0x17043a4861f0e7e 0x2fc169400b895a) (w 0x74c22382ef13ea 0xff441f80090016 0x220c0ac83bf0f46 0x159c2e0874511e6)))) (q (q (q (w 0x22842b7828d0516 0x25c435e815f000a 0xca42e087450e7a 0x6400180210002) (w 0x11fc33440059266 0x5642e080050e7a 0x125a002c0030042 0x15bc39f888300fa)) (q (w 0x170439e86bd0bde 0x2afc5014009895a 0x11dc01488a10012 0x1d2435e861f0be2) (w 0x641fe85c10e7a 0x4001800510ca 0xbdc2218430800b 0x250c02f8045077e))) (q (q (w 0x148c2928141068e 0x6dc0e7851d18a2 0xca454884bf09e6 0x1cfc35a893b0dfa) (w 0x9e43a289710e56 0x95c367828d0caa 0x5645ed8031121e 0x642e0873d0d7a)) (q (w 0x84001831d000a 0x2e8402d40098002 0x24548800b863a 0x170439e86bd097e) (w 0x2601080030002 0x1ec19a80db0701 0x1f450c825f04ba 0x157c5c6884f099a))))) (q (q (q (q (w 0x1d2430f88cd134a 0x1af45ed890f051a 0x1bf426880310e7a 0x1af42f785c10e7e) (w 0x6e00c85c10e7a 0xb8426381eb1049 0x11dc03e83350a6e 0x1cfc37e84d1134a)) (q (w 0xfb2014c3bf0b82 0x109c0a1835105de 0x3c02884470852 0x157c5c683bf0052) (w 0x1cac35a893b0652 0xa3436582790e8a 0x1cf435e8bdb121e 0x1cfc37e84d10062))) (q (q (w 0x1cf435e85ef0b82 0x1414004801b0b82 0x5640008019000a 0x38a004c0210006) (w 0x8a442488450f06 0x66c0db890f04c2 0x263446084f301b2 0x15644c4831d097e)) (q (w 0x6e0718228801f 0x2e344278c590029 0xff4007886109a2 0x2f6c466873f0dfa) (w 0x170439e86bd1312 0x17c42f784770eea 0x3e2e0873d0d7a 0x1a2005c4bf0015)))) (q (q (q (w 0x6a00ac1a50336 0x13445c68015121e 0x157c2b0800b10c2 0x1af439f86fd0ab2) (w 0x5600c85c10e7a 0x6e00580f91319 0x1cf435e80150bdd 0x64002800f0b82)) (q (w 0x2400080210006 0x2618e8aca800b 0x2c00d857f0101 0x66c0d484108017) (w 0x6c40ad825c801f 0x2407981b70482 0x262ac855f0112 0x1d9c23f84810701))) (q (q (w 0x6c42328a1904ba 0x1641df80e901e6 0x1d8c34a86890032 0x242f787690c3e) (w 0x56400080a50162 0x43c00280210006 0x1f40074009800a 0x1d8452b89b7060a)) (q (w 0x157c25685ef0ec6 0xc004800b0112 0x16405280010042 0x265c000c0050032) (w 0x160ce82128007 0x11dc2fe8009834a 0x1af400085f10072 0x1cf439f869f0006))))))) (q (q (q (q (q (q (w 0xefc01140158b86 0x6e43d884b1116 0x17a463983b50049 0x17f407881a70efa) (w 0x8625f85730a82 0x312416a829d1089 0x2624015801f043a 0x1af4466861f0bde)) (q (w 0x842e0873d0e92 0x54282858509aa 0x694048401f8002 0x30ec00d40238bfa) (w 0x1cf435e89890046 0x1cfc4d280190c22 0x5400f85c10002 0x312425783d88037))) (q (q (w 0x25dc56a800e803f 0x1392007c1a9019a 0x2eb420840259556 0x66c0d480cd004a) (w 0x792012c5fd034a 0xa2c37380ab0846 0x1a7c440885b0ad6 0x2624487801f00fa)) (q (w 0x1af446685ef0be2 0x161426a873f0e7a 0x23c428401f8b82 0x9400c801f1092) (w 0x7e001801b0002 0x1cf435e807d0ce9 0x3a014c5c10e7e 0xa2007c5fd034a)))) (q (q (q (w 0x3c014c01913da 0x7e00f80010036 0x23344878c4907b1 0x82c08e402b8d7a) (w 0x12fc28e85fd0122 0x7c016c5410ae6 0x2ac30e40338002 0x97414581c309ae)) (q (w 0x17bc4c4890f00ee 0xae35e88cd0056 0xac424813d109d 0x14142c28019118e) (w 0x6c019800f003e 0x4a40e0401b8002 0x143c0ec842d088e 0x15a42b581cd03c2))) (q (q (w 0x3a423d891d00da 0x195a00fc3bd01f6 0x23545c581e30a1a 0x2d0457086d904fa) (w 0x7c14e825f04ba 0x1a4c34286a50cb6 0x1b9c30e85b30c7e 0x7e07d80b1077a)) (q (w 0x7409585690625 0x2d0436c806713e2 0x1a143528715053a 0x18742d9863d0d26) (w 0x1e401283bf0dce 0x135400180fb003e 0x6402c80e90002 0x55407081270162))))) (q (q (q (q (w 0x8c410c401d8036 0x7b42fe83bd123a 0x2cc3b08232803f 0x7c03c800f077e) (w 0x55400e80890022 0x38400c80590002 0x3b4079400f8036 0x3c016899701f6)) (q (w 0x22007c0010036 0x17f44a685f108ee 0x66c0d482128013 0x1b640d582d88023) (w 0x269434f86e71402 0x24cc39f85690ad6 0x220442d84af0b82 0x12bc30e401b8f1e))) (q (q (w 0x26941df82bf1672 0x6c2e0873f0e7a 0x265c0048015082a 0x2600780010032) (w 0x1af42f884770009 0x42fe81a50e7a 0xbbc0be40058b7e 0x1df410083e703ea)) (q (w 0x28cc0ed40158882 0x1400480288037 0x845cd885a800b 0x108c0b640098032) (w 0x9f412981ab013e 0x17c4373804d0db2 0x265c42d829d1402 0x1414004887f15ce)))) (q (q (q (w 0x1af439f869f134a 0x170c3a4861f0e7a 0x18c00a40098032 0x24ec2fe809117fa) (w 0x16fc39f8023077e 0x1600080050012 0x66c0d481350bd1 0x12bc5764009834a)) (q (w 0xef457680f2802b 0x55400c805900f2 0x7b42fe8011000a 0x1407d800101c2) (w 0xefc00a80f28023 0x44002801900b2 0x1400180fb01c2 0x5663a80f28023))) (q (q (w 0x3ec0448079077a 0x241df8014803b 0x22400180fb003a 0x1640088541005a) (w 0x42fe800f000a 0x286c00d40018032 0x13341b986e68007 0xe37e8003095e)) (q (w 0x160be811f04a9 0x18c6258bfd0962 0x170c39f89a51276 0x2fd2007c8b70013) (w 0x54c20f40118c92 0x12640608262802b 0x1ac26f401987d6 0x11040dc401b90e6)))))) (q (q (q (q (q (w 0x7e0cd8b1a803b 0x1d9a001c0030035 0x6e000882d150e 0x1cfc0ff8c870dcd) (w 0x259c07b80010b86 0xb02010c5c30e7e 0x6c3a38653187e 0x6e2e1873f134a)) (q (w 0x30fc00d814d110d 0x170c3a387410ca6 0x251c206401b8002 0x3cc52c819d0d1a) (w 0x3ec1728127025e 0x15c15882a3018e 0x6c074808d00b2 0xf9445b401b8002))) (q (q (w 0x31c030837307d6 0x170c39f89a51276 0x21ec21f88488047 0x963c7881f110e) (w 0x224c42b88cf1059 0xd451b40298002 0xae41088190a72 0x1d9c262811f146d)) (q (w 0x23bc5c7802b018e 0x1cf44b389a5119a 0xa40b985c30e7e 0x6c01280010036) (w 0x1b0405840258002 0x23402c805700f2 0x6e000801b004a 0x27c2011c02303b5)))) (q (q (q (w 0x286c51986e1002a 0x1cfc37e893b134a 0x6a446088790b86 0x31c45b83bb077e) (w 0x1eac45581ff105a 0x230400140158002 0x259c52581a90336 0x1cfc15c86fd1276)) (q (w 0x8240b985c3157a 0x21e2001c01b002a 0x40b0882d01a6 0x30843bd84e8802b) (w 0xe00d8003002a 0x563c784e9110d 0x139a001c0010006 0x15c02c808d01d2))) (q (q (w 0x27ea001c0010006 0x66c14a401b8412 0xa604780258352 0xae0d4819b0825) (w 0xa600080291155 0xb62e185a30e7d 0xc010801b0051 0x92c0ce88e48037)) (q (w 0x8410a8a308043 0x118a010c573097e 0x324493807f040e 0x21e410d890b1692) (w 0x24ec4d289a70042 0x171439f873d0dfa 0x14142c28843150e 0x87a010c0010f56))))) (q (q (q (q (w 0x188c01e8479037a 0x1b9c29b8263066a 0x171439f873d134a 0x43d58843150e) (w 0x215c00181010652 0x6e000801b0042 0x6cc128820709a5 0x324060804f02fa)) (q (w 0x1b9c36283eb0962 0x1bf449d89a517fa 0x170c3f5873f0e8a 0x321c00d88790646) (w 0x400181011126 0x860b984e88037 0x81c0be401b8036 0x272c203825106de))) (q (q (w 0x210c5438b99166e 0x21e419184cd0002 0x44d2893b0dfa 0xa401680248053) (w 0x6c01385c50e7e 0x5600080150006 0x404680e90759 0x14f415b824e8037)) (q (w 0xe5402440258362 0x5f2016c17d0a76 0x2ffc25881b30092 0x53422b84910dae) (w 0xef404680e908e6 0x400a805900f2 0x12cc258802c8067 0x940d8821b14c2)))) (q (q (q (w 0xefc0d48294804b 0x21c04680250776 0x53c0798001004e 0x1640018033004e) (w 0x12b445b4003802a 0x22da00acc87114a 0x17cc38c81db06e6 0x1cfc4b38b8f0dfa)) (q (w 0x8c41240258b7e 0x16c425680490986 0x24ec2f984cd004a 0x16fc39f8967171e) (w 0x16fc39f86fd09a2 0x3fc50483ee8047 0x188c01f810d040a 0xdcc0d881b305a6))) (q (q (w 0x1e1432983c104a6 0x1bf449d89a5099a 0x1cfc3a388b700ba 0x229406384ad0b82) (w 0x8c00087ab105a 0x52011c0030652 0x53200ac0010006 0x1cfc3a086fd09a2)) (q (w 0x133401240278b82 0xb62e4873f004b 0x5600180270029 0x7c42b8c590021) (w 0xefc1e1838f0352 0x133435e88cd0dce 0x4042e0873f0e7a 0x425687ab07fa)))))))) (q (q (q (q (q (q (w 0x9a008c001114a 0x8c00a80110006 0x23dc01d40118006 0x1b3c1f0877902a6) (w 0x341b980510c46 0x1bf449d86e70d8a 0x1d140d881ab0366 0x562df8a3b0e7e)) (q (w 0x21e419188a5095a 0x7e00085850f56 0xb8c4738b8f02f9 0x12c437e893b12ce) (w 0x5439f85b10966 0x1e6c43882f50b7e 0x1bf42688024802b 0x542df84ad0e7e))) (q (q (w 0x16140018011003e 0xaa417c80648023 0x5602a81db0d6e 0xaa00fc3c70792) (w 0x26458480150796 0x3164424801f10f6 0x37c45b809504ea 0x23cc35e88cd171e)) (q (w 0x1d1439e8967137a 0xca43c785bf0e7e 0x21fc5738001110e 0x24e200ac0110006) (w 0x25413a401f890a 0x1cfc4b38b8f003e 0x23cc39e86bd01be 0xcb200fc5bf0e8a)))) (q (q (q (w 0xaa41d582e90612 0x8e02a81db0da2 0x66c4b5813b0039 0x764c382b90352) (w 0x26401182350195 0x26f44d2801d04ea 0x2e3c3a4861f0d8a 0x1cf435e80df12ce)) (q (w 0x51c42d874511e6 0x7c43d85bf0e7e 0x1e3c443887f10d6 0x2b9c00a80010b0a) (w 0xb12008c0030022 0x5629e82b70366 0xae422780c9147d 0x7e2568456803b))) (q (q (w 0x942011c44d0809 0x81416981ab005e 0xac400f83c30782 0x12b4011801d01d2) (w 0x23400a8001011a 0xc02c80890002 0x12400240038022 0x162d884b30962)) (q (w 0x2e3c00286110059 0x1cfc49d89a512ce 0x29c24a40058b86 0x1eac4498c87001e) (w 0x1cfc26689a51276 0xa2007c0010b82 0x312c299800f0016 0x170439f88af134a))))) (q (q (q (q (w 0xd2a007c0010006 0x26843a8822f037e 0x14c0c78995008e 0x1cfc49d87ab1126) (w 0x1af45ed87450e56 0x4600085c10e7a 0x27f400680090229 0x44005887900de)) (q (w 0x1b1449d87ab001e 0x1bf44d28c4b0e8a 0x170405d88ab0e7e 0x260008003115e) (w 0x76c3358bcf0391 0x262450c825700e6 0x2442b825d18b2 0x1af44668c4b17b6))) (q (q (w 0x1cf437e89a5099a 0x1eac45785c10e7e 0x1400084d50006 0x1cf435e8104800b) (w 0x13440a680010b82 0x170439f87410dfa 0x220a002c003000a 0xc0028887129e)) (q (w 0xf9400c40058002 0x3bc4d2893b0dce 0x14c42ec88ef0dfa 0x1640748967069e) (w 0x140468003014a 0x185454c40098002 0xfb2005c28d0452 0x7e40c682f70182)))) (q (q (q (w 0x361c7801d0152 0x345ed8b790015 0x6ac0d98a7d0dae 0xac446282c50eaa) (w 0x2435587270ec2 0x294298805901d2 0x4002808d0006 0x118c0eb81da8007)) (q (w 0x16000890f0f56 0x14157804b14b1 0x1d2430f873f134a 0x162e0873d0d7a) (w 0x10ac32b809d05a5 0x16c425984b11812 0xdbc1b184cf04aa 0x12004c05106da))) (q (q (w 0x1ad430f80091566 0x1d2413c86fd134a 0x2a1c2e080410e7e 0x8400087ab1086) (w 0x1040d3849c800b 0xb9c5ca85730172 0x60c29584ab03fe 0xc4578843150e)) (q (w 0x144fd8001000a 0xb9c47883fa800b 0x269400181ff099e 0x2a1c2e0873f0dfa) (w 0x1c04b40098002 0x149400481a101e2 0x402080030346 0xb9c0508b94800f)))))) (q (q (q (q (w 0x210c54380070a56 0x400180078346 0x25400b832e8013 0x14ec158896b0c82) (w 0x27ec00183dd0a7a 0x4b2002c0050012 0x189c01e8493066a 0xa2c0ee8257051a)) (q (w 0x2a1c5ed8241121e 0xc419487ab1086 0x1d144b8873f134a 0x142e0873d0d7a) (w 0x26002894f0002 0x1d408082410025 0x25c43a08843150e 0x170439e86bd0e8a))) (q (q (w 0x400480050b0a 0x164a780048013 0x400180070012 0xa9c4ab4005800a) (w 0x260008cec800f 0x1eac00382a508c5 0xe7c29f40078002 0x7c2005c22f0e3a)) (q (w 0x224c63781a30352 0x21a40058995121e 0x37c03b8585000e 0x2a1c075836d095a) (w 0x428288a51086 0x23cc35e800907be 0x1d1439e86fd134a 0xc2e081830e7e)))) (q (w 0x400288a5095a 0x6c07940018042 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2232267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u6 Z1073 6),Z2183,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u71 Z311 71),Z4118,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1453 u25 25) u61 61),(R u63 Z2398 63),Z3546⟩,⟨Z527,(R (R Z1744 u97 97) u114 114),(R (R Z2697 u84 84) u114 114),Z3780⟩,⟨(R u71 Z721 71),(R u70 Z1951 70),(R Z2856 u127 127),(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4022,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1126 7),Z2287,Z3341⟩,⟨⟨(R u1 Z379 1),Z4154,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1484 32),(R u112 (R Z2483 u108 108) 112),Z3593⟩,⟨(R Z578 u108 108),(R Z1794 u97 97),(R Z2751 u125 125),Z3824⟩,⟨(R u1 Z798 1),(R u71 Z2004 71),Z2903,Z3930⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4045 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u32 Z1181 32),Z2329,Z3390⟩,⟨(R u26 Z431 26),(R (R Z1529 u90 90) u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3653⟩,⟨Z633,(R Z1849 u108 108),Z2781,Z3860⟩,⟨Z907,(R u57 Z2072 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3952⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4084,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),Z2362,Z3472⟩,⟨Z481,(R u1 Z1647 1),Z2623,Z3718⟩,⟨(R u70 Z674 70),(R u6 Z1914 6),(R u63 Z2814 63),Z3882⟩,⟨Z1013,Z2124,Z3198,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4006,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1086 70),(R (R Z2195 u44 44) u59 59),Z3320⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4123,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1460,(R u112 Z2409 112),Z3566⟩,⟨(R (R Z550 u28 28) u44 44),Z1749,Z2706,Z3786⟩,⟨(R u71 Z729 71),(R u7 Z1968 7),Z2869,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4028,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1148 71),(R Z2299 u61 61),Z3357⟩,⟨⟨(R u65 Z396 65),Z4159,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u26 Z1488 26),(R u112 (R Z2487 u108 108) 112),Z3614⟩,⟨Z596,Z1799,Z2755,Z3828⟩,⟨(R u26 Z847 26),(R Z2033 u48 48),Z2908,Z3934⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4066,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1255 121),Z2337,Z3424⟩,⟨(R u26 Z440 26),Z1572,(R u50 Z2560 50),Z3660⟩,⟨(R u6 Z644 6),Z1860,Z2788,Z3864⟩,⟨Z921,(R u57 Z2080 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4088,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1371 u123 123),(R u112 Z2367 112),Z3503⟩,⟨Z496,(R u50 Z1696 50),Z2636,Z3733⟩,⟨Z682,(R u6 Z1921 6),(R u63 Z2820 63),Z3886⟩,⟨(R Z1027 u5 5),(R (R Z2140 u44 44) u58 58),(R Z3208 u125 125),(R Z3981 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4010,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u70 Z1099 70),(R (R Z2217 u108 108) u123 123),Z3324⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4129,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1476 u125 125),(R u112 Z2415 112),Z3572⟩,⟨Z556,Z1763,(R Z2721 u61 61),Z3801⟩,⟨Z739,(R u7 Z1978 7),(R (R Z2884 u52 52) u64 64),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4034 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1155 71),Z2311,Z3376⟩,⟨⟨(R u65 Z409 65),Z4165,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 (R u26 Z1494 26) 32),(R u57 (R u50 Z2496 50) 57),Z3619⟩,⟨Z612,(R (R Z1824 u44 44) u52 52),(R u50 Z2764 50),Z3835⟩,⟨(R u50 (R u26 Z860 26) 50),(R u112 Z2045 112),(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4072,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R Z2351 u48 48),Z3436⟩,⟨Z460,(R (R Z1585 u96 96) u127 127),(R (R u50 Z2566 50) u58 58),Z3696⟩,⟨(R u6 Z651 6),(R Z1875 u5 5),(R Z2801 u114 114),Z3874⟩,⟨(R (R Z947 u81 81) u84 84),(R u121 Z2096 121),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3962⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4107,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1411,Z2372,Z3510⟩,⟨Z506,Z1704,(R Z2645 u123 123),Z3749⟩,⟨(R u7 Z695 7),(R u70 Z1938 70),Z2829,Z3898⟩,⟨(R (R Z1051 u69 69) u81 81),(R (R Z2164 u108 108) u122 122),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4017,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1113 7),(R Z2222 u123 123),Z3333⟩,⟨⟨Z368,Z4136,Z368,Z368⟩,(R Z1480 u125 125),(R u112 Z2465 112),Z3578⟩,⟨Z570,Z1777,Z2745,Z3810⟩,⟨(R u112 Z772 112),(R u71 Z1999 71),Z2894,Z3922⟩⟩,⟨⟨⟨Z161,(R Z4039 u84 84),Z161,Z161⟩,(R u32 Z1168 32),(R Z2325 u125 125),Z3384⟩,⟨Z421,(R u26 Z1500 26),(R u57 Z2503 57),Z3642⟩,⟨Z622,Z1837,Z2768,Z3841⟩,⟨Z900,Z2060,(R u121 Z2944 121),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4078,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u112 Z2358 112),Z3446⟩,⟨Z474,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3712⟩,⟨(R u70 Z667 70),(R (R Z1900 u69 69) u97 97),Z2806,Z3878⟩,⟨(R (R Z975 u28 28) u52 52),(R u121 Z2109 121),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3970⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4111,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1428,Z2393,Z3519⟩,⟨Z519,Z1715,Z2681,Z3763⟩,⟨(R Z709 u31 31),(R u70 Z1946 70),Z2838,Z3902⟩,⟨(R u6 Z1065 6),(R Z2168 u122 122),Z3301,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4003,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1074 6),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨⟨(R u71 Z312 71),Z4119,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1454 u25 25) u31 31) u61 61),(R u63 Z2399 63),Z3550⟩,⟨Z528,(R Z1745 u114 114),(R (R Z2699 u84 84) u114 114),Z3782⟩,⟨(R u71 Z723 71),Z1958,(R Z2857 u127 127),Z3909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4023,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),Z2289,Z3351⟩,⟨⟨(R u1 Z383 1),Z4155,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1485 32),(R u112 (R Z2484 u108 108) 112),Z3595⟩,⟨(R Z579 u108 108),(R Z1795 u97 97),(R Z2752 u125 125),Z3825⟩,⟨(R u1 Z804 1),Z2005,Z2904,Z3931⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4046 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1186,Z2334,Z3408⟩,⟨(R u26 Z433 26),(R (R Z1530 u90 90) u96 96),(R u50 Z2547 50),Z3654⟩,⟨(R u6 Z638 6),(R Z1850 u108 108),Z2782,Z3861⟩,⟨Z913,(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3955⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4085,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1351,Z2363,Z3498⟩,⟨Z484,(R u1 Z1655 1),Z2630,Z3719⟩,⟨(R u70 Z676 70),(R u6 Z1915 6),(R u63 Z2815 63),Z3883⟩,⟨Z1019,Z2126,(R (R Z3205 u122 122) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1091 70),Z2209,Z3321⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4126,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1462,(R u112 Z2410 112),Z3568⟩,⟨(R (R Z551 u28 28) u44 44),Z1751,Z2707,Z3787⟩,⟨(R u71 Z730 71),(R u7 Z1973 7),(R (R Z2880 u52 52) u64 64),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1150 71),(R Z2301 u61 61),Z3372⟩,⟨⟨(R u65 Z399 65),Z4160,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1490,Z2488,Z3615⟩,⟨Z599,Z1803,(R u50 Z2758 50),Z3829⟩,⟨(R u50 (R u26 Z854 26) 50),(R Z2035 u48 48),Z2909,Z3935⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4067,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u121 Z1258 121),Z2339,Z3425⟩,⟨Z443,(R (R Z1582 u96 96) u127 127),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3663⟩,⟨(R u6 Z647 6),Z1866,Z2793,Z3866⟩,⟨Z924,(R u57 Z2081 57),Z3096,Z3959⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4102,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1372 u123 123),(R u112 Z2368 112),Z3505⟩,⟨Z500,Z1698,(R Z2641 u123 123),Z3735⟩,⟨Z686,(R u6 Z1923 6),(R u63 Z2821 63),Z3895⟩,⟨Z1034,(R (R Z2141 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,(R u70 Z1103 70),(R (R Z2219 u108 108) u123 123),Z3325⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4130,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1477 u125 125),Z2419,Z3574⟩,⟨Z559,Z1768,(R Z2722 u61 61),Z3803⟩,⟨(R u32 Z745 32),(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4036 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1156 71),Z2315,Z3378⟩,⟨(R u65 Z411 65),(R u32 Z1496 32),(R u57 (R u50 Z2497 50) 57),Z3620⟩,⟨Z616,(R (R Z1825 u44 44) u52 52),(R u50 Z2765 50),Z3837⟩,⟨(R u50 (R u26 Z863 26) 50),(R u112 Z2048 112),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4073,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R Z2353 u48 48),Z3437⟩,⟨(R Z468 u90 90),(R u32 Z1601 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3707⟩,⟨(R u6 Z653 6),Z1881,(R Z2802 u114 114),Z3875⟩,⟨(R (R Z948 u81 81) u84 84),(R u121 Z2100 121),(R (R Z3103 u108 108) u123 123),Z3967⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4108,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R Z1422 u84 84) u90 90) u96 96),Z2374,Z3512⟩,⟨Z510,(R u50 Z1705 50),(R Z2646 u123 123),Z3754⟩,⟨(R u7 Z697 7),(R u70 Z1940 70),Z2833,Z3899⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z2165 u108 108),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4018,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),Z2276,Z3335⟩,⟨⟨(R u1 Z370 1),Z4137,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1481,(R u112 Z2469 112),Z3579⟩,⟨Z574,Z1778,(R Z2747 u125 125),Z3816⟩,⟨(R u112 Z778 112),(R u71 Z2000 71),Z2896,Z3927⟩⟩,⟨⟨⟨Z162,(R Z4042 u84 84),Z162,Z162⟩,(R u32 Z1172 32),(R Z2326 u125 125),Z3385⟩,⟨(R u26 Z424 26),Z1516,(R u57 Z2505 57),Z3644⟩,⟨Z625,Z1841,(R u50 Z2770 50),Z3854⟩,⟨Z902,Z2064,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4079,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1322,(R u112 Z2359 112),Z3462⟩,⟨Z477,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3713⟩,⟨(R u70 Z668 70),(R (R Z1901 u69 69) u97 97),Z2807,Z3879⟩,⟨(R (R Z976 u28 28) u52 52),(R Z2112 u97 97),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3971⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4113,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1436,(R u63 Z2394 63),Z3521⟩,⟨Z521,Z1730,Z2690,Z3775⟩,⟨(R u71 Z714 71),(R u70 Z1947 70),Z2839,Z3903⟩,⟨(R u6 Z1067 6),(R (R Z2169 u108 108) u122 122),(R u112 Z3302 112),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4004,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u6 Z1076 6),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨⟨(R u71 Z313 71),Z4120,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1457,(R u63 Z2401 63),Z3563⟩,⟨Z532,Z1746,Z2700,Z3783⟩,⟨(R u71 Z726 71),(R u7 Z1965 7),Z2859,Z3910⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,(R u71 Z1144 71),Z2294,Z3352⟩,⟨⟨(R u1 Z386 1),Z4156,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u26 Z1486 26),(R u112 Z2485 112),Z3596⟩,⟨Z580,(R Z1796 u97 97),Z2753,Z3826⟩,⟨(R u1 Z811 1),Z2011,Z2906,Z3932⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4063,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1193,Z2335,Z3415⟩,⟨Z434,(R (R Z1533 u90 90) u96 96),(R u50 Z2548 50),Z3656⟩,⟨(R u6 Z641 6),(R Z1851 u108 108),Z2783,Z3862⟩,⟨Z916,(R u57 Z2076 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3956⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4086,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1353,Z2365,Z3500⟩,⟨Z490,Z1661,Z2632,Z3721⟩,⟨(R u70 Z677 70),(R u6 Z1918 6),(R u63 Z2817 63),Z3884⟩,⟨Z1022,Z2135,(R (R Z3206 u122 122) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1093 70),Z2211,Z3322⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4127,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1468,(R u112 Z2412 112),Z3569⟩,⟨(R (R Z553 u28 28) u44 44),Z1754,Z2713,Z3789⟩,⟨(R u71 Z732 71),(R u7 Z1976 7),(R (R Z2881 u52 52) u64 64),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1152 71),(R Z2302 u61 61),Z3373⟩,⟨⟨(R u65 Z402 65),Z4162,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 (R u26 Z1492 26) 32),(R u57 (R u50 Z2490 50) 57),Z3616⟩,⟨(R Z601 u5 5),(R (R Z1820 u44 44) u52 52),(R u50 Z2759 50),Z3830⟩,⟨(R u26 Z856 26),(R u112 Z2042 112),Z2910,Z3936⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4068,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u121 Z1261 121),Z2346,Z3427⟩,⟨Z451,(R (R Z1583 u96 96) u127 127),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3668⟩,⟨(R u6 Z648 6),Z1869,Z2794,Z3868⟩,⟨Z942,(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3960⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4103,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1373 u123 123),(R u112 Z2369 112),Z3508⟩,⟨Z503,(R u50 Z1699 50),(R Z2642 u123 123),Z3739⟩,⟨(R u7 Z688 7),(R u6 Z1924 6),(R u63 Z2823 63),Z3896⟩,⟨Z1039,(R Z2142 u58 58),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4012,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1105,(R (R Z2220 u108 108) u123 123),Z3328⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4134,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1478 u125 125),(R Z2434 u127 127),Z3575⟩,⟨Z561,Z1769,Z2729,Z3805⟩,⟨(R u32 Z751 32),(R u71 Z1993 71),Z2890,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4037 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1158,Z2317,Z3380⟩,⟨(R u65 Z412 65),(R u32 Z1497 32),(R u57 Z2499 57),Z3629⟩,⟨Z618,Z1826,(R u50 Z2766 50),Z3839⟩,⟨(R (R (R (R Z895 u81 81) u84 84) u90 90) u114 114),(R u112 Z2051 112),(R u121 Z2942 121),Z3944⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4074,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R u112 Z2356 112),Z3443⟩,⟨(R Z472 u90 90),(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2594,Z3708⟩,⟨(R u70 Z661 70),Z1886,(R Z2804 u114 114),Z3876⟩,⟨Z952,(R u121 Z2102 121),Z3158,Z3968⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4109,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R (R Z1423 u84 84) u90 90) u96 96),Z2380,Z3514⟩,⟨Z512,(R u50 Z1707 50),Z2678,Z3756⟩,⟨(R u7 Z701 7),(R u70 Z1941 70),Z2835,Z3900⟩,⟨Z1057,(R (R Z2166 u108 108) u122 122),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4020,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1120 7),Z2280,Z3337⟩,⟨⟨(R u1 Z373 1),Z4138,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 (R u26 Z1482 26) 32),(R u112 Z2471 112),Z3589⟩,⟨(R Z575 u108 108),Z1780,(R Z2748 u125 125),Z3817⟩,⟨(R Z786 u96 96),(R u71 Z2002 71),Z2897,Z3928⟩⟩,⟨⟨⟨Z163,(R Z4043 u84 84),Z163,Z163⟩,(R u32 Z1174 32),(R Z2327 u125 125),Z3386⟩,⟨Z425,Z1517,(R u57 Z2506 57),Z3645⟩,⟨(R Z627 u69 69),(R Z1847 u108 108),(R u50 Z2771 50),Z3858⟩,⟨Z903,(R u57 Z2067 57),Z3052,Z3950⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4080,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R (R Z1344 u25 25) u28 28) u31 31) u59 59),Z2360,Z3469⟩,⟨Z478,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3715⟩,⟨(R u70 Z670 70),Z1905,(R u63 Z2808 63),Z3880⟩,⟨(R (R Z977 u28 28) u52 52),Z2117,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3972⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4114,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1450 u25 25) u31 31) u61 61),Z2395,Z3522⟩,⟨Z522,(R (R Z1742 u97 97) u114 114),(R (R Z2695 u84 84) u114 114),Z3776⟩,⟨(R u71 Z717 71),(R u70 Z1949 70),Z2844,Z3904⟩,⟨(R u6 Z1069 6),Z2170,(R u112 Z3304 112),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1077 6),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4121,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1459,(R Z2404 u48 48),Z3564⟩,⟨Z538,Z1748,Z2704,Z3784⟩,⟨(R u71 Z727 71),(R u7 Z1967 7),Z2863,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1146 71),(R Z2297 u61 61),Z3353⟩,⟨⟨(R Z391 u25 25),Z4158,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u26 Z1487 26),(R u112 (R Z2486 u108 108) 112),Z3613⟩,⟨Z590,(R Z1798 u97 97),(R u50 Z2754 50),Z3827⟩,⟨Z845,Z2023,Z2907,Z3933⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4065,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1210 u84 84) u96 96),Z2336,Z3422⟩,⟨(R u26 Z437 26),Z1571,(R u50 Z2551 50),Z3658⟩,⟨(R u6 Z642 6),Z1852,Z2787,Z3863⟩,⟨Z919,(R u57 Z2078 57),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3957⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4087,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1370 u123 123),(R u112 Z2366 112),Z3501⟩,⟨Z493,Z1693,Z2633,Z3722⟩,⟨(R u70 Z679 70),(R u6 Z1920 6),Z2818,Z3885⟩,⟨(R Z1025 u5 5),(R (R Z2138 u44 44) u58 58),(R (R Z3207 u122 122) u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1097 70),Z2214,Z3323⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4128,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1471,(R u112 Z2413 112),Z3570⟩,⟨Z554,Z1760,Z2716,Z3792⟩,⟨Z735,(R u7 Z1977 7),(R Z2883 u64 64),Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4033 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1153 71),Z2304,Z3375⟩,⟨⟨(R u65 Z405 65),Z4163,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 (R u26 Z1493 26) 32),(R u57 (R u50 Z2493 50) 57),Z3617⟩,⟨(R Z602 u5 5),(R (R Z1823 u44 44) u52 52),(R u50 Z2760 50),Z3833⟩,⟨(R u50 Z858 50),Z2043,Z2911,Z3939⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4071,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R u26 (R Z1290 u25 25) 26) u28 28),Z2348,Z3433⟩,⟨Z454,(R (R Z1584 u96 96) u127 127),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3689⟩,⟨(R u6 Z650 6),(R Z1874 u5 5),(R Z2800 u114 114),Z3873⟩,⟨(R (R Z945 u81 81) u84 84),(R u121 Z2093 121),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3961⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4104,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1374 u123 123),(R u112 Z2371 112),Z3509⟩,⟨Z504,(R u50 Z1701 50),(R Z2644 u123 123),Z3746⟩,⟨(R u7 Z691 7),(R u6 Z1925 6),(R u63 Z2824 63),Z3897⟩,⟨Z1045,(R (R Z2143 u44 44) u58 58),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4015 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1110,(R (R Z2221 u108 108) u123 123),Z3331⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4135,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1479 u125 125),(R u112 Z2464 112),Z3577⟩,⟨Z565,Z1772,Z2736,Z3806⟩,⟨(R Z761 u48 48),(R u71 Z1997 71),Z2891,Z3921⟩⟩,⟨⟨⟨Z141,(R Z4038 u84 84),Z141,Z141⟩,Z1163,(R Z2323 u125 125),Z3382⟩,⟨Z417,(R u26 Z1499 26),(R u57 Z2502 57),Z3641⟩,⟨Z619,Z1828,Z2767,Z3840⟩,⟨Z898,(R u112 Z2054 112),(R u121 Z2943 121),(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4075,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u112 Z2357 112),Z3445⟩,⟨(R Z473 u90 90),(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2607,Z3710⟩,⟨(R u70 Z664 70),Z1892,(R Z2805 u114 114),Z3877⟩,⟨(R (R Z973 u28 28) u52 52),(R u121 Z2106 121),Z3178,Z3969⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4110,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R Z1427 u84 84) u90 90) u96 96),Z2382,Z3515⟩,⟨Z516,(R u50 Z1710 50),Z2679,Z3757⟩,⟨(R u7 Z704 7),(R u70 Z1944 70),Z2836,Z3901⟩,⟨(R u6 Z1063 6),(R (R Z2167 u108 108) u122 122),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4021,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1122 7),Z2283,Z3339⟩,⟨⟨(R u1 Z377 1),Z4153,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1483 32),(R u112 (R Z2482 u108 108) 112),Z3591⟩,⟨(R Z577 u108 108),Z1789,(R Z2750 u125 125),Z3823⟩,⟨(R u1 Z795 1),(R u71 Z2003 71),Z2902,Z3929⟩⟩,⟨⟨⟨Z164,(R Z4044 u84 84),Z164,Z164⟩,(R u32 Z1178 32),(R Z2328 u125 125),Z3388⟩,⟨Z428,(R (R Z1528 u90 90) u96 96),(R u121 Z2525 121),Z3652⟩,⟨(R Z628 u69 69),Z1848,Z2777,Z3859⟩,⟨Z905,(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3951⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4081,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R (R (R Z1345 u25 25) u28 28) u31 31) u59 59),Z2361,Z3470⟩,⟨Z480,(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨(R u70 Z673 70),(R u6 Z1912 6),(R u63 Z2811 63),Z3881⟩,⟨Z1004,Z2122,(R (R Z3184 u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4117,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1451 u25 25) u31 31) u61 61),(R u63 Z2396 63),Z3524⟩,⟨Z526,(R (R Z1743 u97 97) u114 114),(R (R Z2696 u84 84) u114 114),Z3778⟩,⟨(R u71 Z720 71),(R u70 Z1950 70),Z2845,(R Z3905 u84 84)⟩,⟨(R u6 Z1071 6),Z2181,(R u112 Z3307 112),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
