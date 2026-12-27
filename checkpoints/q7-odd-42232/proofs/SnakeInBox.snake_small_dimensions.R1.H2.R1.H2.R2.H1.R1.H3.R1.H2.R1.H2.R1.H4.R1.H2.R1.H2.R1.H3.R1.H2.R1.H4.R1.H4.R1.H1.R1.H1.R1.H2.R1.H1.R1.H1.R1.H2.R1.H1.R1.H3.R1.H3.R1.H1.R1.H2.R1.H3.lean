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
private def s2232427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139271) (lf 155653) (lf 155653)) (lf 12684992683) (lf 14698586323) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 136901614297241) (lf 68725718605853) (lf 3227913)) (node (lf 119857371906203) (lf 46734412161093) (lf 195720318304324) (lf 3522871)) (node (lf 368677) (lf 7315497035) (lf 139104396091627) (lf 3506535))) (node (node (node (lf 110512261243017) (lf 11274616849) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 990909030104334484) (lf 17181909224)) (node (node (lf 30238650343447) (lf 136351925076026) (lf 30238650343447) (lf 30238650343447)) (lf 855787295844155546) (lf 14832804045) (lf 3162391)) (node (lf 10805813397) (lf 56630687883331) (lf 1044962122311188646) (lf 3162439)) (node (lf 127005875314855) (lf 15906480325) (lf 7584211047) (lf 3457393))) (node (node (node (lf 1679505) (lf 15704342545) (lf 1679505) (lf 1679505)) (lf 91882494582086001678942224) (lf 122060220809366) (lf 1153060608667254972)) (node (node (lf 18143619768341) (lf 138552693194836) (lf 18143619768341) (lf 18143619768341)) (lf 8389107741) (lf 12913148743045081579550) (lf 3178785)) (node (lf 10805829783) (lf 1477224663142154308) (lf 1117020816129196200) (lf 3342673)) (node (lf 101716705222793) (lf 14966989007) (lf 132507192058031) (lf 3187075))) (node (node (node (lf 113261375897744) (lf 128653061865496) (lf 113261375897744) (lf 113261375897744)) (lf 169328817504276) (lf 121510733439179) (lf 3195139)) (node (node (lf 828746454143238280) (lf 131957099724906) (lf 828746454143238280) (lf 828746454143238280)) (lf 21475328048) (lf 140752388227232) (lf 3260715)) (node (lf 10805829785) (lf 1663051) (lf 1062978719843958954) (lf 3277149)) (node (lf 12550791339) (lf 16174948559) (lf 132507192107241) (lf 57349)))) (node (node (node (node (lf 172037) (lf 12482723847) (lf 172037) (lf 172037)) (lf 15906250925) (lf 51132995624981) (lf 1859795)) (node (node (lf 5704425491) (lf 126456051843126) (lf 5704425491) (lf 5704425491)) (lf 1531963) (lf 12839492372788973043740) (lf 3244301)) (node (lf 4093878299) (lf 97926090784102505085681668) (lf 195720318058532) (lf 3506491)) (node (lf 30239724216359) (lf 6241755205) (lf 139104127639725) (lf 3441003))) (node (node (node (lf 237585) (lf 12482723857) (lf 237585) (lf 237585)) (lf 12819226795) (lf 52232641470487) (lf 140754200363192)) (node (node (lf 47832447049751) (lf 119860189937736) (lf 47832447049751) (lf 47832447049751)) (lf 499771) (lf 16980353181) (lf 3375385)) (node (lf 14832345237) (lf 98531217821735768159698950) (lf 132506789404873) (lf 3408201)) (node (lf 127005875364007) (lf 5436465227) (lf 7449960551) (lf 3424627))) (node (node (node (lf 112161730035856) (lf 16643981329) (lf 112161730035856) (lf 112161730035856)) (lf 797232803100295312) (lf 52233044189267) (lf 3129454)) (node (node (lf 1261021641035644936) (lf 131955757547606) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100906021021) (lf 14967038159) (lf 3211559)) (node (lf 12819095707) (lf 1477224663142137864) (lf 59930565173323) (lf 3473749)) (node (lf 8560118005452542083208) (lf 16040714443) (lf 1080995317913796782) (lf 3416479))) (node (node (node (lf 663569) (lf 100066832859176) (lf 663569) (lf 663569)) (lf 170427993604118) (lf 122610245001371) (lf 3260675)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 175925887369248) (lf 876643) (lf 3309873)) (node (lf 1400997) (lf 12175256455500821782594) (lf 68727060930667) (lf 3342687)) (node (lf 1417261) (lf 8855378520966094717072) (lf 132507192074449) (lf 11274616837)))) (node (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 5704491029) (lf 138550679928886) (lf 5704491029) (lf 5704491029)) (lf 1414163272302936090) (lf 14832853197) (lf 3162383)) (node (lf 6241394717) (lf 14228750533) (lf 1612349146651181094) (lf 3408193)) (node (lf 10846928735012546469894) (lf 14027432139) (lf 1135039063399415980) (lf 3309933))) (node (node (node (lf 368645) (lf 14227767313) (lf 368645) (lf 368645)) (lf 16040583343) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 118208171548823) (lf 136352864600136) (lf 118208171548823) (lf 118208171548823)) (lf 4094124077) (lf 1826911) (lf 3490073)) (node (lf 2214846491) (lf 127008023109831) (lf 128108608430249) (lf 3539273)) (node (lf 1333091880732508196) (lf 5302214727) (lf 7449960495) (lf 3252619))) (node (node (node (lf 647215) (lf 92369177608216) (lf 647215) (lf 647215)) (lf 1499315) (lf 52232909905995) (lf 25636487262)) (node (node (lf 101715094462613) (lf 128657491050586) (lf 101715094462613) (lf 101715094462613)) (lf 138551150084252) (lf 17248805073) (lf 3375401)) (node (lf 14966841503) (lf 114912455614601) (lf 13355938164705535475786) (lf 3408215)) (node (lf 58827831894059) (lf 8781650092566125297862) (lf 1974385) (lf 3539325))) (node (node (node (lf 1712273) (lf 117659019165736) (lf 1712273) (lf 1712273)) (lf 105015777091735) (lf 999920078253801626) (lf 3416479)) (node (lf 50031738707987) (lf 5033746499) (lf 7181459523) (lf 3473717)) (node (lf 1859751) (lf 129207314784459) (lf 8389533805) (lf 3424613)) (node (lf 7315234859) (lf 5704933443) (lf 132507057660081) (lf 14227767301)))) (node (node (node (node (lf 40134926082057) (lf 16643981319) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 120960574963908) (lf 3080313)) (node (node (lf 14228357269) (lf 119859250413626) (lf 14228357269) (lf 14228357269)) (lf 103916399583387) (lf 139103053766869) (lf 3293455)) (node (lf 10805813403) (lf 56629748359235) (lf 131407277777063) (lf 3547567)) (node (lf 12282306727) (lf 14027432133) (lf 1957999) (lf 3342703))) (node (node (node (lf 630829) (lf 14630469649) (lf 630829) (lf 630829)) (lf 7583703087) (lf 122609976631447) (lf 141304224653501)) (node (node (lf 117658348617879) (lf 126458065109076) (lf 117658348617879) (lf 117658348617879)) (lf 499757) (lf 6376087631) (lf 3244315)) (node (lf 6375596059) (lf 126458200178887) (lf 136904835670185) (lf 3391821)) (node (lf 128104447402121) (lf 7449862223) (lf 132507192090855) (lf 3449251))) (node (node (node (lf 1695889) (lf 116558433779736) (lf 1695889) (lf 1695889)) (lf 20670021668) (lf 12765570287955625000986) (lf 17249018097)) (node (node (lf 88520954912905) (lf 128658296356966) (lf 88520954912905) (lf 88520954912905)) (lf 105015844192414) (lf 140752388325584) (lf 3506473)) (node (lf 2214846489) (lf 936859236700815496) (lf 130307900137643) (lf 3359067)) (node (lf 102816082665643) (lf 12396576851988690042896) (lf 1657386792662171696) (lf 3441023))) (node (node (node (lf 1812127763) (lf 131952670539816) (lf 1812127763) (lf 1812127763)) (lf 855785096552431766) (lf 51133398294605) (lf 3547567)) (node (lf 120407194837147) (lf 46734143692867) (lf 7315677253) (lf 3408183)) (node (lf 1351717) (lf 1679437) (lf 68727060930605) (lf 3359079)) (node (lf 4094009381) (lf 5839151123) (lf 9445818464107210014928) (lf 15704342533))))) (node (node (node (node (node (lf 548869) (lf 10200743943) (lf 548869) (lf 548869)) (lf 15906218155) (lf 14698602707) (lf 9445818463007429755056)) (node (node (lf 1677893651) (lf 116560447045686) (lf 1677893651) (lf 1677893651)) (lf 136901614182553) (lf 68725718556749) (lf 3293449)) (node (lf 1286173) (lf 5167980613) (lf 195720318304292) (lf 3359035)) (node (lf 11611218085) (lf 5436448837) (lf 132507057873101) (lf 3539303))) (node (node (node (lf 92369178460297) (lf 11275477032) (lf 92369178460297) (lf 92369178460297)) (lf 12819243183) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 846779546229620890) (lf 16980353237) (lf 3211543)) (node (lf 12684894365) (lf 56630687948871) (lf 1071984270166769830) (lf 3211591)) (node (lf 12282355879) (lf 15906611405) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 1417373) (lf 15704662122) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 118211594469526) (lf 139104060407996)) (node (node (lf 18143619768329) (lf 119861129461846) (lf 18143619768329) (lf 18143619768329)) (lf 8389107757) (lf 14967070935) (lf 3211553)) (node (lf 12819112095) (lf 12101424440460528091144) (lf 1117024664621220008) (lf 3375445)) (node (lf 128105521225897) (lf 16040730831) (lf 131407411994831) (lf 3219847))) (node (node (node (lf 139273) (lf 131951596797976) (lf 139273) (lf 139273)) (lf 1499191) (lf 121510733439131) (lf 3219847)) (node (node (lf 828750302635278472) (lf 136355146301546) (lf 828750302635278472) (lf 828750302635278472)) (lf 21475328032) (lf 140752254009504) (lf 3309867)) (node (lf 10805813401) (lf 58829979623499) (lf 1071985919098699946) (lf 3342685)) (node (lf 15772016811) (lf 14027432137) (lf 141303419363565) (lf 139269)))) (node (node (node (node (lf 303109) (lf 13422362631) (lf 303109) (lf 303109)) (lf 12684992677) (lf 46734814781461) (lf 1859763)) (node (node (lf 1946361877) (lf 128655075131446) (lf 1946361877) (lf 1946361877)) (lf 33539064422427) (lf 12839492372788972978204) (lf 3260685)) (node (lf 6241361947) (lf 117111747322053) (lf 1892455) (lf 3522875)) (node (lf 56628003282983) (lf 7315497029) (lf 139104396091597) (lf 3457387))) (node (node (node (lf 368657) (lf 12483436602) (lf 368657) (lf 368657)) (lf 16040452267) (lf 47834326425623) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 126457259802696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094124077) (lf 139103053717709) (lf 3408153)) (node (lf 14832607389) (lf 118211393167559) (lf 132506789404841) (lf 3424585)) (node (lf 1035927981531660455) (lf 5436465223) (lf 61030076833871) (lf 3473779))) (node (node (node (lf 253969) (lf 16644186232) (lf 253969) (lf 253969)) (lf 1080961229026328720) (lf 52233044189259) (lf 3129438)) (node (node (lf 1261025489527685128) (lf 136353804124246) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916332482716) (lf 14967038111) (lf 3227943)) (node (lf 14966579355) (lf 114912455614661) (lf 59930565173291) (lf 3490133)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 1080995317913600174) (lf 3441021))) (node (node (node (lf 1187977) (lf 102265856147496) (lf 1187977) (lf 1187977)) (lf 170427993604118) (lf 120410684874907) (lf 3285391)) (node (node (lf 32437539397651) (lf 138555109113976) (lf 32437539397651) (lf 32437539397651)) (lf 4765294659) (lf 811075) (lf 3375413)) (node (lf 1859749) (lf 12175328513094859710530) (lf 8389501035) (lf 3514795)) (node (lf 3288703019) (lf 1728595) (lf 141303419347177) (lf 12214255621)))) (node (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 1433647) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 83418980732527781374738436) (lf 109963645616186) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 172627285327898) (lf 16980353243) (lf 3211535)) (node (lf 4093878293) (lf 116561924391109) (lf 1612345298024710182) (lf 3440961)) (node (lf 10847144907794660253702) (lf 13758980293) (lf 1080994218401956012) (lf 3342701))) (node (node (node (lf 630789) (lf 14228267092) (lf 630789) (lf 630789)) (lf 8781505959783715651750) (lf 1540282755446259734) (lf 208915598639164)) (node (node (lf 118209782161559) (lf 138551887888456) (lf 118209782161559) (lf 118209782161559)) (lf 4094124061) (lf 52232909938767) (lf 3522841)) (node (lf 2214846487) (lf 117661570236615) (lf 136905372803273) (lf 3162443)) (node (lf 1333088032240467976) (lf 6375989323) (lf 7449927759) (lf 3375481))) (node (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1532083) (lf 52232909905947) (lf 141304224751857)) (node (node (lf 88520954929289) (lf 131956025983066) (lf 88520954929289) (lf 88520954929289)) (lf 105015911309487) (lf 17248805025) (lf 3408169)) (node (lf 8191210140627843104918) (lf 128107132035269) (lf 13355938164705535475754) (lf 3424599)) (node (lf 1342104577880981547) (lf 1712209) (lf 62129856946225) (lf 3359103))) (node (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (lf 855785096552530086) (lf 990912328639266970) (lf 3449251)) (node (lf 10404224882845128286226) (lf 5570617411) (lf 15772475619) (lf 3506485)) (node (lf 1466539) (lf 129207314800843) (lf 7584194637) (lf 3457381)) (node (lf 3288703013) (lf 5704933395) (lf 141303419314385) (lf 14362001413)))) (node (node (node (node (lf 79790579942186610048679940) (lf 16912449543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154468903) (lf 990909030104334484) (lf 3080313)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 121510733455517) (lf 3326223)) (node (lf 10537361557) (lf 47834058006599) (lf 128108608413863) (lf 3490115)) (node (lf 15503532199) (lf 14832771277) (lf 62129856929895) (lf 3375473))) (node (node (node (lf 9887797121271134814212) (lf 14630920282) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703017) (lf 118211661586583) (lf 140754468831452)) (node (node (lf 117659959230615) (lf 128657088397396) (lf 117659959230615) (lf 117659959230615)) (lf 499741) (lf 6376087583) (lf 3277083)) (node (lf 6375596055) (lf 1646665) (lf 1117024664621465800) (lf 3457359)) (node (lf 128104984289445) (lf 100949364644900102929465414) (lf 132507192090831) (lf 3473785))) (node (node (node (lf 1433759) (lf 117657945423896) (lf 1433759) (lf 1433759)) (lf 20670021652) (lf 12765561280206010400794) (lf 141304157634800)) (node (node (lf 101715631349909) (lf 131956831289446) (lf 101715631349909) (lf 101715631349909)) (lf 105015844126878) (lf 122060556337312) (lf 3522857)) (node (lf 2214830105) (lf 1044945627757707400) (lf 1071986469458690250) (lf 3391835)) (node (lf 12550774955) (lf 12396716465226540220432) (lf 13577312605488510795824) (lf 3473791))) (node (node (node (lf 5570224147) (lf 136350717116456) (lf 5570224147) (lf 5570224147)) (lf 855784546461073558) (lf 68725718605909) (lf 3383707)) (node (lf 120409073885339) (lf 4899512387) (lf 7315677221) (lf 3424567)) (node (lf 3020234789) (lf 5436448843) (lf 8389501005) (lf 3408231)) (node (lf 7315234853) (lf 6107586627) (lf 9445818464107210014896) (lf 16107044869))))) (node (node (node (node (node (lf 1161964988953313284) (lf 11274616839) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 11879686309) (lf 1744981) (lf 811091)) (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 101717040758936) (lf 68725718556701) (lf 3178765)) (node (lf 2214830107) (lf 5704851525) (lf 195719646969892) (lf 3391803)) (node (lf 11544101029) (lf 6241787981) (lf 132507057873069) (lf 3359083))) (node (node (node (lf 109961364504713) (lf 12214255633) (lf 109961364504713) (lf 109961364504713)) (lf 16040468655) (lf 1761367) (lf 17181909176)) (node (node (lf 47832447000599) (lf 116561655005256) (lf 47832447000599) (lf 47832447000599)) (lf 855786745484361882) (lf 14832803997) (lf 3227927)) (node (lf 14832378013) (lf 98530627489893313900199942) (lf 1071983720075411622) (lf 3227975)) (node (lf 15503581351) (lf 8707854109071898132676) (lf 7584211023) (lf 3359091))) (node (node (node (lf 1679517) (lf 16107044881) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 122060220711062) (lf 1153060608667254972)) (node (node (lf 18143619751945) (lf 126458199326806) (lf 18143619751945) (lf 18143619751945)) (lf 8389107741) (lf 14967070927) (lf 3277089)) (node (lf 14966595743) (lf 1477220814650114056) (lf 1925227) (lf 3391829)) (node (lf 6789194545579406164104) (lf 13893198023) (lf 131407411994799) (lf 3375485))) (node (node (node (lf 270353) (lf 136349643374616) (lf 270353) (lf 270353)) (lf 20804198438) (lf 121510733373595) (lf 3227907)) (node (node (lf 828750302635262088) (lf 138554169589866) (lf 828750302635262088) (lf 828750302635262088)) (lf 175925887369248) (lf 1859683) (lf 3178801)) (node (lf 725166411895472272) (lf 58829979639883) (lf 1941613) (lf 3277151)) (node (lf 129205167055019) (lf 16174948557) (lf 132507192107217) (lf 1187845)))) (node (node (node (node (lf 565253) (lf 14227767303) (lf 565253) (lf 565253)) (lf 15906218149) (lf 51132995510293) (lf 1728691)) (node (node (lf 46731190542357) (lf 131953610063926) (lf 46731190542357) (lf 46731190542357)) (lf 172627352576042) (lf 12839492372788570325020) (lf 3293453)) (node (lf 2214830101) (lf 13691846853) (lf 61029808365607) (lf 3350935)) (node (lf 56628540153895) (lf 7315628109) (lf 139104396091565) (lf 3178861))) (node (node (node (lf 630801) (lf 13422362641) (lf 630801) (lf 630801)) (lf 12819226791) (lf 1540282755446358086) (lf 68726792364093)) (node (node (lf 84023517546408279781031942) (lf 128656283091016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4094124061) (lf 139103053717661) (lf 3424537)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 136904835915977) (lf 3457353)) (node (lf 1384489) (lf 6376005711) (lf 61030076833839) (lf 3506547))) (node (node (node (lf 385041) (lf 16912449553) (lf 385041) (lf 385041)) (lf 1080961229026295952) (lf 52233044189211) (lf 25636487262)) (node (node (lf 1261025489527668744) (lf 138552827412566) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 138551150198956) (lf 122610245099727) (lf 3260711)) (node (lf 12819095703) (lf 128106595147973) (lf 61030076801067) (lf 3539285)) (node (lf 1400875) (lf 16040714439) (lf 1080995317645164718) (lf 3473789))) (node (node (node (lf 1319057) (lf 109962437656616) (lf 1319057) (lf 1319057)) (lf 170427993604118) (lf 999920078253867210) (lf 3293443)) (node (lf 50031738724379) (lf 5033730115) (lf 7181492323) (lf 3391797)) (node (lf 1400999) (lf 12175328519692063694914) (lf 7315742797) (lf 3375461)) (node (lf 3020251173) (lf 5839167571) (lf 132507057856721) (lf 12482723845)))) (node (node (node (node (lf 581639) (lf 15704342535) (lf 581639) (lf 581639)) (lf 3288719403) (lf 12544200348022960848916) (lf 3080313)) (node (node (lf 117108525703317) (lf 116560715481146) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559963) (lf 14832853149) (lf 3244303)) (node (lf 6241361941) (lf 1630279) (lf 128108608643271) (lf 3473729)) (node (lf 10847144912193109417990) (lf 14832738507) (lf 1135037413930401964) (lf 3285391))) (node (node (node (lf 368669) (lf 14362001425) (lf 368669) (lf 368669)) (lf 1450033) (lf 12617996332616565440534) (lf 1711436585126035516)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 8389107771) (lf 6376087639) (lf 3162395)) (node (lf 6375612447) (lf 126457663258823) (lf 136905372803241) (lf 3195211)) (node (lf 1333091880732508168) (lf 6375989319) (lf 7449927727) (lf 3408249))) (node (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 4093943829) (lf 50033349713947) (lf 17249050873)) (node (node (lf 101715631349911) (lf 136354072559706) (lf 101715631349911) (lf 101715631349911)) (lf 105015911309471) (lf 17248788641) (lf 3424553)) (node (lf 1318945) (lf 128106595131529) (lf 13355929156955920744490) (lf 3473751)) (node (lf 1342130966160048171) (lf 62127843434569) (lf 62129856716849) (lf 3383707))) (node (node (node (lf 1812111379) (lf 126455112319016) (lf 1812111379) (lf 1812111379)) (lf 855785096552530070) (lf 999919527894007962) (lf 3482023)) (node (lf 10404368998033204142098) (lf 97322144410151951708749891) (lf 1892579) (lf 3522869)) (node (lf 1859755) (lf 119860593524939) (lf 7584194605) (lf 3506533)) (node (lf 4094042157) (lf 6107619411) (lf 141303419314353) (lf 14630469637)))) (node (node (node (node (lf 79791760533807327459983364) (lf 10200743953) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468971) (lf 120960574963860) (lf 3080313)) (node (node (lf 30238247673875) (lf 128655343566906) (lf 30238247673875) (lf 30238247673875)) (lf 855787295844221098) (lf 139103053766861) (lf 3490067)) (node (lf 12684861595) (lf 56630151028807) (lf 1071984270166999238) (lf 3178821)) (node (lf 100617059377319) (lf 15906513101) (lf 7584211051) (lf 3408241))) (node (node (node (lf 1286289) (lf 15435874321) (lf 1286289) (lf 1286289)) (lf 7583703085) (lf 122609976533143) (lf 140754468831420)) (node (node (lf 117659959279767) (lf 131955623329876) (lf 117659959279767) (lf 117659959279767)) (lf 1024061) (lf 6376054863) (lf 3408159)) (node (lf 10551960966121102983190) (lf 40136939708425) (lf 1117024664621465768) (lf 3178833)) (node (lf 101716168319113) (lf 14027448523) (lf 132507192090799) (lf 3506553))) (node (node (node (lf 1695903) (lf 119856968712216) (lf 1695903) (lf 1695903)) (lf 20669825044) (lf 12765570287405265141786) (lf 3162371)) (node (node (lf 101715631349897) (lf 136354877866086) (lf 101715631349897) (lf 101715631349897)) (lf 105015575691422) (lf 140752388325536) (lf 3195179)) (node (lf 10625473221738958618640) (lf 1044949476249747592) (lf 1071986469458690218) (lf 3490139)) (node (lf 15772000427) (lf 14027448525) (lf 1657386792661942320) (lf 3506559))) (node (node (node (lf 5570256915) (lf 138549740404776) (lf 5570256915) (lf 5570256915)) (lf 101717107875993) (lf 51133398294557) (lf 3178761)) (node (lf 120409073901723) (lf 5167947843) (lf 6644342821) (lf 3473719)) (node (lf 3020234789) (lf 5167996997) (lf 8389500973) (lf 3424615)) (node (lf 7315365933) (lf 6107586579) (lf 8892402629997261095088) (lf 16643981317))))) (node (node (node (node (node (lf 73733) (lf 12214255623) (lf 73733) (lf 73733)) (lf 12685025453) (lf 51132995625029) (lf 24831082578)) (node (node (lf 46731190509587) (lf 119858981978166) (lf 46731190509587) (lf 46731190509587)) (lf 136351858360472) (lf 12839352759550854397980) (lf 3195149)) (node (lf 1946378261) (lf 5704884293) (lf 1603340847549022244) (lf 3440955)) (node (lf 1368103) (lf 7315529805) (lf 139104127639757) (lf 3391851))) (node (node (node (lf 109962438246537) (lf 12215001142) (lf 109962438246537) (lf 109962438246537)) (lf 11745452199) (lf 52232641470535) (lf 16712007864)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 16980353229) (lf 3277079)) (node (lf 12684861589) (lf 98531217785703672605851654) (lf 136905372803303) (lf 3375433)) (node (lf 15503646887) (lf 1695823) (lf 7584210991) (lf 3391859))) (node (node (node (lf 1679533) (lf 16107315312) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 1794139) (lf 25636487262)) (node (node (lf 1261025489527685140) (lf 128657222615126) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139100906021037) (lf 14967070879) (lf 3162407)) (node (lf 10671579287) (lf 1477224663142154248) (lf 61030211084331) (lf 3424597)) (node (lf 8560081976655523119240) (lf 14966972619) (lf 1080995317913796814) (lf 3391869))) (node (node (node (lf 401425) (lf 138548666662936) (lf 401425) (lf 401425)) (lf 20804198422) (lf 122610245066907) (lf 3252619)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 21475229728) (lf 843875) (lf 3244337)) (node (lf 1368229) (lf 58829979607107) (lf 7584194667) (lf 3318163)) (node (lf 15772115115) (lf 16174948553) (lf 141303419363561) (lf 10200743941)))) (node (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 15906349229) (lf 1531274456545771588) (lf 15168323762)) (node (node (lf 5704458261) (lf 136351656640566) (lf 5704458261) (lf 5704458261)) (lf 172627352576026) (lf 14832853205) (lf 3326221)) (node (lf 4093911069) (lf 14228717765) (lf 1612349146651181126) (lf 3375425)) (node (lf 56628540203047) (lf 100344827939109294114947140) (lf 1135039063399416012) (lf 3244397))) (node (node (node (lf 237573) (lf 13422960712) (lf 237573) (lf 237573)) (lf 16040452263) (lf 1540282755446358038) (lf 208915598770268)) (node (node (lf 100615985504407) (lf 131954818023496) (lf 100615985504407) (lf 100615985504407)) (lf 8389107771) (lf 9298154428528259072156) (lf 3473689)) (node (lf 1302559) (lf 127008023060679) (lf 136904835915945) (lf 3490121)) (node (lf 26940786663461) (lf 7449747535) (lf 7449960527) (lf 3539315))) (node (node (node (lf 647185) (lf 16912621692) (lf 647185) (lf 647185)) (lf 12550856883) (lf 51133398278171) (lf 25636487262)) (node (node (lf 88520954929301) (lf 126458467762266) (lf 88520954929301) (lf 88520954929301)) (lf 138551150198940) (lf 17248805085) (lf 3309863)) (node (lf 14966579351) (lf 128107132035271) (lf 61030076604459) (lf 3359063)) (node (lf 58827831877675) (lf 16040845519) (lf 1076488969238724782) (lf 3506557))) (node (node (node (lf 1450129) (lf 116559507521576) (lf 1450129) (lf 1450129)) (lf 105015777091751) (lf 999920078253867162) (lf 3350935)) (node (lf 50031738740763) (lf 5570601027) (lf 6913024067) (lf 3424565)) (node (lf 1466535) (lf 120410416455883) (lf 7315742765) (lf 3391845)) (node (lf 4094009387) (lf 6107603027) (lf 141303419347153) (lf 13422362629)))) (node (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1531274456545656852) (lf 3080313)) (node (node (lf 10470228117) (lf 117660227125306) (lf 10470228117) (lf 10470228117)) (lf 103916399648923) (lf 121510733455565) (lf 3260687)) (node (lf 6241624093) (lf 47833655337027) (lf 131407277777095) (lf 3522881)) (node (lf 11745435815) (lf 15906480331) (lf 1135039063399170220) (lf 3309935))) (node (node (node (lf 630813) (lf 14362484822) (lf 630813) (lf 630813)) (lf 3288719401) (lf 122609976631495) (lf 141304224653533)) (node (node (lf 100066162573463) (lf 119860995244116) (lf 100066162573463) (lf 100066162573463)) (lf 68723570860077) (lf 52232909938719) (lf 3195163)) (node (lf 2080595991) (lf 126458200129735) (lf 132506789159081) (lf 3293515)) (node (lf 1333091880732491784) (lf 7449731143) (lf 110620845065368920025317422) (lf 3424633))) (node (node (node (lf 1433745) (lf 109961363914776) (lf 1433745) (lf 1433745)) (lf 169328817504276) (lf 12765570287955625001034) (lf 17249050865)) (node (node (lf 101715094462601) (lf 138553095848026) (lf 101715094462601) (lf 101715094462601)) (lf 105015844192430) (lf 17248690337) (lf 3457321)) (node (lf 2214846493) (lf 1044949476249747652) (lf 131407546245323) (lf 3490135)) (node (lf 11745468587) (lf 62127843418185) (lf 1657386792662171728) (lf 3408255))) (node (node (node (lf 5570207763) (lf 128654135607336) (lf 5570207763) (lf 5570207763)) (lf 828762948696850582) (lf 1810525) (lf 3514795)) (node (lf 102815008792731) (lf 1613893) (lf 1925347) (lf 3359031)) (node (lf 1017911383730471076) (lf 128656686547147) (lf 68727060930637) (lf 3539301)) (node (lf 7315267629) (lf 5839151171) (lf 132506789224625) (lf 15435874309)))) (node (node (node (node (lf 79791760605864921497911300) (lf 10201735192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 117112082825364) (lf 141303956185273)) (node (node (lf 47830433718291) (lf 131953878499386) (lf 47830433718291) (lf 47830433718291)) (lf 855787295844221082) (lf 139103053766813) (lf 3277077)) (node (lf 14832345243) (lf 56630687899719) (lf 1071984270166999206) (lf 3342661)) (node (lf 127005338443943) (lf 14832738501) (lf 62129856929839) (lf 3441009))) (node (node (node (lf 1417361) (lf 15436226662) (lf 1417361) (lf 1417361)) (lf 7583703081) (lf 122060220809414) (lf 140754468700348)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 8389107757) (lf 6376054815) (lf 3490079)) (node (lf 10805829787) (lf 44535120437257) (lf 1080992019110232232) (lf 3211601)) (node (lf 128105521160357) (lf 14027448519) (lf 132507192058063) (lf 3539321))) (node (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 169328817504276) (lf 122610379350219) (lf 3187075)) (node (node (lf 720660063086346376) (lf 138553901154406) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094042145) (lf 1153043565163184288) (lf 3244331)) (node (lf 10805829789) (lf 1044949476249731208) (lf 1071986469458493610) (lf 3195229)) (node (lf 129205167038635) (lf 14027448521) (lf 1657386792527724592) (lf 3539327))) (node (node (node (lf 10109185061857406386195) (lf 102266795671606) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 136901614297257) (lf 68725718605901) (lf 3211529)) (node (lf 102265185861787) (lf 5704818755) (lf 7315431461) (lf 3506487)) (node (lf 335909) (lf 6241755211) (lf 110016824881924623630434348) (lf 3457383)) (node (lf 11879686315) (lf 14430150867) (lf 9445818464107209818288) (lf 16912449541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110a476c0210391 0x66c29048ef8166 0x1e943ea87b291e3 0x1f2a479c6070c2a) (w 0x23de31788f58ce6 0x1a4a47cc69300a5 0x1402986610f86 0x10fa47ec18f11f7)) (q (w 0xaf431848ff865e 0x122481c5711203 0x184a482c5890b0e 0x242633d89078f66) (w 0x5e4281490b8e9e 0x243e3ea86f6921b 0x1f0434249118f66 0x14489c03b0cba))) (q (q (w 0x1248bc091122b 0x198c343465d8cba 0x246634986878076 0x158c10783970091) (w 0xb24482491b8aba 0x247e24e8048923b 0x244e00281811225 0x183a490c67b0e85)) (q (w 0x1bb412d492389e6 0x24843a749258ce2 0x249e047842f0822 0x99a494c18d04c9) (w 0x19d43b9492b814a 0x972497c501125b 0x1e8c3bf49318102 0x23f249ac6fd1267)))) (q (q (q (w 0x1ed249bc0a9014e 0x24ee3b789398f92 0x24f6306829708dd 0x5da49fc3970c75) (w 0x80c0244941830e 0x8c40304943872e 0x1e163ea8784928b 0x24042a889478f8a)) (q (w 0x15424a4c4e90ad6 0x14824a5c4e90ad6 0x154a4a6c19b0a5e 0x158a4a7c4e90ace) (w 0xf344a2495183ce 0x1ccc3e0871c928b 0x1cce10a81d28e3b 0x96c17180c104cd))) (q (q (w 0x19cc375870f0df6 0x254e3e987d90cf6 0x124aac3ff0881 0x255e331866109d6) (w 0x181a49fc395127d 0x139c281495987de 0x2576182850492b7 0x1bac4afc7d50ef1)) (q (w 0x25860c6825d0a26 0x1b824b1c2b504b1 0x259e35d89658f2a 0xbc00080f303a6) (w 0x16ac28749698062 0x2b40ca832309da 0x110a2d5c0010fc2 0xcbc29685210c12))))) (q (q (q (q (w 0xd141d5834892d7 0x1ff44b587ef12db 0x6343f987f70c32 0x1ca43da85ab014a) (w 0x1bb433d86710ef2 0x2400382570dd6 0x61c04d800d0016 0x166429485228b57)) (q (w 0x1f4c11f86490ff6 0x1ff430e87b30cf6 0x18824b7c32f12d6 0x25ce29389718cb2) (w 0x25b24bac23f0ff6 0x18743dd86750e5a 0x25bc3f789750ffa 0x2940c687f30fee))) (q (q (w 0x61c04d800d000e 0x25de30e87fc92df 0x1b8402985ab03a9 0x19ac34986a30d92) (w 0x1f8435b86bb0cc6 0x16ae10d80310fc6 0x25b2370c3ef0fe1 0x1fda4b6c00d000e)) (q (w 0x24e4376497592ea 0x110a4bcc6191273 0xfbc209497b87fe 0xcbc4bd87f112fb) (w 0x1d1439683450fde 0x1ed43dd86710cea 0x199c392861d0652 0x1ff44b780530d2a)))) (q (q (q (w 0x6343f987f712ea 0x1c00187e1014a 0x26c3f1800d0012 0x25a414585ab01ea) (w 0xbc09b80010436 0x25fe3e9864892df 0x260e3d989818cf6 0x11dc22b49858c3a)) (q (w 0x340058504930f 0x262e4b687ee9313 0x1bc433a87731311 0x7540ca84ed04ae) (w 0x198c33586dd0d9a 0x109405686a30d4e 0x2c00480010fc2 0x192a4c4c21b0062))) (q (q (w 0x1ecc4c6c67b0fa6 0x181a4c8c61d131f 0x10b418a852109ca 0x1e94394898b0a5a) (w 0x1bb433d86710e9e 0x26443fe82570dd6 0x199c34a80530966 0x1f843fb81950d96)) (q (w 0x61c3f1800b0012 0x95a4c5c3f50436 0x264e00580090dd6 0xfd425983230859) (w 0x75427686068967 0x14c34986630dba 0x19ec3a787a50966 0x1fcc1fa898b1326)))))) (q (q (q (q (q (w 0x16ac07a896f1312 0xbc3f180010fc2 0x86c4b4828b0062 0x25ac4bb4031826e) (w 0x16ae3d887248967 0xd1402983290d2a 0x1cbc25987ef12da 0x1b6433a86770f76)) (q (w 0xc3f081b70dae 0x1f8c006800b000e 0x14824b7c7f30fee 0x132c2704977865e) (w 0x19c437682569313 0x2400381b70da6 0x1ee43ec42578016 0x95a4cac7531317))) (q (q (w 0x4dc10d89690516 0x181428240318062 0x1fc43a2876f0826 0xcbc3da897b0ce2) (w 0x3400580090966 0x19d43dd861c84af 0x12ce4b6872d0517 0xd144b4c6770e5d)) (q (w 0x187419487bd132f 0x14c34a86670e4a 0x3400380030fc2 0x95c3f784b30fc6) (w 0x6240c687f70fe6 0xe04d8137030e 0x12ce38182df0519 0x1ff2333c76f0a09)))) (q (q (q (w 0x6244b7800312ea 0x61c09b809b031a 0xa2e14586d68007 0x12ca392c32f12f5) (w 0x12ce16f89930cf6 0x25be005800904b9 0x19c436984b3036d 0x1adc079896f0dda)) (q (w 0xc05686a30cc6 0x2c00380010fc2 0xe0188137005e 0x1f9416a82d300c1) (w 0x1fb23f2c24f04f6 0xe9e1d387e50966 0xa343f2c67b0e05 0x1adc25980f292eb))) (q (q (w 0xe9c02986930cc6 0xbc3f180010fc2 0xe9e0c387eb042e 0x12ce33886ed12dd) (w 0x2941d381b70da6 0x26c00580070006 0x1b2a001c031026e 0x65434a80318f62)) (q (w 0xe9e3f187e100a6 0x1dbc365c4e70a09 0x2c30c87b50ce2 0xc742874993801a) (w 0x264e4c987f69333 0x14144cdc93b0c31 0x267e006800b133b 0xd143f8831512f5))))) (q (q (q (q (w 0x19d43a2872d0826 0x18143da87bb0ce2 0x95c3f7899f0c32 0x95e0068009000e) (w 0x1ecc4cfc7d50fa5 0x268e2d089849343 0x1fcc0c382571325 0x16844a9864884af)) (q (w 0x19643ff87fb057a 0x1bc24c9c6210caa 0x97428289a5925a 0x139429049a789ce) (w 0x1dcc1a28505062a 0x1bc433886750e52 0x24003825d0dda 0x25ac3f7800d0016))) (q (q (w 0x1d124b5c9930fee 0x1dac37949938f92 0x1d224d5c74b1353 0x104c4d6c7730f46) (w 0x26c618a8442935f 0x1ca4303834507d6 0x1dbc33d86710f4a 0x2c00385050eda)) (q (w 0x195431249b3801a 0x199e3388666936b 0x26ca4dbc6770e95 0x14bc3f787f709ce) (w 0x95c3fe896b0a72 0xc3f481870136 0x1bb412e42578fe6 0x18643da896b8f92)))) (q (q (q (w 0x1c0c154828c9367 0x86c4b786eb0cf6 0x1adc36680f30322 0x1a8c35386630cd6) (w 0x43f08257015a 0x60018137005e 0x185a12bc9a10c2d 0x1d14331c6710f6a)) (q (w 0x1b3633c86f48cd7 0x1bd600580091365 0x1c0e34985b500a5 0x9da3f0c48f08dd) (w 0x1ff413f89b384a2 0x1fac3f481870dea 0x26ee4bc82589373 0x26e23f0c4010fc1))) (q (q (w 0x26c0018001014a 0xe2cc851e8003 0x192a484c9090ded 0xa2c0d949b98962) (w 0x26f625884408517 0x1baa4dfc6710ef5 0x97413289c1921e 0x1b4a4e1c00b0012)) (q (w 0x1dcc36546678cce 0x3400586f10cea 0x2716005800904ba 0x271e006800912f9) (w 0x1fdc4d9c1a11365 0x6ca4e2c27f138a 0x97437686710da6 0x1fa40058009000e))))))) (q (q (q (q (q (q (w 0x26c4e187eb138a 0x637a87fd0002 0x1ed44e1c7c90f8d 0x272630e8633138b) (w 0x181c37587d50f49 0x273633a86d69397 0x104a4e7c2af0c65 0x9fc31249d187da)) (q (w 0xb842e9863093a7 0x1f4c38887cb0c92 0x275633d86710ce6 0x275e3a187450e8e) (w 0x2766006800913a1 0x1bac37689d50ddd 0x2c00482bd04c2 0x169432349d58ff6))) (q (q (w 0x10b41db864693b7 0x277e4c686ea93bb 0x1fdc11f85270ff5 0x2c003818d036e) (w 0x12ce25986aa93c3 0x1a4c35bc7c30d6d 0x1922349c05301ea 0x3324f1c64b0772)) (q (w 0x400480070966 0x19cc3db86148003 0x1edc3dc87128967 0x1ad63e086b493cb) (w 0x1c3a3dbc6730f6d 0x10624f3c6f70faa 0xcbc22249e98616 0x19cc37d826493d7)))) (q (q (q (w 0x14cc31049ed8fb2 0x27c62d0864893df 0x14b44f687fb0fee 0x19224f9c6210a66) (w 0x265c3ee49f59316 0x27de32587ef132f 0x1ef4358c76b0d61 0x27ee2c6804893f3)) (q (w 0x1ca43b7c7c90edd 0x27fe261844093fb 0x104c4e383eb0fea 0x280e12b86469403) (w 0x191a502c7c90dd9 0x28143884a07875e 0x282e18a850e9413 0xb8a506c5270c41))) (q (q (w 0x24843e94a0f8e22 0x284e11680609423 0x180250ac32f0a39 0x1dbc3694a17879a) (w 0x139c33381b69433 0x1fa43fd87f7047e 0x188413f85330a5a 0x3400580070c4a)) (q (w 0x286e0d0851e8ccf 0x287627385a10a21 0x143a50fc4e70a25 0x288e2d08a2189ce) (w 0x1bba512c8f50e8d 0x162c4fd4a2791ea 0x3400586ca93f7 0x19ec3b685049453))))) (q (q (q (q (w 0x11643fa4a2b8fa6 0x28be5138632945b 0x1b52518c99f0ed9 0x16cc32346d58f72) (w 0x1b6e33c86da9467 0x241c33d8779143d 0x139c2b88506946b 0x195432c87ff0ff6)) (q (w 0x192c3e9867b0eda 0x34005832f0fee 0x265c32545078962 0x141c3f7800d000e) (w 0x255422184b1062a 0x141e3f9809b07fe 0x265e00680091401 0x254423d836108b5))) (q (q (w 0xfac30484030fea 0x16743f684410ff2 0x192415784b10b32 0x1f4c3ac89d70c96) (w 0x1fec4cb87430cf6 0x1fc432a86590ffe 0x1fcc000809b0a0e 0x275e2b8862e8a0f)) (q (w 0x1fa43f5818d13e5 0x14b429c86670fee 0x1c4fb89f38c42 0x110c2588315001a) (w 0x28b24fbc3ff12aa 0x12c426183eb08ee 0xf4c222844309c6 0xd141a48155062a)))) (q (q (q (w 0x1d643558729019a 0x1d0c3a2867b0ce2 0x265c0068009000e 0x27dc3f889f30fde) (w 0x26c00087f30a0e 0x141e51487f68003 0x1572355c40313fd 0x27543ff49978c16)) (q (w 0xe9a4eac6550cb2 0x6cc0db8237063e 0x1fbc3f4896d068a 0x2c312866704fe) (w 0x1cb436b87eb001a 0x2406686af0cea 0x1dcc51443a7800e 0x1bc429386750fee))) (q (q (w 0xb7c11f82610ff6 0x1fc2357c00b0012 0x138c23b84a3082e 0xd2415e83d30ffe) (w 0x1bb43a2872f04c2 0x1b4c36c86710cee 0x1fbc3f486af036e 0x1894310866704fe)) (q (w 0x340058009000e 0x27543f583a702aa 0x600080a50146 0x1a6a1d3c2b5051d) (w 0x1da4333c0530cde 0x1a6e1d68a068cdf 0x600086f50ff9 0xabc357c5710c61)))))) (q (q (q (q (q (w 0x1b6618f850e8daf 0xf741d2472f89da 0x192433a87da87bb 0x257c3b647698ee6) (w 0x27ce11f81b692db 0x1d3a4f0c9e10365 0x1ee43a949f78faa 0x27fe4ca842c8ea7)) (q (w 0x1db2500c23f05c1 0x1f243694a078faa 0x27564ea87fc945b 0x1884005800713c1) (w 0x97437686710da6 0xa0414187eb0fd2 0x43f3800b0012 0x27563fe89d50c4a))) (q (q (w 0x18bc4f0c99f0f89 0x28e6279851c946f 0x1d2433a87730a09 0x28f62d086d89477) (w 0x28fe27281870a3d 0x38a520c56b0ff1 0x69c13b44d389a6 0x29160c385249487)) (q (w 0x291e264832b0889 0x104a396c7a30e59 0x19ac4ec4a498cd6 0x29360cc82769497) (w 0x17e2525ca4b0fe1 0x1802527c603044a 0x28b43764a51848a 0x28b6302895c8ddb)))) (q (q (q (w 0x247a529c32d0a39 0xe7c188491f893e 0x17040d2851e94ab 0x29660d081ca94af) (w 0x18fc31e84ad13f5 0x2976200846e94b7 0xb3616780430599 0x140a167c3930621)) (q (w 0xd8c48a4a5f934a 0x115c07680f106ce 0x1e5a530c1cf08b2 0x14c2db86990ece) (w 0x14044d6840e8f2f 0x198c3e34a63860a 0x299647b87708cc7 0x23c12d4a678a02))) (q (q (w 0x29ae15e863294d3 0x1f3c536c9b70821 0x29b653687bc8f9f 0x10b2537c56b0c5d) (w 0x197c32e4a71863e 0x19c43e389008cbb 0x29ce30c87b50cbf 0x140253ac9af0a01)) (q (w 0x23c2084a77860a 0x1a1401d4a7987da 0x29ee0d0827a8d0b 0xb8a53ec2a904b1) (w 0x23c4e84a7f8552 0x2a06045825a93a3 0x1922541c5a90a21 0x19ec3e98a858b52))))) (q (q (q (q (w 0x184c544c7b3150f 0x2a3605482669517 0xb82547c0a50861 0x2a460fc81f383e6) (w 0x198248cc91900a5 0xaec17146618f86 0x56c04580c69527 0x2a562b38500818f)) (q (w 0x27d437d4a9789d2 0x18c254dc2651533 0xc1c2804a9d8ad6 0x99a54fc4e90ada) (w 0x63428949119222 0x2a8e2b286429543 0x18ea322c6570c89 0x2a9e2b28aa58cae))) (q (q (w 0x1402554c3f70cb9 0x23d43b84aab8606 0x104c49087a491eb 0x2a72490c3ef12b2) (w 0x19642ff4aad91ea 0x2ac62d4850e955f 0x1db42814ab3863e 0x19e633c8716956b)) (q (w 0x26ba38bc7df05c6 0x140a55bca77060a 0x2aee2748ab99336 0x18fa55ec4e90a05) (w 0x69c2904abf8926 0x2b0e0d385249583 0x1042562c3ed11e5 0x266c4ae4ac787da)))) (q (q (q (w 0x2b2e13f82769593 0x1baa566c59d0c8d 0x9fc52c4acf93ee 0x183a568c06f00d6) (w 0xfb42074ad382d6 0x2b5e153825895ab 0x103a56cc4b10ca1 0x8fc2ec4adb860a)) (q (w 0x2b3e567825a95bb 0x10ba485c90b085d 0x27dc3d94adf814a 0x2b8e182882e95c3) (w 0x1bfc33b8757085d 0x20dc1f6882704ce 0x392572c09b1066 0x2b941408ae78132))) (q (q (w 0x2b96036806b007a 0xfb45728927103d 0x11dc258809b106e 0x242c42549279066) (w 0x20dc1f684b1124e 0x972485c09b1066 0xc541ac492782fe 0x8fc0da4ae585ee)) (q (w 0xbdc0bf86ca95d3 0x1ac18f882f06b2 0x27ca575c31500e2 0x20bc423801902fe) (w 0x2bac41f852d0a4e 0x2bb60bf826095d7 0x208c3108aeb0859 0x1dcc56f882704fe)))))))) (q (q (q (q (q (q (q (w 0x19c433a874f0da6 0x1d0c3a287490cf6 0x19d61f6808f158e 0x1bcc33b874b158d) (w 0x20cc41b817f04ba 0x37c14180811046 0x1ac2678675103e 0x20cc258847700da)) (q (w 0x133c312890b106e 0xbdc1ac8ae28ceb 0x1d14216840f062a 0x1ed433d86710e9e) (w 0x19d442586170f66 0x12c423b807100d6 0x19d6419883707da 0x19de3a887c90f4d))) (q (q (w 0x1d1633d87a50c0d 0x1d3e3ab876b0dfd 0x156a3b9c2a9051d 0x20fc42187a589e6) (w 0x2b8e2d0859d1217 0x1862575c4b11321 0x2bbe0478a6d94da 0x192c3ee89b7081d)) (q (w 0x26944ae4af1860a 0x20ba579c17f04b2 0xfbc310852d15e2 0x2bd63dc877c95e3) (w 0x1ee437d4af78fb2 0x192a57cc7d90df7 0x2b9428749ed93da 0x19cc3a1877d082a)))) (q (q (q (w 0x191c3e987d90cf6 0x1ac140881f011e 0x1e9a572c5a100e2 0x181c28889bf937e) (w 0x2b944138afb831a 0x139c2e885a10a7e 0x1db2572c1ad107e 0x2bfe4ae8afd8e8a)) (q (w 0x2b944238533105e 0x2b9641f84e702fe 0xc1420b8a110c95 0x14e440f882f011e) (w 0x2bc457288230506 0x2bac42586250c42 0x133c261883b07de 0x19d441984b108ee))) (q (q (w 0x2846047825c8ceb 0x2b96197852d06b9 0x1402578c07100d6 0x1f643234b018aca) (w 0x2c163be86731607 0x256a37bca070ded 0xbdc20f4a0782fe 0x25ee059897a960f)) (q (w 0x18f2583c081160d 0x26c2584c2a70aca 0x13dc4a849b18136 0x2c2e0bf825892a3) (w 0x1f1233ac4a30ce9 0x2c3e3198b0d931a 0x12c423b8b11857a 0x275a33ac675109e))))) (q (q (q (q (w 0x27843194b138cc6 0x2c5e2b88846962b 0x1f4c33d87c513ad 0x1f4c3ea879a9633) (w 0x96258ec5d71637 0x5fc58fc7d10d9a 0x19ec3e2862e9643 0x14d4310467b8ef2)) (q (w 0x19c43e38a6a8ef3 0x2c8e2b886348ce3 0x19ce33986ef1615 0x29aa517ca2f04b1) (w 0x251c2a94b258cc6 0x2c9e1ff88fe928f 0x2ca617b81790a09 0x143a595caf904cd))) (q (q (w 0x10b43aa87a30efe 0x192a596c31f0eff 0x1a540294b2f8fb2 0x99c49b82648d2b) (w 0x2cc625a8990926f 0x29456f874f04cd 0x2cd64ff86469667 0x2af259bc5a1063e)) (q (w 0xc7c5104b398ace 0x19ae335840e9677 0x26a63a589a904b5 0x6da59ec3ff087d) (w 0x1954270433f867e 0x1e863d187a0967f 0x19225a0c4b5131d 0x11dc5924b438b32)))) (q (q (q (w 0x13d43074b25909e 0xffc5a3c253168b 0x2d2e0cd851e9693 0x166411f88230a5e) (w 0xabc32482e109ea 0x288c41f8b491056 0x1f243be87d30e22 0x1f143e387b90faa)) (q (w 0x15c418a862f0f96 0x212c32c8847087e 0x13844278477164a 0xffc33a807100da) (w 0x16642d0890a9057 0x115c3238acd06c2 0x1f143ea87590fa6 0x165c2b884b50c5e))) (q (q (w 0xfc0208659108e 0x212a3e9c3f5109e 0x20ac41b87d31662 0x1b4270883b08ee) (w 0x210a3e9c67500e2 0x15942b585fd0b72 0x2b8a415c07100de 0x2bdc325490b8b32)) (q (w 0x1ea25a6ca2315c7 0x262e30386471316 0x1c525a7c4e70b42 0x24cc3aa4b518f42) (w 0x1f4e25187d296a7 0x16402083751215 0x18dc423884b130a 0x12bc2708657167e)))))) (q (q (q (q (q (w 0x1b401e80410fa6 0x124c3e9c67500e2 0x2cfe18283409217 0x15725aac305082d) (w 0x13cc4214b578b32 0x2d662d0859d107e 0x15725adc5710bad 0x1c020b9c60f02e6)) (q (w 0x1bec13347018e32 0x1f4a5afc7cb16bb 0x242c5924b61891e 0x1cae3dc872a964b) (w 0x19ee2b8867b1445 0x5ca5b1cb5f14d5 0x16745ac88430b2e 0x100c01f80410b32))) (q (q (w 0x2c64324403f908e 0x138432c8847007e 0x213c038806d08ee 0x20dc592884b0fa6) (w 0x8fc173403f8cea 0x1ab63dc86ac82e7 0xfe3e98493007d 0x25fa58cc7b90ee1)) (q (w 0x1f144bfc7d50b3a 0x211c2b484770c5e 0x2c96421890b109e 0x183a5acc48f1065) (w 0x19645924b65849e 0xc145ac4b258c42 0x1f2c3dc87710a02 0x213c3e984770c5e)))) (q (q (q (w 0x298a5acc56709d2 0x2d6424c883307da 0x211c41784e90ace 0x210c59285270a5a) (w 0x210e01f87d308ee 0x23de20788f70e8d 0x20cc1f68b25860a 0x242c4278571091e)) (q (w 0x149c2968847105e 0x2d663e9803f08ee 0x2d9e27983330a39 0x2c923a3c7b90e8d) (w 0x16e44238b258ae2 0x16423b833b16ce 0x20cc1f68b59084a 0x1f4c249884f091e))) (q (q (w 0xd7a421c03f1086 0x123c421882f0622 0x1f4c038806b0082 0xc7c33d404196b2) (w 0x20fc423803f08ee 0x1dc428048438082 0x1f2c1ac87b905ee 0x15c433d862f062a)) (q (w 0x211c421882f09ce 0x1c403584770cb2 0x1b42708041107e 0x106427867500e2) (w 0x10233dc23f0bbd 0x28ec20740419216 0x211c294882a8ee3 0x20bc3e3862f0ae2))))) (q (q (q (q (w 0x19ac3da83050f92 0x123c41983ed0c26 0x212c01f87d308ee 0x20fc485884f0082) (w 0x181c33b842c9057 0x210e09389fa8cef 0x25b6287896d0a01 0x1eaa51dc9a504b1)) (q (w 0x1f04348492f925e 0x181c4df850e8d23 0x28640d949bf863e 0x139c27488d89433) (w 0x2d9e1bb847096b3 0x2da60bf8a3b140d 0x24be182892f12b1 0x1dc25b5c3ff0839))) (q (q (w 0xfbc56d4771860a 0x1dc61f7877095b7 0x1d2c4ac876b0f59 0xd123a5c3ef081e) (w 0x1e9c303495993fa 0x27f62738a628f4f 0xb2a531c2af1139 0x1225b6c045008e)) (q (w 0x1225b7c4a70952 0x17f25b8c4ad0956 0x2dce19983bf079a 0xa7415182d50201) (w 0x27d43be4b75849e 0x27d627a8ac08efb 0x192a560cb1d0c91 0x16c16b4b77897e)))) (q (q (q (w 0x24fc02442d785b2 0xb66236820f023a 0x100424c863f14ba 0x114021859296f3) (w 0x2df60d3827a96f7 0x1c825bfc1a104e5 0x11c2c847218f82 0x47448d458f8b1e)) (q (w 0x1e722c8c2a5053a 0x246e2ec86311386 0x156a5c0c4e70a21 0xfd445b4b838b06) (w 0x2e1e201860e970b 0x191a5c4c1e70539 0x14e43144b8b8b52 0x2e3e1f184da971b))) (q (q (w 0x2e463e487c70c61 0x27843184b93854e 0x2e5e2d088b8972b 0xa725ccc02106bd) (w 0x22ea5cdc16f02da 0x20412d4b9d8ace 0x265e4cb829c973f 0x10ca330c6610009)) (q (w 0x1d3e05282690e9e 0xa7a5d0c5690c61 0x1f1c3574ba38c1a 0x12cc3cf47c78f92) (w 0x2e9e3028500974b 0x2ea625a83f50859 0x1a3601d87670d19 0x14925d5c11504b5))))))) (q (q (q (q (q (q (w 0x87c1324bad89e6 0x1a463488052975f 0x2ec62c185850091 0x1e1a5c8cb910f69) (w 0x1ee437747878f92 0x3925d9c2590ddf 0x2e4430b4bb58042 0x2ede19783569723)) (q (w 0x10fa3c5c7a30f15 0xcc42924bb98806 0x2ef602382d09777 0xdda5dfc1ff0495) (w 0x1bc1254bc18726 0x1cce0f587328497 0x9320b2c06d02c9 0x1bc124424d80de))) (q (q (w 0xfa603883e88493 0x2efa568c52f15a1 0x1c00f406f80de 0xf6e03483da803f) (w 0x7200dc0070035 0x13d44a6401d800e 0xf6603483d8929b 0xc9a184c00d0611)) (q (w 0x541944327802a 0xc9600a83248653 0x6420cac0130329 0x4c0c941918026) (w 0x2b600880ac8327 0x572049c0090125 0x19c120415d80ca 0x2ae00880aa8483)))) (q (q (q (w 0x2df252bc4f514ad 0xa0c5c64b7d84a2 0x1cbe2cd872e971b 0x25b247ec01311f9) (w 0x13a4497496d89ce 0x19963328004977f 0x12334c6690009 0x1a2c01d40058cda)) (q (w 0x1a26344803a8cdb 0x14a01dc68f0075 0x1a64029468b8d2e 0x1fe34e807e80a7) (w 0x4f2347c6bd0279 0x1c6c17a413d8d7e 0xe3e39c838e85eb 0x181a1ddc73b0775))) (q (q (w 0x1ea430346978f56 0x1a763d686068d33 0xeea303c7af0c0d 0x1dac3ab43bb8f46) (w 0x1afe3b5875c8d7b 0x4f203fc76b00fd 0x1dac17a413d8ed6 0x1ace38c86b285eb)) (q (w 0x1d62385c7190e15 0x1f2438247198faa 0x1c6e3e4875a8e0b 0x1e9a1c7c7c9071d) (w 0x1ee434c47398f92 0x1a863e086a08d33 0x1b72363c7c10d8d 0x1f0c39a46dd8f86))))) (q (q (q (q (w 0x1cee3e1875e8e6b 0x1a92340c7b10d01 0x1ec433246a58f62 0x19a63ca86688ccb) (w 0x1a2a336c7950cd9 0x1d9c341468b8f2a 0x1cde3b387368d07 0x14a002c7670009)) (q (w 0x1c3401d40538ece 0x7e007801e8077 0x7200dc00f0035 0x18c00f401d801e) (w 0x6e031801a803f 0x1ba00ec0630039 0x5f44ad406f8442 0x1c364f382e08443))) (q (q (w 0x1d5e2ad82030ac5 0x10623acc52d0c4d 0x10041b8845f061a 0x1d6e0bf896288bf) (w 0x1d762ad87570b2d 0x1d6c3afca270c61 0x10623b3c2b50ae2 0x221a3b5c41f0252)) (q (w 0x9a3cac85d014a 0x53c05c402780d6 0x179c2f5855a8f47 0x15c42b588e08f4f) (w 0x1eae27485008f53 0x2d643d6c56b0a01 0x1ec60a580fe8f5f 0x2a0a2cdc59b0aa1)))) (q (q (q (w 0x2ec42ae47b989da 0x69429247c183ce 0x8ac11781768f87 0x1f5600c81b68f93) (w 0x1642541c56b1115 0xaa45854bc383ce 0x23124efc9df178b 0x1ce25e3c73909ce)) (q (w 0x139c45c4bc989ce 0x2bee2738afa9797 0x2f125e6c307081d 0x2f463038bcf8d9a) (w 0x192c5e9c7390fad 0x2f5e3eb864a97ab 0x8825ecc6a50d29 0xbfc1934bdb8ade))) (q (q (w 0x2f7e3758bc497bb 0x189241dc83b00c1 0x14b43104be18502 0x2f96078891497c7) (w 0x24e04986690d3d 0x2f1234fc4e90e71 0xf341994be792f2 0x2fae33c87de97d3)) (q (w 0x23ea5f6c23f0bb9 0x2fbe1fe83fb01de 0x9625f8c18d0f71 0xac61588bf382f6) (w 0x239a5fac0b304e9 0x17fa5fbc87b1402 0xaa412d4bf987a6 0x2ff60c588fa97f7)))))) (q (q (q (q (q (w 0x13c45ffc3fb0e71 0x300e05984409803 0x2c1c12e4c0587fe 0x2c1e3b78a050a0a) (w 0x301e41e88131231 0x30262bf803b0f25 0x2552605c3fd0cc9 0x1972606c4b10136)) (q (w 0x2f12607c3f107e6 0x102c2824c119382 0x1c2c3ef440b8c0a 0x30562ce86489827) (w 0x107260bc4791799 0x11ca60cc4010932 0x12449f8c1b8f62 0x10045bc8c19024e))) (q (q (w 0x126431f863b041e 0x30761e38bc096f3 0x11ba60fc9050c79 0xb6631f863b05b2) (w 0x1422349c21d0d25 0x5fc4dd4c2182fe 0x308e00c81b49377 0xacc612c09104b5)) (q (w 0x30a61f68698984f 0x1572615c3ed085d 0x96a616c4f703ba 0x13c434c4a099412) (w 0x13a44634c2f87e2 0x3d44b381d49863 0x30ce182850892cf 0x1d1261ac0890825)))) (q (q (q (w 0x30bc0ea4c3787d6 0x2ebc5ec80aa9873 0x1edc3834bd984ce 0x30f6073828e9877) (w 0x30fe320846f054e 0x310610c821f0361 0x28b61828a2d081d 0x238a621c0e708dd)) (q (w 0x19c0db4c4589d2 0xc142094c4780c6 0x312e2ce88e29893 0x2ad2626c32f0885) (w 0x26c4de4ab58e8a 0x1f5c4dec2670c96 0xfcc3304c4f8df2 0x139c4ae4c5187e2))) (q (q (w 0x31562948a1498a7 0x246262bc3050689 0x1bbc3ad4c59860e 0x28ca62ec7cb18b7) (w 0x277262fc4bd13fe 0x14b431449dd897a 0x318e499869698c3 0x31961f980890821)) (q (w 0x97a633c4031805 0x15340ea4c698122 0x7c44ba86ea98d7 0x27340d849758562) (w 0x31be279851e98db 0x2400380010191 0x31c62a581d48003 0x2372639c08116d5))))) (q (q (q (q (w 0xfe42174c758b52 0x19b43b04c7780e6 0x1bbc3834c79890e 0xa3c63ec25b18f7) (w 0x25d463c810b022a 0xad44e78631071a 0x320635b80f498ff 0x320e09b807901e9)) (q (w 0x321645c85a11179 0x882643c57d0c61 0x7c414642218afa 0x249a644c2b70c62) (w 0x7342ae4c8b8102 0x249e5028926991b 0x32341464c8f8f6a 0x2a061598a80991b))) (q (q (w 0x23e4648c6dd03a9 0x32561c686869927 0x1a4a5d5c2b31755 0xa3c14680890272) (w 0x323c30a469384b6 0x325e08d8096991f 0x6ca64cc1a304e5 0x3c00981b382fe)) (q (w 0x32760d485249937 0x11ca64fc68b0d89 0xdfc22e4ca18296 0x13dc307437f88b2) (w 0x11b2652c2511947 0xf141bb4ca19942 0x2dac64b8a5c994f 0x32ae1a6830c9953)))) (q (q (q (w 0x1a62656c0750525 0xaa45004caf89ce 0x32ce1f6842c9963 0x313a21ac7530869) (w 0x289c12d4cb59386 0x289e51389ce996f 0xad43e3c7c70fad 0x23e42ce8c909973)) (q (w 0x278c3248139043a 0xad43e3864a9977 0x32f6377825a8f8f 0x2dac147808118f9) (w 0x57263ec477089a 0xffc20c4c9f993e 0x33060408420997f 0xc32661cc970841))) (q (q (w 0x331e20c8cc58726 0xade15b85790c61 0x10b22bcc2511931 0x2fda64cc50f0c0a) (w 0x32ec1464bf78552 0x1c144cf82b1051e 0x1c4c388870f0dde 0x1c4430a8bf69977)) (q (w 0x2f143668a050f7e 0x33261b883e897ef 0x2fae6588beb0c95 0x332e18385731841) (w 0x138a634c2b318d1 0xec3a04ccd87a6 0x1372668c3d9199f 0x1ce2669c4930986))))))))) (q (q (q (q (q (q (q (q (w 0x442184cd589da 0x128c31f4cd7802a 0x1b403884e099b3 0x33762518b6a99b7) (w 0x1b4038867509c5 0x5fc623467599b6 0x336e1828a96988f 0x177266fc5a70c91)) (q (w 0x32c2670c06900ce 0x28c45664cbb9976 0x339643b8ce3952e 0x324a673c73d07b1) (w 0xa3414781810272 0x1ed4502870514fa 0x278c2ce82a90c2a 0x95c3258cdf0c92))) (q (q (w 0x2084402887b10f2 0x26ac2094bf797ee 0x2ce60bf8b389357 0x1302649c3c50665) (w 0x23c624466f8cde 0x1004247841c99d3 0x33b610782ca99d7 0x137431d863f0246)) (q (w 0x15346484cef8926 0x87411d874511f2 0xa3c32482e108a6 0x1f944cf8711051a) (w 0x12ec5e286eb140a 0xa2467788d30972 0x211440b86550962 0x48404b454d8552)))) (q (q (q (w 0x19542518cdd09ba 0x33c406784dc99e3 0x19542518cdd12aa 0x28143888cb099e3) (w 0x15362a68cf3978a 0x213447482a91975 0x2fdc4ef854d1036 0x18841a983e88a9b)) (q (w 0x138c26e83c10732 0xf0632a84a30846 0x21a4363819313d9 0x5742738be10d82) (w 0xfb4047869910a2 0x4c411c83c110de 0xb84040810702aa 0x1bbc32a825b05c6))) (q (q (w 0xa3c3ef86790fb2 0xaa432587d70e0a 0x2ac1334cbb90f2 0x1b0443486a119eb) (w 0x23c428815d17c2 0x4c44388cdd10de 0x32ec040810700ea 0x1bbc32a825b05c6)) (q (w 0x1f7c33c87d90df6 0x192c3eb8705051e 0x337c64f46a18552 0x1b0638987d905c6) (w 0x1a2c65dc23905c1 0x2ac3ef86a70cf2 0x1bec5ec82670c92 0x21445f088690d82))))) (q (q (q (q (w 0x96c613808f0112 0x1b0615488051042 0x23e42ce823d1921 0xa3466f864905c2) (w 0x28143f2899f0e22 0x33c443786c10dd6 0x12e425d84b510e2 0xa2467782a910e6)) (q (w 0x12c432a88051042 0x32464db869c8d83 0x1b043504cf18826 0x2fdc2a6887d10f2) (w 0x1a8638587d08a9b 0x1b0614685470c91 0x1c2c47c87df19bd 0x11fc240828f0d0e))) (q (q (w 0xad44e782b7089a 0x1f62226c4bb0972 0x177a5fbc64b18b6 0x1a40338c5b8ae2) (w 0x12d463e88c899ef 0x1fec15a89cf18fe 0x317662e88bd108a 0x1b0638387d90d81)) (q (w 0x278c09c821d11f1 0x267c146828f0c92 0x1a1c3ad86eb0fca 0x18c4241848512ea) (w 0x30e24bac2b5139e 0x1a5402986650dc6 0x278c0448139043a 0xac4146828f0c92)))) (q (q (q (w 0x1bbc3f2899f04b6 0xad44ba87cb0f8a 0x21143fd881718ba 0x23c064497597ee) (w 0x30e60858c7897ef 0xadc226828f0aee 0x270c38289cf0c62 0x26043e2444d856a)) (q (w 0x15343b389749303 0x169418d8b3492eb 0x7b60f681d4966b 0x4e402986e312c6) (w 0x1bbc3f2828d051e 0x167436b87cb0f8a 0x1f5c66f864913c6 0x208415a87c7089a))) (q (q (w 0x96a226c8050fd2 0x23c3e3c6171272 0xfbc4ab86989273 0x97c634808901ea) (w 0x23e435d86e303da 0xa3c09c868b00a6 0x1f1437787e5051a 0x278c2ce86d70f96)) (q (w 0x32e43258cdf0c92 0x1fa441082b5089a 0x7b4146444d900a 0x25d422688788d77) (w 0x123c46b444d8a9a 0x195c31f454d8946 0x31a659388cc98bb 0x106263ec3ef08b1)))))) (q (q (q (q (q (w 0x26dc6244c7f85ee 0xf2c19a4c498de6 0x147a67cc4431973 0x12e45194cfb8b72) (w 0x33fe25184d899fb 0x96a680c30b197d 0x51c05b4d038106 0x197e32f87d69a0b)) (q (w 0x34263248d078ae2 0xb0c6434d0b8b42 0x343657e8500990f 0xf02687c37d0611) (w 0x5921e0c123024e 0x51626c84e3028a 0x83c1e08049073a 0xf06251863b0c7e))) (q (q (w 0x325c237845f08e5 0x117e2008ceb091e 0x34462748afd1671 0x344e56e876f0f39) (w 0x3456274859d0a02 0x14025afcb5f1201 0x31fe272860918fe 0x136a68bc2bd0ce5)) (q (w 0x2e942eb4d19827e 0x346e15e8b68974b 0x347614f82010549 0x99c492c9250df1) (w 0x348610182a29a3f 0x1402691c7390df1 0x349e3e58d259632 0x104a694c3e709c5)))) (q (q (q (w 0x34ae04789a99352 0xe840244d2d87da 0x18fc31d82c70592 0x18ea697cb790932) (w 0x34c65b880490742 0x34c2691cd2304cd 0x23ea698c2c70592 0xd7a699c3210646)) (q (w 0x1c041354d358a66 0x11402185949a6f 0x2af60c08abc8b2b 0x1f1269cc3c708e5) (w 0xbfc48a4d3b8e8a 0x34fe0488d3d860e 0x2ff628980a317f9 0x192a6a0c52d0665))) (q (q (w 0x35164cf8d43896a 0x1baa6a3c4b51665 0x1c4c1704d499a8a 0x353611f8d4b9766) (w 0x2b3c56f4d4f82fe 0x18c2567c3ed011e 0x1d7c12d4d518f96 0x354e15e8b0a8ebf)) (q (w 0x104a6aac4eb1229 0x28ec6104d578c0a 0x346e2b88d1a9ab3 0x18926adc23f0361) (w 0x18144d54d5d8506 0x5fc182895d04ba 0x357e4c98c4e9357 0x28726b0c4eb0cb9))))) (q (q (q (q (w 0x63413286fd1266 0x35960bf8ab89ac7 0x103a55dc17f1575 0x13e64c9873909f2) (w 0x9726b3c5b918a9 0x13f42094d69881a 0x270c27c862e9ad7 0x260e2cc898289f3)) (q (w 0x7942ae4d6d8c2a 0x35c65d786489adf 0x35ce0c082b904b1 0x2cd26bac2af0c61) (w 0x2ebc2ec4b35897a 0x44c5634d778472 0x4345634d79822e 0x35ee6bc82e30222))) (q (q (w 0x35f61c1838515a9 0x35fe173810f05c1 0x36062d284bd0c9d 0x23ca6c1c3ef0821) (w 0xbb41b44d8589d2 0x361e241862e86d3 0x2b7a6c4c4e70ced 0x2b7e25a86ff0d7a)) (q (w 0x12646c5c4010841 0x185c57084309b1b 0x364605082669b1f 0x18ba6c9c07501e5) (w 0x4ec3254d958712 0x16bc3484d9784ce 0x366e23b86329b33 0x29aa6cec5350509)))) (q (q (q (w 0x96c3778d9f8f96 0x106e247841a9b43 0x24426d1c2bd1271 0x19ba488c617014a) (w 0x189a6d2c64b13c6 0x26c1334da78a5e 0x12f418d842c9b53 0x27964f282e29b57)) (q (w 0xb82612c2bb1849 0x12d44f64dad857a 0x36be5e486f893db 0x36c623d84b51621) (w 0x96413281af1b59 0x6be37786fb0cf2 0x36ce15e87d90fbe 0x64a6dac23105b9))) (q (q (w 0x19c43884db78062 0xed61da850e9b73 0x148a6ddc1e50549 0x7cc12c4dbd833e) (w 0xae45f941f38572 0xfbc23d841097e7 0x370623d86329b7f 0x29da6e1c47709b1)) (q (w 0x24526abc3051aae 0x1cc48a42f985f2 0xd141d583da9b8b 0xfcc39c4dc78692) (w 0x372e10b82e09b93 0x373611f82bd1235 0x144414e8b930ef5 0x5942704b9389ca))))))) (q (q (q (q (q (q (w 0x3746111824a9b9f 0x10c26e9c1350c95 0x195431d4dd587da 0xdcc2dd855a9baf) (w 0x376e25a842e9bb3 0x14121edc69b07b5 0x17f26eec2fb09d6 0xfd46ed4ddf846a)) (q (w 0xb1404582609bb7 0x378625d864a8117 0x378e16084810c65 0x6c25b4c2a916d1) (w 0x30aa11dc23b02fa 0x29aa615c0a3096e 0x345c3e54de588ee 0x29c26f4ca6b1bcf))) (q (q (w 0x9826f5c3f5096a 0x18826f6c2b90302 0x26bc4d54def8caa 0x14ac50d4df1860a) (w 0x37d63e589009be7 0x2b326fbc5e509bd 0x51c0804df9896a 0x37f60a380b89bf7)) (q (w 0x35ba6ffc2bf0c61 0x1ce26b7c4f30b8a 0x102e3b7896b0816 0x18a24b5ca2712c5) (w 0x37c2513c27f0a6a 0x380e1f68e01811e 0x38160c58c410a21 0x244e18382ff1225)))) (q (q (q (w 0x193a31ac2bd0c69 0x47c0804e07897e 0x382e2518aa49c13 0x2a5a706c4b50c8d) (w 0xe84186499b9336 0x384611e89189c1f 0x2972709c127012d 0x291269cc4011a72)) (q (w 0x291632482650b32 0x147a70ac4fb04b1 0x2c2844e17834e 0x86447c4e19801a) (w 0x386e32489e31ba6 0x147a70ec57b1555 0x387e295819f833e 0x27ea710c3e709b1))) (q (q (w 0x388e31f863b0592 0x2dbc4fd82c70c79 0x402712ce230952 0xfec6054e278232) (w 0xe8c09580489817 0x257c4fb8c989c53 0xfdc1fc8bfc9933 0x10b421985b30c0a)) (q (w 0x2ff64af89f71932 0x154264cc1e70ac1 0x9fc3114e2b8ace 0x5fc52f8bc49c5b) (w 0x38c668588469c5f 0x193a719c9b909b5 0xce41ae464f8b42 0x1c40368e329c6b))))) (q (q (q (q (w 0xd62719c7b3133e 0xbdc182882f0672 0x123c41983ed081e 0x1ac02c84770fa6) (w 0x264c285842500e2 0x1f4e3098e330f6a 0x1b4719c4b109b5 0x20ac71bc99100e2)) (q (w 0x2f407147d38fa6 0x276e4cf89da9057 0xfd471ccbd31a85 0x1954685884e9c77) (w 0x38fe1f68b2c9c7b 0x23da720c47b0c5d 0x15c453348f78ad2 0x390e2b5850294cf))) (q (q (w 0x3916036807109b5 0x1412723c5811549 0xa9c1704e499276 0x392e2b285d30c86) (w 0x2ae2726c1f705c1 0x23c55b4e4f8ace 0x35ae6b58a10956f 0x242c0388e331321)) (q (w 0x19d432a884b00da 0x2bac01f8e449217 0x2bc4592882e9c67 0x19644238e3d107e) (w 0xfbc485884f0cea 0x136c261883b08f6 0x20dc01f8e331096 0x1b402b805500b2)))) (q (q (q (w 0xfe485884f00e2 0x192202ac01913e5 0x267c4ee40578b6a 0x12fc217405993ee) (w 0x23c130442f8146 0x1f4e3e9803e905f 0x1f4c42586591c61 0x240241bc90b109e)) (q (w 0x196458b49dd9bce 0x208c4ee890b109e 0x213c41b883f15a2 0x20de3e9884b1216) (w 0xaf441fc9251255 0x20dc4138925811e 0xfc40f890b109e 0x207e0b682a4807f))) (q (q (w 0xfc33a483785ba 0x27ce1f6866a807f 0x189a568c2391c21 0xf45734af18502) (w 0x192a01ec06d00d6 0xa0c41388231b66 0x136c258803d0502 0x213c202804100e2)) (q (w 0xf6036803f1216 0xf601e87d31095 0xfe2418301081d 0x10616084850c65) (w 0xf601e8b611065 0x444171406b9c6e 0x208e683864a8fa7 0x1ac4258659108e)))))) (q (q (q (q (q (w 0xf433a84db0962 0x1c4036890b109e 0x1ae2c0863a807b 0x139c0c6877d0a21) (w 0x1c62ba868480db 0x5da33ac2810171 0x7d41204827830a 0x20ce183866a83eb)) (q (w 0x1922364c6c90329 0xfb43a24847962a 0x213e5d3840e9097 0x1ed4273876f0a01) (w 0x2b9e2748e4e9217 0x96258ac53906bd 0x6641394b17940a 0x264c3b7884e96c3))) (q (q (w 0x2e9e0f3855c909f 0x2c92505ca0b06b1 0x2c8431a4e1187da 0x38ce15e875e9c63) (w 0xa69bcd370f05 0x254c3254003830e 0x38f61578a009c6f 0x962722c2b50ebd)) (q (w 0xf45094e4f857a 0x18601e80609427 0x2c944404a5394a6 0x394e1e283349ca3) (w 0x343a0f8c1f118e1 0x13dc64c42ed85da 0x1f0e27a87c298e3 0x2ac264cc5c11c3d)))) (q (q (q (w 0x13a47154ab189da 0x301e3fb8c069a1f 0x244a699c0151a65 0x17c2e449138016) (w 0x46c02445c78b8e 0x15bc55e45c9807a 0x1ebe2a287ae957b 0x25d268ac5671a29)) (q (w 0x345c43a4975835a 0x387e05a84409a2f 0x2512715c22f00c1 0x156c3d44e55829a) (w 0xe641884e578aca 0x272a1adc35b06ba 0x49c1684e5987de 0x39760ce82729cb7))) (q (q (w 0xd0248bc3f1122d 0x139c280472b8e56 0x39862b8889e9cbf 0x21aa3adc75b10d1) (w 0x346c44d4e6382fe 0x18ba68dc89f10d6 0xc7c4b64e659a76 0x2ac2734c3051ccf)) (q (w 0x13a43d64e6b863e 0x39b62d4806c8f5b 0x35d2737c9c31ae9 0xf2c5094e71961a) (w 0x252e1b0894a9ce7 0x2ac273ac30512d9 0x27846ba4e77862a 0x7fc12449e18c92))))) (q (q (q (q (w 0x39ee586862e9cf3 0x2c9273ec3e909b1 0x2ed2533ca670c0a 0x7040114bb58506) (w 0x39fe71a81c1807a 0x3a062b283d30bf1 0x364a741c5370c05 0x364e22d84570272)) (q (w 0x3a163428d770d21 0x3a1e1eb83030681 0xafe15f823d05c1 0x121a744c32b087d) (w 0x1a1c3b088f90976 0x387408b81f90cda 0x15ac53785b10a06 0x592243c4e9153a))) (q (q (w 0x139c53b466d8242 0x13742f784da8ec3 0x3a2e0a380fe8bdf 0x147a4bbc53112ed) (w 0xf141ba4e8d8a5e 0x1cbc5a984329d1f 0x2bdc5c04b53863e 0x128425280489d23)) (q (w 0x243c1324e93807a 0x5fc282876d1d2b 0x3a2a74bc18d09ce 0x395428f411f823e) (w 0x395601e82770a42 0x15726fbc5e31bed 0x27ba74cc03d120a 0xe6c1f44e9b8cb2)))) (q (q (q (w 0x2fd274ec4dd09c2 0x13a47214e9f84fa 0x126c24b80489c87 0x350c46b4497807a) (w 0x16fc19685228937 0x5247044ea18a52 0x2472704c2a3053a 0xf4482491d807a)) (q (w 0x12601e8048920b 0x924a2c03d1289 0xf40114025807a 0x250e01e89428047) (w 0x27ea48fc03d123d 0xf452d49fb807a 0x210e01e884294b7 0x16425d8c03d1761))) (q (q (w 0xf45b74591807a 0x2dc601e8b7096df 0x1f025e1c03d1785 0xf45bc47c1807a) (w 0xb6601e82d896f3 0x307a1e0c03d0781 0xf46984c1f807a 0x34be01e8d2e9a63)) (q (w 0x3892711c03d1c45 0xf47144e25807a 0x38a630488fe807b 0xa72751c59d0ed1) (w 0x7f47264ea583b6 0x19244f187969c9b 0x3a9e25a8b2c8f2f 0x13a454e856b128d)))))))) (q (q (q (q (q (q (q (w 0x389632b8e24928f 0x23242b58ea9919a 0x13a40e6894f0aa6 0x3aae1ff81e7118e) (w 0x1fcc20284870c95 0x229c2d78835101e 0x1674464851f0a52 0x79c46385a9118a)) (q (w 0x18242cc83ff02da 0x3aac2ce88c91d52 0x1ed43c389c30ede 0x231c30a87b3133e) (w 0x1572754c3ff03ce 0x18c446385651686 0x17bc2ae4eab953a 0x7bc34245ef8c12))) (q (q (w 0x11fc22586910aaa 0x13a42b58a6f0b62 0x12c425d85ef118e 0x278c32581030b32) (w 0x5240808e270c92 0xa9c70482a3053a 0x182471288cd1d56 0x20d440787f30c1a)) (q (w 0x267c3da87871386 0x230c75486150f66 0xb72225c3ff0802 0x3a3c29287c3034e) (w 0x168446388c512a2 0x192402285990b3a 0xa8c14e81490202 0x2324200860d0c12)))) (q (q (q (w 0xe5c2cb455587fe 0x25442ae891d041e 0x1b7439945ef8c12 0x12e42ec821511f2) (w 0x2b342ce85530976 0x17ba399c4e90ace 0x155439988c71686 0x203c754844b1192)) (q (w 0xffc20088c3106a 0x1e843da87870512 0x18543d9899f0f76 0x15561b189188897) (w 0x1cce16482c70091 0x22122f9c5f309b9 0x18540cc87b31d2a 0xa32713c187089a))) (q (q (w 0x2f1a61dc6151876 0x185443887b50336 0x1c1c1464e959376 0x5dc0e68c3a9d53) (w 0xaa430686091877 0x297c53e4eab912e 0xfac74a8eab02f2 0x225c15488c709d2)) (q (w 0x382c2c085650896 0x25e453e4a5f87fe 0xffc225889702f2 0xaa47138c3a9c17) (w 0x112c44b860d0c12 0x297e70583ff14be 0x24620f1c1e300c1 0x18cc25d847f0902))))) (q (q (q (q (w 0x1f4466f864b056e 0xade382870b0fae 0x120472686871c35 0x35d417182e108fe) (w 0x203c3f982af139e 0x225c20088c3106a 0xffc52f88cd0896 0x1ecc4cf87b51386)) (q (w 0x112e30987bf0cf2 0x297e28f8be90a41 0x232c22682830781 0x272a5f4c3ff0896) (w 0x231461dcbc509ce 0x14d42938e0b90e2 0x232c1f5862117d2 0x232c32a83ff0896))) (q (q (w 0x231a5f4c3ff0896 0x26d44654e278ace 0x2fa65f483ff0896 0x1a6464480f11aa9) (w 0x20d440787f3051e 0x1f5c38289c30fb2 0x18cc461848108fe 0x233415787d71386)) (q (w 0xfac20083ff17d2 0xadc64688c69d2b 0x20d440787f30b3a 0x7347544c8d8b32) (w 0x231c273855d0d32 0x196450688c5150a 0x16644f18c8d1192 0x16844624c8d8c92)))) (q (q (q (w 0x32344654ea99192 0x2fa446682af0896 0x230c74a860907d6 0x255a646c3ff0802) (w 0x1f2c147869901e2 0x337c47c8631056e 0x278c41a880f0fe6 0x1594461864b0976)) (q (w 0x231c2528bb0856f 0x23142f68a8509b2 0x232c32c8a0d0c42 0x2322755c3ff0896) (w 0x12c46468eab056e 0x23341578e950c96 0xffc20083eb17d2 0x16a458287b8856f))) (q (q (w 0x4541c68dc48f73 0x29ac48081f304b6 0x1bec4e1867904ce 0x1f643eb87df0dde) (w 0x189a582c2bd0c92 0x323629c8be984fe 0x183431e82031c11 0x44464a4dc5858e)) (q (w 0x240453581f71c36 0x1f2c3ec8dad05c6 0x2c120fbc2bd0e26 0x122582c50d09de) (w 0x325623680fb06e2 0x11ba704c40114ba 0x17ac1084c95992a 0x163c10845f58bea)))))) (q (q (q (q (q (w 0x4041b985f5049a 0x17d602f805d0092 0x363a74ac1a104ed 0x16c46cc4eab87da) (w 0x3ab61df83329b33 0x6430e89f90191 0x3abe1f484da93f3 0x3aba095c1230256)) (q (w 0x592757c0450242 0x17040304eb18246 0x170c03045c18b7e 0x8c40304eb38b8a) (w 0x3ade1e781511d6b 0x17fa75cc36108ad 0xfa42714ebb8446 0x138c26483e89d7b))) (q (q (w 0xb4c16a80609d7f 0xb8a761c3311d83 0x133c20c4ec5857a 0x107c3b58096899f) (w 0x35d4350828e8ed7 0x159c6894ec7856a 0x15a46e64ec99672 0x2f960768be49d97)) (q (w 0x39247bc47b11ed 0xf9c27040e58102 0x198e33189029d9b 0x16ec767c5bd00c1) (w 0x108404087c69da3 0x34e45e084729da7 0x245c2074ed58802 0x144248bcc65082e)))) (q (q (q (w 0x25a434e45ad8b5a 0x25a618f83ed0682 0x3b5e46f847b119d 0xa9276cc1470179) (w 0x156a76dc14d028e 0x23f41324edd8746 0x3b8620083109dbf 0x14e4307816b0be9)) (q (w 0xa5407d86430cb6 0x94c770846f0536 0xd341e8416b86de 0x1004188830f0732) (w 0xd4c26c4ee188da 0x146e28d81769dc7 0x190a772c4010c1d 0x190a773c471052a))) (q (q (w 0x3b9c1b78ee98e66 0x22ec67188bc9dd7 0x23a467188e49ddb 0x239c274899c9ddf) (w 0x13142364ef191c2 0x3bd63d485089de7 0x2b9e4758ae711c9 0x3bac77bc65b09b1)) (q (w 0x3bae26283110732 0x1eec3098c1511c5 0x3be63b6892d133e 0x3bc45738ef11dea) (w 0x13d40cd817702f2 0x1402573c53b0a86 0x3bd63258ef19462 0x176277dc8e109d2))))) (q (q (q (q (w 0x1edc3d086131896 0x8d432587d90fb6 0x3be42844c4b8422 0x1ea42588c4b02f2) (w 0x3bbc25887a91df6 0x12c4573830b0092 0x94c17b8c7108da 0x190c07d829b0802)) (q (w 0x2b9e7758d39052a 0x238443c8abb11cd 0xc340b584d89577 0x2b9c1b78469077a) (w 0xf420b5ceeb1a72 0x183a573cc710b8e 0x345446c4c4b84a6 0x14b42628ae69dd7))) (q (q (w 0xb3c1878399069a 0x5da77cc16b0622 0x1ee44704efb8356 0x9341084efd91b6) (w 0x3a5c448424d80be 0x93277fc8df10fa 0xc34024853915a6 0x3ec14d846d06de)) (q (w 0x3be42008d39052a 0x5ae262825302d6 0xe6477085e709b1 0x13140b582cf0622) (w 0x2b4e63a88e2849b 0x23ac5428a310f5d 0x2672518c8e311ba 0x5e463aca3116b2)))) (q (q (q (w 0x14a429b84d90bea 0xdbc1b983bd061a 0xa6c20082f708da 0x34e414a864301f6) (w 0x23aa1dec16b049a 0x17d630988e30f5a 0x1edc32182f718e2 0x12c432587d91632)) (q (w 0x34e414a83bd078e 0x5fc43b43bd849a 0x2d643d6c5050f5e 0x239455988de9dc3) (w 0x2bd477088b3119a 0x14cc32587d91632 0x2ace2938b590a6a 0x2cbc77ccb191dc1))) (q (q (w 0xa543218ab29e03 0x13342588c711a72 0xc341c9840108da 0x5ac17b83bd0a66) (w 0xfb444a416b849a 0x2744431424d912e 0xfb446443bd917a 0x13b42884ab3917a)) (q (w 0x38c09080988a23 0x2a5c4724f0381c2 0x3c163d48500952f 0x3c1454bca9711d1) (w 0x3fa783c76f1e0b 0x342c44f4f098236 0x17402f82da9e17 0x5da0b5c16b1e1b))))))) (q (q (q (q (q (q (w 0x3fc11484730c1a 0x11c2787c0611426 0x3c3c788c1510292 0x3c4e4c6876c9e1f) (w 0x1f0c5ac8a2b0c95 0x8c4238855b0962 0x3c3c0bc806101fe 0xc441678f11008a)) (q (w 0x5ac187834d05ee 0x8c4114855c9457 0x306e60d846c9e1f 0x3c5618882cf008a) (w 0x1b2515ca2b0c12 0x22f445c886f0b3a 0x236a78bc8bb1106 0x2a144704eeb9dd6))) (q (q (w 0x3bac43a4f199a16 0x14143b6899f1e32 0x239454388de9dd7 0x1414775876d150f) (w 0x31d429c853316b2 0x8c40bb87c302f2 0xa6c30480611426 0x3b9c238846d01fa)) (q (w 0x238a63acc7104a6 0x184c473887b1a2a 0x14c432587d90f6e 0x3b9e25885290a5a) (w 0x31c4775caeb1461 0x190c14a84729e33 0x2d647244f1b8c12 0x21941f68b329c93)))) (q (q (q (w 0x392430a88cb111e 0x130c05e80e11dda 0x5e40c281bf0a6e 0x3c6404c8f1b02ee) (w 0x284c2588c7104a6 0x54403082d303c2 0x23942b388e8817b 0x2c647824b338f52)) (q (w 0x2d64724c64b0fb2 0x3c6c4134eed8962 0x2f429c85331dda 0x18450981e11dce) (w 0xd541a68c7502a2 0xc3c022804718e2 0x5ac17b8311059e 0x5da05eca2b04a6))) (q (q (w 0x94c116882783c2 0x31d6784841c9457 0x16c05e84011daa 0x3bb627b8f0e9dcf) (w 0x338c4744ee79dce 0x5440a48a5c9e0b 0x2d4e0528b529e33 0x2f478c8ee700c1)) (q (w 0x10045a34ee782d6 0x3c7677380bd1e37 0xbdc78e89911461 0x5ac5e0846d0962) (w 0x3b5414a86430802 0x3bfa78ecee7017a 0x14d47244f019e02 0x3c745a28b591e02))))) (q (q (q (q (w 0x12c412982d305ee 0x190c2008bc108da 0x3c640308ed5052a 0x3bb4773816b017a) (w 0x5ac05e8f1900c2 0x5ae1a6830e817b 0xc4e1a983990625 0x18c2724cd0b11cd)) (q (w 0x2a544744ee78f52 0x3c1c3da4a9591ca 0x4747454eed8c26 0x1f643db85f49e03) (w 0x223a2facf130c96 0x1bec3db861504ce 0x17d625885f49e0f 0x227a789c2490bfd))) (q (q (w 0x3c6644e88a11336 0x237a78ec2bd1a9d 0xcca78fc8e50b52 0x3314236434d869a) (w 0x13a42b58ef49e43 0x3c8e200846c9deb 0x22e442c8b531179 0x22ec45a8883114a)) (q (w 0x3c9600087e696a7 0x2a1418f8af71561 0x3ca622688969e4f 0x21f2795c28f1141) (w 0x21ea796c8a312ea 0x21f2797c8a112ea 0x239444888df17e2 0x23ac72488dc97e3)))) (q (q (q (w 0x192c65e87d89c93 0x100463a846e9e63 0x22346d988789e67 0x270c31885711e6b) (w 0x295405e4f378fae 0x3aee1188eba9e73 0x2f605e848f1e71 0x23a279cc48f14a9)) (q (w 0x22cc46688df0e5e 0x29442a472f91ca 0x2a1445c4f3b912e 0x113444a4f3d9176) (w 0x23041f688cc9e7f 0x3d0e24a80489e83 0x17327a2c29b08e9 0x3d1e2ae856106e6))) (q (q (w 0x2334448892b10cd 0x3d2e29b830c9e93 0xc321dec3bd1191 0x2d646934f4d8a66) (w 0x3d4626283d09e9f 0x3d4e46d85a911c1 0x3d4c2d0859d11b1 0x18cc5378a629ea7)) (q (w 0x3ccc02e8bc094c7 0x126452a4f5588da 0xc341cf846c9eaf 0x3d541674f59998a) (w 0x3d6e79c8f5588da 0x3d7646f8a8511c9 0x3bd64718ef511d5 0x17d67ad82f70be9)))))) (q (q (q (q (q (w 0x3c227adcb6d0c85 0x3b5460c814b8296 0x11cc02287b09833 0x3d5460c8311059e) (w 0x3fa3d8c5f51eae 0x18260cc4711a32 0x30627aac2730346 0x14a455280451dd6)) (q (w 0xc441878313059e 0xbdc3d8840114aa 0x11bc61685c88f63 0x15042dc87a49dd7) (w 0x52c23947a5998a 0x78c2ae4f5f88da 0x3b3e7678f6189ee 0x3c5420e8f5f06e6))) (q (q (w 0x131c7754f638f62 0x3d962638ee29dd7 0x10747b18eeb0bce 0x1ec43d28f150616) (w 0x3e461680488f4b 0x3c562638a5c9dd7 0xc3c7b1cf5f0839 0x1e947a585370726)) (q (w 0x13dc0ee85608f4b 0x1e9679c87a49ecf 0x78a148c2b50521 0x15843d385bb1eca) (w 0x295418782cf0ab6 0x1ec43d286090802 0x1e9e1e48bc08f4b 0x1ec67a98ef10c8d)))) (q (q (q (w 0x3b8a778cd0b1119 0x9f405c4ee38cb6 0x1840ce827304f6 0x1edc3098ef49ecb) (w 0x1f0c2cc86470fb2 0x12c426384c500c2 0x1ec277ac53d1832 0x14c45ac8c190962)) (q (w 0xb3c0b580451dea 0x2954188830f0626 0xbdc59985f50802 0x16c2e645f58f4a) (w 0x16c2e68eea8f63 0x3da60c181769deb 0x233446089d110cd 0x3ce47718f589ed7))) (q (q (w 0x89c2924ee38f4a 0x18427985c50aba 0x3b8c26184c5069a 0x2bac724434d8bea) (w 0xd363d28ee3069a 0x3d6423783531a31 0x3ce41a687a5898e 0x78c1e78470869b)) (q (w 0x131c60c4d1981fe 0x30662ad85611a32 0xc4418982cf008a 0xd34304840114aa) (w 0x266c45d434d8bea 0x346656788648beb 0x11ca771cf5b0621 0xc44167804501fe))))) (q (q (q (q (w 0x3cc207fc34d1eae 0xa9c2588ceb0102 0x3d5c07f86431e66 0xd347ab87a5069a) (w 0x1e963e1806081ff 0x3fc2008f571dc5 0x45433540ff869a 0x23c524434d9492)) (q (w 0x3cc630687c89dc7 0x18347adc1a304f5 0x38ac0bb4f6d80c2 0xdcc7794f6f8aba) (w 0x131c77a846e9de7 0x3c042224ef59de6 0x3c06261840308de 0x10727b7c1e31edd))) (q (q (w 0x17a426f4f71812a 0x3bac09f8f738bce 0x11c2775c4c714ba 0x22720a3c14f028e) (w 0x113444f4f75889a 0x3de608882e89eef 0x3dee13980d104f5 0x2fc65f88af71eb9)) (q (w 0x3df620184c308d9 0x273a7bfc0af00c1 0x2c344e74f819302 0x306e3068c1a9f07) (w 0x5127c2cbc510e9 0x3b2a7c3c61f0502 0x226c44f889d0b42 0x1747844f8990d6)))) (q (q (q (w 0x3d7c76a8bc11f17 0x11347c44f8d8802 0x21f46b188909f13 0x3d527c7c8df11d2) (w 0x51c7458471098a 0x306e7c38c1b04ea 0x2fc660d8f8917e1 0x11b41f684b117a9)) (q (w 0x3df427286091e52 0x2f45f88c191e7e 0x114167831314aa 0x14b429c85330622) (w 0x346a52ac0ff061e 0x15e25f8cf8f089a 0x3bcc0308bf11f0e 0x3ce420080bd1dea))) (q (q (w 0x14e452a830b06a6 0x33ac79c8f8d01fe 0x15e45f84c1994aa 0x187c26284c700c2) (w 0x306409084e309b6 0x29546758f39017a 0x2fc607f853906a6 0x2fc460cccc51ebd)) (q (w 0x29546758f390802 0x2fc42998c1897e3 0x29546758f390802 0x6a41394bf181fe) (w 0x2fc42968c189837 0x29542008f3919d6 0x51c05c4a5581fe 0x2fc62ce889c828f)))))))))) (q (q (q (q (q (w 0x21fa68dc59d1d91 0x3a2e435889b1d2e 0x3fc52a8f571bad 0x1e94798806081ff) (w 0x209e413806094ab 0x11c2779c59d1119 0x2462794c0fd098e 0x68c4134f3180ae)) (q (w 0x2ab43d74f5780c2 0x2ab60b685248f5f 0x16c07e85cb054a 0x209a7afc4f500ba) (w 0xa927c4c061032e 0x18247c44f8d83ce 0xaf45d04f898c1a 0x13642f38f509743))) (q (q (w 0xa7c5cd8467104e 0x3e46794860d0c12 0xf3c0bb829908e1 0x146630686090a32) (w 0x11c41e882990a35 0xf4628c860d0c12 0x3bda28cc59d11d1 0x18247af8a55098a)) (q (w 0x3fc05e8c710c1a 0x14a40b582cf0626 0x11c1878531030a 0xf4228dc4010622) (w 0x3ca43048a55098a 0x14c40c2851b0c86 0xb3c189830f01fe 0x1004188804702d6)))) (q (q (q (w 0x65c0dd823287a3 0x3d440308f8903c2 0x14f463885c71e52 0xb3c18980ff017a) (w 0x6ee1e8840102d6 0x21f21e8c2d11f21 0xc4c1e8451b82fe 0x614022816b059e)) (q (w 0xc44023830f0a6e 0x2f407f81bb0802 0xf4471281ba87a3 0x14b418741bb81fe) (w 0x119c573882687a3 0x1834304829f1736 0x2f4168829f01fa 0xb3c189860d01fe))) (q (q (w 0x614299804502d6 0xc44023830f0a72 0x375c20081bb07a2 0x76c0bb416b8376) (w 0xc3e0d280608377 0xc4e12984f5104e 0x29561e583cf0a49 0x2b9e0b58b4701fd)) (q (w 0x18477bc0fd0549 0xe4c07d80489e53 0x23aa7afc46d08de 0x21823d7c8e30f5e) (w 0xef42fa89391336 0xef630a87b51326 0x22fc4478d191195 0xef676c80df077a))))) (q (q (q (q (w 0x39245ac82f71dd9 0x3d7c0ed829d058e 0x3d4c32345f584a6 0x3bb63e2899f1a33) (w 0xa740f084c500c1 0x3bb477382a71f23 0x12c412982f71dde 0x3c0c0b283bc9ddb)) (q (w 0x65c76c82330386 0x131426180611eca 0x5da0e1c0990962 0xef60cc8273037e) (w 0x14f412982f70385 0xa6415383550b8e 0x3bb416380490616 0x11cc07d853b1942))) (q (q (w 0x2f457385f5183a 0x3bb432180ff02d6 0x2f42fa8c1d1942 0x70e57380ff02d6) (w 0x23ac46e85a91291 0x146c28245f591c6 0x1dbc5ac87ad1db3 0x17d43d6c6150f6a)) (q (w 0xd840ed829d058e 0x3d642368f5f0a6e 0x94c0b580bd05ee 0x17d60e18ae701fe) (w 0xbdc15387ad0f5d 0x2b9c12980bd1f22 0x5ac2fa8c1d1942 0x3ec16847ad81fe)))) (q (w 0x17d460e84730f5f 0x3d2c02380ff02d6 0x2f47c881c30f5a 0x17d460e8ca104a6) (w 0x3fc712816b01fe 0x1c38386 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790686725),(1,1044962122310475815),(2,1823994134176776196),(13,145138219417609),(14,145140366901257),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(24,3252519),(29,15089778950057228369924),(30,130306960498860),(31,12544348966810664149065),(32,208915598581789),(36,13691617436),(41,14942214005766452543494),(42,10920981438528873594905),(43,25636429871),(44,227054990278735),(48,13825851550),(53,1153060609002922204),(54,60480052191273),(55,16107577515),(56,117269973957713831009583108),(63,15827675724707367387155),(69,1387177407123005465),(73,207993874909093293629307404292),(85,10256777031044749778962),(86,10256777044239291965458),(94,1062977619862528191),(99,153933574250518),(114,828750302635163669),(127,1062977619862528186),(143,121508518387863),(149,72543740459100164370964637),(158,15827729771202034745366),(162,1153042464845824152),(163,8117553798411898257559),(165,122608030015637),(174,1297054836638056472),(178,88521290514584),(181,8707912662465063313605),(185,175929444081696),(200,1324087980348211239),(201,1324114368627277863),(202,1324114369164197927),(207,8781695141208057569449),(215,15976776451999098396713),(217,162730472685576),(221,8338770592315181678756),(224,101716705083529),(225,74962108733280220415221957),(241,129206442090654),(246,1342130966160039973),(248,1342132618984276011),(249,21477359661),(250,11216124833512066236456),(251,1891580564046135300),(272,1603350193733214249),(285,162730741145638),(288,11216124826914795126824),(292,97318457409704),(293,131953275027628),(294,963886880972759098),(299,3137657),(325,544958097450631176),(328,1414199006430838810),(344,169328750469161),(347,117112149033019),(351,175930249977901),(358,16912982202),(359,14228742341),(363,12819316918),(364,9445872498505571590354),(374,1459212463790161989),(378,129660910084843282132140099),(380,14124589099104710006048631667797573636),(388,11953868503918762827842),(391,127007418802334),(393,1040444776170946718),(402,12027664488512367419458),(403,12027736546106405347394),(404,12027736550504854511682),(415,89463499352823209046384676),(422,544982289659494429),(429,1044951675273003144),(436,12175256455500821782597),(447,12765570287405265166362),(455,126034501605920164077453380),(467,172631714652186),(474,13208364209366475989071),(477,128452427041132916654030918),(478,70428267776658012605071529),(480,9445872513350320693400),(488,1121524415823773893),(492,1513254010252525640),(493,1720559783125852236),(494,8707854108522142318788),(500,1080978823360118984),(517,229254751756324),(525,986405430476963988),(535,1540278906819698713),(538,15532581896262674595862),(549,117112149319766),(550,16107503675),(559,1058466323251134616),(579,4237626170582752859816957661474766544542154756),(587,121510733455532),(589,1720513610751377495),(601,3448953),(615,1157547714076623044),(617,9482630857768951791752),(636,1878069770264944722),(643,23892639749),(648,1612349146919657510),(652,1135039055815106667),(653,138549740404773),(678,121510330073178),(682,145655974592827369775372087065332959723524),(700,104465954169007),(711,138554573168874),(712,71939757254703061325463722),(714,138554371817629),(717,109411956125732189210689610),(725,3252551),(726,13208350698567593484326),(736,132507192058014),(739,131957436268774),(740,112161730027669),(759,72544330885518759822844074),(761,8892380104301737549984),(771,28991832146),(794,208915598770268),(802,1139543212715376828),(807,210014305050718),(814,1751936540138848260),(815,25703719020),(816,1769950938648330244),(817,8389599345),(818,1787965337157812228),(819,15089787958356128956422),(820,1805979735667294212),(821,544986138151632964),(822,88521290481813),(823,235235811468354868127023104006),(824,27985420380),(825,28253323305),(826,9187442420744721776791),(827,441404446367957062),(828,3547457),(829,1657386792527724585),(832,3252489),(833,3318025),(834,14315015698961427202052),(835,14499483139698522718212),(836,14610163604140780027908),(837,14794640053176776130566),(838,14942204997467551956996),(839,15348114425285586403350),(840,14351918195407746891782),(841,3501636242490319922691048914550330910746738694),(842,14610172612439680614406),(843,28454961234),(844,28253634642),(845,25636249679),(846,28723396690),(847,27985272914),(848,3121467),(850,3252503),(853,14698602646),(854,3449113),(855,208915598811196),(856,3514649),(857,3547417),(858,3186971),(859,3219739),(861,94911671576630870917103653),(862,3514711),(863,3514715),(864,1891571774060462139),(867,3186983),(868,1765467132646506535),(869,195719982514212),(870,3547445),(874,3449129),(875,208915598811195),(876,13208364209366475923529),(877,3547433),(878,3219755),(880,116554340130821),(886,2531625),(887,3449141),(890,991237),(891,2924855),(893,3449143),(896,3547447),(897,118478825963331667227705350),(898,3416379),(901,3547451),(902,20871348272),(907,25703186464),(908,3383643),(909,3416411),(910,2711877),(912,3187015),(914,1040449725718405270),(917,1896059428487610436),(918,3481929),(919,886441239310459122617369034876),(921,139101912670395),(922,3219787),(923,3318091),(924,27985199186),(925,3219805),(930,27716763730),(931,3449173),(933,441403347124789316),(935,3468379737511575207961),(937,3449175),(939,1071985919098699949),(940,136904701452472),(941,11364014096904631050294),(942,76171182144862937689981130),(943,68726724984852),(944,1603340847884705865),(947,68727060521001),(948,2924654),(949,117112082825368),(951,3416421),(952,3615976219646274117668),(953,21072666650),(956,140754200436905),(958,2941038),(959,33249260510085932840009798),(962,3383659),(963,3416427),(965,3481963),(970,8043600154838470156311),(971,945820043848148875719020249094),(976,3481969),(977,122609909039255),(978,1071983718733234334),(979,131407344656581),(980,131957099831405),(981,195720318378052),(983,9298145405384407744667),(984,1080995317645164703),(987,3449209),(988,58830785069094),(992,8892402629447102455964),(993,130857387475119),(995,8120664084),(996,1076484567702298788),(999,1715922041267961876),(1001,175928102060061),(1002,10920801280799883427865),(1008,122060489269402),(1010,3383611),(1039,855786745484337306),(1041,8389533790),(1043,68311909709055914700734622),(1045,64684320570944889677881480),(1047,1387155418501120025),(1049,544986138151632973),(1051,56523997483563146586341530),(1053,981897980142665818),(1055,391846156621258772),(1057,1139543212782231701),(1059,68726859464764),(1061,227055728517205),(1063,1878060424416108612),(1142,70125113957521374682841241),(1143,968389381894627481),(1144,1044962122311188649),(1145,8120975442),(1146,3121509),(1147,37783101309053013680865348),(1148,14462598659850004201478),(1149,193138595101778536932424335364),(1150,2089281327771555914135819929124868),(1151,1040453574143393993),(1152,25502392428),(1153,25502392433),(1154,139104127639708),(1155,3375225),(1156,2547833),(1157,207265190436932),(1158,195724143591522),(1159,3383607),(1160,66526292402201),(1161,25692219484141622464217094),(1162,188186834870841032338734891012),(1163,6896247071901274332291685681250308),(1164,1582216129875072045039775274549252),(1165,4612194985665668546608),(1166,1139541013624758459),(1167,139103053766828),(1168,441402796966182932),(1169,129208120131762),(1170,562997787881824281),(1171,27984732180),(1172,170431214968873),(1173,170430141227033),(1174,3481957),(1175,486442641933377609),(1176,20670750756),(1177,3481959),(1178,2941239),(1179,6287802019077125185721773408174084),(1180,66526158225433),(1181,3088741),(1182,8191345281054270775475),(1183,140754468577483),(1184,1017911383730454567),(1185,130305752391836),(1186,131404995747998),(1187,563010433741979690),(1188,68726859587658),(1189,1630414673927848043),(1190,136904701427881),(1191,1630365194897940522),(1192,130857655943355),(1193,210560503701529),(1194,122060220833942),(1195,1769969080590188548),(1196,1607825203843858440),(1197,195720318345252),(1198,1603335349118509092),(1199,3383655),(1200,31133455732197361558257684),(1201,169333179768868),(1202,3285291),(1203,2150158261098418866105890958958610),(1204,31133455808775050515521604),(1205,68725651234852),(1206,495455339551440964),(1207,2523141),(1208,16712081640),(1209,16712081639),(1210,16106610729),(1211,8523413693780588830886),(1212,2531449),(1213,968391031162069145),(1214,1531273906789842964),(1215,27716886635),(1216,3121262),(1217,3088623),(1218,991342),(1219,12766142246207812681802),(1220,1153039716066787487),(1221,60479716966482),(1222,3383390),(1223,3088478),(1224,991326),(1225,3416405),(1226,3137879),(1227,71939794188723605458084010),(1228,13208364209366475857993),(1229,66528037658692),(1230,66527030706212),(1231,3383679),(1232,3137913),(1233,8121098343),(1234,2924853),(1235,56629412528148),(1236,382851052867125268),(1237,1603328201487360020),(1238,2924885),(1239,1607831801718931476),(1240,118211593429015),(1241,1040432681274646678),(1242,16980582584),(1243,3514709),(1244,3129567),(1245,8120664105),(1246,1720545496387960887),(1247,4058747620859629420617),(1248,2548021),(1249,3416445),(1250,3121529),(1251,186923084324869),(1252,68727597662268),(1253,20737441874),(1254,3481897),(1255,208915598639163),(1256,1531271707766587417),(1257,140754199961769),(1258,8053252101),(1259,208915598811228),(1260,186922815889413),(1261,227056735207503),(1262,8389492777),(1263,6308716585),(1264,68726859595835),(1265,3129423),(1266,25300533280),(1267,2629943),(1268,990909030104408265),(1269,1040453574143320214),(1270,50033617985574),(1271,140754200436937),(1272,25636511847),(1273,544986138285875268),(1274,127558852591799),(1275,3383639),(1276,4464440851152175808532),(1277,139104396091548),(1278,3984960641266122113097),(1279,1724930340168548422),(1280,175929444237353),(1281,8121073758),(1282,3416373),(1283,195720318345257),(1284,21542436884),(1285,886427939687426135477235540066),(1286,140754200436967),(1287,27917778976),(1288,169330495225881),(1289,113262516822174),(1290,8781695141208057897161),(1291,77380144830929271837483184),(1292,1607807609510068232),(1293,8781695141208057634985),(1294,196820165517350),(1295,196819494158374),(1296,196819964190790),(1297,196820165517382),(1298,3121493),(1299,1153058409979240617),(1300,23891599365),(1301,1017918531696976036),(1302,13135613054937746448420),(1303,68725651243044),(1304,9298276034515498369092),(1305,210013633888335),(1306,66527366266918),(1307,210564866211932),(1308,1071985919501590726),(1309,23958356004),(1310,13208377720165358035017),(1311,1071984270165958695),(1312,128651249950725),(1313,1040432681274720406),(1314,14094708715207343521847),(1315,118211393167510),(1316,544982289659494420),(1317,116556353429509),(1318,828762948696875158),(1319,9445818463007429755055),(1320,77380144857964063808151721),(1321,71939646596776409353797790),(1322,1040455773703495846),(1323,132506722295983),(1324,70126220762173494508462216),(1325,1153060609002741948),(1326,999920078253891738),(1327,8560329705974331408550),(1328,470968576149796767899684002923542193684484),(1329,1711496513744511068),(1330,196271215050844),(1331,4612194975768520499268),(1332,169330495422489),(1333,25502392412),(1334,544986138151632916),(1335,208915598762076),(1336,12618036868861838114889),(1337,8389599340),(1338,3984938119419493122068),(1339,1603340847549161545),(1340,1531274456680013849),(1341,8523251546600273944726),(1342,20670013476),(1343,21475319840),(1344,169328750338073),(1345,1053942376752324662),(1346,25636462695),(1347,1860125200274473084),(1348,25300918375),(1349,8121049191),(1350,170430141227039),(1351,12617964804669589348377),(1352,21475205157),(1353,21475098653),(1354,107603696185707707914534980),(1355,13135216819544397938756),(1356,2547822),(1357,7382425638),(1358,208915598762044),(1359,195720251088973),(1360,13208332681418425950249),(1361,139102986403949),(1362,139104396083420),(1363,139104395952237),(1364,14351958748144552951812),(1365,1603340847549096009),(1366,1071983720075411627),(1367,9187564047075276095664),(1368,196819762864198),(1369,1080981572541087827),(1370,59380205240356),(1371,3984938119419493163033),(1372,66527702040612),(1373,9150666053124642177132),(1374,23891632173),(1375,140754468692156),(1376,62129789829200),(1377,1071983720075411639),(1378,66527030861909),(1379,1531274456680013844),(1380,544989436686442532),(1381,9187302805307043135638),(1382,210014305083486),(1383,3468379745758248099865),(1384,2292105426830165765949484571869188),(1385,1117021365884354671),(1386,1531274456680013892),(1387,20671078436),(1388,25637412974),(1389,1531274456948449353),(1390,1657386792662171689),(1391,11474284689247691005977),(1392,3088727),(1393,2941022),(1394,9187518998432739565704),(1396,1333127614860410888),(1397,1826937),(1398,169328817545236),(1399,544986138151632921),(1400,136904768413849),(1401,441399497625927721),(1402,3449191),(1403,3137895),(1404,3137847),(1405,495452589362962473),(1406,23958667346),(1407,441399498230013988),(1408,195728975347780),(1409,28186624094),(1410,309516143313903191441576869892),(1411,1878118156695519268),(1412,140754467790909),(1413,20670021673),(1414,3121246),(1415,68725785722940),(1416,8389378140),(1417,68727597834332),(1418,9187415407943923081352),(1419,27984887844),(1420,3449189),(1421,3137905),(1422,1724940787072729168),(1423,25568968740),(1424,25568968745),(1425,1711436585461579836),(1426,4612194975768520573001),(1427,1040453574143418569),(1428,195726291542114),(1429,25703145494),(1430,33249260510085932840009801),(1431,3440734),(1432,8120918103),(1433,138554573144173),(1434,508954592152248393),(1435,4169428083102863474761),(1436,195720653922345),(1437,1612349146651091017),(1438,122060220833990),(1439,1477227412391010374),(1440,25300787287),(1441,3129583),(1442,15503868082),(1443,15503868091),(1444,127008023158971),(1445,1071984270166999209),(1446,62129319952454),(1447,62129319952466),(1448,3023169),(1449,39881586526911834102938031823738617940),(1450,1531274456545697812),(1451,1062978719843696751),(1452,15705358435),(1453,1657393389933281360),(1454,28253282326),(1455,68726724943894),(1456,855785096552530089),(1457,68725651202070),(1458,124258908332215),(1459,70730351792736862132076698),(1460,59380540596265),(1461,120960709206164),(1462,13758865594),(1463,16980353196),(1464,139103053717676),(1465,72846488539936973401940144),(1466,8043627195683929669788),(1467,25636298783),(1468,1153060607526346938),(1469,131957302050973),(1470,127006345191574),(1471,8523251547150365376681),(1472,196819964190758),(1473,8892402629447102603466),(1474,981901272838471763),(1475,124259512541362),(1476,1058450378654703794),(1477,210013902397534),(1478,1153058407294771353),(1479,999920077314269344),(1480,68727597793340),(1481,37720698501265059875187144618802995238),(1482,210564866211900),(1483,1035944470111969364),(1484,8560226109437798326425),(1485,104466222637223),(1486,1053958868621434964),(1487,20670750780),(1488,208915598811243),(1489,950363987597811866),(1490,544997684701659216),(1491,1071986469458690235),(1492,188022595969094),(1493,169331032285213),(1494,1071985919434211494),(1495,170431751839791),(1496,132507057873052),(1497,28253323300),(1498,9187383865151929393300),(1499,8560329699926614810820),(1500,122060489285830),(1501,8781690634858913194150),(1502,138552223965340),(1503,486447589735702601),(1504,128656686538949),(1505,8781708649255744790706),(1506,20670013481),(1507,1878127502812692562),(1508,27985240146),(1509,126458065084500),(1510,1531274456545771597),(1511,29058621481),(1512,53881573171241),(1513,25703497810),(1514,6577438802),(1515,3407966),(1516,51509836397080758250284443574531653638),(1517,1603340298128564265),(1518,98531217817232168599478341),(1519,27649335337),(1520,140754199961753),(1521,140754200355017),(1522,1845887460767726323996291728719876),(1523,8120655913),(1524,136904768413865),(1525,62128715685929),(1526,1657386792661942313),(1527,1845904795555053787171227095318532),(1528,1053944574970290234),(1529,20669898793),(1530,7932955736791659724953),(1531,1261054626585821192),(1532,9445818464107209556049),(1533,20670013460),(1534,68623484603344482165669647568469016580),(1535,229254751805507),(1536,229255355785283),(1537,999917328870596761),(1538,999917329071923353),(1539,569483248557709473859642834972),(1540,2515296122368746694291070814126084),(1541,1787979085415235588),(1542,118211794952215),(1543,1751946989861388292),(1544,20871340073),(1545,3137851),(1546,25636511851),(1547,1531273906789957709),(1548,66499000698574775524999317),(1549,8523251547150365376687),(1550,128657827389637),(1551,1153060608599883932),(1552,195720318058537),(1553,10920801280799883444249),(1554,20670226461),(1555,169330495414301),(1556,231453775028309),(1557,12617982821817884336153),(1558,130857723322541),(1559,231454378991683),(1560,128657222557782),(1561,1603340846676647972),(1562,1531270608053633043),(1563,27717689442),(1564,230284051237417362433620705284),(1565,56630352240681),(1566,172633727926331),(1567,6369310517320004581568349717807163),(1568,1333126515751460900),(1569,999920078253867035),(1570,136355146301539),(1571,19864559633),(1572,1391659019605188628),(1573,15168323771),(1574,1040449725517078678),(1575,228712848703543),(1576,1769961388370870276),(1577,1603338097897578532),(1578,8892402627248079429833),(1579,1477227411921223688),(1580,14124629654013445671652665942165471236),(1581,1657393389933035568),(1582,139104395952316),(1583,463918595878543430),(1584,1153058409308299448),(1585,24092885074),(1586,186923151433747),(1587,999919528229396633),(1588,76170850031399920573841494),(1589,10994759421918443831339),(1590,1914056232663302180),(1591,1071985919501590694),(1592,129758144315579),(1593,120960709206037),(1594,8117526774614037086363),(1595,1540282755445858323),(1596,230284051237417362433687814148),(1597,2580789),(1598,12765570287955625025562),(1599,1603406276679344236),(1600,14499546182396724600850),(1601,1270064574820999191),(1602,1080990368634101844),(1603,25502392365),(1604,1711540490115440685),(1605,20670750761),(1606,136902688039081),(1607,8120508436),(1608,22884925522),(1609,117661368910023),(1610,71032583247640519694049452),(1611,10403119253),(1612,1085494518957334697),(1613,19864559623),(1614,8781690634857772146863),(1615,193132549993065123368197554182),(1616,990912328639266975),(1617,15772303538),(1618,15772303543),(1619,128656552321223),(1620,8191345281056015818904),(1621,128106796474565),(1622,1414162721406099475),(1623,28253675602),(1624,175929444229161),(1625,1540282755446382662),(1626,209471395217463),(1627,25568968724),(1628,126458804109511),(1629,175929444237359),(1630,28253323284),(1631,120960709206212),(1632,990909030104334357),(1633,8117526774614708150424),(1634,13624737989),(1635,990909030104391880),(1636,72544220132995625156960456),(1637,1603343595455750185),(1638,140752253616209),(1639,12433447803443052937220),(1640,200569863221943472370722406404),(1641,1153060607526363296),(1642,229255355883602),(1643,188022327492615),(1644,140754468643004),(1645,1603343596932210761),(1646,139102651064468),(1647,25636511791),(1648,202317723713553),(1649,62129588387908),(1650,8633832893362184159272),(1651,1747441190875791432),(1652,1531270608053674009),(1653,14698586260),(1654,130304812990620),(1655,1153060607727722682),(1656,441399498229973012),(1657,7583785001),(1658,93702007797178550087516178),(1659,202318529044497),(1660,8486506694834891849878),(1661,8892389116999288766630),(1662,210013633863759),(1663,1153060607727673552),(1664,990910129817362633),(1665,169328817414163),(1666,100065961246871),(1667,25703719025),(1668,8389533806),(1669,8389533799),(1670,59380205240388),(1671,1630365194897940554),(1672,62129588289577),(1673,1607847196761096233),(1674,62129588174889),(1675,1896141898235486310),(1676,1720507014756221022),(1677,7584178217),(1678,855786745484386458),(1679,32989040001044),(1680,8744603470484557111450),(1681,53881573138454),(1682,231454446207044),(1683,209464213651524),(1684,1153054010523590816),(1685,382851052867125273),(1686,391859901389307929),(1687,1153060607526346949),(1688,9445872493556225515707),(1689,255041944849009795357267329028),(1690,9187564030580252770440),(1691,197366028484630),(1692,990912328840634522),(1693,25569280082),(1694,210470662272342588258800156676),(1695,210470662272311063061408563204),(1696,9187528014428490023111),(1697,25636331607),(1698,27716706391),(1699,409875400349900825),(1700,20737384535),(1701,4026925092),(1702,62126433837092),(1703,7583793193),(1704,230905831325756),(1705,20670554153),(1706,245135098992517561557031370756),(1707,13135613063733839470612),(1708,486426147178225700),(1709,1333127614860410916),(1710,140754199847065),(1711,187481162661943),(1712,1751954682080706564),(1713,62129319632937),(1714,66527702040617),(1715,8892389116449197318345),(1716,1387159818225623076),(1717,102770058307495982790811668),(1718,1958009),(1719,1062978720179380399),(1720,210027525103663),(1721,2523181),(1722,208915598770235),(1723,13578199816264370020399),(1724,1531271707766530077),(1725,1531399801005580317),(1726,1531271707766693965),(1727,21475229725),(1728,210014304919631),(1729,1531274456948449300),(1730,8121049170),(1731,1711436585125978189),(1732,463922444504809542),(1733,990912328840544404),(1734,1139531116543770772),(1735,544983389171138582),(1736,170427993546777),(1737,7018411948854286449054533474811925),(1738,1711436585125912645),(1739,210027525103647),(1740,14352066847730554765318),(1741,208922041360444),(1742,9187564044323074261144),(1743,28186746972),(1744,68725651243028),(1745,68727597604889),(1746,115455736574465212638429190),(1747,136904701313193),(1748,20804984887),(1749,1540278906820091977),(1750,21475860528),(1751,20871700562),(1752,68725584355413),(1753,210564865777705),(1754,131404458803358),(1755,1787985130246438951),(1756,21542969436),(1757,8670825501388973662362),(1758,8781695141206178521257),(1759,1531292598890307604),(1760,1711436583985127484),(1761,140752388227165),(1762,77380587503252942792122541),(1763,101561870416186148748034056),(1764,229254751756307),(1765,175925887361063),(1766,563012083211141161),(1767,9445732879216380444824),(1768,131954214576300),(1769,25635856415),(1770,1540278907021344790),(1771,139104932954332),(1772,8892393622247847977167),(1773,188022595969046),(1774,195717969240100),(1775,8892402629997261094961),(1776,25636331551),(1777,208915598630941),(1778,25503178877),(1779,25569501225),(1780,8389361705),(1781,1540287703517159497),(1782,20669898772),(1783,16980582632),(1784,382851053202513940),(1785,8892402627248079167657),(1786,28186746988),(1787,8892407134145973289120),(1788,1720437187243892823),(1789,119857237680279),(1790,117658147291287),(1791,208915598770221),(1792,382851053202513945),(1793,391859901724696601),(1794,108209781791925588034134052),(1795,210014103592991),(1796,71032583247640519895376044),(1797,8486466136591399796795),(1798,210014103625815),(1799,15906439365),(1800,4612194975768654815305),(1801,12684820629),(1802,169332106354748),(1803,1071984270166999223),(1804,23891640325),(1805,14463967755786193600518),(1806,1603350193397932105),(1807,999917328870596767),(1808,1153054010657964233),(1809,1153060609002799291),(1810,16980517051),(1811,1053959968133062742),(1812,1040456323392266441),(1813,131405465313438),(1814,1153058409375260841),(1815,59380205051945),(1816,563009333223718953),(1817,8389492756),(1818,70126184003807081819349128),(1819,51681073487897),(1820,53882177380434),(1821,6577414231),(1822,1441220607819079721),(1823,33249260510085932840034377),(1824,1711436585126027349),(1825,195721459228708),(1826,68726724976660),(1827,139104396075228),(1828,1135043461647220856),(1829,11807055738833701036141),(1830,21475729453),(1831,20670554148),(1832,495231026451139551355619393590),(1833,126457461932231),(1834,574474002033287802400930152614),(1835,8855509136350269907053),(1836,169881123905621),(1837,138551150084245),(1838,7010591510958326538409),(1839,195720318345284),(1840,1080966173539803194),(1841,102265856147493),(1842,563009333626634322),(1843,4058770141606545268804),(1844,4058770141606545367113),(1845,1612347497383649353),(1846,58830784749609),(1847,229256563884091),(1848,68726725263419),(1849,1004412131129745566),(1850,4058770141606411051078),(1851,196825936912487),(1852,97318457401512),(1853,68726725263452),(1854,77380107892411725147373768),(1855,4706088545150464936051576489255064),(1856,9445818464106940571729),(1857,77380144848943669944123561),(1858,33617994427942115373695103633691433075283809320964),(1859,1477242805352472646),(1860,999917328870793417),(1861,8486340043503917629498),(1862,9187550532427431878822),(1863,119860459299015),(1864,210563859537958),(1865,14832804012),(1866,8523224525002509721750),(1867,56629412683817),(1868,9335124487216131555484),(1869,16712081609),(1870,9445813951709476094112),(1871,7932955736241568293017),(1872,1085494517682479270),(1873,23958790251),(1874,855787295844221101),(1875,33249260510084283572568137),(1876,1080990368768319574),(1877,544983389372465174),(1878,117661771563207),(1879,72543740522151658665517205),(1880,103914654646424),(1881,131407411994782),(1882,131405465510046),(1883,16040845503),(1884,12766061181414587195474),(1885,9445818463005819003055),(1886,77380107883396829176987808),(1887,633897843891530345502507335840),(1888,113262516986039),(1889,8523364145387923792055),(1890,21475860512),(1891,68726724976666),(1892,62129789820969),(1893,563012083211132969),(1894,1153054010657808544),(1895,1085497268340637854),(1896,132507192090782),(1897,8117526774614707871804),(1898,8634067138824910708890),(1899,9298194960917522522197),(1900,13135216779954597150788),(1901,842270998262964375),(1902,8781708649257825312970),(1903,6287802016356599320177749073723396),(1904,13135135749249117954116),(1905,544982289659494425),(1906,124259512524978),(1907,1711499815500619836),(1908,1139540462862434491),(1909,4888645093211584347671181452214431),(1912,1080963974516498486),(1913,1080963973577007158),(1914,4868362683607821996782791742292127),(1915,8080529691030267969695),(1916,15533212478831359664196),(1917,569520729095499732234838278308),(1918,8855491124144743628838),(1919,9298194941130742661188),(1920,8117553798961385939130),(1921,954864286341185672),(1922,9298239945237085274180),(1923,231463842136086),(1924,102265185853589),(1925,1080966173539754042),(1926,13893099706),(1927,1062978719843868847),(1928,990912328102305951),(1929,633898146676459625114821296296),(1930,990912328840241306),(1931,72544183289048721295474772),(1932,9150666053125849776186),(1933,127008291594427),(1934,8389533737),(1935,1135035764393869423),(1936,8191345281055680168133),(1937,999920078253891786),(1938,18791727109),(1939,58830785011785),(1940,66196289538246061134823594),(1941,11585672273259821236250),(1942,1135039059976323196),(1943,1117024661466841208),(1944,63472726080060526395751056403349946372),(1945,8191345281055881379998),(1946,14131286924438918897776),(1947,14131286924438918897724),(1948,14832853189),(1949,7896044216645155479575),(1950,1720503715952754772),(1951,1080980471285088340),(1952,1135024768069632083),(1953,121510733381804),(1954,67103463608383189221335211),(1955,594282554151345461890183970986),(1956,11438116350465978597500),(1958,1121528814004437189),(1959,1716000116324532292),(1960,8781636581767243186374),(1961,131957100691567),(1962,7600914343464887795870),(1963,68311909709058664285110430),(1964,999919527893991621),(1965,855784546461147286),(1966,1720513611825987708),(1967,67103500542408131735937196),(1968,1071986469458526366),(1969,8117553797862679724218),(1970,64685132263725575643144350),(1971,129758144315565),(1972,8338730057169554972838),(1973,102767992790143508155433028),(1974,7785453845094555959446),(1975,71335294344904542227038366),(1976,990909030104015001),(1977,8892407131946950033568),(1978,1080992565912993898),(1979,131953878958192),(1980,1441203012076175389),(1981,7010587004609114611861),(1982,120960977658058),(1983,927842140230459543),(1984,68726859464763),(1985,68725785722939),(1986,1387235140342431803),(1987,75264229444655294423949468),(1988,7785453843444349042846),(1989,113811936993429),(1990,1058450378587521178),(1991,9298240003516235317372),(1992,67405694973207157117698206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2232427,get4 s2232427 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2232427 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc5e187c900c1 0xa722fac93d0416 0x2f42fa87ad84a6 0x11bc07e846d06e6) (w 0x3fc0b58c9503be 0x94c7c645f58386 0x2e261298b8895cf 0x11a6638846915cd)) (q (w 0x70c07f80bd0bea 0x3fc05e8b888387 0x2f423480fe8beb 0xdcc27b8f6e88d3) (w 0x325449e80fd0416 0x17d4234846d08de 0x3e42234c16b01fe 0x17d660e8ca104a6))) (q (q (w 0x17d47af82531d49 0x11a40b580ff017a 0x3a965b28efa8beb 0x11cc07d8bbd1e99) (w 0x5ac0e185f5183a 0x2182776c46901fe 0x3bbe44588c7159e 0x2c644e18ee71529)) (q (w 0x3d4c32387d90fae 0x12c417b8eed16b2 0x11cc14b82a7168a 0x5ac2fa8469183a) (w 0xa5e0e18dd701fe 0x3dec77f8f4f1dcd 0x10747528e1302e2 0x3d641678b330a72)))) (q (q (q (w 0xb1c1058f4d00be 0xe4c5e08299168a 0x11b42378f5f127a 0x11a42fa82a7052e) (w 0x5ac07f80bd05ee 0xfb453840bd8386 0x5ae0ce823281ff 0x18c20e1c17f10dd)) (q (w 0x136a14bc633071a 0x1bbc53444698be6 0x17d627488e48be7 0x231c45d8e0310c1) (w 0x21da538c8ad10ee 0x218a54ac7ab1842 0x22f4464888d159e 0x34965ac8d249ddb))) (q (q (w 0x2f20a3c281028d 0x24a444040bd9e72 0x22ea77dc86d1156 0x25aa7a5c86f1d92) (w 0x21e4474889f02fe 0x22340c68efc92d7 0x1dea77ec87911b6 0x3d427a6cb810ce2)) (q (w 0x6344414f4f87c2 0x118c68e4f5190de 0x6342884f598c1a 0x21c446288c7110a) (w 0x1740a08e9c8a23 0x22e44f988c49ebf 0x3e3610582d09edf 0x20543fc81f711c9))))) (q (q (q (q (w 0x7dc46f4f919082 0x2a1441e88130fee 0x1ecc3db899f1f22 0x16a43bf4f938c2a) (w 0x3e5624784188eff 0x19227a1c4911e85 0x365c5ec4a37946e 0x8cc07e80609f2f)) (q (w 0x23327ccc253054a 0x29727cdc8b3063e 0x3d4c3244a5d892e 0x18342ac82a29f3b) (w 0x32a2accc9508e2 0x2fc0554f9f826a 0x3e8e15a828c9f43 0x2d5a7cfc13b1f3d))) (q (q (w 0x1f641468649039a 0x35d42b28b578e0e 0x1ed44e187b7056a 0x5b40d18f469f4b) (w 0x3e9e277850e9e8f 0x2d9a7d4c78b0fb5 0x23f25b3c05d098e 0x1dcc133813700f2)) (q (w 0x226c2d4889c826f 0x11dc4a5846c9f57 0x252e3c389c314de 0x38827d6cf4309b1) (w 0x4640b24faf891e 0x226a7d9c13f1f63 0x1ed45028f851c4a 0x3ed67c98a8b0c2a)))) (q (q (q (w 0x1a443468dd31525 0x39342bf878d0f22 0x1ecc4cf89850b66 0x273470287bf0cf2) (w 0x35941c587bb1266 0x18543da876f0a0a 0x236443b8a9382fe 0x3ed442088150ff2)) (q (w 0x2d642e88f930c56 0x3e4e1d983689c0b 0x3ed6183857b0a01 0x1a1c2428d790c65) (w 0x2f27dbc4bf11f2 0x3e527dcc2f71602 0xdc41d24f958802 0x391e2498e469f77))) (q (q (w 0x7da7dec91f1929 0x28a43db880d1062 0x1ce27dfc7b50ede 0x3f060208685181e) (w 0x3ed41108a291386 0x3f0e27387b50ede 0x3f1600a80130a25 0x24cc7e28fc31f7d)) (q (w 0x311c54984e70f76 0x28a44e685450ba2 0x24cc7e287b50ede 0x397a549c4e70f76) (w 0x270c3b7857b1b2a 0xb043e986329b2b 0x1efc33c87b51386 0xdc424883a49f7f)))))) (q (q (q (q (q (w 0x19417343a58b06 0xe34280449180ce 0x62c2da8b809f87 0x184c5498e048317) (w 0x2ee41958f609527 0x16142f58fac9f8f 0x1aac05a8ed11f8e 0x4d41734fc787ce)) (q (w 0x278c37488f90482 0x104643868d0d0e 0x19e43da8d951386 0x1ecc4cf80570f7e) (w 0x20143f485d10c2a 0x2a4c43e886f1042 0xc1c2418f6e9527 0x2f747554f6f9172))) (q (q (w 0x6d406280c31492 0xb9c324815d043e 0x3edc3618723046e 0x12fc1f68f6f0d0e) (w 0x204c41e88c5097a 0x1eec4e689930fee 0x1efc33c87b3133e 0x270c64388b90082)) (q (w 0x365c33740c38f6a 0x2ebc3d9890f133e 0x3f1c444864913c6 0xcec22380c3084a) (w 0x267c409883d0962 0x237c30987b3121e 0x38142a08a9310ea 0x30e4c88e051c8e)))) (q (q (q (w 0x30c2a0c0bd1f29 0x138c0908cea9527 0x17ac2f68bb1092e 0x38140618a930b0a) (w 0x2a4e24b8e088187 0x23d611088f5190d 0x2f762d983230a1d 0x964702c6ef03ed)) (q (w 0x212440c87fd1c13 0x21ec0bf88eb057a 0x94c5e14f6f8186 0x3d142af4bc389ee) (w 0xb4c03083730b76 0x347452e4f4585aa 0x16ec2de806101fa 0x93c2008f451786))) (q (q (w 0x3ede7238f6e9e8b 0x2f127b7ce251edd 0x19243ec8fc78dde 0x21ec46e88e30b52) (w 0x30c7db8f6f1142 0xe961f283a48187 0x3dbe00d83870691 0x260e0f389830ab9)) (q (w 0x1ecc4cf8b431859 0x18244c14fb78c26 0x184c7db8f43192a 0x3efc63c49838962) (w 0x2404535857b0c2a 0x3f2609184de9f6f 0x3f2e07d8f430ab2 0x237c45987611181))))) (q (q (q (q (w 0x11dc15385588ec3 0x1d842b2862f0c62 0x184c3da876f1386 0x16145d88a9301f6) (w 0x30c29b89830aca 0x4e433749838962 0x3f3e00d83489f9b 0x105c2bf808f1edd)) (q (w 0x213c396878f0cfa 0xfc43328c0f1326 0x19ac3da87bb07e6 0x22cc46083050c26) (w 0x8423c7c7ff1036 0xb34108c18303ba 0x3dbe4c180c3048e 0x123c3f08eeb18e9))) (q (q (w 0x3b3a63ac401008e 0x1a426ecc4f71bb2 0x3764342812f13c6 0x226c6438d9500ae) (w 0x270c3f688091052 0x3b3e3d9899f0f6a 0x40c76784f71f49 0x3dbc05e83a50092)) (q (w 0x362a4c1c6131306 0x297423683710b92 0x15fa767c401092e 0x1d14607838d0f1a) (w 0x1dbc3b081fb0f1e 0x2b2430987b50f66 0x237c45988c109ce 0x3b3c4c187ff1036)))) (q (q (q (w 0x30c29b81ad0ba2 0x3dbc05e85450962 0x17ac2588fac8ec3 0x1d863b085850bda) (w 0x25741828255082d 0x29bc31988ad1176 0x9563b789931386 0x19fc39f801b1b8d)) (q (w 0xc1424289390d0e 0x21043fc88ad1176 0x1e362b5857b0c5a 0x1e3e46f8a8b11c9) (w 0x260e45c8a891175 0x15ac53b8a891155 0x29dc643878c9513 0x260c12a8a89115a))) (q (q (w 0x1eec3b789c30e5a 0x184c3d98a870f6a 0x30c29b81ad0ba2 0x22aa12ac76116b2) (w 0x16bc41e8813090e 0x15ac4a58e190b52 0x1dbc20084050962 0x10147db44879386)) (q (w 0x1fe442087b51386 0x270c2238487190e 0x30c30985370f6a 0x1d843c782550ec2) (w 0x1a14607874484ab 0x34723b0c4e70082 0x17a407e84df0286 0x24f46168dd90bce))))))) (q (q (q (q (q (q (w 0x387448b45e788ee 0x29ac3e58b190e8e 0x7a412382110bce 0x139c42488190ffa) (w 0x14dc458830511ba 0x3dcc2ae42118186 0x2b9c0f38dd90286 0x12464a80fb0c12)) (q (w 0x84405e83a51e86 0x17b42c28fac8423 0x23ac25882110bd6 0x3d2108c255117e) (w 0x1c1c1478139186a 0x1d843a18c0f0d32 0xc142738819088e 0x1ff434286b5056a))) (q (q (w 0x18cc24188490082 0x2d521d2c8a1056a 0x199434484850122 0x1a6470e83f307e2) (w 0xe943e58b190e8e 0x1ff440c884909ce 0x321c2be8d26874b 0x22fc1828211074a)) (q (w 0x139c06185371162 0x84612a88eb11ba 0x232a1d2c58518e9 0x1a6404d84290882) (w 0x16147a281f71e0e 0x20643fe84b11526 0x179e20088eb1092 0x3b1a1d2c4b10749)))) (q (q (q (w 0x12407c8dd90aca 0x297423680e706e2 0x179c45083a5092e 0x139c25882110802) (w 0x3e612a88eb11ba 0x1922108c3051461 0x23742d484870fae 0x3e410888bf11c6)) (q (w 0x14dc12a88b111d6 0x8464c880f98186 0x95670e8605007d 0xe961db83af167d) (w 0x270c7da8c871f81 0x22fc5eb84e70ede 0x206442488dd11d6 0xebe07c82110ffa))) (q (q (w 0xd1a1dbc4010831 0x1a40318835063e 0x2c647dc8f94890f 0x139c1d7864b0fb2) (w 0x3e610880f911ba 0xb62108c25116c1 0xaa417042d98cae 0x125e72380f8875f)) (q (w 0x3f3a2f3c4c31195 0x389407c46b58cfe 0x125c54588ac8ec3 0x29da3c6c0c30a6e) (w 0x184c3da876f154e 0xb624a5cb591176 0x124c4a582d98802 0x1e363c6849701f2))))) (q (q (q (q (w 0x252e032806705d1 0x1b023c6ca8b0f19 0x226c32b8641054e 0x1edc3b78a770aca) (w 0x2d6445c86130f6a 0x1e3416c88d91156 0x3e424b84930ec2 0xb6657580c30a6e)) (q (w 0x1eac1f58565187d 0x1f5c58c86990e0a 0x237432b8a850fb2 0x22c445f830511c6) (w 0x124c5ac87611142 0x14dc07c849705b2 0x1b642f346c18186 0x12c45c587d915ea))) (q (q (w 0x22c45ac86c10bcf 0x23742d480c30a6e 0x1b0624b82d911c6 0x33141dbc499076d) (w 0x1004061853708da 0x179c07c86c10932 0x237445888e30b52 0x14dc24b8b5905b2)) (q (w 0x1dbc7dc40c38186 0x47476a8d8a81f3 0x1ac31d89fb1086 0x11c216cc49914b6) (w 0x8a414f449786c2 0x1b0651d85048bcf 0x1d862f68fc913f5 0x6ea3c6c2530545)))) (q (q (q (w 0x210c31d41bb84a6 0x232468588cc9087 0x22f468588c09307 0x29764f888e89477) (w 0x1ecc4e1899f14d6 0x11dc72486130f6a 0xd3e1a78bb8950f 0x1ecc4cf8ec514b9)) (q (w 0x55430987bf0cf2 0x196c7248a8709ba 0x198c46f4a878186 0x30c7248a8711b6) (w 0x2a1e0618e4915d6 0x5da544c4f702ed 0x1d8c2454a9383ce 0x2382553c03b0917))) (q (q (w 0x3e72545c8db1516 0x1f6c3244b6184ae 0x2f5e6878bb98f16 0xce2616c3e31f75) (w 0x124c543433986de 0x2d5e1548b5686df 0x2b1a61ac9050c85 0x232445e8307154e)) (q (w 0x4b42618081012a 0x211422380fb0ab2 0x58c02181030ff6 0x39c3f088bc987f) (w 0x278c14786930962 0x227c15486490c96 0x140c72f8181187e 0x30d408186430aca)))))) (q (q (q (q (q (w 0x264c5028705133e 0x18543da87b30ede 0x211440b88db09ce 0x282a61fc62b088e) (w 0x282e27385a11f72 0x10c07d8aeb0ab1 0x175c1e98a0a8ab3 0x1dbc3d089331417)) (q (w 0x31d62d087b50f76 0x184a64ac09519d5 0x14ec29e802118ea 0x30f40964c758186) (w 0x1f1c3da80810e0a 0x30f644d82a90c2a 0x190c2b2855918ea 0x30c61f8c3502c6))) (q (q (w 0x2ae22acc36f150e 0x12c46214c3f89ce 0x2d5c325828f0c12 0xa9c6168733113e) (w 0x58c4dc84dc9887 0x3ee46218639120a 0x1edc3b78705133e 0x139c30a87b50f66)) (q (w 0x2a1c061853b11b6 0x1a4a693c55906de 0x267c324864b13c6 0x1ecc0488a050e0a) (w 0x226c30a87c70f6a 0x362e41e88131172 0x362a6ecc26710fd 0x30b43998f951346)))) (q (q (q (w 0xdbc5438447017a 0x14ec6938559054e 0x31d46c54e478186 0x1594482891d192a) (w 0xa9c54384471c8e 0x190a2accd270ab2 0x282a63aca870926 0x1f6c58c8af50f42)) (q (w 0x15943248a0b8fb2 0x14ec29e802118ea 0x30c47388dd0b42 0x3c044654c758ab2) (w 0x1a6451183ed062a 0x22fc32487d915ea 0x2f46168f950e66 0x349e24985a109ce))) (q (q (w 0x58c27183d31581 0x349c2b28639120a 0x96231cc5a10926 0x86c00286e303da) (w 0xbcc795828d00fa 0x1a643828a1d1446 0x1f643eb86ef15ea 0x20643fe88a10c92)) (q (w 0x31d203ec5a109ce 0x156446e88e70c72 0xbce54380c30a76 0x2d822acc1990389) (w 0x2a1231cc0c305e6 0x14ec29e80211416 0x238c2b388dd1ea6 0x30c31c88e705e6))))) (q (q (q (q (w 0x1274399863c85e7 0x3ec41a784da893b 0x30b42618ef508de 0xdbc17980bd0806) (w 0x310a1a7c0c30a76 0x1c144cf864313e2 0x184c3da87b30f6e 0x14ec54380bd06de)) (q (w 0x13f4508436f8186 0x22e44e883ed0e72 0x231450289931f2a 0x217c30a87b5069e) (w 0xd3e05e82f306de 0x3e721b7c1cd1281 0xd3c5b04639933e 0xeac668434f8186))) (q (q (w 0xec2458c649283 0x22f4245c3071226 0x256c72f8f950302 0x1ed43b789931f72) (w 0x21143fd88170c2a 0x2b06273862b088e 0x288c0c083831281 0x256c72f8ce10bae)) (q (w 0x1dbc3d089331452 0x25062d087b50f76 0x40c19d8ac10c26 0x2a1c1a78565120a) (w 0x3b52514c0c30a76 0x33ac7ca8ac1992e 0x64449b83249887 0xbac39e86c70e42)))) (q (q (q (w 0x287410b83ab07b2 0x17642eb8fc51446 0xa401780371cbe 0x1dbc3d08933121e) (w 0x1ed43dd87b31282 0x6b4545861309ce 0xd3c5148f530aca 0x30c29d853d0676)) (q (w 0x14040c0848a805f 0x1ed44c9876f1572 0x18146b5448b8c2a 0x28144c9808f0916) (w 0x30f2245c6150f6a 0x31fc09381211896 0x122c45c840119d6 0x20f42b2862b088e))) (q (q (w 0x1ed43b787f71026 0x2414081885f0c2a 0xbc1a782f30926 0x1ecc4cf8f9d150e) (w 0x1f2017c0c30c2a 0x151432182a70e66 0x239c29d80bd185a 0x124c01788dd0186)) (q (w 0xaa403e4121950e 0x130c7de807d9142 0x2a9a1a7c5450806 0x264c5028a791bda) (w 0x2f74348448b811e 0x176410b823d0d0a 0x1dec3ce842f143a 0xc1c2d0848b0ea2)))))))) (q (q (q (q (q (q (q (w 0x23c27383ed14ea 0x18ac22388bf0917 0x219442488190ffa 0x232c48281030aca) (w 0x1f845058ad8926f 0x33ac7ca8c9706aa 0x15942c4834f126e 0xbcc543853b0242)) (q (w 0x237406188e70b42 0x247431f4121805e 0x2f5a1a7c905093e 0x2a121aacf7d06c2) (w 0x122c15d815b0e2e 0x18ac22383551196 0x168442488190ffa 0x239c471856711ba))) (q (q (w 0x2a1c24980c30242 0xbcc0178865117e 0xbcc54384931886 0x4cc0ae402f8242) (w 0x4862b989168187 0x1762179c0891225 0x1e842d18b81042e 0x212c45342179266)) (q (w 0x2f1443b4355914a 0x127e5e2886e8917 0x226a29dc929111d 0x4fc78445a3874e) (w 0x14ee29d88dc8e2f 0x212e4608a791199 0x1ce249bc3711db9 0x53407149419566)))) (q (q (q (w 0xaa43e340e38286 0x166e276859a9417 0x3f0a514c6c302b9 0x4c44b34a758712) (w 0x85617082e3042a 0x4740244967820e 0x22344948878950f 0x2b6661488ca9517)) (q (w 0x182423089370eb9 0x24de383828e8ebb 0x2e0605380891a3d 0x125a179c09105e5) (w 0x1e2c3b9859b01ce 0x125e30386970e16 0x47e236811f08e9 0x22ea3c5c115154d))) (q (q (w 0x16a44564c298b52 0x2d643be86d8985b 0x31d62d488c6987b 0x1aac21f8e53023d) (w 0x1e2c209411f8806 0x11a438b841c8f17 0x1c5e200848f0fc2 0x278263fc3051dc1)) (q (w 0x225445d8c290ad6 0x1e2c56a49e19182 0xaa4579478b9326 0x2a163eb8a8499a3) (w 0x2f1204cc4950131 0x20c4406886f1c0a 0x2bcc4384d1f8fe2 0xf4c6e18a6a9a4f))))) (q (q (q (q (w 0xfb434c89690f96 0x139c32c83051a4e 0x349e29a8d1f055e 0x349c436835517bd) (w 0xd5627385350a66 0x398c5efc2bd1c11 0x1fb441488091a4f 0x14cc08f853506aa)) (q (w 0x2c1c3bd4355805e 0x2be657c826a9ad7 0x2bfa1aac71706a9 0x47c46683ed0a36) (w 0x139c29988b30a6a 0x1c5c1aa88c1005e 0x226c7028f8486ab 0x14d441e88130fee))) (q (q (w 0xd561aa88df005e 0x22344a086f91251 0x1e2a38bcd0b10f2 0x399c3bd85750ae6) (w 0x1e2e1f683051676 0x3cb24a0c58f0a81 0x7740bb81871e9a 0x1824306875d0b32)) (q (w 0x8347b34d8b88ee 0x3d0c65284611b16 0x342c7c7446186aa 0x11861aa84611eee) (w 0x2aca425c84b10cd 0x1f144cf869913e2 0x1e2a6c5ca6b0f96 0x230445988cd0b42)))) (q (q (q (w 0x370e3ff884d11d2 0x2304459878b1199 0x38163ff884d11d2 0x39923d8c05d0f61) (w 0x38262738d0b1566 0x3814723c98114d5 0x39262d088e89c0b 0x47c70284e71b16)) (q (w 0xbc22384610a72 0x3cb2230c47706aa 0x1e2a702cf771a16 0x23a445988cd1c92) (w 0x38243c5c7ff109a 0x381429c811f13c2 0xd54599802f088e 0xf6a230c46108ee))) (q (q (w 0x15f41c38485199e 0x34346c589690fae 0x22bc27383050e72 0x1fec42288bd1566) (w 0xf6e6e18d0b1192 0x100c2368e53087d 0xd5422383db13c3 0x333e1aa8e0487b7)) (q (w 0x333c29c846107b5 0x331465043db805e 0x10042478f951e66 0x24d649a892a88c3) (w 0x3cca230c46107b5 0xd4c26d87e1027e 0x118409fc48f1f2a 0x1c34132435387b6)))))) (q (q (q (q (q (w 0x11860448d5487b7 0x384401f8413090a 0x2314280818107da 0x22ac08f83051866) (w 0x2c643a3844d0a72 0xbc2b88d750f96 0x236c41e88130fee 0xd4c46f889b06aa)) (q (w 0x21d21a9c3531172 0x331479143559b9a 0xd4c2478f95027e 0xd4e2b38adc827f) (w 0x254a386cc91081d 0x32863248c918552 0xbc09f865519dd 0x333e106863c827f))) (q (q (w 0x33be4388ec9118d 0x35564358ec91139 0x227c46d8c111515 0xc143864d8b90f2) (w 0x189a704c4e71b87 0x16647404e658506 0xc1459d89690a02 0xfb42738697125a)) (q (w 0x3a061f68bd492d3 0x23c65eccbd03ed 0x2d765ae81f69d9f 0x21ba76ac69903ed) (w 0xa3a76ec8bd0ece 0x25a261ccc891872 0x2ddc47e496998c6 0xfdc1fc8bdd143e)))) (q (q (q (w 0x1bec39c89330fb2 0x23f627386f90dfa 0x3b8632c813f0c41 0x180c30085850b9d) (w 0x59402e805b1cfe 0x138426c81251e86 0x34d273fc65907ce 0x3b3426c80dd1e72)) (q (w 0x59206ec65907ce 0x138426c81250282 0x380c4554d3581ba 0x3b36462887510be) (w 0x22e2775ce011125 0x3bd67708a3b9476 0x15c443189251119 0xfb434c87cb1aea))) (q (q (w 0x260c2738ef51dc2 0x9fc7024f019dc2 0x4fc7808e058c4e 0xabc7674f019dc2) (w 0x204c41e885f1e0f 0x3bd677a8f010fee 0x4fc73284e70e2d 0x4fc5788ef51dc2)) (q (w 0x399443a47179dea 0x35d43e886791c7a 0x3bd438b88db0ae2 0x226a38bcee1027e) (w 0x3b8438b8e3d9e16 0x21145ae888c8e2f 0x381468587fb102e 0x110404d8ee1027e))))) (q (q (q (q (w 0x3f32702c7170806 0x192c2d18cdf13c6 0x1f9446d883d1026 0x15c46ba87c5133e) (w 0x3b842238e0511b6 0x3b8471e8717084a 0x18a406e8e7e8b47 0x139c4b440dd8cb2)) (q (w 0x374459871787da 0x37646688df0cb2 0x3744b4cbd314b9 0xfb446f84e7027e) (w 0x3762d188c1119a 0x19641f38d350c51 0x39243be8a229a6b 0x34d408f4e0591d2))) (q (q (w 0x110446f813f1c0a 0x374201843f062a 0xa0c31140dd8b46 0x168e63686fc823f) (w 0x31b626f8fb108e1 0x2a9a41fc08f107d 0xfe45544d358712 0x22b457988769553)) (q (w 0x216449588829c7b 0x2d6439c4e7f916a 0x192460987729dc3 0x4fc6f780dc9827) (w 0xf6107803c81bb 0xda221cc4390f45 0xdf47c9436986fa 0x1f0627b87c086fb)))) (q (q (q (w 0x2b0a744c3ff1d11 0x94c4134ac389ea 0x3bd61288f56904f 0x17ba094c1291d5d) (w 0x9441de45ef83ce 0x1d8601e8760877b 0x276a62fc32318bd 0x10c7e549db897a)) (q (w 0x386e0338e1a9d5f 0x3a92582c0131609 0x182c5c94ea5968a 0x1a4e1dc86928c17) (w 0x3b7a5c9ce191d09 0x3a1613380a9014e 0xf022f5c5eb0ec1 0x94c75243c18caa))) (q (q (w 0x3a9615e8ece8ec3 0x3b3e2ba818112b5 0x16d425f8c5f11f1 0x15f434386490c96) (w 0x237440c88490ffa 0xe3402086990fb2 0x1d143e28631139e 0xaa445f88cb07da)) (q (w 0x37447580dd1142 0x317e06e88dd09ce 0x195c38b8e211161 0x159c24b47178926) (w 0x239c24988a111ba 0x125c03e88e6892f 0xfb446e813f0e2e 0x317c06e88cb117e))))))) (q (q (q (q (q (q (w 0x1f606e88dd09ce 0x2fe224bc535023d 0x2f144284717846a 0x38b25fcc2a914d2) (w 0x24c12d4c5f8a72 0x2f144e089288127 0x38b650388789383 0x1f5c4e187051871)) (q (w 0x3e0c738864b071a 0x20c43f888c10552 0x14cc1f38a4e9873 0x322448a4a4f8cb2) (w 0x270c38283f307e2 0x192c3ec87d70d32 0x23347c18483090a 0x3a0441a87f3101e))) (q (q (w 0x1f425884471872 0xfdc1fc80929dbf 0x1bbc37d86991256 0x194451387d91106) (w 0x20346148b6910de 0x19325b4c8b50fe2 0x1af43eb80ff185a 0x3c061f6869d0e72)) (q (w 0xc143288d250fb1 0x34a478088a718ea 0xa9c2b2858116d2 0x83c16581230206) (w 0x1954249863f0c76 0x2ed462f8e7e96d3 0x349436c88a49a4b 0x2bd433c8cb110de)))) (q (q (q (w 0x19443ec87df0df6 0x349645a88bd0b42 0x2ed462f864f1dd9 0x2f843278a8a98bf) (w 0x1c043eb8c5f17f2 0x1d1430387390dd6 0x29a442d464f9a4a 0x1f645da86ef1517)) (q (w 0x2acc2d0864d089a 0x1954692864f07da 0x48c0938b691d7a 0x83c1538b6d0596) (w 0x1954249863b0c7e 0x1f426284b11dbe 0x193e58689008c9b 0x3c2c4518a4f0aca))) (q (q (w 0x1d4c5974b0d9146 0x2c36586889301fe 0x3b3c5ee8e0718b1 0x2c6457a899f0a02) (w 0x16842eb879f0f36 0x34a4271889f07a6 0x195441487ed1012 0x3eac734479b8aca)) (q (w 0x2cbe2b288950b02 0x24cc5978a3d113d 0x1e6c44980ff0eaa 0x83c16581030246) (w 0x124c32a863b0c7e 0x1841098895161a 0x131c258864d112e 0x2312326c07d098a))))) (q (q (q (q (w 0x12c432688b91d02 0x2c14132464d80fa 0x28f64ca80fe8f37 0x3e8c34686e303e1) (w 0x1f5c4e187051912 0x39c43258483090a 0x18446f82131f06 0x30e427387f7107a)) (q (w 0x131426384b1088e 0x2c360358b58960b 0x29a442f8b8d1d79 0x192c22687d90dde) (w 0x48c58684e71172 0xa9c1078b6d0596 0x124c32a8abf0c76 0x2c1626284b1160a))) (q (q (w 0x193458284e71135 0x15cc1ec407d80fa 0x3bc4448464d8bba 0x30a461e88a4960b) (w 0x9ea586c8b51172 0x399240fc24f103e 0x127431d4b2f8a72 0x2da611c85d8893b)) (q (w 0x352a5dacd13140d 0xc2438f803b0576 0x2bd42828a2305d6 0x15cc11f84e71632) (w 0xbae2d08bb50aea 0xc264418f5104c9 0xa9238fc79b1da9 0x5ec0db479b81f6)))) (q (q (q (w 0x5ee33e8685003a 0x9ca190c3211f4d 0x8e41734c29849e 0x22ec68d886e9873) (w 0xcd42214c3d917a 0x100c63380b3099a 0x31665098276899b 0x29321a7c34f0939)) (q (w 0x83c1684a4d8166 0x319e106818498bf 0x30a41b982310b99 0x79c7a38c710aba) (w 0x349610581849a27 0x21a2694cd0508e9 0x39c6445888d1d92 0x3a0646c806d10ed))) (q (q (w 0x1eac61288051225 0x3bf42b38add0a06 0x1e843ec86ef1632 0x1f7c33c84910fb6) (w 0x34643eb8e811b92 0x3a067a98e7116b2 0xd4e46d835310e9 0x397612782d31cb9)) (q (w 0x1e84510835311b1 0x3b2443e435395ea 0x21fa75ec8e511d2 0x3c7a76fc86b00da) (w 0x34a2778c64914d6 0x100c21f84411ca6 0x3bf604780cc9a53 0x182651c2531945)))))) (q (q (q (q (q (w 0xc1477f4f01816a 0x2202791c8c11166 0x22ac616886d00da 0x179e2f382a280db) (w 0x237a799c5351cc9 0x6740e54c5398a6 0x31645fa419d848a 0xa3262cc0b30502)) (q (w 0x8560f98773042a 0x246279cca1110cd 0x24663fc88151082 0x165e02280430b2d) (w 0x1274399839d09b1 0x127632a8493157e 0x79c5b3804505a1 0xa9468e829f1e86))) (q (q (w 0x3d1607e824f05aa 0x237a7a6c0fd15cd 0x2c14444478b8f16 0x3c4466484da9ea3) (w 0x328a664c14300ba 0x16c2e68cc90eba 0x1d7624e8f4d00ba 0x1834788c5ef0545)) (q (w 0x3d5e07e846f03ce 0x192231cc6390f89 0x11bc1f58f6797a6 0x3d4c31c862f08ee) (w 0x1e2c3ae87a916b2 0x127407e84471476 0x1d767608ae68c73 0x37f27b7cdd305c5)))) (q (q (q (w 0x18347aa8f6d0502 0x270c480872e9eab 0x19243ec87d715ea 0x14fc578472f9ea6) (w 0x11ac62f8c709ee7 0x3df65738b8901f6 0x16647c9c65f0c91 0xdcc63885630aca)) (q (w 0x18240f38f7d1d82 0x127451d878b1946 0x2ccc3974f7d888e 0x3df67be849d0e5f) (w 0x5b440f86751851 0x18c233ac24f054a 0xa9c63885651302 0x2f0c5c4846b0b32))) (q (q (w 0x11ac2f34fa595ce 0x36d416e85630bde 0x182430681e71f4a 0x111c51d878b1946) (w 0x18e424e8f7d0e5e 0x22cc79388e48c73 0x218a397c8cd11be 0x2312793c85f1a16)) (q (w 0x119c3ae49839306 0x1d7631c84c516ca 0x10e47becec11ed9 0x3e9e32f8d189f4b) (w 0xd3a7d8c6eb04b1 0x13dc3ae4fb78caa 0x29c43dc8ecc8ebb 0x9ec7b28187187a))))) (q (q (q (q (w 0x13147d28473052a 0x1e8c258824f098e 0x18ec5f08733072e 0x1d7431c86550c7e) (w 0x2ccc7d3878a9ecb 0x111c3ae8f651476 0x236a3aec6390962 0x270c34c84e71206)) (q (w 0x260c3ec87d707da 0x28ec3c58a3b0c96 0x12c47db84470f17 0x14fc3104f658c72) (w 0x215a7dccd5d1f4b 0x336c4538881159e 0x2d4c58c8eef1dda 0x2b3c3ec8d18959f))) (q (q (w 0x195431f82a71f72 0x18e42588f650eba 0x2ccc7d3872e8ebb 0x18e42588f650eba) (w 0x1cbc249878a8e5f 0x1f431c84b1088e 0x48c5d146398c22 0x137c7d9816508de)) (q (w 0x1d7632c87788e5f 0x23043c5c83f10cd 0x139c76a4acf919a 0x2e8e3ae863896a7) (w 0x7dc18f83050e55 0x209440387eb1102 0x221444888831112 0x71c07d8f8c8e57)))) (q (q (q (w 0x8ac71582a5053a 0x992776c05b00be 0x173a777c7390df2 0xa727b2c05d1e9a) (w 0x3e9e12481ff040e 0x219a7ddc9710c71 0x2304459887d1c06 0x131c0304e03919a)) (q (w 0xf45cd4fbd898a 0x9ec39785ff1f83 0x3e9c03080b907c2 0x19641278be11e8a) (w 0x1dbc63f472f9c4a 0xf4c39582670df2 0x5840a984e10136 0x3d3407e8f230cb2))) (q (q (w 0xa14312472b9c4a 0x1b4586872b1f4f 0x3ef439786591e9a 0x2ec2395cba30c72) (w 0xcdc7a74eaf9d5e 0x250e4a18061066f 0x3abc2ca8c5f0f5a 0x1eb67de86590bfe)) (q (w 0x1eb63d683e100c1 0x11dc1828ef91b3d 0x265c0368b0d09b2 0x8242fb820703fe) (w 0x3c8c39587ad0492 0x3ef47dd86590e5e 0x17de31c8e251746 0x2d9405c817104f5))))))))) (q (q (q (q (q (q (q (q (w 0x1442395c24f17c2 0x1dd44af89b715aa 0x2c341828c7f0eda 0x3c8c03085bb00da) (w 0x11dc7a18f590e56 0x16642f48f6509b2 0x3ef47dd86590bee 0x144631c8e251746)) (q (w 0xa8c26d8465066d 0x250c62f833782ca 0x2f841278eaf0b2a 0xf847128f450cb2) (w 0x10c0ff833688cb 0x11942ff8249040e 0x2f847a2806107c2 0x9267128659049e))) (q (q (w 0x11bc0f386090ab9 0x157219bc0fd16ce 0x16560ef846589ee 0x3be43e587d91de1) (w 0x16540368b0d060a 0x17b419b84771e86 0x3c8c28882dd07ca 0x38947de8fbb0492)) (q (w 0x50c2708ba30c72 0x3ef432c824905ba 0x92628886391746 0xf2463684951b9d) (w 0x19645f08f4500c2 0x3ef47dd82490bd2 0x138219bc6391c4a 0x17a419b82dd0286)))) (q (q (q (w 0x3eec32c85110492 0x317a124c6391f7a 0x13dc413433781f6 0x16c02f8585030a) (w 0xc1477c8df4892b 0x16560368b0d0a23 0x90c2ff8fc10465 0x196426c8f4303b2)) (q (w 0x90e58c8c7e83b3 0x93c5f080b91eb5 0x18e4124805b0cb2 0xddc61b846c8bef) (w 0x1db46f28b5900be 0x2c341218c7f0f96 0x2f0c2fb8f2300da 0x18e471281d907ca))) (q (q (w 0x16520ecc2491746 0xb4c75d85651d5e 0x17c02d8f608b2b 0x1fe440a81f68bef) (w 0x1444389856b0922 0x17dc0368b0d0486 0xb4c79185950bda 0x389432c8fbb03b2)) (q (w 0x7661248ba30c72 0x2f8413d8dfd0549 0x90c3ec4511849e 0x3c8c0368b0d0c96) (w 0x1ee476688b88b2b 0x1e8c13d818714e2 0x18e432c824f17c2 0x2f0c2ca84b11746))))) (q (q (q (q (w 0x12c45d186391c4a 0x2e54325459583b2 0x1b463f8b0c8e57 0xc2445c4495892a) (w 0x17dc121806c8e5f 0x2c6437d84950e5e 0x8b4791864b0fb2 0x764258859505a6)) (q (w 0x9245d186391c4a 0x90c3ec864883b3 0x1444791806d161a 0x16f41158231045e) (w 0x389432c81d90b32 0x7661248ba30c72 0x1f2121cf1f1c7d 0x3e320ecc61103b2))) (q (q (w 0xd5a124c1690f36 0xd4c3e643398672 0xc5475e86310f96 0x34c59983591ea6) (w 0x317c26d8f47017a 0xa9c3b080fb08c6 0x19d40b884c507be 0x1845cd816702da)) (q (w 0x195413982751e8a 0x93c5f08af10502 0x3ef424e40d3991a 0x5c47ac876086a7) (w 0x59c0b682d109b6 0x9ec07d8fb31736 0x13141ef80b9103e 0x34c1a98f4500c2)))) (q (q (q (w 0x236a069cc8d049e 0xb4675e860b06aa 0x5121aac2810af1 0x18fc164873307c6) (w 0x328a24ac6550926 0x93c0f282a51eaa 0xb42288c05b00be 0x9ec5b28187044e)) (q (w 0x17c646824f1eda 0x2e42888b3300b6 0xd5424a85111ea6 0x34e0ec80d300b6) (w 0x79c27b824902ed 0x3e72168c2531712 0xb441aacb5917a6 0x2cbc0d5898307da))) (q (q (w 0x34c0ec83531476 0x2b9c19b8c708357 0x3d3403083731712 0xb460ec81ab092a) (w 0x11c45b38bc10671 0x54c31084d509ae 0x17426380fd0176 0x3d4c4238ace8177)) (q (w 0x3ac426d84771ea2 0x3d0c26d4337854e 0xa7c14e8fb303b6 0x13141ef8253066e) (w 0x34c16880bb00c2 0x2ee0ec81ab092a 0x3e3c79389251305 0x28ec7a880bb0a72)))))) (q (q (q (q (q (w 0x34c0ec81ab092a 0x12c47408f168177 0x195424e834f171a 0x20aa0d5c0d303b2) (w 0x47c1418e3509ae 0x2f0a08fc5390042 0x24f412484f70f92 0x3d0c7ac8ca28493)) (q (w 0x3cd2124cb890492 0xb467c7864b1046 0xb44258824906a9 0x28ec08f898307da) (w 0x17c06981d90356 0x3c9a05dc0bb00b6 0x3d4451d8acf107e 0xa9c5c441ab9306))) (q (q (w 0x2ec24a80d30356 0x260c1f6835503b2 0x76405d84951476 0x23a45da887c8177) (w 0x9267c980d391be 0x254468985990aca 0xcde65183730c12 0x9265998f530491)) (q (w 0xa0432a8061066e 0x2ec16982d517c2 0x5da19cc1d9191a 0x9bc63881e718ce) (w 0x328c1b983370c12 0xb541698061049e 0x323419c84950492 0x47a137c0bb03b2)))) (q (q (q (w 0xa0c07182dd00be 0x34d47b5411f8042 0xae437c89931096 0x219c567892b0576) (w 0x23343ff884d1122 0x3e7433887d6866f 0xcdc15e81aa8673 0x9bc0ec8447092a)) (q (w 0xcde2b284648357 0x4456a849105e5 0x1bbc33c875f04b2 0x1f445b182bd0e8e) (w 0x77c19b862f0f96 0x17347ab84771e86 0xcde25882dd00ba 0x211440b87fb1da9))) (q (q (w 0x159478784e50ae2 0x139c0bf8874869f 0x1f2c377869904b2 0xcdc1a78901057a) (w 0x3e3c4c183ed05a2 0x47c7db8f511476 0x76405d826f0356 0x11cc3048a2a85a3)) (q (w 0x1ccc14a8397030a 0x18fc31d8353058e 0xb4412486550926 0x2ec13781ab023e) (w 0x346c47240bb83b2 0x2ea08fc8e910fa 0x219a05dc1d91d36 0x2ec03e41ab9e4e))))) (q (q (q (q (w 0x39d446f407d8c22 0x100c65140bb9166 0x1f426180dd03b3 0xce478f80ba84df) (w 0x11dc1378b331476 0x100c21f831513c2 0x1f426180dd093a 0x9be53481aa8177)) (q (w 0xa7415282070f5d 0x92214ac2531f32 0xa5416980b7165e 0x5d40b88edb00c2) (w 0x7642e382530c1e 0x110421f80bb0656 0x130c06e849d0806 0xf8427040bb80fa))) (q (q (w 0x196426683351f66 0x10fc74d8e5308ea 0xcd206ec4c30806 0x34a406a84e107c2) (w 0x196474d862501ba 0x130c2018441087e 0x397203ec07d0176 0x30b445540bb84fe)) (q (w 0x2ee05d806081ab 0x148206ec31f1b11 0x25320b8c51f079a 0x38ac28e41758666) (w 0x162432141d98a42 0x1e940b68ef68493 0x5b479442958a4a 0x22ea168c51f034a)))) (q (q (q (w 0x1714030432b8b3a 0x8bc2e543379786 0x51a117c5210a3a 0x2b0c5be82730792) (w 0x30cc4564147834e 0x21dc11f83da8673 0x344443e434f91c2 0x2ee42a8435391d2)) (q (w 0xf6e2ce8bd686ab 0x39c21a7c34f1115 0x8c42e544659de6 0x284c4a2851e88eb) (w 0x76c151449583b2 0xf241e28ac2899b 0x14462e1895089ab 0xd56274859d06a9))) (q (q (w 0x2ef2288c3730a21 0x2d1403e4579808a 0x3d3419b459584a6 0xd2e1a584da866f) (w 0xcdc24a80fd1e21 0x19222e3c1e704a6 0x182e70185f79e6e 0x182c664809901bd)) (q (w 0x53403e8175004e 0x2ecc3ec40998286 0x5e40bac64901bf 0x3532305c19b02ee) (w 0x18e6474887d0a36 0x166403e860b0bee 0x3f415182a70b8e 0x94c2ca849505aa))))))) (q (q (q (q (q (q (w 0x1f424e833703ce 0x17bc2cc80988b8f 0x94c07e82a3054e 0x127419b8ec103ce) (w 0x171c5a384030a5a 0x17143d2409980fa 0x100c199809900c2 0x1f42e3852d168e)) (q (w 0x8d433c8dac8133 0x30f47218338866f 0x3bb219cc7cb1632 0x8943e48475037a) (w 0x94c0cd8e8d0b96 0xd3c1328464837b 0x18e431887cb0df6 0x385c232c187069f))) (q (q (w 0xc4c02d85cb0a3e 0x2ccc15381bd1a4a 0x1f404c8627093a 0x171e23a829c837b) (w 0x94c0b381690a3e 0xa8c0b6851e8bdf 0xc4c02d80fd0b96 0x26403e81bd0bde)) (q (w 0xce431841bd84a6 0x2ccc2978179023e 0x6f4296849d0132 0x11922f7c2a700fa) (w 0x16c2e585251586 0x14bc15385ef0626 0xccc04c849d1666 0x100c03e81bd0a5a)))) (q (q (q (w 0x171c29244658b2a 0x59e129816702d2 0x3f42e58aad0545 0x11940b3831300b6) (w 0x1f40de852d0666 0x165420182530132 0x77c2c2855c8133 0x1f44b9809882cf)) (q (w 0x6f6198843e8133 0x22ba195c32b1179 0x119643188791c02 0xd3a2c2c8bd1566) (w 0xd3e5cd82a71666 0x61c0cd81a705ba 0x17c02e849d02e2 0x171e03e80990a22))) (q (q (w 0xb7410581a70375 0x118c0ed8f590546 0xd3a0ddc2531e86 0xf74024434f830e) (w 0xa7c0ed80fb08d6 0x14921eec253053a 0xa6423883c50792 0xd3c1ee8d2502ee)) (q (w 0xf44297825305ba 0x127428885c70b1e 0x17402f85950376 0x3e1a14cc07d0132) (w 0x94c6148147077e 0xce44804147834e 0x5dc0bc811f1666 0x11c407d81470536))))) (q (q (q (q (w 0x127414c81a709aa 0x14bc20182530a22 0x16540dd85c70a5a 0x1f404c805d00be) (w 0x17e41048fac828f 0x19642df83e10c02 0x1f404c81470a4e 0x20da04cc07d09ea)) (q (w 0x1743068467034e 0x5bc307414780be 0x26403e8a55028e 0x89c115851e828f) (w 0x6ee268862082df 0x8c429683330f85 0x1840f082a5092a 0x2324559842c844f))) (q (q (w 0xb446a082948457 0x16c0a88ae70b96 0x2d145c38467044e 0x26403e814704a6) (w 0xf2c1e7851c8133 0x1f44b98098828f 0x89e52b80608133 0x8a14ac97300f9)) (q (w 0xd6c221862701ae 0x26214cc609065e 0x158a04cc07d09ea 0x14bc5f442d18b8a) (w 0x227476588a28673 0x21521a7c89f10d6 0xf4644a887f124a 0x68413f8e5516fd)))) (q (q (q (w 0x67e2e2819e87bb 0x6340528d371541 0x14e4310442d863e 0xede69783b688c7) (w 0x226a05ece0f0179 0x279c76244679f0a 0x5fc6b5446b84ce 0x18d224ec4e71542)) (q (w 0x3682288c2bd196e 0x33cc4514595857a 0x9445a245bf90fa 0x238c2b588ea8b8f) (w 0x23a468788e48bdf 0x18066b2887c8bef 0x33b2305cd310c7d 0x242c309460f96f6))) (q (q (w 0x18e63b9889a8c6b 0x1ce2338c62d05c1 0x1c741b446759552 0x288446f42ed85da) (w 0x5ae122816a86d3 0x71a122cc471041 0x183c31d471d8042 0x29dc457460f8c7e)) (q (w 0x1d7e2988dbc8e5f 0x224c73184e91591 0x14bc0cf4761913a 0x13a433b479b89e6) (w 0x1eb615586868f47 0x2b4434382ab05c1 0xc1445842ab8922 0x1ee61828a488f5f)))))) (q (q (q (q (q (w 0x1f0e27a819b02e1 0x203a40fca911571 0x208e00a80111d56 0x540088dd5101d) (w 0x175c6be8ad0904f 0x20ae67089d90bb2 0x1a2433280a704cd 0x212e3828772906f)) (q (w 0x992485cedd1129 0xb9a49ec739147e 0x250e11f8189193e 0x19ea2bbc5771b0d) (w 0x41464f494d87a6 0x2c6466d41058262 0x257e3d788be8263 0x343a099c13304cd))) (q (q (w 0x195c71049978b3a 0x279e37d81f693c3 0x6bc3e84a2b9256 0x6be15e8a6b03ee) (w 0xaf411f8db905c1 0xf0c1e784e0947f 0x18ec1ce84e294ab 0x1a246058c78873b)) (q (w 0x2a7453a82c50e72 0x2af44e184e914de 0x20c12e4a578ede 0xfbc1f688c294df) (w 0x2aa629783dc94e3 0x14bc3114aad89e6 0x2c3615e8cbc959f 0x18f431d82c716dd)))) (q (q (q (w 0x3c0a5b3c655168b 0x16245b74b7b8166 0x15cc03845898c7e 0x1dae1ff876a80e3) (w 0x1740a783351679 0x33e44aa4b87816e 0x9fc5cdcb87172b 0x18843128d5d0a5e)) (q (w 0x2e525d1c3ff08c6 0x94c2664b9587fe 0x2ee6133888c899b 0x2da5c3cb871729) (w 0x282453f4bbd829e 0x30341334a098552 0x267c38986fb0c96 0x19545d14bd78e1e))) (q (q (w 0x2fa6595864a9747 0xa7a305c4a30c15 0x2e12614cd1d1cb6 0xc144594b8594e2) (w 0x30f66df8413185b 0x2342623c7951185 0x2242633c8d70ad6 0x29c445a4a839506)) (q (w 0x26543244b85970a 0x5246da4c6d9bb6 0x2f6263fc2a3053a 0xab43d64c9f8df6) (w 0x1eb65d98d50855b 0x107265bc3ef09f1 0xf341ae4cbd8896 0x33b609281649993))))) (q (q (q (q (w 0x1702679c4d909c2 0x31366268c550162 0xaec665846104b9 0x2c6437786990572) (w 0x5fc32587d91a96 0x53c0ec4461847e 0x2894535414f887a 0x343e058822699f3)) (q (w 0x7125c7c4a1171d 0x2fa2689c16900de 0x640d94d1d8962 0xfdc27887389a53) (w 0x10c0ef8e9889e3 0x34d6251841c9a5f 0x1d126a0c4a300d5 0xfd46a34d5187de))) (q (q (w 0xfd425a8b369a8f 0x340c03f86f29ad7 0xfd4078809f0106 0x28c425868e80ff) (w 0x12de0778159096e 0x1622347ca991255 0x7fc0e34589923a 0x16262c48b4483ff)) (q (w 0x2c52425c5671159 0xe842e44a998042 0xb721d0c419083a 0xf841ba45c980be) (w 0x15822afc55f0bfe 0x157c2dd84f706ea 0x18f45b782070402 0x160403584a70926)))) (q (q (q (w 0x2f1443944a78caa 0x9645fc81c2962b 0x12a460f4bf98552 0x139c6a844a98c7e) (w 0x118c05f8fa69aa3 0x35444554d878caa 0x18145804d899152 0x2d5423b84130c76)) (q (w 0x1f46c44b01860a 0x2c0431282850a5e 0x23c6f780bf080a 0x26dc37586f1125a) (w 0x12a41538a690de6 0x20b2580cd870caa 0x20744108849171a 0x21dc13f888a971b))) (q (q (w 0x1dfe25a877e9b0f 0x269a6c4c3ef1d4d 0x34d420c808105ee 0x11324d3c17f0946) (w 0x201a6cfc5270a5e 0x36e6008801304d2 0x27fe25a89ff1a85 0x36f66a189951bb5)) (q (w 0x99a676cced09b1 0x267c487864b0852 0x14840c38a9a9b9f 0x13cc67d4dd58b32) (w 0x37d625a88d699f7 0x5fc50889a51355 0x14ac67d4e03811e 0xf942fc4e178342)))))))) (q (q (q (q (q (q (q (w 0xfd44ff45838b06 0x38d62ce88e693ff 0x5c628f81710b95 0x21820a3c14703b1) (w 0x53c21f41d98b3a 0x1f2428f414f8886 0x8ca71fc4f5034a 0x1840d281e30b8a)) (q (w 0x60c0ff8f68834b 0x8ce2778bfe83ff 0xbe2277c1e70f19 0x103c01f808d010a) (w 0x36fa01fc3ef1b7e 0x1e3672082f9944a 0x1142bc8dfb053d 0x2ffe1ca8e8e944b))) (q (q (w 0x37aa6dfc5a11c19 0x52416e4995932a 0x22aa6fdc2a3053a 0x396e45788b31a16) (w 0x39762d084e71ecd 0x369c1f7865511be 0x194c2558e229ce3 0xb4c6dd4e758e66)) (q (w 0x20be15e882e9b77 0x15742b1839706e9 0x3a063048403072f 0x15825ddc5c31775) (w 0x1824753c55d0792 0x3abe4c288ea9d57 0x159451b84771bed 0x1840a181510b32)))) (q (q (q (w 0x24a22ddc5bd0b76 0x3aba2deca070dee 0x17842f185bb0c42 0x1a1a2ddc5810b32) (w 0x221a17ec66105fa 0x17222f1c79516be 0x1abc46945c980ba 0x211c3eb847b1386)) (q (w 0x139c0c946af8c92 0x50c0a0827a8def 0x1e5632a8be08283 0x297a51bc659144d) (w 0x3ab450b4df789ea 0x1afc3844a178666 0x3ab62978e648e13 0x116a757c01706b1))) (q (q (w 0x1912384c2930e12 0x350c46446458946 0x21da765c8d31d77 0x15ac43b4ecd977e) (w 0x1140928e7c9dbb 0xc1447b4e7d9d3a 0x21bc439887d10ee 0xdf247bc87910da)) (q (w 0x1b8c39b80530976 0x53a0e9c3b303a6 0x14b419788ff079e 0xece585886886fb) (w 0xf3e3778caf08cd 0x1cde46284b5119d 0x29462e08a5100c1 0x21dc4368e6b10e1))))) (q (q (q (q (w 0x39ae32986209617 0x3bae44a8eeb10d5 0x21cc42e8e03116d 0x277c4344eed9152) (w 0x194c73a8a5a9de3 0x128c4218d349ceb 0x194c312484394b6 0x3bce7358535050a)) (q (w 0x149c32982d900f9 0x30ec45c42d99cd6 0x22aa77bc89510de 0x3be6449886d1876) (w 0x23e2705ce0b112d 0x27dc4ab821d1b56 0x3bc078828d15e6 0x119c31c82a90dd6))) (q (q (w 0x20f440988cf10ea 0xc1474580dd0fee 0x382c2998ef91dee 0xf3c3ec86510e0e) (w 0x14d429382d9170a 0x1a5a31cce251cd6 0x226234bc93309ce 0x281434b83f5162a)) (q (w 0xfd406e46978ef6 0xc7c2738aa110e6 0xb6431c8e750d2e 0x30ea06ece6b0a6a) (w 0x21a443f888707ea 0x39ac16c853501ba 0x3ae206ec6391cea 0x1ac2c0856108ee)))) (q (q (q (w 0xa342728b59039a 0x1bac3f287190e8a 0x233c23383f50552 0x14d432980dd1136) (w 0x39d4735852705b2 0x270446240dd8c72 0x37444b888510e2 0x39d473585270a6a)) (q (w 0xfd46d740dd8c72 0x229c45488ab1df6 0x14cc293853501ba 0x18f206ec2d91cd6) (w 0x1be42b28a0515ae 0x5fc0c682650b7a 0x16f643688811156 0x5fc0d9833d0d95))) (q (q (w 0x1dbc273818d1542 0x1bf449989cd0df2 0x16a425388768c73 0x39ac29a86390ca2) (w 0x281a34bc6fb0fb2 0x1a5c43483b31612 0x14d429385330b7a 0x28143b786531cd6)) (q (w 0x39dc22146978df2 0x262c3ec83eb15ea 0x129c43b85a91716 0x14d413389290136) (w 0xc2206ec0dd1cd6 0x388c73a84770ee2 0xb6444384e70ca6 0x39ac29a886902fe)))))) (q (q (q (q (q (w 0x1dc4778887e8ee3 0x149c29985bd01ba 0x139c3298e6b0a6a 0x1a9c7d040dd8d2e) (w 0x99c3128669050a 0x277c44d45bd884a 0x149c06e88751c4a 0x233a06ece6b0a6a)) (q (w 0x21cc42e8887085a 0x10b630283f51152 0x2314334c6391251 0x1a5e453888510e2) (w 0x14d416c842d170e 0x10b673585330a4e 0x107420f84ab1955 0x12c44aa8b3d01a2))) (q (q (w 0x39ac329862501ba 0x233c213849c8ee3 0xfd406e8873110e 0x149c21687710d2e) (w 0xb6473585330a6a 0x269c462442787d6 0x233a216c3eb10e2 0x10b41fa8873134e)) (q (w 0xb6473585270a6a 0x2db4186442d87d6 0x39d4494ca5b093b 0x39ac2998be10ed6) (w 0x109e213842d0ca6 0x10b642c83ef10b9 0x269e43983ef10dd 0x270645483ef1149)))) (q (q (q (w 0x296e46783ef1171 0x2f6c2b68be50ee5 0x1bac45d892d0fca 0x2fe471784a70de2) (w 0x22dc1fd8e25112a 0x18143f88831101a 0x194c5f0852714b6 0x14d416c8427134e)) (q (w 0x269450847e59cd6 0x18140bf87e512ba 0x14cc4e08535134e 0x194c5f0842d1cd6) (w 0xc223f2c2d9084e 0x220c4d389a58c72 0x296c29989c10a6a 0x39ac29382d9084e))) (q (q (w 0x19a44434ad78fca 0x296c3f28ad707de 0x14d421389a71382 0xb6473585330a4e) (w 0x221c33488ce884f 0xd9c17a47e590e6 0x4dc2538e3d0632 0x38941328e8b0552)) (q (w 0x181c34e87010e16 0x19a43f488210972 0xc1429384270a66 0xbd6735853509ce) (w 0x21a47128c3b1d15 0x109c29a830505ea 0x1f9406e8e6b0a4e 0x39ac29a852705b2))))) (q (q (q (q (w 0x13ac07885bc85eb 0x1bac360828f121e 0xf3c23382a90e0e 0x38940bf84bb1d16) (w 0x204c4448875060a 0x109c32982f50fee 0x149c16c87e501ba 0x382a17ace6b0a6a)) (q (w 0x1f9417a8e25096a 0x39ac293853501ba 0x2b6a17ac42705b2 0x1dd471189b708ee) (w 0x5fc61d86cb10aa 0xbd45f083051c02 0x33c21e7c4270ca6 0x139c1e78851011e))) (q (q (w 0x194c17a8be1060a 0xf3e73584270a6a 0x129e43a8e0110bd 0xf3c4398e0110b9) (w 0x39ac2938535094e 0xbd45f0842705b2 0x389477c42f58ca6 0xbd429384270a6a)) (q (w 0x3be217ace6b0a66 0x149c29984270a6a 0x334444d43cf9cd6 0x370c06a45bd90ea) (w 0x129c45540d596b2 0x19a66748850894f 0x149c16c873701b9 0xffc3b849c19cd6)))) (q (q (q (w 0x22e44e087719de6 0x270617a8e6b0a4e 0x229443789a51105 0xbd473585330a6a) (w 0x12d43f249a59382 0x37429382d90d2e 0x39ac29a85330ee2 0x269473a8ef9134a)) (q (w 0x39ac29985350a4e 0x30ec42840dd884e 0x1dfc61d8d868d2f 0x128c035862516b2) (w 0xc7c32980dd04c6 0x149c21383cf1c16 0x1b223b8ce6b0a6a 0x6cc3ea8957046e))) (q (q (w 0xaa44e6860700fe 0x640bf86f10d9a 0x204c43a885f1f0a 0x14d470587710fee) (w 0x98c2138e6b0a4e 0xf3c32980dd17c2 0x21cc61d88ce8d93 0x39ac29385350d92)) (q (w 0x14d477b842705b2 0xbd42138e6b0a4e 0x1f5438b83468d93 0x166436887270b02) (w 0x1dfc5968bfd113a 0x1fb44048829096a 0x21547318019063e 0x226c44b84e717c2))))))) (w 0xf3c364886b1132 0x39ac29385350ca6 0x389406e842705b2 0x5b3))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18790686725),(1,1044962122310475815),(2,1823994134176776196),(13,145138219417609),(14,145140366901257),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(23,136355080093915),(24,3252519),(29,15089778950057228369924),(30,15906611389),(31,462804790066117463936174295923460537368580),(32,208915598581789),(36,13691617436),(41,14942214005766452543494),(42,10920981438528873594905),(43,25636429871),(44,227054990278735),(48,13825851550),(53,1153060609002922204),(54,8634112164373743337544),(55,16107577515),(56,14315182367881767813124),(62,136904634491092),(63,3357699267572028088339),(69,1387177407123005465),(73,6247190151800804193506147891724292),(76,136903896236219),(85,10256777031044749778962),(86,10256777044239291965458),(93,9187406393047214530718),(94,128107803115717),(97,1297054836503805975),(99,153933574250518),(105,76171182108797300185612396),(106,70730646850510667658207314),(110,139104932995254),(111,25703186468),(113,860288694569083016),(114,828750302635163669),(124,1878129152416587874),(127,12618036868861838139465),(130,23575750731573682906464262),(143,1135039063197548668),(144,56494482003042874231486503995951857668),(148,8855437067760981745813),(149,72543740459100164370964637),(152,1896077572711293001),(153,170427993563167),(155,52178486636574304610812633008891363332),(158,15827729771202034745366),(159,1049465171914481850),(160,824256599485063327),(162,1153042464845824152),(163,8560329705974935371934),(165,122608030015637),(167,70126220951342273326072006),(174,1297054836638056472),(178,88521290514584),(179,8892402629447102455981),(181,72846562137745039782396073),(183,1044962122311000235),(184,72544183298066368863518886),(185,175929444081696),(186,7382466596),(189,64473561576999749137483089975401644036),(197,196819493969961),(200,1324087980348211239),(201,1324114368627277863),(202,1324114369164197927),(206,72846340749794557503545480),(207,8671014676765800259753),(210,8671010159419861631134),(213,1135039062928982040),(215,37782326311587244834603012),(217,162730472685576),(221,136904768741585),(222,1040453574143393999),(224,101716705083529),(225,116559507521573),(233,1927014624208911915170902313140230),(236,1053925883272618008),(241,129206442090654),(246,1342130966160039973),(248,1342132618984276011),(249,21477359661),(250,11216124833512066236456),(251,1891580564046135300),(255,70126036267705661620797576),(264,104465954169001),(266,6491148592604404979902785710686226),(267,1914091971288031279),(272,1603350193733214249),(275,1085495069048946846),(277,103372012978093051028947014),(279,72544183298066368863781062),(281,229255087349827),(285,162730741145638),(288,11216124826914795126824),(289,41875428520562003059502789644180430921),(290,19865600017),(292,1139539913106489517),(293,131953275027628),(294,963886880972759098),(298,13135613073079688339529),(299,3137657),(311,93096586350329960673747004),(325,544958097450631176),(328,1414199006430838810),(330,136905372688596),(331,208915598516284),(332,616564265785075222772851482792),(341,65304815943805186527084440429212516356),(342,14499483149046451929092),(344,169328750469161),(347,117112149033019),(351,175930249977901),(358,16912982202),(359,14228742341),(360,8671010170415783207082),(363,12819316918),(364,139104932995286),(373,8539174248719170976786720021938180),(374,3320792278522405650501),(377,3136257261247286870022),(378,139104932995157),(380,1715940183612497940),(382,973041726472136837596660678660),(388,11437936188887757807700),(391,127007418802334),(393,1040444776170946718),(400,1612349146651091011),(402,12027664488512367419458),(403,12027736546106405347394),(404,12027736550504854511682),(405,1080992567657357396),(411,29059588221),(412,136904701305001),(415,89463499352823209046384676),(421,8191345271159337296032),(422,544982289659494429),(423,76171182126821597252534330),(425,9298239969427482042450),(426,62129655603274),(429,1044951675273003144),(436,13209003790334295916614),(439,1017911383326810151),(446,75264450855133672457781449),(447,12765570287405265166362),(455,126034501605920164077453380),(459,8781708649257623994538),(462,1153060607593390240),(464,8744747599968431603867),(466,1477241706377764937),(467,172631714652186),(471,21475319856),(473,1387208752063021110),(474,13208364209366475989071),(475,140754468692181),(477,128452427041132916654030918),(478,8597200656330323738793),(480,1139547611030266008),(488,64079931448109469667090490),(492,1513254010252525640),(493,7584178250),(494,75264192600716638376313001),(500,1080978823360118984),(517,229254751756324),(525,986405430476963988),(531,139104932995155),(534,981901277200539672),(535,1540278906819698713),(538,15532581896262674595862),(540,122609707712663),(549,117112149319766),(550,16107503675),(559,1058466323251134616),(560,279802861771572696153937985540),(561,140754200109225),(562,72542928631195542101860434),(563,1387235141550932070),(564,1085495618200895648),(565,68723167985686),(570,1080995317913600191),(579,1477298332434505745),(581,1387237339365720123),(584,2621457),(586,8560329705973794463902),(587,1153058409979125913),(589,1720513610751377495),(590,109964384772282),(591,1387225244737634363),(595,69520614082158968494006354),(596,140754468823228),(601,3448953),(603,409875398806200345),(614,103366643785882),(615,1157547714076623044),(617,9482630857768951791752),(618,127007486206135),(631,129205234262170),(632,229255355752515),(636,1878069770264944722),(643,23892639749),(648,68726725246996),(652,1135039055815106667),(653,138549740404773),(669,11438098344863561875497),(672,129758010237141),(678,121510330073178),(682,145655974592827369775372087065332959723524),(684,6789226074625289781384),(687,5192893617573557370561997401620650),(699,1711436585461522509),(700,16913113277),(705,9445818464107142906061),(706,72543445338214381611319408),(708,140754468823227),(711,138554573168874),(712,71939757254703061325463722),(714,8389361684),(715,138554573168797),(717,13355951675504417628234),(721,1400645875143065636),(725,3252551),(726,13208350698567593484326),(733,1085498917742534847),(734,69520097573297416567431241),(735,1135009371954053233),(736,132507192058014),(739,15503868087),(740,13893099702),(753,65893172468455990383820887),(755,846779546229661850),(757,9335137999114995482813),(759,1135043461243666541),(761,231452902391833),(762,138554169589859),(763,109417084915129651676692554),(768,9297915686064854237282),(771,28991832146),(773,1153060607123562683),(775,9445872508402115772602),(794,66527702081604),(796,1400676113860452393),(802,1139543212715319484),(806,911225422852347127722418962480),(807,8389492830),(814,1751936540138848260),(815,25703719020),(816,1769950938648330244),(817,8389599345),(818,1787965337157812228),(819,15089787958356128956422),(820,102764893457846124367388712),(821,544986138151632964),(822,88521290481813),(823,235235811468354868127023104006),(824,1441220607550922800),(825,28253323305),(826,15386336511610721452036),(827,441404446367957062),(828,3547457),(829,1657386792527724585),(832,3252489),(833,3318025),(834,14315015698961427202052),(835,14499483139698522718212),(836,14610163604140780027908),(837,14794640053176776130566),(838,14942204997467551956996),(839,60478978449433),(840,14351918195407746891782),(841,427445830382119131187872100886599562297350),(842,14610172612439680614406),(843,6198790612540121899032),(844,28253634642),(845,25636249679),(846,28723396690),(847,27985272914),(848,3121467),(850,3252503),(853,14698602646),(854,3449113),(855,8855419008826210951228),(856,3514649),(857,3547417),(858,118486831746674119514849304),(859,3219739),(861,94911671576630870917103653),(862,3514711),(863,3514715),(864,53880633655332),(867,3186983),(869,195719982514212),(870,3547445),(874,3449129),(875,208915598811195),(876,13208364209366475923529),(877,3547433),(878,3219755),(880,116554340130821),(886,2531625),(887,3449141),(890,991237),(891,1324112719359836199),(893,3449143),(896,3547447),(897,118478825963331667227705350),(898,3416379),(900,27808651527893741491011610),(901,3547451),(902,441403346722111556),(908,3383643),(909,3416411),(910,70125113921492577663877273),(911,767560607089197332190422155268),(912,3187015),(914,1040449725718405270),(917,68726725263420),(918,3481929),(919,107603253283638882507440213),(921,139101912670395),(922,3219787),(923,1035947775424774239),(924,27985199186),(925,3219805),(930,27716763730),(931,3449173),(933,441403347124789316),(935,3468379737511575207961),(937,3449175),(939,1071985919098699949),(940,136904701452472),(941,11364014096904631050294),(942,16712081577),(943,8781690621113876734121),(944,70729539982847188329472058),(947,68727060521001),(948,2924654),(949,118211795779736),(951,3416421),(953,21072666650),(956,140754200436905),(958,2941038),(962,3383659),(963,3416427),(965,76167935004414233964675127),(966,563009333156814868),(967,1135035764393869433),(970,139104932520089),(971,945820043848148875719020249094),(973,1121525515335098537),(976,3481969),(977,481936843014291526),(978,1071983718733234334),(979,131407344656581),(980,131957099831405),(981,195720318378052),(982,68726724984868),(983,1117002666804420677),(984,131957436235935),(987,3449209),(988,544982289659535380),(992,1085498367852109980),(993,127558852665513),(995,8120664084),(996,1076484567702298788),(999,1715922041267961876),(1001,175928102060061),(1008,122060489269402),(1039,1441218408460599341),(1041,117655865040903),(1043,188030850342919),(1045,500952138589626941808174621418806397075462),(1047,1387177410411397145),(1049,544986138151632973),(1051,51509349594487843047090872048666329092),(1053,981897980142665818),(1055,391859900852396057),(1057,1153060609002741970),(1059,68726859464764),(1061,1053952271551668296),(1063,1878060424416108612),(1142,70125113957521374682841241),(1143,968389381894627481),(1144,1044962122311188649),(1145,8120975442),(1146,68726389317673),(1147,5111761502069282112111686428803112),(1148,14462598659850004201478),(1149,193138595101778536932424335364),(1150,93997782896168256680361988),(1151,1040453574143393993),(1152,25502392428),(1153,25502392433),(1154,139104127639708),(1155,3375225),(1156,2547833),(1157,8855392020767444017236),(1158,195724143591522),(1159,3383607),(1160,66526292402201),(1161,25692219484141622464217094),(1162,188186834870841032338734891012),(1163,6896247071901274332291685681250308),(1164,579387977797812130688010534940),(1165,4612194985665668546608),(1166,1139541013624758459),(1167,139103053766828),(1168,441402796966182932),(1169,129208120131762),(1170,562997787881824281),(1171,27984732180),(1172,77380587593322185822347450),(1173,170430141227033),(1174,3481957),(1175,486442641933377609),(1176,20670750756),(1177,3481959),(1178,197368176107545),(1179,230901468848154),(1180,66526158225433),(1181,3088741),(1182,126041954748135061550940215),(1183,140754468577483),(1184,9298240005718681542869),(1185,435580206586405830051904580896596254916614),(1186,131404995747998),(1187,563010433741979690),(1188,68726859587658),(1189,21475328017),(1190,1657439569421631529),(1191,1630365194897940522),(1192,130857655943355),(1193,210560503701529),(1194,122060220833942),(1195,1769969080590188548),(1196,1607825203843858440),(1197,195720318345252),(1198,1603335349118509092),(1199,1117009269243183173),(1200,31133455732197361558257684),(1201,169333179768868),(1202,3285291),(1203,6490633543659907785081425519353874),(1204,9298239945236816871506),(1205,9298239979326039523420),(1206,495455339551440964),(1207,2523141),(1208,16712081640),(1209,16712081639),(1210,16106610729),(1211,8523413693780588830886),(1212,2531449),(1213,968391031162069145),(1214,1531273906789842964),(1215,27716886635),(1216,3121262),(1217,1135039062929490006),(1218,991342),(1219,12766142246207812681802),(1220,1153039716066787487),(1221,60479716966482),(1222,3383390),(1223,3088478),(1224,991326),(1225,3416405),(1226,1724935288239349833),(1227,199019188805706),(1228,13208364209366475857993),(1229,66528037658692),(1230,66527030706212),(1231,3383679),(1232,3137913),(1233,8121098343),(1235,981901278274281512),(1236,382851052867125268),(1237,1603328201487360020),(1238,2924885),(1239,1607831801718931476),(1240,118211593429015),(1241,1040432681274646678),(1242,16980582584),(1243,3514709),(1244,3129567),(1245,8120664105),(1246,1720545496387960887),(1247,4058747620859629420617),(1249,3416445),(1250,3121529),(1251,186923084324869),(1252,68727597662268),(1253,20737441874),(1254,3481897),(1255,208915598639163),(1256,1531271707766587417),(1257,140754199961769),(1258,8053252101),(1259,208915598811228),(1260,186922815889413),(1261,227056735150159),(1262,8389492777),(1263,6308716585),(1264,1139543211775852745),(1265,3129423),(1266,25300533280),(1267,1400688204662751236),(1268,990909030104408265),(1269,1040453574143320214),(1270,50033617985574),(1271,140754200436937),(1272,25636511847),(1273,544986138285875268),(1274,127558852591799),(1275,3383639),(1276,4464440851152175808532),(1277,139104396091548),(1278,3984960641266122113097),(1279,6107619398),(1280,175929444237353),(1281,8121073758),(1282,3416373),(1283,195720318345257),(1284,3959685140),(1285,8120655892),(1286,140754200436967),(1287,27917778976),(1288,169330495225881),(1289,113262516822174),(1290,8781695141208057897161),(1291,77380144830932569902604464),(1292,1607807609510068232),(1293,8781695141208057634985),(1294,196820165517350),(1295,196819494158374),(1296,196819964190790),(1297,196820165517382),(1298,76170370339480165137399959),(1299,1153058409979240617),(1300,1765429197884588056),(1301,37782141844137711646064644),(1302,13135613054937746448420),(1303,68725651243044),(1304,9298276034515498369092),(1305,210013633888335),(1306,66527366266918),(1307,136905372393641),(1308,1071985919501590726),(1309,1135039062929473620),(1310,14130669882906021371977),(1311,68727060791337),(1312,128651249950725),(1313,1040432681274720406),(1314,14094708715207343521847),(1315,118211393167510),(1316,544982289659494420),(1317,116556353429509),(1318,7932928714643804070041),(1319,1121528814205739183),(1320,633898146455076178234317283486),(1321,71939646596776409353797790),(1322,140753529069728),(1323,126035128862774859541823492),(1324,70126220762173494508462216),(1325,1035947775290556499),(1326,1720513612227772519),(1327,8560329705974331408550),(1328,470968576149796767899684002923542193684484),(1329,1711496513744511068),(1330,196271215050844),(1331,4612194975768520499268),(1332,169330495422489),(1333,25502392412),(1334,544986138151632916),(1335,169327206801427),(1336,119861129420883),(1337,8389599340),(1338,195719647174733),(1339,1603340847549161545),(1340,1531274456680013849),(1341,8523251546600273944726),(1342,20670013476),(1343,21475319840),(1344,169328750338073),(1345,1135035761172521014),(1346,27918164071),(1347,112162871017627),(1348,1058443780376805540),(1349,11364158203293996851260),(1350,170430141227039),(1351,12617964804669589348377),(1352,21475205157),(1353,8670987630975558926500),(1354,1603410121479520324),(1355,13135216819544397938756),(1356,9187415407943923081369),(1357,7382425638),(1358,208915598762044),(1359,195720251088973),(1360,13208332681418425950249),(1361,139102986403949),(1362,139104396083420),(1363,307037240588836579333829165060),(1364,9187519004478375608489),(1365,1603340847549096009),(1366,9187537021625664159913),(1367,9187564047075276095664),(1368,196819762864198),(1369,1080981572541087827),(1370,59380205240356),(1371,3984938119419493163033),(1372,66527702040612),(1373,9150666053124642177132),(1374,23891632173),(1375,140754468692156),(1376,70730278001253668527210645),(1377,130857387475127),(1378,66527030861909),(1379,1531274456680013844),(1380,544989436686442532),(1381,9187302805307043135638),(1382,210014305083486),(1383,1153058409308160169),(1384,2292105426830165765949484571869188),(1385,1117021365884354671),(1386,1531274456680013892),(1388,15533275520426828382293),(1390,1657386792662171689),(1391,11474284689247691005977),(1392,3088727),(1393,2941022),(1394,9187518998432739565704),(1395,129205368479898),(1396,1333127614860410888),(1397,1826937),(1398,169328817545236),(1399,544986138151632921),(1400,136904768413849),(1401,441399497625927721),(1402,3449191),(1403,3137895),(1404,210560168017942),(1405,495452589362962473),(1406,23958667346),(1407,441399498230013988),(1408,9335174026809079144473),(1409,28186624094),(1410,1135039059707355190),(1411,1878118156695519268),(1413,108207494895616089901555752),(1414,562960949611380740),(1415,68725785722940),(1416,8389378140),(1417,68727597834332),(1418,1387228543272566843),(1419,27984887844),(1420,3449189),(1421,3137905),(1422,1724940787072729168),(1423,25568968740),(1424,25568968745),(1425,1711436585461579836),(1426,4612194975768520573001),(1427,1040453574143418569),(1428,195726291542114),(1429,25703145494),(1431,136902687924377),(1432,8120918103),(1433,138554573144173),(1434,508954592152248393),(1435,4169428083102863474761),(1436,195720653922345),(1437,1612349146651091017),(1438,122060220833990),(1439,1477227412391010374),(1440,25300787287),(1441,3129583),(1442,140754468831419),(1443,15503868091),(1444,127008023158971),(1445,1071984270166999209),(1446,62129319952454),(1447,62129319952466),(1448,3023169),(1449,4612149934270057594884),(1450,1531274456545697812),(1451,1891641601640120379),(1452,15705358435),(1453,1657393389933281360),(1454,4611933728502594977796),(1455,68726724943894),(1456,131957100691577),(1457,68725651202070),(1458,124258908332215),(1459,139104932954299),(1460,1657386792662171695),(1461,120960709206164),(1462,13758865594),(1463,16980353196),(1464,139103053717676),(1465,72846488539936973401940144),(1466,8043627195683929669788),(1467,25636298783),(1468,1153060607526346938),(1469,7933054815983461671048),(1470,127006345191574),(1471,8523251547150365376681),(1472,391859900852396051),(1473,8892402629447102603466),(1474,119861130461267),(1476,129205368488123),(1477,210013902397534),(1478,9445273437279678038033),(1479,999916229023572128),(1480,68727597793340),(1481,33618507613225018087701479953745158160681485336582),(1482,1035946126091026582),(1483,1035944470111969364),(1484,8560226109437798326425),(1485,69521167687175055426896024),(1486,1053958868621434964),(1487,20670750780),(1488,208915598811243),(1489,1139547609352544425),(1490,544997684701659216),(1491,1071986469458690235),(1492,188022595969094),(1493,169331032285213),(1494,1071985919434211494),(1495,170431751839791),(1496,132507057873052),(1497,28253323300),(1498,508967238280994857),(1499,8560329699926614810820),(1500,1396247838094917654),(1501,8671010170416655884454),(1502,122607761555607),(1503,486447589735702601),(1504,128656686538949),(1505,130857655845051),(1506,20670013481),(1507,1878127502812692562),(1508,27985240146),(1509,126458065084500),(1510,1531274456545771597),(1511,29058621481),(1512,53881573171241),(1513,25703497810),(1514,6577438802),(1515,176486046408759),(1516,51509836397080758250284443574531653638),(1518,1612345298024849487),(1519,562969745704402948),(1520,140754199961753),(1521,140754200355017),(1522,1845887460767726323996291728719876),(1523,8120655913),(1524,6308683798),(1525,62128715685929),(1526,1657386792661942313),(1527,1845904795555053787171227095318532),(1528,1053944574970290234),(1529,20669898793),(1530,7932955736791659724953),(1531,1261054626585821192),(1532,1387225244738191419),(1533,20670013460),(1535,121510666264775),(1536,229255355785283),(1537,999917328870596761),(1538,999917329071923353),(1539,569483248557709473859642834972),(1540,2515296122368746694291070814126084),(1541,1787979085415235588),(1542,118211794952215),(1543,1751946989861388292),(1544,20871340073),(1545,7382458394),(1546,25636511851),(1547,1531273906789957709),(1548,66499000698574775524999317),(1549,8523251547150365376687),(1550,128657827389637),(1551,1153060608599883932),(1552,195720318058537),(1553,10920801280799883444249),(1554,20670226461),(1555,169330495414301),(1556,9298014799895098245269),(1557,12617982821817884336153),(1558,1135017065582338117),(1559,231454378991683),(1560,128657222557782),(1561,1603340846676647972),(1562,1139539913106489500),(1563,27717689442),(1564,175929444130848),(1565,56630352240681),(1566,102767992727026588422127636),(1567,66527702081572),(1568,1333126515751460900),(1569,1053963273782337688),(1570,136355146301539),(1571,8043744286523381202967),(1572,1391659019605188628),(1573,15168323771),(1574,72846304045475188969119897),(1575,228712848703543),(1576,1769961388370870276),(1577,107603696140611235883851812),(1578,8892402627248079429833),(1579,1477227411921223688),(1580,75263565298804501731590297),(1581,1657393389933035568),(1582,139104395952316),(1583,138554371448988),(1584,1153058409308299448),(1585,24092885074),(1586,186923151433747),(1587,1135035763588440154),(1588,76170850031399920573841494),(1589,10994759421918443831339),(1590,60479247147030),(1591,1071985919501590694),(1592,129758144315579),(1593,120960709206037),(1594,1053959967998795862),(1595,1540282755445858323),(1596,230284051237417362433687814148),(1597,2580789),(1598,12765570287955625025562),(1599,8818390446779663794346),(1600,14499546182396724600850),(1601,1270064574820999191),(1602,1080990368634101844),(1603,25502392365),(1604,1711540490115440685),(1605,20670750761),(1606,136902688039081),(1607,8120508436),(1608,210560436592665),(1609,117661368910023),(1610,120410818715801),(1611,10403119253),(1612,1085494518957334697),(1613,19864559623),(1614,8781690634857772146863),(1615,69952874838596465986824766535921434630),(1616,60477099401241),(1617,15772303547),(1618,15772303543),(1619,128656552321223),(1620,8191345281056015818904),(1622,1414162721406099475),(1623,28253675602),(1624,175929444229161),(1625,1540282755446382662),(1626,209471395217463),(1627,1878069770264993877),(1628,126458804109511),(1629,175929444237359),(1630,990909025942970454),(1631,120960709206212),(1632,990909030104334357),(1633,8117526774614708150424),(1634,13624737989),(1635,990909030104391880),(1636,8818588616709818097800),(1637,1603343595455750185),(1638,140752253616209),(1639,1153060605445644453),(1641,1153060607526363296),(1642,229255355883602),(1643,188022327492615),(1644,140754468643004),(1645,1603343596932210761),(1646,139102651064468),(1647,25636511791),(1648,202317723713553),(1649,62129588387908),(1650,8633832893362184159272),(1651,1747441190875791432),(1653,14698586260),(1654,9445732879216581787800),(1655,8634040089182888378454),(1656,441399498229973012),(1657,1153043564357468312),(1658,93702007797178550087516178),(1659,202318529044497),(1660,22885146716),(1661,1085496718383702182),(1662,210013633863759),(1663,1153060607727673552),(1664,990910129817362633),(1665,169328817414163),(1666,100065961246871),(1667,25703719025),(1668,8389533806),(1669,8389533799),(1670,59380205240388),(1671,72846340961481334256246935),(1672,62129588289577),(1673,8855265911731607879816),(1674,62129588174889),(1675,1896141898235486310),(1676,1720507014756221022),(1677,7584178217),(1678,14965727254),(1679,954855488368574523),(1680,8744603470484557111450),(1681,53881573138454),(1682,12684951717),(1683,56221249281070863365488644),(1684,1333105624627855385),(1685,382851052867125273),(1686,391859901389307929),(1687,9335124487216131694765),(1688,9445872493556225515707),(1689,255041944849009795357267329028),(1690,139102516822164),(1691,197366028484630),(1692,990912328840634522),(1693,25569280082),(1694,210470662272342588258800156676),(1695,210470662272311063061408563204),(1696,1153060609002922197),(1697,25636331607),(1698,27716706391),(1699,50033617985561),(1700,20737384535),(1701,4026925092),(1702,62126433837092),(1703,7583793193),(1704,227056064094293),(1705,20670554153),(1706,8633913988393322004538),(1707,13135613063733839470612),(1708,486426147178225700),(1709,1333127614860410916),(1710,140754199847065),(1711,187481162661943),(1712,1751954682080706564),(1713,62129319632937),(1714,66527702040617),(1715,8892389116449197318345),(1716,1387159818225623076),(1717,508963388849315913),(1718,1958009),(1719,1062978720179380399),(1720,210027525103663),(1721,2523181),(1722,208915598770235),(1723,13578199816264370020399),(1724,1531271707766530077),(1725,1531399801005580317),(1726,1531271707766693965),(1727,21475229725),(1728,210014304919631),(1729,1531274456948449300),(1730,8121049170),(1731,9187532492732100952104),(1732,33249260510084283572592713),(1733,8855473085561676562544),(1734,1139531116543770772),(1735,544983389171138582),(1736,170427993546777),(1737,7018411948854286449054533474811925),(1738,229256563843149),(1739,210027525103647),(1740,14352066847730554765318),(1741,208922041360444),(1742,9187564044323074261144),(1743,136904835915835),(1744,68725651243028),(1745,68727597604889),(1746,115455736574465212638429190),(1747,136904701313193),(1748,20804984887),(1749,1540278906820091977),(1750,21475860528),(1752,68725584355413),(1753,210564865777705),(1754,131404458803358),(1755,1787985130246438951),(1756,20805238791),(1757,8670811988391068295322),(1758,6107619350),(1759,1720437186975457367),(1760,1711436583985127484),(1762,77380587503252942792122541),(1763,101561870416186148748034056),(1764,229254751756307),(1765,175925887361063),(1766,563012083211141161),(1767,227054990286903),(1768,131954214576300),(1769,25635856415),(1770,8818588629355476860983),(1771,139104932954332),(1772,1396218151280525334),(1773,188022595969046),(1774,195717969240100),(1775,8892402629997261094961),(1776,25636331551),(1777,208915598630941),(1778,25503178877),(1779,25569501225),(1780,8389361705),(1781,1540287703517159497),(1782,20669898772),(1783,16980582632),(1784,382851053202513940),(1785,8892402627248079167657),(1786,1135026961187070039),(1787,1044962121505898662),(1788,1720437187243892823),(1789,6936818044912614621354),(1790,117658147291287),(1791,208915598770221),(1792,382851053202513945),(1793,46734143463449),(1794,1135039055815041094),(1795,210014103592991),(1796,463921344858964041),(1798,210014103625815),(1799,15906439365),(1800,4612194975768654815305),(1801,12684820629),(1802,169332106354748),(1803,1085496718316200105),(1804,23891640325),(1805,1765621063938744326),(1806,1603350193397932105),(1807,999917328870596767),(1808,1153054010657964233),(1810,16980517051),(1811,1053959968133062742),(1812,1040456323392266441),(1813,131405465313438),(1814,13135162736758263480423),(1816,563009333223718953),(1817,8389492756),(1818,1117024657037189227),(1819,51681073487897),(1820,53882177380434),(1821,6577414231),(1823,1044962119089774756),(1824,1711436585126027349),(1825,195721459228708),(1826,68726724976660),(1827,8389509212),(1828,1135039055815106663),(1829,11807055738833701036141),(1830,21475729453),(1831,20670554148),(1832,495231026451139551355619393590),(1833,126457461932231),(1834,574474002033287802400930152614),(1835,8855509136350269907053),(1836,169881123905621),(1837,1135039062929375304),(1838,7584145490),(1839,195720318345284),(1840,1080966173539803194),(1841,102265856147493),(1842,136904768299161),(1843,4058770141606545268804),(1844,4058770141606545367113),(1845,139104932995304),(1846,58830784749609),(1847,229256563884091),(1848,636376442614119467603720888405),(1849,1004412131129745566),(1852,97318457401512),(1853,68726725263452),(1854,9445813951709476094109),(1855,11437945212580626890836),(1856,8781708643209840279722),(1857,77380144848943669944123561),(1858,767553957406875633022677417988),(1859,1477242805352472646),(1860,999917329072120009),(1862,9187550532427431878822),(1863,119860459299015),(1864,210563859537958),(1865,14832804012),(1866,8523224525002509721750),(1867,56629412683817),(1868,9335124487216131555484),(1869,16712081609),(1870,9445813951709476094112),(1871,7932955736241568293017),(1872,1085494517682479270),(1873,23958790251),(1874,4612068838140683534340),(1875,1062978719843999914),(1876,1080990368768319574),(1877,1062978718837366954),(1878,136904701190297),(1879,936859236700815369),(1880,103914654646424),(1881,131407411994782),(1882,131405465510046),(1883,16040845503),(1885,1720507013413077083),(1886,9298240005714318688366),(1887,633897843891530345502507335840),(1888,113262516986039),(1889,8523364145387923792055),(1890,21475860512),(1891,68726724976666),(1892,62129789820969),(1893,1720507013682348144),(1894,70728359039903366369583144),(1895,195720653889581),(1896,132507192090782),(1897,8117526774614707871804),(1898,4612127416271920742404),(1899,9298194960917522522197),(1900,13135216779954597150788),(1901,842270998262964375),(1902,1053934680170930216),(1903,6863008542918494183482),(1904,229263879749714),(1905,544982289659494425),(1906,124259512524978),(1907,1711499815500619836),(1908,1139540462862434491),(1909,64080447974966725251121177),(1910,8043735289220805361754),(1911,53881573138470),(1914,8338856165656575115422),(1915,8486457139293252649042),(1916,8486403096097724186696),(1918,1261054627055607816),(1919,9298194941130742661188),(1920,968387181864665239),(1922,9298239945237085274180),(1923,37782068075175815317340164),(1924,102265185853589),(1925,1080966173539754042),(1926,13893099706),(1927,1062978719843868847),(1929,633898146676459625114821296296),(1930,990912328840241306),(1932,9150666053125849776186),(1933,127008291594427),(1934,8389533737),(1935,1135035764393869423),(1936,8191345281055680168133),(1938,18791727109),(1939,1080990364607684632),(1941,11585672273259821236250),(1942,1135039059976323196),(1943,1117024661466841208),(1944,63472726080060526395751056403349946372),(1945,136905372278937),(1946,14131286924438918897776),(1948,11364329340082387066916),(1949,7896044216645155479575),(1950,1720503715952754772),(1951,1080980471285088340),(1952,1135024768069632083),(1956,11438116350465978597500),(1957,8634031081983633637460),(1960,1135039062929227830),(1961,131957100691567),(1966,1720513611825987708),(1967,9445813951709073105047),(1968,1071986469458526366),(1969,8117553797862679724218),(1971,7382777938),(1974,7785453845094555959446),(1975,210028196233247),(1976,990909030104015001),(1977,75264487744103924450525337),(1978,1080992565912993898),(1979,131953878958192),(1980,1441203012076175389),(1981,7010587004609114611861),(1982,7785453843445288517782),(1983,927842140230459543),(1984,68726859464763),(1985,68725785722939),(1988,7785453843444349042846),(1989,113811936993429),(1990,138551150026908),(1991,9298240003516235317372),(1992,230914355183722),(1994,14698586308),(1995,63476924620555548453404133004689932294),(1997,9298122893429356421191),(1998,210022828949734),(1999,1261060124546637832),(2001,172631714652202),(2002,9445854494003337691304),(2004,3137899),(2005,1053968769125048378),(2007,9445818455309975986377),(2008,27649343524),(2009,10805797016),(2010,1603350193397997645),(2012,9445854494003337691289),(2015,25301065757),(2018,196819494387719),(2019,28253315113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2232427 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d477b89290ed5 0x109c73585330a4e 0x37416c8be105ea 0xf0406ece250ca6) (w 0x13cc1998c9c85b3 0xcce1b2855485eb 0x13721e0c19b12ed 0x2dbc31f81231d7e)) (q (w 0x18821e7c0dd0caa 0x2dc22244278a5e 0x78c74045558662 0xaf40478da08ca7) (w 0x18846ce86248d93 0x22e42de88aa8da3 0x111413886248b7b 0xefc02e8cf284e3))) (q (q (w 0xf8429f4717866a 0x4943bfc4e10ee3 0x4940b2877e824b 0x3c1c44c41258c42) (w 0x11ec3fa88111072 0x4943b884d88eff 0x39f40b241258c42 0xf9425747719d3a)) (q (w 0x5960b2846909c2 0x11a61f5869710a9 0x3e0234bce0110f9 0x3bac34b877f01aa) (w 0x16f477b8ef908d2 0x1f2477a865316b2 0x18240b28043030a 0x1dc403084030c1a)))) (q (q (q (w 0x1c5c22280b5024a 0xffc312827f0c42 0x4943b880dd07d6 0x9fc38b8445016a) (w 0x2fe478540d58c4a 0x29ac3e586ef094e 0x49679f8f2d0efe 0x496092844d10a9)) (q (w 0x59604787cf14d5 0x17341188a250889 0x15747558e5306ea 0x2344253c1e718e2) (w 0x16846e685650ad2 0x11ec76b88d310e6 0x18341f5860902ca 0x129c45d41658806))) (q (q (w 0x16846e685650ad2 0x59445e88b910de 0x100c1ff860d0c12 0x183430484a682cb) (w 0x1a5c45944a78806 0x4940b285cd9182 0x59620183eb07fe 0x15942b484a710c1)) (q (w 0xaf42d0823f1236 0x218c42f886710a2 0xffc1f5812502ca 0x312413041658806) (w 0x6ac0478e5b057a 0x26bc62944a79476 0x23c25388b3185a 0x5dc51d81790356))))) (q (q (q (q (w 0x59413f81991a26 0x182406a86590caa 0x941ff860d07d6 0x18343048aa881ab) (w 0x242c15e86ae82cb 0x16645be8ec31e5a 0x37bc4fa851f0876 0xffc201860912e2)) (q (w 0x129e06a8165034e 0x15a63b881431d39 0x10ec05a8eb51585 0x3c342b4861f04ee) (w 0x15a629381a70c1a 0x1dc452a83c319d9 0x10ec05a861f1586 0x69c3068b7d04e6))) (q (q (w 0x379c77343c38a4e 0x195447b8ebd057a 0x2eec56182710b32 0xf0c2b48ec10662) (w 0x69c0b284a70a4e 0x100c1f5860901aa 0x1742aa40d587fe 0x242c23d8e4682cb)) (q (w 0x16642e58ae71e5a 0x346c7ba42719dda 0xa9474088f71eee 0x534138852502da) (w 0x111405b8d0500b6 0x594201860d0c12 0x14bc1f583ff0a4e 0x23dc4ee811e84e3)))) (q (q (q (w 0xfac1ff84031666 0xf0e14286250caa 0x3bb4485847b147d 0x21b221dc40307fe) (w 0x10ec4028851007e 0x19e4122896f057e 0x1f443a386d50dde 0x11ec535896b0f96)) (q (w 0x3a040f38f2d1216 0x195413885170786 0x14bc77682850c4a 0x5941ff84030a4e) (w 0xaf40ba403f81aa 0x15e40958f8c82eb 0x228c65088908257 0x37ec0bac17510ce))) (q (q (w 0x71c0bc81690256 0x25c40b2879b0496 0x183401281ff1bde 0x66c3048e8d0b32) (w 0x35401f8627050a 0x4ac14e8174838f 0x172c0b78e3f02f2 0x3a342cc81c708ea)) (q (w 0x37bc31382850336 0x18240b2803f12e2 0x235a01fc0d50c1a 0x254c3a382bd187a) (w 0x237a095c08f0fb2 0x1dfc6d0416594ba 0x3d440958165057a 0x5d651d81ab011e)))))) (q (q (q (q (q (w 0x166474085c90b21 0x18247ce864903ce 0x4ae0ba812b0c1a 0x37bc51d81ab1ea2) (w 0xffc20183eb12e2 0x4aa0bac0d5007e 0xffc51d840307d6 0x2da095cf510356)) (q (w 0x195438b84451ebe 0xfc06a85350256 0x196429f41ab82ea 0x6ac1428625038f) (w 0xfe06a803f02ea 0xf0a06acf7d0509 0x1e9475b85c516fa 0x132c0308439086e))) (q (q (w 0x5d629f803f0992 0x1a5c775877f1f05 0x16f477b84691df2 0x3b04118865316b2) (w 0x149c32c86d11eda 0x100c1f5817501ba 0x18421c84b107fe 0x5d601f84c90996)) (q (w 0x78c0eb8b6f0c1d 0x18940df81771f12 0x65c565812b0caa 0x18240ba852f0a6a) (w 0x132c03084390c1a 0x4aa0bac03f0992 0x354092412b84fe 0x37bc0a386270256)))) (q (q (q (w 0x132c264817512e2 0x182401f84370872 0xfe1ff840307d6 0x333a06ac5cd10cd) (w 0xbe2092c1851a4a 0xa045bd412b811e 0x11ec0d7417587fe 0x22f4474888d032f)) (q (w 0x234c3fd8817108a 0x6ba0d5c3ff0806 0x20f440988891dae 0x25cc45c88df0fee) (w 0x3a020ebc3ff0806 0x2e240f385c918fe 0x5fc6a582a7023e 0x183411f8f1d1e5a))) (q (q (w 0x6ac01f802702ea 0xfc013817503ae 0x267c2d28f968357 0x1f1404488470df6) (w 0x21e46e08da10f96 0x21f423d8973057a 0x21bc410887310ea 0x10940d58869100a)) (q (w 0x5d405f83ff0806 0x35520d5c03f004e 0x18fc5b78dc517e2 0x11346a782a70952) (w 0x75e201865501ba 0x2d9c2c485651d99 0x21b4439844d10d6 0xffc20181d710de))))) (q (q (q (q (w 0x352a0ebc65501ba 0x9920ffc4a9054e 0x1c1c487828d06de 0xaa45e28bb30dd6) (w 0x2efc470424b82fe 0x227c5b385890aca 0x22f444681250496 0x75c43c88d3115e)) (q (w 0x5d40d580dd0caa 0x100c3068609004e 0x327a092c03f07fe 0x12e425d87cb0112) (w 0x2c3c4818b0d108e 0x39c44448ed7057a 0x20f44098a4d0caa 0x233c45c88db0fee))) (q (q (w 0x3ccc6ae8ead0506 0x100c3068425024a 0x49601f80bf07fe 0x6ae09283eb1cb9) (w 0x22320ebc6551ab9 0x9a125c0dd0f2a 0x18341408175149a 0x11ec6f44175807e)) (q (w 0x220c20188871122 0x2234799886907fe 0x6ac0ba803f0496 0x26c31c826884e3) (w 0xe8c7894269831a 0x13640b184af008e 0xefc02f83cd09c2 0x100c1348445066a)))) (q (q (q (w 0x3bba023c50b07fe 0x9a60c6850b16b2 0x17240238bc31df1 0xfac28582690992) (w 0x2c42658444808f 0x9a402383350ca6 0x2622023c3eb0a16 0x11c76885e902c2)) (q (w 0x21f2023c3eb04d2 0x1fa4402882116a6 0xfac4b88659008e 0x21e2023c175007e) (w 0x211445e88e9032e 0x11c46987fb102e 0x9c40d583ff0806 0x19547d24047824a))) (q (q (w 0x494285804701ba 0x139c76a88e8808f 0x1fec40b88450caa 0x6ac0238f331aba) (w 0x11e092803f07d6 0x37443c8e6d11c1 0x65e5978fb882c3 0x19540d5c3b70131)) (q (w 0x9a432a8b7884d3 0x49c10582ca84e3 0x26432a860e8417 0x2232165c0dd04e2) (w 0x124c16542f997d2 0x35d41e888968597 0x1f5c37d89c31e92 0x2e45be86490fb2))))))) (q (q (q (q (q (q (w 0x66c28f85990132 0xdbe03e852f09ea 0x9405b827f0395 0x14bc1b789770d56) (w 0x16c03e819b09ea 0x147c2e5822508ea 0x2ccc29787c30336 0x9603e84f50596)) (q (w 0x2c7a05bc33900f9 0x23c7194225857a 0x9614a802486df 0x28521d1c52f12e1) (w 0x369c03e437d86fa 0x2b02012c0250506 0xf0e6758f95091e 0x2cf21e6c0251d5a))) (q (q (w 0x32a221bc4b1062a 0x10e624784c31cca 0x189c1e1c2830785 0x10dc558443b804a) (w 0x150421d44379716 0x10ee01282cb0b1e 0x92234cf330ed5 0x14d432c86290786)) (q (w 0xcbc4fa43c38876 0x2df2253c52d08eb 0x94462c44af887a 0x23bc1988c0302a2) (w 0x12be60188ef095e 0x2cc257860d1485 0x375450a44af8502 0x49426cc52d065e)))) (q (q (q (w 0x12bc44686090a16 0x2c3423b8c72824b 0x2d1c7bb44e194d6 0xdf2092c1251d5a) (w 0x2ad228bc52d09ea 0x1d147d8455582fe 0x26b4610456982fe 0x16460bf8bde8b1f)) (q (w 0x16f61fa84e90aa9 0x1624469856511c2 0x234a2e5c1ab16ce 0x36ac11583f5076e) (w 0x62434a831b097a 0x99454680a70cca 0x243c4fb8ddd1772 0x2f1437886eb125a))) (q (q (w 0x5fc5ef88e91192 0x1fec40b8845111a 0x2f8c45785cb113e 0x21e40bf8bdf11d2) (w 0x205c3fd86250506 0x2f8409288c9108a 0x2647568f768457 0x172e202847b11a6)) (q (w 0x172c2e6c65511d1 0x23241f6822b081e 0x195411545cb824a 0x135c0728b0c8bd3) (w 0x3ddc1418a990042 0x23a46d888d30132 0xbdc18288af0bd2 0x205c3fd84050b96))))) (q (q (q (q (w 0x8ac09288c9108a 0x172e0408b0c81cb 0x211440b87fb19d6 0x9cc7558ec08bd3) (w 0x13cc5b281a703ce 0x93c3d685650f52 0x3cd4325460f8502 0x17a446984b50c1e)) (q (w 0x3ddc09288c9057a 0x1734756887902fe 0x8ac07288bd024b 0x173604d8dda81cb) (w 0x2d5a092c1250455 0x26444f87a909e6 0xaf42b28dc111a6 0x49445e87cb1202))) (q (q (w 0x1d1c115865511d2 0x12b460f40e581ca 0x2dc431d41258c7e 0x8ae09282c7123a) (w 0x8ee5f986ed0475 0x1a044ad801d1431 0x21143fd86891812 0xe6c75781b2895b)) (q (w 0x1ccc31d89cd062a 0x307c48286f112c2 0x12b40818c250122 0x151411588bd060e) (w 0x23a40bf84e70676 0x63411d8e9705ee 0x2f844468d8b02c2 0x21e407288db017e)))) (q (q (q (w 0x23a432a88e9165e 0x4fe09f88d282c3 0x211440b87fb0b21 0x9920b0c16110f2) (w 0x2cbc0b0423b93ce 0xe6e0c681b282c3 0x12b61ff84cf1805 0x11dc7c18b651e15)) (q (w 0x10d43ec45e98832 0x6645658d430136 0x12d41fa85e90c1a 0x13dc25688c9063e) (w 0x22bc46d8f9511a6 0x2bc429f8fb911d2 0x234a21ac16101ca 0xffc20088c91c72))) (q (q (w 0x39446d84e707d6 0x183e2738e3a8bd3 0x183c23b8f6311a5 0x194e46d889f1f06) (w 0x194c25884b5027d 0x194e0598b94827f 0x232427b8b65027d 0x17a44748cc50ca6)) (q (w 0x58407282810c4e 0x2ccc7a98e66827f 0xbdc45788db027e 0x3940b086531192) (w 0x238209fc2630496 0x1f6457a8ab1086a 0x4fc3ca8f951d96 0x39446d831f084a)))))) (q (q (q (q (q (w 0x2322125c161115e 0x4fc5f0824b095a 0xefc32a8cfe827f 0x12c4474843f066a) (w 0x26c4e182f909c2 0x1fec1ff8b95189e 0x92e4468845102e 0x236c125860f1191)) (q (w 0x4fe09f816101ca 0x204586827111d1 0x211440b87fb19d6 0x4fe09f88d30497) (w 0x232425881751805 0x267c0b08db10c96 0x1bec38f888d0f8a 0x236c23d8a6b0f96))) (q (q (w 0x39403e88d307de 0x23a440b813f117a 0x350a09fc7fb108a 0x3ee217cc4b5147a) (w 0x4fc32a80e502c2 0x18bc2038500827f 0x170c52941618c0a 0xfb402c440780c2)) (q (w 0x67e0cf840680b3 0x382203ce491309 0x22f2070c0810136 0x23a409f88631d4a) (w 0x10d63fd8817108a 0x3d244338adf1199 0x12b65c288d71122 0x13ba2f4c13f10c5)))) (q (q (q (w 0x233208cc1230232 0x237c46b88b31ad6 0xe0c335465391d2 0x19aa1c1c3ef08f2) (w 0xc061f784790602 0x219a288c08f0a21 0x1a5e42c885d1b82 0x23a443e80551165)) (q (w 0x1bb61278dba8d5f 0x293238bc4a313c1 0xfdc742477184a2 0x1a4e61386928eff) (w 0xfa41df84c91679 0x35d43508fa2877f 0xcd628a83348d43 0xbf64ab82fd0a01))) (q (q (w 0x97228ac6cf0325 0x33e453c479b8112 0x1f266ca8f308f4b 0x12c47d747d58fa6) (w 0xe2c31747e59132 0x1ed44e1848313e6 0x23453648478c2e 0x132c05889ea811b)) (q (w 0xc1474d889291ef 0xfbc3e58747081e 0x30ca485c89508f6 0xd220bec57502fa) (w 0x864348491b87ae 0x29d441949298772 0x256e7998f0a9067 0x226c4ad81d71145))))) (q (q (q (q (w 0x25ae32c8be092b7 0x139c44f85a11ecd 0x1c0a4bbc89507de 0x33f432586490976) (w 0x15ec34386990fb2 0x242c3178041190e 0x25dc06e88a308f6 0x139c3f688291012)) (q (w 0x1f444c889507de 0x4ac53547039136 0x34ec535412b88f6 0x256c76f490b88f6) (w 0x1c0c16c889b0f2a 0x228c44d889f0b42 0x192a4adc89b1e16 0x226c43f818d15f2))) (q (q (w 0xc545718a1e92ef 0xffc4bb809b0886 0x226c43f818d0e06 0x26c69b8a1e92ef) (w 0x12c459e8955062a 0x1c0c44d818d12ee 0x256c3ae886b10fe 0x26265138d2692ef)) (q (w 0x20a440489770cb2 0x256c06e88a30fda 0x20a4404898892ef 0x196406e88a30fda) (w 0x350c3f2498992b6 0x1c0c4bb88970c96 0x30623f2c95b0cb2 0x10046758f95091e)))) (q (q (q (w 0x1e0435e8deb1132 0x139c449831f1542 0x262443f8977112e 0x1f92381c89b0e06) (w 0x228c43587031b66 0x256c4c4887f01ba 0x3ccc51588548e07 0x1fb441488090e06)) (q (w 0x225c4ad80dd1146 0x1c0e4c4887f12ee 0x8840458d031229 0x38746ee876f140a) (w 0x8ea045c4e70ede 0x21fc3f688291012 0x21ac14188ec8443 0x147c2cc86491b66))) (q (q (w 0x1a640bc885509ca 0x2f7c7528409030e 0x21fc586823b03ee 0x1c0c3f688291012) (w 0x100c261843e8f03 0x398c41747e5865e 0x3234476c1f70dde 0x20243c08af110aa)) (q (w 0x37bc45187ed1052 0x189c13f88ec8f03 0x20a4404885507a2 0x37bc45184050fda) (w 0x61c2728a5e87a3 0xf4457882211daa 0x20a44048def1146 0xfb421287030fda)))))))) (q (q (q (q (q (q (q (w 0x3acc1a742218f02 0x89c1ee851f0b32 0x94405a84f5034e 0x2d7443f434f8e06) (w 0x1aac0de809b069e 0x228c23d88990986 0x88444b8def008e 0x1fb441488090f02)) (q (w 0xf3c48242218e06 0x12a45b68dd7041e 0x228c32a8d15113a 0x11dc1a7c86b1e3a) (w 0xc14293889f0a5e 0x1c0c110852d1126 0x34440ff889c879f 0x3c7411f88a30caa))) (q (q (w 0x398c43583cf049a 0x884293852f113e 0x2ab20ffc4050e06 0x3c7444f422184a2) (w 0x1884297886b12e6 0xa9c6a6424d8e06 0xfd4688889d024a 0x9344518b791132)) (q (w 0x398c4358973113e 0x225438186210a5e 0xd3a126c89703fe 0x11dc1268cbf05ee) (w 0x14bc5f18973113e 0x1c0c0ff88950c42 0xd3e1cc83be849b 0x3cec6d98ead10d5)))) (q (q (q (w 0x226444b82671a86 0x7dc6758b6b0df6 0x19544518b0d0102 0x20a4404887f049a) (w 0x225423b87030fda 0x3c74451424d83fe 0x3ab43ca886b0733 0x9343818973113e)) (q (w 0x7fc16c8894877f 0x25cc44f8399077e 0x1c0c126833910d6 0x9360a680b883ff) (w 0x4921dfc1ff1bd1 0x346c6a5889d054e 0xefc45186551cc6 0x21ac4b9889f047e))) (q (q (w 0x2f8a1dfc7031d5a 0x15444983cf8caa 0x215438180dd113e 0x38c202ac6db077e) (w 0x149c67d889d0ad6 0x228c1cc82bd113e 0x1560ff870300aa 0xe660ff8a6b1145)) (q (w 0xefc02a87d105b2 0xf460d3870280ab 0x89645182250731 0x398c43583d100a9) (w 0xa144da822480ab 0x1561df8e6300aa 0x1c0c02a852f1bdd 0xe662588b26844b))))) (q (q (q (q (w 0x2c445b18c0d112d 0x228c19c887f1456 0x20a44048055044a 0x21540ff87030fda) (w 0x25cc3814055877e 0xa0c6d38702844b 0x89444f8f1d10d6 0xefc6f788a2877f)) (q (w 0x7fc7308510877f 0x21541128055112a 0xefe1df8def1146 0x224c18281ff14cd) (w 0xefc02a88950a5a 0xf46112889f0e06 0x1d1c0ff8605081d 0x12a415382e10e26))) (q (q (w 0x22741e888a30caa 0x14b444983051a2a 0x227c11f8055112a 0xefc297886b044a) (w 0x398c28241ff8e06 0xb843898b1903fe 0x228c32a84a9054e 0xc1468a889d07a2)) (q (w 0x15444a852d1126 0xefc297886b047e 0x156112889f0e06 0x34fa0ffc2810eb1) (w 0x896563840f18ca 0x37021dfc4fd1ad1 0x16cc4cc43d1857a 0x184c4e2804087bb)))) (q (q (q (w 0xd24047801a8a23 0x1a141c68387082e 0x5fc0c08c0f0cfa 0xc14302899d14ee) (w 0xbf461086b48e07 0x1ad601c838d070a 0x1ed23acc6571a81 0x267c3df86790faa)) (q (w 0x16cc1da47818f66 0x60428443b59466 0x3a0a2d9c68500e2 0x15ac43047d5848e) (w 0x21562b588ac9013 0x231a44ec56b1175 0x1f2446c48ed8ad6 0x24562b5857d1082))) (q (q (w 0x256e2b5857d1231 0x23c24bbc3311a1d 0x13d40a348f18c12 0x23c4221843f0162) (w 0x51e47884428163 0x89e19880b5044d 0x23624c4c47b196d 0xd442fe49998ad6)) (q (w 0x1704111819d0ebe 0x2dfc74a814d00c2 0x68475082510a52 0x1ea427a8df2833b) (w 0x26764c285ee86a3 0x16642b2819d04fe 0x6763d483510c56 0x1ea41a8c52908e9)))))) (q (q (q (q (q (w 0x26b64b985ee934b 0xb84060862d14d9 0x19e41f68d8f05ce 0x136a4d7c61d0f7e) (w 0xb9c6338155091e 0x19e44d7889d1662 0x17f411a861d0f7e 0x15944b985ef1ada)) (q (w 0x2694476862b0a52 0x1ea41f38809062a 0x26b657589ac934b 0x21543d4862b134a) (w 0x19641408c60934b 0x26d615e89ba935f 0x1ea44d289af0bde 0x2154315819d1dba))) (q (q (w 0x1ea429489f4833b 0x1efa0cec855033a 0x18ac2f78617066e 0x18ac2cc899c866f) (w 0x1ea24cec7a912e6 0x68429149a592e6 0x132c03049af8a56 0x267456149c18992)) (q (w 0x18ac4d687a8938b 0x27863048440935b 0x256a4f3c51f044e 0x278c316838d1ede) (w 0x270c4cf867914c6 0x1ed43d987bf1f7e 0x149c2f7462d8c2a 0x18b63d4862b0c5a)))) (q (q (q (w 0x6a416989ad13ce 0x27144ce87a90426 0x26744f0851e8353 0x6a40308151016a) (w 0x26b60d389c50662 0x270c33c867114c5 0x185411b87b50f7e 0x14ac2f78edd0c5a)) (q (w 0x18416a89ad0a4e 0xcc43d4862b0352 0x2d45be41a9938a 0x4344ad42378352) (w 0x192c06583871f3e 0x267c358834713c6 0x1eec3d987bd0e5a 0x3b7400c861513f2))) (q (q (w 0x149c29588090bde 0x84c04d82270166 0x8dc0d3806104f6 0xc540ce87a90c56) (w 0x6a44e282510662 0x2dcc4b983368353 0x1ea42b2852b135e 0x6a44ce819d0676)) (q (w 0x19242d8895a833b 0x18ac7df8f9113c6 0xe343d9899f0f6e 0x2ddc3da89c314d6) (w 0x17bc30a87b3133e 0x6a4476862b134a 0x15ec6cb895a8353 0x186c3d9890f13c6))))) (q (q (q (q (w 0x35c431581a91506 0x2a0c30d87b3121e 0x31520d4c62b0352 0x95c0d442279c52) (w 0x8de7df861a8353 0x26942f741a98352 0x29a20d4c62b0352 0x6a44cc43379396)) (q (w 0x3f1452089148c5b 0x19c60d48b590c5a 0x34a248ac6590f51 0x2d6428987830db6) (w 0x6a476e862d063e 0x26645f088089333 0x25ac3d44915922a 0xf4c2cc8aae9333))) (q (q (w 0x6dc1a386d9046a 0x22c36987290ef6 0x15942b5817f1082 0x6a45ac8a410f52) (w 0x6415e862d063e 0x245400989991012 0x28dc3d4408b9dba 0x1f646a1408b8116)) (q (w 0x3ccc4048a8f0ea6 0x2a0c316831f0f52 0x1ca61fa862b0116 0x1ca476e8c631541) (w 0xc7c0d48b5907ea 0x18ac0458a830c5a 0x3e542478f208e53 0x1f4200864b0962)))) (q (q (q (w 0xf0c76e49158352 0x24543ec8af51542 0x22c541872918ce 0x6a45ac862b063e) (w 0x25c2045c33b0c5a 0x1ea42b2807d0a82 0x4ac44e47298352 0x22c47688090ed6)) (q (w 0x25ac315872918ce 0xe7c0a249158f52 0xe7e186804507ca 0xcec48a87a90cb2) (w 0x300c65c88ee922b 0xcec0d48175122a 0x3b7248ac08b11da 0x1ea4360817f1e66))) (q (q (w 0x1b0615e81a916b2 0x27344b0833d0735 0x107c3788edd0102 0x227472783ff08d2) (w 0x1b0417b830509fe 0x24545418b590f52 0x6a404588ed0c56 0x6a45cd433d8c5a)) (q (w 0xcdc1cdc89d07fe 0xaf440481a916b2 0x11a41f7839a88d3 0x1ca46338915067a) (w 0xcec315808b11da 0xb043c086328117 0xf745bb857d0f92 0x24cc4cf84871f8a))))))) (q (q (q (q (q (q (w 0x1eec3d989c30e5a 0x290447686130f6a 0x22c2f7862d16b2 0x143a19ec1a90c56) (w 0x192a1cdc513043e 0xb0431984810cde 0x10942bd895b0052 0x3f143da89c3067a)) (q (w 0x2d643dd893307ba 0x1ecc4cf80570352 0x12c0fb433d8c5a 0x1edc4998fc5067a) (w 0x2d6452086130f76 0x6a404585ef0c5a 0x132c70f408b8c56 0xf762648e88867b))) (q (q (w 0xc5423687a706ad 0x1664501850f0962 0x100417482350bfa 0x11dc240811118ce) (w 0xb040208633113a 0x270c3168b590aca 0x19e43dd89330f6a 0x1ea41f386130f7e)) (q (w 0x6a4315808b10aa 0xb9c2cc8dde8223 0xed43388dd30c92 0x6a45ac85650222) (w 0x1eec49987b50c5a 0x1efc33c87b3133e 0x21543d483e70c26 0x378c33841118116)))) (q (q (q (w 0xbc1da8c671bc2 0x270c499899f0222 0x184c3da87bb0f66 0x18b40d48b590c56) (w 0x12044e4402f8c22 0x70466485ce8223 0x293c31486030bf2 0x6a42b2865907ce)) (q (w 0x18ac01785ef0a66 0x2fc04588550f52 0x16445978edc8353 0x205404588551482) (w 0x6a4404856b1082 0x22e315802f0bde 0x6a614189dd10d1 0x2b740e0cb1b1c19))) (q (q (w 0x18476d8b7c85d3 0x31c40f384d51d82 0x1521abc24f1ade 0xc146784469889a) (w 0xe72243c08f09ce 0xe76399842301b6 0x1d6a269c4d30881 0x1f2c4e186ef189e)) (q (w 0x4fc02a8f2d0dae 0x144e2798c4a8a1f 0x2ccc28985711f1d 0x173e65a89008ad7) (w 0x143c2b581a90ad6 0x189c578813f1cca 0x47a0d4c0471bde 0x143c0d48f8f0a26))))) (q (q (q (q (w 0x11c6f78e6515e2 0x6a45a3853e8353 0x3c74434450f808e 0x15ae0238b468a7f) (w 0x173a287c50f08d1 0x34622e7c13f0ae2 0x395c2b18e6f0fae 0x18413c89450452)) (q (w 0x12c426481b9066a 0x23bc60184d31ca6 0x173c7a8833d0166 0x14bc1418d5d008e) (w 0x6e602a81a90a1e 0x23bc50e81371ea1 0xc6437d8af50e0a 0x1f643eb8315063a))) (q (q (w 0x22cc46f81651c0a 0x1540dc87ff109a 0x143c2978047027e 0x99c7a841378352) (w 0xc5422188ef0136 0x2bd437d88df1446 0x300c26480ba8373 0x240c0dc40bb867a)) (q (w 0x4fc258864b0fb2 0x328c7c841b99386 0x99c37d87d9182a 0x4fc0dc84410136) (w 0x11c09b80bb1ea2 0x313c0d4850f0a5e 0x11c09b80bb1ea2 0x2ee0d4850f0a5e)))) (q (q (q (w 0x312c09bcd9f00a9 0x2ec32a8fb909ea 0x107a05dc0470352 0x12842528097061a) (w 0x2ccc72280548353 0x342c78e88748373 0x25c022830c8453 0x2ec5b58cbf04f3)) (q (w 0x1f643778bfa863b 0x6a418e43358c96 0x17f20d4c3ff0176 0x280a18ec16f1cf2) (w 0x262269c5a50972 0x14c450d450f9dca 0x36fc57b8a1c8b9f 0x33ac64b8c288bfb))) (q (q (w 0x92e12580988c07 0x21143fd88170b95 0x267c1ff8eba8b97 0x18b42e5841e8c5b) (w 0x1f1458c850105ee 0x13a40458a9d0f96 0x4fc16c45cb91c2 0x92c21d8f768c5b)) (q (w 0x18b447485cb11a6 0x172e2988a588497 0x1412338c60d0831 0x16e42ae46c185fe) (w 0x1ca632a85888daf 0x16423adc4011949 0x1e06409883d0fee 0x189a3d3ce4911bd)))))) (q (q (q (q (q (w 0x6a446347a98a82 0x20f678e88769013 0x167442ac8e111ca 0x21e244ecf530a5e) (w 0x2ccc44e88ed93ba 0x215428c8f530a5e 0x16f228ccf530a5e 0x22b443688a71096)) (q (w 0x11822dec8af1152 0x23444638877096a 0x167440a87f91082 0x3d4c29785190596) (w 0x4fc2c2484b8656 0x3d4c296852f1096 0x212e09f84648b0b 0x380443080bb0b09))) (q (q (w 0x212c2ce8877115a 0x3d4c297852d0656 0x234c2ce88d08b0b 0x16740d488c89097) (w 0xcac1fa8f530a5a 0x1464165884b07de 0xfbc1fa832b1012 0xb2c4258f530a5a)) (q (w 0xe7416c48098a32 0x1894251860b19b2 0x277c02a439d8caa 0x6a446384b5073a) (w 0x1464165884b0a5a 0x14bc43b88090b0a 0x167431648559ea6 0x20242c2851910aa)))) (q (q (q (w 0x161632a86210a33 0x161447282bd1dcd 0x564762462d8b3a 0x120415f89189013) (w 0x310c425847f1012 0x169c31687d10cf2 0x7642c288e50b4a 0x239215fc4770b3a)) (q (w 0x18b62ce85851e3a 0x2d8c42ac0c11d89 0x19e43168d87161a 0x189c15f8a6b0fa2) (w 0x21043fc88150a32 0x16740ec858511ca 0x161436488e4857f 0xafc19581d90b3a))) (q (q (w 0x234404c81b88c5b 0x2394047862d08f6 0xcac2ce81d90b0a 0x146473241b9857e) (w 0x1614472883d0372 0xaf412541b98b3a 0x1f3c6e041d98372 0x26442583ef08f6)) (q (w 0x205c78382bd113e 0x17a404788450ff6 0x7660ec832b0372 0x6e40ec858511d1) (w 0x147c198830e8373 0x2852125c6090a3a 0x27c47d42bf89ea 0x26045d0430f8146))))) (q (q (q (q (w 0x1616760829c8a33 0x147a2cec3b700f9 0xa7463f8dfb045a 0x7060e085dc845b) (w 0xf62316ce9b08d1 0x15e42c247cf8e82 0x15841e48374902b 0x524080483d8aba)) (q (w 0x20f475588149083 0x20565b2824f03ce 0x2e5244ec9590d95 0x1572068cb6b01a2) (w 0x149c67d431d863a 0x14b41ff837c922b 0x25165e7805486fb 0x23220b9c17310e1))) (q (q (w 0x2566431888d1256 0x235a4adc5711cf5 0x1cdc25a89619a16 0x29947da49819306) (w 0x16d43be49998af6 0x1a3c466477d8316 0x20f2347c8671122 0x25d444c483d89ee)) (q (w 0x44c066499d90e6 0x3f478a410f821e 0x3dfc13a49a5891e 0x2cc5be49ad9836) (w 0x272e61b8ed2938b 0x4864c98121109d 0x1c965938bbd0e49 0x37f2427cd6f00c1)))) (q (q (q (w 0x364c20a49df84fa 0x1f8c275866493c3 0xa423f1c7391002 0x1ae436f80f503e2) (w 0x12c01487050fc6 0x1ce44e18d75009a 0x22427d825e83e3 0x35d4502873903e2)) (q (w 0x7c615a847b1386 0xad40f8840904b5 0x7c64e189cf140a 0x97e273844f0e71) (w 0x20d46a18ceb1071 0x1c3c4cf8b9f16d6 0xad453582e508ee 0x19c0328a051386))) (q (q (w 0x23220f8c1f11062 0x13ec2b888170cea 0x20423b8b6b12c6 0x281412d80090d0a) (w 0x42c64481f1056a 0x29ac1c68705074e 0x17a2148c9c31202 0x240c172c8bd14d2)) (q (w 0x270c50282b50522 0x2c5479986968523 0x28144e182b50c56 0x1a5e27986d68ceb) (w 0x29a46e0867500fa 0x28144e182b5080a 0x1f8e3ae82908ceb 0xa2458a825f08cd))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c1d387e3140a 0x3e8c0e682910116 0x29ac48085650e0a 0x2e7c20e425f9386) (w 0x1f8c3f48c788d2f 0x32240f8825f088e 0x2f141d3810b071a 0xa440458675140a)) (q (w 0x15943828fa3039a 0x42e4e18a6b1202 0x97e40c87fd11f5 0xa3a148ca0512c5) (w 0x96c2048c79089e 0x1ce40fd8705140a 0x18cc6ba838d09f6 0xa4400589c3056a))) (q (q (w 0x2eac31941f183e2 0x7c450289c3056a 0x7ee32a862283e3 0xa460248e9313d1) (w 0x11ba1d3c4f31acd 0x2ea44664409898e 0x2d4759444f91ae 0x1eec4e682448c47)) (q (w 0x12a233ac1ad0c2a 0x1ca441447e38caa 0x1e7c67b884d178a 0x91436986d5140a) (w 0x21242938845035a 0x8045b748018cea 0x19d633a884891f7 0x6d44b1c18719f5)))) (q (q (q (w 0x273e30a87bb139a 0x2124400806700c6 0xc0da49e781ba 0x247c5ff400399c2) (w 0x34bc321851d0ab6 0x20a415385650b32 0x2f144a585df19c2 0x1b5450287150f3e)) (q (w 0x1a412286d3139a 0x211427981ad00ce 0xa0dac80113ce 0x1c4c38a86d50f42) (w 0x2004279806700c6 0xe4b988450922 0x21240318801139d 0x2112369c0670006))) (q (q (w 0x1eec3d086d318b6 0x213403380690c2a 0xe0018849036a 0x12420dac08b1721) (w 0x124630987bf0cf2 0xb9a369c3ef1b09 0x19c0328ce116a2 0x25cc42281b90e2b)) (q (w 0xe00184911092 0x252c38986d50489 0x252a122c1ad057a 0x1a40e04801857a) (w 0x1c520e0c5a100ce 0x213406e88450b42 0xb40018c07048a 0x134015804f0052))))) (q (q (q (q (w 0x36fa001c6750096 0x80c1d04245933e 0x9cc4ef827a8743 0x19d63048a5e84f7) (w 0x20d45d18efd1061 0x1c4c35686fb1256 0x9fc40e882505ce 0x19c03180650506)) (q (w 0xc41084911092 0x1244424852f03f6 0x2072033c0031042 0x19c4268ead0d92) (w 0x124442480031042 0x1aac04d846a83f7 0x1940fd847b1072 0xce44128067109a))) (q (q (w 0x124442480031042 0x20c45eb880083f7 0x212419c882503f6 0x213400188210922) (w 0x3ab440e41fb80ce 0x2084032846b014a 0x213424888490006 0x19e0fd883500ce)) (q (w 0x212403383391049 0x19e00188210922 0x21320fdcd0b1089 0x2122235c8451a16) (w 0x11aa355c4910c4a 0x19c60386550cb2 0xac0278029005a 0x1244424804b009a)))) (q (q (q (w 0x366c5b5446b8d56 0x96c53480811062 0x1c4c38886ef1386 0xa0c40e82bd1002) (w 0x2084248884908d6 0x2efc41646ab8006 0x195448c856508c6 0x2824414872916ce)) (q (w 0x20c403e808f1072 0x2074355884d1746 0x2084032846b0506 0x19c24888490006) (w 0xac0278029005a 0x1aa2235c04b009a 0x18c03280cd048a 0x13c014802d180e))) (q (q (w 0x20d4025804d0056 0x19c03e883908d6 0x2e32122c4911092 0x301c001865505f2) (w 0xac0278029005a 0x11ac41a804b009a 0x19c03e88391062 0x914354c4911092)) (q (w 0x124442480dd108a 0x91404786a8848b 0x70460342459062 0x13c014802d00ce) (w 0x20d4025804d0056 0x3740e0c84508d6 0x912354c4911092 0x2124354883904e2)))))) (q (q (q (q (q (w 0x3ccc0fd42458922 0x21240018821103a 0xb40338c070922 0x134015804f0052) (w 0x9c6122884d0096 0x9c42358d471069 0x18a432c81fa8d53 0x2084354882504fe)) (q (w 0xb40338c070006 0x134015804f0052 0x2124122884d0096 0x14d40e046a98922) (w 0x124442480031042 0x25c442441c18d52 0x3320fdc1fb0922 0xc7c1a187310d66))) (q (q (w 0x301c031806500d2 0xac0278029005a 0x11ac41a804b009a 0xbdc675808104e2) (w 0x2124033807d1f2a 0x18e0e088390922 0x18c416853903f5 0x19c6038245109a)) (q (w 0xc41084911092 0xb4025804d009e 0x2f32001c02b0052 0x394444840298906) (w 0xb66fa88cc8057 0x12e46980dd11a9 0x16c02e85851bf5 0x13e07b8c34809b)))) (q (q (q (w 0x3c3416d823105e9 0x18645708cd680bb 0x1960d9880480c7 0x1672033c425104d) (w 0x5451a40698caa 0x206a066c8190026 0x196440b8d0b0caa 0x6ce309881881ef)) (q (w 0x1dc207bc0f70199 0x132460141c184fa 0x33407b862483f7 0x3dc13f8db881ef) (w 0x3f143c18701019a 0x3f143c186db00ca 0x1962738013001e 0x4419c8b5f100d))) (q (q (w 0x2012066c0651026 0x15c406680f79e3a 0x195440b881b019b 0x23c4d542458cb2) (w 0x204c122842684e3 0x28340d442f580ca 0x194409824517c6 0x109e4b988168687)) (q (w 0xd1439886db15d2 0x20141a1880d060a 0x9145f1880b05ea 0x204c009800f002a) (w 0x27dc033424580ca 0x5418283450e4e 0x914407880d001e 0x194213881280cf))))) (q (q (q (q (w 0xce4574880485eb 0x4c007874f100e 0x273417a80651026 0x203c00884330eaa) (w 0x11ba1a1c015048a 0x123c2008ceb192e 0xd0c25884b51022 0x19c122880f017e)) (q (w 0xedc6de88108687 0x91440780110caa 0x3ab407b406780ce 0xd0c40180651026) (w 0x19e033881b05ea 0x206c4b980cd102d 0x19c405852d1bde 0x2c2033c0651026))) (q (q (w 0x23fa066c531065e 0x3de197853111e2 0x916007801518ad 0x12c41138c571015) (w 0x205c324864b0b32 0x204c406801515d2 0x1ecc4cf872d00ca 0x3c00987bb139a)) (q (w 0x3c0088bf68027 0x20640098614844f 0x19c40c882300ce 0x19c0d94013901a) (w 0x334122880a8367 0x1ecc39689f7104e 0x203403288130f76 0x4e0d98013100a)))) (q (q (q (w 0x185c3de86b1044d 0x206440680131006 0x14c423a401380ce 0x148a0d9c0651026) (w 0x68403388191ada 0x89e03288130a62 0x324408808119d5 0x1ef44fb86b11752)) (q (w 0x4400a86170f66 0x19c40c8013001e 0x13d472a4245901e 0x914401827d135a) (w 0x9440d98227065a 0x19440981a10a62 0x136c06784228367 0xf4c2588811091e))) (q (q (w 0xd1c2198ba905ee 0x1ecc39689f7068a 0x2cc40786130f76 0x20640078011002a) (w 0x2042067c01300ce 0x18c5d483eb0836 0x20640098015101e 0x326432d406380ce)) (q (w 0x3374679806109ea 0x18c19880b5087a 0x32417b83d30102 0x27dc3588345068e) (w 0x1eec3d987bd0e5a 0x5406788030c3a 0x204c009800f0022 0x20640d9880b00ca))))))) (q (q (q (q (q (q (w 0x379440d406380ce 0x89e0098cdd0846 0x196c4808e170339 0x123c6c684df1036) (w 0x10cc5d484b11022 0x2040aa8227101e 0x32406582f707a6 0x4400a8345068e)) (q (w 0x4c0328813001e 0x1eec39687b51386 0x1ef435887b313ee 0x20640d9880b0c2a) (w 0x9f44d940cb80ce 0x204c03180cb1006 0x3304064406380ca 0xd1417b87bd0d62))) (q (q (w 0xfac00787bb0e5a 0x4c24780110862 0x1ecc4fb8ba91022 0x202c03388190c26) (w 0x3a52008c0150366 0x200c13e80cf0ce2 0xbdc408848f0022 0x1cb44fb83451752)) (q (w 0x5430987bb0f66 0x4c0328813001e 0x19c40c81b31016 0x25ec0658802801f) (w 0x4c031800f101e 0x1eec4e68c9a801f 0x201403388190c2a 0x20644848db9001e)))) (q (q (q (w 0x11ec4ad400f80ce 0xa4c0f78c6a8023 0x1e43718739051e 0xee45ec805300f6) (w 0x192c1338d711b2e 0xc00787050c92 0x5627a8c4c8027 0x18e29884f3033d)) (q (w 0x1962b183c7072d 0x1062033c4b11315 0x9341394079873e 0xe5441e407b84ee) (w 0x30b428240c998e2 0x32e72188c10bea 0x33e43a878111bd 0x21c446681af1109))) (q (q (w 0x676001800f0fe6 0x67e007800314c1 0x1a1a0d7c0030d09 0xc34441b38006) (w 0xee001803a83df 0x14a113c0030d19 0x1a2a029c00f0006 0x199a122c00f0006)) (q (w 0x1a42126c00f0006 0x1a5217ac003001e 0x23e2196c00f0006 0x19721a1c00f0006) (w 0x3c3324345801e 0x3c0018bee868f 0xede0078660872b 0x2f62002c00f0009))))) (q (q (q (q (w 0x31e21dcc00f0006 0x3c34943c78006 0x3c4ab441b8006 0x10c60078c0e884f) (w 0x34ca21ec00f18a1 0xc489446b8006 0x3c70d4491801e 0x196e0078c0a8b3b)) (q (w 0x1976001800f1725 0x198600780031b31 0x7da332c00f1ac1 0x2f920fbc003001e) (w 0x1e5a333c00f0006 0x245a338c003001e 0x19ba342c003001e 0x2a9a337c003001e))) (q (q (w 0x3c17946878006 0xc78342f38006 0xc5684689801e 0xc38f468b801e) (w 0x3c76a468d801e 0xc17546918006 0x3c0018b5c85d7 0x1a560018e848d27)) (q (w 0x30220bdc00302f5 0x3c04946a98006 0x1aae00188fc8127 0x250a356c00f1055) (w 0xaaa359c003001e 0xc41b42ab801e 0xc3bf46db801e 0x3c00181048e03)))) (q (q (q (w 0xc0078460820b 0xc0078a2a88c3 0xc0078a568e2b 0x3c0018b0c8e3f) (w 0x3c0018d3c8e63 0x1c600180708e9f 0x74a156c0030559 0x13820e9c00f0006)) (q (w 0x2f7a270c00f0006 0x8ea3aac003001e 0x164211dc00f0006 0x1f222c8c003001e) (w 0x24a23b8c003001e 0xbf23bfc003001e 0xcca17ec003001e 0x892199c003001e))) (q (q (w 0x3692112c003001e 0x16ca3c0c00f0006 0xc18745b38006 0xc35a430f801e) (w 0xc38146b5801e 0x3c0904703801e 0xc12f400f8006 0x12d44c088d28007)) (q (w 0xfd434c41219306 0x1cc446f88d709ce 0x275406e864b0fb2 0x233212fcbe90c22) (w 0x1cc23c1c7f30e62 0x97c01684b50fea 0x2cda12fc0dd0f06 0xbe442b47978242)))))) (q (q (q (q (q (w 0x6ba3e4c83f10ba 0x1bec3464801868a 0x79c544480383ee 0x201e71a88e2900b) (w 0xe24405c117078d 0x201e0dc8806901b 0x37da407c2f519cd 0x69c33a48118336)) (q (w 0x80c2c9467587fe 0x1582409c22d03ce 0x241240bc28d039a 0x158a31bc6371ee2) (w 0x4f240cc4f30b86 0xc9407481590146 0x1cfc39082f50366 0x8f41bd83d90e7a))) (q (q (w 0x16842ec82170bae 0x288c17883b10f42 0x1f643ed87dd15ea 0x28e2d084b51c1a) (w 0x219a03dc25100f5 0x73c19940e98d5e 0x162c320413d83a2 0xcb40188190842f)) (q (w 0xbc665a84e08323 0x37ba192c9d711a5 0xcce36488d70a72 0x23443f182a704b5) (w 0x33e446b804b19b6 0x1d243a6892d0d9a 0x184419988a916aa 0x3a443244333811e)))) (q (q (q (w 0x342c6d388ce86f7 0x3ccc469828311ae 0x21740eb833310ba 0x342c46941d78666) (w 0x1cc442a8b5e8667 0x1f4433c8339110e 0x233c756885d064a 0x234c3fa85710666)) (q (w 0xc9432a88d6864b 0xcce3bc83258cb2 0x221a270c3250c41 0x168413f8b3b126a) (w 0x233c0d486251186 0xccc46984e10a5e 0x118c6ae88a910ba 0x75e0eb88b7064a))) (q (q (w 0x230c495831f0d55 0x14bc44381a9119e 0x1884454827f0a6a 0xc963fa84630c4a) (w 0x284199ccdf0f01 0xaf42f18b5f12a6 0x342c4678339110e 0x195446988d70ae2)) (q (w 0x28605f83250cb2 0x14d4469865512c1 0x35747568e65119e 0x1cc2050c0a110ba) (w 0x3ccc42e8325811e 0x22dc3fa8d0b11a6 0x233a231c0a111ae 0xcca1d1c4630746))))) (q (q (q (q (w 0x20bc404849113a2 0x22dc242885d1a06 0x1f2c3778747057a 0x1f4433c87c5133e) (w 0x235c05081d71206 0x14bc73283a311a6 0x23420ebc463119e 0x192458087d90262)) (q (w 0x189442e85a104fe 0x28445b8655032e 0x75c06e86110096 0x37bc46785391152) (w 0x37bc0eb40a183ae 0x2342050c0a10a5e 0x4c605088731a36 0x16420cbc5a50685))) (q (q (w 0x75e05088730fea 0x184402587290261 0x149c2dc85fa8263 0x4c40eb88d68667) (w 0xb847e387128263 0x21cc308804b047e 0xb3409880550142 0x235a0ebc2a70262)) (q (w 0x346c46887e30ece 0x4c402a80a110e6 0x164446b413183ae 0x18443fa81310096) (w 0x2352025c0a110e6 0x7da050c04b0c26 0x75e30b81318f6e 0xb36025899111a9)))) (q (q (q (w 0x235430b87f50261 0x118e46b83a38096 0x19242d385a50cdd 0x267c33c82e7026a) (w 0x8fc30a87b30f7e 0x2354231865711a6 0x8140e544e18096 0x266c46341c98392)) (q (w 0x81611386e88397 0x89e30a893b0a11 0x1a522c5c6090839 0x1ed43d98233121e) (w 0x1600285148467 0x145604480911001 0xda22f1c1b91d79 0xaa402a43698ef6))) (q (q (w 0x1abe3f2807c8d57 0x1b2627984011895 0xd142cc807115b9 0x29c37d893d0f42) (w 0x1f643eb87db09d6 0x126c1fa8e3b17d2 0xaec364804b005a 0x16fc08f8f8f1a96)) (q (w 0x21f43ff85d1047e 0x16fe21288910a36 0x18842df865911d1 0x139462588a28b7f) (w 0x313c5028b07178a 0x146c2df88cd07fe 0x3cb22dfc89110fa 0x16fc293811f0a26)))))))) (q (q (q (q (q (q (w 0x1ba62e483968a27 0x79c1538c7f1712 0x239411f8f2d1a96 0xfac306840106a6) (w 0x146c47485130c12 0xd4e2df887d0a4e 0x99429986391165 0x224446f818d1f1e)) (q (w 0x6361a985bf10fa 0x317c28781e716e9 0x93c1ab84f30b2e 0x149c1a9c4690bc6) (w 0x108a287c18d15e2 0xbac3ec45139d26 0xcec29988e91b7e 0x21f446681c70ffe))) (q (q (w 0x284a0e3c04b11be 0xf2c13b815182a2 0x300c47780b317ea 0x2bc420281c707fe) (w 0x143c0c68be10502 0x196479641c78a36 0xf2e4b5818c85d7 0x1e9c06985650f51)) (q (w 0xbac12781c70796 0x6341408be10a1e 0x3e5407c877a81a7 0x2ec46686531676) (w 0x14d43d38b2f1166 0x3ab446f84e71cca 0x117c59940d381a6 0x3e547cd82f712da)))) (q (q (q (w 0x1e9c069833b0352 0x1bec58140f991be 0x10e43f08f490962 0x34c6468539192e) (w 0x1d6c77f41c799d6 0x396c0e38f9505ee 0x71c75e87a701f2 0x3e607c8e5b0f4e)) (q (w 0x3e40e3c1a90ca5 0x99c4d88a208797 0x233437d8af507d6 0x38ec3ec87d70e72) (w 0xf2c646889114ba 0x12c46f84e70f4e 0xec3a043cb81f2 0x3294599443987b2))) (q (q (w 0x191c3ed87a115ba 0x1e9c18a8b3d0962 0xf2c43e88e91f1e 0x15cc673450f87fe) (w 0x378456e85dd05ea 0x2bd43ed879f19fa 0x23a411f87a71266 0x31b22f1c8df0efa)) (q (w 0x23345ee8321061e 0x1ffc2f18a210a1e 0x139c3d380d310ce 0x237c07c877d0096) (w 0x71a187c3cb10fa 0x3e607c830f0676 0x10ec34b86c90d55 0x350c24d854d0802))))) (q (q (q (q (w 0x1be437d8a050fb2 0x219c19c88911256 0x71e46680f901a6 0x14b46de845f11ad) (w 0x224408f80a50b7e 0x233407c80d310ce 0x71c07c8353038e 0x71e12286c4823f)) (q (w 0x2c9c572852d0375 0x34c01181a90377 0x6a2187c11f01f2 0x47c18783390e4a) (w 0x25cc07cc0d301f2 0xc3e3328504823f 0x1daa190c661035d 0x27bc0698353873e))) (q (q (w 0x19da1cfc0f90cb2 0x3e54025802d07ea 0x23347cd889d05ee 0x22cc43e8019073e) (w 0x19644f78a270a36 0x139c07c80d310ce 0x14d40c6811f11be 0x12a00cc0f912e2)) (q (w 0x237c03e84e71242 0x104a069c0191182 0x12b41f7803f1abe 0x219c0478c2d0096) (w 0x3e600c88c11122 0x337c50481590f01 0xaa4474883f12a6 0x111c04c805512e2)))) (q (q (q (w 0x23c43e852f01f2 0x22cc00c88c11c06 0x2a6a07cc89110ce 0x34a08fc5a70312) (w 0x64460818d811e 0x2304616886701f2 0x6b477f40f98032 0xe7e00c88c1185a)) (q (w 0x60451183190a29 0x1db47998c5311d2 0x38243a2877b08f2 0x22cc3ff80d30e72) (w 0xfbc46f84e7185a 0x64460807d0096 0xc6607c839f10fa 0x25120e3c1c702b9))) (q (q (w 0x141446b87770132 0x64460860507de 0x61c48a439f82fe 0x243c658826511d2) (w 0x2ecc37585f50e26 0x23041548bc515e6 0x1540bf88b30032 0xcca1e5c3191122)) (q (w 0x17d40d88565046a 0x1dbc39c89cd1842 0x5fc13286f90dfa 0x17d457e80ca8363) (w 0x61c0d8433391ca 0x6c632c852719f6 0xd0c3b78ccb0365 0xae415d8047189e)))))) (q (q (q (q (w 0x352c01684bb0972 0x23a411f8461023e 0x26402583330362 0x1ffc0bf839f0796) (w 0x224400c88c1185a 0x3ab443e411f8632 0x3e607c8319023e 0x73447485650dad)) (q (w 0x24b41468cb11842 0x2ecc37887070e26 0x30b427982a9178a 0x26402a807d1182) (w 0x3e405b887d0a36 0x3d04199411f8032 0x6c42578f388363 0x239406587770d9a))) (q (q (w 0x1f405b851b023e 0x32e07c80191182 0x30b443385c70319 0x47e07c80191182) (w 0x3c7c770831506d1 0x5d408f84af11de 0x32c02583ef01f2 0x237a08fc0191182)) (q (w 0x25cc782418d8486 0x47c466802d031a 0x644608c2d1166 0x47e2fa88e50196) (w 0x26dc6ed80e10825 0x3863b6877513ee 0x34a0c6c1991009 0x219c06a808f0442)))) (w 0x12c1f780f9185a 0x47c00c88c10196 0x6acf3301a7 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18790686725),(1,74957828386001757030039570),(2,30830043577578349324812292),(7,126034686073363649347813380),(8,563012082137260117),(9,126044611403460573005275160),(10,8892371093253520957593),(12,138555176951932),(13,145138219417609),(14,145140366901257),(15,145140367032329),(17,11275534473),(18,1121524964774281385),(19,13423149193),(20,1531292598487629901),(21,623982232805936190179303374902),(22,1135026967227105375),(23,128651250049133),(24,3252519),(29,1842014031989407748),(30,15906611389),(31,1121514518876848280),(32,208915598581789),(35,136903627792584),(36,13691617436),(37,16711893082),(38,846779546229620895),(39,76473229051235223454605467),(41,222656339492894),(42,16711630906),(43,25636429871),(44,227054990303311),(46,581901641826318762526434058398),(48,13825851550),(49,1058472919515340958),(50,8781708649257959637162),(51,122602929274962),(52,139104932905179),(53,1153060609002922204),(54,8634112164373743337544),(55,16107577515),(56,1747458785141817348),(60,77380144776888825289441432),(61,963871487609323672),(62,136904634491092),(63,3357699267572028088339),(69,15704498285),(70,4464526443738176921625),(73,762596454077246605652605943812),(76,136903896236219),(80,25234718810),(81,2292179711394321954397938092548100),(85,10256777031044749778962),(86,10256777044239291965458),(88,8560329699925943459993),(91,1121516717967073449),(93,1121528263040630937),(94,128107803115717),(97,1297054836503805975),(99,153933574250518),(100,8707921670214006562986),(101,1135044009993502844),(102,1040449724912836761),(103,138553901514854),(104,69521352163624641044619417),(105,1135044008718041212),(106,9298280541961403572348),(110,16980582641),(111,25703186468),(112,7241275836684533885813347068821572),(113,860288694569083016),(114,1121528264113987696),(116,732936674438918812053525200932),(123,1040453574143320233),(124,1135044008718286972),(127,12618036868861838139465),(130,351306061917151256),(133,229264885522491),(135,1261041432714747912),(136,563016479982190621),(140,129205166940317),(143,1135044011000135804),(144,9298240003518651613279),(146,1153060608600088764),(148,8855437067760981745813),(149,68725584338969),(152,25301065732),(153,170427993563167),(155,136904835915962),(158,264946674236744958718098243588),(159,136905305038960),(160,824256599485063327),(162,1153042464845824152),(163,8560329699925943459990),(165,122608030015637),(167,70126220951342273326072006),(168,122609372487847),(174,1297054836638056472),(176,14021128846213328314451),(178,1720513612228640892),(179,8892402629447102455981),(181,72846562137745039782396073),(183,1044962122311000235),(184,72544183298066368863518886),(185,11806880069860931059744),(186,1121514518876848311),(189,7870307809692352189634166256762884),(190,13134590733973237112873),(197,196819493969961),(198,8670811988391068246180),(200,2877935295170020171806),(201,1324114368627277863),(202,1324114369164197927),(203,1765473183785664542),(206,9298122883536704471126),(207,7017978670445036409790575547867140),(210,8671010159419861631134),(212,1121528263040737480),(213,1153060609539662011),(215,1747438439814627332),(217,1769956437951479812),(218,128651250049084),(220,136905305702511),(221,9187518998433075110024),(222,1040453574143393999),(224,118209782292633),(225,116559507521573),(227,2877899259225504448536),(228,8560118007651766681736),(229,8634040063344364929092),(233,28714755538238762545152043),(235,8389599236),(236,1121528264315084911),(241,129206442090654),(246,1342130966160039973),(247,1783467236833591300),(248,27985420347),(249,21477359661),(250,11216124833512066236456),(251,28186746884),(253,968389382498607257),(255,1121523314298642585),(258,1373639670742876164),(261,103916332425365),(264,104465954169001),(266,6491148592604404979902785710686226),(267,9445872508950931939516),(272,1121525515335164073),(274,102762089260012944736223236),(275,66527701794852),(276,126455112507505),(277,1153060608600088763),(278,574474002033274293251248373930),(279,72544183298066368863781062),(281,113945058937833383965155332),(283,8389599261),(285,68723168034820),(288,11216124826914795126824),(290,220457316237342),(292,1139539913106489517),(293,8781695141207319666846),(294,224855362748446),(298,13135613073079688339529),(299,3137657),(303,75264524637601969553727508),(308,139104932815035),(311,93096586350329960673747004),(312,1603328201487360025),(316,109964384469141),(317,64684541936387270162825371),(325,544958097450631176),(328,959382182841122972),(330,136905372688596),(331,208915598516284),(332,616564265785075222772851482792),(341,7971779290015281558481987357081604),(342,1769956439092584452),(344,169328750469161),(347,117112149033019),(351,1071984270166909129),(357,139104932937947),(358,14630502490),(359,14228742341),(360,8671010170415783207082),(363,12819316918),(364,139104932765848),(370,11364315877667922378812),(372,4169459615997104939049),(373,9482761497894488178812),(374,3320792278522405650501),(376,7933059333872847085572),(377,46733874995221),(378,213860246470686),(380,463920795237392457),(382,118790096345330748506652676),(384,544985588395778121),(388,11437936188887757807700),(391,14353170208199186464772),(393,1040444776170946718),(398,4888650045274046785122026651254952),(400,33551639439835496391606276),(402,68725181194244),(403,12027736546106405347394),(404,12027736550504854511682),(405,1080992567657357396),(406,217708537167902),(410,6308716564),(411,441399498229907481),(412,136904701305001),(414,118211594346655),(415,89463499352823209046384676),(417,215509513912350),(418,213859440934916),(419,218257487446020),(421,8191345271159337296032),(422,544982289659494429),(423,8855405546412485181637),(424,1085494518219350199),(425,9445818451461282529432),(426,62129655603274),(427,1062978720179380407),(429,1044951675273003144),(439,68726725189657),(445,7382818854),(446,9187519004480523378889),(447,12765570287405265166362),(449,544985588395810893),(455,126034501605920164077453380),(458,27506124907062259125280772),(459,8781708649257623994538),(460,1040449725718405215),(461,1612345298024710191),(462,139104932765883),(464,8744747599968431595675),(465,14630756442),(466,1477241706377764937),(467,1085496718316462281),(471,21475319856),(473,1387208752063021110),(474,1720571877149917263),(475,216058464190468),(476,767556375221621368084616118290),(477,128452427041132916654030918),(478,8597200656330323738793),(479,1387163117297508421),(480,1040455773166575785),(481,136904902926505),(483,28110846098317549125206020),(486,1121524965579645097),(487,139104932913353),(488,208915598630997),(492,1513254010252525640),(493,7584178250),(494,118211795869897),(500,1080978823360118984),(515,1135039055815188583),(516,990912328638914714),(517,229254751756324),(525,777519436054934214894951039035),(531,216060678782980),(534,981901277200539672),(535,1540278906819698713),(536,213860716535812),(538,1135044011402887280),(539,14094924879192491122791),(540,24483625881584896529629188),(542,216059739791364),(549,117112149319766),(550,16107503675),(551,12618707973384560410694),(559,1058466323251134616),(560,4169387545758078935044),(561,16913219674),(562,72542928631195542101860434),(563,1387235141550932070),(564,136905305309352),(565,31133049908326391034822660),(570,1044962121573015735),(579,463917496366866457),(581,1387237339365720123),(584,382843903960907794),(586,8560329705973794463902),(587,1153058409979125913),(590,109964384772282),(591,1387225244737634363),(595,1121523315238314167),(596,140754468823228),(599,1121523315238166681),(601,3448953),(603,409875398806200345),(614,103366643785882),(615,1157547714076623044),(617,66528037527631),(618,127007486206135),(620,9187519004480523280439),(624,9482608290838319120425),(631,129205234262170),(632,229255355752515),(636,1878069770264944722),(643,23892639749),(648,68727597604893),(649,117111143104660),(650,3136288802389140611076),(651,1121523315238387913),(652,68727060938859),(653,138549740404773),(669,11438098344863561875497),(671,819747499547697206),(672,129758010237141),(678,121510330073178),(682,59380205240361),(684,6789226074625289781384),(687,5192893617573557370561997401620650),(692,53881573179433),(693,1121523315238305979),(699,1711436585461522509),(700,16913113277),(705,9445818464107142906061),(706,7600905337914900496554),(708,140754468823227),(709,124809335447700),(711,187473980850217),(712,8388943876),(714,8389361684),(715,138554573168797),(717,13355951675504417628234),(718,215529915031585),(721,1400645875143065636),(725,3252551),(726,13208350698567593484326),(729,117278939093348055045603332),(733,1085498917742534847),(734,72544183235006626486616136),(736,132507192058014),(740,13893099702),(741,69822882502625414641688712),(742,188026622533719),(743,8781690634857973473449),(755,846779546229661850),(756,136905304703000),(757,9335137999114995482813),(759,1135043461243666541),(761,231452902391833),(762,138554169589859),(763,109417084915129651676692554),(766,508963388849315878),(768,9297915686064854237282),(769,76170407268997109575467160),(771,28991832146),(773,1153060607123562683),(775,6912958551),(785,8818602140153620652183),(790,136902688063656),(794,66527702081604),(795,77682819030223540106969241),(802,1139543212715319484),(806,911225422852347127722418962480),(807,8389492830),(813,218259165700100),(814,500954801041260631199203132893817993412636),(815,25703719020),(816,213862461562910),(817,8389599345),(818,213861655527428),(819,27505866598602031528894468),(820,102764893457846124367388712),(821,544986138151632964),(822,88521290481813),(823,3505286745255513014302),(824,14093816933753324683294),(825,28253323305),(826,8560329698827304501431),(828,3547457),(829,1657386792527724585),(832,3252489),(833,3318025),(834,102762089251000796739633156),(835,37480131907816965250711556),(836,562996686625120260),(837,34155032438489284604035076),(838,11437544332283695521796),(839,9298122883535630991470),(840,68726054076420),(841,68723167903748),(842,93695551441268998171713540),(844,28253634642),(845,25636249679),(846,28723396690),(847,27985272914),(848,68726724976682),(850,3252503),(852,307042983687591149205452980228),(854,61151384105179070044943191091162890268),(855,1121516718168637641),(856,3514649),(857,6490650871193495840607651783475224),(858,59157298673058875914757676554776625156),(859,3219739),(861,94911671576630870917103653),(862,3514711),(863,3514715),(864,1603335349118459940),(867,3186983),(869,195719982514212),(870,3547445),(872,1153058409979232408),(873,66527634874453),(874,3449129),(876,13208364209366475923529),(877,767549121297714755640787959812),(878,3219755),(880,116554340130821),(884,71939757254718454756720810),(886,1058448729051619482),(887,3449141),(890,991237),(891,1324112719359836199),(893,3449143),(896,93695551441271747756089348),(897,7221379717263090432829185857912836),(898,3416379),(900,27808651527893741491011610),(901,3547451),(902,441403346722111556),(906,562997785868312580),(907,1139543211775795401),(908,3383643),(909,3416411),(910,70125113921492577663877273),(911,1878069771271569412),(912,3187015),(916,139104932946107),(917,68726725263420),(918,3481929),(919,107603253283638882507440213),(920,8388771844),(921,139101912670395),(922,3219787),(923,1035947775424774239),(924,27985199186),(925,3219805),(930,27716763730),(931,3449173),(933,441403347124789316),(935,3136257265096047345668),(937,3449175),(938,8388902916),(939,1071985919098699949),(940,139104396075221),(941,129207314849975),(942,16712081577),(943,8781690621113876734121),(944,70729539982847188329472058),(948,2924654),(951,3416421),(952,8458710628695492840857334798581764),(953,21072666650),(958,6912598057),(959,1751961284318208030),(960,1720424541450518558),(961,138552827101204),(962,3383659),(963,3416427),(965,76167935004414233964675127),(966,563009333156814868),(967,1135035764393869433),(970,139104932520089),(971,41875550215048038821531020419027058761),(973,169330495225875),(976,3481969),(977,481936843014291526),(978,563000536795357209),(979,1135039062928752751),(981,195720318378052),(982,68726724984868),(983,1117002666804420677),(984,131957436235935),(987,3449209),(988,544982289659535380),(992,1085498367852109980),(993,127558852665513),(995,8120664084),(996,539802309027680648318536876087),(999,1837513183423201352),(1001,175928102060061),(1002,77380144848943669944098985),(1024,2804202360970393305092),(1025,563006583773519876),(1027,131957099790447),(1028,175930249306137),(1029,28110846098317550266187780),(1030,28110846098313701975490564),(1031,2988723862498156331038),(1032,1044962121505898665),(1033,39881647379097543666351038702342815922),(1034,76171034557394600792121527),(1035,94909384761421351925284923),(1036,1058472919918264490),(1039,1441218408460599341),(1047,1387177410411397145),(1049,13134626769917887266893),(1053,981897980142665818),(1054,1062978719307104426),(1055,391859900852396057),(1056,119859586498715),(1057,1153060609002741970),(1059,563016479713960013),(1061,1080992568060010586),(1063,8707921675710759395486),(1066,1441220601913204757),(1142,1080956277935177836),(1143,968389381894627481),(1145,8120975442),(1146,68726389317673),(1147,1040449724912754841),(1149,139103053521067),(1151,1040453574143393993),(1152,25502392428),(1153,25502392433),(1154,139104127639708),(1155,3375225),(1157,563003835598676050),(1158,195724143591522),(1159,3383607),(1160,66526292402201),(1164,579387977797812130688010534940),(1165,12101573061447455899656),(1166,1139541013624758459),(1168,441402796966182932),(1169,129208120131762),(1170,562997787881824281),(1171,27984732180),(1173,170430141227033),(1174,3481957),(1175,486442641933377609),(1176,20670750756),(1177,3481959),(1179,230901468848154),(1180,66526158225433),(1182,126041954748135061550940215),(1183,140754468577483),(1184,9298240005718681542869),(1187,563010433741979690),(1188,68726859587658),(1190,1657439569421631529),(1191,1630365194897940522),(1192,130857655943355),(1193,210560503701529),(1194,122060220833942),(1196,11438062307270450151536),(1198,1603335349118509092),(1199,1117009269243183173),(1201,1085496718383702055),(1202,3285291),(1203,6490633543659907785081425519353874),(1204,9298239945236816871506),(1207,2523141),(1208,16712081640),(1209,16712081639),(1210,16106610729),(1211,72846340961481333786484887),(1212,2531449),(1214,1531273906789842964),(1215,27716886635),(1216,76171182108824794016129119),(1217,1135039062929490006),(1218,991342),(1219,12766142246207812681802),(1220,229256563744853),(1221,60479716966482),(1222,3383390),(1223,3088478),(1224,991326),(1225,3416405),(1226,1724935288239349833),(1227,199019188805706),(1228,563003835665784909),(1229,66528037658692),(1230,1080983769819971674),(1231,3383679),(1232,3137913),(1233,8121098343),(1234,120410818961567),(1235,981901278274281512),(1236,382851052867125268),(1237,1603328201487360020),(1239,8892402627246200119465),(1242,8389599273),(1243,3514709),(1244,3129567),(1245,8120664105),(1246,1720545496387960887),(1247,4058747620859629420617),(1248,14967038126),(1249,3416445),(1250,1040449724174753945),(1251,186923084324869),(1252,68727597662268),(1253,124829708401977375381536828),(1254,3481897),(1256,1531271707766587417),(1257,140754199961769),(1258,8053252101),(1259,208915598811228),(1260,186922815889413),(1261,227056735150159),(1262,8389492777),(1264,471007293728267009061107150070535707639836),(1265,3129423),(1266,25300533280),(1268,990909030104408265),(1269,1040453574143320214),(1270,50033617985574),(1272,25636511847),(1273,544986138285875268),(1275,3383639),(1277,139104396091548),(1278,3984960641266122113097),(1279,6107619398),(1280,175929444237353),(1281,8121073758),(1282,3416373),(1283,195720318345257),(1285,8120655892),(1287,27917778976),(1288,169330495225881),(1290,8781695141208057897161),(1291,77380144830932569902604464),(1293,8781695141208057634985),(1294,196820165517350),(1295,196819494158374),(1297,196820165517382),(1299,1153058409979240617),(1300,1765429197884588056),(1302,13135613054937746448420),(1303,68725651243044),(1304,9298276034515498369092),(1307,136905372393641),(1308,1071985919501590726),(1309,1135039062929473620),(1314,14094708715207343521847),(1315,118211393167510),(1316,544982289659494420),(1317,116556353429509),(1320,633898146455076178234317283486),(1325,1035947775290556499),(1332,169330495422489),(1333,25502392412),(1334,544986138151632916),(1335,169327206801427),(1336,119861129420883),(1337,8389599340),(1338,195719647174733),(1339,1603340847549161545),(1340,1531274456680013849),(1341,8523251546600273944726),(1342,20670013476),(1343,21475319840),(1344,169328750338073),(1346,27918164071),(1347,112162871017627),(1349,11364158203293996851260),(1350,170430141227039),(1352,21475205157),(1353,8670987630975558926500),(1354,1603410121479520324),(1355,13135216819544397938756),(1357,7382425638),(1358,208915598762044),(1359,195720251088973),(1361,139102986403949),(1362,139104396083420),(1365,1603340847549096009),(1366,9187537021625664159913),(1369,1080981572541087827),(1371,3984938119419493163033),(1372,66527702040612),(1373,9150666053124642177132),(1374,23891632173),(1375,140754468692156),(1377,130857387475127),(1378,66527030861909),(1379,1531274456680013844),(1380,544989436686442532),(1382,210014305083486),(1383,1153058409308160169),(1385,1117021365884354671),(1386,1531274456680013892),(1388,15533275520426828382293),(1390,1657386792662171689),(1395,129205368479898),(1397,1826937),(1398,169328817545236),(1399,544986138151632921),(1401,441399497625927721),(1402,3449191),(1403,3137895),(1405,495452589362962473),(1406,23958667346),(1407,441399498230013988),(1408,9335174026809079144473),(1410,1135039059707355190),(1413,108207494895616089901555752),(1417,68727597834332),(1419,27984887844),(1420,3449189),(1422,1724940787072729168),(1424,25568968745),(1425,1711436585461579836),(1426,4612194975768520573001),(1427,1040453574143418569),(1428,195726291542114),(1429,25703145494),(1431,136902687924377),(1432,8120918103),(1434,508954592152248393),(1436,195720653922345),(1437,1612349146651091017),(1438,122060220833990),(1439,1477227412391010374),(1440,25300787287),(1441,3129583),(1442,140754468831419),(1443,15503868091),(1444,127008023158971),(1445,1071984270166999209),(1446,62129319952454),(1447,62129319952466),(1450,1531274456545697812),(1452,15705358435),(1453,1657393389933281360),(1455,68726724943894),(1456,131957100691577),(1457,68725651202070),(1458,124258908332215),(1459,139104932954299),(1460,1657386792662171695),(1461,120960709206164),(1462,13758865594),(1463,16980353196),(1464,139103053717676),(1466,8043627195683929669788),(1467,25636298783),(1470,127006345191574),(1471,8523251547150365376681),(1472,391859900852396051),(1473,8892402629447102603466),(1476,129205368488123),(1477,210013902397534),(1479,999916229023572128),(1480,68727597793340),(1483,1035944470111969364),(1484,8560226109437798326425),(1486,1053958868621434964),(1490,544997684701659216),(1491,1071986469458690235),(1494,1071985919434211494),(1495,170431751839791),(1496,132507057873052),(1498,508967238280994857),(1499,8560329699926614810820),(1501,8671010170416655884454),(1503,486447589735702601),(1504,128656686538949),(1506,20670013481),(1507,1878127502812692562),(1508,27985240146),(1509,126458065084500),(1512,53881573171241),(1513,25703497810),(1514,6577438802),(1518,1612345298024849487),(1520,140754199961753),(1521,140754200355017),(1523,8120655913),(1524,6308683798),(1525,62128715685929),(1526,1657386792661942313),(1529,20669898793),(1530,7932955736791659724953),(1532,1387225244738191419),(1533,20670013460),(1536,229255355785283),(1537,999917328870596761),(1538,999917329071923353),(1544,20871340073),(1545,7382458394),(1546,25636511851),(1547,1531273906789957709),(1549,8523251547150365376687),(1550,128657827389637),(1552,195720318058537),(1553,10920801280799883444249),(1554,20670226461),(1555,169330495414301),(1557,12617982821817884336153),(1558,1135017065582338117),(1559,231454378991683),(1560,128657222557782),(1561,1603340846676647972),(1562,1139539913106489500),(1564,175929444130848),(1565,56630352240681),(1566,102767992727026588422127636),(1567,66527702081572),(1568,1333126515751460900),(1570,136355146301539),(1571,8043744286523381202967),(1573,15168323771),(1575,228712848703543),(1577,107603696140611235883851812),(1580,75263565298804501731590297),(1582,139104395952316),(1583,138554371448988),(1588,76170850031399920573841494),(1591,1071985919501590694),(1592,129758144315579),(1594,1053959967998795862),(1595,1540282755445858323),(1597,2580789),(1598,12765570287955625025562),(1600,14499546182396724600850),(1601,1270064574820999191),(1602,1080990368634101844),(1603,25502392365),(1605,20670750761),(1606,136902688039081),(1607,8120508436),(1608,210560436592665),(1609,117661368910023),(1610,120410818715801),(1611,10403119253),(1612,1085494518957334697),(1617,15772303547),(1619,128656552321223),(1622,1414162721406099475),(1623,28253675602),(1624,175929444229161),(1625,1540282755446382662),(1629,175929444237359),(1630,990909025942970454),(1631,120960709206212),(1633,8117526774614708150424),(1634,13624737989),(1635,990909030104391880),(1637,1603343595455750185),(1638,140752253616209),(1641,1153060607526363296),(1642,229255355883602),(1646,139102651064468),(1647,25636511791),(1649,62129588387908),(1650,8633832893362184159272),(1653,14698586260),(1655,8634040089182888378454),(1658,93702007797178550087516178),(1660,22885146716),(1661,1085496718383702182),(1662,210013633863759),(1664,990910129817362633),(1665,169328817414163),(1666,100065961246871),(1667,25703719025),(1668,8389533806),(1669,8389533799),(1670,59380205240388),(1672,62129588289577),(1673,8855265911731607879816),(1674,62129588174889),(1675,1896141898235486310),(1676,1720507014756221022),(1677,7584178217),(1678,14965727254),(1679,954855488368574523),(1680,8744603470484557111450),(1681,53881573138454),(1682,12684951717),(1685,382851052867125273),(1686,391859901389307929),(1687,9335124487216131694765),(1688,9445872493556225515707),(1690,139102516822164),(1692,990912328840634522),(1697,25636331607),(1698,27716706391),(1699,50033617985561),(1700,20737384535),(1702,62126433837092),(1704,227056064094293),(1705,20670554153),(1707,13135613063733839470612),(1708,486426147178225700),(1709,1333127614860410916),(1710,140754199847065),(1713,62129319632937),(1714,66527702040617),(1717,508963388849315913),(1719,1062978720179380399),(1720,210027525103663),(1721,2523181),(1723,13578199816264370020399),(1724,1531271707766530077),(1725,1531399801005580317),(1726,1531271707766693965),(1727,21475229725),(1728,210014304919631),(1729,1531274456948449300),(1730,8121049170),(1731,9187532492732100952104),(1732,33249260510084283572592713),(1736,170427993546777),(1737,7018411948854286449054533474811925),(1738,229256563843149),(1739,210027525103647),(1743,136904835915835),(1744,68725651243028),(1745,68727597604889),(1747,136904701313193),(1748,20804984887),(1749,1540278906820091977),(1750,21475860528),(1752,68725584355413),(1754,131404458803358),(1755,1787985130246438951),(1758,6107619350),(1759,1720437186975457367),(1760,1711436583985127484),(1763,101561870416186148748034056),(1764,229254751756307),(1765,175925887361063),(1767,227054990286903),(1768,131954214576300),(1769,25635856415),(1771,139104932954332),(1772,1396218151280525334),(1773,188022595969046),(1774,195717969240100),(1776,25636331551),(1777,208915598630941),(1782,20669898772),(1783,16980582632),(1784,382851053202513940),(1785,8892402627248079167657),(1788,1720437187243892823),(1789,6936818044912614621354),(1790,117658147291287),(1791,208915598770221),(1792,382851053202513945),(1793,46734143463449),(1795,210014103592991),(1798,210014103625815),(1799,15906439365),(1800,4612194975768654815305),(1801,12684820629),(1802,169332106354748),(1803,1085496718316200105),(1804,23891640325),(1808,1153054010657964233),(1810,16980517051),(1811,1053959968133062742),(1812,1040456323392266441),(1813,131405465313438),(1814,13135162736758263480423),(1819,51681073487897),(1821,6577414231),(1824,1711436585126027349),(1829,11807055738833701036141),(1830,21475729453),(1831,20670554148),(1833,126457461932231),(1836,169881123905621),(1837,1135039062929375304),(1839,195720318345284),(1841,102265856147493),(1843,4058770141606545268804),(1844,4058770141606545367113),(1849,1004412131129745566),(1852,97318457401512),(1855,11437945212580626890836),(1859,1477242805352472646),(1862,9187550532427431878822),(1863,119860459299015),(1865,14832804012),(1866,8523224525002509721750),(1868,9335124487216131555484),(1869,16712081609),(1871,7932955736241568293017),(1873,23958790251),(1875,1062978719843999914),(1876,1080990368768319574),(1877,1062978718837366954),(1878,136904701190297),(1880,103914654646424),(1881,131407411994782),(1883,16040845503),(1885,1720507013413077083),(1888,113262516986039),(1889,8523364145387923792055),(1890,21475860512),(1891,68726724976666),(1892,62129789820969),(1895,195720653889581),(1896,132507192090782),(1900,13135216779954597150788),(1903,6863008542918494183482),(1905,544982289659494425),(1907,1711499815500619836),(1908,1139540462862434491),(1911,53881573138470),(1920,968387181864665239),(1924,102265185853589),(1927,1062978719843868847),(1932,9150666053125849776186),(1933,127008291594427),(1934,8389533737),(1938,18791727109),(1939,1080990364607684632),(1941,11585672273259821236250),(1942,1135039059976323196),(1943,1117024661466841208),(1945,136905372278937),(1950,1720503715952754772),(1951,1080980471285088340),(1952,1135024768069632083),(1957,8634031081983633637460),(1960,1135039062929227830),(1961,131957100691567),(1966,1720513611825987708),(1968,1071986469458526366),(1971,7382777938),(1975,210028196233247),(1977,75264487744103924450525337),(1978,1080992565912993898),(1980,1441203012076175389),(1981,7010587004609114611861),(1989,113811936993429),(1994,14698586308),(1998,210022828949734),(2004,3137899),(2005,1053968769125048378),(2009,10805797016),(2010,1603350193397997645),(2012,9445854494003337691289),(2015,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2232427 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c6c480bb1199 0x2ab446f84e701aa 0x12c45980191182 0x3e4069811f0196) (w 0x34c7b980f88363 0x3861f780e08487 0x37740be85151be1 0x12bc46680e11996)) (q (w 0x30b43ff88e90486 0x2304065804b07de 0x3e406982810032 0x5f6459887d004e) (w 0x384314852718a5 0x32c0258c2d0cb2 0x230407c80d30502 0x38646688b30032))) (q (q (w 0x300c13b80e31ce5 0x5d40598bf511de 0x9c28d817d01c2 0x3e406982810362) (w 0x34c1758be0804f 0x9e07c8027049e 0x9c0698f330175 0x8843cb88de81a7)) (q (w 0x12c1f780f911d2 0x2334013811f0196 0x22cc00c88c101a6 0x3b62013c02701aa) (w 0xc9c19c82ff09d6 0xcec4608caf11be 0x2c6400c8f41004e 0x29c3328bd48197)))) (q (q (q (w 0x1ffc0d780cb1122 0x113c01680191e82 0x12c3ec87531bb6 0x1162065c723119a) (w 0x1d1c23e8411020e 0x34e3eb871b0fb2 0x356183847915a9 0x1402070cecf11d1)) (q (w 0xc9c071c2ff09d6 0x1c8c065857501c2 0x2c6447480270676 0xb40698753089e) (w 0x1f643a380d51e82 0x6446088cd0096 0x6407188c08197 0x28e40dc40e39632))) (q (q (w 0xf642ed40f98b32 0xc9c390873d01f2 0x38446f852d01c6 0x32c0d98575047a) (w 0x23a4013833b0ffe 0xc543ed87a11632 0xb40698753089e 0x1f643a380d51e82)) (q (w 0x6446088cd0096 0x884597868e8197 0x2fb443e40d5804e 0xec446f85f701aa) (w 0x32c2d283230756 0x1d4c3c387a1089e 0x23a43ec87d70fb6 0xb6016864b119a))))) (q (q (q (q (w 0x32e04c80b708d1 0x230459782a90f15 0x264448802700aa 0x23340658f2d0032) (w 0xb600c802d0132 0x2b7411f873d0c99 0x62c32384bb05ea 0x1dec3ce87d7076a)) (q (w 0x145449340cb89ce 0x1b2c7678ccb05fe 0x237c3d380cb0ede 0x1abc025833b0ffe) (w 0x23a443e88c1005a 0x129c00c80270a36 0x1362065c02d004e 0x9c00c852d0532))) (q (q (w 0x1e9c57d40d59122 0x32c44880d511be 0x1abc02583ef10fa 0x64460802d004e) (w 0x35627389688197 0x3dc07c84e500cd 0x35446f832f09b2 0x1abc02583ef1122)) (q (w 0x32c29c80191182 0x64200cc027005a 0xed450e8cdf1bc2 0x139c39c877b0fae) (w 0x32c6468018805b 0x3a6c0134019804e 0x14e414240198032 0x9e32a86251bde)))) (q (q (q (w 0x296c36689311a69 0x2ce4688877707d6 0x21d446d88d902fe 0x1d14228899680cf) (w 0x1ca431640cb8f0a 0x2d9a06acdef0a72 0x23647ba8bb50aca 0x37bc29c83cf1a36)) (q (w 0x38606e80d50372 0x22f450383ef15f9 0x12c5b3839d0aca 0x236c06a8b5900d2) (w 0x18b406e80e1079e 0x35600c8def0a72 0x1541ce89a70059 0x35443c8875089a))) (q (q (w 0x12c06e802704c6 0x37bc29c83cf00d2 0x269c34c40278032 0x192476f87d9073a) (w 0x21d427385a1089a 0x2ed2016c06901ba 0x2d9c0dc80670aca 0x37422680550e52)) (q (w 0x1e5409f802d00d2 0xf3c6f78539004e 0x3392013c01901ba 0x33bc1748305096a) (w 0x6e42de85651e96 0x4dc3948b67073a 0x2ec6f78d5d0096 0x37409f86551f72)))))) (q (q (q (q (q (w 0x138c26283e8805b 0x2db4482816309ba 0xb2c1348abf1bae 0xb432a80dd0926) (w 0x19e1f78ab6805b 0x12c404d8b2b0ca1 0x19a06ac43f0886 0x214c440888309d2)) (q (w 0x361c56740679116 0x2adc2748b5910ee 0x274c42840e19c02 0x38443088631a2a) (w 0x159439480dd060a 0x12c1f7826316ce 0x9c01686550356 0x274c43640e18032))) (q (q (w 0x37445788ad1a36 0x22f44e98f4a81c7 0x37439481b9073a 0x9c07180e10caa) (w 0x38600c86550e52 0x1972071c3ef0d3d 0x36441b283630576 0x38c42c835512a6)) (q (w 0x1f6c3d08b190fae 0x1f7c33c86ef03e6 0x25f2071c7d90df6 0x218445d8305011e) (w 0x1f643a380e3115a 0x23c49040e38c92 0x22bc45e830509d2 0x19c07188e10bd2)))) (q (q (q (w 0x6e42b2804b01c2 0x1ca45b381ab073a 0x9c016865501ba 0x396417240678032) (w 0x12d44c540e1917a 0x3840d488c907ea 0xb2c470804b09d2 0x21e2070c0dd0372)) (q (w 0x1bc4496827113a6 0xb6445e82e51602 0x3742f488af01c2 0x64013802d0caa) (w 0x38603380550552 0x214a071c66910d9 0xfbc071827f1602 0xb8c0aa8cd30096))) (q (q (w 0x26dc3888c4f1962 0xfc15486f3140a 0x3e632a8625005a 0x217c627842d1791) (w 0x9fc297885300d2 0xaa407c8bf914d2 0x1894016803f1bde 0x2e5c324403f8caa)) (q (w 0x220c14289530a5e 0x21ba07cc8590552 0x3e413f81c31a9a 0x19546f78625007e) (w 0x12a01fc2a9005a 0x3e603488b91ad6 0x36f40638d030429 0x281438286b10e26))))) (q (q (q (q (w 0x1be437f86fb014a 0x3e41108e7f1106 0x216445288b5089a 0x1514154802d01ba) (w 0x367c40840f9807e 0x217a08fc0dd089a 0x216c08f80690f92 0xaa40168b0110a6)) (q (w 0x17cc42f411f80aa 0x38ec6a184e70fb2 0x216c24388c4826f 0x12c5388137114e) (w 0x1a6154802d00d2 0x47c03482210899 0x15406e803f01f2 0x1a66cf8dee807f))) (q (q (w 0xfbc22a89971175 0x1f643eb86990f0e 0x2d6407cc6491826 0x6e4165804b00d2) (w 0xb6402a80dd007e 0x64013802d01c2 0x5fc417402780ce 0x3d435b8342805b)) (q (w 0x1d408380f2807f 0x1a6047885680cf 0x31f206ec67310a1 0x210415140e18e32) (w 0x21e2079cb8903ce 0x8a409f8863005a 0x11ec53587cb0dde 0xb620280990096)))) (q (q (q (w 0xa142e188f71c55 0x11d43138a150a42 0xb4296832f09e6 0xd6c06b8a46805b) (w 0xa64313822f050a 0x35e296832f08ea 0x35c045822911d9 0x179a016c405005a)) (q (w 0x2edc03083110af2 0x134426484cb04a6 0x51c07b83391a0a 0x14e45f1832f019a) (w 0x35e597826e819b 0x29ac15e87cb0dde 0x12c23d802d019a 0x3a6c31584050132))) (q (q (w 0x20bc0bf8870805b 0x1d1c37780dd14f2 0x33653582bd0f96 0x18ac0ce84b50021) (w 0x3c74438401188f6 0x4fc0ff801081bb 0xb474d80990096 0x350c06e40f5880a)) (q (w 0x11ec4eb87c5133e 0x47e20280990096 0x12c23d80f50199 0x3d6202802d0132) (w 0x3d4114813f0199 0x3a6c04c804b08f6 0x218a066c405005a 0x3d6464813f0f4a))))))) (q (q (q (q (q (q (w 0x12c15e8d431515 0x1f14377899f165e 0x33407a89d70f96 0x3a6c04c804b08f6) (w 0x218a016c405005a 0x3363fd813f0d12 0x1a240068d2d0fe5 0x278c0828ec481eb)) (q (w 0x3d42b88cdf1d8e 0x33408587d70e22 0x33601682bd00aa 0x1bbc06b89b901ed) (w 0x37043e2899f0f96 0x1abc025862b057a 0x1542268405019a 0x216a016ce9b005a))) (q (q (w 0x1b42066c12b1b62 0x76432440d78cb2 0x10d44eb87c5133e 0x11a207ac62b080a) (w 0x11ec0258099004a 0x9620280d701ea 0x2d64036892f0095 0x19644b9849700fa)) (q (w 0x94045802d080a 0x10d40ec8d08804b 0x963158405004a 0x1b62cc81871d19) (w 0x270c0238c4f0055 0x240c1f7847b019a 0xae016862b0096 0x11e429857106dd)))) (q (q (q (w 0x994324806d0899 0x42c37c87d7008e 0x1f404c84f300aa 0x18ac20284350056) (w 0x192c03e81208057 0x42c14187d71b4e 0x18ac202805508d2 0xb4012802b0176)) (q (w 0x369c090864a808f 0x443e28283133e 0x11c04c804b1206 0x101421a802b0176) (w 0x46012802d0c56 0x12c27383ef1215 0x25cc24b807d019e 0x4432c862b080a))) (q (q (w 0x4600886590da2 0x2ec09f811f08d1 0xb40088be10cb2 0x260c23d8e10804b) (w 0x2dc19c804b1cb6 0x196409f80bb004a 0xb4315840517c2 0x33e461e40258022)) (q (w 0x3c9c1f7847b011e 0x18ac05b83390096 0xb40128011080a 0xb459284648057) (w 0x11ec1f7802b004a 0x15c43c640478096 0x12c02388af00d2 0x11a2023c02d004a))))) (q (q (q (q (w 0x101401580470132 0xac20282948057 0x1a61e8804a808f 0x215a036c17f1459) (w 0x38c0bf806d105e 0x1f2c58c87470dde 0x289c012802d00d2 0xfbc01580110cb2)) (q (w 0x46023804b08f6 0x962ae8e790bfd 0xae24a816f0541 0x2182016c07304cd) (w 0x21542164047811e 0x1a345b185951e66 0x443f888830612 0x1f4433c87cb0df6))) (q (q (w 0x70c517406994d6 0x28ec32c8069144e 0x22e403e82bd0c56 0x33f417a40698022) (w 0x6bc06f806d9bc2 0x21bc0e1877d11ea 0x120445c82bd0fe2 0x1f445b806908fe)) (q (w 0x112471b40b78022 0x216451b88830d22 0x28ec27380b71e66 0x22dc15e87f10c56) (w 0x1a400888b900fa 0x2041f5841c80d3 0x1fa203ec7311006 0x1f400587fb1a9a)))) (q (q (q (w 0x146446d40b7857a 0x345c3ae88d903b2 0x2ee04589010f96 0x281c43b84371615) (w 0x3a6c6858e2c819b 0x2bd458c8069019a 0x24043e2899f0f96 0x3e7205dc0bb0116)) (q (w 0x1f144cf80bb0eba 0x200a05dc08b1202 0x4841fa8be913aa 0x18ac4c186110096) (w 0x117c685813e819b 0x1f5a06fc1a9019a 0x265402540e38216 0x3d443ad804b1a86))) (q (q (w 0x396c0d4898301be 0x1a43ae80bb0c56 0xfac178898281bf 0x139c3fd86910e2a) (w 0x3c9c4a986490b42 0x37c6468b2f1ea2 0xaf4034862b0eba 0x3d61ff8ca281bf)) (q (w 0x2ea08fc44d00aa 0x37c22680551946 0x165c62f8b748243 0x1824200881503ce) (w 0x154034862b0242 0x48605d80df089a 0x3d4405b848f0199 0x1a4315811f0242)))))) (q (q (q (q (q (w 0x2ec205bc0df0176 0x19643108541192a 0x1f4004825e819b 0x21a43f5859080fb) (w 0x11dc307819c823f 0x37c315811f00fa 0x2dc06b80cd0096 0x21a203ec0690176)) (q (w 0x29ac4e18c4f1642 0x11dc06840cd857a 0x35c03e83ff019a 0x3a6c03486590c4a) (w 0xd4a03ec0df016e 0x1f4066cbe11d36 0x34605b865900d2 0x350c43887f30b21))) (q (q (w 0x47e025810b0fae 0xb541038ed10abd 0x107c64b82a50546 0x3a4c1868bb103be) (w 0x2f8403c84a1094a 0x1e6127875b0cb2 0x194252811909b5 0x79c5d885e10bda)) (q (w 0x15403c8609102a 0x1f43ad80d1023e 0x2dc32c8e9b0c42 0x2ec034862b01be) (w 0x1e4304881480cb 0x8a44ee88db0aca 0x1d6c032862b10ea 0x1caa03cc0690176)))) (q (q (q (w 0x236c0d485711302 0xaf431580790eba 0x1a405d875b00ca 0x1f637781f680f3) (w 0x6a432c8a2708ce 0x42c3eb8d43118a 0x1d6c025807900aa 0x1943fb80bb00d2)) (q (w 0x8a474d88da80f3 0x1e60328079191a 0x26c25889550e6d 0x15c46758b5f0c9e) (w 0x1d7439888db0102 0x1fdc03c80cf1112 0x196034862b00ca 0x79c5c485791079))) (q (q (w 0x39345488c3e80d3 0xd8c23c845680f3 0x2ee0328026816f 0x12343cd840d061d) (w 0xe1401d81af0ec6 0x2a8c33d403b822a 0x96446f82a70076 0x2fcc0bf8f1d191e)) (q (w 0x1eec3b78a050f42 0x1fdc46e86150f6a 0xee05d847711b6 0x108a067c0bb11b9) (w 0x28146a940d18102 0x26d471288de81bf 0x25e40d6803b08ce 0x6cc514403b819e))))) (q (q (q (q (w 0x1c00581b68233 0x2e1608f78800f 0x1ecc487813305c5 0x6ca08fc7bf0cf2) (w 0x1b8432d41218906 0x22fc1f78cd48257 0x4de608853a8267 0x25c40a3cf1d1119)) (q (w 0x37bc448828310d2 0x51e32c814682df 0x3920bac011004d 0x9c05d85271e3a) (w 0x3966ae88690c42 0x5bc313417d8caa 0x5f40a3889082df 0x2ea0a3c86901ca))) (q (q (w 0x5bc30f81471b4e 0x18ac7a840e581ca 0x14020a3c0270eba 0xd0c1db842705f6) (w 0x6a44428cdf13b6 0x4444187eb1102 0x1f144cf8b190ae2 0x240c3e586ef1a06)) (q (w 0xaf40728853111a 0xfdc34c416f804e 0x1fac2138885076e 0x240c3e586ef1a06) (w 0x3944298973111a 0xd0c0138147057a 0x267c4428cdf1b02 0x1f4433c88090f8a)))) (q (q (q (w 0x214c4b9888d1206 0x5f60a3802701ca 0x5f40c5c4f506f9 0x1f4433c880902de) (w 0x220c4b9888d1206 0x39442980270022 0x223429f8147828e 0x2c120b7c973004e)) (q (w 0x2224072862b01ae 0x64206bc02702de 0x3962738a1f0736 0x15743d883c91c55) (w 0x94c549416f8ac2 0x12146bc8b2282fb 0x1ed44e18dfe8323 0x67602588d50c26))) (q (q (w 0x337c5bb805905e9 0x235430987b3133e 0x1fd40ce81af0096 0x264c0c88a710052) (w 0x230c30987b51386 0x64602588d50ae2 0x32020cec08b1201 0x1dcc086859d00ea)) (q (w 0x1c1425f82e105c6 0x1efc33c87b3133e 0xaa43da8a0504b6 0x1b9412041ab9132) (w 0x6ae0d5898e8363 0x4e403a8107007d 0x96c1468773043a 0x1c4c38886ef0e0a)))))))) (q (q (q (q (q (q (q (w 0x6ac260403f8552 0x86412287650142 0xfc17182e11ba6 0x95c324864b13c6) (w 0xaa4144804b11aa 0x41e6db832c8143 0x6ae025866311a9 0x76627383b50ee1)) (q (w 0x1ecc17989cb116d 0x18543e38ab905ee 0x235427485671336 0x1ce20ffc8d10096) (w 0x12c4166420787f2 0x8860508898842b 0x18a114c4f316c9 0x23441538c3502be))) (q (q (w 0x267c33c8c1505c6 0x55430a87b30f7e 0x153438b84db11a6 0x235410a83a311ae) (w 0x16645a5422f8096 0xa9c3218565174a 0x8f6279804b11aa 0xa3c44c8733009d)) (q (w 0x8d40d2815301ce 0x85426b823d05c2 0x15341f183df07a6 0x1efc33c87b50e0a) (w 0x305446881ab11ae 0x234c30a87b3133e 0x12c46a822f07ce 0x13c1158220809f)))) (q (q (q (w 0x6ac46b8c1511a2 0x234c30a87b3133e 0x12c46a822f07ce 0x18543d9890f1b52) (w 0x13e02588d5110e 0x190c26d85651299 0x280417382a702aa 0x19e411f84a3042a)) (q (w 0x18543dd87bf0f42 0x235410a871711a6 0x75c46b41538096 0x1fd4027887302a6) (w 0x13e02588d5116e 0x85445b871708c5 0x8be3068812834b 0x8bc31b892b10b9))) (q (q (w 0x1624279891d0b0e 0x230c60a82d711a2 0x6ac46b8215164e 0x18543d9890f133e) (w 0x12c46a888711a6 0xb740a18b8e845f 0x23443218d6f0e66 0x153410a82d7182a)) (q (w 0x1ecc4cf81ab11ae 0x8bc02588d50c2a 0x22dc02781a511a6 0x6ac0a988d6809f) (w 0x14a429888d310e6 0x235a027c8b7009e 0x12c46a88d30cc6 0x3ecc2f3883a82a7))))) (q (q (q (q (w 0x79c2c9422f8282 0x5a438e822f171e 0x8542c2806f0406 0x1be0d0853104a2) (w 0x190a0b4c5310f85 0x1be251816900de 0xf8c0a08b991d61 0x1bc3998b8f0616)) (q (w 0x6842988251042a 0x1664637884a80df 0x1be03782208283 0x27340c3817f1ab5) (w 0x12c46a86150f76 0x6140218b7482d3 0x13cc0be81e71a4a 0x234c4ce8b3911a2))) (q (q (w 0x1ed43b7816910e6 0x54c03788730c2a 0x22dc02588d511a6 0x20343d54043809e) (w 0x23440178a6b153a 0xbe02588d50fea 0xbc037c1a719f5 0x1ed43b789c3190e)) (q (w 0x12c02788d50c2a 0x22dc38b88d70a52 0x2352017c043042a 0x234c021c04b1346) (w 0xbe01788cf034a 0x3efc4e18297078d 0x3934318404f8f6a 0x1efc02789c30cf2)))) (q (q (q (w 0x3894110404f8f6a 0x54e46983a311ae 0xde4060810d0231 0x1ccc171825b023e) (w 0x19e43da8a05054e 0x1ecc48782670f7e 0x57417e86c28233 0x96c08f80c100e6)) (q (w 0x1ed4502876f05c6 0x243c13387bf0cf2 0xc34211411f8f66 0x4a2022c045012a) (w 0x2dac22288cf0662 0x30d40228c4713e2 0x99c44c809b0232 0x8543fa80a11ae6))) (q (q (w 0x15342e88263005e 0x235c48787b5140a 0x305446888b70356 0x54c30a87b3133e) (w 0x19ea08cc04b11aa 0x8fc610817f067e 0x20c022885c8253 0x9744688347186a)) (q (w 0xaec274830303de 0x2c5c6ee8ab90a12 0x28143b78d730fea 0xbc45486150f6a) (w 0x190c2b2804b11aa 0x30544684083916e 0x221c127818d11a6 0x21cc3d9899f0232)))))) (q (q (q (q (q (w 0x273432185650252 0x1ed43b787bb0f42 0x22a471288d30c2a 0x15340418179005e) (w 0x28444c88d7116e 0x2daa041c04b11aa 0x1b644618c05012e 0x221c10a84e70b42)) (q (w 0x3894469854d0232 0x18543dd8933116e 0x12c46a802f1152 0x28444c80830592) (w 0x3b041de409791ae 0x31c40f3854309aa 0x161c27989230cea 0x25c46781ff049e))) (q (q (w 0x234c04182a70e66 0x22dc46b854d1c4a 0xbc0258119110e 0x18ca017c0a11132) (w 0x270c3fa82bd009e 0x12c46a86150f6a 0x30940d7402f805e 0x2b1c6f684130712)) (q (w 0x10346f68686809f 0x24427f825c8107 0x6440a94097869a 0x36043454119805e) (w 0x6cc361815d05ce 0x264c6bd899f0fea 0x1ecc487892b151a 0x28143df867903e6)))) (q (q (q (w 0x54c46186170f6a 0x4a6017804b11aa 0x5763fa857305f9 0x1dbc61c8d810686) (w 0x2a344c98d7b133e 0x1ecc4878267014e 0x28143df867903e6 0xbc46186170f6a)) (q (w 0x12c46a81530252 0x30c0ae86c282d3 0x29c0f9812902d2 0x28143b782671256) (w 0x19e46bd87b3121e 0x185c3da89930f7e 0x235401781531186 0x14c445441298096))) (q (q (w 0x2242728a1b0d6a 0x29242808599119e 0x2e940078ee31cbe 0x332c2b9830710e6) (w 0x29c43fa80391afa 0x35ec3dd872d0ede 0x1ed44c987bf0cf2 0xbc0a988c30c2e)) (q (w 0x4a4443804b11aa 0x35cc3438224801f 0x281408c8a710fea 0x264c3df86791af6) (w 0xbc46186170f6a 0x3e007804b11aa 0x466467804302a5 0x2612094cdd305cd))))) (q (q (q (q (w 0x23540a985d11096 0x150c0a0415d8096 0x17442c484e11406 0x1fd40fb88d7084a) (w 0x6b405088990f6e 0x27ac0ae8265030e 0x99c04d8d63119e 0x54c30a87b3121e)) (q (w 0x854007804b11aa 0x22435a86868143 0x1c0c7718a490cd6 0x3dc4548141860a) (w 0x1dbc00782150fea 0x1eec39687b51326 0x12c46a802f0c2a 0x57402188ce82bb))) (q (q (w 0x7cc61280a110e6 0x28143db87f503ee 0x18543df86790f6a 0x12c46a8153005e) (w 0x1dbc6b981408087 0x1cb43da8a051326 0x1fd4050c6150f76 0xbc02588d51152)) (q (w 0x1ed45028c2482bb 0x23540ae81698c2a 0x5761d1802f0096 0x235430a82bb13c9) (w 0x55c3c041918096 0x267c2128cdf0322 0x23540a986150f66 0x20a0a9c00f0096)))) (q (q (q (w 0x21745778ee30712 0x27ac47f80b307d6 0x281400782150fea 0x235401786150f6a) (w 0xe8c02188870096 0x3e08c815302ba 0xbe30284fd1491 0xa32021c4eb0651)) (q (w 0x167416f81b303d6 0x2df47618ac28097 0x340c05640838166 0x11aa056c2bb018e) (w 0x13dc5d34119840e 0x55e2bd81ae82a7 0x323c12c811300e1 0x2da2089c17f1aca))) (q (q (w 0xd8c400415d8b3e 0x154450419186ce 0x3bc34c8936834b 0x4419c8a3a8357) (w 0x9a0f5ca370032 0x7ae0f581ff8c56 0x22f40088f1d10dd 0x7ac4b980190022)) (q (w 0x19400c41eb83fe 0x7ae0ff81eb040f 0x8e01181bb0175 0x6a464683dd18b2) (w 0x6ee1ff833d0ba2 0x4fc0d48c8d0045 0x1964066402383d6 0x3340dd8022819b))))))) (q (q (q (q (q (q (w 0x3832011c1eb049e 0x317c07940cd8cbe 0x33440383570b2e 0x3c127861101ba) (w 0x2ec2b885d10c56 0xce405d40238046 0x22a011c023019b 0x21e44ee856506ae)) (q (w 0x8c06680bb12e6 0x25cc1be81a88047 0x37627b817c819b 0x37469282490309) (w 0x8e011802681e7 0x189a034cc5f00d1 0x7ac0118f95017a 0x189c2998940817b))) (q (q (w 0x8c16581eb017a 0x4fe2478d38817b 0x18409f8c9719d5 0xa040f589a505a6) (w 0xa0430180bd0046 0xb2c12781eb017a 0x7ac011875b0046 0x2f62008ca28047)) (q (w 0xf60f3803d0191 0x17241cb85bb0b2d 0x2f40f384f70046 0x326277891d18be) (w 0x3adc030814309b5 0x54c7878eab0722 0xf4064883d18e2 0x328c27b81e709de)))) (q (q (q (w 0x36d4374403d817a 0x100427b81490046 0xf601e829b1946 0x312c279839d040d) (w 0x2e2408e8068817b 0x2f4200839d15ce 0x29c213403d807a 0x5b4747856280d3)) (q (w 0x9c2858064817b 0x147405e851e8193 0x16e432c85270b06 0x3c7445e40bd89e6) (w 0x26406488b9017a 0x9c008803d10de 0x192468388bc8133 0x61c746859919f6))) (q (q (w 0x1fc4279852f0476 0x9c008803d0132 0x9c032802301ae 0x266065876c807b) (w 0x22ec0dc85191179 0x5d40138973007a 0xf32064c39d017b 0xb7414f40cb807a)) (q (w 0xaa09fc2530046 0xae297813f00be 0x16c0b8818704c9 0x35c20e8c970056) (w 0x1f6437d8ead0a5e 0x18c41538a6b08ee 0x270c06480190116 0x25cc0dc86490fae))))) (q (q (q (q (w 0xae011803d017a 0x8b40cd81e102e1 0xa9c297802b0c1a 0x32400c808b0c62) (w 0x6e432487d71386 0x8e011803d12e6 0x162c0408e3b0f05 0x29ac23b802309ca)) (q (w 0x270c00780c90032 0x6e406586490fae 0x6601e80bd12e6 0x2f400c818b0ad5) (w 0x8e78d80bc8033 0xbdc43b8c8b0845 0x18bc23b8a950e3e 0x2c6437789c31c32))) (q (q (w 0xae20287d90fae 0x21c446480991671 0x191c7068c31118e 0x334015c00f0056) (w 0x25cc0dc80270032 0x266011803d017a 0x3264b985170351 0x25cc0dc802b004d)) (q (w 0x18240648023007a 0x6604c80bd0032 0xf400c808b004d 0x8e23480198176) (w 0xae00780e31a85 0x325c22f840900c5 0x1004675848f0786 0x15405d802b1d5a)))) (q (q (q (w 0xae01180270032 0x42c34980c1141d 0x1543f9885b0f06 0x9c00c82bd0c56) (w 0xafc2cc80d4807b 0xadc01e81a9065e 0xce4756852f01ae 0xac00c80550176)) (q (w 0x25cc03240238046 0x347c011c023004e 0x6402a80270022 0x99c06087308057) (w 0xf419c8146807b 0x1c4437c82af05c6 0x9c00c80550216 0x6475688588033))) (q (q (w 0x4401187f10176 0x71a008c02b004e 0x35fc17389e31bc2 0x154200cc7130fb2) (w 0x5aa011c553027a 0x1e62013c1e505a6 0x251c471402b849a 0x28c201ec01111d6)) (q (w 0x8cc5e340558022 0x1b6a032c7b50a16 0x2f9c43e409989d6 0x2ee00888eb1146) (w 0x150a05ec0110a79 0x4443240c18022 0x32e00888be8193 0x22c2066c0111195)))))) (q (q (q (q (q (w 0x4447540d58022 0x38e00888e681af 0x238a085c011111d 0x443fe413d8022) (w 0x50e008887a827f 0x3cba0a3c011050d 0x4478c416b8022 0x5f60088f2a82eb)) (q (w 0x17ba0c5c01115b1 0x4455d41a98022 0x6ee00887ae8373 0x31120e3c01112bd) (w 0x4400141e18022 0x4ce00881328007 0x2b4a09bc011026d 0x9f413b40118022))) (q (q (w 0x37445bf41e58166 0x68412885cb0392 0x7ae238800e8393 0x7920ffc46d001d) (w 0x7220a8ce9f02a2 0x4fa0e4c0210a62 0x13d41e041e59496 0x8562558d00840f)) (q (w 0xb42110c6f5027d 0x13cc5dd422d89e6 0x6f61ff81bc845f 0x632119c24f0b09) (w 0x343a7418d84a6 0x8d60048514801b 0x35a05bc3ef016d 0x195c421423d8c02)))) (q (q (q (w 0x34e1f780d28487 0x5ea122ce1905f9 0xe2435a4007800e 0x926200800e82f7) (w 0x3a12fc403001d 0xdcc007426986e2 0x9c6247800e84df 0x3a13fc493001d)) (q (w 0x131400742818986 0xa16263800e8507 0x3a143c499001d 0x3ec00740fd81fa) (w 0xa56237800e81f7 0xdd2007c473001d 0x111c0804297888e 0x6f626481bc8203))) (q (q (w 0x8ca019c03302f5 0xf8c1ef8d130e66 0x36fa0bdc02106b2 0x90a14cca2315ee) (w 0x27ec31d429f8492 0xe1c2ee416382c6 0xe0c33742a18bb2 0x1ed44c983ad1afa)) (q (w 0x372c2d642a38c26 0x2e7445e42a589da 0x4f42b380e2855f 0xab407783428573) (w 0x7ba15fc28d0526 0x3e2c14a42cb8cb6 0x3a166cc1d1782 0x104a0a5c1ff0296))))) (q (q (q (q (w 0x28440d784ff0862 0x1922168c08f184a 0x3843a142d58cc2 0x5c60d0817081c3) (w 0xbd216bc2a90349 0x7440d786510972 0xa3407780ed0a8e 0x7842b442d9851e)) (q (w 0x32c1f781a50552 0x1f6416c42dd8286 0x199c38442d98e0e 0x30bc34c854b0a92) (w 0x12c414a42df87de 0xf8414184de85cb 0xbc625181a885d7 0x69415382df05b1))) (q (q (w 0x15b42b78e250c7a 0x15940d4865704fe 0x32c23b813d027e 0x12d407f42d985e2) (w 0xb7e1f7898a81ff 0x2a92178c1150d0d 0x6a60d4856505b2 0x300c19e8eb109b9)) (q (w 0x9ee14d827a85b3 0x9d660d8f0104e9 0xa6e23b8d8304fd 0x11f407680e1081d) (w 0x2e605c8b7c81c3 0x3a0d4c1a90571 0xa0c0ff42b981f6 0x9bc2ad42f384de)))) (q (q (q (w 0x169458e8d8085f7 0x29c00142fd87aa 0x78c11640a98152 0xc6c21941e380c2) (w 0x2c44bb8440845b 0x1645bb83428613 0x9a4024430f933e 0x12c40ff43198ab6)) (q (w 0x13cc2e182fa8647 0x65e2d3819685f7 0x2d2a193cb4f019d 0x63c1bd433389ea) (w 0x3ec3e043398b6a 0x9be13781fe867f 0x2a1a1a9ccc50841 0x83c0ff8295127e))) (q (q (w 0xd4a107c63b0c7e 0xa1c1248c350236 0xa1e14788968237 0x33417b8cbf038d) (w 0x6a427689bf1a1a 0xd5606a85a90a8a 0x11dc2a281a913f9 0x9fc25180cb07de)) (q (w 0x1db4503435781aa 0xfbc2a281a90e8a 0x13b413f84a30196 0x195c1f387d50286) (w 0xd5e1ab8b6f0b1a 0xd6e0fd8ec11389 0xd8e29585550285 0x2dbc2c686571689))))))))) (q (q (q (q (q (q (q (q (w 0x17ec12382dc86cb 0x8a123c58d0cae 0x91c2cc85c1025e 0x6a409f8363184e) (w 0x1bac34c8789034a 0xfbc2a281e10e8a 0x9fc2518b6f0196 0x4be1b28357019e)) (q (w 0x2e2c123c4b11c41 0xb76097865706aa 0x2dc420e81270c85 0x10721abc5930092) (w 0xe4c26743638492 0xd8c64b800f052a 0x56c34543658492 0xb84171837902b7))) (q (q (w 0x8b21b3c2a70e66 0x88c16d422d897a 0x84413b81c5029a 0xbdc3d5414d8332) (w 0x34d20e2c3ff0832 0x3340528dbd0492 0x346c0a1421199ba 0x9de0a583628447)) (q (w 0x350c4638c151191 0x18743d9899f05b7 0xda61d0823286c7 0xdc61248b310895) (w 0x9240a582cd0831 0x13340268100859b 0x2bac220410183b6 0x3c60e829486e7)))) (q (q (q (w 0xde626a881886eb 0x4b46fe814916f9 0xde414b81e302be 0x924166841c8293) (w 0x5660ac815a82bf 0xb8a0adcd4310b5 0x3320acc2e102b2 0x78e08580c91a8e)) (q (w 0xa04166cc970529 0xde612484a319ba 0x24fc6988cc3001d 0x924251873306ca) (w 0xdee267829486cb 0x92415c80fb198a 0x7fc64b83528573 0x128c32584b1052a))) (q (q (w 0x185c3d9899f0492 0xdf615387c686a7 0x20420c8e0f0c86 0xd8c1c1c3ff19ba) (w 0x9121c2c3530946 0x65c6b98267013a 0x264432488850976 0x15940ad8d431d76)) (q (w 0x128c61a86430206 0x28143b7838506a6 0x1ecc487899f0f6a 0x278c0ac43858c2e) (w 0x47a1c4c15b1d76 0x221401c80370ae6 0x267c4ac8d430712 0x1efc33c87b3121e))))) (q (q (q (q (w 0x185c3de86b11e4a 0xe0c1a98385054e 0x2045fd43538946 0x49415c8211034a) (w 0x84608584a3186a 0x56406283031235 0x84415382e304b6 0x4f407180d5027e)) (q (w 0x1c4c3ec822d182a 0x36f4502872d0d7a 0x1be437e86ff0df6 0x354066892b014a) (w 0x31608580e30192 0xf6c67184511ecd 0x38c09e880703c2 0x1c441b38b6c8423))) (q (q (w 0x37844f18a05061a 0x190c153895304b6 0x324085813f1c1e 0xffc20c808101c6) (w 0xd4c0628cdd06f2 0x92410740c58946 0xcb404e8346845b 0x231c6b882671802)) (q (w 0x350c0ad84bb110a 0x192c4f184b1045a 0x28144cf890f12de 0xd4e30b87b50f66) (w 0x8b21b3c3ff0485 0x3340f180a51a3a 0xd9c1a9810b0192 0x128c06287590cae)))) (q (q (q (w 0x34d464b8374814b 0x31625182490832 0x26e414a41e386c6 0x92469a8c97045b) (w 0x13ba1a9c99f0946 0x32f21bacc971c26 0x47a1bcc3751a86 0x35cc72582a91502)) (q (w 0x56c6a18885112e 0xde44ac864912de 0x1ed450281e30946 0x1efc33c890f133e) (w 0x47e30a87b306a6 0x94c1ab8d210c85 0xe647ce415b8e66 0xde612b83538c96))) (q (q (w 0xaa444d89f1113d 0x192c2588b270f8e 0xde41ba84b30fb2 0x29408f8cdd0102) (w 0xdd416b825a823f 0x4f41248d350102 0x28143ec8c151a86 0x32449586f90df6)) (q (w 0xd4c648817485af 0xbdc10a83ff02b6 0x2c9c0674353997e 0x254c32589f10962) (w 0xd4c1ba81a50552 0xb5c0668cdd192e 0x47c08580c901c6 0x317208fc0a50946)))))) (q (q (q (q (q (w 0xf9c0a284e30246 0x128c052811f0cae 0x33144dc81fe814b 0x128c16d82490832) (w 0x47e30a87b3133e 0x328a0a2c26918e1 0x5146a182d78896 0x11461a89050e66)) (q (w 0x331c0ff42db8946 0x225a1c1c24906a7 0xe0c6a188850026 0x128c16d864b0962) (w 0x1ed408f80a5017e 0x18543d9890f133e 0x267c5a48f9c823f 0xb6e08f86150f66))) (q (q (w 0x2dac0408a0b02e9 0xb6c08f8cbf05ee 0xb5c24e41758946 0x32fc04a8175186a) (w 0x128c08f842516d6 0x574054411f814a 0x1f6c3d080d505fa 0x33427880e3182a)) (q (w 0x1bec13387d70352 0x38c09e8c150fb2 0x1f6458c81a9038a 0x576071813d182a) (w 0x96c0bac10d05c5 0x1bbc33c80a70126 0x1f643ef8be909d6 0x5146a184b51c76)))) (q (q (q (w 0x30d448282a70e66 0x4fc05f8405008a 0x332022c10b0946 0x52a022c04501ea) (w 0x204662825b1a92 0x24e2518d350832 0x29c0028e151aed 0x13ac37786fb0f42)) (q (w 0x1f643ed8be9169e 0x350c4f684b51c76 0x25d404983eb0492 0x69415480e3027e) (w 0x128c085815d008a 0x30d2049c11f014a 0x32fc04a81c5893a 0x11404980cd16d6))) (q (q (w 0x128c08f810b02ba 0x267c5a14045814a 0x27ec1be86448127 0x2a9208fc081012a) (w 0x128c08f84231c1e 0xeea08fc045014a 0x6442d7831b199a 0x3b408281cf02aa)) (q (w 0x1dcc14682e31b96 0x1c1433c80a704ca 0x1f6c3ef8be90df6 0x350c25a87d90fae) (w 0xadc12140ed8552 0x35409e81a501da 0xa7c08f813f0216 0x1143ac86571c4a))))) (q (q (q (q (w 0x11605280bf0946 0xc4c5e083231a31 0x4043d9805f133e 0x94c30b804d1bf6) (w 0xd5c321820d0406 0x27a420c80950e66 0x11405284a31a6a 0x1341b18248809b)) (q (w 0x17e1b1815e809b 0x3ba2026c4a3009a 0x3b611589e90c6e 0x20404a837d1869) (w 0x1341b884a31a6a 0x2d34002404d814a 0x1a6410d842b0852 0x4fc0f08d1b129e))) (q (q (w 0x1f5c27887870fb2 0x99c053813d182a 0x305454d87d90df6 0x334071813d100e) (w 0x1baa08fc04d0216 0x13dc12d8e990126 0x30d414882a90402 0x3b40408095034a)) (q (w 0x11405284a31a6a 0x14c4079816a8127 0x33c4ff83150a42 0x12d44f68b4f030e) (w 0x24c30483eb0492 0x33407180450946 0x13608f804d0216 0xa042e4837703fd)))) (q (q (q (w 0x1ccc0ed8101053a 0x112049c04904a6 0x3c2208fc04d06f2 0xa0459382950f62) (w 0x15842ae8ea7052e 0x3b448284f703ba 0x25410a804907fe 0x57a0aec4a316d6)) (q (w 0x574049811f0422 0x85465f809505ee 0x128c02683ff16d6 0x138a026c045014a) (w 0x13432b83e702c6 0x11625180a5008a 0x924026cd430895 0xd9415c8c348127))) (q (q (w 0x2312052c22b0946 0x8a475d8d431346 0x184c3d9899f008a 0x29402681e3014a) (w 0x78c30987b3133e 0x331408d837a809b 0x296251812504ee 0x4742108cc5001d)) (q (w 0x133c166411b824e 0x241431d830d0842 0x128c052811b16da 0x350c5058896814b) (w 0x46e30987b3133e 0x1360f1804d014a 0x128c02680810839 0x184c3d9899f0126))))))) (q (q (q (q (q (q (w 0x24e1b48642809b 0x18416981a31ef5 0x34d41c182850506 0x128c0268045049e) (w 0x49627a8b64823f 0x95c70681cb1191 0x18dc63841279ea6 0x182c08f8125024e)) (q (w 0x106466282f7008a 0xd8a08fc4a3009a 0x331408f814b038a 0x128c69a8419012a) (w 0x2bc02e404d809a 0x1361b8804c80bb 0xa6432181450e65 0x399c18f85650352))) (q (q (w 0x49417b80cf0b42 0x38c06a84a30832 0x29406240af819a 0xc33c8cba814b) (w 0x1fc59a83170fbe 0xfd44ff8d43096e 0x38c06a80c9014a 0x2960d282a9019a)) (q (w 0x7843828905102d 0x350c71d87d709ca 0x106404a8cc50296 0x33425180a51a6a) (w 0x11405781a50552 0x3ea456640a5809a 0x78440381cd0aa6 0x6340bb81a9027a)))) (q (q (q (w 0x69c060807b037e 0x3546b580cf0cea 0x12d4306860901c6 0x3a52057c0cd0492) (w 0x19d4060827d0b9a 0x350c3ec87530c1a 0x35ac06740c58492 0x38c06a80af018a)) (q (w 0x2be0228249019a 0x7340bb817904b1 0x1bbc3828199051a 0x2fac3ec87d70286) (w 0x2bc0d282a90c96 0x18243068249096a 0x13407180cd014a 0x325c0ad404d808a))) (q (q (w 0x29620c830b06ea 0x3641ae85590179 0x7fc26d8ca701b6 0x83410483df0506) (w 0x56c1ab80930202 0x2940768095024a 0x34d412887330c86 0x24e25184190616)) (q (w 0x325c2518aeb0529 0x34d4040811b1a6a 0x114049805e814b 0x5da02fc04d0946) (w 0x13dc0ee820b02de 0x17c4918c35120a 0x94405280950522 0x13404984a31a6a))))) (q (q (q (q (w 0x350c116405f808a 0x325c12d86eb133e 0x60c0a640a58102 0x254010827d0522) (w 0x5ac06682a9014a 0x34d4049805f034a 0x128c022804d04a2 0x16c16980b880bf)) (q (w 0x1ec0a3853102e2 0x17a02dc609034e 0x9f40e4407b86e2 0x2960d380f3012b) (w 0x16c4cb80a3019d 0x4fc19d81a9027a 0x1f5c3c380c901c6 0x33a02dc0cd1a86))) (q (q (w 0x30d42b281491cbe 0xbdc18587330c86 0x16c1ba81e70846 0x1346a187d91632) (w 0x17c12484a3008a 0x7b202dc07b019a 0xa3417086df0472 0x1c1433c834704b2)) (q (w 0x1f7c27484eb0dde 0x1fc71d87d90fae 0x16c0d282a90c96 0x12d4071813f0192) (w 0x1ec066805f0492 0x664486817680b7 0x3b244a78143039a 0x6a409e81e1100e)))) (q (q (q (w 0x1e1c3ec8b1901c6 0x2ca40bd407f8fae 0x61c07980dd04fa 0xa642fe84e7062a) (w 0x2c6403f80a5019e 0x1141288d430fb2 0xc9a03fc0e30946 0x16c03f816b012a)) (q (w 0x1ec07180cd096a 0xfac304804d008a 0x9e2026c05f0492 0x128c1ff84190126) (w 0xcd40d2405b99ba 0x136c02fc4b11322 0x128c20c8081069e 0xffc19e866d00b6))) (q (q (w 0x1ee022804d19ba 0x10fa03fc3ff06e5 0x16c03d805f0696 0x19b425184190102) (w 0x337402283ff067a 0x1fc0b5405b809a 0x3dec1698c0302a2 0x7ec0308cdd0346)) (q (w 0x2cc1ff8251067a 0x116022804d00b6 0xaa43a28453050d 0x13625a88971862) (w 0x11471287590c96 0x1ecc4cf87b50e0a 0x78471d405b8c2e 0x31d4324405f819a)))))) (q (q (q (q (q (w 0x267c32584b5118a 0xa7a03dc6170f66 0xa7c02f804500b6 0x11202dc0450eb2) (w 0x3b42022c05b06ce 0x2aaa02dc33f01fa 0x372c002405f8ae6 0x24e275800480ff)) (q (w 0xb92051c0ef0ee5 0x226c3b9864b01ce 0x1ecc4cf87b50e0a 0x166418a89ae814b) (w 0x2ce04b8686815f 0x1a1a05cc42f0191 0x2af454f8685184a 0x1dbc47087fb060a))) (q (q (w 0x185c3da8a051326 0x11431588af117a 0xfbc6c288e0817b 0x2f602288bd017a) (w 0x1854062c97f0f65 0xd0a06dc0bd01b3 0x378426981b319be 0x5a46b980a10602)) (q (w 0x1ed450287f90c56 0x22b430987b3133e 0x11406d88bb017a 0x6ec75187aa817b) (w 0x38c0d480450196 0x7fa05ec0bd027a 0x36e140827f04be 0x4cc2cd80ed86c2)))) (q (q (q (w 0x9fc32140f38f0e 0x46e65684268203 0x16da08fc2ad02b1 0x2a345d7802b8056) (w 0x29d454886a8824b 0x22bc3fd8ac90e5e 0x139c0928648824f 0x36ac6bd89f3024e)) (q (w 0x264c3b788c91566 0x27dc487899f0f6a 0x185c3df86790f66 0x49645788bd060a) (w 0x1e42bf83010f01 0x14c01587911cbe 0x1ecc4cf87b50ede 0xc1430b87bf0cf2))) (q (q (w 0x3ec3998c34828b 0x97c06d829504d2 0x37840a4c28104fe 0x52c1d281448297) (w 0x1cb42a2862b175e 0x1ecc487899f0f76 0x192421288af0c2e 0x267c2a2862b024a)) (q (w 0x223445e86170f66 0x324c5614125808a 0x49c27388db12a2 0x18ac4648d7b13e6) (w 0x53645783050a8a 0x68411781e70465 0xa9c4318c2310f2 0x87c46d82e10106))))) (q (q (q (q (w 0x1eec4e685b50432 0x5142cc87bf0cf2 0x18ac0a684250296 0x1ed44c9876f0a8a) (w 0x1efc33c87b3133e 0x1eec39683a50b32 0x1ecc4cf8649115e 0x2f409288bd0c26)) (q (w 0x4b461a4125808a 0xa4c0aa82a701ce 0x86410e82e705c2 0x49c04084e70056) (w 0x27cc25f87b904fe 0x23245598ebb1af6 0xc144c885450c56 0x1ed438289930ede))) (q (q (w 0x278c32487bf0cf2 0x22f430987b3133e 0x8641d74127915e 0x4d453f412d8c92) (w 0x49c212812d028a 0x19243df86791322 0x184c3d9899f13c6 0x49444f88af117a)) (q (w 0x18ac02280bd0a8a 0x12407d84ee824b 0x49e4a882690e66 0x1ce40538427032d) (w 0x22d41338dcf16ee 0x4b6487899f0fe2 0x24f437b81ad0181 0x196c060c2650e72)))) (q (q (q (w 0x52c1968031024e 0x169c2d285991a5e 0x168445c84f30fe2 0x4c743811e826b) (w 0x29146cb8315032e 0x4b42128135112a 0x1cb44cf890f0cf2 0x1ed43dd87b30f7e)) (q (w 0x22943f885a50c36 0x47e2d088b909e6 0x2eb2093cd2f024d 0x1d5c6498f3f0342) (w 0x3ac147412d89e6 0xe3a075c2ad0556 0xf5c2b983030912 0x109c1b680eb006e))) (q (q (w 0x1cec39a870509d6 0x4d6482831881d7 0x1dbc075805f0555 0x65c09681350206) (w 0x350c093889516ee 0x1ecc3df899f0cf2 0x18ac45a86130f6a 0x1fc42d285990a8a)) (q (w 0x168445c84f3114a 0x1c440f81b281d7 0x1fc402f81590576 0x5166b981b2825b) (w 0x51408b810908b5 0xca4743815906d6 0x19e4096860509d6 0x1dbc502871b0e5a)))))))) (q (q (q (q (q (w 0x184c3da87bb0f7e 0x1cd42d5808310b2 0x52c0cb832d05ea 0x1fc42d385a50a8a) (w 0x220c0938425114a 0x16642d088b909e6 0x21bc0e088588213 0x1fc41568a0102b2)) (q (w 0x13ac1948340825b 0x4b41eb805f0606 0x16840cb832d0b56 0x17e21285a70b4a) (w 0x4b632581390ee5 0x19e4084889500be 0x1dbc382872d133e 0x1ed43dd87b30f7e))) (q (q (w 0x47c44180eb0c26 0xd342d9405f914a 0x1fcc3c083ef0602 0x282075c30505ea) (w 0x13cc69781350206 0x2ddc31587f3118a 0x2ddc44241099bc2 0x29dc455411f9b2e)) (q (w 0x49c03884e509e6 0x4e60f28d431af6 0x4e4075c0eb114d 0x267c3da89930ede) (w 0x184c3df86790f66 0x140209cc04505ea 0xc1c0ea8a490236 0x28444982ab0072)))) (q (q (q (w 0xfb46a18d7b00e2 0x1c144c9876f03ca 0x19e43d9899f0f6a 0x1b7417a86130f7e) (w 0x267c3da876f01d6 0x65c09c86130f66 0x16842cc85450c56 0x28602285a70b4a)) (q (w 0x42409384f31155 0x184c3d9899f1bc2 0x2ddc096889681d7 0x16842cc80a101d6) (w 0x1ecc4cf87b50e0a 0x494022805f0c26 0x2a4461940a1817a 0xc041a681b300e2))) (q (q (w 0xc143c083ef138e 0x19e43da89930ede 0x302075c6150f7e 0x2204487878107de) (w 0x3ac3da87b31156 0x16842cc84250c2a 0xcb4018819705ea 0x177a060c5a50b4e)) (q (w 0x305a084c3d90d16 0x1c4084411b87de 0x4b408b808c825b 0x20c42b811b02b2) (w 0x19e4279812707de 0x1fbc45589930f42 0x3ac3da87bb0f7e 0x1d0417a84250c2a))))) (q (q (q (q (w 0x4345364083849a 0xab415582e308fa 0x19e43da89930236 0x2361f786150f7e) (w 0x1fbc44981398f02 0x20c17a842501d6 0x65c2d085990182 0x109a041c5a70b4a)) (q (w 0x29dc6ab801b010a 0x17542e9823f0692 0x264c3b78129060a 0x19e43dd872d0f6a) (w 0x19f43d9899f0f7e 0x400987ec810b 0x29da000c4250fd6 0x17542e98b3f0086))) (q (q (w 0x1c8c39080848027 0x417380138026 0x1dbc21285a50b42 0x243c3dd872d0f6a) (w 0x1efc33c87bd0d62 0x63d9899f1ba6 0x4ec00082671101 0x267c0a5890f0c96)) (q (w 0x168400940018f66 0x1cb43da876f0b4a 0x248c45540138f76 0xb9c79280128087) (w 0x1efc33c87bd0d62 0x460182510086 0x3784140825f1ba6 0x184c3d9899f0106)))) (w 0x17c05084250b42 0x609280bd008a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139542660542832751),(1,4427569894748198256658),(2,30830043577578349324812292),(3,960730933800335960648701935640),(5,1441220606476812317),(6,382843904430669842),(7,990907380299677786),(8,128658296471663),(10,8892371093253520957593),(12,1891561874496274456),(13,145138219417609),(14,145140366901257),(15,145140367032329),(17,60149798141751235799932432834730622980),(18,5192893617573557370566395716550824),(19,72846562340409222574235817),(20,1531292598487629901),(21,33854018603831621241389086),(22,170427993464851),(23,544989986441961492),(24,3252519),(25,881512443319840370335840141330),(29,126450683060265),(30,9298212921440498843690),(31,11843309647113013018683),(32,208915598581789),(34,2072789),(35,1053925882802642965),(36,13691617436),(37,945881093495041116935261749252),(38,124833176484448724918722651),(39,960744240543708546108982722564),(41,222656339492894),(42,1135035764393836612),(43,25636429871),(44,227054990303311),(45,1085496715363180634),(46,4766938249841203302616547806355607),(48,13825851550),(49,1058472919515340958),(50,933471470952965261770256474116),(51,1270046982769172501),(52,14499586746131264233476),(53,1153060609002922204),(54,1752110268680986670),(55,1085496718383702199),(56,1747458785141817348),(60,175929981460525),(61,1053968771004178523),(62,20737662980),(63,792312455186284004679547502596),(69,15704498285),(70,7971286589880125633021337906954244),(73,30831261062687214155218948),(74,8855477597407708258457),(75,11363739344889084264477),(76,767552748481047005146195918852),(81,172629432950815),(82,113949744991860085335310426),(84,36270984673224759213146135),(85,10256777031044749778962),(86,762655699263944317619381968921),(87,8892371075658582712391),(88,8560329699925943459993),(89,419248481534972314264169962387367631618052),(91,12765628835850292469837),(92,12618257559537230430239),(93,138550948724860),(94,139104328958152),(97,1297054836503805975),(98,25300967531),(99,153933574250518),(100,10201530392),(101,14228062292),(102,14362280022),(103,15436021862),(104,120960574849045),(105,1724930340437008413),(106,13422755912),(107,16912449656),(108,8121098347),(109,139102650974298),(110,129205166981284),(111,27985420329),(112,28413114451216253611106333),(113,16107110512),(114,108202661236107752769912862),(116,732936674438918812053525200932),(118,139102650056779),(121,8458391267370209733472758673530983),(122,129207046414523),(123,1040453574143320233),(124,70729982375910297180004411),(125,102814874558554),(126,102815008776282),(127,12618036867212570697801),(128,139104060145754),(130,351306061917151256),(131,3763487097099135541278),(132,61151302975540049868497496819049398276),(133,12214796342),(135,1261041432714747912),(136,563016479982190621),(137,117277168241966118926098436),(140,1032473126219815916617521676292),(141,186923084324941),(143,1720545496320622623),(144,118781573882037241345441796),(147,9335124487216131694682),(149,218267285938259),(150,64475022554232425082764701673269198852),(151,1139543211707924587),(152,25301065732),(153,15385539386572647751771),(154,76473339799274549836742746),(155,1035927977906888745),(156,534987353890965356783128076429880117673988),(158,15704457322),(159,983045),(160,484618589338174626597261366267676960456708),(161,11275272232),(163,12416516248),(164,1139539912770936922),(165,14094452012226868371487),(167,70126220951342273326072006),(169,130857723322555),(171,14315236411078370099204),(176,14021128846213328314451),(178,1720513612228640892),(179,8892402629447102455981),(180,8120868893),(181,131953878958200),(185,11806880069860931059744),(186,175925887213589),(190,1414232545629274138),(197,1896133098921017429),(198,1058448729051570340),(201,1324114368627277863),(202,1324114369164197927),(203,215511863255070),(206,25503285373),(207,7017978670445036409790575547867140),(210,12483231802),(212,15704457325),(213,3615971711097166585887),(215,1747438439814627332),(216,14315177831297999798312),(217,1769956437951479812),(218,128651250049084),(220,1080992564704575596),(221,109959216537669),(222,127008023158991),(224,118209782292633),(225,116559507521573),(227,116561655300165),(233,28714755538238762545152043),(235,8389599236),(236,8458710699116233602738718129750020),(240,15704457315),(242,14227791877),(245,999920077112557658),(246,1342130966160039973),(247,1783467236833591300),(248,27985420347),(249,21477359661),(250,11216124833512066236456),(251,28186746884),(258,1373639670742876164),(259,127008023060649),(263,9445872498505571516506),(267,9445872508950931939516),(272,5),(273,92367030722667),(274,102762089260012944736223236),(275,66527701794852),(282,382847754197893141),(283,8389599261),(285,68723168034820),(286,1134999473396482146),(288,11216124826914795126824),(290,14500744182779632386066),(291,1153054010523590751),(292,14295916634),(293,8781695141207319666846),(294,224855362748446),(298,13135613073079688339529),(299,3137657),(303,14430134362),(308,129206375243866),(311,8670969634721139122266),(312,14832803930),(314,69823399110542519138967730),(317,529894860848519807301697454235),(319,16980353114),(320,14967038042),(321,14966972506),(322,14966579290),(325,544958097450631176),(330,999920077649428570),(333,1531362976358637588),(336,1657386792661917744),(337,36573511307567041064845342),(338,13209309967487582306351),(341,7971779290015281558481987357081604),(343,1080992567657341012),(344,169328750469161),(351,777453850611649426959425159172),(357,3357681261968605020164),(359,14228742341),(360,841892318023941969199260442628),(362,213880648065054),(364,77379443800615123838017719),(366,115461750911131871293005906),(367,495449841389494357),(372,4169459615997104939049),(373,9445818454209658617946),(374,3320792278522405650501),(376,37480131907816965250654212),(377,1058466872805679194),(378,213860246470686),(380,463920795237392457),(381,1062978720179544154),(388,596757225156486620376194162841),(391,1860202156222226478),(398,4888650045274046785122026651254952),(400,33551639439835496391606276),(402,68725181194244),(405,1080992567657357396),(406,217708537167902),(409,130857454854313),(411,441399498229907481),(412,6912663599),(414,118211594346655),(417,215509513912350),(418,213859440934916),(419,218257487446020),(422,544982289659494429),(424,1085494518219350199),(425,8191345277757145284698),(426,8117468178335555969106),(429,8523364151434969276569),(439,68726725189657),(447,12765570287405265166362),(458,27506124907062259125280772),(467,1085496718316462281),(471,21475319856),(473,1387208752063021110),(474,1720571877149917263),(475,216058464190468),(476,767556375221621368084616118290),(479,1387163117297508421),(483,28110846098317549125206020),(493,7584178250),(515,1135039055815188583),(517,229254751756324),(525,777519436054934214894951039035),(531,216060678782980),(536,213860716535812),(540,24483625881584896529629188),(542,216059739791364),(549,117112149319766),(560,4169387545758078935044),(581,1387237339365720123),(584,382843903960907794),(591,1387225244737634363),(596,140754468823228),(617,66528037527631),(636,1878069770264944722),(643,23892639749),(648,68727597604893),(649,117111143104660),(653,138549740404773),(699,1711436585461522509),(705,9445818464107142906061),(711,187473980850217),(712,8388943876),(721,1400645875143065636),(729,117278939093348055045603332),(736,132507192058014),(743,8781690634857973473449),(755,846779546229661850),(757,9335137999114995482813),(761,231452902391833),(762,138554169589859),(771,28991832146),(785,8818602140153620652183),(794,66527702081604),(813,218259165700100),(817,8389599345),(818,213861655527428),(824,14093816933753324683294),(828,3547457),(832,3252489),(833,3318025),(834,102762089251000796739633156),(835,37480131907816965250711556),(836,562996686625120260),(837,34155032438489284604035076),(840,68726054076420),(842,93695551441268998171713540),(844,28253634642),(845,25636249679),(846,28723396690),(848,68726724976682),(850,3252503),(852,307042983687591149205452980228),(854,61151384105179070044943191091162890268),(856,3514649),(857,6490650871193495840607651783475224),(859,3219739),(861,94911671576630870917103653),(862,3514711),(863,3514715),(864,1603335349118459940),(867,3186983),(869,195719982514212),(870,3547445),(873,66527634874453),(874,3449129),(878,3219755),(886,1058448729051619482),(887,3449141),(891,1324112719359836199),(893,3449143),(896,93695551441271747756089348),(897,7221379717263090432829185857912836),(898,3416379),(901,3547451),(902,441403346722111556),(906,562997785868312580),(909,3416411),(911,1878069771271569412),(918,3481929),(920,8388771844),(921,139101912670395),(924,27985199186),(930,27716763730),(931,3449173),(933,441403347124789316),(937,3449175),(938,8388902916),(943,8781690621113876734121),(944,70729539982847188329472058),(948,2924654),(951,3416421),(952,8458710628695492840857334798581764),(953,21072666650),(959,1751961284318208030),(960,1720424541450518558),(961,138552827101204),(963,3416427),(967,1135035764393869433),(973,169330495225875),(976,3481969),(977,481936843014291526),(982,68726724984868),(987,3449209),(988,544982289659535380),(995,8120664084),(999,1837513183423201352),(1001,175928102060061),(1025,563006583773519876),(1027,131957099790447),(1029,28110846098317550266187780),(1031,2988723862498156331038),(1049,13134626769917887266893),(1055,391859900852396057),(1059,563016479713960013),(1063,8707921675710759395486),(1145,8120975442),(1147,1040449724912754841),(1149,139103053521067),(1151,1040453574143393993),(1153,25502392433),(1155,3375225),(1159,3383607),(1160,66526292402201),(1164,579387977797812130688010534940),(1166,1139541013624758459),(1170,562997787881824281),(1173,170430141227033),(1176,20670750756),(1177,3481959),(1180,66526158225433),(1182,126041954748135061550940215),(1188,68726859587658),(1192,130857655943355),(1198,1603335349118509092),(1201,1085496718383702055),(1202,3285291),(1203,6490633543659907785081425519353874),(1207,2523141),(1210,16106610729),(1211,72846340961481333786484887),(1218,991342),(1219,12766142246207812681802),(1220,229256563744853),(1221,60479716966482),(1222,3383390),(1224,991326),(1225,3416405),(1227,199019188805706),(1228,563003835665784909),(1231,3383679),(1232,3137913),(1233,8121098343),(1236,382851052867125268),(1237,1603328201487360020),(1243,3514709),(1245,8120664105),(1246,1720545496387960887),(1248,14967038126),(1249,3416445),(1250,1040449724174753945),(1252,68727597662268),(1254,3481897),(1256,1531271707766587417),(1260,186922815889413),(1261,227056735150159),(1262,8389492777),(1264,471007293728267009061107150070535707639836),(1265,3129423),(1269,1040453574143320214),(1272,25636511847),(1273,544986138285875268),(1277,139104396091548),(1279,6107619398),(1281,8121073758),(1282,3416373),(1288,169330495225881),(1291,77380144830932569902604464),(1297,196820165517382),(1302,13135613054937746448420),(1314,14094708715207343521847),(1320,633898146455076178234317283486),(1332,169330495422489),(1333,25502392412),(1334,544986138151632916),(1335,169327206801427),(1337,8389599340),(1338,195719647174733),(1339,1603340847549161545),(1341,8523251546600273944726),(1342,20670013476),(1343,21475319840),(1346,27918164071),(1350,170430141227039),(1354,1603410121479520324),(1355,13135216819544397938756),(1357,7382425638),(1359,195720251088973),(1362,139104396083420),(1369,1080981572541087827),(1374,23891632173),(1377,130857387475127),(1378,66527030861909),(1380,544989436686442532),(1382,210014305083486),(1386,1531274456680013892),(1390,1657386792662171689),(1398,169328817545236),(1401,441399497625927721),(1402,3449191),(1407,441399498230013988),(1417,68727597834332),(1420,3449189),(1432,8120918103),(1434,508954592152248393),(1436,195720653922345),(1437,1612349146651091017),(1438,122060220833990),(1440,25300787287),(1441,3129583),(1443,15503868091),(1450,1531274456545697812),(1452,15705358435),(1453,1657393389933281360),(1456,131957100691577),(1462,13758865594),(1463,16980353196),(1467,25636298783),(1472,391859900852396051),(1473,8892402629447102603466),(1476,129205368488123),(1477,210013902397534),(1480,68727597793340),(1490,544997684701659216),(1494,1071985919434211494),(1503,486447589735702601),(1506,20670013481),(1508,27985240146),(1509,126458065084500),(1512,53881573171241),(1513,25703497810),(1514,6577438802),(1518,1612345298024849487),(1526,1657386792661942313),(1529,20669898793),(1537,999917328870596761),(1545,7382458394),(1546,25636511851),(1552,195720318058537),(1554,20670226461),(1555,169330495414301),(1557,12617982821817884336153),(1558,1135017065582338117),(1560,128657222557782),(1561,1603340846676647972),(1564,175929444130848),(1565,56630352240681),(1568,1333126515751460900),(1575,228712848703543),(1582,139104395952316),(1588,76170850031399920573841494),(1595,1540282755445858323),(1597,2580789),(1601,1270064574820999191),(1602,1080990368634101844),(1603,25502392365),(1607,8120508436),(1609,117661368910023),(1612,1085494518957334697),(1617,15772303547),(1619,128656552321223),(1623,28253675602),(1625,1540282755446382662),(1634,13624737989),(1637,1603343595455750185),(1647,25636511791),(1658,93702007797178550087516178),(1665,169328817414163),(1669,8389533799),(1670,59380205240388),(1681,53881573138454),(1685,382851052867125273),(1686,391859901389307929),(1687,9335124487216131694765),(1697,25636331607),(1698,27716706391),(1704,227056064094293),(1707,13135613063733839470612),(1708,486426147178225700),(1709,1333127614860410916),(1714,66527702040617),(1719,1062978720179380399),(1720,210027525103663),(1721,2523181),(1725,1531399801005580317),(1726,1531271707766693965),(1727,21475229725),(1728,210014304919631),(1737,7018411948854286449054533474811925),(1738,229256563843149),(1739,210027525103647),(1744,68725651243028),(1745,68727597604889),(1748,20804984887),(1750,21475860528),(1755,1787985130246438951),(1758,6107619350),(1763,101561870416186148748034056),(1764,229254751756307),(1767,227054990286903),(1769,25635856415),(1772,1396218151280525334),(1773,188022595969046),(1774,195717969240100),(1776,25636331551),(1777,208915598630941),(1782,20669898772),(1784,382851053202513940),(1785,8892402627248079167657),(1788,1720437187243892823),(1793,46734143463449),(1795,210014103592991),(1798,210014103625815),(1802,169332106354748),(1803,1085496718316200105),(1804,23891640325),(1808,1153054010657964233),(1810,16980517051),(1811,1053959968133062742),(1812,1040456323392266441),(1821,6577414231),(1824,1711436585126027349),(1830,21475729453),(1831,20670554148),(1833,126457461932231),(1839,195720318345284),(1841,102265856147493),(1844,4058770141606545367113),(1859,1477242805352472646),(1865,14832804012),(1866,8523224525002509721750),(1868,9335124487216131555484),(1876,1080990368768319574),(1881,131407411994782),(1885,1720507013413077083),(1888,113262516986039),(1890,21475860512),(1896,132507192090782),(1905,544982289659494425),(1907,1711499815500619836),(1908,1139540462862434491),(1911,53881573138470),(1934,8389533737),(1938,18791727109),(1942,1135039059976323196),(1950,1720503715952754772),(1951,1080980471285088340),(1952,1135024768069632083),(1961,131957100691567),(1966,1720513611825987708),(1968,1071986469458526366),(1971,7382777938),(1975,210028196233247),(1998,210022828949734),(2005,1053968769125048378),(2010,1603350193397997645),(2015,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2232427 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac13485571dd1 0x17142e1806101fa 0x9fc27981270027 0x17e21c85dc8087) (w 0x20e356868b0aea 0x182000c0011309 0x1c43564085850a 0x276c1a682f50143)) (q (w 0x3ae37680608183 0x30618283ed0181 0x17142e180850025 0x51c05a8a7a8027) (w 0x170c13a8061138a 0x3ec02440858b8a 0x97c06d829504d2 0x10a024cb6f0502))) (q (q (w 0x94c2f341258502 0x4d403082c901f6 0x4c14282831a5e 0x4e279827f0086) (w 0x31dc021c3450b65 0x1d1c3a984130236 0x1f6406983171632 0x4c6a184b513fe)) (q (w 0x9b207dc3ed027e 0xcb405480310dee 0x267c4878b7719be 0xcc2d9412789d6) (w 0x1d0c393834515aa 0x20fc0938b810eda 0xfb459a813f0216 0x4a627581a50552)))) (q (q (q (w 0x9f474a805d04e5 0x32404881290342 0x3341f68d2d1352 0x9440d282a901aa) (w 0xfb44d480910252 0x33407d81a50552 0x17602280d50196 0x32c06683ed1a1a)) (q (w 0x1a1c3864129808a 0x18ac4d4805d0122 0x69415483ed027e 0x35406580cd01f6) (w 0x4a42b98575008a 0x3ec0d2816b12ea 0x38c06581bb019a 0x402280bd01aa))) (q (q (w 0x46c039804280bb 0xc5c58c87470826 0x12d44ff87d901c2 0x69402e8d431b7a) (w 0x38c09f80bd01f6 0x35406683ed0376 0x10e02280010196 0x264c56a82f10825)) (q (w 0x39a43bd85750ae6 0x33c2d082f91676 0x38c09f862b0086 0x35406683ed0376) (w 0x10e02280010196 0x99202ec91d1711 0x278c66f8de1020e 0x8d2070c99f121e))))) (q (q (q (q (w 0x1bac209811b03e6 0x13ac1f787430e1e 0x37c4039800281f7 0x278c66f8de104ce) (w 0x3ec4cf890f01c2 0x62001c3ef09d6 0xb44345801999be 0x1b344db87d908fa)) (q (w 0x15d42b984bb0972 0x181c34e86990e1a 0x42c0018d0d17aa 0x2b0a001c3ef027e) (w 0x1ce76085c30662 0x1cc02e808502a5 0x3540928003049e 0x11406581bb01c6))) (q (q (w 0x2f428580430002 0x70469580c880bb 0xe1f7800300e7 0x3240e08c4f0215) (w 0x1bbc5e28a690286 0x39c3b987070e0a 0x9fc12f8281052a 0xc0b540858552)) (q (w 0x1740d282a9010a 0x6ec07180d50a16 0x10c00080450196 0x15943b48e5e8007) (w 0x8c47b0405d8b42 0x3f40308253053a 0xa5413782c703be 0x9fc12f80490502)))) (q (q (q (w 0x16841f78f668093 0x174024408589ce 0xa540738c13034a 0x21413f825f0502) (w 0x2f400180cf0b42 0x11406581bb01c6 0x4b2000c0430002 0x8e440740038e7a)) (q (w 0x17647038d811afa 0x264c3d0899f0bae 0x184c3da87bb0f66 0x22f42748ac48087) (w 0x224122404991c2 0x65c17a804f0122 0xfb42d385a516ee 0x35cc3d9899f1326))) (q (q (w 0x184c3da876f140a 0x1760f2832b009f 0x10c042c0d91175 0x10e024833b00ba) (w 0x10c46380d91191 0x38c5e98c148087 0x78406680cb07da 0x1a1a021c043027a)) (q (w 0x15b411280971a86 0x28141f688e10ade 0x264c4ec87b3133e 0x1260d486170f6a) (w 0x16466f8b771231 0x15d42b98097133e 0x28143d983ed0ace 0x1240d486170f6a)))))) (q (q (q (q (q (w 0x1140008043055e 0x389c46440498c56 0x402280430092 0xbfc11a825c8087) (w 0x2a546b9817f1996 0x28144cf8c1510ee 0x2143da87b30ede 0x88c09e40498c2a)) (q (w 0x972024c1b90092 0x1e6c282800d0122 0x21e42b784e902fe 0x176502876f11c2) (w 0x8d2042c4f50a49 0xbdc282825d09d6 0x16645f683d306b2 0x6dc0c38017010a))) (q (q (w 0x15cc11f817f1ab6 0x1742b388770aea 0x1dbc50287a1139a 0xabc30a87b50f76) (w 0xcbc10380490352 0x154402b81d2802f 0x267c31a8abd0aa6 0x1ed43d9876f0f0e)) (q (w 0x238446d8a030c2a 0xa247a98b5901c6 0x3e7407987d68093 0x2d8409e80cf008a) (w 0x402180170092 0x2d840d44049808a 0x15cc2ba82d080bb 0x5c02e8048810b)))) (q (q (q (w 0x5e0008043008a 0x26c5618d231119 0x12c447f89eb07d6 0x3d4c19785990c96) (w 0x261447084e904ae 0x2b0c522888a8093 0x1664258832f1c52 0x243c324864b1f3a)) (q (w 0x36430987b3133e 0x270407b40498092 0x23fa02ec32f0ebe 0x3e407640bd84be) (w 0x201c0f081a507b6 0x10c024813d01c6 0x5e0008045002e 0x236a021cebb0025))) (q (q (w 0x1ed402180499792 0x2acc30b87b3133e 0x22d2021c017008a 0x356a06cc0451662) (w 0x4a076c86f0386 0x11445a88b91662 0x64c132888481e7 0xeda07bc1ad0b9e)) (q (w 0x5fc3cd84270d82 0x281448780f710e2 0x18543da87b30ede 0x14c3678d430fe6) (w 0x13cc0098de1032e 0x169c2d285a10b32 0x1c4502809681ef 0x2ddc02787b505ea))))) (q (q (q (q (w 0x23143fb83ed0c26 0x169c2d285a101ee 0x3cc30987b3133e 0x10c00b80010b42) (w 0xfbc39c4043930a 0xe2c1c68ad481e7 0x27340ca8d5a81ef 0x105207cc17f0f76)) (q (w 0xc1c23c837f00ce 0x65c17a86b70006 0xcec06985a70b4a 0x38c06583ed027e) (w 0x1f643a380cd096a 0x1f6c3d087d70e36 0x1c36381948007 0x5fc6658d7f1ab6))) (q (q (w 0x42c2e78143047e 0xcec0018a8d1856 0x168406785a70b32 0x1bec36a8b1901c6) (w 0x1f643ef86790ea6 0x4c6a180cb019a 0x42d080cf09e6 0x3340718289002e)) (q (w 0x1ce2001c0450086 0x282003c4e707da 0x1d143a186eb184a 0x360417a80070f3a) (w 0x139c70383ed19be 0x17e150805e800f 0x4c067813f000d 0x32c07180171c1a)))) (q (q (q (w 0x34c0414007808a 0x1e843ec87470236 0x15d402f40678fb6 0x8e46bf85d90107) (w 0x12d403380ca8143 0xcec09f80e3019a 0xba46bf808280cf 0x32404a8143047e)) (q (w 0x19c5468c2b0216 0x32c071813f0676 0x1f643a986fb019a 0x1f7c33c87db0f42) (w 0x2f54053809280cf 0x42c133826508c2 0x32041c3ed027e 0x23c4e8809f1bda))) (q (q (w 0x32c0648ddb01a6 0x1f643a986ef0e8e 0x1b3a006c0cd096a 0x6dc0ca801d0d06) (w 0x50c11f817f1ab6 0x1440418263012a 0x1b54071833b00ce 0x12d428587d90df6)) (q (w 0x32c066800d017e 0x11400b80010026 0x10c0668003000e 0x33c273818a801b) (w 0x3341f680b88027 0x4c06540678196 0x1c3ec800d008a 0xe02180cd0006))))))) (q (q (q (q (q (q (w 0x1efc10c8679075d 0x151444f86130ce2 0x1ce2003cb770a16 0x243c6e7826700d2) (w 0x342e78882801b 0x25c038400d9e7e 0x281400683ed009e 0xbd430a87b50f66)) (q (w 0x1c2d285a7032e 0x5c27985990002 0x95c02281e516ee 0x374c2e78172800f) (w 0x4e40cb400d823e 0x243c33c800d0027 0x166430a87b30f7e 0x225c2d385a50fe6))) (q (q (w 0x232445a86151342 0x402284f3000e 0x122003c003002e 0x1c4027400d87da) (w 0x19e43da89931af6 0x169c17a86130f7e 0x2ddc325800d097a 0x321430987b503ca)) (q (w 0x184c3d9899f008a 0x1e4c280071d52 0x3608581270e89 0x14042098089084d) (w 0x35ec03882ab060e 0x1d0c387804387da 0xfb409f800d0eda 0x13ac054400d834a)))) (q (q (q (w 0x340d6816a8093 0xbd40cb80450196 0x38c2d385a516ee 0x1a62e7816a801b) (w 0x5c06784f30002 0x38c2d08599001a 0x1a640248266801b 0xfb403486fb0216)) (q (w 0x13cc06680450196 0x169c067800d0fb2 0x42cc85a10b4a 0x3340718003002e) (w 0x35fc061400d800e 0x6da024c2391872 0x1411f8add09f6 0x19fc361801d0092))) (q (q (w 0x139c27580a7084e 0x2a6c34c82671256 0x1bec36a813f0216 0x19e43ed87a10fb2) (w 0x10a002c6490fbe 0x32cc25e834305ea 0x2542908067062a 0x4fc27985310342)) (q (w 0x2c6406680cb01c6 0x33a021c7530e8e 0x32c1f680431792 0x19e43ec87d7019a) (w 0x261a021c6490fbe 0x40432184bd0752 0x15942ba82a700be 0x2b742ee82e11afe))))) (q (q (q (q (w 0x1c6c09f8143047e 0x19e43ed87a10fae 0x12607186490fbe 0x12402180510141) (w 0x5c000833b000a 0x11406583ed027e 0x19e43ed87a1019a 0x69400686490fbe)) (q (w 0xe00380e30006 0x1617381f505c5 0xac43c817f1881 0x16642a2850b00ba) (w 0x1e00080170006 0x1fec41980790365 0x19e43da876f117a 0x3627386150f7e))) (q (q (w 0xbfc5368087068d 0x1fec006834d08fa 0xcb445e814907de 0x1c46d85b50686) (w 0x1ecc4e6899f0296 0xc00b86150f76 0x2632003c985008a 0x185400387b30972)) (q (w 0x1e00180170292 0x13cc5228ac31119 0x3cc3c0400d865e 0x19242da87b5117a) (w 0x139c30a87b3133e 0x10c6e98a7e8087 0x19242cc800d11b6 0x1efc4cf890f0cf2)))) (q (q (q (w 0x11421286150f66 0x5c0018007113e 0x11e44f040078002 0x42407683ef060e) (w 0x159408183611c32 0x5b42ae8e990ac6 0x2d0c2798525030e 0x1c6c4c9876f0676)) (q (w 0x1eec4e687a10f6a 0x1cf41a186b70512 0x337c2698de105ea 0x18543d9899f0292) (w 0x81c1978007008a 0x3600080170006 0x1aca021c32f1585 0x9940708427013a))) (q (q (w 0x22240798c2504ce 0x243c50285a1190a 0x37841a187bf0cf2 0x134c3d9899f19be) (w 0x18543da876f0a0e 0x18543d9899f0c92 0x3b8c42f4049808a 0x21d43cd81c109fa)) (q (w 0x281407980f9084e 0x1ed43b785070062 0x32141f782630c2a 0x378419683430b42) (w 0x134c3d9899f19be 0x1ecc4cf86490c2a 0x1c00680490c2a 0x5c0018149008a)))))) (q (q (q (q (q (w 0x21fc3f5808c801b 0x378413581971106 0x149404d825f030e 0xcbc27989eb11fe) (w 0x65a018c59913c6 0x365c0094049811a 0x226c2838c851112 0x1ed43b784250062)) (q (w 0x267c4f18cdf121e 0x12c44d186150f66 0x1ecc4cf864b0c92 0x97c05240138c2a) (w 0x3784024403184fe 0x226c2838c850062 0x16642d085a50086 0x1ecc4cf87b50ede))) (q (q (w 0x27aa018c0450c2a 0x1922024c0430c46 0x18543d9899f0062 0xc02280070026) (w 0x1e0068001002e 0x2702006c32f1759 0x27ac00680138b8a 0x10c00980488063)) (q (w 0x97c140843e8027 0x5fc2d182648087 0x340a18187047e 0x16642d080cf040e) (w 0x12e425d86b2801b 0x118461282651422 0x4fc103814302fe 0x1bbc02280cb07de)))) (q (q (q (w 0x1f7c33c87d90df6 0x38c085800d0c92 0x5c00181490002 0x32bc0674049800e) (w 0x3432487d90092 0x5c001814907de 0x11406580e30002 0x5aa006c0070216)) (q (w 0xc2024c59900ba 0x1f640c386fb1b52 0x42c02486491536 0xc5414084448063) (w 0x99c51183ef0136 0x1f6437d8af50d32 0xc406784e713e2 0xc00b810b001a))) (q (q (w 0x11406580e30002 0x3cc021400d800e 0x1f5c57a8a23062a 0x168427386490fb2) (w 0xc0068013019e 0x32c0718001002e 0x3894000c007008a 0x1e29583328007)) (q (w 0x4324800d8b32 0x5e30b87b3133e 0x17ac1f5893d0765 0x18fc31d820f054e) (w 0x243c3da8a050cae 0x13400b827f0f66 0x192432585990962 0x1ed438280010006))))) (q (q (q (q (w 0x5e30b87b3133e 0x3eac03d82a90835 0x192c79e86490006 0x1ed43828a05002e) (w 0x11430b87b3133e 0x3f41428294802f 0x137c1428a508063 0x18ec4fd812305d6)) (q (w 0x12632b827f0c7e 0x221446283ef00c9 0x14ac012404d916a 0x190439983e50b06) (w 0x195c6b7816716de 0x9627985b90b02 0x35c417082a910fd 0x278c08f802b0432))) (q (q (w 0x267c48786790c92 0x9430a87b30f7e 0x5c2a285d10a16 0x9fc035402b8002) (w 0x350c02640518cae 0x1ecc4cf89e300a2 0x1ed4502804512de 0x5c01586150002)) (q (w 0x35c42748670802f 0x388472980428057 0x85a021c28101b6 0x329c21f404d96da) (w 0x97c14080db009a 0x1ce202ec65704fe 0x22ec2d8832d0256 0x278c6f0802b01e6)))) (q (q (q (w 0x1ecc4cf890f0c92 0x18542e8850b0f6a 0x220c369888a8057 0x402e80450056) (w 0x3cf2015c003002e 0x1ed43d9899f01e6 0x9fc021405f8c2a 0x2d6402f40438cae)) (q (w 0x5c021805f808a 0x19c2015c02b0002 0x267c4878de11ae2 0x1ac47d84a880cb) (w 0x16e4279855d0cae 0x401580678b02 0x1434095874480d3 0x378402b8265065a))) (q (q (w 0x243c032864913c6 0x35444444065933e 0x11448380651106 0x10c01585450ba2) (w 0x5e000801700d2 0x117423e80ef0641 0xafc0e7854f033e 0x262c05b85af0b62)) (q (w 0xfb40d2813f096a 0x7446db86b88057 0x2f143b9828d1906 0xaa41338265184e) (w 0x1bac38586bf0056 0x1d14303869d0df2 0x69408583ed0e72 0x3c42d783b88057)))))))) (q (q (q (q (q (q (q (w 0x1dcc0518a690046 0x1c2c3c482a9184e 0x181c34c86f90dd6 0x1741f787390e8a) (w 0xc0d2802b019a 0x32c09f80010a16 0x4f40d4810b008a 0xd52011c01703c2)) (q (w 0x195c1f6898b048e 0x1f5c16e402b825e 0x33402183ef0266 0x8c06780110056) (w 0x114065800103c2 0x17e2011c017027a 0x3542cc83e70a6e 0xae25a80ff0ca2))) (q (q (w 0x2ac0f689650d4d 0xa34015825901e2 0x1f64366818f02fa 0xcdc0d586bd0e0e) (w 0x1a643038eef1a46 0x50c02883ef0d3a 0x38940d282a9026e 0x195c03380cf09ce)) (q (w 0x16042a280450196 0x400b80230216 0x1924006886e802f 0x225415482571376) (w 0x285c291400d808a 0x1241f385e50be2 0x14ac13f86570c76 0x2b1443840238342)))) (q (q (q (w 0x26ec43b40439aca 0x1594153804309d2 0x9fc32b863b18ba 0x367128023001a) (w 0x10e12f8281041d 0x3632b827f001a 0x278c3b982190209 0x1c1c1d782e30c92)) (q (w 0x24e434c87110fae 0x30c444b82a90e72 0x389406c83ef1662 0x1260008017001a) (w 0x1c1439c83950ee5 0x26143da85af0b62 0x22ec44a84e90c2a 0x139439c405d8fe2))) (q (q (w 0x1ed432485991be6 0xfbc30b87b3133e 0x122c274874480cb 0x1ecc50283ef0ec2) (w 0x17403286150f6a 0x3894006804906a2 0x3600b8001008a 0x48c0f582eb06ed)) (q (w 0x2a9462e89fb023a 0x1ecc4cf864b0962 0x432b827f009a 0x8d2024c0030c26) (w 0xa6c20781e905fe 0x6ba026c47716de 0x3402f405d957a 0x10c40d7400d8092))))) (q (q (q (q (w 0x2a7c55e8c270093 0x385c24f889480bf 0x259a012c045004a 0xa3412d807708a6) (w 0x192c39c80790ee6 0x2f2c71288950552 0x28142a280251172 0x1ecc4cf87b50e0a)) (q (w 0x11430b87bf0cf2 0x1ac08d804c804b 0x1361f789930cae 0x19615486bb14f9) (w 0x184c3da804d00a1 0x400b800d004a 0xa0416c8640801b 0x2f42012c27f04be))) (q (q (w 0x2f440a1404d89d2 0x5c066802307da 0x40f080450196 0x4bc32b8043001a) (w 0x340d28001027a 0x262c05781428047 0x12d4274804d0f46 0xfbc0008017019a)) (q (w 0x10e00680450196 0x13418280730285 0x10c1a880d50552 0x32c00b802307de) (w 0x694000813d008a 0x7aa011c00d0006 0x154425880e706c2 0x1c1c3c4898b0ee6)))) (q (q (q (w 0x13b4066818b07da 0x17cc3c44043819e 0xd8460185510192 0x10c06d828104be) (w 0x4409781a90552 0x10e09e80cf09da 0x13609e84ed05bd 0x12c47108bbf01a9)) (q (w 0x33c0088043009a 0x195c00181a50046 0x6a402280cb002e 0x3409e8001025e) (w 0x50c01580508047 0x1f6439c8c3b0ea2 0x195c066818b07da 0x69406784e70b02))) (q (q (w 0x70453480c88057 0x30ec30381430d9a 0xaa4015802507de 0x33c2738003034a) (w 0x32c011858100ce 0x432b8017001a 0x2a7c02e4001808a 0x13a421887388007)) (q (w 0x972001c76f0006 0x13ac006c235005e 0x28144c9811b1ae6 0x23cc00bc6170f6a) (w 0x963518cf48047 0x1992015c1170d0d 0x10e20985b30112 0x11645680471aad)))))) (q (q (q (q (q (w 0x300a023c4770529 0x17c39c404d84be 0x18643da876f140a 0xc022405189d2) (w 0x219c28d8a108007 0x3d0439c40458002 0x430b87b50bea 0x185c3da89c3033a)) (q (w 0x1ac4792813080bb 0x281470b80450f7a 0x11602e86170f6a 0x3c9402281f71181) (w 0x185c3de87b70d62 0x16e40a940458002 0xdbc2b281a900bf 0x32c0648689034a))) (q (q (w 0x4022813f01ae 0x104c1df88f2808b 0x28144c9808f0862 0x220a033c6170f6a) (w 0x216446088b50e2a 0x244443340698fe2 0x1ae00088cd1122 0x214c42380991589)) (q (w 0xbc562407190b6 0x1c40478a110f06 0x28144878041190e 0x185c3da87b31386) (w 0x4022806b0442 0xbe000804500d2 0x32406689250215 0x11401780d70196)))) (q (q (q (w 0x19c0d7402f8002 0x6140d380dc808b 0x16e42798e1702ce 0x1a614080bc80cf) (w 0x2af45aa802b14d1 0x1dbc4c98a05153e 0x23fc45986170f6a 0x23cc1f583ef0502)) (q (w 0x23942fa8867011e 0xa015c0010ffe 0x3904140825f11fe 0xb143b789931386) (w 0x88430b8b910f6a 0xe017802b0116 0x22cc701800710f9 0x41d385b910ce))) (q (q (w 0x368c3f381d68057 0xe01780030056 0xae3f881d71181 0xc92001c0010006) (w 0x32406580d7027e 0x92a001c0010006 0x23dc29480150b82 0xbe0458a72802b)) (q (w 0x1b4c451825f168d 0x14600087ff00a2 0x1ae140825f0881 0x146000805111c9) (w 0x1c630b89890f69 0xbe02e802f00a1 0x1aa2028c52900dd 0x24470a80f703fa))))) (q (q (q (q (w 0x22cc6f8895d1866 0x1dbc4c98a0500a2 0x21f428d86190f6a 0x1ffc2a285d11c2e) (w 0x62418740518002 0x109c33e801d0516 0x281439c879b0cca 0x146c30c87b50f66)) (q (w 0x17600087ff10fa 0xd7c1678b830621 0x14a41f3805d0042 0x13cc00180bf0676) (w 0xbc02888910b72 0x7f428440218002 0xcc11a818104b2 0x104c27580910112))) (q (q (w 0x264c50287390e5a 0x27cc3da87bb0ede 0x844598c2d0c2e 0xc05f88cd1e82) (w 0x8840eb40218002 0x8d2010c0210067 0x377412c838d03fa 0x146c4d58c21145a)) (q (w 0x1a028c00110fa 0x30b402840078b72 0x28144c9876f1166 0x398c72740518002) (w 0x376202ec00700ce 0x97c0358b470136 0x243c502805d00e2 0x1ed402881f10f66)))) (q (q (q (w 0x5401780070c32 0x401580030042 0x35c09f85908043 0xb0c6ac402b8002) (w 0xa2017c17f0afa 0x17611a857b0b1e 0x13ac0c080290469 0x7dc34887550e8e)) (q (w 0xfb406b813f0e62 0x401080cb019a 0x2bfc275805c80cf 0xbe017817f1be2) (w 0x2bcc15a8b470349 0x35c01783eb0c0a 0xbe000801501aa 0x784035847b0e95))) (q (q (w 0x14ac058800712ee 0x406b802f0286 0xc0338015038e 0x23ca001c0210196) (w 0x567a088df09ce 0x3ed40d7843111e5 0x270c643876f0a22 0x217a010c6130f6a)) (q (w 0x139c01484f9008a 0x264c28880210c0a 0x184c3da89c3190e 0x184c3da876f0a0e) (w 0x124453a8416805f 0x19f400f810f03de 0x10c40bf8181068e 0x372435883f104b6))))))) (q (q (q (q (q (q (w 0x102c3b78993140a 0x18543da87bd11e6 0x219c46f808f09ce 0xcec01780010ffe) (w 0xc00a401f8006 0x141c0fb40158002 0x18543da87b70ede 0x560018015005f)) (q (w 0x1344488d970049 0xfbc1f9843d0502 0x1ecc4cf890f0e72 0x109405f86150f6a) (w 0x237c00084e70ffe 0xc01740258002 0xc00f8015004a 0x45c49c801a802b))) (q (q (w 0x19f439e86851b8e 0x1cb43818431006e 0x6043b789930e72 0x2b243da87bb02fe) (w 0x237c273801b8c26 0x17443ff88b3185a 0x321c11a401f8002 0x264c4e187b904aa)) (q (w 0x1ed430284eb0ede 0x22ac18286130036 0x141c010401b8fee 0x184c27387b50ede) (w 0xc00a801f0036 0x16c14a40158ba2 0x23cc1f58ca28037 0x7c438f88951176)))) (q (q (q (w 0x23043f886130f6a 0x540018bcb0002 0x272402d8046802b 0x378c162828104be) (w 0xb0c0c087ac803f 0x3682017c57d004b 0x11616284850122 0x2662023c4e70d21)) (q (w 0x124023404d8906 0x139c0268045027e 0x35c017800101ae 0xc06580cf0002) (w 0xa40064003802a 0x82006c60509d6 0x270c643800d12de 0x185c3da8993140a))) (q (q (w 0x8c0598224801b 0x264c3ff88cd1e82 0x430a87b5140a 0x4c0e08050802b) (w 0x2142b98867002a 0x28146b989930ffe 0xc30a87b511d2 0xa8c3e740158002)) (q (w 0x3045018ba5049a 0x2334027805916ee 0x1e843da89930ffe 0x1ecc4cf8cdf0f76) (w 0x502010c0010c2a 0x22cc0b48a77002e 0x1ffc00a80210026 0x35cc3dd872d1326))))) (q (q (q (q (w 0x23943da876f140a 0xc4748615018a 0x332c0c940138002 0xbd402981af0d9e) (w 0x9946cb89e3184a 0x35cc66f80131122 0x1dbc502899f121e 0x23a430a87b50f66)) (q (w 0x428580030ffe 0x267c0b2400d801a 0x7dc00086150f66 0x1ed43db876f0a0e) (w 0x36001800d0c2a 0x3446086631179 0x10a006c0010006 0x28144c98739077e))) (q (q (w 0x18bc020876f02c2 0x4fc4e185770ae2 0x35c00180e30196 0x2d6a009c001001a) (w 0x561a181970d36 0x91418380890829 0x10f402281210366 0x337c7b78014802f)) (q (w 0x2c643a38017002b 0x240c3d687cb0302 0x1c443ce87d7057a 0x15c4065813f0026) (w 0x3406b800301c6 0x14a418e40038002 0x362dc84f307ce 0x4e08a811704c1)))) (q (q (q (w 0x1ffc35482d5035d 0x2bb200bc0011bc2 0x281400b82bb02ea 0x267c3df86790f6a) (w 0xd1a010c6150f66 0x364c22d86b900ea 0x141412e860509d6 0xdc1c5838d0702)) (q (w 0x8c72680208047 0x1dbc502871b0cf2 0x2ec3da87bf0512 0x1ffc43e851b0c2a) (w 0x25bc0fb40218002 0x8e3da87b7140a 0x144a010c0330041 0x16e404080bb02ce))) (q (q (w 0x13942fa82f7191e 0x21f428d823d044e 0x4010800311d2 0xd02010c02114e6) (w 0x31c00b838b070e 0x110418a88670136 0x2644258843f0612 0x233422582071166)) (q (w 0x267c3588d731682 0x1ecc3de8a050e5a 0x14ac30a87b50f76 0x84001800111d2) (w 0xa65028d72802f 0x35c403080b51121 0x228a017c0010426 0xaa40cd85f501ba)))))) (q (q (q (q (q (w 0x29bc681873902f2 0xbc1a1824507fa 0x219c04d80c70052 0x12c425c83090882) (w 0x1dbc29581bd1322 0x112c0008de1140a 0x243c3588d45119a 0x1ed43d987bd133e)) (q (w 0x5c30a800111d2 0x185401180210006 0x4e00983c6802f 0x141417b89310845) (w 0x1dbc50280030bea 0x428d86150f6a 0xc138856500be 0x323a010c0010176))) (q (q (w 0x89c011c2f701a2 0x9c443e851b0042 0xf1a010c0010006 0x27243e382370012) (w 0x10142be857b057a 0x5c0108a730006 0x15ec50280128013 0x27743da89c90afa)) (q (w 0x21e430a817f057a 0x101400488e90ff6 0x2600080170006 0xe40f98c7b0095) (w 0x1dfc3728241006a 0xebc7b782e30432 0x192432589e3007e 0x1ffc45182a904ae)))) (q (q (q (w 0x170419940218002 0x14ac12482710062 0x6b401080298006 0x6d2017c0170012) (w 0x2401782bd000e 0x2617d884e800f 0x3b9c44f85650062 0x1ed44e181f10c62)) (q (w 0x5c12482710c2a 0x447482bd0006 0x109c0894007800e 0xd0c340801d14de) (w 0x378419681b705ea 0x21f428d8cdf047e 0x2814269833b0ffe 0x267c3dd89cd0f6a))) (q (q (w 0x400386150f66 0x31a200bc0070cc6 0x45668df90962 0x6f4197814e803b) (w 0x13cc6a188cd0896 0x1ecc4cf801d11ca 0x14c400180070c2a 0x1c3318001002e)) (q (w 0x2fc11f8018802f 0x1edc43e851b01d2 0x1ecc4cf87bb139a 0x5c00385d10c2a) (w 0x305447240198002 0x43d9899f003b 0xc5474381b2805f 0x219c7598525015a))))) (q (q (q (q (w 0x22440d081c1067a 0x446684f30ffe 0x3514466844b137a 0x378419683430d4a) (w 0x640178d7319be 0x281426980031166 0x267c3dd872d0f6a 0x1ef435887b3121e)) (q (w 0x400380170c2a 0x663318006802f 0x8c6104017802e 0x1594000887d0006) (w 0x2ce401888e50012 0x1744124887d1e5a 0x1c30a87b50ede 0x4001801704e2))) (q (q (w 0x2a5c17689968013 0x8e00085d111ca 0x228a017c03100c5 0xbc019c00100ca) (w 0x337c5bb80530dc6 0x23346c080230a8a 0x92420288b300d2 0x1e1c3828a050ede)) (q (w 0x18543d9899f0f6a 0xc00b8271000e 0x72011c0010012 0x9ec007401d8002) (w 0x93c5d68c930ac6 0x64c13288910342 0x1b8c01980311d66 0x337c5bb80530d9e)))) (q (q (q (w 0x2814124850b084a 0x13cc2a2890f0e0a 0x1ed43d9899f003a 0xcec0d682710c2a) (w 0xa041a9400f8002 0x41388249119a 0x746c0800e803b 0xc00480230676)) (q (w 0x5c30a87b3133e 0x26ea003c019000e 0x47ae40098566 0x2415886a8801f) (w 0x15fa004c0010ffe 0x5e126879317e6 0x112c13882810035 0x5c5bb8de1119a))) (q (q (w 0x15c2e880091146 0x1b2c1c584e7076a 0x151446f887d0a36 0x267c00784070002) (w 0x1ecc3b78a051266 0x185411e87b50f76 0x1c46f84e70006 0x1c7c43b40098002)) (q (w 0x18546b287b50fd2 0xc202808b16b2 0x442007c009000e 0x267c03681af0582) (w 0x29aa00bc6150f66 0x2a00cc8750076 0x29ac3b882f50362 0x270c643887116ee))))))))) (q (q (q (q (q (w 0xed402b85d101be 0x3dbc0ec400b89ce 0x37c435801f057a 0x24cc0f880190016) (w 0x19e43d9899f0f76 0x321c3b785070f7e 0x1c30a87b51386 0x6633188da8017)) (q (w 0x5fc53580170025 0x342c02b8d9510f2 0xc202800b0032 0x1ecc4cf8a05001e) (w 0x270c643876f0a0e 0x2400386150f6a 0x2e000878e8013 0x46407287010e71))) (q (q (w 0x1eec49987b509ce 0x2ddc30a87b3121e 0x1eec49983b500ae 0x139c30a87b3133e) (w 0xcb432d8738801f 0xed402b87ff1bc2 0x82009c00109ce 0x4c13882810036)) (q (w 0x174400788cd0896 0x1eec49987b50ffe 0x430a87b3133e 0x6b4001800b080e) (w 0x400388df0012 0x18c40fc85028017 0x1fdc0eb400f8afa 0x2722009c00b000e)))) (q (q (q (w 0x5e0ec82c10fa6 0x374c7df82050009 0x3c3df8679002e 0x3654273876f1386) (w 0x1eec49980570f6a 0x1630a87b3133e 0x9a007c5d1035a 0x141c00740179da2)) (q (w 0x4c30a87b50ede 0x3e0058009000e 0x29d408b82cb1015 0x15c45898bc90c62) (w 0x1ed44e18c870ede 0x6400284e70c2a 0x18543da876f0a0e 0x240d6800b001e))) (q (q (w 0x160038003080a 0xf2003c00101ad 0x402a40098002 0x2e0e98b8a8003) (w 0x8640bf81810361 0x19243aa8f6f0efe 0x1c443eb864b1b5a 0x378c0ab400f83e2)) (q (w 0x36b438889c30c62 0x196c1a286e70482 0x99c04d806b07f6 0x1d5403b86fb0302) (w 0xce4398880303ee 0x1c09f810b0056 0x2cf41e289508027 0x3b4400b89c100c2))))) (q (q (q (q (w 0x2a1200bc3ff067a 0x101400b813d0e3e 0x174400781a5019e 0x6a200bc13f000e) (w 0x5c0a189dd01ea 0x3c0d280030026 0x4fc00382bd0ba2 0x3aa009c005019e)) (q (w 0x5e018805b05e6 0x1dec3eb82a50015 0x1c7c4a480090e22 0x4f40088001004a) (w 0x4fc00184050352 0x140678007057a 0x92413880168003 0x139c0d280031c76))) (q (q (w 0x400980cd019e 0x1c15e85d1001e 0x1a52000c005027e 0xfdc37d8af517ba) (w 0x4085880303ee 0x33c2738013019a 0x60028007027e 0x18427a8c99028d)) (q (w 0xd6c19e8ec104ea 0x2612783ff037a 0x1c7c3eb8d430051 0x3342028e17027a) (w 0x3c0d280010012 0x4fc00382bd0ba2 0x2bb2004c0050006 0x3a4c211808100fa)))) (q (q (q (w 0x156c0b3800d198a 0x15940d484f30b72 0xc004814313ba 0xaf42e8800f034a) (w 0x4002813f000e 0x1c4b1823a8013 0xbbc03f400b827e 0x140438f86910e22)) (q (w 0x2c0d4813d03c2 0x2c6437d852b005a 0x8ec39881f70286 0x142c004810b0056) (w 0x4fc00184050002 0x60028007057a 0x337c3508c1503a9 0x3c740c681428007))) (q (q (w 0x69460a813d02f2 0x1e8400a86dd0006 0x267c3e886790f9a 0xaf43d689030f8a) (w 0x1c0718571004a 0x4341224003800a 0x42c12d802d1d8a 0x267c33c80150006)) (q (w 0x2c6437786fb0f42 0x1f2c3e687c50fa2 0x38c2b88903004a 0x1400382bd0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  intro h25 h26 h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h81 h90 h108 h112 h114 h122 h123 h125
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
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2232427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1091 70),(R u121 Z2096 121),Z2910⟩,⟨⟨Z421,Z4065,Z421,Z421⟩,Z1411,Z2339,Z3353⟩,⟨(R (R Z628 u69 69) u73 73),Z1704,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3579⟩,⟨(R u50 (R u26 Z863 26) 50),(R u6 Z1915 6),Z2781,Z3791⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,(R u71 Z1139 71),(R Z2168 u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z480,Z4087,Z480,Z480⟩,(R Z1478 u125 125),(R u112 Z2366 112),Z3422⟩,⟨(R u70 Z670 70),Z1760,(R Z2644 u123 123),Z3642⟩,⟨Z933,(R u70 Z1950 70),(R u63 Z2811 63),Z3829⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4005,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1186,(R (R Z2219 u108 108) u123 123),(R Z3208 u125 125)⟩,⟨⟨Z528,Z4121,Z528,Z528⟩,(R u32 Z1497 32),(R Z2404 u48 48),Z3469⟩,⟨(R u71 Z717 71),(R (R Z1820 u44 44) u52 52),(R Z2697 u114 114),Z3696⟩,⟨Z994,(R u71 Z1993 71),Z2839,Z3866⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4027,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2307,Z3319⟩,⟨⟨(R Z577 u108 108),Z4158,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u112 (R Z2486 u108 108) 112),Z3522⟩,⟨(R u112 Z772 112),Z1852,(R Z2751 u125 125),Z3746⟩,⟨(R u81 Z1041 81),(R u112 Z2045 112),Z2886,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3951,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1099 70),Z2124,(R u121 Z2942 121)⟩,⟨⟨(R u26 Z431 26),Z4071,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1428,(R Z2352 u48 48),Z3375⟩,⟨(R u6 Z641 6),Z1715,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3595⟩,⟨Z903,(R u6 Z1923 6),Z2788,Z3805⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3987,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),Z2183,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,(R u32 (R u26 Z1482 26) 32),(R u112 Z2371 112),Z3432⟩,⟨(R u70 Z677 70),Z1772,Z2679,Z3653⟩,⟨Z942,(R u7 Z1962 7),(R u63 Z2817 63),Z3837⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4009,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R Z1210 u96 96),Z2277,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4128,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1517,(R u112 Z2413 112),Z3500⟩,⟨(R u71 Z726 71),(R (R Z1825 u44 44) u52 52),Z2706,Z3712⟩,⟨Z1001,(R u71 Z2000 71),(R Z2854 u127 127),Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4033,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2317,Z3323⟩,⟨⟨Z584,Z4163,Z584,Z584⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 (R u50 Z2493 50) 57),Z3550⟩,⟨(R u81 (R u65 Z824 65) 81),(R Z1874 u5 5),Z2755,Z3757⟩,⟨Z1057,Z2060,Z2891,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨(R u26 Z440 26),Z4075,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R Z1453 u25 25) u61 61),(R u112 Z2357 112),Z3382⟩,⟨(R u6 Z648 6),(R (R (R Z1744 u66 66) u97 97) u114 114),(R (R Z2616 u52 52) u59 59),Z3615⟩,⟨(R Z919 u17 17),(R u70 Z1935 70),(R Z2801 u114 114),Z3816⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3993,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1156 71),(R (R Z2194 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z507,Z4110,Z507,Z507⟩,(R u26 Z1486 26),Z2382,Z3437⟩,⟨(R u7 Z688 7),Z1789,Z2683,Z3660⟩,⟨(R (R Z973 u28 28) u52 52),(R u7 Z1971 7),(R u63 Z2821 63),Z3854⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4015,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 (R u81 Z1257 81) 121),Z2287,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z556,Z4135,Z556,Z556⟩,(R (R Z1533 u90 90) u96 96),(R u112 Z2469 112),Z3508⟩,⟨(R u71 Z732 71),Z1832,(R Z2721 u61 61),Z3718⟩,⟨Z1019,Z2005,Z2859,Z3879⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4038,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1354,(R Z2326 u125 125),Z3331⟩,⟨Z599,(R u1 Z1653 1),(R u57 Z2505 57),Z3568⟩,⟨(R u81 (R u65 Z834 65) 81),Z1886,(R u50 Z2764 50),Z3778⟩,⟨(R u6 Z1067 6),(R u57 Z2072 57),Z2901,Z3917⟩⟩⟩,⟨⟨⟨⟨Z161,Z3973,Z161,Z161⟩,(R u7 Z1120 7),(R (R Z2164 u108 108) u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z4081,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1462,Z2361,Z3388⟩,⟨(R u70 Z661 70),Z1749,Z2627,Z3620⟩,⟨(R u81 Z926 81),(R u70 Z1944 70),Z2806,Z3825⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3997,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1172 32),Z2209,Z3199⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4117,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R u32 (R u26 Z1492 26) 32),(R u63 Z2396 63),Z3445⟩,⟨(R u7 Z701 7),(R (R Z1798 u67 67) u97 97),Z2693,Z3672⟩,⟨Z987,(R u7 Z1978 7),Z2833,Z3861⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4021,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R Z2299 u61 61),(R u112 Z3307 112)⟩,⟨⟨Z564,Z4153,Z564,Z564⟩,(R (R Z1583 u96 96) u127 127),(R u112 (R Z2482 u108 108) 112),Z3514⟩,⟨(R u32 Z745 32),(R Z1847 u108 108),Z2736,Z3733⟩,⟨Z1032,(R Z2033 u48 48),(R (R Z2881 u52 52) u64 64),Z3883⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4044,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1373 u123 123),Z2334,Z3339⟩,⟨Z610,Z1695,(R u50 Z2547 50),Z3574⟩,⟨Z845,Z1905,Z2768,Z3784⟩,⟨(R u6 Z1074 6),(R u57 Z2080 57),Z2906,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3943,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1093 70),(R u121 Z2102 121),Z2911⟩,⟨⟨(R u26 Z424 26),Z4066,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1421,Z2346,Z3357⟩,⟨Z633,(R u50 Z1705 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3589⟩,⟨(R u81 Z872 81),(R u6 Z1918 6),Z2782,Z3792⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3982,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1144 71),(R (R Z2169 u108 108) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z481,Z4088,Z481,Z481⟩,(R Z1479 u125 125),(R u112 Z2367 112),Z3424⟩,⟨(R u70 Z673 70),Z1763,(R Z2645 u123 123),Z3644⟩,⟨(R u81 Z935 81),(R u70 Z1951 70),Z2813,Z3830⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4006,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R (R Z2220 u108 108) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,(R u26 Z1499 26),(R u112 Z2409 112),Z3470⟩,⟨(R u71 Z720 71),(R Z1821 u44 44),(R Z2699 u114 114),Z3707⟩,⟨Z995,(R u71 Z1994 71),Z2844,Z3868⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4028,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1322,Z2309,Z3320⟩,⟨⟨(R Z578 u108 108),Z4159,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u112 (R Z2487 u108 108) 112),Z3524⟩,⟨(R u112 Z778 112),Z1860,(R Z2752 u125 125),Z3749⟩,⟨(R u81 Z1043 81),(R u112 Z2048 112),Z2887,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3955,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),Z2126,(R u121 Z2943 121)⟩,⟨⟨(R u26 Z433 26),Z4072,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1436,(R Z2353 u48 48),Z3376⟩,⟨(R u6 Z642 6),Z1730,Z2594,Z3596⟩,⟨Z905,(R u6 Z1924 6),Z2793,Z3806⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3988,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),Z2185,Z3158⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,(R u32 Z1483 32),Z2372,Z3433⟩,⟨(R u70 Z679 70),Z1777,Z2680,Z3654⟩,⟨(R Z949 u67 67),(R u7 Z1965 7),Z2818,Z3839⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4010,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1213 u96 96),Z2278,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4129,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1528 u90 90) u96 96),(R u112 Z2415 112),Z3501⟩,⟨(R u71 Z727 71),Z1826,Z2707,Z3713⟩,⟨Z1002,(R u71 Z2002 71),(R Z2856 u127 127),Z3876⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4034,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),Z2320,Z3324⟩,⟨⟨Z586,Z4165,Z586,Z586⟩,(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57),Z3563⟩,⟨(R u81 (R u65 Z828 65) 81),(R Z1875 u5 5),(R u50 Z2758 50),Z3763⟩,⟨(R u6 Z1060 6),Z2064,Z2896,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z443,Z4078,Z443,Z443⟩,(R (R (R Z1454 u25 25) u31 31) u61 61),(R u112 Z2358 112),Z3384⟩,⟨(R u6 Z650 6),(R (R Z1745 u66 66) u114 114),(R (R Z2618 u52 52) u59 59),Z3616⟩,⟨(R Z921 u17 17),(R u70 Z1938 70),(R Z2802 u114 114),Z3817⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3994,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1158,(R (R Z2195 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z510,Z4111,Z510,Z510⟩,(R u26 Z1487 26),Z2393,Z3439⟩,⟨(R u7 Z691 7),(R (R Z1794 u67 67) u97 97),Z2690,Z3661⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1973 7),(R u63 Z2823 63),Z3858⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4017,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 (R u81 Z1260 81) 121),Z2289,Z3301⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,Z1571,(R u112 Z2471 112),Z3509⟩,⟨Z735,Z1837,(R Z2722 u61 61),Z3719⟩,⟨(R (R Z1025 u5 5) u17 17),Z2011,Z2863,Z3880⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4039,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1370 u123 123),(R Z2327 u125 125),Z3333⟩,⟨(R Z601 u5 5),(R u1 Z1655 1),(R u121 Z2525 121),Z3569⟩,⟨(R u81 (R u65 Z835 65) 81),Z1892,(R u50 Z2765 50),Z3780⟩,⟨(R u6 Z1069 6),(R u57 Z2074 57),Z2902,Z3919⟩⟩⟩,⟨⟨⟨⟨Z162,Z3975,Z162,Z162⟩,(R u7 Z1122 7),(R Z2165 u108 108),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z474,Z4084,Z474,Z474⟩,Z1468,Z2362,Z3390⟩,⟨(R u70 Z664 70),Z1751,Z2630,Z3629⟩,⟨(R u81 Z928 81),(R u70 Z1946 70),Z2807,Z3826⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3998,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1174 32),Z2211,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4118,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R u32 (R u26 Z1493 26) 32),(R u63 Z2398 63),Z3446⟩,⟨(R u7 Z704 7),Z1799,(R Z2694 u114 114),Z3684⟩,⟨Z990,Z1979,Z2835,Z3862⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4022,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R Z2301 u61 61),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,(R (R Z1584 u96 96) u127 127),(R u112 (R Z2483 u108 108) 112),Z3515⟩,⟨(R u32 Z751 32),(R Z1849 u108 108),(R Z2747 u125 125),Z3735⟩,⟨(R u81 Z1035 81),(R Z2035 u48 48),(R Z2883 u64 64),Z3884⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4045,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1374 u123 123),Z2335,Z3341⟩,⟨Z616,(R u50 Z1696 50),(R u50 Z2548 50),Z3575⟩,⟨(R u26 Z856 26),(R u6 Z1909 6),(R u50 Z2770 50),Z3786⟩,⟨(R u6 Z1076 6),(R u57 Z2081 57),Z2907,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3945,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u70 Z1095 70),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z425,Z4067,Z425,Z425⟩,(R (R Z1422 u90 90) u96 96),Z2348,Z3372⟩,⟨(R u6 Z635 6),(R u50 Z1707 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3591⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u6 Z1920 6),Z2783,Z3801⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3985,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1146 71),Z2170,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,(R Z1480 u125 125),(R u112 Z2368 112),Z3425⟩,⟨(R u70 Z674 70),Z1768,(R Z2646 u123 123),Z3645⟩,⟨(R u81 Z937 81),Z1952,(R u63 Z2814 63),Z3833⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4007,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,(R (R Z2221 u108 108) u123 123),(R Z3210 u122 122)⟩,⟨⟨Z538,Z4126,Z538,Z538⟩,(R u26 Z1500 26),(R u112 Z2410 112),Z3472⟩,⟨(R u71 Z721 71),(R (R Z1823 u44 44) u52 52),Z2700,Z3708⟩,⟨Z998,(R u71 Z1997 71),Z2845,Z3873⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4029,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R (R Z1344 u25 25) u28 28) u31 31) u59 59),Z2311,Z3321⟩,⟨⟨(R Z579 u108 108),Z4160,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2488,Z3545⟩,⟨(R Z786 u96 96),Z1866,Z2753,Z3754⟩,⟨Z1045,(R u112 Z2051 112),Z2888,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3957,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),Z2135,(R u121 Z2944 121)⟩,⟨⟨Z434,Z4073,Z434,Z434⟩,(R (R (R Z1450 u25 25) u31 31) u61 61),(R Z2355 u48 48),Z3378⟩,⟨(R u6 Z644 6),(R (R (R Z1742 u66 66) u97 97) u114 114),Z2607,Z3613⟩,⟨Z907,(R u6 Z1925 6),Z2794,Z3810⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3991,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),(R (R Z2191 u44 44) u59 59),Z3178⟩,⟨⟨Z500,Z4108,Z500,Z500⟩,(R u32 Z1484 32),Z2374,Z3434⟩,⟨Z682,Z1778,Z2681,Z3656⟩,⟨Z951,(R u7 Z1967 7),Z2819,Z3840⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4011,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1214 u96 96),Z2280,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4130,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1529 u90 90) u96 96),Z2419,Z3503⟩,⟨(R u71 Z729 71),Z1828,Z2713,Z3715⟩,⟨Z1004,(R u71 Z2003 71),(R Z2857 u127 127),Z3877⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4036,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R Z1348 u25 25) u31 31) u59 59),(R Z2323 u125 125),Z3325⟩,⟨Z590,(R u1 Z1647 1),(R u57 Z2499 57),Z3564⟩,⟨(R u81 (R u65 Z830 65) 81),(R Z1878 u5 5),(R u50 Z2759 50),Z3775⟩,⟨(R u6 Z1063 6),(R u57 Z2067 57),Z2897,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1113 7),(R Z2142 u58 58),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,Z1457,(R u112 Z2359 112),Z3385⟩,⟨(R u6 Z651 6),Z1746,Z2623,Z3617⟩,⟨(R Z924 u17 17),(R u70 Z1940 70),(R Z2804 u114 114),Z3823⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3995,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1163,(R Z2196 u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z519,Z4113,Z519,Z519⟩,(R u26 Z1488 26),(R u63 Z2394 63),Z3441⟩,⟨(R u7 Z695 7),(R (R Z1795 u67 67) u97 97),Z2691,Z3663⟩,⟨(R (R Z976 u28 28) u52 52),(R u7 Z1976 7),(R u63 Z2824 63),Z3859⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4018,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u26 Z1286 26),Z2294,(R u112 Z3302 112)⟩,⟨⟨Z559,Z4137,Z559,Z559⟩,Z1572,(R u112 Z2477 112),Z3510⟩,⟨Z739,Z1841,(R Z2725 u61 61),Z3721⟩,⟨(R (R Z1027 u5 5) u17 17),Z2017,Z2869,Z3881⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4042,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1371 u123 123),(R Z2328 u125 125),Z3335⟩,⟨(R Z602 u5 5),Z1661,(R u121 (R u81 Z2529 81) 121),Z3570⟩,⟨(R u81 (R u65 Z837 65) 81),(R (R Z1900 u69 69) u97 97),(R u50 Z2766 50),Z3782⟩,⟨(R u6 Z1071 6),(R u57 Z2076 57),Z2903,Z3921⟩⟩⟩,⟨⟨⟨⟨Z163,Z3979,Z163,Z163⟩,(R u7 Z1126 7),(R (R Z2166 u108 108) u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z477,Z4085,Z477,Z477⟩,(R Z1476 u125 125),Z2363,Z3408⟩,⟨(R u70 Z667 70),Z1752,(R Z2641 u123 123),Z3632⟩,⟨Z929,(R u70 Z1947 70),(R u63 Z2808 63),Z3827⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4003,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1178 32),Z2214,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4119,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u32 (R u26 Z1494 26) 32),(R u63 Z2399 63),Z3462⟩,⟨(R Z709 u31 31),Z1803,(R Z2695 u114 114),Z3689⟩,⟨Z991,(R u71 Z1988 71),Z2836,Z3863⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4023,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R Z2302 u61 61),Z3317⟩,⟨⟨Z570,Z4155,Z570,Z570⟩,(R (R Z1585 u96 96) u127 127),(R u112 (R Z2484 u108 108) 112),Z3519⟩,⟨(R Z761 u48 48),(R Z1850 u108 108),(R Z2748 u125 125),Z3739⟩,⟨(R u81 Z1037 81),(R u112 Z2039 112),(R (R Z2884 u52 52) u64 64),Z3885⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4046,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1409,Z2336,Z3351⟩,⟨Z622,(R u50 Z1699 50),(R u50 Z2551 50),Z3577⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),(R u50 Z2771 50),Z3787⟩,⟨(R u6 Z1077 6),(R u57 Z2083 57),Z2908,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3949,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),Z2122,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z428,Z4068,Z428,Z428⟩,(R (R Z1427 u90 90) u96 96),(R Z2351 u48 48),Z3373⟩,⟨(R u6 Z638 6),(R u50 Z1710 50),(R (R u50 Z2566 50) u58 58),Z3593⟩,⟨Z898,(R u6 Z1921 6),Z2787,Z3803⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3986,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u71 Z1148 71),Z2181,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z490,Z4103,Z490,Z490⟩,Z1481,(R u112 Z2369 112),Z3427⟩,⟨(R u70 Z676 70),Z1769,Z2678,Z3652⟩,⟨(R u81 Z939 81),Z1958,(R u63 Z2815 63),Z3835⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4008,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,Z2276,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4127,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1516,(R u112 Z2412 112),Z3498⟩,⟨(R u71 Z723 71),(R (R Z1824 u44 44) u52 52),Z2704,Z3710⟩,⟨Z1000,(R u71 Z1999 71),(R Z2853 u127 127),Z3874⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4030,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R (R (R Z1345 u25 25) u28 28) u31 31) u59 59),Z2315,Z3322⟩,⟨⟨Z580,Z4162,Z580,Z580⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u57 (R u50 Z2490 50) 57),Z3547⟩,⟨(R u81 (R u65 Z821 65) 81),Z1869,(R u50 Z2754 50),Z3756⟩,⟨(R u81 Z1048 81),(R u112 Z2054 112),Z2890,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),(R (R Z2138 u44 44) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u26 Z437 26),Z4074,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R (R Z1451 u25 25) u31 31) u61 61),(R u112 Z2356 112),Z3380⟩,⟨(R u6 Z647 6),(R (R (R Z1743 u66 66) u97 97) u114 114),(R (R Z2615 u52 52) u59 59),Z3614⟩,⟨Z916,Z1926,(R Z2800 u114 114),Z3813⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3992,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1155 71),(R (R Z2193 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z506,Z4109,Z506,Z506⟩,(R u32 Z1485 32),Z2380,Z3436⟩,⟨Z686,Z1780,Z2682,Z3658⟩,⟨Z952,(R u7 Z1968 7),(R u63 Z2820 63),Z3841⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4012,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1255 121),Z2283,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,(R (R Z1530 u90 90) u96 96),(R u112 Z2464 112),Z3505⟩,⟨(R u71 Z730 71),Z1831,Z2716,Z3716⟩,⟨Z1013,(R u71 Z2004 71),(R Z2858 u127 127),Z3878⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4037,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1353,(R Z2325 u125 125),Z3328⟩,⟨Z596,(R u1 Z1649 1),(R u57 Z2502 57),Z3566⟩,⟨(R u81 (R u65 Z832 65) 81),Z1880,(R u50 Z2760 50),Z3776⟩,⟨(R u6 Z1065 6),(R u57 Z2070 57),Z2899,Z3915⟩⟩⟩,⟨⟨⟨⟨Z141,Z3971,Z141,Z141⟩,(R u7 Z1116 7),(R (R Z2143 u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z4080,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1460,Z2360,Z3386⟩,⟨(R u6 Z653 6),Z1748,Z2626,Z3619⟩,⟨(R u81 Z925 81),(R u70 Z1941 70),(R Z2805 u114 114),Z3824⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3996,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1168 32),Z2207,Z3198⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4114,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1490,Z2395,Z3443⟩,⟨(R u7 Z697 7),(R (R Z1796 u67 67) u97 97),Z2692,Z3668⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1977 7),Z2829,Z3860⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4020,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u26 (R Z1290 u25 25) 26) u28 28),(R Z2297 u61 61),(R u112 Z3304 112)⟩,⟨⟨Z561,Z4138,Z561,Z561⟩,(R (R Z1582 u96 96) u127 127),(R u112 Z2481 112),Z3512⟩,⟨(R u32 Z742 32),(R Z1846 u108 108),Z2729,Z3722⟩,⟨(R u81 Z1031 81),Z2023,(R (R Z2880 u52 52) u64 64),Z3882⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4043,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1372 u123 123),Z2329,Z3337⟩,⟨Z609,Z1693,(R u121 (R u81 Z2532 81) 121),Z3572⟩,⟨(R u81 Z840 81),(R (R Z1901 u69 69) u97 97),Z2767,Z3783⟩,⟨(R u6 Z1073 6),(R u57 Z2078 57),Z2904,Z3927⟩⟩⟩,⟨⟨⟨⟨Z164,Z3980,Z164,Z164⟩,(R u7 Z1129 7),(R (R Z2167 u108 108) u122 122),Z3096⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,(R Z1477 u125 125),Z2365,Z3417⟩,⟨(R u70 Z668 70),Z1754,(R Z2642 u123 123),Z3641⟩,⟨Z931,(R u70 Z1949 70),Z2810,Z3828⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4004,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1181 32),(R (R Z2217 u108 108) u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z527,Z4120,Z527,Z527⟩,(R u32 Z1496 32),(R u63 Z2401 63),Z3465⟩,⟨(R u71 Z714 71),Z1812,(R Z2696 u114 114),Z3690⟩,⟨Z992,(R u71 Z1991 71),Z2838,Z3864⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4026,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2304,Z3318⟩,⟨⟨(R Z575 u108 108),Z4156,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u32 Z1601 32),(R u112 Z2485 112),Z3521⟩,⟨(R u112 Z769 112),(R Z1851 u108 108),(R Z2750 u125 125),Z3743⟩,⟨Z1039,(R u112 Z2042 112),(R (R Z2885 u52 52) u64 64),Z3886⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4063,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1410,Z2337,Z3352⟩,⟨(R (R Z627 u69 69) u73 73),(R u50 Z1701 50),(R u50 Z2560 50),Z3578⟩,⟨(R u50 (R u26 Z860 26) 50),(R u6 Z1914 6),Z2777,Z3789⟩,⟨(R u70 Z1086 70),(R u121 Z2093 121),Z2909,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
