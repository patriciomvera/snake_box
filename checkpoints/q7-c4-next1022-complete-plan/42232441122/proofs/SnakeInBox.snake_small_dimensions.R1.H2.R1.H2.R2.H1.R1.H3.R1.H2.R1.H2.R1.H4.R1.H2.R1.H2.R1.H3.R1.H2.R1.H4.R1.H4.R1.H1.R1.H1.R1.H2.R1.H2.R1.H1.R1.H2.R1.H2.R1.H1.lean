import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2155663 : Store4 := (node (node (node (lf 1204359) (lf 0xbe05e02ec16409a) (lf 15772442787) (lf 1572999)) (node (lf 0xcc0560270120084) (lf 12685107357) (lf 15906726093) (lf 12886425658)) (node (lf 0x6d82ec136093) (lf 0x75836c19e0cb) (lf 1040475) (lf 2031808)) (node (lf 16040452267) (lf 14899962058) (lf 2089153) (lf 17047683198))) (node (node (lf 1335431) (lf 0xbc05d82c815409a) (lf 0x7683ac1960ab) (lf 2031751)) (node (lf 0xce0570278120086) (lf 0x6082fc1760af) (lf 15906726061) (lf 16644522042)) (node (lf 14966579355) (lf 0x75836c1960c3) (lf 1040443) (lf 17047224446)) (node (lf 12550824099) (lf 14899962010) (lf 2040001) (lf 12550824099))) (node (node (lf 1597575) (lf 12953559227) (lf 0xee07603ac1c40ca) (lf 1573009)) (node (lf 0x6d82ec13a09b) (lf 0x6082fc17609f) (lf 1851570) (lf 14631305306)) (node (lf 14966841503) (lf 14966972619) (lf 1933500) (lf 16644784218)) (node (lf 12550824083) (lf 14698496154) (lf 1572997) (lf 12550824083))) (node (node (lf 0xc2051024810c084) (lf 12685107373) (lf 0xec07583881940aa) (lf 2031761)) (node (lf 0x6d82ec13e09b) (lf 0x75836c19a0cb) (lf 1040491) (lf 15705047146)) (node (lf 12819226795) (lf 16040845519) (lf 2089209) (lf 16644915306)) (node (lf 0xbe05e02ec1640aa) (lf 15772442819) (lf 2031749) (lf 0xbe05e02ec1640aa))))
set_option maxRecDepth 65536 in
private def p2155663 : Prog := (q (q (q (q (q (w 0x12602580490011 0xde02280370071 0x5601080150075 0x2a025c05b00c9) (w 0x18c003406580c2 0x1e030800680c7 0x2a000c0010015 0x1400540038006)) (q (w 0x2e02f8062800b 0x2a003c05d000d 0x4c01e40038006 0x106020804c8027) (w 0x1ca009c0130071 0x3401e403980b6 0x7e012801e809b 0x17602e805b00bd))) (q (q (w 0x1e003805b0015 0x22005c05d0091 0x12c033400980ba 0xa025c0650093) (w 0x2a001c049000a 0x124004400b8092 0x1602480048013 0x22000c0490001)) (q (w 0x1ba004c029004e 0x14c0344027809e 0x11400c80468053 0xde01880368033) (w 0x4c01b80190009 0x60008002800b 0x152001c0170041 0xbc00440138016)))) (q (q (q (w 0xfc01980048013 0x5e02c8070800b 0xa200cc0570071 0x2a00cc01900b6) (w 0x160198005009a 0x102005c02700e5 0xc01140218036 0x5e02b80168007)) (q (w 0x6000805b0095 0x740034023805a 0x5c02d800a803b 0x5e00d801c8017) (w 0x1a2003c011000d 0x3c00a401180b6 0xf401a8000801f 0x2400780030076))) (q (q (w 0xe2000c007007a 0x16c036400380a2 0x1400b8000800f 0x1601580228003) (w 0x1e2003c00700e9 0x4403540098072 0xe0018006801f 0x15c00180210001)) (q (w 0x1dc000c0190016 0x600080708007 0xa005c053001d 0xcc0034003809e) (w 0x460188006801f 0x1a006c00d000d 0xc0044007807a 0x1e00680068007))))) (q (w 0x10c00b8005003d 0x4c003800f0022 0x2c000802500aa 0x402c800900a2) (w 0x1402c8002800b 0x2 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2155663 : (runProg 3 (evenMask 217) (s2155663,get4 s2155663 0) p2155663).2 = 0 := by rfl
set_option maxRecDepth 65536 in
private def yy_s2158082 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 3020234789) (lf 0x7f82fc16e0af) (lf 0x1fc0e006f836819c09e)) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (lf 0x7582bc15a0ab) (lf 0x73835c1920c7) (lf 0x75838c1960ab)) (node (node (lf 0x4580ac01e00c005c024006) (lf 0x7c02a00f0028) (lf 0x4580ac01e00c005c024006) (lf 0x4580ac01e00c005c024006)) (lf 12282388643) (lf 1695823) (lf 16175194345)) (node (node (lf 10805813403) (lf 0x7f03500fc054) (lf 10805813403) (lf 10805813403)) (lf 0x1f00c005c82d0150098) (lf 0x6c835c1aa099) (lf 3293453))) (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (lf 30239724199971) (lf 12953526449) (lf 15504007363)) (node (node (lf 1712273) (lf 12215001142) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 0x74832418e0c5) (lf 0x7883b41d60cd)) (node (node (lf 18143619768341) (lf 12886392886) (lf 18143619768341) (lf 18143619768341)) (lf 0xbc05c02d4164094) (lf 16040845519) (lf 1040443)) (node (node (lf 10805829787) (lf 0x7803800e0060) (lf 10805829787) (lf 10805829787)) (lf 0xbe05e02ec15409a) (lf 1794139) (lf 3244321))) (node (node (node (lf 40134926082057) (lf 16107044869) (lf 40134926082057) (lf 40134926082057)) (lf 0x16c0ae054029c144086) (lf 4899512387) (lf 0x74839c1c60a7)) (node (node (lf 46732801122323) (lf 15436226662) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 0x1d00d80680324188088) (lf 69826572574767)) (node (node (lf 0x5c826412a089) (lf 0x7002e80c003a) (lf 0x5c826412a089) (lf 0x5c826412a089)) (lf 0xbe05b82c814c096) (lf 0x1e00e00688338198090) (lf 2089209)) (node (lf 0x60828413e09d) (lf 0x6082f416a0ad) (lf 53332690034775) (lf 3326257))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 0x7482e41520a7) (lf 1630279) (lf 0x74839c1920a9)) (node (node (lf 0x6a82d413a095) (lf 0x6d02600b4018) (lf 0x6a82d413a095) (lf 0x6a82d413a095)) (lf 62125695672361) (lf 0xea06d03381980cb) (lf 0x7f83bc1d60af)) (node (node (lf 0x5d827c136093) (lf 0x6a03200a8048) (lf 0x5d827c136093) (lf 0x5d827c136093)) (lf 0x6082e416e099) (lf 1761367) (lf 3195139)) (node (lf 11476967587) (lf 0x27c03f01d00d805c01e) (lf 0x70837c1b60d7) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 1089543) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 0x1fc0c005f82e816c09e) (lf 53332690051105)) (node (node (lf 1433759) (lf 16107233392) (lf 1433759) (lf 1433759)) (lf 0x5d82bc1560a3) (lf 0x1ac0ce064031c184086) (lf 0xec07583881940aa)) (node (node (lf 0x6b826412e093) (lf 12886376500) (lf 0x6b826412e093) (lf 0x6b826412e093)) (lf 0x1740b605a02cc144092) (lf 6375989319) (lf 16175145169)) (node (node (lf 12684894365) (lf 0x7503580d4056) (lf 12684894365) (lf 12684894365)) (lf 4094124075) (lf 0x6c835c192099) (lf 3244303))) (node (node (node (lf 1351813) (lf 13422862408) (lf 1351813) (lf 1351813)) (lf 0x49806c02e014009c044006) (lf 1597507) (lf 0xea073038c1840a2)) (node (node (lf 0xd0058028013) (lf 1573009) (lf 0xd0058028013) (lf 0xd0058028013)) (lf 11611234469) (lf 0x74832418e089) (lf 16175177933)) (node (node (lf 0x3800c8058028008) (lf 0x6d02d80b4036) (lf 0x3800c8058028008) (lf 0x3800c8058028008)) (lf 1499191) (lf 53331750412361) (lf 0x17a03f01a80b403a)) (node (node (lf 10671579287) (lf 0x7803980e0066) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 0x6f036c19409a) (lf 3227941))) (node (node (node (lf 0x6482a4132089) (lf 17046683653) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 1384489) (lf 5167980613) (lf 0x77839c1c60c7)) (node (node (lf 46732801187861) (lf 16107315312) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 0x6783341960c3) (lf 69826438291503)) (node (node (lf 0x1b00b8050026412c094) (lf 0x7c02e80f003a) (lf 0x1b00b8050026412c094) (lf 0x1b00b8050026412c094)) (lf 66524279136309) (lf 51132995510293) (lf 17114734817)) (node (lf 0x70828413a099) (lf 12953559197) (lf 53332690001999) (lf 3277119))) (node (node (node (lf 1417349) (lf 1572999) (lf 1417349) (lf 1417349)) (lf 0x7482e41620a9) (lf 56630687899719) (lf 0xf807803a41cc0a8)) (node (node (lf 0x1a80b404e026012a084) (lf 0x7802600e0018) (lf 0x1a80b404e026012a084) (lf 0x1a80b404e026012a084)) (lf 0x7882c415e0a9) (lf 6241787981) (lf 0x1fc0f007783a81cc0ae)) (node (node (lf 0xba04f0270136092) (lf 0x7303200cc048) (lf 0xba04f0270136092) (lf 0xba04f0270136092)) (lf 0x6082e416a0a9) (lf 5839044630) (lf 3318163)) (node (lf 12013854883) (lf 0x6082fc17609f) (lf 0x70837c1ae0cf) (lf 3342685)))) (node (node (node (node (lf 1597575) (lf 1187973) (lf 1597575) (lf 1597575)) (lf 0xb40560294144084) (lf 12953575613) (lf 53332622934048)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (lf 0xba05702b01560a2) (lf 1646665) (lf 62129722712141)) (node (node (lf 0x5b827c12e093) (lf 0x6d02d00b4034) (lf 0x5b827c12e093) (lf 0x5b827c12e093)) (lf 32989107363860) (lf 14027448519) (lf 1851570)) (node (node (lf 2214846491) (lf 0x7003680c005a) (lf 2214846491) (lf 2214846491)) (lf 0x5e82ec1660ab) (lf 0x6c8354192099) (lf 3178773))) (node (node (node (lf 188423) (lf 14630469637) (lf 188423) (lf 188423)) (lf 0x7382a414e0a3) (lf 13356277955) (lf 557092)) (node (node (lf 10403111059) (lf 14228267092) (lf 10403111059) (lf 10403111059)) (lf 12685025453) (lf 0x74832418a089) (lf 62129856929895)) (node (node (lf 84122774184073) (lf 0x7802d80e0036) (lf 84122774184073) (lf 84122774184073)) (lf 30790016876566) (lf 62128917192777) (lf 8523735135)) (node (node (lf 14966579351) (lf 0x7c03a80f006a) (lf 14966579351) (lf 14966579351)) (lf 0x6082f41760ad) (lf 53332555817037) (lf 3211559))) (node (node (node (lf 237585) (lf 1187975) (lf 237585) (lf 237585)) (lf 0x3801800a404c024) (lf 0x66832418a0c3) (lf 0xee074039c1c40a6)) (node (node (lf 99516071190675) (lf 17046839422) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 0x7583341960c3) (lf 0x7883bc1d60af)) (node (node (lf 1269787) (lf 14362869846) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 50583239688212) (lf 2040001)) (node (lf 0x1c00c00508278138090) (lf 1564735) (lf 69825498701855) (lf 3227973))) (node (node (node (lf 1679533) (lf 14228185172) (lf 1679533) (lf 1679533)) (lf 0x1d00b00548298148088) (lf 0x5180ac04e024011c084006) (lf 1925227)) (node (node (lf 30238650343447) (lf 0x5b02a006c028) (lf 30238650343447) (lf 30238650343447)) (lf 0x1e00b105702b0150090) (lf 7315628109) (lf 1974385)) (node (node (lf 0xda05d0278136092) (lf 0x7f03200fc048) (lf 0xda05d0278136092) (lf 0xda05d0278136092)) (lf 0x7c82e416a0a9) (lf 0x6f03601ae0c6) (lf 3211529)) (node (lf 0x1c40b205502981480a3) (lf 0x7f830417e0b7) (lf 0x6f836c1ae09f) (lf 3342701)))) (node (node (node (node (lf 0xc2051024810c084) (lf 12080685108) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 56627600613411) (lf 12953575585) (lf 15101321425)) (node (node (lf 663569) (lf 11275477032) (lf 663569) (lf 663569)) (lf 3020251173) (lf 40136872591368) (lf 7584194637)) (node (node (lf 0x16c09e04c025c124086) (lf 0x7802d00e0034) (lf 0x16c09e04c025c124086) (lf 0x16c09e04c025c124086)) (lf 99517816152213) (lf 14966972619) (lf 16711884985)) (node (node (lf 4228112407) (lf 0x7c03680f005a) (lf 4228112407) (lf 4228112407)) (lf 0x5f82ec15609b) (lf 0x1f00e006c83581a8098) (lf 3326229))) (node (node (node (lf 1237127) (lf 15435874309) (lf 1237127) (lf 1237127)) (lf 0x5b82bc14e0a3) (lf 15235342531) (lf 7382818854)) (node (node (lf 1220629) (lf 14630920282) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 0x1b00d00648318188088) (lf 69826572574823)) (node (node (lf 0x6c82e4132097) (lf 0x6402e809003a) (lf 0x6c82e4132097) (lf 0x6c82e4132097)) (lf 0xbe05c02dc1640a6) (lf 0x78834419e0c9) (lf 17114718431)) (node (node (lf 53328528793629) (lf 0x7f03e00fc078) (lf 53328528793629) (lf 53328528793629)) (lf 0x5e82ec16a09d) (lf 53332555767837) (lf 3178801))) (node (node (node (lf 368669) (lf 11275395112) (lf 368669) (lf 368669)) (lf 97318121824421) (lf 0xcc0640314184084) (lf 0x7883a41ce0c9)) (node (node (lf 0x6a82d412a093) (lf 0x5d0260074018) (lf 0x6a82d412a093) (lf 0x6a82d412a093)) (lf 16040452263) (lf 0x75836c19e0cb) (lf 0x7f83bc1d60e7)) (node (node (lf 0x6d827c13a09b) (lf 15705047146) (lf 0x6d827c13a09b) (lf 0x6d827c13a09b)) (lf 0x5c82dc16a0a9) (lf 14497259668) (lf 16175079617)) (node (lf 2617548835) (lf 69823216705583) (lf 69825364418639) (lf 3211591))) (node (node (node (lf 647185) (lf 14630838362) (lf 647185) (lf 647185)) (lf 32438747488291) (lf 0x6b832418e0c3) (lf 0x7783b41d60ab)) (node (node (lf 47830836371475) (lf 0x6d02a00b4028) (lf 47830836371475) (lf 47830836371475)) (lf 12550840499) (lf 14027432133) (lf 62129789829200)) (node (node (lf 6241394717) (lf 0x7303500cc054) (lf 6241394717) (lf 6241394717)) (lf 0x1f00c005c82d81680a8) (lf 0xde06c035c18c096) (lf 3178765)) (node (lf 29140078338083) (lf 0x5f82ec16e09f) (lf 0x7f837c1ae09f) (lf 3252619))))) (node (node (node (node (node (lf 548899) (lf 3309947) (lf 548899) (lf 548899)) (lf 3557105701) (lf 0x7f82fc16e09f) (lf 0x1fc0e006f835819c09e)) (node (node (lf 1302663) (lf 15704342535) (lf 1302663) (lf 1302663)) (lf 0x5d82b41560a3) (lf 0x73833c18e0c3) (lf 0xee07603ac1c40ca)) (node (node (lf 0x4580ac03600f005c024006) (lf 0x7f02a00fc028) (lf 0x4580ac03600f005c024006) (lf 0x4580ac03600f005c024006)) (lf 12282388627) (lf 5436465223) (lf 16175177961)) (node (node (lf 10537361557) (lf 0x6d03580b4056) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 0x7083641ae0c9) (lf 3326221))) (node (node (node (lf 565253) (lf 1572869) (lf 565253) (lf 565253)) (lf 56628003266595) (lf 12953526433) (lf 15504007331)) (node (node (lf 1204243) (lf 12482723857) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 0x7483441920c7) (lf 0x7883b41d60ad)) (node (node (lf 18143619768329) (lf 0x6402d8090036) (lf 18143619768329) (lf 18143619768329)) (lf 0xb805a82c8148094) (lf 0x1dc0de068033c1940c6) (lf 876635)) (node (node (lf 10805829783) (lf 0x7c03800f0060) (lf 10805829783) (lf 10805829783)) (lf 0xbc05d82c815409a) (lf 0x6f836c19609b) (lf 3277089))) (node (node (node (lf 0x420050018008002400c004) (lf 16107217008) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 0x1cc0ae054029c144086) (lf 46734412128323) (lf 0x7783a41ce0c7)) (node (node (lf 29139004497941) (lf 15704342545) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 1663051) (lf 69826438324327)) (node (node (lf 0x6c82e4132095) (lf 0x7302e80cc03a) (lf 0x6c82e4132095) (lf 0x6c82e4132095)) (lf 1515577) (lf 0x1e00e00688338190090) (lf 2089201)) (node (lf 0x60828413e099) (lf 0x6082f416a09d) (lf 53332690034767) (lf 3277117))) (node (node (node (lf 1417361) (lf 12482723847) (lf 1417361) (lf 1417361)) (lf 0x7482a414e089) (lf 47833655337027) (lf 0x7883a41920a9)) (node (node (lf 0x16809c04c0254124084) (lf 0x7002600c0018) (lf 0x16809c04c0254124084) (lf 0x16809c04c0254124084)) (lf 0x26003101700b0050010) (lf 1679437) (lf 0x7f83bc1ce0cf)) (node (node (lf 0x6d827c136093) (lf 0x6b03200ac048) (lf 0x6d827c136093) (lf 0x6d827c136093)) (lf 0x5c82dc152099) (lf 52232641372183) (lf 3219847)) (node (lf 12013838499) (lf 0x27c07e01f80e805c01e) (lf 0x70837c1b60cf) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 1106053) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 0x1fc0c005f82e815c09e) (lf 53332689952801)) (node (node (lf 1695903) (lf 16643981319) (lf 1695903) (lf 1695903)) (lf 0x7582bc1560a3) (lf 0x1cc0ce064031c184086) (lf 0xee07583881940aa)) (node (node (lf 0x5b827c132097) (lf 0x6402d0090034) (lf 0x5b827c132097) (lf 0x5b827c132097)) (lf 1482805) (lf 7449731143) (lf 16175145137)) (node (node (lf 12684861589) (lf 0x7803580e0056) (lf 12684861589) (lf 12684861589)) (lf 4228341803) (lf 0x7c83641ae099) (lf 3260687))) (node (node (node (lf 1613957) (lf 14227767301) (lf 1613957) (lf 1613957)) (lf 0x4980cc02e014009c044006) (lf 4765294659) (lf 7315431461)) (node (node (lf 10134659219) (lf 13422362641) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 0x7483441920c5) (lf 16175177901)) (node (node (lf 0x38010006402c008) (lf 0x7002d80c0036) (lf 0x38010006402c008) (lf 0x38010006402c008)) (lf 34638307581975) (lf 62128917192783) (lf 1941693)) (node (node (lf 12819095707) (lf 0x7c03980f0066) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 14698496154) (lf 3309861))) (node (node (node (lf 0x150098048022410c084) (lf 17046741118) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 26940786663461) (lf 5704851525) (lf 0x77839c1c60a7)) (node (node (lf 0x45006801c00c0054024004) (lf 16643981329) (lf 0x45006801c00c0054024004) (lf 0x45006801c00c0054024004)) (lf 11879702699) (lf 0x6d833c19a0cb) (lf 0x5b80fc06f035019809c02e)) (node (node (lf 0x1b00b804c8258128088) (lf 0x7f02e80fc03a) (lf 0x1b00b804c8258128088) (lf 0x1b00b804c8258128088)) (lf 66524279136297) (lf 6174711876) (lf 17114734785)) (node (lf 0x708304142099) (lf 12685058221) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 1679493) (lf 13422362631) (lf 1679493) (lf 1679493)) (lf 0x7482c4152089) (lf 47834057990211) (lf 0xf007483981900a8)) (node (node (lf 1237015) (lf 0x7c02600f0018) (lf 1237015) (lf 1237015)) (lf 0x6082c415a0a9) (lf 7315529805) (lf 0x1e00ef075039819c0ae)) (node (node (lf 0xda04f0270136092) (lf 0x7503200d4048) (lf 0xda04f0270136092) (lf 0xda04f0270136092)) (lf 0x6082e416a099) (lf 51682885550102) (lf 3326211)) (node (lf 15235080355) (lf 0x7f830417e0bb) (lf 0x70837c1ae09f) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 10201636888) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 12953575609) (lf 53332622835744)) (node (node (lf 139273) (lf 10200743953) (lf 139273) (lf 139273)) (lf 0xea05702b01560a2) (lf 44535120453701) (lf 62129722712109)) (node (node (lf 0x6b827c12e093) (lf 0x7002d00c0034) (lf 0x6b827c12e093) (lf 0x6b827c12e093)) (lf 30789882642452) (lf 14966989007) (lf 2039929)) (node (node (lf 2214846487) (lf 0x7303680cc05a) (lf 2214846487) (lf 2214846487)) (lf 0x5e82ec16609b) (lf 0x708364192099) (lf 3195157))) (node (node (node (lf 319495) (lf 14630821978) (lf 319495) (lf 319495)) (lf 0x5b82bc1520a7) (lf 13624713411) (lf 7248314404)) (node (node (lf 12013723795) (lf 14362001425) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 0x7483641a20c9) (lf 69826572574827)) (node (node (lf 0x5c826412e095) (lf 0x7c02d80f0036) (lf 0x5c826412e095) (lf 0x5c826412e095)) (lf 34088551759894) (lf 0x5400c00510270130090010) (lf 8523735103)) (node (node (lf 14966841503) (lf 0x7f03a80fc06a) (lf 14966841503) (lf 14966841503)) (lf 0x6082f417609d) (lf 53332555816989) (lf 3227943))) (node (node (node (lf 368657) (lf 10200743943) (lf 368657) (lf 368657)) (lf 0x380148098048008) (lf 0x6a832418a0c3) (lf 0xe8073838818c0a6)) (node (node (lf 0x6a826412a093) (lf 92369177608216) (lf 0x6a826412a093) (lf 0x6a826412a093)) (lf 12819226795) (lf 0x75836c19a0cb) (lf 0x7f83c41de0e7)) (node (node (lf 32437539397651) (lf 14631305306) (lf 32437539397651) (lf 32437539397651)) (lf 66524279119897) (lf 0x6c835418a095) (lf 1974497)) (node (lf 0x1c00c00508278130090) (lf 34638576148527) (lf 52232909938767) (lf 3293509))) (node (node (node (lf 0xcc0560270120084) (lf 14362001415) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 0x1d00b80548298148088) (lf 0x5180cc04e024011c084006) (lf 7449976939)) (node (node (lf 47830836387863) (lf 0x5d02a0074028) (lf 47830836387863) (lf 47830836387863)) (lf 0x1e00c005882b8158090) (lf 14027432139) (lf 62129856946257)) (node (node (lf 1286173) (lf 0x6b03500ac054) (lf 1286173) (lf 1286173)) (lf 0x7c82e416a099) (lf 0xde06c035c18c096) (lf 3227913)) (node (lf 1351717) (lf 0x7f830417e0af) (lf 0x7f837c1b60cf) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 12214255621) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 12953559225) (lf 15101321377)) (node (node (lf 1187977) (lf 12080021521) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 43985364631560) (lf 7584194605)) (node (node (lf 0x1ac09e04c025c124086) (lf 0x7c02d00f0034) (lf 0x1ac09e04c025c124086) (lf 0x1ac09e04c025c124086)) (lf 0x5e82e416a095) (lf 16040714443) (lf 0x7c83a01b00b8)) (node (node (lf 6375596055) (lf 0x7f03680fc05a) (lf 6375596055) (lf 6375596055)) (lf 0x5d82cc15609b) (lf 0x1f00d906b0350190098) (lf 3227927))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (lf 0x7382bc14e0a3) (lf 15235375299) (lf 6912786470)) (node (node (lf 29138736029715) (lf 15033171985) (lf 29138736029715) (lf 29138736029715)) (lf 0x1d80bc05802b41540a4) (lf 0x1d00d00648318188088) (lf 62129856897103)) (node (node (lf 88520954912905) (lf 0x6a02e80a803a) (lf 88520954912905) (lf 88520954912905)) (lf 0xbe05c02dc164096) (lf 0x70834419a0c9) (lf 17114718399)) (node (lf 53328528793625) (lf 12685107381) (lf 0x2b806002e816809801c) (lf 3211569))) (node (node (node (lf 630813) (lf 12080021511) (lf 630813) (lf 630813)) (lf 92919941079177) (lf 0xd40640314184084) (lf 0x7883a41ce0a9)) (node (node (lf 99516339658901) (lf 12886147096) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 0x75836c1960c3) (lf 0x7783ac1ce0cf)) (node (node (lf 0x5d8274136093) (lf 16107700336) (lf 0x5d8274136093) (lf 0x5d8274136093)) (lf 0x5c82dc16a099) (lf 0x6c0354188094) (lf 0xfe07c03c01c00c0)) (node (lf 2885984291) (lf 69823216705567) (lf 69825364418591) (lf 3227975))) (node (node (node (lf 0x21c04e0170078020006) (lf 15033171975) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 0x25403a01700b0056022) (lf 0x73832418e0c3) (lf 0x7683ac1c60cb)) (node (node (lf 47832446984211) (lf 0x7002a00c0028) (lf 47832446984211) (lf 47832446984211)) (lf 12148170915) (lf 15906513101) (lf 62129789829168)) (node (node (lf 4093878293) (lf 0x7503500d4054) (lf 4093878293) (lf 4093878293)) (lf 0x1f00c005c82d8168098) (lf 0x6f035c18c096) (lf 3195149)) (node (lf 3020202019) (lf 0x7f82fc1760b7) (lf 0x1fc0e006f83681ac0ce) (lf 3162491))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 3342715) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 3557138469) (lf 0x1800bf05d02d815c09e) (lf 1843297)) (node (node (lf 1433735) (lf 15704580202) (lf 1433735) (lf 1433735)) (lf 0x7582b41560a3) (lf 0x73835c18e0c3) (lf 0xee07603ac1c40aa)) (node (node (lf 87421443301523) (lf 0x5b02d006c034) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 6376005711) (lf 16175177937)) (node (node (lf 12684861595) (lf 0x7003580c0056) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 0x7083641ae099) (lf 3162383))) (node (node (node (lf 1122437) (lf 1572997) (lf 1122437) (lf 1122437)) (lf 56628540137507) (lf 12953460897) (lf 15772442819)) (node (node (lf 1543675923) (lf 12483436602) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 0x7483641920c7) (lf 15906726093)) (node (node (lf 18143619751945) (lf 0x6a02d80a8036) (lf 18143619751945) (lf 18143619751945)) (lf 0xbc05a82c8148094) (lf 1712209) (lf 876603)) (node (node (lf 12819112095) (lf 0x7f03800fc060) (lf 12819112095) (lf 12819112095)) (lf 0xbe05d82c815409a) (lf 14899962058) (lf 3178789))) (node (node (node (lf 0x420090018008002400c004) (lf 16643981317) (lf 0x420090018008002400c004) (lf 0x420090018008002400c004)) (lf 0x1cc0b6054029c144086) (lf 5167947843) (lf 0x7783a41ce0a7)) (node (node (lf 46731190542357) (lf 15704662122) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 0x29405a0270130096042) (lf 61030076833839)) (node (node (lf 0x1700a004c8258128088) (lf 0x7502e80d403a) (lf 0x1700a004c8258128088) (lf 0x1700a004c8258128088)) (lf 31339772813353) (lf 0x1e00e00688330190090) (lf 2089185)) (node (lf 0x70828413e099) (lf 12953559221) (lf 69825498701915) (lf 3309885))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 97318121808009) (lf 47834058006599) (lf 0x7c83a41920a9)) (node (node (lf 0x1a809c04c0254124084) (lf 0x7302600cc018) (lf 0x1a809c04c0254124084) (lf 0x1a809c04c0254124084)) (lf 97318524526761) (lf 5167996997) (lf 0x7f83bc1ce0af)) (node (node (lf 0x6d82ec13e09b) (lf 0x6d03200b4048) (lf 0x6d82ec13e09b) (lf 0x6d82ec13e09b)) (lf 0x7c82e416e0a9) (lf 6308945990) (lf 3227907)) (node (lf 15235063971) (lf 0x6082fc1760b7) (lf 0x7f83841be0db) (lf 3195229)))) (node (node (node (node (lf 1204359) (lf 1187845) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 0x1fc0c005f82d815c09e) (lf 53332555735073)) (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (lf 0x7582ec15e0ab) (lf 0x1cc0d6067032018e086) (lf 1941613)) (node (node (lf 0x6b827c132097) (lf 0x6a02d00a8034) (lf 0x6b827c132097) (lf 0x6b827c132097)) (lf 31339638464533) (lf 7449862223) (lf 0x1e20ee07603a01a00b0)) (node (node (lf 0xbc0500274134094) (lf 0x7c03580f0056) (lf 0xbc0500274134094) (lf 0xbc0500274134094)) (lf 0x3e01e00ec05401a) (lf 0x7083641aa0c9) (lf 3293455))) (node (node (node (lf 1105927) (lf 14228168788) (lf 1105927) (lf 1105927)) (lf 96218610196643) (lf 5033730115) (lf 884804)) (node (node (lf 10403094675) (lf 13422960712) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 0x7483641920c5) (lf 0xf007683a81980ac)) (node (node (lf 0x380100064028008) (lf 0x7302d80cc036) (lf 0x380100064028008) (lf 0x380100064028008)) (lf 34088619008038) (lf 53331750395977) (lf 1933500)) (node (node (lf 14966579355) (lf 0x7f03980fc066) (lf 14966579355) (lf 14966579355)) (lf 0x13c01e80e805801c) (lf 0x6f036c19409a) (lf 3326245))) (node (node (node (lf 0x190098048022410c084) (lf 1187847) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 22542605918217) (lf 5704884293) (lf 0x77839c18e0a7)) (node (node (lf 0x4500a801c00c0054024004) (lf 16644186232) (lf 0x4500a801c00c0054024004) (lf 0x4500a801c00c0054024004)) (lf 11879702695) (lf 0x75833c19a0cb) (lf 0x7883bc1d60e7)) (node (node (lf 0x1b00b8050026412c088) (lf 13423345736) (lf 0x1b00b8050026412c088) (lf 0x1b00b8050026412c088)) (lf 66524279136281) (lf 6174711828) (lf 2040049)) (node (lf 0x1800a104f0270130090) (lf 12685058205) (lf 53332690001951) (lf 3178821))) (node (node (node (lf 1417373) (lf 13422878792) (lf 1417373) (lf 1417373)) (lf 0x1700b00548298148088) (lf 56630687883331) (lf 0xf807483981900a8)) (node (node (lf 30238247673875) (lf 0x7f02600fc018) (lf 30238247673875) (lf 30238247673875)) (lf 0x7882c415a0a9) (lf 6241755205) (lf 0x1fc0f007783a819c0ae)) (node (node (lf 0xda05d027813809b) (lf 0x7803200e0048) (lf 0xda05d027813809b) (lf 0xda05d027813809b)) (lf 0x7c83041720b5) (lf 0x6f83641ae0c7) (lf 3350935)) (node (lf 12013887651) (lf 0x6082fc16e0af) (lf 0x6f836c1ae0cf) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 11275378728) (lf 1597587) (lf 1597587)) (lf 25841275035683) (lf 0x6082fc1620a1) (lf 53332488618016)) (node (node (lf 270353) (lf 10201735192) (lf 270353) (lf 270353)) (lf 0xea05d02b01560a2) (lf 40136939708425) (lf 7315742797)) (node (node (lf 0x6b82dc12e093) (lf 0x7302d00cc034) (lf 0x6b82dc12e093) (lf 0x6b82dc12e093)) (lf 0x3c01c00d4048014) (lf 16040730831) (lf 16712016089)) (node (node (lf 4228128799) (lf 0x7503680d405a) (lf 4228128799) (lf 4228128799)) (lf 0x5e82ec15609b) (lf 0x7c8364192099) (lf 3227925))) (node (node (node (lf 581639) (lf 15033171973) (lf 581639) (lf 581639)) (lf 0x7382bc1520a7) (lf 15235326147) (lf 1892455)) (node (node (lf 12013756563) (lf 14362484822) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 0x748364192089) (lf 62129856929871)) (node (node (lf 0x6c826412e095) (lf 0x7f02d80fc036) (lf 0x6c826412e095) (lf 0x6c826412e095)) (lf 0x5f82e416e097) (lf 0x68833c19a0c9) (lf 8523604031)) (node (node (lf 0x1bc0be050027c134096) (lf 0x7c03c00f0070) (lf 0x1bc0be050027c134096) (lf 0x1bc0be050027c134096)) (lf 12953559227) (lf 51133398294557) (lf 3309863))) (node (node (node (lf 630801) (lf 10201653272) (lf 630801) (lf 630801)) (lf 0x3801800a404c008) (lf 0x6a833418a0c3) (lf 0xee074039c18c0a6)) (node (node (lf 99516339626131) (lf 98966247473176) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 0x6d833c1960c3) (lf 0x7883bc1ce0cf)) (node (node (lf 32437673615379) (lf 15033958496) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 14497259716) (lf 1974465)) (node (lf 0x1c00c00508270130090) (lf 34638576148511) (lf 69825364451415) (lf 3342661))) (node (node (node (lf 253969) (lf 14362402902) (lf 253969) (lf 253969)) (lf 0x1d00b805802a414c088) (lf 0x5180cc056027011c084006) (lf 0x6e03601ac09402a)) (node (node (lf 47832447000599) (lf 12886278184) (lf 47832447000599) (lf 47832447000599)) (lf 0x1e00c005882b0150090) (lf 13758980293) (lf 62129856716849)) (node (node (lf 2214830101) (lf 0x6d03500b4054) (lf 2214830101) (lf 2214830101)) (lf 0x6082e4152099) (lf 0x6f03601ae096) (lf 3293449)) (node (lf 29139809902627) (lf 0x7f830417e09f) (lf 0x7f837c1b609f) (lf 3309935)))) (node (node (node (node (lf 73733) (lf 12214902838) (lf 73733) (lf 73733)) (lf 56628003282983) (lf 12953559217) (lf 0xe106f03601a00a0)) (node (node (lf 1319057) (lf 12080783412) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 43985364615176) (lf 0x2d807003681a809802c)) (node (node (lf 0x1ac0b604f025c124086) (lf 0x7f02d00fc034) (lf 0x1ac0b604f025c124086) (lf 0x1ac0b604f025c124086)) (lf 0x5e82d414a095) (lf 14966972615) (lf 1040491)) (node (node (lf 6375858207) (lf 0x7303800cc060) (lf 6375858207) (lf 6375858207)) (lf 0xbe05e02ec1640aa) (lf 0x1f00e006c8358190098) (lf 3277079))) (node (node (node (lf 1630343) (lf 15704342533) (lf 1630343) (lf 1630343)) (lf 0x7382dc14e0a3) (lf 0xe206503181880c3) (lf 0x7783a41ce0e3)) (node (node (lf 46730922074131) (lf 15033573472) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 0x1d00d80648318188088) (lf 62129856897071)) (node (node (lf 0x5c8284132095) (lf 0x6b02e80ac03a) (lf 0x5c8284132095) (lf 0x5c8284132095)) (lf 0xb805b82c814c096) (lf 0x78834419a0c9) (lf 17114587327)) (node (lf 53328528777241) (lf 12685107373) (lf 0x2b805d02d015009801c) (lf 3244337))) (node (node (node (lf 630829) (lf 12080701492) (lf 630829) (lf 630829)) (lf 0x7482a414e0a5) (lf 0xd40660314184084) (lf 0x7c83a41ce0c9)) (node (node (lf 0x6a8274132095) (lf 0x640260090018) (lf 0x6a8274132095) (lf 0x6a8274132095)) (lf 0x1dc0be05802bc1540a6) (lf 0xda06703301960c2) (lf 0x7783ac1ce0af)) (node (node (lf 0x6d8274136093) (lf 16644571256) (lf 0x6d8274136093) (lf 0x6d8274136093)) (lf 0x7c82e416e0b5) (lf 14295793812) (lf 3162371)) (node (lf 23092294615075) (lf 69823216672815) (lf 0x5780fc06002f816809c01e) (lf 3342663))) (node (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 0x25406a01700b0056022) (lf 0x6b833c1920c7) (lf 0x7683ac1960ab)) (node (node (lf 47832447049751) (lf 0x7502a00d4028) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 15906480325) (lf 62129789599792)) (node (node (lf 6241361941) (lf 0x7803500e0054) (lf 6241361941) (lf 6241361941)) (lf 0x1f00b905b02d0150098) (lf 0x7083641ae0d5) (lf 3244301)) (node (lf 3557072931) (lf 0x7f82fc1760af) (lf 0x1c00df06d035819c09e) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 1105925) (lf 1204357) (lf 1204357)) (lf 0x49006802c0140094044004) (lf 0x1fc0c005f82e816c0ae) (lf 53332690051153)) (node (node (lf 1695879) (lf 16107044871) (lf 1695879) (lf 1695879)) (lf 0x7582ec15a0ab) (lf 0x73835c19e0c7) (lf 0xee07603ac1940aa)) (node (node (lf 0x5b826412e093) (lf 0x5d02d0074034) (lf 0x5b826412e093) (lf 0x5b826412e093)) (lf 12550824083) (lf 5302214727) (lf 16175177905)) (node (node (lf 10805813397) (lf 0x7303580cc056) (lf 10805813397) (lf 10805813397)) (lf 4228358203) (lf 0x7c83641ae0c9) (lf 3211535))) (node (node (node (lf 1220741) (lf 13422362629) (lf 1220741) (lf 1220741)) (lf 56628540203047) (lf 0x1820be05e02e01600a0) (lf 15772442787)) (node (node (lf 1812127763) (lf 1572881) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 0x6c832418e089) (lf 15906726061)) (node (node (lf 0x38010006402c014) (lf 0x6b02d80ac036) (lf 0x38010006402c014) (lf 0x38010006402c014)) (lf 0xbc05c02d4148094) (lf 53331750412365) (lf 745531)) (node (node (lf 14966595743) (lf 0x7503980d4066) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 14899962010) (lf 3195173))) (node (node (node (lf 0x420090028008002400c004) (lf 16644087928) (lf 0x420090028008002400c004) (lf 0x420090028008002400c004)) (lf 0x1cc0b6057029c144086) (lf 5704818755) (lf 0x74839c18e0a7)) (node (node (lf 46732801155093) (lf 16107044881) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 0x29406a02d013809804b) (lf 69826438291535)) (node (node (lf 0x1b00a004c8258128088) (lf 0x7802e80e003a) (lf 0x1b00a004c8258128088) (lf 0x1b00a004c8258128088)) (lf 31339772813337) (lf 1744981) (lf 2089153)) (node (lf 0x60828413a099) (lf 12953559213) (lf 53332690034719) (lf 3211583))) (node (node (node (lf 1286277) (lf 1572871) (lf 1286277) (lf 1286277)) (lf 0x7482c41520a5) (lf 56630151028807) (lf 0xf807803a41cc0c8)) (node (node (lf 0x1a80b404e0254124084) (lf 0x7502600d4018) (lf 0x1a80b404e0254124084) (lf 0x1a80b404e0254124084)) (lf 0x6082c415e0a9) (lf 5436448837) (lf 0x1fc0f007783a81cc0ce)) (node (node (lf 0x6d82ec136093) (lf 0x7003200c0048) (lf 0x6d82ec136093) (lf 0x6d82ec136093)) (lf 0x7c82e416e099) (lf 6308945942) (lf 3260675)) (node (lf 11476983971) (lf 0x6082fc1760af) (lf 0x70837c1b609f) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 1089553) (lf 1335431) (lf 1335431)) (lf 0xac0540294144084) (lf 0x1fc0bf05d02d815c09e) (lf 53332622934096)) (node (node (lf 0xce0570278120086) (lf 17046683655) (lf 0xce0570278120086) (lf 0xce0570278120086)) (lf 0x7582ec1560a3) (lf 0x1cc0d6067031c184086) (lf 7584194667)) (node (node (lf 0x6b82dc132097) (lf 0x6b02d00ac034) (lf 0x6b82dc132097) (lf 0x6b82dc132097)) (lf 32989107363876) (lf 14027448523) (lf 1859763)) (node (node (lf 1302559) (lf 0x7f03580fc056) (lf 1302559) (lf 1302559)) (lf 0x5f82f417609b) (lf 0x7083641aa099) (lf 3326223))) (node (node (node (lf 73735) (lf 14362386518) (lf 73735) (lf 73735)) (lf 0x5b82a414e0a3) (lf 40686628405315) (lf 884772)) (node (node (lf 12013707411) (lf 14227767313) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 0x6c832418a089) (lf 1957999)) (node (node (lf 88520954929301) (lf 0x7502d80d4036) (lf 88520954929301) (lf 88520954929301)) (lf 34088619008022) (lf 62128917192781) (lf 2089087)) (node (node (lf 12819095703) (lf 0x7803a80e006a) (lf 12819095703) (lf 12819095703)) (lf 0x6082f41760b5) (lf 53332555817045) (lf 3162407))) (node (node (node (lf 0x1900a8048022410c084) (lf 1105937) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 26940786647049) (lf 0x5100a804c0240114084004) (lf 0xee074039c1c40c6)) (node (node (lf 86321931657363) (lf 17046683665) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 0x6d83341960c3) (lf 0x7883bc1d60cf)) (node (node (lf 0x1b00b80500264128088) (lf 14228652116) (lf 0x1b00b80500264128088) (lf 0x1b00b80500264128088)) (lf 31339638497305) (lf 5704810516) (lf 2040033)) (node (lf 0x1c00a104f0270130090) (lf 0x1800bd05d02d015809c) (lf 69825498701903) (lf 3195205))) (node (node (node (lf 1679517) (lf 14227767303) (lf 1679517) (lf 1679517)) (lf 0x1d00b805802a414c0a4) (lf 56630687948871) (lf 0xf807803a41900a8)) (node (node (lf 47830433718291) (lf 98967321215016) (lf 47830433718291) (lf 47830433718291)) (lf 0x7883041620a9) (lf 7315497029) (lf 0x1fc0f0077839819c0ae)) (node (node (lf 0xda05d0270136092) (lf 0x7c03200f0048) (lf 0xda05d0270136092) (lf 0xda05d0270136092)) (lf 0x5c82d4152099) (lf 0x6f835c18e097) (lf 3178761)) (node (lf 15235113123) (lf 0x6082fc16e09f) (lf 0x7f837c1b60d7) (lf 3309933)))) (node (node (node (node (lf 1597603) (lf 12080021509) (lf 1597603) (lf 1597603)) (lf 30239321546787) (lf 12953575601) (lf 15101321433)) (node (node (lf 401425) (lf 11274616849) (lf 401425) (lf 401425)) (lf 1417261) (lf 43985364631620) (lf 7315742765)) (node (node (lf 0x6b82dc13e097) (lf 0x7502d00d4034) (lf 0x6b82dc13e097) (lf 0x6b82dc13e097)) (lf 0x5c82d4166095) (lf 13893198023) (lf 16712016057)) (node (node (lf 6375612447) (lf 0x7803680e005a) (lf 6375612447) (lf 6375612447)) (lf 0x5f82ec16609b) (lf 0x1f00e006c83581a80c8) (lf 3277077))) (node (node (node (lf 1122439) (lf 15033475168) (lf 1122439) (lf 1122439)) (lf 0x7382dc1520a7) (lf 13624729795) (lf 7382818886)) (node (node (lf 0xb204d0258128093) (lf 14630469649) (lf 0xb204d0258128093) (lf 0xb204d0258128093)) (lf 15906218149) (lf 0x1d00d8068032418c0c4) (lf 62129856929839)) (node (node (lf 0x6c8284132097) (lf 12886425658) (lf 0x6c8284132097) (lf 0x6c8284132097)) (lf 0x5f82dc14e097) (lf 0x70834419e0c9) (lf 69826371108926)) (node (node (lf 1318945) (lf 0x7f03c00fc070) (lf 1318945) (lf 1318945)) (lf 0x5e82ec16a0ad) (lf 53332555767885) (lf 3162411))) (node (node (node (lf 368645) (lf 11274616839) (lf 368645) (lf 368645)) (lf 0x3801800a4048008) (lf 0x6a83341920c5) (lf 0xee073838818c0a6)) (node (node (lf 0x6a827412a093) (lf 0x5b026006c018) (lf 0x6a827412a093) (lf 0x6a827412a093)) (lf 12819226791) (lf 0x75833c1960c3) (lf 0x7883bc1ce0af)) (node (node (lf 0x5d827c13a09b) (lf 15436611686) (lf 0x5d827c13a09b) (lf 0x5d827c13a09b)) (lf 0x6082e416e0b5) (lf 0x6c0354188094) (lf 1843393)) (node (lf 1335331) (lf 69823216705591) (lf 52232909938719) (lf 3162439))) (node (node (node (lf 385041) (lf 14630469639) (lf 385041) (lf 385041)) (lf 0x1d00b805802a4148088) (lf 0x67832418e0c3) (lf 0x7783b41d60cb)) (node (node (lf 30238650327059) (lf 0x6402a0090028) (lf 30238650327059) (lf 30238650327059)) (lf 12282405043) (lf 15906480331) (lf 62129722499121)) (node (node (lf 4093911069) (lf 0x7003500c0054) (lf 4093911069) (lf 4093911069)) (lf 0x7c82e4152099) (lf 0x6c035c18c096) (lf 3326217)) (node (lf 2751766563) (lf 0x5f82ec16e0af) (lf 0x7f837c1ae0cf) (lf 3342703)))) (node (node (node (node (lf 172037) (lf 12482723845) (lf 172037) (lf 172037)) (lf 56628540153895) (lf 12953559201) (lf 15772475619)) (node (node (lf 1450129) (lf 12214255633) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 0x6c832418e0c5) (lf 16175177963)) (node (node (lf 1253401) (lf 0x5d02d8074036) (lf 1253401) (lf 1253401)) (lf 0xbc05c02d41640a4) (lf 16040714439) (lf 1040475)) (node (node (lf 0xbc03e010007c034016) (lf 0x7503800d4060) (lf 0xbc03e010007c034016) (lf 0xbc03e010007c034016)) (lf 0xbe05e02ec16409a) (lf 0x1f00e006c8350190098) (lf 3211553))) (node (node (node (lf 1122313) (lf 15704563818) (lf 1122313) (lf 1122313)) (lf 0x7382dc15e0a7) (lf 1613893) (lf 0x74839c1c60c7)) (node (node (lf 46731190509587) (lf 15435874321) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 0x1d00d8068032418c088) (lf 69826572574799)) (node (node (lf 0x6c8284132095) (lf 0x6d02e80b403a) (lf 0x6c8284132095) (lf 0x6c8284132095)) (lf 0xbe05c02dc14c096) (lf 0x7883841a20c9) (lf 0x7f83b81bc0be)) (node (lf 0x24002100f0070030010) (lf 12685107357) (lf 1826911) (lf 3309873))) (node (node (node (lf 0x21804c0160070020004) (lf 12214255623) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 0x7482c41520a7) (lf 0xd4066032018a084) (lf 0x7c83a41ce0a9)) (node (node (lf 0x6a82d4132095) (lf 0x6a02600a8018) (lf 0x6a82d4132095) (lf 0x6a82d4132095)) (lf 1450033) (lf 0xea06703301960c2) (lf 0x7f83bc1d60cf)) (node (node (lf 0x6d82ec13a09b) (lf 17047224446) (lf 0x6d82ec13a09b) (lf 0x6d82ec13a09b)) (lf 0x6082e416e0a9) (lf 0x6c0354188094) (lf 3187075)) (node (lf 11208532131) (lf 69823216672799) (lf 0x5780fc05f02d015809c01e) (lf 3162443))) (node (node (node (lf 1433745) (lf 15435874311) (lf 1433745) (lf 1433745)) (lf 0x5d82bc15a0ab) (lf 0x73833c1920c7) (lf 0x7783ac1c60cb)) (node (node (lf 0x45806c01e00c005c024006) (lf 0x7802a00e0028) (lf 0x45806c01e00c005c024006) (lf 0x45806c01e00c005c024006)) (lf 12550856883) (lf 0xec06803341940c4) (lf 62129655382064)) (node (node (lf 6241624093) (lf 0x7c03500f0054) (lf 6241624093) (lf 6241624093)) (lf 0x1f00c005c82d8150098) (lf 0x6c835c1aa0c9) (lf 3260685)) (node (lf 29140078370853) (lf 0x7f82fc17609f) (lf 0x1fc0e006f83681ac09e) (lf 3195259))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c0b4807d00e5 0x24224ddc027015a 0x26fe49089bd8692 0x156a4e0c343063e) (w 0x8dc32949c381be 0x271e0878576938b 0x1a0a4e4c3630299 0x1ea4e5c4350866)) (q (w 0x20043c349cd8f0e 0x273e002807b0ec2 0x25524e8c225044e 0x135421e49d38e8e) (w 0x15c24ebc47713ab 0x1c3c4e249d98902 0xbe41d7839e938b 0x27762f985a493b7))) (q (q (w 0x1a9403949df89b2 0x11842b249e18d4e 0x27961f5895493c7 0x7cc31749e7873a) (w 0x27ae3fe877893d3 0x144f6c05f0eba 0x1894313801893df 0x189426d868893e3)) (q (w 0x27d63ae800493e7 0x1dea4fbc6b10c71 0x27ee02f89f98ec6 0x1b7c04747878f0e) (w 0x1c7c4d289fd8dc2 0x640b381611322 0x1a2434386250c4e 0x27fe45e887d106e)))) (q (q (q (w 0x26441de84d300e5 0x280645e88370e3e 0x2782501c3b512a9 0x27fc38f899102be) (w 0x23c36f851b134a 0x22f443e883705b6 0xff44d249ff8356 0x135c4c8808f0e3e)) (q (w 0x281645e887d09b6 0x20dc0af89e113e5 0x27843964a07917a 0x282641b88bd02ae) (w 0x238c23c85890aed 0x3ac07d80ed130a 0x1d7400280c10152 0x17c4b387790ebe))) (q (q (w 0x15744bb844d0896 0x18b40fe8205087e 0x24ac489868d0c5e 0x20d417f82f90e5a) (w 0x20d621488bb10f6 0xe744ff8a050d15 0x21f44f88151106a 0x5ac0c18173106e)) (q (w 0xc144f348359412 0x1c7c4d288350032 0x20d641b887d1322 0xe744ff89e10d09) (w 0x57c5038019060a 0x21f441b89f1106a 0x27944d24835917a 0xc1c4c8839d0e3e))))) (q (q (q (q (w 0x20d6501883502ce 0x1a2c15c84f700e5 0xefc50049e58d0a 0xc14183801893cf) (w 0x136c4f383a313ff 0x20dc38f89910b56 0x1ca500c83510fa 0x1344501c3bf077a)) (q (w 0x2782503c8bd106e 0x281c3448a09877e 0xe9418283070032 0x21f441b83ff0742) (w 0x28044d28835117a 0x1a1441b8a08940f 0x28044d28a0713fa 0x62505c87d117a))) (q (q (w 0xe841828307140a 0x27f43458a0b0746 0x20dc50089a5140e 0x280641a88bd10fa) (w 0xff404784cd1405 0x20dc4f389a507fe 0xe8c1d288bd10fa 0x280e41a8a010e1e)) (q (w 0xffc4fe8a090d0d 0xe9445e887d106e 0x20d4500870f0746 0x16ac4c849fd9406) (w 0x280c4fe89a50e3e 0x8144f64835906a 0x89c4e649ed800a 0x2806060854c93fb)))) (q (q (q (w 0x2692501c61f0e21 0x281e38f8a0593a6 0x1692505c5ab1322 0x2784506c6830a42) (w 0x59c0af808f13e2 0x269438f899102ca 0x21f441b8a0b13a6 0x282e41a828d117a)) (q (w 0xcba507c44b0a95 0xfa41cf4a1181ea 0x28560b385a69427 0x285e1cf81b30b4d) (w 0x640478167060e 0x279c4c884db09b2 0x22f443e88370e3e 0x282c41a828d051e))) (q (q (w 0xffc2fc873e906b 0x20d641a8a0493cf 0x282e07e80fb13a1 0x18c250cc6230e21) (w 0x1c745024a1b887e 0xe8241ac835133e 0xe4c2d34a0584fe 0x13dc1568072943b)) (q (w 0x136c1478018943f 0x1cc13f808e9443 0x57c0b284cf09aa 0x1cc265808e9447) (w 0x288c00c82830512 0x288e0af816702ca 0x10ee21d86230031 0xc92512c2db011d)))))) (q (q (q (q (q (w 0x18c405c8a2783e6 0x197c3294a298a9e 0xa3c3454a2b8462 0x1b9428f808e945b) (w 0x289628f8a24945f 0xcf2518c44b0c61 0x15da519c2f706ba 0x11bc2b24a358afe)) (q (w 0x1fe43ed4a378ba6 0x28e624086528fb7 0x11bc2b2850d0c6d 0x28f62408a349477) (w 0x28fe010801f0625 0x1fe43d94a41902e 0x291623386369487 0xcf2523c5ef0af5))) (q (q (w 0x1ca524c2f706b2 0x1abc3284a4b878e 0x293e2f8857a949b 0x294617b83570675) (w 0x294e011801f0a9d 0x29562f684d90b59 0xe7a52bc2ff0675 0x136c2d54a598776)) (q (w 0xbfc1da839e94b7 0x297e2fb808e94bb 0x1ca530c4570aa9 0x17842ba46ab8d56) (w 0x2996230863694c7 0x193a533c2d7011d 0xfec1cf4a698902 0x8dc3284a6b85fe)))) (q (q (q (w 0x295e1f28a5694db 0x18ea537c6b90c71 0x1ae431b4a7188d2 0x29461f88a5094e7) (w 0x18c2354c6a90d55 0x1cda355c0230042 0xb541ce4a758b9e 0x29e60b383a494ef)) (q (w 0x14c453dc5bf0c25 0x29fe298849c94fb 0x16b2540c4310915 0x1c3c3424a8382ce) (w 0x2a1e2988612950b 0x1db603d876d0f1d 0x1e3e17c83af063d 0x18da544c2e7084d))) (q (q (w 0x1fcc3e44a8b88d2 0x1ec1f087c98f16 0x2a3e529882a951b 0x1942548c61f0c9d) (w 0x84c1964a938426 0x2a5e2e08610952b 0x82c54cc22d04e5 0x2a7617582769537)) (q (w 0x15da51fc349147d 0x11fc3274a9f8b02 0x2a8e1e283209543 0x2a961ba81cb0299) (w 0x9d2525c3c91495 0x2aa61af8aa7846e 0x1172059c0b30231 0x1f7a555c43309ea))))) (q (q (q (q (w 0x11a42b247df8ffa 0x27d63af89f4955b 0x18b2557c5a51171 0x31c2a64ab18896) (w 0x109c1f288a09567 0x2741a18349156b 0x17145574ab7813e 0x1c744684aaf8b7e)) (q (w 0x2aee1018a309573 0x229255ec77900bd 0x19843274abf8e4a 0x2b0e2e585649583) (w 0x2312562c68f1561 0x3c44e84ac78e3a 0x2134406809101da 0x2b2e1af88a89593))) (q (q (w 0x153a566c3f11151 0x30c1884acf818e 0x2b4e109863895a3 0x2b5638e874311a1) (w 0x1eec1714ad7918a 0x153256cc2bf0122 0x2fc56dc31102fe 0x1f3c002805f089e)) (q (w 0x2b643b187610ef6 0x139c249826d0686 0x1be437d82130856 0x26c04886390c6e) (w 0x924426880d013e 0x1f3e29886f88ef7 0x113c56cc0bd0251 0x1dc43e98005008e)))) (q (q (q (w 0x1d8c3b48ac90eba 0x1eac44a88a10ebe 0xdbc1ac87a50f4e 0x1dec1a1889d040e) (w 0x124c281829b04da 0x84c0ec842b09ce 0x18e431b86f90df6 0x27c04d80910c5a)) (q (w 0x9240f9884d101a 0x2b5c464868f0d62 0x3d41984763918a 0x15f444a88b50ed3) (w 0x1dee45883430b1e 0x11843e9c0f50ad1 0x160c25d8895116a 0x1dec22588ad0b26))) (q (q (w 0x26c13882770426 0x10fc0f980a1013e 0x17c4f587ae8ef7 0xa6c16181750456) (w 0x1bfc37c81290256 0x7642b48493092a 0x3d4426880d0122 0x22d41a680f50662)) (q (w 0x22c42c7857d112a 0x19844568ab10892 0x18ac46082490ef6 0x12561a683308927) (w 0x191439f83d10665 0x27c04d826d04ee 0x1dee1a183308667 0x16fc2e588d10666))))))) (q (q (q (q (q (q (w 0xcce45a88bd0ace 0xc441d384271151 0x2e42cb80df113a 0x26c13b81450cc2) (w 0x27ae1e8809f013a 0x1cfa3c3c78700f5 0x1bd635786f514f6 0x27ac56ec3751151)) (q (w 0x22540758713065a 0x22d40f9833301ea 0x198406f859693d7 0xd2413b8145113a) (w 0x3d444a89eb0686 0x27404d833301d6 0x22d438981f3013e 0x198456e859c8667))) (q (q (w 0xccc109827104da 0x23040f9809f0136 0x49a199c4930e26 0x17c10380c3037a) (w 0x1ebc3af87790f4a 0xa6c16188950456 0x22c437f86f90b02 0x22b455884490a62)) (q (w 0x9c413686610686 0x26c048821303b2 0x7cc426880d013e 0x27ae31588c10492) (w 0x22c42c084951129 0x9dc33088ad1562 0x27c04d89eb0ef6 0x22f431588c103e6)))) (q (q (q (w 0x1ad43c349eb8926 0x64c0bc829b0586 0x184c30786ff0df2 0x22b42df84490a62) (w 0x9dc32386610af6 0x27c04d809104da 0x18ac0f9884d101a 0x6f437a4add81d6)) (q (w 0x1e143af877900be 0xcb407883d100f6 0x1acc35b889511a2 0x22c437c85810d6a) (w 0x24455884490a62 0xa6c315884d101a 0x198424084ba8deb 0x1d8256fc0a10136))) (q (q (w 0x143d887619002 0x22540ec822b01da 0x1be42c086f50d6e 0x110429888b10dfe) (w 0xd0c56f88ad1562 0x22f419989eb15ba 0x924426880d0926 0xcce315843f1182)) (q (w 0x228411b8acb04d9 0x26c56b88c90666 0x23040f988c5013e 0x1a3c31643338ec6) (w 0x124c56a88c88927 0x9da199c333118a 0xccc466865f0e32 0x27c04d87631182))))) (q (q (q (q (w 0xdb4454433383e6 0x1c6617c8abe8deb 0xc7c3b1c3bb157d 0x231438c86f513d7) (w 0x2264101889d03e6 0x1c644f546f58666 0x3144f749eb918a 0x21344068091017a)) (q (w 0x2b2e3b18324957f 0xc7c19382fd01c9 0x18b256ac0611022 0x1a5634a8ad7889a) (w 0x2b7617d82fd0031 0x27aa56fc3c51151 0x2264101889d03e6 0x2ac445849eb8666))) (q (q (w 0x2b862c48581115a 0x2b8e45483571141 0x2b961a1812901da 0x4b457281bd13dd) (w 0x2034048855d0172 0x18ea572c343109a 0xd5c4544ae7843e 0x1a343964ae9913a)) (q (w 0x2bb621f855c95d7 0x2314577c7190649 0x11242208ae495e3 0x2bce3aa88c895cb) (w 0x2bc42a98ae50926 0x22b402088c5078a 0xdfc2be88bd0afe 0x22d444c889d15d2)))) (q (q (q (w 0x1d543564ae5912a 0xc9417b872d06fe 0x227456f806500c6 0x22640f9820313d6) (w 0x2322574c6f50666 0x22b4558868f0ea6 0x2bac3164af18b06 0x17c2dc854c95eb)) (q (w 0x143ae875f0ef2 0x20340488af5088e 0x22f257bc695109a 0x3940518af715e2) (w 0x204457480b90636 0x22c444e88c500c2 0x1bd445a89eb15ca 0x2264101820103ee))) (q (q (w 0x1cb237ac1f30666 0x1bd4570868d0ec6 0x80c44e88c5116a 0x2b2a37ac3331132) (w 0x1d8c44e4acb8286 0xccc44c87638406 0x111c55f4ae1918a 0x2afe34a854b0a9a)) (q (w 0x17c2da85ab1171 0x137c3ae875f0ef2 0x5405180ad000a 0xc9451480e5088e) (w 0x2b2c44a8abf15c2 0x20403280611022 0x7cc426880d0122 0x227445886950e32)))))) (q (q (q (q (q (w 0x226410081f70406 0xc7a3aec8c50666 0x231438c875d15be 0x2264101889d03e6) (w 0x93409447198666 0xcc4450475d8662 0x4a412688a906ae 0x1124316424d8686)) (q (w 0x93407a8ae28ebf 0x27ac101889d0172 0x2bbc37a83331132 0x80c44e81f3118a) (w 0x2bba126c3331132 0x2314126889501be 0x1c64101889d03e6 0x22643b183331132))) (q (q (w 0x18e2126c8c50666 0xed445243338d5e 0x26c11b826c8deb 0x14c437f4719813e) (w 0x1de61dd83248ec7 0x23124f5c4df0b59 0x8f43294a299572 0x2afe11e86569573)) (q (w 0x28a4565c7471151 0x2b860cd86129453 0x18da571c3a70e59 0x17043074ae58d5e) (w 0x2bbe07a856695d3 0x18c2578c44b1159 0x12e45784af78406 0x10e421a84ba95e3)))) (q (q (q (w 0x4c00a862895f3 0x2bf6112863895f7 0x53257fc1750c21 0xd4c44a8b01821e) (w 0x2c0e04e809b0686 0x2c1608783610299 0x183a583c203061d 0x87c31c4b098a62)) (q (w 0x2c3606383129617 0x18b2587c5870e35 0x1c844524b118d1a 0x2c563aa88a89627) (w 0x10fc25c4b179192 0x2c6e101862e9633 0xdfa58ecafb0e21 0x2a7a58fc37901be))) (q (q (w 0x11845724a9f821e 0x28b63138a2c95cb 0x18da590c3d10659 0x12043344b238d62) (w 0x160406f814e964b 0xd241a6889d112a 0x2c9e04e809b0686 0xf44594c3a7084d)) (q (w 0x2cb617c839e9657 0x159a597c6ef0d05 0x3ac2b54b3181d6 0x2cd6075832e9667) (w 0x93459bc68f0c5d 0x2cee21f862c9673 0x51259ec4b91159 0x11a42b44b3f81d6))))) (q (q (q (q (w 0x2d0e3c4807a9683 0x2d161978a0b0659 0x125a59ccb391189 0x22825a3c4690a62) (w 0x2252581cb271606 0x114c2474b27828e 0x214404084bf0982 0x1c425a4c0a10136)) (q (w 0x2c41cf4b4b93e2 0x2d3e08c80b3169b 0x2d46298844b092d 0x1be25a9c375084d) (w 0x4642bd4b558d5e 0x23425abc015090a 0x2d40b44b599596 0x230430f88c496b7))) (q (q (w 0xe925aec6b90d66 0xe7c5894b5f8d02 0x2d8e1e88b3496c3 0x16b24ecc57f13b1) (w 0x1d444544b658d02 0x2da617f871096cf 0x2b76408885115b9 0x26c23084691679)) (q (w 0x84c31d4b3d8142 0x53c055811c96d7 0xfec1a04b6d829a 0x1e2c3f9879c96df) (w 0x157207fc07b01fe 0x137a5b8c0270056 0x1ff43c24b738866 0x2dd639289428f0b)))) (q (q (q (w 0x23a5bbc1af0af5 0x21a40474b79911a 0x9c015855a96f7 0x299e01d8a6696fb) (w 0x2dfe48b8725120d 0x2e061f7810b0675 0xc8c18f818b01c9 0x1bc03883ce9707)) (q (w 0x106c2088338970b 0x2e262818564970f 0x28925c5c5c90c26 0x188c55c4b8d87f2) (w 0x2e3e234856a9573 0x101e2048089080d 0x1026037806d0d59 0xce25c8c23d0681))) (q (q (w 0x1ff43eb4b93846e 0x11c45cac7b90faf 0x2e663a3894e972f 0xb8c03d87850f71) (w 0x109c1d989e49737 0x27925cec2cd05a2 0x27961d2839d030a 0x25e417f8ad30671)) (q (w 0xd7c17f8339046e 0x2e7e2e5856695a7 0x3ac3ac8ba192ee 0x8dc4bc86b912fa) (w 0xd7c52b833915a6 0x16fc2b34ad385fe 0xcce199873e9747 0x84c52b80eb1746)))))))) (q (q (q (q (q (q (q (w 0xbfc19c823712f2 0x2b4e569898106be 0x25ea199c5f70665 0x8dc4bc86c31696) (w 0xbfc19c8a57022a 0x18e4438882d06be 0x8cc04783331302 0x295c08b88711162)) (q (w 0xce4109823712f2 0x2b4c4b9835f05fe 0x17b438f89748667 0x7cc16f826c95a7) (w 0x1d5c4bb4b4b8df6 0x2e963aa897c9747 0x1240e585930299 0x6840c081ce974f))) (q (q (w 0xb7c109826c9753 0x2eb62f7873e9757 0x1bec31c81f31755 0xa344f94bab8c5e) (w 0x17b45d5808f0d1a 0x1c444ff84790ae2 0x1c7c4bd897513e2 0x21c4458882d0e3a)) (q (w 0x11e42b849f18d72 0x162408689f0975f 0x26044b981090092 0x28842d249f18e8e) (w 0x1c7438f897b12ea 0x12f2510c871105a 0x6423c8a1b9436 0x9dc13a81f303be)))) (q (q (q (w 0x27c44be82ef0cc6 0x20b42c480490212 0xe824f8c97310e2 0x4642f881a91442) (w 0x288638f897510e2 0x28845a6c3071699 0x28864c083b50666 0x2d3e0d1841f169d)) (q (w 0x1d1c4b989f11441 0x2886056839e93e3 0x1fe437e87bd05c5 0x113c25c87d10a4a) (w 0x7cc318843f0856 0x84c113846104da 0x1a6434d8a6f14e6 0x1ae424882491756))) (q (q (w 0x20ac4be87471302 0x10941998925115e 0x1ef62c48049029a 0x286e31d84611435) (w 0x286a5d5c2f90739 0x9d413b821303e6 0x53421287bd0cc6 0x27c44b985890092)) (q (w 0xe7c5d484268f7b 0xe8415482109437 0x286c5d482f9060a 0xe725d8c26d084e) (w 0x17c44ba4bb3851e 0x22c4569871f011e 0xb9c2bd8ad390e2 0x12d41da8bb1176b))))) (q (q (q (q (w 0x84c23085770b06 0x1d1c4c08a6f14e6 0x22c4416866312fa 0x279c52f873e896b) (w 0x84414383a094bf 0x109c17c83051752 0x25ec1da87571436 0x9bc0f9862f0d1e)) (q (w 0x11845da88b1105a 0x2e945378a730426 0x25cc25a87471302 0xf8a25ac7bd13e2) (w 0x1aec35e807b0f92 0x434289808e87c7 0x12fc11a85770ae2 0x12042c4804904ea))) (q (q (w 0x198458747bd8cc2 0xed45a784268f93 0x12d44bc87bd0666 0x27c6458887112e6) (w 0x194c2bd823515a5 0xed43ab8a1b0e1e 0x26043de89f11162 0x120443888b10e8e)) (q (w 0x25cc25a89790cc2 0x23c28985708f7b 0x1624024810d097e 0xcc24f8c8711162) (w 0xe7c38786530426 0xd345a681190352 0x1f244bf89f111be 0xccc492887101d6)))) (q (q (q (w 0x12d44bc86610902 0x1ef420e82e712e6 0x27c639c8a5e8f93 0x260250dca9112f5) (w 0x27c62bd89f115a6 0x22c43de82e70f92 0x25cc25a89790902 0x1acc50d44b590e2)) (q (w 0x3ac4f847bd8d5e 0x1f2643888b10662 0x12d44f8c7571741 0x1d1c4c04a1b81d6) (w 0x297a50dca1b14bf 0xd340954b0f93e2 0xfc02488df01ea 0x11b450589f0969f))) (q (q (w 0x26045398a6f08de 0x22bc415886f0e8e 0x198c4be866112f2 0x20ae1998925096a) (w 0x25ec30f86db0c9d 0x70c047847f0e3a 0x12525d0c8711162 0x8d45d088df01ea)) (q (w 0x2e941098a6f12f2 0x2d3c13a87471302 0x109c0db875112fe 0x20ac1998925096a) (w 0xcac39b4b4f876a 0x172c4f886b914de 0xccc49287471302 0x27c607a89f08657)))))) (q (q (q (q (q (w 0x2e8602485950299 0x25e430f89e30ca5 0x172c38e897b0656 0x62195c7471302) (w 0x296a510c9ff1442 0x1c7c047897502ca 0x288423d864f0db6 0x29bc4bc861f0462)) (q (w 0x1c744bd832b0426 0x5144bb87471302 0x22c44168049174e 0x107421282e710e2) (w 0x2d3c41582ef12fa 0x2c3a195c4b51436 0xcac46f882b81ea 0xcae1998925096a))) (q (q (w 0x12d60f481e70739 0x51250dc1b7084d 0x7841084a218092 0x2b40c180e6961f) (w 0x2e9e05c8310969f 0x14ac5cb4bb1874e 0x1be4102842b05c6 0x2e5e317862d0df6)) (q (w 0x2e5a5dac28d0739 0x29cc35c822715d6 0x25dc5cc898114de 0x924457886f0eae) (w 0xda4486841b0922 0x25e41958333124a 0x2e66331897d0cc2 0x1d1c4c087350acd)))) (q (q (q (w 0x237c5cc80f5065e 0xd0c199892506ea 0xafc1964b998656 0x12045484bb78582) (w 0x1ae4359897912f6 0x27cc4ff4a918d5e 0x288c2d34bb9873a 0x2ee41468ad30b4a)) (q (w 0x20b4346868f12f6 0x1c7c4ba88711162 0x2e5e5cb8a729773 0x194c32a870f14ed) (w 0x2e5c4bc8481046a 0x924457886f057a 0x29de4b98a910922 0x2e5e5378227172d))) (q (q (w 0x10ec5ddc1a90b59 0x84c5a686530232 0x25e424087c90af6 0x2ee453b8ad3172e) (w 0x1d5c4bb871f12ea 0x20b43a389811522 0x92443888af10de 0x243420d83750922)) (q (w 0xd0c199892506d2 0x10ee4b98b990656 0xe723e4c7f90fa1 0x10ec5d247d1950a) (w 0x17c4fc87ba8877 0x20ac21d49f985c6 0xccc492837511be 0x14ac37e432b8656))))) (q (q (q (q (w 0x1d863b080048877 0xa3c415c1610031 0x1fb43c04a77873e 0x27fc4f2478180be) (w 0x16942d384db1446 0x184c2df85c512ea 0x288e43888b1105a 0x29da415c82b073d)) (q (w 0x12143e8808f13fe 0x1bfc32b868d090e 0x109c16f82e704be 0x22c44168a23036e) (w 0xcac4b0853110e2 0x1acc4bd861f0d5e 0x1bfa3e8c6b912f2 0x6dc21382df15d6))) (q (q (w 0x25cc2e58a778c26 0x258429883b50fa2 0x2ee44b947d18656 0x109c0db86130b96) (w 0x1f4437c86fd05be 0xed43ab89770a62 0xcac4b087471302 0x23c4ff882a8fa3)) (q (w 0x12140db84b5173a 0x193c5118651090e 0x1acc4bc897b0c3e 0x22c441686af0d72) (w 0x2ee437c482b90e2 0x25dc298882b13ff 0xcac4b083b50eae 0x1f463a389810fa2)))) (q (q (q (w 0x14c42e583b514ed 0x25843e8897312ee 0x1d5c3a389810656 0xc4c0fe822a8fa3) (w 0x126c09181250662 0x21bc130865708c2 0x4964bc83430492 0x118419881230935)) (q (w 0x494328864f0426 0x1ec3c487f90f66 0x25ec30f8a230376 0x1ae435f86b312f2) (w 0x22bc43786af0d82 0x14c44ff85310686 0x243420d875712ee 0x237c199892506d2))) (q (q (w 0xcac4b087d106ea 0x27c44b9412594be 0xdd446f8a5f024a 0x49619989250fa2) (w 0xb2616482c70659 0x184a092c1251749 0xab4149432b8a4a 0x1e163c2807a8667)) (q (w 0xc3a3c4c2870739 0x1bea14ec29d0536 0x1a8c03947b38d1a 0x1c744bd46a38d42) (w 0x20ae0d6839e8fa3 0x16aa4f8c307073d 0x1240a749ff8cfa 0x297e1a38a109447))))))) (q (q (q (q (q (q (w 0x25cc53bc47d0ae1 0x2a1639b85bf0b96 0x29542bd80b10231 0x25d44b9858908fa) (w 0x25ec38f85bf0b96 0x25dc38e8737150a 0xfa404783d10eae 0xf9443888b107ce)) (q (w 0xfac4c0897d0d72 0x2e6a542c979024a 0x1cdc14f82270ba2 0x14c437e86f914de) (w 0x2a144b08ba30d72 0x924457886f12fa 0xfa4047850107a2 0x260443888b107ce))) (q (q (w 0x4941f2892507d6 0x29a2542c75512f2 0x25ec4b9861f0db6 0x1ef439b871d0b96) (w 0x1692548c47f0cc2 0x2e5e2f68ad389b2 0x1acc4bd871f12ea 0x2db457788de9733)) (q (w 0x2e644b985970b96 0xf9c1f4808f04c6 0xf9449288711162 0x4941f589810c0a) (w 0x121c561897284c7 0x187c32b4ac388c2 0x1acc131897b16db 0x2b0c20c84130d5e)))) (q (q (q (w 0xfac4c08a850ea2 0x22c41f383e9011e 0x1a0a131c12510e2 0x2e6626c861f0db6) (w 0x1c744ba868d12f6 0x1ef25cec71f0df2 0x14c45618b9d04c6 0x23c1e88a9112c2)) (q (w 0x21c445883e707d2 0x49454283eb1302 0x4963aa8ba312fa 0x195a131c9e90f1d) (w 0x14d425c47bd890e 0x2a46024814c950b 0xbca561c2ff1725 0xac5554b9d854e))) (q (q (w 0x2dce27a8b729557 0x2ea25a7c027169d 0xa41074ba3813a 0x8460148210841f) (w 0x116222fc02b08bd 0xac22e44598056 0x90e01d824288bb 0x912123c03b048d)) (q (w 0x2740e842458076 0xbce04f82f283a3 0x472074c02701d1 0xec120411d8072) (w 0x46e01c811a8483 0x289208cc0390231 0x2740e74a25807a 0x13601b804c839f))))) (q (q (q (q (w 0x12a0eac09d03a9 0x2740e9404b806e 0x73604e81cc83a7 0xbc217ac09f05e9) (w 0x9c07342f1813e 0x39601380e481cf 0x1502071c02701c5 0x2842a245418142)) (q (w 0x13e01b804e8a8b 0x122a22dc02b08b5 0xf4246448b807a 0x122601e8488891b) (w 0x150a247c03d091d 0xe405945438142 0x2a0601e8a808167 0x2c3a5cec09f1739))) (q (q (w 0x7c0654b0f8552 0x11e00e80468197 0x112021c01d0085 0x188c515401d803a) (w 0x14ce04c8532808b 0x11ca227c023089d 0xd423a4473806a 0x11c601a847088eb)) (q (w 0x8aa114c0330451 0xc4081422b8066 0x81e01082068207 0x332171c09705c5) (w 0x2540df401f803e 0x4060188100819b 0x29620dfc03d145d 0xd845c04a2b85f2)))) (q (q (q (w 0x29661bb8ba0945f 0x2e325c0c3011721 0x1ac45454b8d807a 0x2d5e0088b569723) (w 0x274258ec0b51639 0xc450549d18066 0xf8e35c83e29417 0x123b2c7650009)) (q (w 0x1dac00247678ece 0x1dae3bf805e800b 0x17a3bec77d00bd 0x1e2c03d405f8f06) (w 0x1ee3c6807a8eff 0x1ca23c1c8030e51 0x1fec394478b900a 0x1ca63ff87288f1b))) (q (q (w 0x1eda3d7c7fd0f5d 0x1ff43c647b78ffa 0x1e4e40087928f1b 0x1f923d3c8010f4d) (w 0x200439447e59002 0x1dce3fc87728e53 0x1e6a3cac7f90f29 0x1fe43d4479b8ff2)) (q (w 0x1d963fc87648f53 0x1daa3b3c7f30ecd 0x1fcc3bf476b8fe6 0x1dd63f687748eff) (w 0x1e6203dc7ed00f5 0x1f2c3bb47998f96 0x1eb63e587ac8eef 0x123e0c7cb0f81)))))) (q (q (q (q (q (w 0x1f2c02f40058f96 0xe601c801880bf 0x62043c0870031 0xb400c47cb900e) (w 0xde01b8018805b 0x6201dc03b0031 0x20c00c403d807a 0x21604280188107)) (q (w 0x623f6c84f0031 0x21e400c47f390a2 0x1fee43280188ff3 0x623fec8590031) (w 0x215400c47ff9102 0x200e42e80189003 0x62402c86d0031 0x224400c4807910a))) (q (q (w 0x21464468018909f 0x6242ac87d0031 0x21a400c485990c2 0x2186438801890bb) (w 0x62432c8750031 0x3404740199112 0x3e007808e801b 0x23a008c011011d)) (q (w 0xbc023408f9016 0x10e0178042808f 0x11a00ec02f0039 0x24c02140478126) (w 0x76049801c8087 0x12a026c0250099 0x94027404b804a 0x202e1658b9c809f)))) (q (q (q (w 0x1f2a434c029161d 0x202401647cb8036 0xde0128036805b 0x1fca3f6c80f0fd9) (w 0x204404747f39022 0x20461f28a5c811f 0x1fea3fcc8330ff1 0x20543fe47fb9042)) (q (w 0x1ffe41d87fe8ffb 0x200a400c8131001 0x20a440248039032 0x201e41f8806900b) (w 0x2142419c84b109d 0x20dc42a483f908e 0x214640e8858909f 0x218242ac82510b9))) (q (q (w 0x20bc4324859905a 0x66421801890bb 0x210e34182ad0d15 0x2012430c4db0879) (w 0x219649183010606 0xc8c19082b5041d 0xf401d865690db 0xa4013832690e3)) (q (w 0x21e6037816890eb 0xc2401c803b067d 0x220608a833a90fb 0x16aa442c2fd0e21) (w 0x3845b9888982d2 0x13a446c5590aaa 0xbec107404f8136 0xc7a448c321064e))))) (q (q (q (q (w 0x297617d871103ca 0x12e2587c6210c9d 0x6c408d4b9d88ae 0x2e9631287109743) (w 0x2ea638087030d05 0x2ee604380830c05 0x17ee2ff808b0bf5 0x189c2ffc2fb0e21)) (q (w 0x2efe0448602977b 0x24d25e0c5210dde 0x2b9e48189ad15ce 0x5a25e1c0890c01) (w 0xf5c4904bc5835a 0x2f2628e848e978f 0x15da5e5c5130a85 0xa425e6c03d0072))) (q (q (w 0x14645e7c68b1086 0x1a8c3414bd1811a 0xa3c351868497a7 0x2f5611d86568d47) (w 0x2f5e040807d0c01 0x2f661a6834b11a5 0x2f64478835511ad 0x2f6e07a856a97b3)) (q (w 0x2f7607083c30641 0x2f7e297852b0f0d 0x12fa4f2c28f13c9 0x425f0c5130a3a) (w 0x1a1a5f1c5f70bf2 0x17044cd4be58502 0x260a5f3c9a5131e 0x26125f4c5c50b96)))) (q (q (q (w 0x2f9c5f489910baa 0x1c8438f893e97cf 0x23bc1a488f097d7 0xd2c1a8890491e3) (w 0xd4448448f191e2 0x17044874bed91ea 0x11342a54bef9222 0x1e8a5f9c5b717e3)) (q (w 0x2fde0668bf58ed6 0x266a5fcc79b1685 0x2ff63908bfb8e4e 0x44006800f0ff1) (w 0x25430948b99172 0x14c424d4bff8132 0x1e563ca877c9803 0x1e5e00f87670f2d))) (q (q (w 0x24c2601c70f0675 0x14c44b54c0595de 0x1f5c3e64c07935e 0xea40ff830e9813) (w 0xea6087833a83ff 0x16c4296c52d0c1d 0x1f363c287cc9817 0x303610e8219139d)) (q (w 0x15d2607c0cd0c29 0x304e2c08c11821e 0x305645f887f0f0d 0x1fc223ac42b08e9) (w 0x1d8a3f8c69d00be 0x16bc5074c178d1a 0x14b62db852c9833 0x27ea60dc35103fd))))))))) (q (q (q (q (q (q (q (q (w 0x2dca60ec5b90b6e 0x1fa42de4c1f8a32 0x80c3194c2180be 0x1a6429786f89847) (w 0x44006803a984b 0xeac0648310984f 0x189c14286849853 0x2564359895a9857)) (q (w 0x30be35c8956985b 0xcbc1648bf90201 0x110e221854a97f3 0x30742218a010ec9) (w 0x1e145a189cd157a 0x307422685509863 0x30ce3c289cd157a 0x30d616182c704a1))) (q (q (w 0x30de049809704ad 0x30e611e8487184d 0x30ee2c484810aed 0x8f42bd85ed184d) (w 0x741294c3d9872 0x79c1484c3f8432 0x2af422187609883 0x30742a680c5017a)) (q (w 0x804221c785139a 0x126622584989887 0x111c55e80bf0ec1 0x30742a6854b089a) (w 0x2452622c785139a 0x2472623c9190d72 0x142c2b24c498e42 0x312e1a88b068a17)))) (q (q (q (w 0x159a626c0cd1715 0x1e8c06640a7814e 0x3342948612989f 0x159a628c79f139a) (w 0x28fc40d40a5814a 0x314e007883e947f 0x4aa62ac00f0ff9 0x126a62bc199032a)) (q (w 0x200a62cc52908ca 0x22740068011001e 0x317610f832c98b7 0xf661ed83d91399) (w 0x30a21edcbdf181d 0x309455e4c0f86a2 0xeae1d58ad098bf 0x1184568c49b1155))) (q (q (w 0x24843aa893098c3 0xbc600886a98c7 0x11d424e4c65806a 0x38a23ac0410936) (w 0x94a633c183015a 0xbc0198c698406 0x31b611f865698d7 0x1842637c4ed0c1d)) (q (w 0x1e8a638c61309d2 0x16aa639c0cd0efe 0x136c4384c75835a 0x1c442d283030602) (w 0xe9c5754c778c3e 0x31e61a88b071846 0xc0463dc6270e21 0x2c240bc861298fb))))) (q (q (q (q (w 0x14bc5fa4c7f8a62 0x18443078193019a 0x3206181871097eb 0x16e4641c0c90a99) (w 0x31d663a85a4990b 0x1162643c51709bd 0x2562644c4310942 0x84c5374c8b8d1e)) (q (w 0x5340c381d0991b 0x31cc3094c8f8296 0x2645ef4c9197fe 0x325629888f69927) (w 0x52a64bc4f50b55 0x16042ac4c998172 0x2bb65768c789937 0x2bb263cc57f0aa9))) (q (q (w 0xd4410183130172 0x2bb639089031372 0x15923cbc0a50f2d 0x13bc37c446388c6) (w 0x65c30a4c9d8a5e 0x85437b83db0c1e 0x1e8c00e81dd04ae 0x1df43b587730eca)) (q (w 0x13bc2238549136e 0x28c431786310eaa 0xe244af80c70182 0x303c1018b070626) (w 0xd4457689811836 0x223c42489a51372 0x763908903119e 0x7410ac75112bd)))) (q (q (q (w 0x13d422c401d8e42 0x15541c4c43304af 0x1bde00e8c4887b7 0x1f8a576c35112b9) (w 0x15a2607c53300be 0x2c1264fc0350062 0x30da650c1cb0b0a 0x25c37e4ca38406)) (q (w 0x80c59b4ca58132 0x10dc28b8488994f 0x76c14c827c9953 0x9f6063831083b7) (w 0x194214cc43f0aa9 0x72c0a74cab8d9a 0x3c0088038995b 0x2f3e3878bce995f))) (q (q (w 0xcc2658c0bb0621 0x201a659c32f058a 0x46265ac6210c46 0x1b8c39f4cb78352) (w 0xdac3c74cb98bee 0x27b60fe89ec9977 0x22f4007800d109d 0x32fe41a8940997b)) (q (w 0xcca14cc2990c59 0x330659683a305a6 0xe92661c1a10c39 0xe8a662c39f0556) (w 0x17245ed4cc7855a 0x3326218848e97b7 0x16aa665c0b90ab1 0x16bc5594ccd82be)))))) (q (q (q (q (q (w 0x334639189b2999f 0xf2e1e583cd00e5 0x334e236846f139d 0x18ba66ac0df0641) (w 0xf144124cd7840a 0xed41844cd990ea 0x336e0048007078a 0x16aa66ec1ab0809)) (q (w 0x1b6c5e74cdf8a32 0x338e390882099c3 0x27ba672c84b05fe 0x324673c44d088e) (w 0x280410281fd19d3 0x33b6390884a99d7 0x2092677c71f0ff1 0x1d1c4254cf18ea2))) (q (q (w 0xc441d38af499e7 0x33de101831299eb 0x20ba67ccce31095 0x6b41d04cfb8ace) (w 0x120441d4cfd8366 0x34060de861499ff 0x1546189862b0aa1 0x2092681c28d0d09)) (q (w 0x108c0a54d058eaa 0x21744098589028e 0x1c07580fb01da 0x9c012800b0012) (w 0x341e33e83a08847 0xf441eb85ab0ff6 0x108c054832f02a2 0x1c2258549100a)))) (q (q (q (w 0x1cb4356800b0012 0x1cbc678875b19b6 0x341403580690652 0x108e1b5887482a3) (w 0x2f4684c8191026 0x5443fc4d0b8182 0x342c2a7854d0b5e 0x3414302875b19b6)) (q (w 0x1c67883290e5e 0x21620a8c00b0012 0x9c0a88d0b8aba 0x2c00480070056) (w 0xd2443a881882a3 0x1d6c66d81510686 0x1c678883f0c0a 0xca4682800b0012))) (q (q (w 0x66c4e641518e5e 0x16142ba4d0d93f6 0x5443ab88369a1f 0x1d1c4124151904a) (w 0x544689c84b1a23 0x206466d887482a3 0x34561a1834910aa 0x345e11983ed067d)) (q (w 0x240a88ce510a1 0x20943a380070016 0x8d417382dc82a3 0x33c468a883e99cb) (w 0xca40058009000e 0x273e22389ce9a2b 0x19844018b1b0ff9 0x20ec40282f90ca2))))) (q (q (q (q (w 0x1abc35c8ab10ff6 0xcb439b82130e42 0x1a345b8882d0e1e 0xca442a8cdb0e5a) (w 0x6468a8d111096 0x2400385bf1a0a 0x14ac6224d198016 0x18bc37c820503fa)) (q (w 0x203c404801b0e66 0x2dc44168757106e 0x215466d872d0d1a 0xf7468280190652) (w 0x1fec17c880307be 0x212c68c8d1b87ae 0x24003800b1a22 0x240038d1a9a23))) (q (q (w 0x152a689cd130016 0x342a68cc4e709d2 0x9c0bc81750a9a 0x2c00480070056) (w 0x3240628d089a17 0x120402088289a13 0x3d442e857b025a 0x1ff4400821f1076)) (q (w 0x206443a836906d6 0x2dc44168d090622 0x3ac1968d111a16 0x336c68a8d13065e) (w 0x24005800710aa 0x153441648758652 0x21d40bf817b16e2 0x72c2c9814690eb)))) (q (q (q (w 0x1842684c027004a 0x201468488370b96 0x2dc4416854b0896 0x204c3a3884b01d6) (w 0x3454689832f01ea 0x24005800710aa 0x8141648c329a13 0x18b431787370a92)) (q (w 0x1d5c41b8b8b0b96 0x2dc4396882d0d1a 0x203c404801b1a12 0x212c40180fd10ea) (w 0x3d440984230e8e 0x336c68a8d13065e 0x2c00388550652 0x176439b44238012))) (q (q (w 0xdd440a4cdb8d7e 0x6dc63981450436 0x203c4048027004a 0x24005800710aa) (w 0x336c2118d099026 0x3f407a87471096 0x3ac1968d050032 0x215468a8d13065e)) (q (w 0x21d4004800b000e 0x14c45db86fc8847 0x1e7441b88290efe 0x4045fc8d0f0b12) (w 0x6440788091026 0x21742ba81511a0a 0x344c19780eb0846 0x2c00480071a2a))))))) (q (q (q (q (q (q (w 0x33fc2cf41019a22 0x11842ba8b710c6e 0x3444211885d0af6 0x3454689832f01d6) (w 0x2c004800719e2 0x12045b8859e82a3 0x640a886b91076 0x21742ba857b1a0a)) (q (w 0x344c19780eb0846 0x240038cf11a2a 0x47c3ab8d110016 0x2c004800710aa) (w 0x1e7635f8a748eff 0x1e742988ae10201 0x343c2c488371052 0x341400c877f1026))) (q (q (w 0x3ac211885d0aea 0x1c68a8d13065e 0x406688800b0012 0x20ec2408c011051) (w 0x47c09181510d72 0x6441b879d1a12 0x118443a832d1a0a 0x1d1c42581010326)) (q (w 0x3ac211885d0af6 0x344c1978d1110aa 0x2c00480071a2a 0x2400388550eae) (w 0xd4c13e41018016 0x21543a38cec8247 0x40442882ff1042 0x4060058009000e)))) (q (q (q (w 0x546075810f19f5 0xc92211c3af0739 0x9c014877f878a 0xed41ce48098202) (w 0x122a43ac3eb1043 0x206253ac57b0afe 0x3f42b348099012 0x2fe6237863695c3)) (q (w 0x33e2216c42d0989 0x9465644c58e8e 0x2e5c0474c01804e 0xb2c08e816b0526) (w 0xe7c1ce826d0352 0xcbc19883d10426 0x24003802901d6 0x4040348067004a))) (q (q (w 0x13141da881d0692 0x29f42914b9786ea 0x1b6c32388290a8a 0x23c12384d90cc2) (w 0xe740b582d10526 0x84c19683d1073e 0x1ac014826d04ee 0x4040348067004a)) (q (w 0x20dc26283b5103a 0x2400387550032 0x11fc25d406b8016 0x1bfc2928531100a) (w 0x187c36d86830d1a 0x24003825f048e 0xb7c01580250016 0x20a460b86828057))))) (q (q (q (q (w 0x148e330861f0db6 0x11b42a2ca0b0acd 0x18dc2c4882f0b96 0x1ffc33386b914de) (w 0x136401582730a46 0xa4c047816b0a02 0x1054173839f073a 0x6dc0e1806b05be)) (q (w 0xa45cb81450296 0x19c01380250036 0x1c4c080880f00d2 0x13141da881d0692) (w 0x1d1c4258757106e 0x1c1ba87550032 0x1f0a015c00b0012 0x1ae1d680678ed6))) (q (q (w 0x2acc2a7817f09da 0x23e063880f0036 0x31c13e83130542 0x4b4298804684fb) (w 0xd2413e44158c2a 0x148e5b8885884fb 0x24005838304fa 0x1c0158801000e)) (q (w 0x2074262800b0012 0x112427484968057 0xf7c078832e84fb 0x1e04277863081e3) (w 0x6c15283ad0f8a 0xc4c187817b101e 0xe0c10183491636 0x24003802b0ffa)))) (q (q (q (w 0x6e262881d0016 0x2022015c2410cad 0x31c67b401b8036 0x6c3a88846898b) (w 0x13a62e08aee8037 0x17662ec84650ac9 0xe92407c2930745 0x12e240ec28d07fa)) (q (w 0xa341d24a7d8ade 0x305e06080a8972f 0xe72656c2350ca9 0x6c4124cdb87fa) (w 0x33b6278854a8037 0x11a40e58b3f0ad1 0x94417859b0b2e 0x90a0e5c829004e))) (q (q (w 0xfec39f459b85ae 0x33de0878a56967f 0xb3c1794cfb86c2 0x1b7c2f9873e99ff) (w 0x34262c98c009a0b 0x328460085930395 0x20220e5c01b004a 0x1c0e5880106a6)) (q (w 0x151c1a1800b0012 0xc8c40c41cb8e26 0x72e0e588249033 0x30061f883e519f1) (w 0x2022650c8250036 0x32845c987fd06a2 0x1c0e5883b104a 0x6c080800b0012)))))) (q (q (q (q (q (w 0x16142bb41cb8686 0x202442a483b821e 0x2c004800706a6 0x6c080833a9013) (w 0x20bc2e58cf299f3 0x6c67c810f02a2 0x204c1a1801b1802 0x20940e588371012)) (q (w 0x1364367868282a3 0x20263a888548397 0x1c0058151108e 0xf9467141518012) (w 0x1fea423c84b0036 0x9ca67cc72107ca 0x199c417846916d6 0xa42c885811052))) (q (q (w 0x2e4a5b5c635004a 0x205400d81011802 0x20fc66c880306a2 0x2c004800719e2) (w 0x2dac0a74c018686 0x9c01282ef084a 0x5445be8858884b 0x2dae0058009000e)) (q (w 0x16044148469105d 0x84c31d8b6b0b22 0x30043ff842504da 0xd4440a80250052) (w 0x336440183531026 0x2164678883f0686 0x2c004800702a2 0x17042b34151904a)))) (q (q (q (w 0x20565cf882e884b 0x12ea5b5c5d50acd 0xfbc08d4b7d8a4a 0x20642258ace9803) (w 0xa608080270052 0x328419d810f1002 0x24003801b0202 0x20a45b8882d0016)) (q (w 0x32863ab88249033 0x52c0758b9f19e5 0x20dc2cb80291026 0x20b440c882f1942) (w 0x944148cf116e2 0x2052012c825004e 0x211c19d80eb021e 0x209400d81011096))) (q (q (w 0x20943a38d09106e 0x29bc3ff4025804a 0x1d541788019046e 0x84c6508ba3084e) (w 0xed41ce833905a2 0x40403483e51022 0x1d1c42580250036 0x2c0048007104a)) (q (w 0x20943a3884b19c6 0xa940478522804b 0x240038721061e 0xd02013c1510016) (w 0x9c4254029822e 0x1ff41018b1b0e8e 0xd841af88031002 0x2c004800706ae))))) (q (q (q (q (w 0x1e41280250036 0x2607985d70acd 0x15ea005c32b0971 0x17042b2401b8916) (w 0x46a013c469004b 0x16fc2b540698352 0x187c36e8d02811f 0x54607a81268203)) (q (w 0xc4a195c35f067d 0xf94561452383fa 0x7dc4f745d786be 0x205631788138402) (w 0x3cc2b38197024d 0x87461a86389033 0x94414f89fa904b 0x20544128c0d139a))) (q (q (w 0x131c21742519026 0x157240aca3b08da 0x27b2412c72d1762 0x183a414c44d088e) (w 0x1c74403482d8b96 0x20de39087fa905f 0xc940c184131455 0xbe41318369041e)) (q (w 0x103a131c837079a 0x98c419484785f2 0x212e3a3885484c7 0x1abc35c88710ffd) (w 0x21543a3826293db 0x1fcc4f0868d0d4e 0x1b6432b4263800e 0x98c41749ef8c3e)))) (q (q (q (w 0x30d61a4830e96e3 0xf145b8cb710e59 0x27b2650c7471066 0xaa414849ed800e) (w 0x338e677883299b3 0x21f2677c18502d1 0xf14208841b076a 0x21f63968855000e)) (q (w 0x334c4fa86bd18bd 0x159407787ff08da 0x1ff42e084250cc2 0x169c10182050ff2) (w 0x60c40c85230626 0x2cec2ae84bb0172 0x2004427854106a6 0x1fb43e585910b1a))) (q (q (w 0x1a3401b8087005a 0xf42bd885d0de2 0x98c40186a50072 0x1fcc43e89e102e6) (w 0x21f43468299000e 0x317e2c880e2805b 0x1fec2aa855d05f2 0x10243168725087e)) (q (w 0x21f4346802d100e 0x13dc26f402d8de2 0x1c8c3fc85a519e3 0x33ce0038087100e) (w 0x16742d3874519c5 0x15ec38980dd0306 0x15540038039007a 0x278435284590aba)))))))) (q (q (q (q (q (q (q (w 0x21f43f9802d19e6 0x14c4427402d800e 0x1864016883e99c7 0x1c1400c85410e9e) (w 0x1c16003887d010e 0x2c42404c809107d 0x33ce43e8555087e 0x185c2b0884b1771)) (q (w 0x21f43818019005a 0x212e0038cf3107e 0x199c2988b550cad 0x212c42e8a35100a) (w 0x640168617109e 0xec01c803d0e06 0x33cc43e868d0e1e 0x1162425c007107e))) (q (q (w 0x1c544254b5589fa 0x338c37c484b99e6 0x201c01686b10c2e 0x1fcc35489e10032) (w 0x33cc402887d0d1a 0x1c3c42586530ffe 0xb6003803b007a 0x9cc383842105e5)) (q (w 0x200c58d87fd04e2 0x7cc016806d01c2 0x1a3404280370c5e 0x2d542ae803b1096) (w 0xb6404800710fa 0x2cec25d84fb0e09 0xb443e868d006e 0xb6003803d1096)))) (q (q (q (w 0x27ea179cceb0a99 0x1c504442183f2 0x1c1600389e08d53 0x287a039c00700e5) (w 0x1c5254707800e 0x212e0038b829013 0xf2438c00710e1 0x1c5e6403d800e)) (q (w 0xee003803a90fb 0xe2043c007010d 0x1c0414039800e 0x27860038bd28107) (w 0x212504c0071771 0x1c4f24085800e 0x1a8e00386a293cb 0x30f250fc00718ed))) (q (q (w 0x1c6134a4b800e 0x2ee60038c389707 0xf2a5e6c007195d 0x10ac2b24007800e) (w 0x2f4e0c580e28797 0x20b629785b71059 0x3c008800d1001 0x337c2d34801912a)) (q (w 0x8c0108632984f 0x28f40d881188047 0x444284c3993b2 0x30f6450800f001a) (w 0x196c63bc2350ca1 0x337e0c0816a995f 0x338e2f881630b4d 0x33ae182830710a1))))) (q (q (q (q (w 0x1ca3fbc76d0fed 0xee40394cf38572 0xbe418f83b7876e 0xc7c0c58cf28773) (w 0xa3c3444cf38646 0x342e00a80e49a13 0x343e19e859b0675 0x2eaa12bc9cb04ad)) (q (w 0xf243824bab8776 0x29bc33188c89a23 0x344e31d8469115a 0x130268ac7571151) (w 0x1562664c4bf1992 0x169445c4d1b81be 0x10fc555854b0b5e 0x2044588565167a))) (q (q (w 0x319a68ec07f00fa 0x1cb42d389bb0776 0x1c7c45c806300ca 0x1f4040862d0d1a) (w 0x15924ddc11f00fe 0x15644dd843f167a 0x20445e86031a3a 0x26ee397856100fa)) (q (w 0x27404d8b31028d 0x344c50588a09663 0x18c4101889906c6 0x2cf4456843f1692) (w 0x1594236846908de 0x316c2b380eb029a 0x225468e8b3101be 0x24403f880d1376)))) (q (q (q (w 0x180c31a809d0136 0x1584397808100fa 0x22f42e58d15117a 0x187445e49bb9a2a) (w 0x28404e85bf0b96 0x26c4f184be9663 0x227259ecb310142 0x1fcc3188203110a)) (q (w 0x1abc32b823d110b 0x2e044424b498c3e 0x12845a4873707a2 0x198444c843f08a6) (w 0x221638e88c50c3e 0x18b431886991025 0x152c2a7842902fa 0x10fc44288b108ba))) (q (q (w 0x3bc45089e30972 0x244406806501ea 0x2cc442680a10136 0x196446486611132) (w 0x316a442c0eb1182 0x153c45880df15ee 0x2e403f807d0102 0x10fc4f184b89693)) (q (w 0x221444a81471692 0x2cc4050809d0136 0x3ac46086611132 0x2cc42b389bb167a) (w 0x278e5988566910b 0x53c0a680ab0239 0x2e40638b26967b 0x2c9e04e809b0a9e)))))) (q (q (q (q (q (w 0x1a245a4c3950e59 0x18b4219868d0b56 0x23142aa843f08b2 0x1c8438e88b9114a) (w 0x1f404080650e3e 0x187c5634d1d80fe 0x1de24ddc9bb1182 0x1c8451888a503e6)) (q (w 0x225407a88a105ee 0x2c9c05c889d028e 0x27404d844b0a9e 0x34744584ac781d6) (w 0x278c44288ad158e 0x1b0439b48859376 0x10d45aa49bb87ba 0x2b1e21a845893c7))) (q (q (w 0x16aa593c1670b55 0xf4445c816716be 0x1f404087370e3e 0x18943f9870f00fe) (w 0x2c43f94d1d8c4e 0x22e426f85a70c4e 0x15d42e28aaf0872 0x187445a88bd0ae2)) (q (w 0x20403285bf1662 0x28404e807f00fa 0x1c8468e88a4955f 0x2cc65ae871d118a) (w 0x16925aec43508b9 0x34c2ce4d1d8cfe 0x1c3c1af833a9a3f 0x198c60688989a43)))) (q (q (q (w 0x28dc23688ad1032 0x11842bd88b508d2 0x24440686370c72 0x187c53a4c0d909a) (w 0x42400d4a758c4a 0x10e4578401b8b12 0x2bc621f80a10136 0x2092691c1670745)) (q (w 0xd4c05685ab0cf6 0x1fc03e80d918b6 0x22545b388cd0102 0x189c31287f301a6) (w 0x199a692c55d1452 0x2f5c2fe874318f2 0x187c5b3807d0102 0x2d62693cd251452))) (q (q (w 0x2342694c8c91662 0x34a43a18c0d0d92 0x20642e0856519a6 0x22f46938a75116a) (w 0x28c4268091101a 0x187c46085230156 0x2d9c46683530172 0x36462d80d3112a)) (q (w 0x28a431386250fe6 0x349445c855d0aaa 0x206603e807f0102 0x20642c687530ccd) (w 0x1554514861f16ce 0x23441f883809033 0x22841388341067a 0x15943e982130baa))))) (q (q (q (q (w 0x22b445a84690c76 0x27c04d858d0afa 0x34c44a80ab0e1e 0x18943f980d90422) (w 0x187c46080630c4e 0x2d9c2aa855d1452 0x1fc0408d251172 0x2f5a2eac81900fa)) (q (w 0x2ac2ce8a751596 0x1fcc0698b670102 0x155451486270c4a 0x17562ea8d250aba) (w 0x175425d8c79091d 0x28a430f86251032 0x1756050809b0102 0x232445c8d1d0e19))) (q (q (w 0x180c2e58b310e3e 0x18b43468acb11a2 0x27c03f807d0102 0x22f4256843f0142) (w 0x2b1c2bf88b50b1a 0x18c240cc0650baa 0x175421f8819049a 0x28a624988c89033)) (q (w 0x23442ea843f0e86 0x29d64628819110a 0x1d4c30083bb1119 0x80c3968743113a) (w 0x20431686310d1a 0x20642ea843f00fa 0x2ac51486631132 0x10fc2508a350ae2)))) (q (q (q (w 0x156403285d5158e 0x29d445a88c51032 0x2c5459188c8911b 0x12fc23084811182) (w 0x26c53a88b5111a 0x1942ea8ac70142 0xcea446c8c51032 0x33d2514c34104c2)) (q (w 0x36444a8c5b06a6 0x223431387f301a6 0x10d440c85590172 0x1f404085d5087e) (w 0x17565b388cd00fe 0x344c19d8acd11a1 0x7ac121824704c2 0x18d4387807f0426))) (q (q (w 0xdbc3a285989033 0xc42446c5d516ce 0xbcc414854902fe 0x2134048880d14eb) (w 0x1032563c5d51162 0x9b41ac8369111a 0x27c04d807f00fa 0x1cb420888a8911b)) (q (w 0x227444686690d3e 0x28c0f98b67158e 0x93431386250fe6 0x1d541b48668911b) (w 0x27c04e83c5084e 0x2b1e31a88a916ce 0x22345638a7518b5 0x189c31287f30146))))))) (q (q (q (q (q (w 0x204316862f049a 0x24403f807d101a 0x17544588635109a 0x22f42d78814911b) (w 0x2af42c987650fbe 0x32406088950efa 0x152c2a784f1018e 0x18ac15181fd0ce2)) (q (w 0x2134048880d049a 0xe9c18785d51162 0x227240ac68d0e5a 0x1a34396881515be) (w 0x205645a8819111a 0x18940688b7111a1 0x5143a383c50c4e 0x2254454889d1672))) (q (q (w 0x2c541a683491192 0x233404e809b1142 0x2d6240cc34316ce 0x166c33188c914de) (w 0xcf419d821303d6 0x1c3c40a83431032 0x10e424748158c6a 0x1cfc53788d09033)) (q (w 0x1abc33183371192 0x7ac31c8243048e 0x223631a807f0426 0x1d4c46885cb1179) (w 0x1d144684a758e86 0x159c2e08b6b117a 0x22e405885a6958f 0x189c56386250fe6)))) (q (q (q (w 0x16fc53a88c91672 0x12e440a80eb0ace 0x26c03f807d0976 0x22d40328b5d0142) (w 0x20431a88190baa 0x5f41638d0c902b 0x18dc31d856904fa 0x2ab4151854b0a9e)) (q (w 0x28c4558844b08d2 0x22d451d8815115a 0x22c44268091101a 0x310c44c427d8baa) (w 0x20340f981d904e2 0x213404f809b0122 0x9c610985d51162 0x28c59c86270fe5))) (q (q (w 0x2b2438681031192 0x18c431784470d1a 0x22f45a1879b04e2 0x1abc28682c7112a) (w 0x18dc31d85890b06 0x118421c848b094a 0x3ac0cd85750af6 0x28404f80910102)) (q (w 0x9f42b08635109a 0x40e2ea88b10b7e 0x1a6c60e8d0113f5 0x22c4048880d0de6) (w 0x225445e8b170baa 0x2d62138c5890b06 0x2444e68271155e 0x22f2379c50d109a))))) (q (q (q (w 0x234455785d10b06 0x1bce16386f31596 0x22a2386c5d116b1 0x2d0c11388a1170e) (w 0x1f6c2c188bd0e1a 0x118428484710ae2 0x24410986f30c6e 0x9f42b0870f109a)) (q (w 0x111c22684910b7e 0x1cb42ea88b10c62 0x1f623cdc62f0d1a 0x1424238857104e2) (w 0x1e6c31d863908c2 0x18c4317844d088e 0x22c42df827d0ac2 0x177a3cdc4910baa))) (q (q (w 0x2734364854b0b5e 0x9c445e87eb0e1a 0x18ec23085710b06 0x158442680910de6) (w 0x175445885bf04fa 0x33b4286879b0c56 0x1e6c31585d51162 0x2284113844284e3)) (q (w 0x189438687f3022a 0x93444a88bd0c4e 0x15ec2b885890b06 0x18e4230850903b2) (w 0x203415182710c6e 0x16fc13e884d0122 0x9c63cd85d51162 0x0))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(2,0x332042011004800c004),(3,0x6602f416a090),(4,50033617788953),(5,0x6c032418c0c404401840bc020),(6,0xce0570278126090),(7,0xce057028c13c090),(8,0xce06182b813c090),(12,0xf00610288124070),(13,0x7303781b20d70670308132093),(14,0xfe07002a0076035),(15,0x22805400e006002a012),(17,884741),(18,53332421566534),(19,0x67030816c0ae049),(20,0x1ae0be05b82c814c09f),(21,0x77039c1c40c605b02b81500a2),(22,0xd506102cc144092),(27,0x610288124089),(28,0x61028812e092),(29,0x61029c144092),(30,0x638308144092),(33,0x8400a0030009),(34,0xf907383181520a3),(35,0x840120050009),(37,92369178460297),(38,0x640260120089),(39,13423149193),(47,0x33204c0160070020004),(51,0x27a04c0160070020004),(52,0xd604d826012e092),(53,0x13007a03a0160070020004),(57,0x6602b0138090),(61,0x32a04e0170078020006),(65,0x61028813e092),(66,0x6102bc144092),(67,0x678308144092),(71,0x6f815c08c016),(82,51682885148691),(83,51682885197843),(89,0xb60598278130097),(101,0x22803400e006002a012),(102,0x1200108078038018),(113,0xb404e026012a092),(114,0xd404e026012a092),(115,0xd405a027012a092),(116,0xd405a0270130095),(120,0x7f01c00dc03e019),(127,0x4e01b00b803c01800b8048020006),(128,0xec075839c1760af),(129,0xe3048819c0be017),(140,0xb604f026012e092),(141,0xd604f026012e092),(142,0xd605b027812e092),(145,0x7902a80f006a019),(146,0xd406082ec152054),(168,0xae03801b8080032014),(223,0x1fe0ef073831c13c090),(229,0x1e20ec07583881b60cf),(230,0xc00508278138098),(231,0xe00508278138098),(232,0xe0060028413c09c),(233,0xe0060028413c098),(234,0xe00600284138098),(237,0x12a03500b8056025),(255,0x3b01c00d405a029),(259,0x24803401600a004a022),(263,94569275629730),(264,98967590576290),(266,17047691390),(276,0x24c03601700a004e022),(277,0x24c06601700a004e022),(288,0xb605702a014e0a2),(289,0xe605702a014e0a2),(290,0xe605b02a014e0a2),(291,0xe605b02b814e0a2),(294,0x750364122025),(296,0x33813809804201c00a403c01c009004000c004),(299,0x1dc0ec075832c1900c5),(305,0x1da0eb06102d4144092),(312,0x1c60c904881b40ce05f),(318,0x718358122067),(332,14497259628),(334,30789882748973),(356,61026653888559),(369,0x13001880b8058028),(376,0xf005882b81580a8),(377,0x2e015408a035012804000c004),(378,0xf006002c41580a8),(405,0x1820be05b82a414c096),(409,0xed07502b81560a2),(452,13624737989),(468,0x1ae0be05c02dc164099),(469,0x3b01c00d403a019),(475,0xcc05e82ec16a090),(476,0x1980bb05c02d4148090),(485,51682885541955),(492,0x6200fe04e01f80ec020006),(493,0x6c03541960c8),(497,0x3881bc0ce03f01d0078020006),(515,0xfe06002fc1740b6),(516,0x7803b41d409d),(522,0x10803881840b80380140080032014),(528,0xc4813006a0250118070020004),(529,0x1820be05d82d41640aa),(530,53332421566486),(534,0x29405a0270130096045),(541,0x71037018409e030),(545,0x1840aa04e01700b004401e00c804000c004),(551,0x288054026012008a042),(556,0x66032018a0c2),(557,0x6a032018a0c2),(558,0x6a033018a0c2),(559,0x6a03301900c5),(561,51682885574723),(568,0x28c056027012008e042),(569,0x28c066027012008e042),(570,0xa301980ac0500270124052019),(580,0xd6067032018e0c2),(581,0xe6067032018e0c2),(582,0xe606b03381900c7),(583,0xe606b033818e0c2),(585,7584178244),(586,0x7901b8098032016),(588,46734143701000),(602,0xbe05e02ec14e0a3),(610,0x5501c00d4052019),(628,0x6102d815c06e019),(645,61029204287567),(657,30789882634260),(662,0x6102f015409a049),(665,0x2a00600288138098048),(672,0xf0070034419c0cc),(673,0xf0070034419c0c8),(674,0x6702f015c09c04201b809c020004),(680,0xda05c02a80e006a014),(717,0xe605f82a014e0a2),(746,15235457169),(747,0xe706082ec16e0a9),(748,69824827482185),(765,0xfe070037c1b40d6),(767,15168086179),(842,7181344845),(849,0x7883b81d60e205d828c138090),(852,0xed07582f4176090),(853,5),(890,0x6082f412203a),(891,0xfe07002d015003b),(898,0x7683ac138090),(899,0xed06582ac138090),(902,79721103351839),(908,0x1ce0b805b82a4148091),(916,0x18903f01a80b403a),(942,0xe006e029012806402c014),(943,7248388169),(944,0x312042011004800c004),(945,0x710360184092030),(946,0x31a042011004800c004),(947,0x322042011004800c004),(948,0x5701c00dc04c019),(949,0x32204c0160070020004),(950,0x33204e0170078020006),(953,3252489),(954,3318025),(955,3350793),(956,0xbb05a82c8148094),(957,0x5c80dc04c016),(958,0x31804c0160070020004),(959,0xc105a82c8148094),(960,0x32a04c0160070020004),(961,0x19403f01a80b403a),(962,0x30a04e0170078020006),(963,0x4e02600b805801e00e004000c004),(964,0x1d60be05e02ec1640ad),(965,0x19803f01a80b403a),(966,0x18503f01a80b403a),(967,0xc105d82e016a0a4),(969,3219733),(970,0x22a04c0160070020004),(971,0xbc05702a010804401c00c005400c004),(972,3350805),(973,0x1c60c9048819c0be024),(974,0x7f038818409e03e),(979,3219749),(980,3252517),(982,3350821),(983,3186983),(985,0x7681c40dc030),(987,3186987),(990,0x1dc0e7071035c19e0a6),(992,3350833),(996,3252549),(997,0x610288124005),(998,0x28a04e0170078020006),(999,0x7103701b00c2049),(1000,0x7503500fe054),(1001,47833453879321),(1003,3187015),(1005,3252551),(1007,3187019),(1010,3219805),(1014,0x610288124011),(1016,0x3801b40d404c0160070020004),(1017,0x610288124091),(1019,0x2de04e0170078020006),(1020,0xda061028812405a),(1021,0xc205d028812403a),(1022,0xc20540288124028),(1023,0xe60610288124066),(1024,0xce0570278130018),(1025,0xc205a0288124034),(1026,0xc80610288124048),(1027,0xea061028812406a),(1028,0x66030417a090),(1029,0x7803001620ab),(1031,0x7502f01760b205702b014409a),(1032,0x6082ec16e09a),(1033,0x4c02100a404a01c009004000c004),(1036,0xe6071835819c0c7),(1038,0x1fe0eb05d82c815e09a),(1040,0xc105f02ec1640aa),(1042,0xec06a8310070035),(1044,0x5502280d404a01c009004000c004),(1045,0x1be0be05e02ec16409f),(1046,0xfe071030815c0aa04d),(1047,0xea061028812407f),(1049,0xfe061028812407e),(1050,15033917536),(1051,0xc205d028812407f),(1053,0xe106b831816e099),(1055,0xf80610288124078),(1057,0xee07583881940ad),(1059,0x3f817e0b605a82cc15c09e),(1061,0x3501700b50590290130092),(1063,0xe00610288124060),(1064,0xc205b0288124036),(1066,0x610300144092),(1068,0xd40610288124054),(1070,0xd60610288124056),(1072,0x1d60e206d83181880c3),(1074,0xc806102cc090036),(1076,12080996517),(1078,0x1700b505902a0144094),(1080,0x1dc0e70710308144092),(1082,0xff06082ec1640aa),(1084,0xcd05d0278136092),(1086,0xd806b8308144092),(1088,0x1ae0be05c02dc164093),(1090,0x6c02440fe057),(1092,0x1b60ca05d0278138092),(1094,0x74838c1bc0c9053825c122067),(1096,0x1780b805a82b0150094),(1116,0xda06702b813c05a),(1144,0xb605a02a00f2039),(1245,0x7f038817806e02f),(1246,0xc005a01e4072037),(1247,0xc005b02d00f2039),(1248,0x3001780b605902900f2039),(1249,0xd806a831016a099),(1250,0x1d00e706302dc1660a9),(1251,0xd806b831816e099),(1252,0x36016e0a9050026412c088),(1253,0xee07603ac18a0c3),(1254,0x31004e0170078020006),(1255,0xaa04e02280b804401e009004000c004),(1256,0x67027010806e02700f0048020004),(1257,17114595424),(1258,0x1c40db06783181880c3),(1259,0x1c40db06783241880c3),(1260,0xe706f035c1aa0c9),(1261,0xc105f02ec16a09a),(1262,0x7f836c19e0ca),(1263,0x7f83ac1b60cf),(1264,0x3c41dc0eb0710328138090),(1265,0x76838c1900c5),(1266,0x7703ac1c40be05d82c8146090),(1267,0xff077035c17609f),(1268,1351788),(1269,0x3a81bc0db067033018409a),(1270,0x3881840a204901fc0e206f),(1271,0xff075839c18c0a6),(1272,0xbe05e02ec134093),(1273,0xec075836c1860aa),(1274,0x30a042011004800c004),(1275,62129588461606),(1276,0x2600c405c02c0140070020004),(1277,0x31204c0160070020004),(1278,0xc4019c09c0370138078020006),(1279,0xed075836c15609a),(1280,50583239565331),(1281,15772475570),(1282,0x17c0bc05d82bc15a09a),(1283,15033172059),(1284,0x3f81c00df06b0308144092),(1285,0x6702b8138084037013805c020004),(1286,0x1d80eb071036c19e0ca),(1287,6174711881),(1288,0x5701f00e006e019),(1289,0x1820bc05d82c813e09a),(1290,0x6f036c176093),(1291,0x1b60bc05d82c813e09a),(1292,15503605923),(1293,0x1820be05e02e0160021),(1294,0xde06d82f41760b3),(1295,0x1dc0eb07383781b60b7),(1296,0x3241700a9050026412c094),(1297,0x3601920b80548280132094),(1298,0xef06382fc13c090),(1299,0xbc05a82c8128025),(1300,0x1d20be05b82c8152096),(1301,0x5f02ec16a09a),(1302,0xee07583281760a3),(1303,0xc105b82c813e099),(1304,5704851492),(1305,0xf905b82d414c096),(1306,0xd706a832418c096),(1307,56630956449871),(1308,0x1d00e7071035c1920a6),(1309,6912925775),(1310,0xe706b8354192096),(1311,0x5b01e406a005),(1312,12080054277),(1313,3252519),(1314,60480052387913),(1315,0xff06d835c18c096),(1316,0xb705a82a414c096),(1317,0xe706d835c16e0ae053827812c090),(1318,0xe8073838814c06f),(1319,0xdb06b831813e096),(1320,0xff06082dc16a096),(1321,696325),(1322,0xeb06d835c19e09a),(1323,0xc105d82e016e096),(1324,0x1f20c90548280132096),(1325,0x75836c18609a),(1326,0x5e02e016a0a3),(1327,0x5701f00dc06a019),(1328,0x6c035419a0c9),(1329,0xe106d83601ae096),(1330,13355565159),(1331,0xce05f829c13c090),(1332,0x1dc0e807383881ae0c9),(1333,0xff05e02ec16e09a),(1334,0x1dc0e8073838816e0a9),(1335,69826572509222),(1336,56630687899686),(1337,69826572509254),(1339,0xde06c035c19e0c9),(1340,0x1b60be05d82c8154093),(1341,0x6f81840a0020),(1342,0x6f83601ae0d0064831012e088),(1343,0x710308124088008),(1344,0xe6067032018e0c5),(1345,0xde06d8328176093),(1346,0x36019e0cd0648318188088),(1347,0x710308178092020),(1348,0x30417c0bc05c02bc1520a0),(1349,60480052453449),(1350,0x2700fc0740360170078020006),(1351,1736709),(1352,0x3601920b80548280132096),(1353,0xee074039c1c4027),(1354,91813382127671),(1355,0x6102e016c0ae020),(1356,0x3a01700af0548290146088),(1357,0x3a01700b505782a4146088),(1358,0x3a01820b805682a4148088),(1359,0xd706a831816e099),(1360,0x1dc0e8073838819e0c9),(1361,0xc105c02d4164094),(1362,0x3841b00c1054826412c088),(1363,0x3a01ce0b805b82c0152088),(1364,0x3a01ce0c105b82c0152088),(1365,14228742341),(1366,56631157776457),(1367,0xe306c02440fe05f),(1368,7248453705),(1369,50583239565337),(1370,0x6082f01760b80580280122036),(1371,0x3041780bb04881e4072035),(1372,0xe8073831816e0a3),(1373,46734143561769),(1374,0x30804c0160070020004),(1375,0x1dc0e7071031816e0a3),(1376,0x1dc0e7071032418c0a9),(1377,0x1ce0be05d82e016e0a9),(1378,62129588314185),(1383,46733808017433),(1384,0xc80280118022008),(1385,0x7583781b60cf),(1386,0x3501780b805a8290130091),(1387,7248453709),(1388,0xaa03800c8058026008),(1389,0x5501c00d403a014),(1390,0x6102d4166091),(1392,51682885427231),(1393,1933373),(1394,16040648807),(1395,0x1fc0e605b02a00fc046),(1396,0x6102e016c0ae050),(1397,1540205),(1398,0xf806000e406a029),(1399,51682885427225),(1400,0x1c60d806182440aa045),(1401,12953198704),(1402,1540164),(1403,4563836969),(1404,0x1d00e30680324186088),(1405,0x7503981c6093),(1406,60480052191267),(1407,0x6102f017003a015),(1408,0x3601ae0b805b8280132088),(1409,0x3601ae0d504881e4072035),(1410,0x3601ae0c105b8280132088),(1411,32989107363881),(1412,0x7103081780b8049),(1413,60480052191273),(1414,0x5501c00d4048019),(1415,0xee074039c18c0c3),(1416,1941572),(1417,12483436671),(1419,1187952),(1420,0x1b00d00648318110045),(1421,7248191529),(1422,0x750398136093),(1423,0x3e01aa0c005c82d8150095),(1424,0x5f80e006e026),(1425,62129588461638),(1426,0x3e01e00e906b832418e0a8),(1427,0x6d8328176093),(1428,0x1820be05c02c014003d),(1429,0x1820b8058028007e03d),(1430,0xbe05e02ec16a09a),(1431,0xfe07803b01d60e607103381940ae),(1432,0xe304881fc0e205e),(1433,83019436843078),(1434,83017289105463),(1435,7584178212),(1436,0x750364122071),(1437,1613932),(1438,0x6c03581700b60500278132088),(1439,0xff07703781760b7),(1440,56630687899670),(1441,0x31804e0170078020006),(1442,0xce057027010807c03801b804000c004),(1443,0xe2067030815c092044),(1444,0x7602ec15609b),(1445,0x5c02a414c08803881b80d8025),(1446,0xbe05e02ec12e093),(1447,0x6a02d0136095),(1448,0x710308154092046),(1449,0x30417c0bc05802a4140099),(1450,0x76832018a0c2),(1451,0x39c1bc0d706182d813c098),(1452,1187966),(1453,0xba059827813809b),(1454,0x7183501980c5),(1455,0x3ac1c60cb05f02ec16409a),(1456,0x17c0bc059026812207f),(1457,0x5f825c070037),(1458,0x1d60e306f036c15609a),(1459,2039953),(1460,15168135351),(1461,69825095983126),(1462,0xee075839c18c0a6),(1463,0x1fe0bb05b82c814c096),(1465,0x7503381960c5),(1466,0x7302e80d6066),(1467,0xde06b831817e09f),(1468,0x1f00ce0570278120078),(1469,0xce06002b813c090),(1470,0x1d00c90630310110051),(1471,0x7502e8168034),(1472,0xe705f02dc146096),(1473,0x19c0ae053828813c090),(1474,0xcd06002f41740b4),(1476,51682885640271),(1477,53332153065504),(1478,0x1de0c705f82ec16e090),(1479,0x6702f015c092016),(1480,0x71035819c0ae049),(1481,0x1ce0be05c02dc1640a9),(1482,2679089),(1483,0x1d60be05d82c815e09a),(1484,0xec075839c1b60cf),(1485,0x2700c405c02c0140078020006),(1486,0x3601aa0d0066832418c088),(1487,69825498636310),(1488,0xdf06b026012e092),(1489,0x700284136098),(1490,15772180658),(1491,81917643259957),(1492,0xf107583a41c40ca),(1493,0x5f02ec16a0aa),(1494,0xff077036c1ae0be),(1495,0xde06c035c1920c3),(1496,0x5e8254070035),(1497,0x1d60be05e02ec1640a3),(1498,0x1d60be05e02ec1640af),(1499,30790016966703),(1500,0x73835c18e0b7057029c13c090),(1501,0xde06d832813e097),(1502,15772065955),(1503,0x1fc0e006f835819c0af),(1504,0x3f81e00ef07303801be0d6),(1505,0x1fc0e006f836819c0af),(1506,0xdf05d0270136092),(1507,0xc005b01fc07e03b),(1508,0xe606f835818e0c2),(1509,0xf0070037c1a20c8),(1510,0x19c0ae04f025c124090),(1511,0x3b81d60ca05d02cc15c0a2),(1512,0x3b81d60e206f833c1740a2),(1513,0xbd05a026012a092),(1514,0x1dc0e7071031815e0a3),(1516,0xb605402600f2039),(1517,0xc2057027811806e019),(1518,0x1aa0c105c02d416409d),(1519,0xe206102880b805801e00e004000c004),(1520,0x1d00df06c033c192088),(1521,0x1fe0df06b830c15c090),(1522,0x1dc0ec075832815e0ad),(1523,0xfe07003681ac05f),(1524,0xda06b01fc0c205f),(1525,14631256191),(1526,0xc005a02a00f2039),(1527,0x1b40d605a01840be034),(1528,6174711885),(1529,6510256205),(1530,0xe206102f017005801c00c005c020004),(1531,0x2600b004201e00e0060020004),(1532,60480052453455),(1533,0x7f03680fc03b),(1534,17047437371),(1535,6510329873),(1536,0x3581820bf05b826012e092),(1537,0xe305f02e016e096),(1538,0x1e00b603801780ae019),(1539,0x1e00ea06401a80c2051),(1540,2679109),(1541,0x6102f016c09a049),(1543,0x6002881380980480160070020004),(1544,0xde06c035c16e099),(1545,0xde06b835416e099),(1546,0xe6033013809802e0160078038004),(1547,0x5501a806802c013),(1548,53332421550153),(1549,0x7901d80d405a029),(1550,0x6240c205d02a80b0020004),(1551,0x75037c1960c5),(1552,0x2e81680a804c0160070020004),(1553,59378191736873),(1554,62129789739085),(1555,14698537114),(1556,0x5501d80e006a01d),(1557,0xee07603ac15a0a3),(1558,0xf007503000fe06f),(1559,0xe606001fc0e206f),(1560,0x30815409c03501700b004401e00e004000c004),(1561,0x1840aa04e01700b003c01c00a004000c004),(1562,0x7901e00dc06a024),(1563,30789077336081),(1564,0x39c1ae0d506482d8130092),(1565,0xe706b8324132096),(1566,0xce05b02b813c036),(1567,0x84019c0900380148090046018),(1568,0xba05702b01560a7),(1570,0xc205502700b805802200f004000c004),(1571,0x1e00e605a01fc0de034),(1572,0x7f02d0076034),(1573,66524480446505),(1574,0x4800c20570278078038018),(1575,0x1900108078038018),(1576,0x31006102f012405c01e00e0060020006),(1577,0x7c03381840ae04f0248120078),(1578,0x67030815c0a804f0248120028),(1579,0x3f01c007c032008),(1580,0x6102b813c092008),(1581,0xce05a02b813c034),(1582,0x6701f00e006e029),(1583,0x3641aa0c905a027012a092),(1584,0xc80638140022008),(1585,12214730806),(1586,0x6401c40c2007),(1587,98966449619093),(1588,0x3801a80a404c008),(1589,30789882683399),(1590,0x1dc0e7071031816e0af),(1591,0x6102f014009a045),(1592,53332622811168),(1593,0x2700b804201e00e0060020006),(1594,14698496159),(1595,0x1dc0e8073838815e0a9),(1596,0x6b83541920c4),(1597,15772041379),(1598,15772082339),(1599,0x71030817809201d),(1600,15168102547),(1601,50583239565341),(1602,53332018634781),(1603,0xea066032c18e0c2),(1604,0x74833018e0c5),(1605,0x7503000e206d),(1606,91817744670823),(1607,0x7003601800b804f026412c088),(1608,0x6102f014009c02e00f0070030006),(1609,0x71030814405c02c00f007000c004),(1610,0x1900a803881840a2028),(1611,0x6d833418a09a),(1612,0x1b00b804c8258110015),(1613,0x6b8354132094),(1614,0x71037018409a045),(1615,712711),(1616,0xc206082d4144092),(1617,30789882683409),(1618,7584202769),(1619,62129588052009),(1620,0x6b032c1900c7),(1621,0x1e20eb074039c1c40a6),(1622,0x1dc0e8073831815e0a9),(1623,0x1e20ee073838815e0a9),(1624,0x3c01c00d4032013),(1625,30790016950294),(1626,0xea073838c12406a),(1627,0xb604d826012e092),(1628,0xff073835c19e0be),(1629,0xc105d82d4148099),(1630,0x1c00ce06102b813c060),(1631,15033172026),(1632,0x7683a81780bb05a82c814409a),(1633,0x1c20de06c034013e09b),(1634,0xbe05d82c815a09a),(1635,0x1da0bc05d82c815a09a),(1636,0x7403981b00d60680338192088),(1637,14497259541),(1638,0x6d832817609d),(1639,0x6102d815406a019),(1640,0x7f03a80fc05b),(1641,0xce05702380b804401e009004000c004),(1642,0x1aa0bc05c02d4164099),(1643,7248191533),(1644,0xba05702ac14a0a2),(1645,0x1fe0bc05d82c815e0aa),(1646,0x1800bf05d02d815c09b),(1647,0xda0508278136092),(1648,0x75839c19e0ca05d02cc15c0a2),(1649,0x6d835c13e093),(1650,0x3b81ce0c105f02bc1540a9),(1651,0x5502280b004401c009004000c004),(1652,0xaa04501a80b0044015009004000c004),(1653,0xc205d82d8166036),(1655,0xbd05d0278136092),(1656,0xed07503381960c2),(1657,0x3b41980b805a82c8148090),(1659,0x1ae0c105d82e016e099),(1660,0x3081820bf05b828812407f),(1661,0xd706082ec16e099),(1662,0xdf05e02ec15409f),(1663,0xf006002fc1620ac),(1664,0x6102e014003a019),(1665,0x1dc0ec07583881760af),(1666,0xff075836c19e0be),(1667,0x3b41d60cb05f02f017609a),(1668,0x1d80eb07103281760a3),(1669,0xd40618270130095),(1671,0x3981700b705902a0144096),(1672,0xed075830417a090),(1673,0x3a415209103f819c0ae026),(1674,1843345),(1675,0x1820b805b82bc152096),(1676,5704917069),(1677,0x6c035416a099),(1679,0x7c03801b20d606a832012a093),(1680,0x1c60c105f02dc152096),(1681,0x1b60bc05d82c8154093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2158082,get4 yy_s2158082 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2158082 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189c31280a30fe5 0x15c43ec824d0ec2 0x1184284847103b2 0x213440686370c72) (w 0x14262df827d0ac2 0x18ec163870d1685 0x1d843b287d908e2 0x189c31287f30146)) (q (w 0x20342c1824d117a 0x9f42b0884d0122 0x177e24885090a1a 0x28c45c85c713a1) (w 0x228420287f3142a 0x9b446283350c4e 0x1d0c46486690d62 0x223431d873f0e8e))) (q (q (w 0x2bc423088d1117a 0x12e4557861d0aea 0x1f440680810982 0x27404d809100fe) (w 0x1945ae80a1013e 0x16fc13e8b670c6a 0x1abc2ea88b1088e 0x1dec45043358a1a)) (q (w 0x15ec446811504da 0x226431d84610976 0x18940fb81d90fe6 0xcd412685df0c4e) (w 0x9c431684470a12 0x26c248879b03e6 0x1945ae80a1013e 0x175445885bf04fa)))) (q (q (q (w 0x6c3f941038206 0x9342cf86270c4a 0x18d42ea8b670102 0x10e4245401b84fa) (w 0x15c468a801a849b 0x40c4568a31049a 0x18d42ea88b10102 0x2c5a00dc5bf04fa)) (q (w 0x234200dc01b1662 0x6e454801b0e8e 0x6c460861f1671 0x18fc25c4103962e) (w 0x2d74050809b0982 0x6c46080650baa 0x2b1446240a18206 0x22b400d88c10c3e))) (q (q (w 0x2bcc2ea88b10142 0x984337401b9152 0x1692050c6570c9e 0x143437c410389b6) (w 0x39419242718a0a 0xcd6286850a84fb 0x1032282c35f1725 0x11845b645099466)) (q (w 0x53405580e68a17 0x37c44e45d5829e 0x1dc22efc0b90622 0x2cd42bd46f3983a) (w 0x1dee21b848a8e1b 0x9dc13a81df0421 0x1fce34d8abc8f37 0x1c4240ac1df041d))))) (q (q (q (q (w 0xbdc388401b8036 0x227600a80e2911b 0xbe418b840f084d 0x1f45d2855d05ee) (w 0xc5e04f809d00fe 0x234645483c515e9 0x10fc18b8add0035 0x1943aa86ad11a2)) (q (w 0x22a41e2872f00c6 0x6e45483c50e5a 0x1fc03e82f7108d 0xc5e575862e80cb) (w 0x19418f884783e6 0x27c04e836b084e 0x19645483c50e5e 0x22a4468c3c50e59))) (q (q (w 0x104c4f48ad49467 0x22a41e28a330d1a 0x27a2519c0650036 0xbe45894a758d1a) (w 0x3940568b60955f 0x18453a8aaf064a 0x22a41e28a3300ca 0x22a41e2872d0036)) (q (w 0x177c595832e8037 0x26c0a6814f01d6 0xc4a030c09f013a 0xdd444c82031996) (w 0x2c1458188a100c2 0x27404d8885116a 0x316c5b388cd1152 0x20403f807d0036)))) (q (q (q (w 0xf741ef8c5080c3 0x1e4c4fa8217065a 0x5ec052801f0f22 0x22841018c350626) (w 0x20341ba83611132 0x316c454884d0122 0x20403f807d0036 0x22b42318547023e)) (q (w 0x172c5b388cd0b22 0x22f40308581116a 0x2d8c0a240659a2a 0xc4c1d380b9084e) (w 0x27c04e809b186a 0x5141d385de8f23 0xcc41e880eb084e 0x22641368213065a))) (q (q (w 0x26c3c881f30406 0x2334454809f013a 0x1f400d8c5b16ce 0x177e032808100fe) (w 0x9b446082131a25 0x27c04d871904ee 0x75c0bd8796910b 0x7cc108830f0626)) (q (w 0x316c4268063101a 0x1e5e040807f00fa 0x229418783e51651 0x221444c801d0406) (w 0x1cbc04f809d0f2e 0x1f400d8c5b1152 0x22f42e5808100fe 0x1942ef88a11a2a)))))) (q (q (q (q (q (w 0x22b42318547023e 0x160445a85cb0b22 0x19668a88bd00c2 0xf441ec86f5084d) (w 0x213404f809d0122 0x231450f88c087b3 0x1c7445c86af155a 0x31641ec871f0e6e)) (q (w 0x27d43b0876f0086 0x47c454884d101a 0x22b4231872f0c06 0x160445a85cb0b22) (w 0xd0c68a88bd00c2 0x1941a488a106a2 0x1fc03e801b18b6 0xf665b388cd0102))) (q (q (w 0x78e19e81e30421 0x230407582370e32 0x2940538aad0152 0x84c53840a780c6) (w 0x84438c826d1182 0x226405383d903ae 0xd0c1a483511142 0x22d445685cb00ca)) (q (w 0x18c03085810b22 0x345445e809f0136 0x6c62d8b67119a 0x186040807f00fa) (w 0x3ac2138bb10289 0x84c196833107a2 0x7cc101889904da 0x27c04e809b0f22)))) (q (q (q (w 0x6c62d83491152 0x2334040807f00fa 0x13bc035406396ce 0x18c415280c900cb) (w 0x80c58d830f0626 0x1844588091101a 0x229445483b5156e 0x316c5b388cd0e42)) (q (w 0x20403f807d0036 0xdd40318ab480c3 0x22941da80611132 0x22a404f809d0e42) (w 0xd7c1f2842680c3 0x1be2031c09f013a 0x2e6a04dc52b0d7e 0x2764268091176e))) (q (q (w 0x5dc0bf87730829 0x1bfc1648bdf1686 0x2bac04d809d0df6 0x20341898311040a) (w 0x345445e884d0122 0x18444a835301e2 0x6c62d8b67119a 0x246040807f00fa)) (q (w 0x2bac04ecb3b0ab9 0x24405c80c71162 0x18c45087551192 0x18444a88a9076a) (w 0x1fc03e801b18b6 0x1c8445282490102 0x18e1da872c80c3 0x22644548b1b0d1a))))) (q (q (q (q (w 0x1cbc030801d114a 0x1f400d8c5b1a2a 0x1b2a00dc08100fe 0x764317401d8fee) (w 0x1f63dc82e280c3 0x101203fc22b0f5e 0x1f0417140818e8e 0x113c04fc7d50123)) (q (w 0x5de114863a814f 0xf663c2846f17b5 0x288a20ac2f90e21 0x13be1b7859101be) (w 0xce22efc01301cd 0x1e043c146f5845e 0x1e4605c83268e33 0x1bfa3cbc5910ab1))) (q (q (w 0x299425c47c19926 0x6e00d8b588fef 0x83a406c3bb0e59 0x10dc5e7484d83c2) (w 0x22561098a4c910b 0xc4244cc1e90481 0x38a450c0c7068e 0xd6c19e48a58026)) (q (w 0xce2454c2f7021e 0x125a456c2ff07f6 0xfc419c449788d2 0x3c5c148b186ae) (w 0x22f600d8a66916b 0x34008800f10e1 0x2c403448c18036 0x231655088c080d3)))) (q (q (q (w 0x1ffa464c01b16f5 0x6c007800d0022 0x287e30f8cb4919b 0x3362519c0b1196d) (w 0x145c3bd4a4d83c2 0x29961688c408ef7 0x345a533c57d0ab1 0x189c6844a7186be)) (q (w 0x2abe3118bd49543 0x2f4255ac6d7195d 0x20e460a4ab78a42 0x2b2604a8c72958f) (w 0x20a2565c03519a5 0x8440948298042 0x2b365ff8bf49027 0x1b9e373808d0dd1))) (q (q (w 0x1ba600d818300e5 0x335a440c3031101 0xd3c26246978d2e 0x131600d88b4869f) (w 0x131245ac1170ae9 0x12413b4ad585b2 0x2b7e0d78a2495bb 0x1172578c2cf04e9)) (q (w 0x2bce25e84bf09f2 0x1240a54b03891e 0x2c160e881d3030e 0x1502589c2330671) (w 0x53a287c50f09e6 0x2f3258ac10901ce 0x5a258bc01b001a 0x6bc2024b298162))))))) (q (q (q (q (q (q (w 0x2cc610188f29657 0x9ca59acab11215 0x3d446a4b398462 0x2d8638e891696b3) (w 0x81a5b1c0490b31 0x2412112c21f044a 0x57c1d14b67869a 0x2dee0d585a696e3)) (q (w 0x2dea5c1c71f1239 0x1c7448e4b878366 0x2ca60d48b289763 0xd025e8c6e50e7d) (w 0x198451c4bd5822a 0x2fc0a980a89473 0xa4a05fc9fb0ec2 0xa420a9c01709ae))) (q (q (w 0x1a1c3138bd785a6 0xb541484bdb8d06 0x98a5efc6890d06 0x2fd600d800d0022) (w 0x15642ae858d08b1 0x305616c8240981b 0x119e23385290935 0x1cfa294c1b31055)) (q (w 0x20ae1fe839d05aa 0x1942620c51b0b49 0x6c19e865315be 0x6c0088c5495bf) (w 0x1cc26785a49887 0x162408c4c518036 0x1a1262ac5710af6 0x12a62cc01b0e0a)))) (q (q (q (w 0x197425d84b70b2a 0xdac4484c738036 0xadc193489181b6 0x6c1db42b98572) (w 0x17cc2fa8b78876f 0x446294b798036 0xd8c1d44c538036 0x32d615a8210995f)) (q (w 0x1952580c3631601 0x34008800f007a 0x195265bc01b098a 0x334e32c86d508fe) (w 0x81431782a5061d 0x1aa600d86a899b3 0x1ca382c01b0e09 0x6c51240738036))) (q (q (w 0x13600d804c944b 0x1c1a025c01b0095 0x6c0df47078036 0x202600d8808837f) (w 0x2f8a5c6c01b1719 0x6c0084be38036 0x3600d800c8023 0x2782007c01b001d)) (q (w 0x6c4f249e18036 0x1a8e00d86a293cb 0x2ee2525c01b1495 0x6c5e64bb98036) (w 0x1e00d8006979b 0x33ca1dcc01b0771 0x6c6884ced8036 0x33ce06987968037))))) (q (q (q (q (w 0x33d636786d10019 0x245a5ebc39917ad 0xa0c1ce4bb19762 0xf1c4844d09877a) (w 0x16945b987050e5a 0x5bc0b48bc50116 0x15643748cf301ba 0x34362c8855508ae)) (q (w 0xc92688c3e50671 0x1ca58fc31f163e 0x34561df8d13877a 0xece1d983b100e5) (w 0x3a68bc68d0c5d 0x1a343e7428b8516 0x3496105831e9a3b 0x2482693c40117a1))) (q (q (w 0x1e22694c8db069a 0x134c0394789877a 0x34ae2d385a502be 0xf061e183c100e5) (w 0xc82696c2370679 0xd8452b4d2f81b6 0x1a0c0f7829094af 0xbec41941ef8d0e)) (q (w 0x2f8c2bd4d3185fa 0x1b8c3728b1697c7 0x144628884889a67 0x4a269ac6610ca9) (w 0xe2020c3550082 0x2c4a69bc6230c42 0x11a69cc2f706b2 0x15ea3b7c7850ede)))) (q (q (q (w 0x15ea5dcc23f1772 0x34ee65b88c10c7e 0x34f617b83591a59 0x44006800f10b9) (w 0x121c006803c90bb 0xd645c94d3f890a 0x136c5ef4d4185ee 0x45c326857a9a87)) (q (w 0x1ea43be464d8bf2 0x1b7436d8b168f53 0x2f605e88129a8b 0xd5c1f68b170679) (w 0x351e1f788bd05ee 0x20ca6a4c1150af5 0xe7a6a5c00d0022 0xd7c6964d4d87ca))) (q (q (w 0x354624286569a9f 0xe2014c4030051 0x2f546998d371aa2 0x32699c0290682) (w 0xf26a9cd490bee 0x42c19f4d55890a 0xd026acc4031aaf 0x354a088c4030222)) (q (w 0x27126a4cd490bf2 0x15526a9c66108f6 0x4d42aa4d5b8c2e 0x8cc19f4d5d8aba) (w 0x100420180109abf 0x358e11983409ac3 0xcfa53bc57f14ed 0x5944664d6586c2)))))) (q (q (q (q (q (w 0x35a618080829acf 0x2f526b5c4031191 0x35b6181800d047e 0xd04699856f155d) (w 0x355432b4d33847e 0x8fc699870f0602 0x34ce2fc85f71ada 0x13126b6c1070701)) (q (w 0x34dc5234d6f8bee 0x17dc58b4d718cae 0x35ce4ec8a3d0bf2 0x12ea6b7c5f91add) (w 0x120469a4d759556 0x35de33786549a6b 0xc9a6bcc7710085 0x1c3c1914d7b841a))) (q (q (w 0x35fe36c873e9afb 0x34ba59cc20b1671 0x10f2697c0730782 0x13ce22884bb09e6) (w 0xc925d3cba70ab9 0x2dcc2d54d319a62 0xbe43bc4d81984e 0x352e0078d4a8ef3)) (q (w 0x360e1e983d51399 0x4726c2c3070749 0x2dc26c3c1a90162 0x27441964b71876e) (w 0xd2419e8c3c9b13 0x287c3ff4d8b8686 0x27b64f686b90d66 0x1cb26c6c3bf00e5)))) (q (q (q (w 0x124c48b4d8f871e 0x28643334d919232 0x365668a872c9b27 0x365e4c584931311) (w 0xc7c192836f01c9 0x366e6c785aa9b33 0x367639683b50eb5 0x367e4d8871d1371)) (q (w 0x24626d0cd8f184d 0x268a6d1c8ff1636 0x1c426d2c98d0b96 0x2aac6cd4da7860a) (w 0x36a638e89a69b37 0x26dc4c585cb1341 0x26742e589869b57 0x36be1b8831e9b5b))) (q (q (w 0x240a692c3711a49 0x25626d8c91d15ee 0x1c744d84db38e3a 0x36de6d98db09b6b) (w 0x23f266ac36b19a9 0x17cc2d44db98406 0x36f6208872c9b77 0x1bc0b48dbb0816)) (q (w 0x2aac009801708ba 0x36ee6d0808d0116 0x15c26dfcaad1311 0x370e2568dc18942) (w 0xf046e2c357063d 0x3726404872c9b8f 0x25f448c8acf11d1 0x5340c380e69b97))))) (q (q (q (q (w 0x12b42ac4dcd8296 0x374610581f09b9f 0x11640378169184d 0x22c6d080170026) (w 0x37560c181689ba7 0x22c0098c270ab2 0x36846dd8dd3095a 0x100c200800e9b43)) (q (w 0x222600988889b77 0x374e0d981ab0b51 0x1174555806f1112 0xb4c3424889802e) (w 0x48c46c4dd785b6 0x26ba6ecc9491276 0x366c4444ddb8e3a 0xff41ff800e9113))) (q (q (w 0x1bc6e784589bbb 0x4c6c081691baa 0x22260448889002e 0x22246efc6271bad) (w 0x26cc24989b69113 0x378e2b684889bc3 0x36845c38889001d 0x37966c78d809113)) (q (w 0x2e1c0078ddf1112 0x2b46ea48899b42 0x252c39289b29b43 0x377e38e89449bab) (w 0x37566ea8de78e42 0x2aac6f4c5a50e7a 0x3443c845c9bd7 0xbdc55148798022)))) (q (q (q (w 0x37be4df895c9bdb 0x626cdcd9b1bd5 0x197c0154deb801a 0x282643e8a088057) (w 0x269a6f8c5ab02ce 0x1c746dfc96b1b7e 0x37d61b783209be7 0x12226fbc0b10235)) (q (w 0x37ee2508df98862 0x37f649a83491239 0xc8a6ffcb31120d 0x35542bb432385ee) (w 0x12b41c48de89c03 0x2e1c6c08da10ab2 0x10cc0434d9b9b36 0x37946cd4de996e6))) (q (q (w 0x379604684049b37 0x25344ab8b9112b5 0x2bbc46c4e0392a2 0x1c8449e4e05927a) (w 0x250c35c89469c0f 0x252439089b89c13 0x383637688c09c17 0x15ec2b8858b1465)) (q (w 0x26b45c8898e8b17 0x2e464d98971136e 0x383e0068519164d 0x37a650a8de90b49) (w 0x2f6a417c82f1065 0x16aa5f2c2db17ca 0x2f6a708caab10f2 0x2adc2908b5d00e2)))))))) (q (q (q (q (q (q (q (w 0x374c5f28e110b4a 0xc4448e4b5d9556 0x1c8418889069ba7 0x38561a18e139ba6) (w 0x37241d38407067a 0x36405c82d70e5a 0x169c39e85590156 0x21425685591b42)) (q (w 0x272c12b870f09a6 0x2e1c16d8dd717ca 0x95e4448d9b16ba 0x169c1c48da11b9d) (w 0x1cf420549cb8b4a 0x95c39689cb0822 0x366c4448b5d170e 0x2226569800c84af))) (q (q (w 0xe6634383990b55 0xefc1c78c9700e5 0x95e12b872d077a 0x195a1c7c08d081d) (w 0xf041904b5d846e 0x366e5f6895c992f 0xc8a6e7cbbd0105 0xbdc6e34e1786b6)) (q (w 0xe3e045838e9b8f 0xc9418f835b01c9 0xbec17e887c9c33 0x4416d86569c37) (w 0x38760d985ed117a 0x20a70fc6f71295 0x38863888bbd05fa 0x1bba62ec34b18b9)))) (q (q (q (w 0x17bc2b84e2389b2 0x389e51985789c4b 0x38a64c485cb133d 0x25ea715c66308b1) (w 0x152c4be8e2d8926 0xfdc17f880e9c5f 0x2a0e5418086901f 0x1b0e4d486c3135d)) (q (w 0x1b0c35c86b3134d 0x272c0458b728d87 0x340b44e318b4a 0x38d61c485a49c67) (w 0xd02531c57d14c5 0x2f360068bcd098a 0x2aaa71bc7211291 0x159271cc5a51c62))) (q (q (w 0x6b46d04e3b88da 0x38fe6c085591c7b 0x24e449e8aad1285 0xb4459483409c83) (w 0x2aac70886870b56 0x391661580829c87 0x391e2d28e3d0b55 0x1c4408a86270071)) (q (w 0x35b401c4e498aee 0x1ca6b6c3410672 0x39160ac81631c8a 0x392e31382850d11) (w 0x3936313828b0d09 0x393e2bb80ab10f9 0x24da728c6f7126d 0x39564af8e538e42))))) (q (q (q (q (w 0x2dca72bc7430eaa 0x38fc7184e598a36 0x396e17d8a189c63 0xc7a72ec5e10ae1) (w 0x39642d24e5f841a 0x8d432b4e618e7e 0xd8c6fb4e638dca 0x2f3411983390682)) (q (w 0x31d41458bde979b 0x117455580710d12 0x29926fbc61f1732 0x351434286570502) (w 0x15c451e85f1162e 0x2302732c61f1732 0x1ce44f7868505a2 0x35fc30f8b990bea))) (q (q (w 0x1b740d68e329ccf 0x38d434185ab00de 0x2e6430f838908b2 0xc0c6b44e698cc2) (w 0x58e0b180829ad3 0x3912735c0890ddd 0x7c2736c0890dde 0x2341484e6f845a)) (q (w 0x2f0430182918d0e 0x2ca45e280130aee 0x1bc03885ab18ea 0x212738c45d1556) (w 0x250a737c2811cde 0x1c844a34e738e42 0x18740d089ca9ceb 0x169c25684ab1556)))) (q (q (q (w 0x39de2f28e350b4a 0x235e1a4835311ad 0x1b7434282d10cad 0xb543444e798c3e) (w 0x19043884e7b8d06 0xbd4557829505ba 0x19843a386e516b6 0x116c43c806f00e2)) (q (w 0x35f243ccdfb08ba 0xa541b782dd04ce 0x1c4411a8071170a 0x38cc22c866f1b26) (w 0x12b42ce873916b6 0x1cb42ac8747030a 0x2dcc2d58e4710f2 0x395c12b85f30bde))) (q (q (w 0x1c7449748799c72 0x39f66f38de09b27 0x21e672b843f10f2 0x5a273fcaef11d5) (w 0x2aac03785ab163a 0x199c2568e3f08ba 0x21e671c8e5710f2 0x38e443c85e51ba9)) (q (w 0x3994733860290f3 0x19bc4e584ad0942 0x95c5cc8df71cd2 0x236a71cc8791cae) (w 0x3996490895115de 0x390c3a381d1028e 0x17cc2f78e110dc2 0x2d6c59485bf1ce2)))))) (q (q (q (q (q (w 0x1bc2d285ab1c8e 0xe2708c45d1556 0x2d644874e438156 0x34a449083110662) (w 0x33cc00682dd0426 0x390c514895d10aa 0xaac7268c590e1e 0x309c2f787390562)) (q (w 0x36840c5875b079e 0xe9c6e480070172 0x1cb422b85591396 0x12b425884a11c22) (w 0x95c71c86670cd2 0x247a5acc8791cae 0x2bbc4764e059c0a 0x263c71cc9351c23))) (q (q (w 0x39c670287211ccf 0x17845e6861b028e 0x2d6c59485bf0bc6 0x16942d58e470cd2) (w 0x37dc03784ad0962 0x95c22e845b1556 0x21e45ac8e771cae 0x314c6258c4288bb)) (q (w 0x39a473c800d18b6 0x178c2f08dfb074e 0x156472384d3000e 0x21e45ac89cb0c2e) (w 0x9b230dc45d0e5a 0x384a625cad51c2a 0x382c42a8cf31a52 0x3164721870f1452)))) (q (q (q (w 0x186c3348c4b1c9a 0x12c415882b50556 0x134c1c48073000e 0x156405c8e470316) (w 0x1d5c1d386170bc6 0x39dc22e872d1396 0x395c12b887916b2 0x5341a1831088bb)) (q (w 0x6840d48c671a1a 0x12c400385f50b4e 0x2dcc269872d074e 0x12b42ac80b90116) (w 0x117463a8aab0712 0x179c66185a68c37 0x12b4255861b0eb6 0x134c1c4872d1012))) (q (q (w 0x11740458c7516e6 0x2abc438445d9cae 0x5f42a544ab9182 0x1ea4103461b8a9e) (w 0x21e66ec89068f53 0x2582514cbff1175 0x2d664bc8973155a 0x238a625c25f084d)) (q (w 0x330e4bb8913159e 0xa7e37e829f0df1 0x37664a08725133d 0x37de4c48aef11cd) (w 0x384e4c38aef11c9 0x3856026837b04d9 0x169c2d585f316e5 0x13642f185a49caf))))) (q (q (q (q (w 0x179c73685a69cd3 0x181c37e4e699cd2 0xbdc1ac831e9cdb 0x30be617895a9cef) (w 0x39e64a085cb1279 0x3a0601c803b0655 0x1562506c4d91419 0x6a42bd4e8381ba)) (q (w 0x2eee0d88bba9d0b 0x169a743c0b10071 0x2c5c19f4e899652 0x4cc1a04e8b898a) (w 0x1c844a041338672 0x3a3e2f085a49d1b 0x2d6a748c54b129d 0x3925adc5ab18ea))) (q (q (w 0xdce192831f06e6 0x1c44749c1e510d9 0xc8e17b835d0646 0x2cba74ac74108b9) (w 0x3682597ce7b141a 0x391c6c08b730116 0x3a6672385589d2f 0x180c00982911639)) (q (w 0x16ac63a8bc1178a 0x2345df42918b4a 0x46e5dd811a963b 0x1c447238e931af9) (w 0x2d6c38b845b0cca 0x1cb41e6800709ea 0x1c27a8e9908ba 0x2eee22e87150e5a)))) (q (q (q (w 0x242437b8af711e5 0x2eec5c284590cca 0x3a54396874f0ea2 0x1bba22ec43f08ba) (w 0x9f25ddc6831cf6 0x9f617c83af1976 0x11725dfc0b90a9d 0x50c18f4bc1901a)) (q (w 0xebc66a4bc5864a 0xa3c1d24d7d85f2 0x21c0418e0c9d27 0x124c4034e95810a) (w 0x2bdc3fe4e998032 0xc1474a4af79006 0x3a7638e88329d37 0x188c00786e50955))) (q (q (w 0x17bc2f98dfb1d32 0x369a74cc43f1cc2 0x148432b4da78c46 0x369c4174e9f8a3a) (w 0x36040b281671d32 0x2bda417c45d04ae 0x80c61a4d81887e 0x26c448b88fd125e)) (q (w 0x2c9c6d38d809d33 0x20bc32c865b0712 0x1c42417c45d1782 0xef43964d81860e) (w 0x3a8e22e8d2b1d43 0x2bde21f8d8115ed 0x198422d802d0e21 0x11745e08d8115ee))))))) (q (q (q (q (q (q (w 0xe9257bc82f0c3e 0xa3c0078ea582ca 0x2e640808af7060a 0x20be22e8257105e) (w 0xd0c1a4833f10a1 0x1ca57bc0390076 0x16942d384f502be 0x10fc24980189d4f)) (q (w 0x37a460f8b27100e 0x201c74e845d0e86 0x11746f48c1f164e 0x48c24988e69d3b) (w 0x26326e5cdcb1c5a 0x51c6e589331cfe 0x2f346e5cd871b22 0x1cc0e8845701ce))) (q (q (w 0xe741d383bd10ea 0x17cc2f2800f0512 0x12847128e610b7e 0x19a433384ad0962) (w 0x20bc5e08257087e 0x59474e83050026 0x1d0c22e8e5702be 0x34266848ea690eb)) (q (w 0x7346e54e2d860a 0x361c16e82691b9a 0x17840078bcd045a 0x4c07385bf0bc6) (w 0x19a4182843f1b3a 0xe9c25884ad0dce 0x1cc22b83b5072a 0x57c3338c75077a)))) (q (q (q (w 0x21d47168c1f0b56 0x95c5e0882f1d3a 0x34226e5c72d08ba 0x117474e830504ae) (w 0x10fc1da8db69a13 0x117443a8bc10e5a 0x38b611682dc9b6f 0x3c2f68df312bd)) (q (w 0xe54380870b1c5a 0x36dc331872d0eaa 0x16fc60f85ab18ea 0x3a7422e82571a12) (w 0x1c2e6e5882f10ea 0x207470748759d46 0x34262fa830702ce 0x1a226dbc3051d25))) (q (q (w 0x2eca6e5c5ab072a 0x13d468a4bb3860a 0x168c5af4dcb9b96 0x30d44284b5f8e1e) (w 0xe43fe83410406 0x2c9c41f88030076 0xe9c6e5870f16be 0x2a842d18db6907f)) (q (w 0x21445e0883e90a3 0x95c22e870b10ea 0x1c04343483f8e5a 0x38ac27a85ab072a) (w 0x1174385872d107e 0x1a1c39c86ee907f 0x16ac0428087072a 0x1cb46e58b5f164e))))) (q (q (q (q (w 0x95c43a8851107e 0x1c2e385882f08ba 0x1c543a784f51be1 0xefc1de80730e82) (w 0x1c2c22e825710a2 0x24ba417cea30e5a 0x1b0c545483f9bee 0x269c4d9896b1312)) (q (w 0x21d66f989ac90a3 0x1c744b88aad131d 0x214622b885110ea 0x52c6d8871d107d) (w 0x116c07384b10cca 0x1cc21f811d10a2 0x1ac437e44b1877a 0x26b44b889b70a62))) (q (q (w 0x199441a89590e3a 0x3c16e82df05ea 0x1b9c19c84b10bda 0x1c445048a1903d6) (w 0x1c5438b874d0e9e 0xe543a883bd0e82 0x16ac63a815f0726 0x95c2df8c1f164e)) (q (w 0x20bc385845d1782 0xef475341eb8e5a 0x7ae22e872d03d6 0x31d45068e7b0021) (w 0x1176731866e84af 0x12c639684551a25 0x1c2e16882d50cad 0x20be34786b30f9d)))) (q (q (q (w 0x1da6492876911bd 0x23f448b8abb12f5 0x380c4ac483f92d6 0x21d629086ec90a3) (w 0x237e2f685f10021 0x31d4388839319dd 0x46a1c9c72d0b56 0x10d41c9411b86ce)) (q (w 0x7ae0f580150866 0x28121b3c2f71c31 0xaac16e4433877a 0x282632e845e940b) (w 0x2f0601e80390af1 0x344e1db82f906e5 0x36c64bb853112c1 0x372e4a2871d1295))) (q (q (w 0x16b26f8c0071c31 0x38660088e0382ca 0xa4a1b6c36d10d9 0x21b659683a305a6) (w 0x21a715c4d50021 0x37c2ce4e2d89aa 0x32730c5550aba 0xf946b24e7f87ee)) (q (w 0x375e6eb8bb49acb 0x33aa681c6d11a05 0x346294ceb85fe 0x34be1b58d2e98a7) (w 0x15524ebc9d7010d 0x1ca62fc55d18be 0x169c2d2815f099e 0x3a7623c843c9d27)))))) (q (q (q (q (q (w 0x10f4341851f1775 0xc1c6914bbb89b6 0x37cc38e8e289a47 0x277671689dc9be7) (w 0x3532714ce0f1429 0xab41ce4d4d85fe 0xecc6a643b18762 0xd441aa88d49c5b)) (q (w 0x3a9e0ae85a69d47 0x2492754c0e10ab9 0x248a755c90d0692 0x15d2756c90b0692) (w 0xc9a757c57b094a 0x41c01c4eb181b6 0x270e2c889c29d67 0x15ce2f085830ae5))) (q (q (w 0x2f626e5c7211b95 0x1be2758c3431d62 0x3ad64d7899f180e 0x157275bc7211275) (w 0x1f542274eb981b2 0x15742c88c669d77 0x7360c081cc9d7b 0x1fbc3c080c90625)) (q (w 0x7aa34ec3510d3a 0x11c431d47ef89fa 0x3112001c0030432 0x1d544ac42198ba2) (w 0xaa44264c458e3a 0x10fc58881ea909b 0x3b062c685549d7f 0x13fa001c7db0005)))) (q (q (q (w 0xcc31d4ec389a6 0xa1c0394ec5806a 0x3b26278862c9d8f 0x18e2765c7310c6d) (w 0x2d0a10ec21d0d92 0x173c2e882190006 0x87476286ab0b96 0x86631288608007)) (q (w 0xc430c721197d 0x2552001c7530922 0x11c47654cbf8eaa 0x173c2e88b430fb6) (w 0x18c42238cbf0b96 0x1d4c24880030402 0x229a001c21d1d8a 0xe0018cbf8eaa))) (q (q (w 0xc765c755129d 0xe8c0b28c428007 0x189c18281cb1bae 0xef44f98d230ffa) (w 0x1ff634f8d2b050e 0x1ff4766c72111e5 0xe8a001c5bf0006 0xc140e58dd71ace)) (q (w 0x27cc69187ff0c4e 0x1a7c6958287077a 0x19b42df80031ce6 0x57c7634003988a) (w 0x1cb23fec39f073a 0x1e246c647ff800e 0x14f427f4d678ffa 0x2c6a6c6c69f09a6))))) (q (q (q (q (w 0x242466c82030d3a 0x1ffc3aa86ab17da 0x19c45f98a290de2 0x363476588610d3e) (w 0x1a763a9869f03d6 0x23d2621c00d1885 0x3114336869d0eaa 0x115c27f40038006)) (q (w 0x14f635084d30a7a 0x1a7617c83b70ff9 0x62c03983bd1ca1 0x1cb43ff855d0ea6) (w 0x14f43aa869f03d6 0xe3368c450006 0x14f631284db1d39 0x19b61f383e918a5))) (q (q (w 0x2792350c6c717f1 0x324f2c627060a 0x25725fcc5f1051a 0x2012001c7550006) (w 0x348c0f982091462 0x2dc40394d8d8576 0x340c70c4b7185f2 0x340e31284db0396)) (q (w 0x375e5e081090ae9 0xaea74ec0430939 0x2782104c209050a 0x189426d843d15ca) (w 0x2b963688e4c93c3 0x350e00b86251a85 0x3a3c8c1f30f21 0x2b9631381cb15ca)))) (q (q (q (w 0x1ff2763c08709bd 0x11a424d47fd8766 0x3b2e04c80931166 0x216237ac3010de9) (w 0xa1c1048d8d1a46 0x340c69583bd05da 0xa8c3f842098d3e 0x2ac430d84f105db)) (q (w 0x228c2258a31141e 0x1c84278c9391276 0x19c437886ab0412 0x1ffc6334d038b7e) (w 0x15542ae84d30b02 0x1a7c68185a70b4a 0x172c4b34d038b7e 0x186c1764d8d92c6))) (q (q (w 0x28c45588bf30c37 0x218454589730896 0x1d4c6c68ecb0e62 0x19c433186f10d56) (w 0x3b2c3a98dac9d97 0x198c34f81eb1a06 0x39141de8da09a07 0x157426987010dd2)) (q (w 0x169c2d2872d0206 0x340c380c69f03d6 0x822681c0030b7e 0x186a104c6630e02) (w 0x112c5588a310a5a 0x218410489391276 0x1d4c3558a290e42 0x198c38086710de2))))))))) (q (q (q (q (q (q (q (q (w 0x1cb2104cd030006 0xe4638786850722 0x2ac451885b905d9 0x1d544a642ed941e) (w 0x19c43788bf305da 0xbb63a988610d56 0x383c1468d151a45 0x359c1cc84db10b2)) (q (w 0x2c9c42c43918722 0xe6603784d313c2 0x1b4467a88df10b1 0x17c457283990722) (w 0x1d4c51482ed16b2 0x13c2176c69f03d6 0x1bc41768721103e 0x394a176c6710cc6))) (q (q (w 0x62c7618073077a 0x1d54396855d0e12 0xbb634f81eb05da 0x824176875512ad) (w 0x3652001cd030006 0x1c744b542098d3e 0xe0018c4485db 0x9b21c8cafb1b01)) (q (w 0x3921ccc369041a 0x4465e44f18026 0x1c06594857a8c37 0xe7a384c27f0739) (w 0xc141d148df85a6 0xe001895e93c3 0x346a572c35311d9 0xed46ea4b598b22)))) (q (q (q (w 0xe3aa8002988b 0x392c6158e6f1c45 0x375c67680130c4e 0x30ae106853d1c36) (w 0x15c25d7cbaf1c35 0xd241974cbd8946 0x16ee3f485ba99db 0x210c6954cf580be)) (q (w 0x30ac3748df49a07 0x169c74784d3000e 0xdbc2c185e1175e 0x13dc10680729857) (w 0xeec406815f063e 0x3a3c1b78c2b1baa 0x160c2f08baf0b4e 0x18bc3748a269857))) (q (q (w 0x1c3ff868d0d4e 0x2f02513cddb09a6 0x1ba40ae83250416 0x1c3ff86a70e0a) (w 0x169c747853d09a6 0x2f062c185e1175e 0x10e431481e51095 0x1c441ac857115f6)) (q (w 0x118453989a683cb 0x79451985730e3a 0x2aac6158a271782 0x17845d785a71d1e) (w 0x370476041e58b06 0x7960f285830bc2 0x19a40f280030eb5 0x1c120f2c0030cce))))) (q (q (q (q (w 0x15ce3968df501b6 0x1cac425c53b1d85 0x7245114a27800e 0x7262c9836f01b6) (w 0x1c140f58a270e59 0xc7c17c8dca944f 0x2f06396868d13d2 0x30ae26584cf091d)) (q (w 0x12e4615872b09fd 0x1c29d80490b26 0x289c5e080070fde 0x2fd20e4c36f0392) (w 0xb4c14785e30bce 0xbe46b38b711a56 0x1fbe03787ff00da 0x16a4313867d03e1))) (q (q (w 0x98406a818304c6 0x1ffc1e6831f064a 0x98a0f8c10300de 0x40c0f882fd05f6) (w 0xf3473b8e710b7e 0x1fbc4f4806f0ffe 0x289c03787ff0d1a 0xc33486670392)) (q (w 0x59c66041c983ca 0x372c17c8d990026 0x1a34204862f03e6 0xeec6ea41e58e5a) (w 0xc33481c903ca 0x72475f8ec08393 0xc3ad80030cce 0x57c4ff8b708393)))) (q (q (q (w 0x391c26d8ca083cb 0x1c1435381e501aa 0xbec1e2872d0d4a 0x7c61e2831f064e) (w 0x1cb4346862f03e6 0xf14001866906d2 0x37523f7c1c9079b 0x289e3968a750f1e)) (q (w 0x7241e283690fde 0x1cda0e4c0030cd2 0x1c1439647ef9b5a 0x1ae475f87f694eb) (w 0x34ac30c89570fef 0x186603685930092 0x1ae437c85250fed 0x164c33480490fef))) (q (q (w 0x2dc673980030cce 0x29d4396868d0c32 0xc333866912b6 0x345230cc0030eb6) (w 0xc4ad4bc189a6 0x212c68a8e5297eb 0xc333861903d6 0x1a343548b709857)) (q (w 0x1d6c5fa86191856 0x8bc13646198006 0x2fd62c8855496e3 0x24c230cc6191b65) (w 0x262c580873319da 0x71c0a680eb173e 0xdd4024872d0e0a 0x30ae3ab89a11232)))))) (q (q (q (q (q (w 0x20a44fd80f91399 0x18bc3168173040a 0x2e7c396868d0e0a 0x16244be898b17e6) (w 0x1b1c3648c2b0b22 0x24644438841118e 0x1502363c7571342 0x11844c584b914aa)) (q (w 0x3ac75f8637173e 0x71c0a7814d0306 0x12439686a50e0a 0x1b1c3ab89a106ea) (w 0x282c6b289308d93 0x3ac4a386390426 0x18dc236846f0e42 0x16246d5898b0ace))) (q (q (w 0x231c3ab86c70d92 0x107c51146c79082 0x7ac27f84b31c8e 0xed4404801b09a6) (w 0x7246ed83750d8e 0xc33486670c32 0x1b260b380868d8f 0x16ac2d38aab14f9)) (q (w 0x1a343fb4a7d8a82 0x19a433380490e5a 0x15da3fbc6c70006 0x128c14885ab1652) (w 0x6c26981eb09fe 0xed440483c70792 0x199c30c87570fee 0x2d2c31747f78006)))) (q (q (q (w 0x3b0c4044b4b8d72 0x2d2c3468c2b8e5a 0x12cc2568a6f0426 0x18641ba80490fee) (w 0x1b1c00186690cce 0x1864622872c8fef 0x32345a547f78fee 0x12436387f70d1a)) (q (w 0x19a430c83750cce 0x2ca40a546c78006 0xf2426985ab1c8e 0x12439683b51012) (w 0x295453e47f786ea 0x53c0a680dd0306 0x29f63528705038e 0x1d5c1ba80490fee))) (q (q (w 0x11840db800a9697 0x159c0758565029a 0x2d2c6d689871d7e 0x1d5c4ce83750092) (w 0x38b407d892c8017 0x1c8431789431052 0x60c2a7887f117e 0x5cc0e38a210172)) (q (w 0x30ac34686a50e0a 0x36b44c3856701d6 0x1644256858912f2 0x1d5c1ba800b0966) (w 0x72436389151b52 0xc33486670c32 0x19a43fb86188017 0x29f400186670b12))))) (q (q (q (q (w 0x1d5c1ba80490b12 0xc33486670c32 0x1fde6ce8e368d8f 0x180a53ec0030eae) (w 0x10fc25c85130362 0x252431684611a56 0x1240a687210aca 0x199c3ab8da506ea)) (q (w 0x1a344c680030cd2 0x29f438281c70d4e 0x2d2e30c800b0d8e 0x18bc41480fb173d) (w 0x38b4499862d1857 0x25fc390894902be 0x1c140b98b4b0b22 0x263453e868d0d4a))) (q (q (w 0x18643ab89a30d8e 0x246c465888b0cce 0x36d400580030392 0x1c8443c400b8016) (w 0x1b1e1438d228c33 0x268e483835311b1 0x169c0e68cbd0c39 0x212c2f085831cd2)) (q (w 0x2c3ad81eb0a7a 0x28ca0e6c0030cce 0x12cc38785771c92 0x3b0c59785ab0946) (w 0x14f40e68dc909a6 0x7ac00580030cce 0xe9c68a8618839b 0x160e3ad8ec10e5a)))) (q (q (q (w 0x37242c1884b0eb5 0x199c0e4800b03d6 0x367414845838006 0x1bc03884d31096) (w 0xc33381cd0b06 0x1c7447341cd83d6 0xa4455987d08523 0x48c3e8458396c2)) (q (w 0x2d8439683a70522 0x36746ea42919d82 0x199c0f581cd0522 0x73600581c90006) (w 0x2422148c503181d 0x1843d446198eae 0x1bec6128a6f0536 0x205c30c89130c5e))) (q (q (w 0x186648c8c471136 0x20a402f85bb1401 0x8144be85bb889a 0x3afc317862d1d82) (w 0x16844638841110e 0x139c148484b8c0a 0x329437c8a73040a 0x1ae4355862f0c5a)) (q (w 0x1244302884b0523 0x1a3438281730c32 0x19a412481c9039a 0xeb2425c0030cce) (w 0xe0c3c08cb10f8a 0x25f473a844d1052 0x2104463870502e6 0x18bc1028353110e))))))) (q (q (q (q (q (q (w 0x39d2420c68d11d2 0x16ac301867d19fa 0x319c0c585a7184e 0x18b4420855d18f2) (w 0x1c140b986191d7e 0x72400581cd0d1a 0xc33386690492 0x30ac11448419096)) (q (w 0x1f743da844f08e2 0x17c3c0842b0faa 0x7f410282bf0a56 0x32747628a7314de) (w 0x18b465286fb0df2 0x1ae414886ab0c5e 0x5cc30c88410fbb 0x73434682490e0a))) (q (q (w 0x19a433384910392 0x2443f146198006 0x29bc15f85030a66 0x16c37d86f914e6) (w 0x1f42048c29100b2 0x1f7404885830b72 0x1f52148c6c30492 0x4b422780470eee)) (q (w 0xd4c0de80c30856 0x16c473862d14e6 0x151c3ee80910e3a 0x1b0c5b08ddb0522) (w 0x73434682490c32 0x199c24881c90016 0x16ea048c0030cd2 0x30e317862d040a)))) (q (q (q (w 0x30c4bc858d0531 0x22fc34685a10c0a 0x5cc48a883910fe 0xa8422142918e0a) (w 0x26ec0788123161a 0x1d6c2df8d4d125a 0x250c354815f1a56 0x22fc06385230e42)) (q (w 0xd4c4d4883910fe 0x110e4ce86a70e0a 0x63c6498c6f158d 0x319c2d38c270c06) (w 0x81463c855d1b5a 0x21fc3178ebf0c5a 0x24544ce809b1072 0x1c140b986c10a67))) (q (q (w 0x267404d844312f2 0x23944d482910d1a 0x199c0e4800b122a 0x160e0488003039a) (w 0x14cc63c82c10fdd 0x25e42c186fb1d7e 0xa444ce809b0886 0x734346870502e6)) (q (w 0x239400189a90cce 0x72404889150016 0x2572048c0911b52 0x18b20e4c0910eae) (w 0x1fda0e6c62f1052 0xa4604880030392 0x3724160c4d31c8d 0x16ac3368d068887))))) (q (q (q (q (w 0x2bbc4c6453394aa 0x35342df89330a66 0x6c71b815f1a56 0xa4438286a70eb6) (w 0xc00588eb0392 0x2e0488db50122 0x257a048ce470ab9 0xa463ab81c98016)) (q (w 0x722299c0c11051 0x2b342b343cd879a 0x88e11186388b07 0xc4c2ddc62b0a9d) (w 0x19b65718dd28c33 0x3b0c20f84b30ba9 0x7ac6e4872d00de 0x199c33483750092))) (q (q (w 0x17561e681c90006 0x23b406383530cd9 0x24744dc89810baa 0x110a2eac00b079a) (w 0x7ac2ea855d1b3a 0x110e0e482910006 0x1af431c82bf0df5 0x3dc23881768bab)) (q (w 0x324c0aa8c1701f2 0xb8c37d86ff0d76 0x1eec3ec878b0baa 0x111c4fd805f0f62) (w 0x81431681cd089a 0x1e5a0bbc62f03fa 0x1aec5cd466d81ba 0x63c64986f90dfe)))) (q (q (q (w 0x319c2d38c270c06 0x175475f8c790aba 0x2604336862f040a 0x1a34382817302ee) (w 0x19c41e6891d0886 0x124433482490b42 0x223c42488cf0cce 0x26944d68003136e)) (q (w 0x81a0bbc00b0522 0x27d43d38c1d1402 0xb8c0ec87b90f76 0x1bec4fb84470536) (w 0x233c59b85d51bc2 0x1ac4347888f1092 0x289a1e6c9b71366 0x7240bb83c506d2))) (q (q (w 0x374a0e4c0030cd2 0xe9c2c880b915ca 0x7ac39685550aba 0xf344c089b90cce) (w 0x26b414889a502ee 0x247400186690492 0x3782221c00b0392 0x19b62c88555087e)) (q (w 0x309c2d5801519e1 0x10fc2ae8c6701c6 0x110c204866d0926 0x26cc1e689810392) (w 0x199c14889a502ee 0x26dc4d686690492 0x16b2001c0030016 0xe2005c73d17ae)))))) (q (q (q (q (q (w 0x1d0c00141778212 0x7b60f687108393 0xa460b38b651a45 0x95e31284db04ad) (w 0x2121e6cda10ab9 0x27aa221c3fd13ca 0x2582336ce330022 0x1aa64bc89731516)) (q (w 0x1dde6df87251c81 0x24dc3e8c72512b1 0x28ec07e87868fbb 0x1fbe392893c8fc7) (w 0x169a3fbc4d91a05 0x6ac6d043cd879a 0xf32420c5a70aba 0xbac213484b9396))) (q (q (w 0x2586375873e91cb 0xd2418783871689 0x325a179c44705e6 0xbec6e849cb86d2) (w 0xda4105832693d7 0x169c0d48eae944f 0x2b36063855094fb 0x1a6c317829b0df5)) (q (w 0x6bc0a640bf817e 0x2fc4e64ae3834a 0x210e26c8842817f 0x27ca572c47d1c49) (w 0x1c1472249f38552 0x40c2d2815909a6 0x2322597c5a71096 0x100c2008b4593be)))) (q (q (q (w 0x24825a5c0030e7e 0x3ac1e88b61865e 0xbca5b2ceaf175a 0x24244a88e911476) (w 0x219c4538921129e 0x2fcc3f142f392ae 0x254466c832f1852 0x24844a789551212)) (q (w 0xaf44ab8867114e 0x10123f1c3d11482 0x24dc39f87e3170e 0x199c6f78b651bde) (w 0x1f8e0018b2f0392 0x98c007822d13d5 0x19ec33e815902ba 0x169426987ff0e0a))) (q (q (w 0x1f8c2d3810313be 0x3b22116c0031696 0x134c34147e389da 0x1d1c11649eb8ffe) (w 0x2904179422d8006 0x14f401c8eae85e7 0xbce6f782f2965f 0x3abc5978113162d)) (q (w 0x2cbe75e85548227 0x18e460e8a3b13f9 0x24844a7895512a2 0xbcc4ab8867114e) (w 0x24dc6f78a41052e 0x29f46b48073165e 0x2d46778185031e 0x1c440f5872d0ffe))))) (q (q (q (q (w 0x169433f84d30cee 0x72433385a70206 0xc3a3822d0d5e 0x72433480030e8a) (w 0x8b6200873e8393 0x1cb2179c08b1bc9 0x1c9449b49fd8812 0x2d2e3a387dc94fb)) (q (w 0x239a0e4c1c90006 0x25725b2c9891422 0x1d1c4ae41c98392 0xc3a381c89737) (w 0x14ce06485328393 0x58c2d34c0f8a9a 0xd1448d41638206 0x15c43bd85a4868b))) (q (q (w 0x309e00a8118982f 0x1c4468786251c85 0xd745de82f70646 0xd760ef803a8647) (w 0x30ae18f81f31461 0x26b2622c7211271 0xac41924c479ce6 0x101c16e82f5055e)) (q (w 0x390c33f868106da 0x1c442d28113048a 0x3abc6e18323177a 0x15c423c847d175e) (w 0x44e33581c90b0e 0x9164c0844b12e1 0xbd636186b11365 0x91a1b6c08b1cd5)))) (q (q (q (w 0x39d44db440785ae 0x16943bd858a8b0f 0x112c4b6466b8b4e 0x392637c62d12fa) (w 0x172c39b4c8d815e 0x257c4a88c2f178e 0x1d3c191893712aa 0x7243a681130ea2)) (q (w 0x7243a685868227 0x26245cf899e8647 0x44e0898dd48b0f 0xadc15c8c8d063d) (w 0x137c0378e888573 0x323638a8c16978f 0x254264bc1c90cca 0x327635c894d1516))) (q (q (w 0x169265ecec30ffd 0x2604615800709a6 0x2ab2615c2f712e2 0x24f449c89410b96) (w 0xdc43328c2b0e42 0x44c64b81c90e9e 0x19943354c2b9baa 0x2a2c49c466b8392)) (q (w 0x257c35c8721127a 0x30ae6158c46992f 0x19ac6238751192d 0x30ac19181130cca) (w 0x1d4472841138392 0x44e08981c90e9e 0x259c335ca8b1309 0x14c424b8e069857)))))))) (q (q (q (q (q (q (q (w 0x1aa46158c450896 0x11a45a844978d72 0x25c44c089a50d53 0xc8c6238497131e) (w 0x32340e481130cca 0x1d3c0e481130cca 0xd3c47641138392 0x245a191c91d1206)) (q (w 0x1d04089434f8d1e 0x1c1474b41138392 0x169c2aa818303d6 0x72408987150ab2) (w 0x7265a781448227 0x39224bc3770e35 0x1cfa622c0ad0306 0x29343444c8d85e6))) (q (q (w 0x2c1c47e4c979cf6 0x33c634787ce960f 0x340e4aa8959129a 0xf3a683c4f70d59) (w 0x346e683872d030a 0x3012691ce131259 0x30164c588e91b56 0x8525bec46116f9)) (q (w 0x1d447294d4d8e82 0x89c31c4d4d9a9a 0x131a362c6c51b4b 0x10be21785650b92) (w 0x30ca263c6bb1399 0x1af41114da98baa 0x36d66a6895c8447 0x30c44fa85cd1c75)))) (q (q (q (w 0xdd456e4c31957a 0x273411189f495bb 0x26e2111c9fb157a 0x337a6dfc7210e8e) (w 0x13942164cdf8342 0x54e0468152885b 0x37b2272c51d1bc5 0xc2c6f74dc186ae)) (q (w 0x1a8e31386a29b87 0x349255fc623157d 0x15f472e4d2585f6 0x34266848a149b97) (w 0xe6217ac63505e9 0x1b84221439985d6 0x292e11f8a4a8887 0x2ba26e8c5ef0b49))) (q (q (w 0x188470e4ae98b5e 0x375e75888f09ba7 0x2242660c2f91981 0x2c5c69d489180da) (w 0x34ce3728d329a77 0x21b26f1ce3f0aa9 0x1c3c74d486d85f2 0x34365ac8d0c9bcb)) (q (w 0x1ca6c5c4c51b15 0x38c42aa41e583ca 0x3f407d8d889bdb 0xc0c5ea4d89865e) (w 0x446181811097ab 0x374a17ac6f105e9 0xf0c4484dd3890a 0x22462008d328787))))) (q (q (q (q (w 0x362a699c3071bc9 0xbdc6f84d8b962e 0x37c634d8cd69bcb 0x37c44fd8c1d1905) (w 0x36fc6da4df597e6 0x15026dacd4d1292 0x5c1844dbf89f6 0x384e50081cc9c1f)) (q (w 0x201242cc00f10b1 0x386e0068011001e 0x2962678c6b119e1 0x2f8430181b1034e) (w 0x29662ca80490cca 0x3f4394c7291399 0x3400888589c3b 0x388e55988ec90b3))) (q (q (w 0x357a712c15d0319 0x282c4fb4e2d86c6 0x38ce03485aa9c63 0x91a71dcc591ba9) (w 0xb3613b8273059a 0x113a71fc533061d 0x2a2c31b8c2508da 0x189426d868a9c83)) (q (w 0x110e370828d0886 0x125a70cc4db1c31 0x232224bc5950cca 0x2072722c3fd07fe) (w 0x110e221830702ce 0x184240ec71d1311 0x39462dc8e4b837a 0x359c19d84d31c65)))) (q (q (q (w 0x2bbc49082ff06ca 0x25641e8849711b6 0x1c4c6da871d0e6e 0x257c61785cb193a) (w 0x1d344ad89550e82 0x2e7a1b2c95112ae 0x8744e644978332 0x159423789fb092e)) (q (w 0x2c6c34d8c850b96 0xd9447a882d0e6e 0x229c4ad8c2f0b96 0x257c4aa882310ce) (w 0x1d343a0895712a2 0x18da10ec909129e 0x3314149436588da 0x2e005868a892f))) (q (q (w 0x2c5c61e8ceb16dd 0x20ca5b7c4c50022 0x57c4364c9d964e 0x792662c3b700e6) (w 0x8720f2c80d0d4a 0x10563898db5082a 0x21404180390a11 0x79436387890076)) (q (w 0x189431382f90776 0x1c4c6da821d082a 0x344a284c74103cb 0xe8c038806d109a) (w 0x1cda363c2f910da 0x37cc4af4ceb8d86 0x21b47498c4514b2 0xdc46d78321041a)))))) (q (q (q (q (q (w 0x36d410e83bb05f2 0x142420a86290e26 0x18a62e58cea86e3 0xdcc10782b71019) (w 0x2bec1b886c702be 0x87417c83bb082a 0xdc628487131b6a 0x7845d583d10c51)) (q (w 0xbe4406840906e6 0xeec4aa85090026 0xdc410e87131b6a 0x8763a6874112be) (w 0x8744c781e51039 0x1c120f2c7510e82 0x87626d8257199a 0xdc6182830710fa))) (q (q (w 0x105668a84d3164d 0x874183830510a9 0x189442a45098e22 0x2fe414846298c4e) (w 0x59c20a8a550746 0x794284870f0c52 0xa4651985ac83cb 0xe4c39684cf1a29)) (q (w 0x25c467889b28727 0x10564d689a5136e 0x256a1a7c34f1231 0x33c449145099a06) (w 0x18a6496892b1262 0x1b1e39684ff1a29 0x257a314c629125d 0x7960f288559b66)))) (q (q (q (w 0x21f617f83f71625 0x10d625e843515e5 0x26020f2c1e51ca9 0x2b144cf49238646) (w 0x150252ac9a112ce 0x296625f84bd09f2 0x15c42ba877b0521 0x2bee1828c7a8523)) (q (w 0x9d246fc8df0745 0xba61748b138466 0x15ea0f2c75103c9 0x1e1a5fcc03d0072) (w 0x31ee41e88831186 0x3862678c74103c9 0x245a681c0890116 0x212583c71d160e))) (q (q (w 0x2854144827f1d26 0x59c42683729a27 0xbe4596839d02be 0x29e61838a7886e7) (w 0x13fa678c74f19e1 0xeec1b94daf899e 0x38ce165839c9be7 0x3976244803b0ca5)) (q (w 0x147e328851f0ca5 0x39a628d85170c9d 0x197c24480451cb9 0x194c56a864e9cbb) (w 0x39be21b81651cd7 0x285472e85a50b4e 0x1abc2844e5d8cbe 0x397672e8cf09ce3))))) (q (q (q (q (w 0x64427882f1009 0x188c3108a1f1066 0x33c472e8a15100b 0x3976353872c9067) (w 0x28763888d2b143a 0x16942d38e6f1a65 0x364c49a4e6f8e22 0x236c2e58aee9ce7)) (q (w 0x25444aa895f1242 0x197c50e8e6e9d13 0x143c25d4e8f99e2 0x16946f4803d006e) (w 0x188c30f8e91942a 0x197c4198e8f0c42 0x1c74191483399e2 0x52c191c94f107e))) (q (q (w 0x57c6c3871701ce 0x169c73782f90e2a 0x28546788b690e22 0x3a3e50e8833009e) (w 0x8ec0f38ea5196d 0x19747374e938ca2 0x28766788a1d1d1e 0x39be38a81470645)) (q (w 0x201401e850f18e5 0x188450a85a51bd2 0x31ce678861f0c46 0x1bb2419c833143a) (w 0x2876329864f05b2 0x1b6c08189e5010d 0x39c432749e5942a 0x37a6678883313ca)))) (q (q (q (w 0x2e0419c851b0235 0x3a2208dc23d157e 0x7440738715028e 0x13c32b84b5077e) (w 0x46c08e8de9008a 0x33c44f28d33010e 0x39c6419808b142a 0x57c5a781d11cdd)) (q (w 0x13c738851b0b52 0x46c08e8de9008a 0x33c44f28d33010e 0x37cc419808b142a) (w 0x20cc0438cf1008a 0x2c1c4af4045942a 0x147c39584b48237 0x1c5c0a78322896b))) (q (q (w 0x12d432f804f0e2a 0x22c20481d1169e 0xeec69283728647 0x145c36385a90646) (w 0x21c22d80450a22 0x33c441989e5142a 0x22c71585a4808b 0x20cc0228323811a)) (q (w 0x231436d8854808b 0x23404580450cba 0x21a022c83319e2 0x1143108623142a) (w 0x162a022ccf11066 0x1c445b483051aaa 0x18843118bf886e7 0x28542d3837308b7))))))) (q (q (q (q (q (w 0x2fe2022ccf1008a 0x3a421b9c011001e 0x187c63988050cbe 0x285467886210c46) (w 0x144624189d4896b 0xf2022c7510089 0x169c0b28e6b086e 0xf4329458b8b4a)) (q (w 0x1d34022403b8076 0x1c441cb85a6808b 0x20ce16d86ec8e2f 0x11625a87170089) (w 0x39ac45e8a250ca1 0x1c5e14183a2896b 0x275626c86db1459 0x25aa022c74d0089))) (q (q (w 0x242a4f2c96d0d66 0x24644868917158a 0x2c1e7118980944b 0x25b23b4c76912e5) (w 0x24644be88ff1576 0x24d452f88ec9577 0x11252fc98f123a 0x2da444c40458e9e)) (q (w 0x1484327865f0e22 0x33c40468e9f0a3a 0x125c1d24c73808a 0x180c6aa8e6a892f) (w 0x133c2d54d258e9e 0x10f427e8a089a67 0x33c46c085a30726 0xe846998d148727)))) (q (q (q (w 0x35546e9870b0726 0x3a54706874f0c06 0x33c40228d811a4a 0x180c38a83708727) (w 0x11469283930e9e 0xdc667887111b02 0x31d21c9c5651315 0x20c50e8a09886e)) (q (w 0x31cc1b88cf11b02 0x3494504802a9a4b 0x5940418a5b0dda 0x31cc5b483710112) (w 0x33c46d38cf11b02 0x1474290864e8057 0x28262b2892686e3 0x125a015c74d0055))) (q (q (w 0x296e0448083060e 0x21d416a8a790109 0x2141688a7890eb 0x21d643a8cb70caa) (w 0x21d445e88330ca9 0x23471480869067 0x188c31080451066 0x20ce678802b0c3e)) (q (w 0xd0c07483770235 0x1c6c1d3831b0316 0x15bc2b688df016e 0xf465b860302ce) (w 0x1d3c41986490a3a 0x188c310870f008a 0x3a6678802b0c3e 0x142208dc40d092d))))) (q (q (q (q (w 0x15dc0848923185a 0x197c30f83bb0e2a 0x197401588050c7e 0x46c58e88df19e2) (w 0x187c311870f008a 0xac3a7880502ce 0x46e67880e90cba 0x20140228b1d1c51)) (q (w 0xac074865d0e9e 0x39fc5ea437799e2 0x201408d83770bda 0x3a432e86410e9e) (w 0x1d44678802b008a 0x6cc52d40e98e9a 0x188c30f80e902ca 0x33c4022802b0c42))) (q (q (w 0x1b8c241864e8057 0x2d3c0e88146808b 0x1d0401540e982be 0x46e1fe8bd08057) (w 0x1b94042847b161d 0x37743728e9286ef 0x19263118305001e 0x197647b82031215)) (q (w 0x3c24486e5155d 0x1b743454715802e 0x39a421b8e6a8e37 0x1d3e2448e6a8e9b) (w 0x1572402c6dd18ed 0x278c0f548339cae 0xe244f1868a90eb 0x1e663cc87e891ef)))) (q (q (w 0xa0614082e505b9 0xbcc20288bd15e1 0x5c1848ba485e7 0x4401b47e9802a) (w 0x18943644037801a 0x1b7c26c87f70b5a 0x17d400846c98be6 0xc0c5d049238be6)) (q (w 0x3a2c119833f0672 0x278e2f985f50e7a 0x1b8c3228d590cd9 0x325447d466d9a4e) (w 0x3ad437c8909194e 0x15e3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(1,0xfe07c03a41cc0db),(2,0x332042011004800c004),(3,13691756725),(4,50033617788953),(5,0xff07703ac1c40db06502fc1580a2),(6,0x6702b813c093),(7,0x6702b814609e),(8,0x67030c15c09e),(12,0xf00610288124070),(13,0x7683ac1820bd),(14,0x7e03781a80cc04e0170078020006),(15,0x22805400e006002a012),(17,884741),(18,53332421566534),(19,0x67030816c0ae049),(20,0x1fe0d705b82c814c09f),(21,0x7c836c1a80bb),(22,0xd506102cc144092),(27,0xce057028813c089),(28,0x61028812e092),(29,0x1d00e70710308144092),(30,0x638308144092),(32,0xf2049014806402c014),(33,0x8400a0030009),(34,0x1fe0e8073838819e0c3),(35,0x840120050009),(37,11275534473),(38,13423018121),(39,13423149193),(47,0x33204c0160070020004),(48,7248076835),(49,15839273147),(50,0x36811407a03a0160070020004),(51,0x27a04c0160070020004),(52,0x6b026c130097),(53,0x13007a03a0160070020004),(57,13691617436),(61,0x32a04e0170078020006),(62,0x18401880b8058028),(63,0x19806202e01600a004e022),(64,0x1fe0bf05d02d815c09e),(65,0x61028813e092),(66,0x6102bc144092),(67,0x678308144092),(71,0x6f815c08c016),(72,0xdb06a83281880ba),(77,0x7f03881b00c204f),(78,14295400556),(79,0x14501880b8058028),(80,0x7c03c01dc0e7071032018c0b9),(82,51682885148691),(83,0x54026012008a04201880b8058028),(89,0xb60598278130097),(94,0xaa04c02100a404a01c00c8054020006),(95,0xe206e02a813809804201d80b804401e00b004000c004),(97,0x6c03001680aa03500e004000c004),(101,0x22803400e006002a012),(102,0x1200108078038018),(113,0xb404e026012a092),(114,0xd404e026012a092),(115,0xd405a027012a092),(116,0x70036c1b00d406002ec16809e04d826412c088),(120,0x7f01c00dc03e019),(127,0x4e01b00b803c01800b8048020006),(128,0xec075839c1760af),(129,0x7583781b60c3),(136,0xff05b829813e093),(137,0xe907303781b60ba),(140,0xb604f026012e092),(141,0xff07383781760af),(142,0xd605b027812e092),(145,0x7902a80f006a019),(146,0xd406082ec152054),(153,0x17c0b70590298132095),(168,0xae03801b8080032014),(169,0xcf065830c1580ab),(177,0xeb06f036c14409f),(187,0xd70610288132097),(223,0xff077839c18e09e),(228,0x6a02e01680a004d826412c088),(229,0x1e20ec07583881b60cf),(230,0x1b00aa03500e0048020006),(231,0xe00508278138098),(232,0xe0060028413c09c),(233,0xe0060028413c098),(234,0xe00600284138098),(237,0x12a03500b8056025),(241,0x2e016e0b4056029814a096),(242,0x1fc0f907303801b60d4),(245,0x7603a41b60c5),(246,15168004259),(247,0x3b81d80eb06502e815c0ac),(248,0x1d60db06082e016a0a4),(255,0x3b01c00d405a029),(259,0x24803401600a004a022),(260,0x7883ac1980bb),(263,94569275629730),(264,98967590576290),(266,17047691390),(268,0xeb06d83181880c3),(270,0x75836c1860bb),(273,0x38819c09c04c02100b003c01c009004000c004),(274,0x4900ce03701a00b004e025),(276,0x24c03601700a004e022),(277,0x24c06601700a004e022),(278,0xff077037816e0af),(288,0xb605702a014e0a2),(289,0xe605702a014e0a2),(290,0xfe06a03200fc045),(291,0xe605b02b814e0a2),(294,0xe607183381900c7),(296,0x33813809804201c00a403c01c009004000c004),(299,0x7603ac1b60c3),(305,0x1da0eb06102d4144092),(312,62129655504975),(318,0x3501820bb05a8290138092),(320,0x3b81d60be05782b41520a6),(325,0xeb06702ac14609e),(328,0x7303781b60d806b832016c098),(332,14497259628),(334,30789882748973),(335,62129789599789),(348,0x7683501780b805a82b4138098),(352,0xeb06d8334174095),(356,61026653888559),(358,0x7403981700b60548290144088),(369,0x13001880b8058028),(372,0x3c41d00b805b82bc152088),(374,0x7503200fe048),(376,0xf005882b81580a8),(377,0xe806002fc1740b805b02a413c088),(378,0xfe07501c40de067),(395,1540132),(401,0x6f036c19e0c3),(405,0x1820be05b82a414c096),(409,0xed07502b81560a2),(410,7449796687),(418,0x1f00b403c00e406e029),(423,0xf007502d00da034),(430,0x61029c14a092),(434,60480052453443),(435,0x3501780b705a8290138092),(438,0xfe07803bc1cc09f),(440,0xe807383881be0cf),(441,0x1bc0d706702b813c092),(443,0x3fc1d00e706482bc144092),(452,13624737989),(455,0xfe06782fc1740b6),(456,0x750398176093),(457,0xf006b01c00bc046),(460,0x1820b505682a414c088),(468,0x1ae0be05c02dc164099),(469,0x3b01c00d403a019),(472,0x1da0c105f02ec1640ad),(473,0x66030417a0bb),(475,0x6602f41760b5),(476,0xcc05d82e016a0a4),(480,0x66030417a0b5),(481,0xc105a82a013a099),(485,51682885541955),(486,0x1bc0db06a831017409e),(492,0x30a067030815c06e02e00f0064020006),(493,0x6c03541960c8),(497,0x3881bc0ce03f01d0078020006),(515,0xe605f82d814e0a2),(516,0x7803b41d409d),(522,0x3f81e00ea073038019007e),(528,0xc4813006a0250118070020004),(529,0x1820be05d82d41640aa),(530,53332421566486),(534,0x14a02d0138096045),(535,0x14a03501840b40570260118088043),(537,0xbe05d82bc15a09a),(538,0x3a01c60d806a032418c088),(541,0x71037018409e030),(545,0xff075836c1760af),(551,0x288054026012008a042),(556,0x66032018a0c2),(557,0xe707183781ae092),(558,0xff07c03c01d20e7071032018c0af),(559,0x6a03301900c5),(561,51682885574723),(563,0x67030813c092008),(568,0x28c056027012008e042),(569,0x28c066027012008e042),(570,0xa301980ac0500270124052019),(580,0xd6067032018e0c2),(581,0xe6067032018e0c2),(582,0xe606b03381900c7),(583,0xe606b033818e0c2),(585,7584178244),(586,0x7901b8098032016),(587,0x3a817c0bb05902b814409a),(588,46734143701000),(597,0x77039c1c40ce063030813c092),(600,0x1d80d5062830c17609c),(602,0x1d00e7071033817e09e),(610,0x6702b814e09e),(611,0xc401c40de0670170078020006),(626,0xdf06c832018e0c2),(628,0x6102d815c06e019),(631,0x1aa0c905a82a4140099),(632,0xd40518270130095),(633,0x3a01c40cd0648318186088),(642,0x1ce0c105f02dc1640a9),(644,0x1e00ea070032018006e),(645,0xee075839c14c047),(647,0x7803801a20cb),(648,0x1ce0e206d833c1880c3),(655,0xe8073838819e0a6),(657,30789882634260),(660,0xdf05e02ec16409f),(662,0x6102f015409a049),(665,0x15408a0350128054020006),(670,0x1d60db06b83241880c3),(672,0xf0070034419c0cc),(673,0xf0070034419c0c8),(674,0x6702f015c09c04201b809c020004),(680,0xda05c02a80e006a014),(697,0x1d60bc05a82c8152099),(705,0x7103081780b80570160070030004),(707,0x1d40e006b01fc0d4016),(709,0xe807383881bc0db06702ec144092),(717,0xe605f82a014e0a2),(733,59929088270356),(746,62129655570479),(747,0xe706082ec16e0a9),(748,69824827482185),(751,0xd405a028c138095),(765,0xfe070037c1b40d6),(767,15168086179),(780,0x6d02a80e006a014),(781,0xe006702b813c060),(788,0x3c01d40e6070032016c036),(804,0x7f83a01ce0db06702ec14609e),(806,0x3fc1de0e706b82dc14e09f),(814,0xc805a02a0090025),(821,0x1c00d6037019c0c0049),(822,0xff07783a81d20e706f036c1980ba05c02dc138099),(842,7181344845),(843,7181082669),(846,0x1d60db06602f81760b5),(848,69825901289551),(849,0x1e20ee07582ec14609c),(852,0xe2067030815c0aa049),(853,5),(865,0xf007503980fe06f),(866,58830784749615),(867,0xec06803281880bb),(868,0x1fe0eb06d833c1760a2),(883,0xfe07803bc1d40e6),(884,0x6602b0136095),(889,0x4240c205d02a80b0020004),(890,0xbe05c02dc1520a3),(891,0xfe07002d015003b),(896,0x1bc0d706302e813809b),(898,15906726044),(899,0x76832c15609c),(900,0x17c0bc05d82c815e0ad),(901,0xe7071031815e0ab),(902,0x1bc0d706300f8070037),(906,0x3fc1ce0d6067032014609e),(907,0x1780bb05902b414609a),(908,0x7e035016809803a0160070020004),(909,0x1d60e7071032815e0aa),(916,0x7e035016809c03a0170078020006),(934,0x1d00e7071032c18609e),(935,0x74039c1c40d6067032018409e),(942,0xe006e029012806402c014),(943,7248388169),(944,0x312042011004800c004),(945,0x710360184092030),(946,0x31a042011004800c004),(947,0x322042011004800c004),(948,0x3581a80b604c0150070026),(949,0x32204c0160070020004),(950,0x33204e0170078020006),(951,0x27012005c02800f0040012006),(953,3252489),(954,3318025),(955,0x1d40e606b032017405e),(956,0x5d82d4148094),(957,0x73032c1900c7),(958,0x31804c0160070020004),(959,0xc105a82c8148094),(960,0x32a04c0160070020004),(961,0x19403f01a80b403a),(962,0x30a04e0170078020006),(963,0x4e02600b805801e00e004000c004),(964,0xeb05f02ec1640ad),(965,0x19803f01a80b403a),(966,0x18503f01a80b403a),(967,0xc105d82e016a0a4),(968,0xbc05c02d404a015),(969,3219733),(970,0x22a04c0160070020004),(971,0x6a8324132094),(972,2859285),(973,0x3a01700b405802b0152088),(974,0x7f038818409e03e),(979,3219749),(980,0x4c01a00b00500250110070020004),(982,3350821),(983,3186983),(985,0x7681c40dc030),(987,3186987),(990,0x1dc0e7071035c19e0a6),(992,0xe206c03080c005c02c00f007000c004),(996,3252549),(997,0x610288124005),(998,0x28a04e0170078020006),(999,0x7103701b00c2049),(1000,15705047099),(1001,47833453879321),(1003,3187015),(1005,3252551),(1006,15705047226),(1007,3187019),(1009,761933),(1010,3219805),(1012,0xeb06182e816c0b4),(1014,0x610288124011),(1015,0x6b02e80d6056),(1016,0x3801b40d404c0160070020004),(1017,0x6100e206d0260070020004),(1019,0x3b81d60e206f036c19e0bb),(1020,0xda061028812405a),(1021,0xc205d028812403a),(1022,0x3ac1b60cc06082f81760b2),(1023,15839363253),(1024,0xce0570278130018),(1025,0xc205a0288124034),(1026,0x1d60e8073838815e0a9),(1027,0xea061028812406a),(1028,13691789501),(1029,0x7803001620ab),(1030,15839223989),(1031,0x7502fc1780bb05b82b014409a),(1032,0x6082ec16e09a),(1033,0x26010805202500e0048020006),(1034,94569275646117),(1036,0xe6071835819c0c7),(1038,0x7503580fe056),(1040,0xc105f02ec1640aa),(1042,0xec06a8310070035),(1044,0x2a811406a02500e0048020006),(1045,0x1fe0de05e02ec1640af),(1046,0xfe071030815c0aa04d),(1047,0x7f03881ac0c2049),(1049,0x1fe0ea06d8354134094),(1050,15033917536),(1051,0xc205d028812407f),(1053,0xe106b831816e099),(1055,0x1d40d406402d015006a),(1056,0x1bc0db06a831017e0ba),(1057,0x1dc0eb071036c19e0ad),(1059,1540261),(1061,0x1d20de06d835417409e),(1062,11476992165),(1063,0xe00610288124060),(1064,0x1e00ea07303581900c0),(1066,17047568576),(1068,0xd406702b813c054),(1070,0xd606702b813c056),(1072,15033426016),(1074,0xc806102cc090036),(1076,12080996517),(1078,0x3a81780bb05a82b014409a),(1080,0x1dc0e70710308144092),(1082,0xe9071836c1900c5),(1084,0x3e01a80ba05a026007803a),(1086,0xbb05c02dc15e0a9),(1088,0xd705f02e016e093),(1090,0x7703ac18e0c305d02cc15c0a2),(1092,0x1d60de06d82b813c093),(1094,15168102581),(1096,0x1fe0e706f835c16e0af),(1098,0xe807383880de027),(1100,0xb605982b81500a7),(1102,0xc305a0270130095),(1104,0x5501e00dc06a019),(1106,0xb40518270130095),(1108,0xd705b82d414c099),(1110,0xff05d82e016e0a6),(1112,0x1fe0c105b82d41640a6),(1114,0xde06c035c16e09f),(1116,0xda06702b813c05a),(1118,0x6702fc14e09e),(1120,0x1dc0e7071033815c09e),(1122,0x3b81d00e7071032415c09e),(1124,0x67030015c09e),(1126,0xe606702b813c066),(1128,15839273141),(1131,0xb604c01e4072035),(1135,0xbc05d82c815e09a),(1138,0x30417c0bc05c02b41520a0),(1144,0xb605a02a00f2039),(1147,0x1dc0ed075832018a0aa),(1169,0xff06f836c1860ae),(1200,0x7f83c01d40e606f033817c0ae),(1233,0x1740b404c01e4074039),(1245,0x7f038817806e02f),(1246,0xc005a01e4072037),(1247,0xc005b02d00f2039),(1248,0x3001780b605902900f2039),(1249,0xd5064831016a099),(1250,0x1d00e706302dc1660a9),(1251,0xd806b831816e099),(1252,0x36016e0a9050026412c088),(1253,0x1980c105a82c8152094),(1254,0x31004e0170078020006),(1255,0xaa04e02280b804401e009004000c004),(1256,0x67027010806e02700f0048020004),(1257,17114595424),(1258,0x1d60e706d833c1760a3),(1259,0x3881b60cf0648310144092),(1260,0xe706f035c1aa0c9),(1261,0xc105f02ec16a09a),(1262,0xff06d833c144092),(1263,0x7f83ac1b60cf),(1264,0xbc05d82a814609a),(1265,0x7f837c1b60d605c02dc152098),(1266,0x1e00ea06401fc0de048),(1267,0xff077035c17609f),(1268,1351788),(1269,0x1dc0ec07583881b60b5),(1270,0x1840a204901fc0e206f),(1271,0xff075839c18c0a6),(1272,0xbe05e02ec134093),(1273,0x1d80eb06d830c15a0a5),(1274,0x30a042011004800c004),(1275,62129588461606),(1276,0x2600c405c02c0140070020004),(1277,0x31204c0160070020004),(1278,0x7803a817809d),(1279,0xed075836c15609a),(1280,50583239565331),(1281,15772475570),(1282,0x3b817c0bd05802bc15a0a6),(1283,15033172059),(1284,0xd605b017808c036),(1285,0x6702b8138084037013805c020004),(1286,0xec07583881b60cf),(1287,6174711881),(1288,0x5701f00e006e019),(1289,0x1820bc05d82c813e09a),(1290,0x6f036c176093),(1291,0x1b60bc05d82c813e09a),(1292,15503605923),(1293,0x1820be05e02e0160021),(1294,0x7f03c01d40e8073838819c0c6),(1295,0x73838c12406a),(1296,0x3241700a9050026412c094),(1297,0x3601920b80548280132094),(1298,0x1e00ea06a0320168034),(1299,0x1820bc05a82a4146094),(1300,15033155601),(1301,0x5f02ec16a09a),(1302,0xee07583281760a3),(1303,0xc105b82c813e099),(1304,5704851492),(1305,0x5b026c130097),(1306,0xd706a832418c096),(1307,56630956449871),(1308,0x1ce0e206b83241520a6),(1309,6912925775),(1310,0xe706b8354192096),(1311,0x5b01e406a005),(1312,12080054277),(1313,3252519),(1314,60480052387913),(1315,0xff06d835c18c096),(1316,0xb705a82a414c096),(1317,0x39c1b60d705b829c13c096),(1318,0x5d02b81560a5),(1319,0xdb06b831813e096),(1320,0xff06082dc16a096),(1321,696325),(1322,0x1e00ea07003200c0055),(1323,0xc105d82dc132096),(1324,0x7803a01c00d8067032418c088),(1325,0x3a81840be05d828813e09a),(1326,0x5e02e016a0a3),(1327,0x3f81ac0b605a02600fc03e),(1328,0x6c035419a0c9),(1329,0xe106d835c1aa096),(1330,0x5d02b01560a7),(1331,0x70835c1aa094),(1332,0x1dc0e807383881ae0c9),(1333,0xff05e02ec16e09a),(1334,0x1dc0e8073838816e0a9),(1335,69826572509222),(1336,0xc105b82bc152096),(1337,69826572509254),(1338,15772123292),(1339,0xde06b835419e0c9),(1340,0xdb05f02ec154093),(1341,0x6f81840a0020),(1342,12886425707),(1343,0x710308124088008),(1344,0xe6067032018e0c5),(1345,0x3781b60cf06503081760a2),(1346,0x36019e0cd0648318188088),(1347,0x710308178092020),(1348,0x30417c0bc05c02bc1520a0),(1349,60480052453449),(1350,0x2700fc0740360170078020006),(1351,1736709),(1352,0x3601920b80548280132096),(1353,0xee074039c1c4027),(1354,91813382127671),(1355,0x6102e016c0ae020),(1356,0x3a01700af0548290146088),(1357,0x3a01700b505782a4146088),(1358,0x3a01820b805682a4148088),(1359,0xd706a831816e099),(1360,0xec07583281760a3),(1361,0xc105c02d4164094),(1362,0x3841b00c1054826412c088),(1363,0x3a01ce0b805b82c0152088),(1364,0x3a01ce0c105b82c0152088),(1365,14228742341),(1366,56631157776457),(1367,0xee073831815e0a3),(1368,7248453705),(1369,50583239565337),(1370,0xf1073838815e0a9),(1371,0x1d60e206f833c1740a2),(1372,0xe8073831816e0a3),(1373,0x1e00d406402d0150070),(1374,0x30804c0160070020004),(1375,0xee073831816e0a3),(1376,0x1dc0e7071032418c0a9),(1377,0x1ce0be05d82e016e0a9),(1378,62129588314185),(1379,0x73019809c04c01700b003c01c),(1380,0x13805c02100f0070030006),(1381,0x6702b811c05c02200f0048020004),(1382,0xda05c02a80e006a019),(1383,46733808017433),(1384,0xc80280118022008),(1385,0x7583781b60cf),(1386,0x77833814e09e),(1387,7248453709),(1388,0xaa03800c8058026008),(1389,0x5501c00d403a014),(1390,0x3a01920c105802a4148099),(1391,0x74039c1c40bf05c02dc1640a6),(1392,51682885427231),(1393,0x1b00bf05c027c132088),(1394,0x1fe0db06c035c19e0c9),(1395,0x1fc0e605b02a00fc046),(1396,0x6102d815c0aa050),(1397,1540205),(1398,0xf806000e406a029),(1399,51682885427225),(1400,0x1e00ea07003201800b405401c40dc06c),(1401,0x3a01b00d40648318184088),(1402,1540164),(1403,0x30817c0a204901e4072035),(1404,0x1d00e30680324186088),(1405,15772115107),(1406,60480052191267),(1407,0x6102f017003a015),(1408,0x3601ae0b70548280132088),(1409,0xe807303601ac0d40670324184088),(1410,0xe006c03241800b8054828413c096),(1411,0x1fc0d404c01f80b8035),(1412,0x7103081780b8049),(1413,60480052191273),(1414,0x5501c00d4048019),(1415,0xee074039c18c0c3),(1416,1941572),(1417,0x3a01700b705802bc152088),(1418,0x1b00d706a02e01680a004e026412e088),(1419,0x6702b813c097),(1420,0x1b00d00648318110045),(1421,7248191529),(1422,0xfe070037c1ac0af),(1423,0xf806a83001780b605a82c81500a4),(1424,0x5f80e006e026),(1425,62129588461638),(1426,0x3e01e00e906b832418e0a8),(1427,0x6d8328176093),(1428,0x5d0270136097),(1429,0x1800bf05d02d815c097),(1430,0xbe05e02ec16a09a),(1431,0xd5064831016809b),(1432,0xba05400e806a025),(1433,83019436843078),(1434,0xc805a01b00aa034),(1435,7584178212),(1436,0x3a01ce0b805a82a4146088),(1437,1613932),(1438,0x6c03581700b60500278132088),(1439,0xff07703781760b7),(1440,56630687899670),(1441,0x31804e0170078020006),(1442,0x1fe0eb06d830015c09e),(1443,0xe2067030815c092044),(1444,0x7602ec15609b),(1445,17114677434),(1446,0xbe05e02ec12e093),(1447,0x6a02d0136095),(1448,0x710308154092046),(1449,0x30417c0bc05802a4140099),(1450,0x76832018a0c2),(1451,0x39c1bc0d706182d813c098),(1452,0x6a832416a099),(1453,0xdb06502e816609c),(1454,0x1dc0e7071031816e0a9),(1455,0x3ac1c60df06d832c17c0bb),(1456,0xc005b00f8070016),(1457,0x7c03801b20d606a0324152089),(1458,0x3a81ac09803500f8070037),(1459,0x16c0b403c80e4068019),(1460,15168135351),(1461,69825095983126),(1462,0xee075839c18c0a6),(1463,0x1fe0ce05d82b813c036),(1464,0x2e016e0b00548290146088),(1465,0x7503381960c5),(1466,0x7302e80d6066),(1467,0xde06b831817e09f),(1468,0x1fe0f806f836c15c078),(1469,0x6f036c17e09f),(1470,0x1d00c906202200a2047),(1471,0x7502e8168034),(1472,0xe705f02dc146096),(1473,0x7f02d00b6034),(1474,0xcd06002f41740b4),(1475,14698406047),(1476,51682885640271),(1477,53332153065504),(1478,0xef06382fc1760b7),(1479,0x6702f015c092016),(1480,0x3f81e00ea073035819007e),(1481,0x1ce0be05c02dc1640a9),(1482,2679089),(1483,0x1d60be05d82c815e09a),(1484,0xec075839c1b60cf),(1485,17114792056),(1486,0x3601aa0d0066832418c088),(1487,69825498636310),(1489,0x700284136098),(1490,15772180658),(1491,0xd506200f0070035),(1492,0xf107583a41c40ca),(1493,0x5f02ec16a0aa),(1494,0xff077036c1ae0be),(1495,0x1bc0d806b832416a0b3),(1496,0x7f03a8168034),(1497,0xeb05f02f01760a3),(1498,0x1d60be05e02ec1640af),(1499,30790016966703),(1500,0x39c1bc0d705b829c13c096),(1501,0xfe07803b01d60e6071036c1880c3),(1502,15772065955),(1503,9999917124),(1504,0xeb06d832c17a0bb),(1505,0x1fc0e006f836819c0af),(1506,0x1b20bc05a82c8148099),(1507,0x7503781b60ce0658308174097),(1508,0xe606f835818e0c2),(1509,0xf0070037c1a20c8),(1510,0x6b033817c0b705902a413c09b),(1511,0x3b81d60ca05d02cc15c0a2),(1512,0xff073837817c0af),(1513,0xbd05a026012a092),(1515,0xbf05602ac14409b),(1516,0xb605402600f2039),(1517,0x3b81d80eb06502fc1740ac),(1518,0x1aa0c105c02d416409d),(1519,0x3b01d60e206502e81580a2),(1520,0x1d00df06c033c192088),(1521,0x1fe0d7063030c15c096),(1522,0x1d80eb06502fc1740af),(1523,0xfe07003681ac05f),(1524,0xda06b01fc0c205f),(1525,14631256191),(1526,0xc005a02a00f2039),(1527,0x1b40d605a01840be034),(1528,6174711885),(1529,6510256205),(1530,0x6a8324188099),(1531,0x2600b004201e00e0060020004),(1532,0xde06b8308144092),(1533,0x7f03680fc03b),(1534,17047437371),(1535,6510329873),(1536,0x3581820bf05b826012e092),(1537,0xe305f02e016e096),(1538,0x3f81e00e006b02d8130070),(1539,0x1e00ea06401a80c2051),(1540,2679109),(1541,0x6102f016c09a049),(1542,0xe106a8330184094),(1543,0x1700aa04501a8094020006),(1544,0xde06c035c16e099),(1545,0xde06b835416e099),(1546,0xef05b02a014e0a2),(1547,0x1cc0de06d83601ae0c8),(1548,53332421550153),(1549,0x7901d80d405a029),(1550,0x6240c205d02a80b0020004),(1551,0x75037c1960c5),(1552,0x2e81680a804c0160070020004),(1553,59378191736873),(1554,62129789739085),(1555,0xc305b0278130097),(1556,0x5501d80e006a01d),(1557,0x1c00d606401b80ce060),(1559,0xf007303000fe06f),(1560,0x19c0c205702a813809803501700b004401c009004000c004),(1561,0x1840aa04e01700b003c01c00a004000c004),(1562,0x7901e00dc06a024),(1563,30789077336081),(1564,0x39c1ae0d506482d8130092),(1565,0xe706b8324132096),(1566,0xce05b02b813c036),(1567,0x84019c0900380148090046018),(1568,0x7783781b60cf),(1569,0xce05702a013c028),(1570,0x6a026c130095),(1571,0x7f0398174066),(1572,0x7f02d0076034),(1573,0x74830417c0bc05c02a414e0a0),(1574,0x4800c20570278078038018),(1575,0x1900108078038018),(1576,0xde06d830c15809c),(1577,0xf806702b813c078),(1578,0x3781ae0c906302d813c092),(1579,0x3f01c007c032008),(1580,0xee075838815409c),(1581,0xce05a02b813c034),(1582,0x7903380f806e029),(1583,0x1aa0c906202d0138092),(1584,0xc80638140022008),(1585,12214730806),(1586,0x6401c40c2007),(1587,98966449619093),(1588,0x3801a80a404c008),(1589,30789882683399),(1590,0x1dc0e7071031816e0af),(1591,0xf006a03200e006c),(1592,53332622811168),(1594,14698496159),(1596,0x6b83541920c4),(1597,0x7501a809c04c01700b003c01c),(1598,15772082339),(1599,0x71030817809201d),(1600,15168102547),(1601,50583239565341),(1602,53332018634781),(1603,0xea066032c18e0c2),(1604,0x74833018e0c5),(1605,0x7503000e206d),(1606,0x3fc1dc0de06783001740b6),(1607,0x7003601800b804f026412c088),(1608,0x6102f014009c02e00f0070030006),(1609,0x71030814405c02c00f007000c004),(1611,0x1d80eb07103281740a5),(1612,0x1b00b804c8258110015),(1613,0x6b8354132094),(1614,0x3f81b60ca06102ec14407e),(1615,712711),(1616,0xc206082d4144092),(1617,30789882683409),(1618,7584202769),(1619,62129588052009),(1620,0x6b032c1900c7),(1621,0x1e20eb074039c1c40a6),(1622,0x1dc0e8073831815e0a9),(1623,0x1ae0be05b82c8152099),(1624,0x3c01c00d4032013),(1625,30790016950294),(1626,0x5e82d014a0a2),(1627,0x1dc0e8073833815c09e),(1628,0xff073835c19e0be),(1629,0xc105d82d4148099),(1630,0x1d80eb06d83401880b5),(1631,1974289),(1632,0x3b41d40bc05d82d414409a),(1633,0x1c00d405a02600c0044),(1634,0x3a81b60cc05d82d41580a2),(1635,0x1da0bc05d82c815a09a),(1636,0x7403981b00d60680338192088),(1637,14497259541),(1638,0x6d832817609d),(1639,0x6102d815406a019),(1640,0x7f03a80fc05b),(1641,0xf1073833c1920a6),(1642,0x1aa0c105e02d4164099),(1643,7248191533),(1644,3758530605),(1645,0x1fe0bc05d82c815e0aa),(1646,0x1800bf05d02d815c09b),(1647,0x6d0284136092),(1648,0x75839c19e0ca05d02cc15c0a2),(1649,0x6d835c13e093),(1650,0x3b81ce0c105f02bc1540a9),(1651,0x5502280b004401c009004000c004),(1652,0xaa04501a80b0044015009004000c004),(1653,0x1e00ea07301fc0bc03e),(1654,0x7901f00dc06a016),(1655,0xbd05d0278136092),(1657,0x6a8324132093),(1658,0x3001740b404c0160070020004),(1659,0x1ae0c105d82e016e099),(1660,0x3081820bf05b828812407f),(1661,0xd706082ec16e099),(1662,0xdf05e02ec15409f),(1663,0xf006002fc1620ac),(1664,0x6102e014003a019),(1665,0x1d60de06d830c17609f),(1666,0xff075836c19e0be),(1667,0xf007683a81960ac),(1668,0xff075836c176093),(1669,0xd40618270130095),(1670,0x1aa0c905d026c132034),(1671,0x3981700b705902a0144096),(1672,0x1820bb05c02dc1640a6),(1673,0xde06d82ec15e0ab),(1674,13691756731),(1675,1941540),(1676,5704917069),(1677,0x7803a81960c005d02d015809b),(1678,0xed03881b80c2049),(1679,0x7c03801b20d606a832012a093),(1680,0x1c60c105f02dc152096),(1681,0x1cc0d605b02600cc05e),(1684,0xc005b02600f2039),(1685,0xeb06f036c1760ac),(1686,0x1ce0b805b82c8152096),(1687,0x1980c105a82c8158099),(1688,0x3f81840bc05a829012807e),(1690,0x1dc0e706b83241520a6),(1691,0x73838c12e092),(1692,0xbe05b82d415e0a9),(1693,0x3b81ce0de06b833815c09e),(1694,0xe705b82d4152096),(1695,0x1ce0d706382b814409e),(1696,0xe705f02dc16a0a9),(1697,0x1d80eb06d830c1740ac),(1698,0xef075839c13c097),(1699,0xce06082fc16e0b5),(1700,0x1fe0d706302dc15c093),(1701,0xfe06702b813c07e),(1702,2039994),(1703,0x1ce0c105b82c8152096),(1704,0x1dc0e7071035c1860a6),(1705,0x1ce0c906182dc1660a9),(1706,0xe706b831c144092),(1707,0x17c0b805b829813e099),(1709,0x70837c1aa0c4),(1710,0x6a8310132097),(1711,0x17c0b805b82bc152096),(1712,0xff067030c17e0b7),(1713,0x17c0b705902bc152096),(1714,0x1820bb05b8298132096),(1715,0x1d60db06602f81760b2),(1716,0x6102dc16609f),(1717,0x1fe0ce06002fc16e0ae),(1718,0x1f00c206002f816e0b405902a014c0a2),(1719,0xff06f835c15c0a7),(1720,0x7f83b81ce0db06b831814c092),(1721,0x1fe0e706b83541920ae),(1722,0x3a01a80d0065832418c088),(1723,0x7c03c01dc0e706403181500a6),(1724,0xc400a0030009),(1725,0x1780b805a82b4152094),(1726,0xd506082ec16a099),(1727,0xff075839c1bc0be),(1729,0x62009c03f01d80dc020006),(1730,0xbe05d82a8134093),(1731,0x6b02d8136097),(1732,0x6702b813808403e01c00dc020004),(1733,0x3381640ae04f01e4072035),(1734,0x1c00d606401fc0be048),(1735,0x7602fc17609b),(1736,0xf007502d0088034),(1737,0x7502d80fe036),(1738,15839363259),(1739,0xf007503580ac044),(1740,0x6a02f016a0b20548290138092),(1741,0xf806002d0150039),(1742,0x1fc0f807803b01c00bb),(1743,0x7f03e01d4078),(1744,0x5d0278136095),(1745,0xf005a02a00e006c),(1746,60480052191279),(1748,0x71036019c0c205502700b003c01c00a004000c004),(1749,0x1fc0f007003580e005f),(1750,0x1cc0e006b01fc0cc05f),(1751,0x1d80db06803341880c3),(1752,0x1c00d406401c40a8051),(1753,15705047167),(1754,1523832),(1755,0xeb05f02ec14609a),(1756,0xea05401a806a025),(1757,0xff06702fc16e0a3),(1758,15839273151),(1759,0xf007683801a20ce),(1760,0x6082dc16a094),(1761,0xf806002d8072035),(1762,0x1820bc05b82d41640a4),(1763,0xcc06082dc16a0a4),(1764,15839363265),(1765,0xe106d835c1aa0c6),(1766,0x6c03501700b404c8258124088),(1767,0xeb06102d413e092),(1768,0x7f836c1ae0ca),(1770,17047568570),(1771,0x2f016c0a805202740f2039),(1772,0x750380174060),(1773,0x7803a80fe070),(1774,0xff06702fc1760a3),(1775,0x7502e80fe03a),(1776,0xfe07803a80fc044),(1777,0x1d40df06d83601aa0ba),(1778,0x3501980b705a8290138092),(1779,15704998015),(1781,0x3c019c0c2057028813c070),(1782,0x1d40e906d83601aa0ba),(1783,0xf806002d8168039),(1784,7583735853),(1786,0x6240e206102a80d4020004),(1787,0x1d40d604c01a80bc037),(1788,0xd6067032018e0c5),(1789,0xe906b033818e0c5),(1790,0x1fc0b605a01f80f2039),(1791,0xba05a02a0074025),(1792,0x1ce0d806b828812c092),(1793,0xde06d832817609f),(1794,0x1ac0ba05b02600bc03a),(1795,0x6b02e80fe056),(1796,0x1e00e605d01fc0de03a),(1797,0x7f03e0174078),(1799,0x1860ba05b02d0166092),(1800,0x1fc09803f01780ae037),(1801,0x1b00b805501a8070020006),(1802,0x1f00c806002d81680b00548298148098),(1803,0xb705a8290132094),(1804,0x3ac1bc0db067030c1760ae),(1805,0xce06402b813c048),(1806,0x1f80d405a02b8138074037017005c020006),(1807,0x1fc0e005d02d015007e),(1808,0xeb071030816a09f),(1810,0x1b60bc0500274128093),(1811,0x3781b00d706302d8136098),(1812,0xdb05d82b813c093),(1813,0xdb065830c15c09e),(1814,0x17c0b705782a4132096),(1815,0xf007503500b8044),(1816,0xe206b033815c09c04201b805c020004),(1817,0x17c0bc05d82c81620af),(1818,0x6f036c1900c5),(1819,0x7c02e80fe078),(1820,0x1fc0b604c01f80bc057),(1821,0x1fc0ee07102e815409c),(1822,0x6f82e8136095),(1823,0x2a811407803801a8054020006),(1824,0xa201c40dc067030815c0a8045),(1825,0x61028812e095),(1826,0xff067030017e0bb),(1827,0x6d8328174095),(1828,0x3ac1b00d7063030816e0b2),(1829,0x6102f017003a019),(1830,0x1dc0ec075833814609e),(1831,0x1b00d70630308144095),(1832,0x6102f015403a019),(1833,12886425727),(1834,17047224506),(1836,0x7783a81960c5),(1837,15503630499),(1838,15772123309),(1839,0x1780b805a82c815a0a9),(1840,0x3e01c00d606a83201880b5),(1841,0x1fe0e7071031815e0a9),(1842,0xd606002d813005e),(1843,0x1fc0d605b02600fc05e),(1844,0xe8073838819e0cb),(1845,0x1d00e7071033818c09e),(1846,0xe206e030817c0ba030),(1849,0x7f03a816c036),(1850,0x7802e80fe070),(1851,0xbc05b82d41520a4),(1852,0x1c00d605d01fc0be03a),(1853,0xec07583881940af),(1854,0xfe07803a8174044),(1856,0x3081820be05b82a4144092),(1857,0x6c035413a099),(1858,0xde06b831813e09b),(1859,0x610288136097),(1862,0x7002e80fe060),(1866,0x7f03c01d40e70710308144092),(1868,0x3e01d40b605a02a00d403c),(1870,0x2100500248110050018),(1871,0xe7071037c19e0a6),(1872,15839223981),(1873,0xb404c01e4072029),(1875,0x6f036c13a093),(1876,0x6a831016a09d),(1877,0x1a80b605a01e40a8039),(1878,0x1900b605a01e4090039),(1881,0xc205b8288132097),(1882,0x3c01d40e006401b80d806a),(1883,0x6a02e80fe054),(1884,0x6a831016a093),(1885,0x330054026012008a042),(1890,843783),(1891,0x1d40cc0658308144092),(1894,0x5d02a00fe028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2158082 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c425d0c621010d 0x18842444bd58c42 0x31ce3718c8c985b 0x1d3a5bdcb7b0e7d) (w 0x38623a7c5f30bea 0xc1c36488711246 0x1b6430f8afb0886 0x2f1c2d246c99406)) (q (w 0x267c584896a90e3 0x23d46538908978f 0x8d43468da312b2 0x18843a686510d8e) (w 0x2f2c39c8cb7010a 0x19242f2855d01a6 0x167473085f30bea 0x1d1c2aa87410bca))) (q (q (w 0x70c5a94c778e86 0x39a431189dc96a7 0x1d1c0b288c913bb 0x46c2d385a5142a) (w 0x18840224c7798ee 0x169450a89dc808b 0x21439c8cb693bb 0x37e47358621164e)) (q (w 0x17cc2fa8c1f0c92 0x31de63b8e3518ee 0x256c4aa87631299 0x1a3416e8c8d85be) (w 0x1d1c38886c70736 0x188473184370b56 0x19bc11a86e51796 0x1d042f283fd18ee)))) (q (q (q (w 0x20cc68f85548d8f 0x1794363808502ce 0x1d042fa85f30e2a 0x8145db89f88d8f) (w 0x1f8c37f8c7f0692 0x2c243478e6118b6 0x1fb43e58531166e 0x186c70d8019100e)) (q (w 0x2de44918b6f001a 0x17cc38a85bf0d8e 0x19bc12485e50bea 0x248a363cc770e82) (w 0x7ac43a8b551cc6 0x1d0433786c71bf6 0x169a363c5f318ee 0x1444008883382ca))) (q (q (w 0x1446363811b0c42 0x363a64ac3050059 0x18f4763873f09ee 0x33c664a87110c46) (w 0x31dc2d285a7142a 0x33c2288c5110d8e 0x31de50a81651c56 0x14463638e350a21)) (q (w 0x16ac323839b05b9 0x14421cdc621087a 0x17d446045118e86 0x1b2428846c78be6) (w 0x10c421b80908a23 0x378c22e84e589ca 0x1572364c5110e82 0x21d46f680851a3e))))) (q (q (q (q (w 0x14443a086c90c42 0x17cc2fa87150bca 0x33c634786f88d93 0x13dc3964d1f8d5e) (w 0x2e9c26f83a71a4b 0x15744018e471b16 0x1b1c38788751cc2 0x6440385311a3e)) (q (w 0x248c30d8e1b001a 0x1c5428886c916f2 0x1d042f285f30bea 0x1d3421880908d93) (w 0x17cc288874f1cd6 0x2562048c6c90bea 0x157421f895b0926 0x1c54042874701a6))) (q (q (w 0x17cc04886210bea 0x17942888de30b3a 0x14c468f48038e82 0x32dc0068019100e) (w 0x17d42f9861b1c36 0x24431088030bca 0x1b242f985f50e2a 0x194461686548123)) (q (w 0x512364c6e5046a 0x39841bc859d0302 0x8fc2ab81691b0e 0x194472385ab0862) (w 0x54310874d161e 0x1d0c0484557809e 0x137c70787108123 0x1cfc038863d0cda)))) (q (q (q (w 0x50c0c18d1b0116 0x212c420859d015a 0x14442aa855d0e8e 0x16941c48e610b4e) (w 0x1cfa31ec7410122 0x1d1431e466d9082 0x2bc46d1463d8e86 0x21d65f683109007)) (q (w 0x21d44d8868f1369 0x1a341a7872d074e 0x1c4418489c51006 0x1abc00b8621086e) (w 0x22c5bd807109be 0xf3468d80b9015a 0x1d043a187470aba 0x200e2d283890b4e))) (q (q (w 0x14442d283891cc2 0x1d143a0863d0122 0x10c427285548123 0x117473544e58912) (w 0x1b1c288874109ca 0x17d4048861f0db2 0x187c5d4445d8be6 0xb44381868489cb)) (q (w 0x139426d848913de 0x1d3a272c6d90c3e 0x1d2c55a84e50aae 0x17cc2fa86c708ba) (w 0x1b6430f85110e82 0x21046bf445d8122 0x144422e84e59c6a 0x22f44f7445d8122)))))) (q (q (q (q (q (w 0x40c6bf81ab0912 0x11742f285a713be 0x46c63b40918122 0x11762f785a70b4a) (w 0x212a288c5ef0cd9 0x117428886431d0a 0x17bc2d285a70712 0x37745d6445d8122)) (q (w 0x12140df803d10e2 0x372c05881a9090e 0x2c62f78a630b4e 0x46c4f389dd196d) (w 0x59432445118bde 0x285422d85a70b16 0x11742f785110dc6 0xbec40145118122))) (q (q (w 0x116c058845d0e22 0x338c5278485007a 0x16941c483cd0352 0x2442f785a70a22) (w 0x1fdc4f38d3a8163 0x1b6430f85ef0236 0x2c404885ef09ca 0x2c63a388508123)) (q (w 0x2c222ec0910bde 0x37741ce40b18122 0x1396182800f0512 0x16ac46f892309bd) (w 0x14462f9815f0316 0x214222ec74308b9 0x344c5d580e30b02 0xf340c180ad07fa)))) (q (q (q (w 0x169c048855d0aaa 0x11742d28b730112 0x38e3a38743011a 0xe561ca87070e59) (w 0x146c59f83890799 0x16040d48b171466 0x169c0588c170af6 0x24422e85a50ef6)) (q (w 0x1572058c74301c6 0x2eac72c80e398ce 0x57c1ca8b3f07f6 0x2e6a1cac5a50b4e) (w 0x2d242d5445d8e82 0x359c5af86a50d0e 0x2bec491802d0e22 0x1cf42fa84431c52))) (q (q (w 0x2ab44a845578e72 0x16fc2f7894d12ae 0xd6c19d458b8122 0x18f663f8c908bcb) (w 0xf322c5c7470b15 0x1a9c750466d9c6a 0x162c381cd2b0d8f 0x2e9c484474b8162)) (q (w 0xe9c1c48c7d137e 0x5640b187050e5a 0x169c3a385a50cda 0x169a3fbc58b0162) (w 0x6a452340e381c6 0x200e08185a70916 0xf623fbc74b0fed 0xf6607a834d1966))))) (q (q (q (q (w 0x1d2c5de81630cd9 0x1fde2c580b10fee 0x19b63a5858b0cd9 0x2a2a3a5c58b16f5) (w 0x200c4c6874b0d5e 0x22c4b7858b0162 0x1d043fb89ab0cda 0x114c62f40918122)) (q (w 0x2cbc2d540b1802a 0x2122c5c45709ee 0x137c68a8b2709ca 0x17cc04880b10b16) (w 0xa6c112466d8bea 0x89635889f70df6 0x1f543d6892112b6 0x255c316862f089e))) (q (q (w 0x138c214862112b2 0x1cc1a080850e22 0x9fc14482d102ce 0x1d1c5d58a2b00d2) (w 0x19b41858b5905f2 0x12442a3868d0812 0x9fe1fe85ef0122 0x2422144c66104dd)) (q (w 0xb441a08d290622 0x33cc53c80b91c86 0x2c42ae8013060e 0x34541df845718be) (w 0x1d1c406872d074e 0x2c613f83fd0122 0x9fe31086230109 0x1bc288466d8e22)))) (q (q (q (w 0x24464a855d18be 0x17d42f9800d1246 0x2bbc4004511887e 0x1a3c316851116b2) (w 0x21745b78019100e 0x2c4491800d001e 0x17cc2f785bf0122 0x115c62f40b18bea)) (q (w 0x12c25d451180de 0x33bc4fe474b8cd2 0x1f5623d843c8f5b 0x12ac11d84a50ca1) (w 0x13b4273860e8477 0x200621b8bc88fef 0x1f52058c0b11695 0x141c216480384fe))) (q (q (w 0x2c6058845c885b 0x4a2283c1bb1925 0x345457a484181ea 0x57c62f843f0a22) (w 0x2c40488a150b4e 0x3ae427b8ec68a23 0x1884438c80d0b4a 0x248e17c87110c46)) (q (w 0x1ac42ea827b0ce9 0x262c42088e893bb 0x1dd4023892113ba 0x81c3d287ab0f6e) (w 0x2564438862f03ae 0xff41248e2b12ae 0x130c14b839d163e 0x341c15682b70172))))))) (q (q (q (q (q (q (w 0x16940b28d290d1a 0x203463c855d072a 0x12442d387470776 0x270c17c830b0706) (w 0x2c428889230122 0x344c66d40b18e82 0x130e1fe8708872b 0x2c421f8b111019)) (q (w 0x38a058c45d0a22 0xdd4548445d97ea 0x2c60588b4a8a23 0x2302384cba3084d) (w 0x1b64057802d0476 0xb211dca030c3e 0x8cc1404775815e 0x2f4c1e7873d001a))) (q (q (w 0x19fc33d872d0316 0x1d1c63e87750e22 0x1d1c2df874b1cca 0x1ffa33fc8010a1e) (w 0x8ec33f8ea90e0a 0x155c72384db09a6 0x1d042aa855d0b22 0x17cc2f780b10122)) (q (w 0x2d9c46a423b8bea 0x10046b1455791ae 0x8ec22e80908cff 0x22422181688e97) (w 0x1a741f588c88eeb 0xf321f5c0b102ca 0x3ae43ba83eb1b9e 0x169c269874b1d52)))) (q (q (q (w 0x2c44ef81030b4a 0x2c44726423b8476 0x114c21f88c9010a 0xf3437088c8879b) (w 0x8ec2fa85f30e8e 0x12aa1e6c0910162 0x277c5c384b51912 0x2c46bf861f0db2)) (q (w 0xfae048845708a6 0x5a603986c702d1 0x2c40b4818515e9 0x8ec0488457087e) (w 0xc420b4c3cd0b4e 0x1e5c68680b91b86 0x80c47a41858b4e 0x366c34ec909061e))) (q (q (w 0x7a40c2837b04de 0xe9c15882b50e22 0x1c143138c7d0e5a 0x564041811300e6) (w 0x169c3a3816902ca 0xfac22b84530162 0x1d04048823b079a 0x127c256864e82d3)) (q (w 0x187c50180af0ab2 0xb3434e41858122 0x1a3439683a7196a 0xdec4ae89bf0c5a) (w 0x7c34c879483d3 0x6441c642b191d2 0x76c023812b18ae 0x1df43db87850ee6))))) (q (q (q (q (w 0xa8c34c86bb157a 0xc44158895b0323 0x262a0edc2a30d56 0x27ec3b0869906ca) (w 0x76c31c82290f62 0x18c4151890903fa 0x3b143558a290c5a 0x5cc1d38957126e)) (q (w 0xa0433d80730e5a 0x8cc07585ab0686 0x92433f8bcd13c6 0x10fc33884910a8e) (w 0xaf42df80a308ae 0xc0c19487470886 0x17bc6798c810802 0x17d400686e1030a))) (q (q (w 0x8ec05881690be6 0x64447f41db8122 0x18c4484820311a6 0x2fb43558a290c5a) (w 0x80c1d588d28323 0x24dc31881911212 0xe9c4ab8ec50c72 0x1a42d5867b0e5a)) (q (w 0x35b419d821301d6 0x12440ed8bed0702 0x4c229843f0ce2 0x1d1c22182bd0b7e) (w 0x1b840c2809119e6 0x1d042f780b10476 0x17d400684010606 0x25740b48c810be6)))) (q (q (q (w 0xc42034c7410e8e 0x7a448484af1996 0x1a3439681eb074e 0x257421f89bf0c5a) (w 0x1d1c679818500d2 0x4c11d80910e82 0x5a42fa800d0dc2 0x3322034c0b10be6)) (q (w 0x8b40f441858092 0x280c2ac86e1095e 0x212c05a80ad1112 0x1d1c0b18d0919e6) (w 0x10fc05887410b4e 0x5a400980910476 0x2ef4131406980d2 0x115c22980b10ffe))) (q (q (w 0x5a603480910476 0x33cc0e98e250e09 0x2443a387ff000e 0x17d40b4800781b2) (w 0x24411d84570162 0x58c003419180d2 0x1a40c881690026 0x2c4048823b08ae)) (q (w 0x328c44b40078e8a 0x12417440699136 0xc041a0409186c6 0x1cfa058c4010472) (w 0x1d0c003416387fe 0x4ae0958892800f 0x2346bf861f0969 0x112c66141698112)))))) (q (q (q (q (q (w 0x2bbc46e419192ce 0x36c40c8853112c6 0x373450483930dfe 0x118416f826904d6) (w 0x19b421e811d0736 0x341c27e827f16d2 0x16fc039866f0cce 0x1c2cb83fd0bea)) (q (w 0xe6a0c8c68d0bde 0xacc261845f0b46 0x64433380710866 0x1cac00380850812) (w 0x59c4f8419187fa 0x6461fe872b0322 0x15340edc3111219 0x8ee188834e83d3))) (q (q (w 0x159c4b98a0f12c5 0x7a405c80b701d6 0x29544bb4269937e 0x8ec1888b3484d7) (w 0x1e642de41db83b6 0x365a00fc17d003e 0x3ac00f85490ace 0x9a40ed80b9016e)) (q (w 0x28c70a89bf023e 0x159c5628962803f 0x3ac4ac895b129e 0x2574183801f0682) (w 0xe9c3338d770422 0xc1c40582d111be 0x168c24480851b0a 0x1c427184ff1b5e)))) (q (q (q (w 0x16840c881eb1b2a 0x1c2f785f30b7e 0x199a00fc3fd1796 0x17cc2f7801f0e2a) (w 0x197459b401f8bea 0x2aec6cd8769158a 0x474074817d907e 0x1d34109823f0b56)) (q (w 0x165c042827f0ca2 0x7c364804f000e 0x17cc2f785f50e2a 0x1224168865481d3) (w 0x17bc074801514f2 0x214400f83fd0be6 0x10b4316401f8bde 0x1b9442840e98cea))) (q (q (w 0x2d6a00fc5ef003e 0x10dc00a85ab0f5a 0x64638786570912 0x323416e82ad0529) (w 0x19bc11a86e50d1a 0xf3c1728a0483b7 0x2e1426f85ab02ba 0x1c4413f86210e5a)) (q (w 0x8d40c881db046a 0x1c54372801f0cde 0x5762f985ef0bea 0x1d3c11f80150611) (w 0x1c54372870f0322 0x6462f985ef0bea 0x76e0e8818913f9 0xde40ed8b3d02f9))))) (q (q (q (q (w 0x122432a8213047e 0x13c2cb87110c42 0x1b9400f80070322 0x17bc2f986c90bea) (w 0x13c39e815c809f 0x576558896c809f 0x16fc00f804f0eed 0x329c47d401f8bde)) (q (w 0xe82027c99f1226 0x168c26782d11a2a 0x21423d88030cae 0x5f63878307060a) (w 0x3ac2b388730a65 0x7a418780b9016e 0x2cdc22388128323 0x6440ba885b11de))) (q (q (w 0x59c46f83a703d2 0x17bc2df866d0146 0xe9c74c4191800e 0x59c3208d6d11be) (w 0x1c440c88013002a 0x13c30887f70cda 0x28a43308bed129e 0x38bc21f817d0b7e)) (q (w 0x7c37283fd000e 0x76e2b289728323 0x267c4898c0f166d 0x20a459b41e990f6) (w 0x5d4108c873121e 0x2622134c54d0aca 0x7a430882690aca 0xb4432a846103b6)))) (q (q (q (w 0x19241bb80a314f2 0x17d42f98e2f0322 0x28a41fe86e5003e 0x64600385bf0bde) (w 0x8d42b284610ca9 0x13e4c2804f0cc2 0x237c1d388751211 0x15240be866d02ce)) (q (w 0x253c1fe86e5087e 0x5f62498661000e 0x365a0edc5650421 0x195423081db0aca) (w 0xddc0518a7905a2 0x17d42f9817d0c92 0x253c2dc83fd0dca 0x5f600385bf0bde))) (q (q (w 0x25620edc6611959 0x7c0c8804f02fa 0x16fc2f78a290dca 0x2cc2027c95d12b6) (w 0x1fba0becb370e4a 0x8d432a84610aca 0x2dfc4ac817d0cc2 0x251a0bec5bf0dca)) (q (w 0x7a64d781918e4a 0x13c00f85ef02fa 0x9ec35a80e8803f 0x3e43db87df1866) (w 0x20d46428829157a 0x327c2b285670a66 0x1a5434b84930706 0x2cdc0fe868f0046)))))))) (q (q (q (q (q (q (q (w 0x28a44a78951009f 0x37c45f9871881d3 0x25ec41e899f190a 0xe0c514872f01d2) (w 0x3a615e895b1212 0x1ec407d822913ed 0x1c9460e88291286 0x159c6078dd9190a)) (q (w 0x8c4a881fd193e 0x2cdc2498ca70d2e 0x2564514894f0d1e 0xaf407481e916fe) (w 0x3a668c860e8047 0x1c2df85a10045 0x19b200fc5ef003e 0x8e17c8a2b02ce))) (q (q (w 0x1c944a0417d87fa 0x7c0be8a7c8423 0x36fc25c417d92b2 0x57c07281430282) (w 0x1de41c8831f0e5a 0x17cc00383bb1456 0x38c2072c3fd05f2 0x39400f41419476)) (q (w 0x50448f414382fa 0x12f20a0c7251286 0xd6c33485990096 0xbdc200833b0cfe) (w 0x10fc22381430282 0x28a459b849303e6 0x15942308a5310a2 0x7c4a7856701d6)))) (q (q (q (w 0x5f400385ef0b7e 0x11440f980e48283 0x1a3466280190c5e 0x203427284c302ce) (w 0xff417c83bb1456 0x5040c885f50be6 0x7c2b2846110a2 0x7e0be85ef0b7e)) (q (w 0x2b2c34d81fb0c5d 0x11b407e80fb0446 0x254400f895881cb 0xf2c2a7401f8bde) (w 0x1e4c3ed80cb08e6 0x327c2b289cd1686 0x159c07d80fd15de 0x1c0158a7c8197))) (q (q (w 0x7e3a18959003e 0xda417382350511 0x7e3a3801e8283 0x390414d824b013d) (w 0x2cdc24986fb13ee 0x153204fc6b10d1e 0x2fcc07285b915fe 0x5f6003894e8287)) (q (w 0x242407e81ff1925 0x184c49b892111ea 0xbf44aa818d036e 0x1c442558dd7015e) (w 0x1cac26d85a3102a 0x1a14345817300da 0x31b473182d118b2 0x159464f846113de))))) (q (q (q (q (w 0x17cc2df8a530ace 0x1b8422182bd0bea 0x17bc4a8801f0c3e 0x7ee2b289508323) (w 0x25740be819112b5 0x11bc70e41918e86 0x24f448f85650ace 0x7ea0ffc8631286)) (q (w 0x10820fdc5bf0bde 0xe2c56481dd18e2 0x26fc4848d89190a 0x9a64e689211046) (w 0x2fcc382817301c9 0x2b2c505826913d6 0x3ec07e846f08da 0x24844ab856715de))) (q (q (w 0x25544a8882312b6 0x16840ff81fb006a 0x1b8433882bd0e5e 0x110c2f78db51452) (w 0x24da0fdc5bf003e 0x8620ffc01f0886 0x294042854f087e 0x357c5f640a58146)) (q (w 0x7d461f42198686 0x306c4fd8c310ee2 0x31c446d8e2d11ea 0x219c15e819301e6) (w 0x15942378aad1046 0x3ce2b380eb190a 0x2acc58681f91839 0x3cc4e680ff1596)))) (q (q (q (w 0x3ac0588219014a 0x15942b3846f08c2 0x219c41189571212 0x22340ff895512a2) (w 0x28a40fd83290802 0x6446da82bd0b7e 0x5f400f84430bde 0x159c2378142814b)) (q (w 0x256c49089570aca 0x25544a888671046 0x16fc2f78a29057a 0x166402584348163) (w 0x3cc128414386b6 0x2fcc4118867190a 0x3cc0a1890881e7 0x19fc1a188f50cd2))) (q (q (w 0x11b4075894d0676 0x15942b38aad08de 0x25544a8893712ae 0x28c51480b10802) (w 0x18943138819010a 0x16fc0be80a50e1e 0x1c0c88db50be6 0x1d0c00f84430bde)) (q (w 0x28ec0728566803f 0x1d1c00f40a58aca 0xc407f401f8e82 0x3ce3a388c88163) (w 0x7e00f85f50be6 0x2fcc07286bd0c71 0x11bc23680fd13a2 0x1594308817501f6)))))) (q (q (q (q (q (w 0x5f2072c54d0ace 0x10dc2d240ff8e8e 0x6467538c588287 0x50c32b41f58c3e) (w 0x27bc3e841438c42 0x1bec17089fa83f3 0x1984346817311ea 0x187c0b4868518b2)) (q (w 0x1fd439286cb12b2 0x17342e4807b139a 0x7e423084890aca 0x208c49b895b17e6) (w 0x50c4aa88a710ce 0x1d1c16b82d301fe 0x2f4408d86e50e86 0x23400f872f0c6a))) (q (q (w 0x35d20a1c561057a 0x32143c341698a1e 0x24542e685c90d2e 0x1cfa0fcc9a7133a) (w 0x1a540fc41fb803e 0xe520fcc8bf134e 0x10ba0ffc2f90776 0x1241794219888e)) (q (w 0x24540fc804e84a3 0x327c52988bf134e 0x32143d38206809f 0xa6c17189f90f76) (w 0x1a540ec86fb0496 0x27dc6528b370d1e 0x81e52981f98d62 0x81c134c74712b1)))) (q (q (q (w 0x1d1c4ad804f106a 0xaf42d0844303fe 0x7c0a1874301fe 0x8440fc8b74809f) (w 0x7e61348a53057a 0x294c05285b901c9 0x8644e840a5993e 0x17342b180fb0c76)) (q (w 0xd0c1288d2881cb 0x1db43f080e5065e 0x317447a80a50b9a 0x28ec4a6873f07a2) (w 0x229c49086a917e6 0x1d1c116895712aa 0x16840fc86710dc2 0x294c08982bd0112))) (q (q (w 0x13c6da801f193e 0x256a027c14301fe 0x13e3a1804f0e8e 0x255a052c5cd15c1) (w 0x7c08d80e58e8e 0x1d1c02789508287 0x118462a850883f3 0x110c50a80890c6e)) (q (w 0xff45d686af003e 0x50c3a1874703f2 0x1ec46fa89088423 0x18e465282490452) (w 0x43c355895b0702 0x2140eb883512a2 0x29e41df83bd18a2 0xb541ca88ad0682))))) (q (q (q (q (w 0x2cfc17f86af15aa 0x3fc0a182110652 0x2340ff87470e86 0x7c02782bd0112) (w 0x1d1c53e414387fa 0x7fe3a389590286 0x30e43d80c31225 0x2554108cb511299)) (q (w 0x25442408c6f129e 0x195c34284610d1a 0x2f4430f82d705a6 0x1b843a3804f000e) (w 0x13e00f874303fe 0x64210cc1030109 0x646370873f05a6 0x12da128c67b0b49))) (q (q (w 0x2aac287816916c6 0x9d43ff837a84d3 0x30a13dc589094e 0x3dc3e040c39176) (w 0x37c40e6844d13f2 0x24241978c5d0c5a 0xaf443388a71242 0x255c06189bf1482)) (q (w 0x5cc5de89bf1482 0x189c7268c590d1a 0x1d1c044808d0b42 0x2eb416983d1045a) (w 0x291a061c01f0dc2 0x93460b859f0212 0x9ec2ba41cd800e 0x26fc19780eb148e)))) (q (q (q (w 0x248462e88f50ffe 0x73400f811312ae 0x6441288be509a6 0xb3c0be80c30432) (w 0x7e45d683d105ae 0x1d1c370822d009e 0x7c046814303fe 0x13e3a1874712b6)) (q (w 0x2572061c46116a1 0x13e3a08747009e 0x50e4bd8db119e1 0x20cc0bec6e31191) (w 0x64600f873f009e 0x4470d8ac5100d 0x21a0e6c3ff1bba 0x7340fcc3231432))) (q (q (w 0x253c2d38167072e 0x1c027801f0322 0x26bc339815c839b 0x1d0c003894f039a) (w 0x736225854e82bb 0x7fe31182310a3d 0x21a10cc0b90ef1 0x1422118c3050646)) (q (w 0x2a0a0aec15d0e86 0x11423f81ff04d2 0x7c0038661196e 0x329c4034045809e) (w 0x340088c5b1886 0x275a0ffc3ff1bba 0xcb4490424d9742 0x93431186570426))))))) (q (q (q (q (q (q (w 0x10fc50a847f049b 0x7fc4ac89bf0926 0x574022804f07a2 0x7c3a1819107fe) (w 0xdfc068824c83ff 0x10fc4e08779063e 0xbe459b849303e6 0x39144ac847f0776)) (q (w 0xffc0ae804507a2 0x25740ff87430322 0x13c0be874312b6 0x2542022c19107fe) (w 0x198413484610ad2 0x3ac08583810a12 0x79c5c085a9115a 0x59451583a5092e))) (q (q (w 0xbfc35786e316de 0x1141948b3f07f6 0x7c3a18007009e 0x242c2258d90808b) (w 0xc42b4887282bb 0x17242b2417d806a 0x7fe08585e48323 0x7fa022c0450fb9)) (q (w 0x3142a641ff85ee 0x93664986fc818b 0x100c6dd8d611bd5 0x1163a3804484a3) (w 0x1a3c59b8df50449 0x29411389cd0f4e 0x329451d89f714a6 0x11bc0c842258d62)))) (q (q (q (w 0x9ee3a1895a8323 0x175213fc2a90525 0x253c4ac82070d1e 0x1c0228957106a) (w 0x27a022c27b0fba 0x11204fc9250d8a 0xd2448c40458e8e 0xd2448742079262)) (q (w 0x77c1234281924e 0x210c005428995ba 0xffc46084d913aa 0x2e6bf86d90c3e) (w 0x5946db8a150105 0x1d1c5a242959a06 0x7c0b18045009e 0xaa614a88cc82c7))) (q (q (w 0x1fb431c82270e51 0x440078191014a 0xac630d8c3d001a 0x1cbc2d082a9052a) (w 0x13c00583830ce2 0xac446642a9803e 0x16840be82a907fe 0x2c1c186710e5e)) (q (w 0x1b7c357801f009e 0x380a005c04502c6 0x34146b38b6f09a6 0x58e19483fb05fe) (w 0xffc682829510b9 0x58c4ef800b10ba 0x2e022804f003e 0x85c10d89cf0a9d))))) (q (q (q (q (w 0x51c2e488f50172 0x129425485650cc2 0x236c32b84610912 0xcbc508821301f6) (w 0x229c4118867065a 0x58e71089be828f 0x58c19681471525 0x187c0c7874712aa)) (q (w 0x2cac08183d11242 0x13c0058405034a 0x3fc00f81fb0e8e 0x9a447a4147808a) (w 0x255c354894d18ba 0x16b41e8895512b6 0x44c3a3804f19ba 0x1c00f87430016))) (q (q (w 0x51c24787471242 0x7c0fd810301fe 0x2fcc05f4147808a 0xd9431c82271416) (w 0x256c4ab819115fa 0x25540528937114e 0x5f4357892114a6 0x51c36c800b01fe)) (q (w 0x2fe3a380450e86 0x1b6430f84031181 0x1aa470d41479afe 0x186c42c803702d2) (w 0x100c24788cd0b4a 0x1cfc08182511b76 0x51c0898743000e 0x3920b1c01f009e)))) (q (q (q (w 0x39600f804f028e 0x1fac01f8ad90ec1 0x166447185dd15e6 0x3ac08583430ace) (w 0x35a40eb83410672 0x11840888103109e 0x63c31b8a3b0426 0x168430d8c2b0c72)) (q (w 0x3941b281130e5e 0x1abc07f817d14a6 0x2fc0a3800b02c6 0x1c022801f009e) (w 0x16940b488648223 0xd0401b80190d52 0x2c5c00684c5001e 0xca4027801f000e))) (q (q (w 0x2aac25b894c806f 0x42c2cc85a50a1e 0x2a2c31c82130682 0x1abc3a38743000e) (w 0x40c24780371ad2 0x58c08980e50222 0x2fc0a380ff0016 0x11400f8743009e)) (q (w 0x2fc02787471ad6 0xdc3a38950806f 0xdc00f8ad2806f 0x79c1204037808a) (w 0x2fe35e8da4808b 0x36d2072ce3f0a95 0x291a005c00b006e 0x1bac4198b17037e)))))) (q (q (q (q (q (w 0x13c0058bad0e86 0x445fc4037803e 0x285401b83ff1bba 0xde005804f003e) (w 0x1f7207fc00d06e5 0x256a01bc747006e 0x12044a789550422 0xfd40d78a4708c2)) (q (w 0x1d0c07f80071afe 0x7c027800b006e 0x118431b8956806f 0x2c5d686af0e8e) (w 0x6a42d34037806e 0x13c07f8037149e 0x3fc5c3801f0016 0xde00f804f0016))) (q (q (w 0x291c084823103f1 0x34a45b040ff890e 0x32e41e88c7301fe 0x121c52380eb0e8e) (w 0x3fe005801f006e 0x3fc6a483371ae1 0x32e424386e3148e 0x3fe01b800b009e)) (q (w 0x25e44be86b10285 0x31045d6411192f6 0x44e01b800b003e 0x50e00f85170b49) (w 0x5741dd82f90641 0x3ac09c813519da 0xf440a18a470ae2 0x1c31481110226)))) (q (q (q (w 0xdc005874301fe 0x16245724111803e 0x44601b800b0222 0x1e003859f0521) (w 0x1c23e839118a9 0x22c005801f0222 0x2eb2003c0ff006e 0x13c0038c410102)) (q (w 0xdc005801f0116 0xdc6208b3e800f 0x1d1c3ee801f000e 0x1c26c8dd0800f) (w 0x1e5cd80370016 0x1a005c64d0051 0x10dc24440078e82 0x6440528786803f))) (q (q (w 0xd2466c8c8517e6 0x1e3a28006806f 0x44006800f100d 0x23644508906809f) (w 0x3fe370822c8103 0x26da088c00710a9 0x379c4d941139bb6 0x50e01f849c8273)) (q (w 0x14c463f89f90dfd 0x25c42c88e38828f 0x233c42482c9028e 0x29a0a3c7f7126a) (w 0x33c437d8531176e 0x151c34b8ca7028e 0xf2c3fb868f126a 0x37c70840a78926))))) (q (q (q (q (w 0x269449a80a7123a 0x37c47640a7931e 0x15740538dfd069a 0x24d4249843f0aaa) (w 0xa6c3c340a7800e 0x1bfc0de81bb0d6a 0x1124476861319e2 0x15544b885810a62)) (q (w 0x124c317843f18f2 0x1c467888f1092 0x352c15e81478d1e 0x29c0aec5f10bda) (w 0x16fc00389b3134a 0xbb4603863c82c7 0x267c441811f0b22 0x1c7414c89bb1bee))) (q (q (w 0x2624346809b014a 0x379c38e8d9d133e 0x35f448b418f800e 0xd246f3871d11ce) (w 0x63c6c941a5869a 0x6fe2c08298831f 0x6f4171805d0b79 0x2f1c30986ff08ea)) (q (w 0x7e64cf896b180e 0x7e451e8b4d1871 0x1ec3f287db0f7e 0x239c07889cd1686) (w 0x151c31a85a1037e 0x230c44183b50ac2 0xf9c0038d9d0d1a 0x267c027868d0136)))) (q (q (q (w 0x379c38e89bb1b3a 0x17c40d2818f000e 0x4440b1818f0bda 0x58e0b18d930b7e) (w 0x26bc003871d136d 0x20a20b1c163034b 0x32ec6ea41bf990a 0x7cc07d81bf123a)) (q (w 0x378459b85671c72 0x26cc4d28981131e 0x31ea0dfc88f126a 0x31320fcc09b19ae) (w 0x1a6c4fd8c7b0f3e 0x20b441e8c8503f2 0x112c2dc80ca83f3 0x2e4280854f0a9a))) (q (q (w 0xbe42948aa30c06 0x37dc0fc891706d6 0x161c4dd8aef01fa 0x25ec4cf892f1312) (w 0x6fc6f3871d076a 0x27e2065c5bf1452 0x1abc47686fb1ca2 0x198417381db15ba)) (q (w 0x212434b8ca71206 0x1a5415e868f119e 0x12e40988326837f 0x12042c48c3b06d6) (w 0x28c13e8dd48263 0x4c44768e511026 0x233c44784091b7e 0x2cdc0f98981134a))))))))) (q (q (q (q (q (q (q (q (w 0x504481872d1366 0x12040df891d078a 0x1a5421f8447048a 0x352c59b81f31bc2) (w 0x16fc4d989a51302 0x18d406585ed0be2 0xa6c4fc4131800e 0x2bac31986ff1846)) (q (w 0x2f1c225852d0b72 0x230c41e896b180e 0x23f20a0c2bd133e 0x12dc33081bf9636) (w 0x30ca0edc4810b12 0x31c07882051ca2 0x2cec0ed40f1961a 0x36fc04d80f111ce))) (q (q (w 0x230c441883d0d1a 0x267c48b8349057a 0x245c1da81410e5a 0x25ec4978139009e) (w 0x17b42f885bf0e3a 0x4c400386350196 0x13c1f380228137 0x17c404d871d0272)) (q (w 0x1c31a80cb0bda 0x4440b181a50262 0x26e3ab81108047 0x11bc23685450c71) (w 0x21244c780cb8c6e 0x26940ae82f5119e 0x1c4d689351366 0x162c35640f18b7e)))) (q (q (q (w 0xb7434682ad1d6a 0x84c6ea83e71b3a 0x31e2098c0070c72 0x3ad40a0c62d087e) (w 0x4c41e2872d0d1a 0x17c42f6804f05ce 0x2c2c47e80cb1312 0x20f4461892f134e)) (q (w 0x1c37385bf0e3a 0x1c08980f10d86 0xb8c5ca847081e3 0x378437d84470536) (w 0x2cdc678852b0baa 0x1a3c2488637044a 0x10544c082f51616 0x223c49a89b3134a))) (q (q (w 0x932098c007135a 0x30946f88c8513f2 0x2a8c09d8ba282bb 0xbe4515842704ea) (w 0xb9c0ae891706d2 0x13c10983d107be 0x17b405f863919d6 0x32c47e89890be2)) (q (w 0x4e44d383b51616 0x220c461899f125e 0x1b0c38e897b107a 0x1c00185bf0262) (w 0x26c011811301e2 0x1c6cf8111000e 0x1a443498c208047 0x2c2437c861302f2))))) (q (q (q (q (w 0x2944c7409b8a62 0x3c61ba8a208197 0x26c35b8147014d 0x233c42485470b42) (w 0x1c4d98757134a 0x25c463c80a68137 0x26cc08887570136 0x26e0038de1087e)) (q (w 0x24743c28b1b00f9 0x223c4c78e610b9a 0x15ea03ec9a5119e 0x28cc053c5ff1aaa) (w 0x1f42c0845b01c6 0xbd435b829b135a 0x25c42988cf10dfe 0x2b42aa8b37134a))) (q (q (w 0x1a3c13885a70aba 0x1dba03ec0071366 0x33c437f86b7049e 0x3d40a881290c16) (w 0x263c47685cd069a 0x1f42488c790b22 0x157405c809b04e2 0x2cdc6f0843f0aaa)) (q (w 0x233c4d989a50d1e 0x4443ab8007111e 0x26e38e807d8046 0x2d5c07185ff10e1) (w 0x1b0c50f818f0b02 0x28541c48eb50aaa 0x1c6ce868d02ca 0x169c2d281110eae)))) (q (q (q (w 0x5043ab818e8227 0x379c6ce868d0226 0x44e0888757000e 0x3ad43618a1f014d) (w 0x28cc1e2872d0d1a 0x15742c080ad01c6 0x16942d383890aaa 0x2c446e440a78eae)) (q (w 0x29c63c843f09ea 0x267c08985cb1312 0x4443ab807d0136 0x1c73980230b4a) (w 0x26e3468dc880fb 0x350a03ec07d0349 0x1c1465e40a793e6 0x2b62a9818318ce))) (q (q (w 0x44636f86d90915 0x44e39c873b0369 0x1592098c70f16b9 0x1d8403d85c908d6) (w 0x50611587b10f6a 0x76415f829b00fd 0x38415b807280ff 0x51e17c83210772)) (q (w 0x94307843f16f9 0x2ec18941518a96 0xbf4551415d86a6 0x4720c7c37502c7) (w 0x9ca0d2c48f002a 0xe408e820b045e 0x76e1ba8aa283b3 0x7a609c8b3703d1)))))) (q (q (q (q (q (w 0x10dc23b86ef179e 0x76c17e82f9007a 0x10741938a2703e6 0xf61ba82ef05ce) (w 0xbdc12380890239 0x2240d241db85fa 0x7620d2c247011a 0x41c1198b1708ee)) (q (w 0x77c0ed81a5145e 0x12401e827515ba 0x2a6c58b403d86ea 0x11f423c810d0072) (w 0xdd4024803d0212 0xf046bd8072807b 0x12f40e384f903b7 0xdd40248a23097e))) (q (q (w 0x9d445e842683f3 0x7ee046808905ce 0x9d42138337048d 0x58c08e421183f6) (w 0xf040c68072842f 0x361c1068135026e 0x4d40c7421b8b12 0x99c01e84f2831f)) (q (w 0x370408e81af16a6 0x162409a8049078a 0xf6105818f0072 0x86a0c7c70f1545) (w 0x4d40c7803d1b82 0xf14193403d86ea 0xf61ba8135007a 0xf20a8c5c102a1)))) (q (q (q (w 0x58c01c403d8e8e 0xdd40248b3908a2 0x63e09a803d0cc2 0x11fc10dc5350975) (w 0x11ec12c8652844b 0x6bc0418d37084e 0xc9c0fd8b17020a 0xdd40248b39026e)) (q (w 0x4de09a803d0cc2 0x89e11a82e704e9 0x1984024818f0449 0x2aa410b418f807a) (w 0x1c3c4e542178cc2 0x85c19382590ca6 0x2c5c23f818f0782 0x198411381350b12))) (q (q (w 0xf60248375007a 0xf404583c5026d 0xf044728072807b 0x12fc25e84f9026b) (w 0x20c511847b01b6 0xf408281af0386 0x19841ba80491672 0x29b4534811c826f)) (q (w 0x37c0688515086a 0x2c5c23f81f9097e 0x1243308227026e 0x84209bc03d06ea) (w 0x11441e0807305d6 0x11f4579418f9c86 0x82c54c800f03b2 0xb9c5894211802e))))) (q (q (q (q (w 0x11dc23c8b17023a 0x844721818f097a 0x37c06880db025e 0x4dc01e83750092) (w 0x11e42b78bf8831f 0x82c11981a50212 0x1241738add04ea 0xf40fc813706ea)) (q (w 0x11dc0b181d8834b 0x7e40d28b1708fa 0xf41ba8049031e 0x1cc27d872c831f) (w 0x3324166820d063a 0x4dc08580490116 0x70c51180db021a 0x69601e8375031e))) (q (q (w 0x13bc0d280171605 0x63c045810d0386 0x63e09b803d0092 0x82c17d83c51b31) (w 0x76627d88d0834b 0x69472184510972 0x25da0fcc1af026a 0x25cc4bc897d013e)) (q (w 0x28ac3828dd4813f 0x4d46c384ff0e8e 0x128c2478437035e 0x288c06d81f90942) (w 0x12404581050386 0x63c09b803d06ea 0x7e60038002820b 0x2cf408e812f02c5)))) (q (q (q (w 0xf41ba8049020a 0x4766e0810596b2 0x11446a384771509 0x8341338073084e) (w 0xf140d283671c86 0x2d6408e80db025e 0xdd40248105020e 0x288a082c18f007a)) (q (w 0xdd406d811d838e 0xe642288072825f 0x23428982470972 0x58c3ab860082c7) (w 0x1d1c086810f0092 0x4240d2803908f2 0x7e40828b59025e 0xf409b818f0cca))) (q (q (w 0x69401c847918aa 0x424087810d025e 0xe601e810516b2 0x198c29a8dbf0e59) (w 0xf622884bd0972 0x2e409c854f013d 0x23462c8dbf1632 0x12412382d905a2)) (q (w 0xb5c33182bb0e7e 0x198412382d905a2 0x1c3c1758dc715ba 0x8341cc8d991976) (w 0x2a942bc803d00e6 0x4bc0d28ca1078a 0xe40a580d101be 0x375204fc04906ea))))))) (q (q (q (q (q (q (w 0x9b416c82d10d16 0x337c5158439086e 0x11dc00882e70e8e 0x69465085110386) (w 0x52c06880df025e 0x41602483750072 0x10e408283190e21 0x37c09781a51942)) (q (w 0x1241ba814b01a2 0xe428884190072 0xc10682cc820b 0x41400381e518a2) (w 0x11ec23b801114e2 0x14440e18aa5013e 0x37c09781a51942 0xdd401c814b01a2))) (q (q (w 0x1c30140038092 0x11e423b809f8bfa 0x7e43a38600820b 0x3794330866502c6) (w 0x1cc10682eb15ba 0x32840018105007a 0x4bc55283c5034a 0xdd40a580d101be)) (q (w 0xe428881c30092 0x8341758adc8007 0x1241448274807b 0xfbc5a9410586ea) (w 0x36c0e38a20825f 0x91a09bc03906ea 0x1cfa097c259025e 0x23416c82d7013e)))) (q (q (q (w 0x164c01c8a51020a 0x86a09cc0030b12 0x58e228801108ee 0x58a0c7c0d11941) (w 0x4fc1ae81fb025e 0x9d41e2800301a2 0x1cc10583750092 0x4be09b8add041a)) (q (w 0x4e416c82d11c75 0x41438782f90386 0x4bc6e08aa31442 0xe41ba804904ea) (w 0x58c6504105826e 0x288451382fd0386 0xe41ba80491546 0xc64166412f878a))) (q (q (w 0x76457c871105ee 0x4bc06881a51942 0x41417582e700e6 0xc2c883750092) (w 0x9745244105826e 0x15cc436413986ce 0xf1418c8747081e 0x796387843c82c7)) (q (w 0x2f141338163084d 0x440b584c903ca 0x4fc03883c506ea 0x58e06881a51942) (w 0x7a438284d103dd 0x7cc133842707d2 0x1d1c04586ef00e2 0x5bc20b81b483df))))) (q (q (q (q (w 0x17ec0f7878f04da 0x4e412381630e8e 0x4fc0fc83c506ea 0x4e606881a51942) (w 0x7cc0f4862518b1 0xb4c1f383f304da 0xb9c21382d705b6 0x4fc0d28ca10272)) (q (w 0x4e61e2837501a2 0xbf46508d2503c9 0xdd409c8aa3144e 0x39dc2034139878a) (w 0x8341cc81a5026a 0x76c03980d1027e 0x41425684a50272 0xdd402483c50eaa))) (q (q (w 0x16442c985950072 0xe09b80030b12 0xe600186610079 0x328423d84510975) (w 0x89c0ec812f01a2 0xdd402486611672 0x4dc01c80730006 0xe60d8809e8007)) (q (w 0xf639683c50eb5 0x18414d824b0f51 0x392a082c62f0df6 0xc1c64a412f8b66) (w 0x4de11b8a38826b 0x1ca09cc6990fe5 0x2fec4a5413f9cbe 0xc1438b416397d6)))) (q (q (q (w 0x1c7438f8994834b 0x251c539894283b3 0x345409a839e83d3 0x7be0d88570826b) (w 0x266c0fdc721127d 0x8466698b16841b 0x24a210bc71f1269 0x170410dc935000e)) (q (w 0x1c46742258b96 0x95c64e422d916e 0x37c2a689808463 0x305432942478172) (w 0x2cc6aa81ee849b 0x9b20f7c2f705f6 0x18ea127c8691016 0x11a453942519416))) (q (q (w 0x9f629d8b9c84d3 0x2322144c71f1a95 0x198c25f42918ea2 0x1d1c14442958a7e) (w 0x8c4ff872c8513 0xa661d087550b4e 0x663aa89ed0031 0x3c0068cf91d01)) (q (w 0xaa63a38d4b0022 0x44007800d0031 0x352a00cc7471a96 0x29d2158c7470e3a) (w 0xa441e8829902be 0x16fc38142998552 0x1d1c6a582990e6e 0x1fe400c82b1009e)))))) (q (q (q (q (q (w 0x352c14487210ff6 0x44006800f0e8e 0x3439087fb076a 0x1d1c6a58011001e) (w 0xa9403240199192 0x18bc318831302f6 0xa94035404f861e 0x196189830f02f6)) (q (w 0x1fb43e58383009d 0x80c1488c5306a2 0x328462d80191886 0x34008800f1192) (w 0x44007800d106e 0x340798d4a801b 0x3e347896a801b 0x254a008cac5125d))) (q (q (w 0x13f437440198e3e 0x1c12035c5550ab2 0x1ae44cb40f381c2 0x15520bdc7370e3e) (w 0x74c0c6428989fa 0xa46201800c83a7 0xcc14cc33110bd 0x69c58242a58062)) (q (w 0x124608810f1602 0x257c00389528553 0xad639087270563 0xa5215dc58f0ab1) (w 0xea214ac5930092 0x2f6c39f42cd86b6 0xb5615382f0859f 0x3216bc61f1955)))) (q (q (q (w 0x1c1216cc6d70daa 0x135c5e742dd8382 0x289c59682fd005a 0x6c20c8aa30302) (w 0xda400686db0e0a 0x32242ae42dd85ba 0x8d430f86a50cae 0x6ac20742e18dba)) (q (w 0x6340a38267084e 0x6c3528dc1064e 0xb8416e87470e0a 0x6ac21342dd86d2) (w 0x2b540e082e1831a 0x23dc32986db04b2 0x29342ae84530862 0x289c0a382fd005a))) (q (q (w 0x6c3528aa3064e 0xb741b4861f0e0a 0xb7630f82dd100a 0x114c039804d1539) (w 0x3cc16e42e589fa 0x109c3ab81ce81e7 0x169a0e7c08b071e 0x1d5c0118e610e02)) (q (w 0x7943a381cf09c2 0x37c02683990c8e 0x1ab401681db05d6 0xda41e080f30812) (w 0xbf417b82f905f6 0x73e32f86610cb6 0x10f43ab8d551cc1 0xbf417d870f005a))))) (q (q (q (q (w 0x21c042800c805b 0x73c27b802c810b 0x39f2043c65f0cc2 0x21c21f80f30e8e) (w 0xb92043c2f90cb6 0x1ab40ed82b701be 0x73e1b484fd0812 0x39a4376800709c1)) (q (w 0x8d423d87d50c9e 0xbac13b826f009a 0x1f54016426f8d5a 0x9ba016c70f09ee) (w 0x1ab40ed82b701be 0x1d440e78409005a 0x1c3c01d83690eaa 0x21c07982fd05f6))) (q (q (w 0x2f741e0813e805b 0x20c042403b86d2 0xc7c1058bd50107 0xec27e8eb9078a) (w 0xc7a016c369005a 0x21e1e2808593d2 0xda404382f91ba9 0xbec17e8e94810f)) (q (w 0x1a3404340f38e1e 0x1ab2043c6a50e8e 0xda409fc4090572 0x21c3aa83c5005a) (w 0x73e5f58e66810f 0x33820edca03010d 0x9be30f800d0e9a 0x7c415ccbe7039d)))) (q (q (q (w 0x76c17c82f70632 0x21c3a3875706d2 0x6340ac82b883b7 0xbf4131826f0382) (w 0xc845138dc105f2 0x187c382880503b6 0x1d1c1e28369010e 0x96417040878eae)) (q (w 0x355413786530382 0x289c17c82fd04c6 0xf141b483270642 0x56630f88050e0a) (w 0x26da0e0c1b316ed 0x1bec73a41db8df6 0x70421382df03b6 0x3554137864f0d5e))) (q (q (w 0x1a3417d82f904c6 0x1d543a383c506d2 0x61c06a861f100a 0x187c388870502b2) (w 0x15d4240859e81ab 0x1a3404241598af6 0x2d5a042c3c506d2 0x355450e808b06e2)) (q (w 0x1c3c17b82fd01e6 0x21c06a8a5d010a 0x1d543a383c506d2 0x20c26d8c74810b) (w 0x1c4474f82fd001a 0x21e58e80230c3e 0x19f433b81f504c5 0x21c2d28d0709b6)))))))) (q (q (q (q (q (w 0x21e15b820b04ba 0x31142d381f10045 0xb41b48087064e 0x1d543a38751078a) (w 0x73a011c0850eae 0x2f9c31781f30f1e 0x1d5c1b4868d0046 0x2ac60040238e8e)) (q (w 0x8c69e8d411b82 0x45469b87108047 0xc7a043c2f71a7a 0x68c213826703de) (w 0xf141b48119035e 0x35617d8e008157 0x35418f820b1c01 0x2ae1e283690156))) (q (q (w 0x2a8c388863f1c9d 0x2ac009801505fa 0x19842cf8023010e 0xb41b48757010a) (w 0x379c12240238ea2 0x63c55140859cfa 0x21e38786210c46 0x1d1c17c80030109)) (q (w 0x21c3888023005a 0x512042c02306d2 0x99c132826f0352 0x136c38d40ab85ce) (w 0x2f5c0d5840f02e2 0x1d1c0c680ab084e 0x370417c82fd0106 0x36c6978327144e)))) (q (q (q (w 0x1a9438286a7038e 0x8c0438755010a 0x32011c369078a 0x1b74006408587d2) (w 0xe72055c6db010f 0x1c9c49d40d587d2 0x61e1b88e6a81e7 0x27820c7c2b7041d)) (q (w 0x285404141a3851e 0xecc1cf41af8206 0x15542ac845718ce 0x35e06b8082839f) (w 0x320edc72312b1 0xff400641ef8bf2 0x644af41f187fe 0x7d638f895e8033))) (q (q (w 0xe8c1ce81ab0819 0x966407839e841f 0x4166f8869b0209 0x266a12ec9c51a59) (w 0x23420542638b5e 0xfdc5cb42658116 0x9be633839e84cf 0x1a1434584f709b9)) (q (w 0xb7636d87bc8573 0xb86342851b0d11 0x339a172c2f90745 0x18ac0ae831502fe) (w 0x153c06383530a46 0x320aec0c70d36 0x355a0bfc6cf0da2 0xc1c04142eb86c6))))) (q (q (q (w 0x36c1ad832085df 0xbec17e808285e7 0x172c003891c860f 0x183a184c90f17de) (w 0x193a189c6110a0e 0x3b34481424d849a 0xbc218ac3f107ca 0xe72178c2ff1c66)) (q (w 0xbfc21382f1054e 0xbc63ab8bec854f 0xa9c66f81070675 0x1bdc47983b51022) (w 0x23ca083c3150e8e 0x23e408382ff0e4e 0x2ecc12b8af6820f 0x1c7447e42a78e0a))) (q (q (w 0x59c15380071206 0x23cc1da881102be 0xc5408380070dee 0x234c5f688f10686) (w 0x1d5417888ef06a6 0x28bc525410797da 0xa9e17b88a9021e 0x7660ec8cd11335)) (w 0x20648f80811275 0x375205bc0b70105 0x7c38d42f19696 0x7e30f82d318da))))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(1,0xc906082d4152099),(2,0x332042011004800c004),(3,2089179),(4,50033617788953),(5,0x3fc1de0e706b82dc16409f),(6,13825851550),(7,0xea06401c40da048),(8,0x1d40b60388154092036),(12,17047437504),(13,0x7683ac1820bd),(14,0x7e03781a80cc04e0170078020006),(15,0xee075839c1ac0ce06402fc16e0af),(17,0xed073830416a0a9),(18,53332421566534),(19,0x67030816c0ae049),(20,0x1fe0d705b82c814c09f),(21,0x7c836c1a80bb),(22,0x1da0e706a830416a0a9),(27,0x1e40ce06102b815406e035017004000c004),(28,0xe006f835819c097),(29,0x1aa0cc06082d41640a9),(30,0x1fc0f807803b01c00b5),(32,0xf2049014806402c014),(33,0x8400a0030009),(34,0xb605702ac1500a7),(35,0x840120050009),(37,11275534473),(38,13423018121),(39,0x7403801a8090020004),(47,0x33204c0160070020004),(48,7248076835),(49,15839273147),(50,0x36813007403801a8090020004),(51,0x27a04c0160070020004),(52,98967321247761),(53,0xed06c035415809b),(57,13691617436),(61,0x32a04e0170078020006),(62,0x3e01e00ea06d835416c079),(63,0x6601880a004e025),(64,0x3501740b605a026007803a),(65,13020446866),(66,0xce06082fc1760ae),(67,0xef075839c19c09e),(71,0x6f815c08c016),(72,0x3c41d00c905b82bc152099),(77,13691789421),(78,14295400556),(79,0xe006f835819c09e),(80,0x7c03c01dc0e7071032018c0b9),(82,53332152868895),(83,0x1d80eb06d830c1740a5),(85,0x7783ac1ce09e),(86,0x75836c1b20d5068026c130095),(88,0x2700d805c01e00c005c024010),(89,0xb60598278130097),(91,0x1840b2051026812c094),(94,0xaa04c02100a404a01c00c8054020006),(95,62129319632943),(97,0xc703881840aa049),(98,50583239368729),(101,0x1fc0d603f018406e01f),(102,0x1200108078038018),(106,0x1820bc05d82c815409f),(107,0xd5061028813a095),(113,0x1bc0db06a8310168098),(114,0x2e015407803801a8054020006),(115,0xd405a027012a092),(116,0x6102f01700aa04d),(120,0x3241820a9050026412c094),(121,0x6a02e80b6054),(127,0xff075837816e0af),(128,0xec075839c1760af),(129,0x7583781b60c3),(130,0x3881b809802d0138070020004),(131,0xb405401e4072028),(136,0x1fe0ef075832018e0c2),(137,0x1fe0ef050027c134096),(140,0xb604f026012e092),(141,0xff07383781760af),(142,0x6c03241820b80548274132094),(145,0x7902a80f006a019),(146,0xd406082ec152054),(149,0x1300380100058022008),(151,0x6102f016c03a019),(152,0x1dc0e706302dc1660a9),(153,0x17c0b70590298132095),(154,0x1aa0cc06102f817609a),(155,0x1ce0e206b832416e0a9),(156,0x3080710368070020004),(159,0xf007683a81a80cc05e02e016a098),(160,0x3301840ae02e014009c04401e009004000c004),(161,75321915809860),(163,0x3b41aa0cc05e02ec1700b5),(168,0x74032411006102e016c0ae055),(169,0xcf065830c1580ab),(172,0x7c039c1c00de06b8350130096),(174,0xf207103681740aa03500c804000c004),(177,17047437498),(180,0x7803a01c00d4065832418c088),(187,0xd70610288132097),(189,0x1e00da03f819c0bc03e),(190,1753095),(191,0x7883bc1d609e),(194,0xe807303601ac0d00670324152099),(195,0x1d00e7071037c18c09e),(199,0x7682a014a0a2),(200,56631359103055),(209,0xeb05e02ec14609a),(210,0xbc05d82b414609a),(215,0xeb06f036c1760a2),(223,0xea05401b00d4035),(224,0x6b831817e09f),(228,0x6a02e01680a004d826412c088),(229,0x1e20ec07583881b60cf),(230,5704851476),(231,0xd806a83241820be05d82d0164098),(232,0xe0060028413c09c),(233,0x70030017809e04e8268130094),(234,0xe00600284138098),(236,17047568602),(237,15705047131),(241,0x2e016e0b4056029814a096),(242,0xca06303101860b3),(244,0x1e00e605d01fc08c03a),(245,0x7603a41b60c5),(246,15168004259),(247,0xff06f835c19c0ae),(248,0x7f833817e0bb),(250,17047224411),(252,0x7c03a41cc0db),(253,0x6d02e80fe05a),(255,0xbe05b82d413e099),(259,0x1e00b605a01e40e0039),(260,0x7883ac1980bb),(262,0x7f036817405a),(263,0x7f03001780bb05b02c815c0aa),(264,0x3c41ce0c9057029813c097),(266,17047691390),(267,0x7f02d80b6036),(268,0x5d82d4148015),(269,0x5b01f80b4036),(270,0x75836c1860bb),(273,0x38819c09c04c02100b003c01c009004000c004),(274,0xb6030817c0ae036),(275,0x3a01ce0c105c02bc152088),(276,0x24c03601700a004e022),(277,0x24c06601700a004e022),(278,8456454161),(280,0x7f03b01d60db06502ec14407e),(285,0x3c01d40b403680f0070014),(288,0xb605702a014e0a2),(289,0xe605702a014e0a2),(290,0xfe06a03200fc045),(291,0x1fc0b504c82540fc05c),(294,0x3a01ce0e206302d81500a2),(295,0x7803001700b405582a414c088),(296,0x6702b813808c04201b805c020004),(299,0x7603ac1b60c3),(300,0x7502f01760b705902b014409a),(302,0x3a01ce0c605c02dc152096),(305,0x1fc0da03f01840ba055),(306,0xfe067830017e0ba),(307,0x1d60bb05b82c815e09a),(308,0x7f038819c0ae049),(309,0x1e00ea0700350190060),(311,0x2f81780bb05a02c8130095),(312,62129655504975),(317,17114333296),(318,0x3841b00d5066832418c088),(319,0xea05702ac14a0a2),(320,0x1ac0b605a01e40ac039),(324,0x7683601aa0cd),(325,0xeb06702ac14609e),(328,0xff06702fc16e0ae),(330,0x1e20e10648318152099),(332,0xb601c009802c007),(334,30789882748973),(335,62129789599789),(338,12214272007),(339,0x39c1b60d706082dc16a099),(340,0xe006c035c1920c005c02dc152099),(344,12885934170),(346,1572923),(348,0x3b81d60e206d03381840aa),(349,0x708354132094),(352,0xeb06d8334174095),(356,61026653888559),(358,0x1ae0be05b82d4164099),(359,0x7f83b81d80eb06f03281740ac),(362,0xf005882b81560a8),(363,0xf107583a01ce0a6),(364,0x7883bc1ce09e),(366,0x1d60e7071035c19e0a6),(368,0xec075838819e0aa),(369,0x13001880b8058028),(370,0xbc05d82d415409a),(372,0x3c41d00b805b82bc152088),(373,0x17c0b7054829813e099),(374,0x7503200fe048),(375,0x6102ec1660a2),(376,1917114),(377,0x1780b705a82c813a099),(378,0xfe07501c40de067),(387,13020602547),(388,0xd605a01840be034),(393,0xe206102f017005c02c00e006400c004),(395,1540132),(405,0x1820be05b82a414c096),(409,0xed07502b81560a2),(410,7449796687),(418,0x1f00b403c00e406e029),(434,60480052453443),(438,0xfe07803bc1cc09f),(452,13624737989),(468,0x1ae0be05c02dc164099),(469,0x3b01c00d403a019),(472,0x1da0c105f02ec1640ad),(473,0x66030417a0bb),(475,0x6602f41760b5),(481,0xc105a82a013a099),(485,51682885541955),(492,0x30a07903381840ae03700f0064020006),(493,0x6c03541960c8),(497,0x3881bc0ce03f01d0078020006),(515,0xe605f82d814e0a2),(516,0x7803b41d409d),(529,0x1820be05d82d41640aa),(530,53332421566486),(541,0x71037018409e030),(551,0x288054026012008a042),(556,0x66032018a0c2),(558,0x1bc0db06a83241880b4),(561,51682885574723),(563,0x67030813c092008),(568,0x28c056027012008e042),(569,0x28c066027012008e042),(582,0xe606b03381900c7),(586,0x7901b8098032016),(587,0x3a817c0bb05902b814409a),(588,46734143701000),(600,0x1d80d5062830c17609c),(602,0x1d00e7071033817e09e),(609,0x1fe0bc05d82c815e0ad),(610,0x6702b814e09e),(611,0xc401c40de0670170078020006),(628,0x6102d815c06e019),(632,0xd40518270130095),(642,0x1ce0c105f02dc1640a9),(645,0xee075839c14c047),(647,0x7803801a20cb),(648,0x3601920c10548280132096),(660,0xdf05e02ec16409f),(665,0x15408a0350128054020006),(670,0x1d60db06b83241880c3),(672,0xf0070034419c0cc),(673,0xf0070034419c0c8),(680,0xda05c02a80e006a014),(683,0xb605a02600f2039),(705,0x7103081780b80570160070030004),(707,0x1d40e006b01fc0d4016),(717,0xe605f82a014e0a2),(733,59929088270356),(746,62129655570479),(747,0xe706082ec16e0a9),(748,69824827482185),(751,0xd405a028c138095),(765,0xfe070037c1b40d6),(780,0x6d02a80e006a014),(821,0x1c00d6037019c0c0049),(831,0x1fe0b705902bc152096),(848,69825901289551),(849,0x1e20ee07582ec14609c),(853,5),(865,0xf007503980fe06f),(889,0x4240c205d02a80b0020004),(890,0xbe05c02dc1520a3),(891,0xfe07002d015003b),(898,15906726044),(899,0x76832c15609c),(900,0x70030417c0bc05c02c0136098),(901,0xe7071031815e0ab),(902,0x1bc0d706300f8070037),(909,0x1d60e7071032815e0aa),(942,0xe006e029012806402c014),(943,7248388169),(945,0x710360184092030),(946,0x31a042011004800c004),(947,0x322042011004800c004),(949,0x32204c0160070020004),(953,3252489),(956,0x5d82d4148094),(957,0x73032c1900c7),(958,0x31804c0160070020004),(959,0xc105a82c8148094),(960,0x32a04c0160070020004),(961,0x19403f01a80b403a),(962,0x30a04e0170078020006),(964,0xeb05f02ec1640ad),(965,0x19803f01a80b403a),(966,0x18503f01a80b403a),(967,0xc105d82e016a0a4),(968,0xbc05c02d404a015),(971,0x6a8324132094),(973,0x3a01700b405802b0152088),(974,0x7f038818409e03e),(980,0x4c01a00b00500250110070020004),(983,3186983),(985,0x7681c40dc030),(996,3252549),(998,0x28a04e0170078020006),(999,0x7103701b00c2049),(1001,47833453879321),(1002,0x1ce0e206503241880c3),(1003,3187015),(1009,761933),(1012,0xeb06182e816c0b4),(1016,0x3801b40d404c0160070020004),(1019,53332622811205),(1022,0x3ac1b60cc06082f81760b2),(1023,15839363253),(1026,0x1d60e8073838815e0a9),(1028,13691789501),(1030,15839223989),(1032,0x6082ec16e09a),(1033,0x26010805202500e0048020006),(1034,94569275646117),(1038,0x7503580fe056),(1040,0xc105f02ec1640aa),(1042,0xec06a8310070035),(1044,0x2a811406a02500e0048020006),(1045,0x1fe0de05e02ec1640af),(1046,0xfe071030815c0aa04d),(1047,0x7f03881ac0c2049),(1050,15033917536),(1053,0xe106b831816e099),(1059,1540261),(1062,11476992165),(1066,17047568576),(1072,15033426016),(1084,0x3e01a80ba05a026007803a),(1086,0xbb05c02dc15e0a9),(1088,0xd705f02e016e093),(1090,0x7703ac18e0c305d02cc15c0a2),(1094,15168102581),(1096,0x1fe0e706f835c16e0af),(1098,0xe807383880de027),(1100,0xb605982b81500a7),(1102,0xc305a0270130095),(1106,0xb40518270130095),(1108,0xd705b82d414c099),(1110,0xff05d82e016e0a6),(1112,0x1fe0c105b82d41640a6),(1114,0xde06c035c16e09f),(1116,0xda06702b813c05a),(1118,0x6702fc14e09e),(1122,0x3b81d00e7071032415c09e),(1128,15839273141),(1135,0xbc05d82c815e09a),(1138,0x30417c0bc05c02b41520a0),(1144,0xb605a02a00f2039),(1200,0x7f83c01d40e606f033817c0ae),(1233,0x1740b404c01e4074039),(1246,0xc005a01e4072037),(1251,0xd806b831816e099),(1252,0x36016e0a9050026412c088),(1254,0x31004e0170078020006),(1257,17114595424),(1260,0xe706f035c1aa0c9),(1261,0xc105f02ec16a09a),(1266,0x1e00ea06401fc0de048),(1271,0xff075839c18c0a6),(1274,0x30a042011004800c004),(1276,0x2600c405c02c0140070020004),(1277,0x31204c0160070020004),(1280,50583239565331),(1281,15772475570),(1283,15033172059),(1284,0xd605b017808c036),(1285,0x6702b8138084037013805c020004),(1286,0xec07583881b60cf),(1287,6174711881),(1289,0x1820bc05d82c813e09a),(1291,0x1b60bc05d82c813e09a),(1293,0x1820be05e02e0160021),(1296,0x3241700a9050026412c094),(1298,0x1e00ea06a0320168034),(1301,0x5f02ec16a09a),(1302,0xee07583281760a3),(1303,0xc105b82c813e099),(1304,5704851492),(1305,0x5b026c130097),(1306,0xd706a832418c096),(1307,56630956449871),(1308,0x1ce0e206b83241520a6),(1309,6912925775),(1310,0xe706b8354192096),(1311,0x5b01e406a005),(1312,12080054277),(1313,3252519),(1314,60480052387913),(1321,696325),(1323,0xc105d82dc132096),(1324,0x7803a01c00d8067032418c088),(1325,0x3a81840be05d828813e09a),(1327,0x3f81ac0b605a02600fc03e),(1328,0x6c035419a0c9),(1330,0x5d02b01560a7),(1331,0x70835c1aa094),(1333,0xff05e02ec16e09a),(1334,0x1dc0e8073838816e0a9),(1335,69826572509222),(1336,0xc105b82bc152096),(1337,69826572509254),(1338,15772123292),(1339,0xde06b835419e0c9),(1341,0x6f81840a0020),(1343,0x710308124088008),(1344,0xe6067032018e0c5),(1347,0x710308178092020),(1348,0x30417c0bc05c02bc1520a0),(1349,60480052453449),(1350,0x2700fc0740360170078020006),(1351,1736709),(1354,91813382127671),(1355,0x6102e016c0ae020),(1359,0xd706a831816e099),(1360,0xec07583281760a3),(1361,0xc105c02d4164094),(1363,0x3a01ce0b805b82c0152088),(1365,14228742341),(1366,56631157776457),(1367,0xee073831815e0a3),(1368,7248453705),(1369,50583239565337),(1371,0x1d60e206f833c1740a2),(1372,0xe8073831816e0a3),(1374,0x30804c0160070020004),(1375,0xee073831816e0a3),(1376,0x1dc0e7071032418c0a9),(1377,0x1ce0be05d82e016e0a9),(1379,0x73019809c04c01700b003c01c),(1380,0x13805c02100f0070030006),(1381,0x6702b811c05c02200f0048020004),(1382,0xda05c02a80e006a019),(1383,46733808017433),(1384,0xc80280118022008),(1387,7248453709),(1389,0x5501c00d403a014),(1391,0x74039c1c40bf05c02dc1640a6),(1392,51682885427231),(1393,0x1b00bf05c027c132088),(1395,0x1fc0e605b02a00fc046),(1396,0x6102d815c0aa050),(1397,1540205),(1398,0xf806000e406a029),(1399,51682885427225),(1405,15772115107),(1406,60480052191267),(1408,0x3601ae0b70548280132088),(1411,0x1fc0d404c01f80b8035),(1412,0x7103081780b8049),(1413,60480052191273),(1414,0x5501c00d4048019),(1415,0xee074039c18c0c3),(1416,1941572),(1418,0x1b00d706a02e01680a004e026412e088),(1421,7248191529),(1424,0x5f80e006e026),(1425,62129588461638),(1426,0x3e01e00e906b832418e0a8),(1428,0x5d0270136097),(1430,0xbe05e02ec16a09a),(1432,0xba05400e806a025),(1433,83019436843078),(1435,7584178212),(1438,0x6c03581700b60500278132088),(1439,0xff07703781760b7),(1440,56630687899670),(1441,0x31804e0170078020006),(1443,0xe2067030815c092044),(1447,0x6a02d0136095),(1450,0x76832018a0c2),(1452,0x6a832416a099),(1458,0x3a81ac09803500f8070037),(1460,15168135351),(1461,69825095983126),(1462,0xee075839c18c0a6),(1464,0x2e016e0b00548290146088),(1473,0x7f02d00b6034),(1476,51682885640271),(1477,53332153065504),(1478,0xef06382fc1760b7),(1479,0x6702f015c092016),(1480,0x3f81e00ea073035819007e),(1481,0x1ce0be05c02dc1640a9),(1484,0xec075839c1b60cf),(1487,69825498636310),(1489,0x700284136098),(1490,15772180658),(1493,0x5f02ec16a0aa),(1495,0x1bc0d806b832416a0b3),(1496,0x7f03a8168034),(1497,0xeb05f02f01760a3),(1498,0x1d60be05e02ec1640af),(1499,30790016966703),(1500,0x39c1bc0d705b829c13c096),(1501,0xfe07803b01d60e6071036c1880c3),(1502,15772065955),(1503,9999917124),(1504,0xeb06d832c17a0bb),(1505,0x1fc0e006f836819c0af),(1512,0xff073837817c0af),(1516,0xb605402600f2039),(1517,0x3b81d80eb06502fc1740ac),(1518,0x1aa0c105c02d416409d),(1519,0x3b01d60e206502e81580a2),(1520,0x1d00df06c033c192088),(1521,0x1fe0d7063030c15c096),(1523,0xfe07003681ac05f),(1524,0xda06b01fc0c205f),(1525,14631256191),(1526,0xc005a02a00f2039),(1528,6174711885),(1529,6510256205),(1530,0x6a8324188099),(1531,0x2600b004201e00e0060020004),(1534,17047437371),(1535,6510329873),(1537,0xe305f02e016e096),(1538,0x3f81e00e006b02d8130070),(1539,0x1e00ea06401a80c2051),(1540,2679109),(1541,0x6102f016c09a049),(1542,0xe106a8330184094),(1543,0x1700aa04501a8094020006),(1544,0xde06c035c16e099),(1545,0xde06b835416e099),(1548,53332421550153),(1550,0x6240c205d02a80b0020004),(1551,0x75037c1960c5),(1554,62129789739085),(1555,0xc305b0278130097),(1556,0x5501d80e006a01d),(1559,0xf007303000fe06f),(1561,0x1840aa04e01700b003c01c00a004000c004),(1562,0x7901e00dc06a024),(1563,30789077336081),(1565,0xe706b8324132096),(1570,0x6a026c130095),(1571,0x7f0398174066),(1572,0x7f02d0076034),(1573,0x74830417c0bc05c02a414e0a0),(1575,0x1900108078038018),(1580,0xee075838815409c),(1584,0xc80638140022008),(1585,12214730806),(1586,0x6401c40c2007),(1587,98966449619093),(1588,0x3801a80a404c008),(1589,30789882683399),(1594,14698496159),(1596,0x6b83541920c4),(1597,0x7501a809c04c01700b003c01c),(1598,15772082339),(1599,0x71030817809201d),(1601,50583239565341),(1602,53332018634781),(1603,0xea066032c18e0c2),(1605,0x7503000e206d),(1607,0x7003601800b804f026412c088),(1609,0x71030814405c02c00f007000c004),(1611,0x1d80eb07103281740a5),(1612,0x1b00b804c8258110015),(1613,0x6b8354132094),(1617,30789882683409),(1618,7584202769),(1619,62129588052009),(1620,0x6b032c1900c7),(1623,0x1ae0be05b82c8152099),(1624,0x3c01c00d4032013),(1625,30790016950294),(1628,0xff073835c19e0be),(1629,0xc105d82d4148099),(1631,1974289),(1632,0x3b41d40bc05d82d414409a),(1635,0x1da0bc05d82c815a09a),(1638,0x6d832817609d),(1639,0x6102d815406a019),(1640,0x7f03a80fc05b),(1642,0x1aa0c105e02d4164099),(1643,7248191533),(1644,3758530605),(1650,0x3b81ce0c105f02bc1540a9),(1651,0x5502280b004401c009004000c004),(1652,0xaa04501a80b0044015009004000c004),(1653,0x1e00ea07301fc0bc03e),(1654,0x7901f00dc06a016),(1658,0x3001740b404c0160070020004),(1659,0x1ae0c105d82e016e099),(1661,0xd706082ec16e099),(1662,0xdf05e02ec15409f),(1663,0xf006002fc1620ac),(1664,0x6102e014003a019),(1669,0xd40618270130095),(1671,0x3981700b705902a0144096),(1672,0x1820bb05c02dc1640a6),(1674,13691756731),(1675,1941540),(1678,0xed03881b80c2049),(1680,0x1c60c105f02dc152096),(1681,0x1cc0d605b02600cc05e),(1686,0x1ce0b805b82c8152096),(1688,0x3f81840bc05a829012807e),(1690,0x1dc0e706b83241520a6),(1691,0x73838c12e092),(1692,0xbe05b82d415e0a9),(1694,0xe705b82d4152096),(1695,0x1ce0d706382b814409e),(1696,0xe705f02dc16a0a9),(1698,0xef075839c13c097),(1702,2039994),(1703,0x1ce0c105b82c8152096),(1704,0x1dc0e7071035c1860a6),(1705,0x1ce0c906182dc1660a9),(1706,0xe706b831c144092),(1709,0x70837c1aa0c4),(1710,0x6a8310132097),(1714,0x1820bb05b8298132096),(1719,0xff06f835c15c0a7),(1721,0x1fe0e706b83541920ae),(1724,0xc400a0030009),(1725,0x1780b805a82b4152094),(1726,0xd506082ec16a099),(1727,0xff075839c1bc0be),(1729,0x62009c03f01d80dc020006),(1731,0x6b02d8136097),(1733,0x3381640ae04f01e4072035),(1734,0x1c00d606401fc0be048),(1737,0x7502d80fe036),(1738,15839363259),(1742,0x1fc0f807803b01c00bb),(1744,0x5d0278136095),(1748,0x71036019c0c205502700b003c01c00a004000c004),(1749,0x1fc0f007003580e005f),(1750,0x1cc0e006b01fc0cc05f),(1753,15705047167),(1756,0xea05401a806a025),(1758,15839273151),(1760,0x6082dc16a094),(1762,0x1820bc05b82d41640a4),(1763,0xcc06082dc16a0a4),(1764,15839363265),(1770,17047568570),(1773,0x7803a80fe070),(1775,0x7502e80fe03a),(1779,15704998015),(1783,0xf806002d8168039),(1784,7583735853),(1786,0x6240e206102a80d4020004),(1787,0x1d40d604c01a80bc037),(1790,0x1fc0b605a01f80f2039),(1791,0xba05a02a0074025),(1794,0x1ac0ba05b02600bc03a),(1795,0x6b02e80fe056),(1796,0x1e00e605d01fc0de03a),(1797,0x7f03e0174078),(1801,0x1b00b805501a8070020006),(1803,0xb705a8290132094),(1807,0x1fc0e005d02d015007e),(1811,0x3781b00d706302d8136098),(1814,0x17c0b705782a4132096),(1819,0x7c02e80fe078),(1822,0x6f82e8136095),(1825,0x61028812e095),(1827,0x6d8328174095),(1828,0x3ac1b00d7063030816e0b2),(1829,0x6102f017003a019),(1830,0x1dc0ec075833814609e),(1832,0x6102f015403a019),(1833,12886425727),(1834,17047224506),(1837,15503630499),(1838,15772123309),(1846,0xe206e030817c0ba030),(1850,0x7802e80fe070),(1851,0xbc05b82d41520a4),(1852,0x1c00d605d01fc0be03a),(1853,0xec07583881940af),(1857,0x6c035413a099),(1859,0x610288136097),(1862,0x7002e80fe060),(1870,0x2100500248110050018),(1871,0xe7071037c19e0a6),(1873,0xb404c01e4072029),(1876,0x6a831016a09d),(1877,0x1a80b605a01e40a8039),(1878,0x1900b605a01e4090039),(1881,0xc205b8288132097),(1882,0x3c01d40e006401b80d806a),(1883,0x6a02e80fe054),(1885,0x330054026012008a042),(1890,843783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2158082 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc17e8d550499 0x98e1318980849b 0xbf636f86e10019 0x76218ac6c1053d) (w 0x1d4442a43198e82 0x2c3a18cc319000e 0x20bc4c5431d890a 0xc8e4b189851312)) (q (w 0x93638782fb0499 0x8964958225124d 0x742084c1091a6d 0x5340a58ae301ba) (w 0x1475d432f8676 0x1c6d58aac800b 0x18142b08027132e 0x37021a7c96d1352))) (q (q (w 0xb2439b435d81be 0x1b6c462436787ba 0xc141774371801a 0x220437a808285df) (w 0xdc6402837086e7 0x1f3a1bbc6b91615 0x264c4c889650d72 0x27221bcc99b132e)) (q (w 0x27c07f437b8092 0x4621bfc08d0112 0x4c0b841198026 0xe2e009816a82e3) (w 0x5aa009c01302dd 0x54073416b802a 0x28e0518082802b 0x20a073c3030105)))) (q (q (q (w 0x2d404140af815e 0x59e0b38082816b 0x20a068c0d10105 0x33c04140d381a6) (w 0x45608a8082819f 0x20a0b0c1610105 0x364041415b82b6 0x36618080e68107)) (q (w 0xbdc16640e79aa6 0x99e17f826682df 0x296a166c2f705e5 0x36472442f382c2) (w 0xc0e0038bba8603 0x412118c0070461 0x3b14111410580ba 0xe362c28c108447))) (q (q (w 0xe3e31086231c85 0xaa61b185890551 0x1e121c8cab11271 0x1d6a1c9c50d0586) (w 0x1c1426983959b92 0x1d6a1cbc0dd1c8e 0x2c441ccc72d0836 0x6dc01f80eb028a)) (q (w 0x172c543849d0ace 0x24e42c08531127a 0x15743cb8559087e 0x1cbc6ea8713072e) (w 0xe5e3028beb128e 0x115c02682771bfd 0xc3c404841d03e6 0x241c4d183a70eb6))))) (q (q (q (q (w 0xf439681eb0732 0xf6389843f1622 0x8141d687f700cd 0x18bc48389a30622) (w 0x1c1458881731d52 0x169c2df83950d1a 0x391c269850f015a 0xf42ae85550172)) (q (w 0x37543898605072e 0x1c8440f88a30e5e 0x1d5c49b403d97d6 0x1c8401e894100cf) (w 0x2b60648ada807b 0x24da064c7e317e1 0x31d404f41eb8ea2 0x2ef40414277956e))) (q (q (w 0x152c5008ce8861f 0x2b7c19c43978a9a 0x3a1c0d4816a8673 0xe640d4838a8733) (w 0xfb41f7800c8733 0x34b424280d88737 0x61a1d2c10f04ba 0x15dc2b8810d0212)) (q (w 0xe961b183a48213 0xee62f885ed0019 0xefe2f485eb0019 0x45419b86210cad) (w 0x17dc0f74337957e 0xf061a6812c83df 0xb1e31d82c70c6d 0x4521e6c5eb1169)))) (q (q (q (w 0x31c4ba43cf8c42 0x1af426343dd91c2 0x16c4293860e87d7 0x48430843f18b86) (w 0x2532090c5c1084a 0x172c15843f388d2 0xb0c4fc42b18b82 0xfd637c86ff0536)) (q (w 0x285a1fec661154d 0x1464006440382ca 0x100c46f85a70b56 0xbd617a89ac8807) (w 0x10164cb86b31329 0x103631086230105 0x234044809f0235 0xfe41fb800c8237))) (q (q (w 0xaac343440f873a 0x37438284b08557 0x100a20ac5590aaa 0x10860b385ab1782) (w 0x26b2188c5490621 0x3024227442d8cc2 0x65c627442f88e6 0x134c3fe44338ed6)) (q (w 0x23b221ac3e71cf6 0xda41b58903017a 0x233c44780b9064e 0x14f413b40bd83e6) (w 0x5c312810309b6 0x9de3bc8d3105e2 0x371c49a80ed0eb9 0xd5462285ab09ee)))))) (q (q (q (q (q (w 0x10e613181f3023e 0x32ec1e1870505e1 0x924409843911da 0x1cb40f988cf111e) (w 0xf144c080bd0a9a 0x23b41e089348873 0x11c0018e770c1a 0x9dc21c890307ea)) (q (w 0x233c424854d04c6 0x260405e81f3134a 0x21243be8773078a 0x247421f862f119e) (w 0x26042238ab1048a 0x136c72340bd8c5a 0x1bc3ff813f17fa 0xc7c4a583071a16))) (q (q (w 0xda4001878f064e 0x91405e82011206 0x26e431781f30c5a 0x24744af83c5136e) (w 0xc9c0708a74817b 0x1cb4016836905ea 0xa6c10086fb1206 0x371209fc3c503e6)) (q (w 0x3b4020427785ee 0x113c29883f51026 0x4fc476877d0f92 0x223c19380b901be) (w 0x24d42a388cf1092 0x1060f983c504ee 0xcc4227824b0ec5 0x204c3be80ed0f92)))) (q (q (q (w 0xdac48188ed0402 0x223c020834306d2 0x24d42a388cf1092 0x1060f983c504ee) (w 0x276451e81b10231 0x4643e9898e8233 0x20c476836915ce 0x34c44b88cd5063e)) (q (w 0x10a4220842b060e 0x2f413b89350082 0x257c4d2891d078a 0x26e431781f30c5a) (w 0x28f44d64041936e 0x324c1e585d5131e 0x4b407581bb0c16 0x25c4424888f0252))) (q (q (w 0x23b2041c3530a62 0x157405c808317ea 0x1f2421f8547089e 0x25c442488cf0efa) (w 0x36a423940838a62 0x2f62b2856701f2 0x5546c180f7033d 0x18ec3c2878d0452)) (q (w 0x3de3d785d51646 0x12447683530259 0x26b433084810976 0x2f44c7847101ee) (w 0x15342d786070c1a 0x260422385331052 0x1dcc4b880470106 0x1494298852b0fae))))) (q (q (q (q (w 0xfd455e877d13f6 0x80c0fe82051206 0x233c424888f0082 0x18b421f862f134a) (w 0xcc2020c9b9136e 0x1d946e3893501da 0x7dc1aa824b123a 0x1ec3df82e31636)) (q (w 0x65c1618ac91686 0x1fdc30a86ff04e2 0x13b422284e7184a 0x223c020805d09c6) (w 0x257c4d288cf1092 0x26e431781f30c5a 0x91c1934041936e 0x24741e2804786d6))) (q (q (w 0x1ec3df82e31636 0x6f40dc827111da 0x233c44786150c1e 0xb0c02c862f03e6) (w 0x1f2041c6f90dfe 0x1f61e2827714ea 0x263c3dc85cd0725 0x38c101858105c6)) (q (w 0x16fc2aa807d123a 0x16e4309899b1302 0xb0c04181790b66 0x233c44786ff0df2) (w 0x18b421f862f03e6 0x5cc02c89b9136e 0xf2c05180048107 0x22744c788a503fa)))) (q (q (q (w 0x1f463c8591123a 0x266c4c0855d0aaa 0x223c30385b30b72 0x10fc0f989b91092) (w 0x14c44b8817300b6 0x392c4764005936e 0x155422e85910b7e 0x17543e640a39336)) (q (w 0x1844217844f0372 0x263c5f380250796 0x16c4d288cf111e 0x26040518c790b42) (w 0xc2c4b8843f134a 0x16e467888f181e 0x12c25c8b250981 0x12e5d7831f06d2))) (q (q (w 0x11c47680c51301 0x12a051c95f078a 0x1f45f3404b8afe 0x18442df80a30096) (w 0xf1402388ed037a 0x25c4002805b123a 0x20c29285310a56 0x7cc21f804102e6)) (q (w 0x257c4d2862f0c5a 0x257a002c9b9136e 0x106002868d11a2 0x43c6fe8bfd009d) (w 0x152c476898f0c56 0x266c1318ccf084a 0x3ac48e88cf1092 0xe1c03240479302))))))) (q (q (q (q (q (q (w 0x24d46fe8c3519da 0x12e48e88cf1092 0x189426d87d50605 0x16c7598b0680b7) (w 0x1f66428ce680b7 0x223c500805b03ae 0x10fc4c088cf1092 0x18e415f86fc80b7)) (q (w 0x173461984730d7a 0x159c2e485690c0e 0x23b43ec810f131e 0x15240ae85b9183a) (w 0x18ac223804b00b6 0x1a344678849111e 0x25c434789b30d32 0x11c4c080eb123a))) (q (q (w 0x9ca025c9b70d36 0x8bc2b4846d085a 0x3ac0878eb3131e 0xfac21d405b8092) (w 0x8ac6c183d513f2 0x24d41988ced1966 0xc344fa878300b6 0x1ec41ba854f0182)) (q (w 0x95c47681390f02 0x152c0ae85b9183a 0x7cc10181fd1206 0x11c2d0804b0c62) (w 0x233c424888f1302 0x26cc34c869b0d1a 0x24744b889b70d1e 0x134c2d5404781d6)))) (q (q (q (w 0x31e44c784251336 0xf244048b2908ae 0x3ac023872d1b3a 0x1a344dc895f134a) (w 0x26dc002868f1366 0x88a020c9710082 0x772023c12f01de 0x18ac1d6822104f2)) (q (w 0x12e2a580e5072e 0x3437b81c301e1 0x98c2d78b990f06 0xaf405f89ad0096) (w 0x1f1405c8b8b0f0a 0x4e43c0861917ee 0x223c4c780cb190a 0x1a344d288cf1092))) (q (q (w 0x1a3c4d986990d36 0x24d46fe811f1302 0x326430c404b923a 0x1bdc02dc3750092) (w 0x16c4814083923a 0x162404180650406 0x233c4248dfd0096 0x12e4c0891d0d32)) (q (w 0x344e3851d1821 0x387c538837b0386 0x16e1b0858919ee 0x98c5068dbd1805) (w 0x2e6411189ac8107 0x18442238be70b9a 0x233c4248a010a96 0x26944c78b8b190a))))) (q (q (q (q (w 0x95c06c833a8147 0x2f61b0839b04c6 0x7743c282790f15 0x18ac2e085cd0b92) (w 0x2f42a58583072e 0x223c1cd833f0426 0x47c34789b30d1a 0x321402f813906c2)) (q (w 0x1a6c46786991302 0x28a02fc849136e 0x233c42485830866 0x20c4d2898f190a) (w 0x10402d898f00be 0x1a6c34689a50922 0x1434789b30d32 0x47c48e8981136e))) (q (q (w 0x152a02dc95f06c2 0x127410180430de6 0x25c412285311462 0x233c424811f00b6) (w 0x26dc002869b134a 0x2b3202dc91d1302 0x16c476815d06a6 0x233c424888f123a)) (q (w 0x260400289b9136e 0x14346895f11a2 0x1244020804a80b7 0x144af89b9136e) (w 0x29fc4b8404180b6 0x30743b880430082 0x14318869b0406 0x2124063854911da)))) (q (q (q (w 0x26044d289b7119e 0x9142a7404b923a 0x574476405b9302 0x212444780050082) (w 0x2474025805b119e 0x1064dc89b71302 0x1cb4025c68d0009 0x1064af8041078a)) (q (w 0x16e29585c30c1d 0xae01586050081 0x156a02fc1651425 0x152a041c453113a) (w 0xea203eca0100fa 0x28e17b88a90b36 0xbba05ec00710ed 0x2a8411840e389b6))) (q (q (w 0xc1426d823081cb 0x17c00640ed85de 0x39426984d90766 0xe8a02fc0ed086a) (w 0x1c3c34084d30766 0x394312862702ce 0xda43c7405f80be 0x3426b868281cb)) (q (w 0x191411e823f01a2 0x351419e40ed8c3e 0x229a077c61f0cae 0x1bfc46340f1878a) (w 0x26455888ab0cb2 0x37c45785bb012e 0x1a404a812d1126 0x2e461b80930492)))))) (q (q (q (q (q (w 0x1964630865681ef 0x187c04980990d9a 0x27bc39088ce81f3 0xbe418388a308f6) (w 0x4be07883248233 0x3dc07c866f0232 0x95461b821303e6 0x92404b809300d2)) (q (w 0x1d4445340698e26 0x1a407cc8cb01ef 0x3bc3218c5880d3 0x1c14517884d01da) (w 0x37041e182f7063e 0x224c44f889b078a 0xd541a58351114e 0x1a41a1861f0492))) (q (q (w 0x3b63ab88a680d3 0x328a034c06901f1 0x95208cc8cb06a2 0x25c0498ca5112a) (w 0x32fc46380690c3e 0x227c446889a80d3 0x187c034834b06a2 0x3c418f406981f2)) (q (w 0xdac453413f8686 0x4b444980f1063e 0x4bc05c8093012a 0x1a418c412f827e) (w 0x4bc08cc89b0232 0x55638e88ce825f 0x231a0cbc5af0a99 0x4bc0f98cbf166e)))) (q (q (q (w 0x14403a806918f6 0x14c03c805500ee 0x226c17b889e825f 0x15520cfc3510696) (w 0xbe417841b988a6 0x1a608c812f00d2 0x229a08cc7211145 0x22c2097c8cf0e8e)) (q (w 0x3ac09541bd85ee 0xbdc1e28dc48257 0x2e4096889283af 0x25418f832506b6) (w 0x227c17b8c3703e6 0x25c0498255043e 0x14402a8069158e 0x1d403b805300f2))) (q (q (w 0x3c6651889b01e2 0x3442096c6b91949 0x77c09f41dd85fe 0x1a412488a90146) (w 0xd4444d819f0686 0xd54449834b113e 0x3c607b88cb01e2 0x154034812d158d)) (q (w 0x1dc029807900a2 0x231a034c12f00ea 0x1a645380690eb2 0x1a445d85cb0c25) (w 0x22cc09780950132 0x6e406c406981e2 0x3de44280d881e3 0x29b4230866115a1))))) (q (q (q (q (w 0x22fc11b861f0cae 0x26435986b91186 0x1abc03488970126 0x8c396413f994a) (w 0x329435c88bf033f 0x227c1a4889b078a 0x231c3a388cf027e 0x229c03488970eaa)) (q (w 0x264225849c83ef 0x172c11642018126 0x1d54463421f8b82 0x1d5409f88c68443) (w 0x2ffa09fc747119e 0xab4035421f843e 0x4fe09f88a68447 0x233a115c15b00e5))) (q (q (w 0x1d543a388c7025a 0x1d240aa412d914e 0x22fc33082d718f6 0x1d40348897025a) (w 0x1e402a807700a2 0x1a3c37f415580a6 0x14c328861f18f6 0x1d402a80510132)) (q (w 0x198404b807900ee 0x1a444b812d117e 0x1443578ca480a3 0x462028c155118e) (w 0x1b4c0e088cf05e6 0x1abc65288c705b2 0x120430f86230c42 0x87c4598a391a6a)))) (q (q (q (w 0x4b445f80511176 0x15ea028c069112e 0x11842b885810256 0x264100849b115e) (w 0x22ac0fb8093012a 0x2ffc2df88b300a2 0x3b445d4051843e 0x29bc097405180a2)) (q (w 0x22ca029c0510426 0x1d146b788bb043e 0x7dc59080510e7e 0x8d4109813f113e) (w 0x1560288069112e 0x4fc44f8a9500a1 0x154467873303ee 0x32943578053117e))) (q (q (w 0x14607c88a70442 0x83a029c2251411 0x156044808b081e 0x5840ab84d100e5) (w 0x582034c28f050e 0xffc1cf8bb3174a 0x2b7c1c7832080eb 0x8dc6a083591a7a)) (q (w 0xb6c00f407785ee 0x218a00fc2650816 0x1d4443340798e42 0x2562f4838c8127) (w 0xcc204bc49118c9 0x2f444740998062 0x3b638f8876817b 0x15ac21285cb0179)))))))) (q (q (q (q (q (q (q (w 0x42205ec031006a 0x3e633084810b12 0x221a084c74710cd 0x21fc32d866118ca) (w 0xd424c41199d8a 0xcc04c4035805e 0x4ae1f288668133 0x5bc42982190251)) (q (w 0x94c0f980310256 0x26442f802f0066 0x1e6084888f00f2 0x1e603c8c6b10b5) (w 0x216c43382a701d9 0xd541a8885f10a6 0x3b1443f80790696 0x42444780931116))) (q (q (w 0xd4435407982fa 0x3b1443f817d01f2 0x26603c885710de 0x4dc12e8ab9079d) (w 0x3b6240866106be 0x21ac076849510bd 0xcc018817d006a 0x1e442b8ec510fe)) (q (w 0x24c445809910a6 0x1de201ac86710de 0xa6203ccbab109a 0xc406f80999b82) (w 0x37e43380350066 0x219c01980310131 0x26405c81288133 0xbc01880df10a6)))) (q (q (q (w 0x26605e88728063 0x221c04b886b01da 0x219c762887f0eaa 0x25c6348856812f) (w 0x216c1528033005e 0xf1403b402f8062 0xd341a9885f10b6 0x24c4458ec510fe)) (q (w 0xb4396403190ce 0x219c762887f078a 0xe9404c402d806a 0xb442d834910be) (w 0x21fc08c803110a6 0xb6049888b1d8a 0x214c42d835d10bd 0x215c1aa83510696))) (q (q (w 0x24c445802f005a 0x21ea016c867006a 0xb6433802d0eae 0x762017c7271295) (w 0xbe455180db14ea 0xc61b583c502c6 0xbec183818f014d 0x91c551832705f2)) (q (w 0x1d541e2836b0082 0xac1238aa28067 0x1d5401982f105f2 0x1c4c001836b134a) (w 0xc43ab871d0057 0x25144238cba8067 0xf1401580330e42 0x29d2015c0310eae))))) (q (q (q (q (w 0xc01583c50786 0xb2c16a400396b2 0xe3a380028057 0xdc2018c2dd010d) (w 0x902019c6610c3e 0x180415c8089002e 0x11201ac68b0a32 0x254201ac0350e16)) (q (w 0x282a020c9550562 0x1441f1407780a2 0x1444fd4087805a 0x25e02887808127) (w 0x1ea04cc0510ed5 0x1e1203dc02d00a2 0x2d0a053c051005a 0x273205ec02d00a2))) (q (q (w 0x1d9a06dc02d00a2 0xb464940df805a 0x4260168ac881db 0x2b2a08cc0511839) (w 0x144414412b80a2 0x14467a412d805a 0x4de02887f0825f 0x37d209fc05113f1)) (q (w 0x144058415580a2 0xb402880368163 0x55e02887a8806f 0x5be028802d07b1) (w 0x502032c05100c9 0x9420a0c02d00a2 0xb400e417d80a2 0x144027401d80a2)))) (q (q (q (w 0x7060168312809f 0x7de01680511c25 0x57209cc0510271 0x4120aec02d00a2) (w 0x144546410580a2 0xb41cb4201805a 0x1445fb420f80a2 0x11e02880468433)) (q (w 0xb6016805100f9 0x24ca028c71f0429 0x1f64788901068a 0x26c448b8349125d) (w 0x341fc8496843f 0xe6c544422185fe 0x90a116c08d06be 0x1cfc1a083590c96))) (q (q (w 0x31e2117c88d1806 0x6c4059423188ae 0x8f606e818c8167 0x1f52122c4010521) (w 0x3a0c38242478c42 0x94e1b78d7a84a3 0x2f6a12ac5f714ed 0x45468742578556)) (q (w 0x290c114425d81b2 0x22404f40bd817a 0xbe42114229811a 0x7960f282ee84c7) (w 0x862132c75112a5 0x69c0a642778326 0xe65f08039013e 0x9e613982af04e9)))))) (q (q (q (q (q (w 0x6860d081a90299 0x67a08ec3750239 0x37408e419f878a 0x189c06985588523) (w 0x7b434442998c4a 0x202422a84f501a6 0xa6439685550ab2 0x58a0f6c58104a2)) (q (w 0x367401e42998e8e 0x9a44c687cf0d1a 0x1d1c3a887570eaa 0x1ae43ab866b0d72) (w 0xb140cc82008537 0xd9439b80770403 0x159c3908a3b14de 0xa6c6c68963104e))) (q (q (w 0x9da14dc7570d72 0x9de2b3829f184a 0x1b0408481930acd 0x2a1c0bc85d904ee) (w 0x36b44c385311612 0xa6c41c899d12d2 0x9de0f6811f0eae 0xa6e4c5834f1341)) (q (w 0x1c1402f82c10729 0x10fc4cd855d01ba 0x26b44c78b47004e 0xa6c13b89a512e2) (w 0x1d5c3a8875503da 0x1e6c70f42778e8e 0x17c1e3841d0836 0x7e4002868d0e5a)))) (q (q (q (w 0x1d443a387570eaa 0xa64025806280bf 0x1d5c3a8875500be 0x12e13b804d0e8e) (w 0xf1c20e841b0f35 0x1d5401e8e3680bf 0x100a13bc04b0ea2 0x29d40af8ccd01c6)) (q (w 0x1a3438f837881c7 0x38c3a387511b3a 0x1d5c0258277076a 0x104c03c404b8eaa) (w 0x1a945ee80e10076 0x1d546ce82f90e0a 0xee3a387570ea2 0x27203cc8d10095))) (q (q (w 0x1c1404ec68d01c2 0x90a025c04b00f2 0xb44022407983be 0x3860d988bc808b) (w 0x2d52071c61f16d1 0x22440f741df913a 0x5260db814884ef 0x53200ac01502ed)) (q (w 0x239a0bbc1c50216 0x1efa0e2c917018e 0xb0c2e382e300f6 0x14bc2d886ff0c1e) (w 0x1741f88c250d32 0x1ee17b8a0280bb 0x108214cc29f0125 0x1ca10ec21d05de))))) (q (q (q (q (w 0x15542ac845701ae 0x9c45c486f881af 0x37c3d14271866a 0xa8c275809281bf) (w 0x36a14dc6fd0df6 0xa6c37e86370a06 0x4ae07d812a8537 0x8aa042c3e70109)) (q (w 0x1a400684cd02a6 0x32034c28d050e 0x54e16d81b30a42 0x34a115cb0b11f1) (w 0x31143bc42a5882a 0xaae1ad8a2b054f 0x18dc2b586bb02f9 0x35a0bec46308d2))) (q (q (w 0x105422c40d78372 0x1bc2c780dd0abe 0x6640ce85668373 0xabe3ab8952833b) (w 0xd5c0ee81bd0419 0x7763a3899a837b 0x1a34406420d8e3a 0x2fac3c781f30c5e)) (q (w 0x8ac1b487471336 0x1d544cb89930d72 0x8ae49487471336 0x266c38882f903f5) (w 0x26543a3822b0c3e 0x29bc4c9422b841a 0x8ac0de821300f6 0x1d544cb87471336)))) (q (q (q (w 0xda0dec20d132a 0x2fac0ee4037817e 0x57408c8d7883bb 0x80c102854b093a) (w 0x112c2988a310c5a 0x8ae3a381d8841b 0x309a158c5bf0ae1 0x15c451a81b105fe)) (q (w 0x5ec1e881cf05de 0x6f40f6857f0562 0x7743a3899b0eaa 0x73e11586350096) (w 0x159c03b820102f5 0x260c5f3846d0d42 0x18e431b8461039e 0x1ae41c182af1062))) (q (q (w 0x1d544cb87471336 0xb1406d407783ba 0x674043863902aa 0xe0c0de89111062) (w 0xabc4c8819103ba 0x21e03b89751306 0x1d1c4cd8be702f5 0x1d541578997010e)) (q (w 0x182c2a886f8810f 0xf741a981270c12 0x15ec2c480eb11c2 0x29cc4b284610ae2) (w 0x9944cc8831041a 0x1ae44ba82af1322 0x49e4cd89970b7e 0x2c2c61a813f0535))))))) (q (q (q (q (q (q (w 0x238467d892907be 0x25c3e283ad0246 0x32141628df1184a 0x1ae4093817b0c72) (w 0x244441887471336 0x21c0ee8383037a 0x9944cc8755132e 0x1dc4ba82af1322)) (q (w 0x21454a82dc80ef 0x22e2043c61f07a2 0xe7c1ce8161051a 0x367204bcbb305de) (w 0x6a41d081278cf2 0x84c32b80310d9a 0x187c2bd80eb0662 0x121404b40318692))) (q (q (w 0xd240438031090e 0x26640de8911055e 0xed403b899304ca 0xc407189288063) (w 0x26445f4872f0b7e 0x58603b8993055e 0x36408b8d451aa1 0xb741cd85050656)) (q (w 0x7ea0bdc61f046e 0x7643a3899b02c2 0x175c5f541618e8e 0xaa0c8c0771326) (w 0x2652015c4270eaa 0x1bdc49f871d01c6 0x6f43a3899b0322 0x6a615780771326)))) (q (q (q (w 0x1c8449f803103b1 0x1d1c4cd81a91252 0x3b410c86128063 0x1afc57781088353) (w 0x335c07686130df2 0x1cb453a868d02e6 0x20c44cb871d132a 0x294390893f076a)) (q (w 0xc44c182af1322 0x5843a3899b06ce 0x244413289990692 0xc64948755037a) (w 0x23e4076c203009d 0x20c45f583830bae 0x264c01887471336 0x73e0de891100ee))) (q (q (w 0x73c1a8819111f1 0x24443a3899b0062 0xc61328999037a 0x17ea0c8cc850b05) (w 0xc415785610e8e 0x259468e8682839f 0x180401985210a32 0x76630f82af1322)) (q (w 0x195c18e82611895 0x25c09381dd890a 0xabc04581a719fa 0xed4043861f0de2) (w 0x5ec494834902c6 0x6f4488871d132a 0x1d1c13289991336 0x260c03b89930062))))) (q (q (q (q (w 0x1c744ca81d9039e 0x264c01887471336 0x286c543412780ee 0x3a7c4b280a104be) (w 0x180469f8033030e 0x1bc4157899104ca 0x28603b89930c3e 0x22c0d381dd012d)) (q (w 0xed40438bb30142 0x24a41a48721127e 0x1abc202861f02f6 0x26640de8911024e) (w 0x1d1c4cd816104ca 0x264c01881cf1306 0x19ba043c6f100ee 0x1214329837d1876))) (q (q (w 0x25c40888990056 0x69c0d8852919fa 0xed404583e9035a 0x1d1c4cd86f103f6) (w 0x187c01881cf1306 0x23e41328ca7132a 0x264c0de8911010e 0x2da401a402b80ee)) (q (w 0x180424385211d3e 0x329c4ca861f0056 0xabc04388f903f6 0x1d1c4cd81bd1222) (w 0x264c01881cf1306 0x1d544cb402b80ee 0x2345e1402b8056 0xabc01887470056)))) (q (q (q (w 0xc623e800c8057 0xb3453583990675 0xd617c835b07f6 0xd02015c02b12a5) (w 0x188417981151772 0xbfc5b48a030c46 0x1dc42988e9c80ef 0x2b3c1018119026e)) (q (w 0x112c5188a0f0546 0x21e6428bf31562 0x26e204bc2a50ab1 0x7ac4a440a1842a) (w 0x146028802a8233 0x452093c3b7028d 0x51e17f8ba515f6 0x1d040288afb0439))) (q (q (w 0x253c2d7895480a3 0x146028831882c3 0x58e4a884e911b5 0x35320c3c1e104fd) (w 0x2cc2bb405180a2 0x44c17e40b38ae2 0x69e003802a8227 0x1fa007c00f12d9)) (q (w 0x198c0c2407f8496 0x7bc39e8bb4830b 0x15742bf8b548363 0x14433441bd8ab2) (w 0x766028866e839f 0x26aa0f0c0510ccd 0x14447541eb80a2 0x856028891a83f7)))))) (q (q (q (q (q (w 0x167a10ec05112fd 0x1444c6422b80a2 0x97e028859c8497 0x26d2130c05112dd) (w 0x144499426580a2 0xa6e02889b084ff 0x2572151c0510eb5 0x14442242a580a2)) (q (w 0xac60288900855f 0x165a15cc0510701 0x14457642bd80a2 0xb0e0288d9c8583) (w 0x21e216ac0511c15 0x1440fc42d780a2 0x16028800483f3 0x1f20acc05102b1))) (q (q (w 0x1446f7407d80a2 0x146028821e85b3 0x38b210fc1150681 0x1c8408c42dd821e) (w 0x1c84704873685c7 0x8fc310821e85e7 0xa6a10fc70f0c46 0xd8c19e423f8e3a)) (q (w 0x10dc34542f5821e 0xb4c16d870f01b2 0xefc1198e2d05ea 0xb4e087838d1076) (w 0xff413c8cff1725 0xcea16dc23701ce 0x1a7c0e5800d07f2 0x2ccc64741cb85fe)))) (q (q (q (w 0x61425f808b08c2 0x6d20c2c0490cc6 0x6dc0858ae30342 0x149429c8613001a) (w 0x254401c8041030a 0x1243a989550552 0x72a01cc6630122 0x1c741fc89591806)) (q (w 0x1c7c0158721126e 0x42c044834312be 0x1d0c16c835311b6 0x6162d6802a8123) (w 0x12146a881530af5 0x34b419f870f01b2 0xee400c4153846e 0x8cc087857b1ade))) (q (q (w 0x131200ccbed05b2 0x8420d0c1b30a3a 0x198469682db05d2 0x159c4a841b581ce) (w 0xaa40e5c0eb0082 0x9cc13c81e28423 0xb645f682110092 0x24241a988db0686)) (q (w 0x246048890883c7 0xfe4108c2f312bd 0x9ce16c83d1048a 0x9e631a8c2f0c71) (w 0xbfc16dc2b5126d 0x244139833b05d3 0xaa402086350686 0x1314484835311b6))))) (q (q (q (q (w 0x78c5f682d90466 0x6040c484028123 0x2e4015814503a2 0x10fc2a5854f02c2) (w 0x24dc23082ff0976 0x253c02082b50aca 0xd0c0458c8f0b22 0x236c15489510092)) (q (w 0x2fb416c853906a6 0x5420c0c0911212 0x257c003802b02c2 0x16444a7818104f2) (w 0xd0c048808b191e 0xaa44a8804912aa 0x2fb416c835311b6 0x72c0f182131212))) (q (q (w 0x24241a988db0552 0x642048cbed05b2 0x2554411894f02c2 0x1644078832e82a3) (w 0x37c42b380eb02a2 0x7e4331802b12b6 0x1244a880410122 0x2fb416c83430552)) (q (w 0x18d4484835311b6 0x1aec0c981088123 0x2a2c63f8a870d7a 0x25544a88041171e) (w 0x1fdc35e829882a3 0x10c233849d0212 0x3343cf87a10ee6 0x1c10840438a62)))) (q (q (q (w 0x58417a802b05fe 0x236c16c8a9f0032 0x10c0ca81510c6a 0xd4c4118b0902f2) (w 0x256c5438bed0492 0x2424048894d12aa 0x2d3c0b081848087 0x2c040a285810ada)) (q (w 0x11843bd849b007e 0x2a1c58481b70086 0x14c431a8bed0686 0x256c0a8810f12aa) (w 0xd4c46d8091129a 0xaa021c2d91212 0x30c4a741818b4a 0x10c2df8c130af6))) (q (q (w 0xb644ad8151021e 0x2444a6835311b6 0x602021c90912aa 0x25543a1895f0b8a) (w 0x43c2bd877b0086 0x10416c835311b6 0x24431a85bf1212 0x1c7c0d7802a8187)) (q (w 0x1c744ac869f1542 0x10c3a1895f05b6 0x32bc0d082f48087 0x123416d82ff10fa) (w 0xd0c3bd80430a3a 0xd4c46d8bed05b2 0x10e48480910c6a 0x38665780e105e9))))))))) (q (q (q (q (q (q (q (q (w 0x30c0488aad1299 0xb6400c82f48123 0x24241a988db17da 0x10c048895105d2) (w 0x43c0a9401985b2 0x34b417f8e528087 0x3514285856a8123 0x256404880eb0216)) (q (w 0x10c4a882370e3a 0x30e45682da8123 0x10c020809112be 0x236c00c8957046e) (w 0xb641a1890906a6 0x1240da401997da 0x8dc0614091846e 0x118404781028187))) (q (q (w 0x35145b58b6d0056 0x2e4c19f80d901d6 0x254411b8383003e 0x120c5168eb2803f) (w 0x3bc6c58b8d1952 0xbfc561887d1a5a 0x30c11b801f126e 0xd4c46d80430922)) (q (w 0x30c4af88550686 0xd0c16c8bed1212 0x2564081802a803f 0x34b406c871d0e3e) (w 0x7c08582eb0366 0x236c061895f046e 0xb645f6890906a6 0x5dc048401f8686)))) (q (q (q (w 0x2532047c0490b26 0xb641a1808f003e 0xd4c46d801917da 0x1c8c015401f9212) (w 0x23e4ac8855000e 0x257a048cc2f0c6d 0x255c04880c38e8a 0x3be08382b08123)) (q (w 0x872081cdfd0141 0x3ab413041079d56 0x546140824a8217 0x1a20a9ca3f055d) (w 0xd8c0214069851e 0x5de30f871a8087 0x103a0c4c58d04f9 0x18846a8419185fe))) (q (q (w 0x6be2c882908343 0x152010c02102ad 0xd6c051405581aa 0x356215842e8147) (w 0x4aa003c0070069 0x18840ee403581fa 0x4ae3788eb481fb 0xaa02bc0570209)) (q (w 0x136c015410589a6 0x6ce265802a82af 0xaa0dac5ed0055 0x178401541cb89b2) (w 0x7762f1802a83a3 0xaa0f1c5e70055 0x59401541f98be2 0x57e0af802a82cb))))) (q (q (q (q (w 0xaa108c5a30055 0x59c015421d89aa 0x9ce2d3802a82cf 0x5b2015c5ab0055) (w 0x168426e416d8b42 0x9f62d084e084f3 0x5c20b5c5a102d5 0x16841c541718b42)) (q (w 0x4e2d080128503 0x64202bc05900ad 0x14ec29b824f1a2a 0x1662c980490972) (w 0x93e2a7830d0c61 0x18e41098059087e 0x24dc3a2895f185e 0x255c230894f056a))) (q (q (w 0x236c1a18bed003e 0xb6400c890906a6 0x1c74128895880b3 0x1d1468a895f0e5a) (w 0x6242c982b5126e 0x2fb4024801908c2 0x164484835311b6 0x6261df838c80b3)) (q (w 0x7c00c80590121 0x2a2c35c80c280b3 0x256c46d818912a2 0x3fc134895e8123) (w 0x256c0478aad0b7e 0x255c02c894d0122 0x6416c8353003e 0x91442a40c39212)))) (q (q (q (w 0x30c4a882dd05a6 0xb6400c8091011a 0x24241a988db17da 0x1644a6801f12ae) (w 0xa541f9895080b3 0x2c2048c4611076 0x18ec16380bd0002 0x2ab45a085d90336)) (q (w 0xb044de874912be 0xd4c46d80590122 0x2fb400f89571212 0xe2000c01905b2) (w 0xd0c000894d0b26 0x24241a988db00b2 0x6416c8bed003e 0x256439181d08003))) (q (q (w 0x44a882d3071a 0xb645f6835311b6 0x35a000c9090032 0x15fc57d8d151cba) (w 0x1d1c484401f8462 0x1a9428c82788073 0x904342868b002e 0x2c0064045808a)) (q (w 0x9dc65c873f17a2 0x166645895a8017 0x9dc24383370af5 0x94a048c2450dc6) (w 0x95c16780a301a2 0x15d423e85170456 0x1c4431281150af6 0x91459f82f718fa)))))) (q (q (q (q (q (w 0x28e3a281ef0e7e 0x1bc0ea80130225 0x189c0f3868904f2 0x1e412182ab002e) (w 0x7fc08b833b06b2 0x1b7c17e873b0052 0x1d1c17b81a70146 0x1b416740138e8a)) (q (w 0xfec39d851702da 0x8bc2bd81ab048a 0x31f41878115016e 0xbdc0d38013174a) (w 0xc6c05b401383de 0x9e4037816d0e5a 0xd041688bab0d0e 0x1c44312811504ba))) (q (q (w 0xbdc0d386e11c9a 0x100469c8089011a 0x51412d8078802f 0x2e40758e17067a) (w 0xd6c17b854d0ace 0x6d40b3822080f3 0x1dc311821f0c42 0x1644530407796d2)) (q (w 0x188c31080d28113 0x28e11f80a0811b 0x2c60c08e3d0055 0x3205bc5b90189) (w 0x213205ec1f9036a 0x3114190832506b2 0x30e1dd8bab1456 0x311417288df030d)))) (q (q (q (w 0x2e048800a818b 0x45433f81ef0af5 0x10dc643409181b2 0x3fe1a381fa81a3) (w 0x10f2089c2370655 0x9ca08ac621090a 0x365401e411782ce 0xc2c1a880ee82db)) (q (w 0x11e2e080468313 0x159a0cdcae90055 0x6ae2b080eb0612 0x6ac1a482250acd) (w 0x6ae2b0860501d6 0x52c5a78ae90309 0x124173879b0966 0x150c006809f00e2))) (q (q (w 0x641a185610a82 0x143c0d5807d0aae 0x27e08385250c0a 0x184c0db81c90309) (w 0x2ba40d381030b96 0x1240e4c1070686 0x143c0d5807d0aae 0x27c28985250c0a)) (q (w 0x172c0a48a8683ab 0x69c0c28103169e 0x75415e810b15d2 0x15840d5809f0a26) (w 0x41c10385570686 0x27e302850f0a4a 0x3ac6c384250309 0x5262ab85610392))))) (q (q (q (q (w 0x1240a481ad0335 0x143c04f808b0a86 0x1f42ab86050a4a 0xc54084409f820e) (w 0x17642b381930432 0x14c463f8a87151e 0xaa0a4c82d0b96 0xcc496419b82be)) (q (w 0x6ae3ab82d88067 0x318a0e4c74705b1 0x143c25c41d58de2 0x53c5a7802b1556) (w 0xb140d441e78b12 0x8942b387370332 0x309423081e702a2 0x1ae46f88a7314de))) (q (q (w 0x206c1a1892d042e 0x5cc024890506a6 0x6bc0ea82070206 0x6ac49582d900fa) (w 0x6660e4827f0aae 0x3ac21f8bbf1441 0x2e7c23081e78976 0x3e40a88053013e)) (q (w 0x6bc08381990cc2 0x1f402482d90686 0x6ac49581c90206 0x66613f81d50aae) (w 0x41c04f81e7173d 0x54433080490686 0x3e40ea892b0206 0x9fc2ab81ab00fa)))) (q (q (q (w 0x22c52c409f8392 0xd0c04f8591167a 0x19840ea81ab0092 0x9fc2ab807d01f2) (w 0x22c23080528117 0x155c0d5807d01f2 0x1c74028405384fe 0x40c2ab82d903da)) (q (w 0x52045c27f0392 0x14440a7808b0bbe 0x12416c83430b12 0x66413f855700fa) (w 0x22e1008736802b 0x159c3908a6f0d42 0x1ae400a8151044a 0x7240818053125a))) (q (q (w 0x9fc0ea82070356 0x1c840458566802b 0x14ac01986b914de 0x1f438e861300a2) (w 0x81c49581c90206 0x540e181b703aa 0x6ac112815105b2 0x364a019c27f0aae)) (q (w 0x29ec2b8405383da 0x22e2ab85890a4a 0x249204fc24f1209 0xb64081809f00a6) (w 0x72413f85570066 0x118404584b880a7 0x1ae4029843f0c6e 0xcc07c8589125a))))))) (q (q (q (q (q (q (w 0x1f40248015036e 0x6ac49581c90206 0x9fc0ea82070aae 0x1c9c390821a802b) (w 0xb641da8033923e 0x1f63aa82d880a7 0x8f2045c1050301 0x1b040d4409f82be)) (q (w 0x1bfc37e869b0d32 0x5e40ca842705be 0x1cd45848a87036e 0x27c53a414f8a62) (w 0x6dc043891f124a 0x1c7c40d8a870e42 0x21c083409f8e3a 0x14404f822503da))) (q (q (w 0x155c40d82d90e3a 0x24ac0e4810300a6 0x42c03e8207120a 0x53a00ac27f002a) (w 0x1d5c00a405187a2 0x7740c0401585b2 0x27e0af827280a7 0x1442083c1cb0d05)) (q (w 0x436086810b8b12 0x63406781570055 0x2e0a067c15f0346 0xe4624414f8072) (w 0x544067890682a3 0x1c1400d81c7029e 0x2ec400a834905b2 0x53e00a83490072)))) (q (q (q (w 0x6c067c1c7019d 0x1c7c14d81190e0a 0x53c16c871d0e42 0x6e16c87470206) (w 0x40e006828b02ed 0x542ab80ff0429 0xe416140ff8036 0x241c07f80150692)) (q (w 0x6ac01c891d0e42 0x5600a834900fa 0x1f630f86db020d 0x16dc1d680990f85) (w 0x6b408141078b72 0x4145ef802b0302 0x2c54085410380fa 0xb52085c5890092))) (q (q (w 0x3fc3a387570586 0x43200ac01505b2 0x189434140ff8386 0x1d5400a410d82ae) (w 0x1a8c0b3401585b2 0x2cb2086c15f021a 0x404042800d02ca 0x1a22080c3af00fa)) (q (w 0x2d944974119820a 0x22940de414f8e3a 0x8740af8127022e 0x2f40c082730366) (w 0x9cc28c802a82a3 0x1564144812718ce 0xf9c209815104be 0x1572093c2c3010a))))) (q (q (q (q (w 0x49c01e41518712 0x1cbc15141278e5e 0x1bfc03f832c82ef 0x24bc4c4817d0c5e) (w 0x27944d7883d180e 0x6d428c819b14ea 0x2146be868d0036 0xf416183b507ca)) (q (w 0x1cbc2df87370e3a 0xf4438f8177024e 0x16f404c87e68037 0x2a1c58481790fc6) (w 0x2664d7883d13ca 0x18b42b287f701a9 0x12444ec80d59312 0xa5c31a879d0132))) (q (q (w 0x29d403986c3135e 0x1cdc38e803d02be 0x13dc34682730a8e 0x26638f81810e5a) (w 0x1c744c4857f0ae1 0xf20bcc4f701a2 0x6040bc8a7502be 0x5420bcc72d04e6)) (q (w 0xf20beca750306 0x16040938c671756 0xe2438385550aba 0x9cc0c081770812) (w 0x9cc0bc817d103a 0x1cb42df85cb0302 0x1fc31741278e3e 0x188c199407f865a)))) (q (q (q (w 0x1dc5b4839d0452 0xd0c03f892f05fe 0x1bfc0db82df084e 0x26bc6038635150e) (w 0x1a3438f8ceb13ca 0x4d203bc71d0e6e 0x1a940af819b02ae 0x5dc00d807714ea)) (q (w 0xf404c871f0e5a 0x21409a401b824e 0x57c0cd851902ae 0x1de3968a750d4a) (w 0x1fe01587070741 0x1e3c1ab8343029d 0x15741148c67030e 0x1cc04484570462))) (q (q (w 0x114c1234135855a 0x4d441082ef029f 0x1dc396807f0422 0x2140da80d4826b) (w 0x18d43ce8409026a 0x124403b8ceb135e 0x1c7404c803d0036 0x151c396868d024e)) (q (w 0xf200dc71f02ee 0x6e0bb801b076a 0x1c1430f83b50205 0x1be038806f14ea) (w 0x1cc2ac818b0e59 0x203411d40998d5a 0x1cb41d38721128a 0x60206ac7530d1a)))))) (q (q (q (q (q (w 0x15642ae861709ea 0x9cc27a8d5a8207 0x49e0818c670056 0x2e4209ac6bb1489) (w 0x103438841778e3e 0x7bc6b9896082f3 0x5f612a84c303e2 0x14a009c0170025)) (q (w 0x76c0d34017843a 0x1cb404e8a7480a7 0x17144c7409d811e 0x1c7c66841838b82) (w 0x255c35887ce832b 0x25344ac895b00b2 0x69402a828080b3 0x307c13941998506))) (q (q (w 0xeec16d41a58056 0x58c4aa409d813a 0x174c2b241639242 0x1c7c4b8898f08ca) (w 0x6b601e895e8357 0x9ca093c1271a29 0x66c0af83891ab6 0x215453a81ad0367)) (q (w 0x6d409381ac836b 0x10240ef41b5813a 0x6d60fa81b48393 0x6920eac753054a) (w 0x6542aa855918ce 0x6560ea858d013a 0x6b409382ef11bd 0x9cc0e581e3001a)))) (q (q (q (w 0x15642298c670056 0x7542c6809d0aaa 0x1b406b4195832a 0x75653a81a3034b) (w 0x62c1de88a501ad 0x6520c5cc6703aa 0x1cb20cac95f0e3e 0x34541778099198e)) (q (w 0x6560ca82a483ab 0x35431641df8ea6 0x155405c843f0e3a 0x77c2c780150576) (w 0x34a06ac95f013a 0x41408181e39542 0x1c1468a871f0207 0x163c0dc841514ea))) (q (q (w 0x79e1ed81808373 0x3540ef81b90079 0x6e417140d592be 0x3540ef80a1047e) (w 0x1c140b640d58ea6 0x36cc15d808901ba 0x36520b6c1df01aa 0x257a0dcc08904a2)) (q (w 0x7e6051816d82da 0x77c2c781b905c5 0x7e40b680a101aa 0x9cc1b68da081ab) (w 0xb8413c81d113b2 0x189c14286890d0a 0x1cc2c781b90e0a 0x114c06980dd0462))))) (q (q (q (q (w 0x3520b6cc9b18f2 0x5a06ac7450ea6 0x1546338c0d02d6 0x1cc15683a30322) (w 0x229412c401785fe 0x1c427e855d18ce 0x29d200bc2ff002e 0x64202ac1270366)) (q (w 0x2152038c72d0446 0x345439584550206 0x79c01581dd00e2 0x163c2aa80d50712) (w 0x2345b44103836a 0x94420a81e282d7 0x354081816b02ee 0x163c2aa83890576))) (q (q (w 0x7d40584103836a 0xaec2aa83890206 0x5a081c1b50b1e 0x49c02a872d0812) (w 0x7aa00bc0a10e3e 0x5c15d816b04d2 0x92c13280a104c2 0x40c05080d505c6)) (q (w 0x319c0ea4017813a 0x155422984570316 0x12fc5b881ce80ab 0x1874068813d0276) (w 0xacc29b81dd0302 0x2640388199056e 0x374069816b03aa 0x345439680550372)))) (q (q (q (w 0x114c22b855901e2 0x6b4038c58d0aaa 0xb5400b80d5013a 0x35400b809d00e2) (w 0x76404684b4802f 0x5b417840719502 0xfdc60880e100e2 0x299c06982390266)) (q (w 0x3641e68095001a 0x15f42aa89c70862 0x1d4c06a8017032a 0x5940bf40178e8a) (w 0x4140158071821a 0x16046338150811b 0x2560f382730302 0x1c42058c3890161))) (q (q (w 0x3452068cc7d01ee 0xa8c34f872d011a 0x257c38f801710aa 0x332069c95f1ca6) (w 0x248408f80fb01be 0x64c4a8882302c6 0x35634c875e819b 0x33206fc0170081)) (q (w 0x31fc0fe895701c6 0x10945568463150e 0x25344ad8959009e 0x281c52080df12a2) (w 0xe40d380190e46 0x34c3a18383013a 0x7c2066c2a5002e 0x35fc177814f09ae)))))))) (q (q (q (q (q (q (w 0x2b0402240e19406 0x38c36c861f13de 0x11608d81a701c2 0x2562070c27b01a5) (w 0x159423080cd008a 0x69c391801701be 0x14c069404581a6 0x348c2c881b880a7)) (q (w 0x7f405f803481e3 0xe0c078804f1242 0xe406689d3084a 0x3840d380df0aca) (w 0x27400b80191482 0xd602980d3008a 0x236c004805d008d 0x255c51b8df108da))) (q (q (w 0xcec121824906c6 0xfec1a0837f18fa 0x1594029803505fe 0x274c0d3842501d6) (w 0x2904070803901be 0x11404e80170032 0xd6152895101a6 0x2f8a005c2ff0015)) (q (w 0x84c11a833101d6 0x121418e81a103b2 0x76c50186d905de 0x643a181a71242) (w 0xd4005809d002e 0x44459f400b81a6 0xae4119809103de 0x51c5d28c030682)))) (q (q (q (w 0xfec5b482ff15f6 0x160457d8096808b 0x2462d98d0080a7 0x36c2e381bb150d) (w 0x248405f80910126 0x14c06a88db008a 0x16429881351be2 0x25344aa895b12ae)) (q (w 0x1aac01a8039034e 0x1d0c04e80170016 0x11e40f2400b81a6 0x9f40be82ef08a6) (w 0x15fc3a181a70132 0x7c1188d1504aa 0xa9406980350016 0x5e06881308017))) (q (q (w 0x3302005c00b05b5 0x3a00fc4f1188a 0x68a01ac62f1462 0x3454039811702be) (w 0x1160c0810502ae 0x14e70385db15c1 0x7202cc72100cd 0x774006401d8592)) (q (w 0x57c02288df0a52 0xbe44068a750d4e 0x4bc10740458776 0x13c05680c903fa) (w 0x11400089091be2 0x208c4a7895b0e3e 0xe0c42a86050016 0x24c09c8ad68003))))) (q (q (q (q (w 0xa92022c0db014e 0x39c19c40018002 0x19e30f8661046e 0x1d4c4af800100b1) (w 0x1662da8c828003 0xa8a048c153102d 0xafc73640938002 0x32140fe8045005a)) (q (w 0x173c2e88721009e 0x3a204bcdf114de 0x1a7c40640998b6e 0x27642a80931ca6) (w 0xb431681070621 0x32464281fd026e 0x25544848cd9009e 0x24c3788383129e))) (q (q (w 0x6404888550ce2 0xb6c0058001013a 0x72c0cd400192be 0xfe4143800d00e6) (w 0xbfc68a839f0746 0x1a7c038808d04ce 0x215404980011caa 0x215410480928003)) (q (w 0x24c42a869f011a 0x1c7c00080a105c6 0x1c63a2800192be 0xeec1fd80070185) (w 0x1e17b80010016 0x281a046c00b129d 0x1c40d380938b5e 0x280a04ec08d0002)))) (q (q (q (w 0x274c00040ad85f2 0x2fc08440c380e2 0x1844052895702ea 0x1044a880ad023e) (w 0x27402d892102c6 0x1d0c0d3895b032e 0x1c44aa8001011e 0x11f43864041811a)) (q (w 0x20ac39f800d07a2 0xc841a180410362 0x24844a681970172 0x23404e8a0f12aa) (w 0x1d417e8071034e 0x23c00083bb05f2 0x1c079404185b6 0x2c00081a70082))) (q (q (w 0x40d3809300b7 0x1e446c407580e2 0x170454b8121036e 0x1ec393854d127a) (w 0x104038800706fe 0x40d38075011e 0x74a03cc0c300b6 0x20540c7802902e2)) (q (w 0xc8419282cd06b2 0x4c39586a70e0a 0x153405c80791406 0x23c0d3807500b6) (w 0x1c17b80710002 0x82c15340078082 0x192009c3bb0346 0x152c0fb812d056a)))))) (q (q (q (q (w 0x25540b08bf31402 0x2c0468a5300b2 0x640008039034e 0x6152800700e2) (w 0x2ac44b540078eae 0x23f458589a68017 0x3a8c0774019925e 0x61c16587088053)) (q (w 0x251c07282631456 0x268400d83d107ae 0xda41e280071262 0x1c7409540398002) (w 0xb0c0cf868d0d86 0xe40038de70002 0x6f4177826e8073 0x1b0c1e881b701fa))) (q (q (w 0x6c39a86130d5e 0x1c744cf8c071d6a 0xed400382c30d1a 0x10601c8de70002) (w 0xb0c2aa81c90ab1 0xe4003825f05e2 0xec01e40398082 0x79a01dc0010072)) (q (w 0x1c7c00083b500ee 0x1562020c00704be 0xf202dc5550162 0x1dc04a40418082) (w 0x10438f8001076a 0xe601e80390076 0x1c7c03b809f14e9 0x156201dc001076a)))) (q (q (q (w 0x37da020c57f00aa 0x1c7400d892f0e6a 0x1c01d8041106a 0x345c16140398072) (w 0x401c80e503e6 0x208201cc03d000e 0x72c33e82ef010a 0x1cb453a819b02ae)) (q (w 0x339201dc001076a 0x2f433e86770832 0x2bc139802b031a 0x389a015c001016a) (w 0x1060c082730ef6 0x241c49d820d1271 0x2447468721128e 0x1c01c871f0076))) (q (w 0x402f872c80ab 0x1c8473c8e0480bf 0x784203827480cb 0x8c38f810080e3) (w 0x31144ed841700e2 0x13417c80131546 0x402a83690072 0x27)))))))
set_option maxRecDepth 65536 in
private def yy_delta3 : List (Nat × Nat) := [(0,192),(1,0xc906082d4132079),(2,0xfe07803800fc06c),(3,225),(4,50033617788953),(5,0xea06401b00d4055),(6,13825851550),(7,0xf007503200da048),(8,0x1d40b60388154092036),(9,0x1fc0f007583201760b605482600fe079),(10,12215287865),(11,0xee075839c1c40ba05b82cc15c0a9),(12,0x1d40e605b02a00dc06a),(13,0x3c01c00d503f81e40c203e),(14,0x3f01bc0d406602700e006e01e),(15,0xed07503501780bb05a8270130095),(16,0x13006802c014009404401c),(18,53332421566534),(19,0x67030816c0ae049),(20,0xb405402600f2039),(21,0x3b41d60e706b83081780b3054828813a05a),(22,0x1840b805501a80b0044004),(23,0x7f02e80fc05b),(24,0xd7064831c15c09e),(25,12483739702),(26,0xf007503200aa024),(27,0x79038819c0c205702a80dc06a004),(28,0x7f03c01aa0b605482600fe079),(29,15772115034),(30,0xf006a82e80fe079),(32,0x7303781b00d706402d813005a),(33,0xe706b82dc152099),(34,0x38815409c02e0160078038004),(35,0x7103381840b6057027013008402c00f006402e004),(37,0xeb07303541900c1),(39,0x3a01c00d4048004),(40,0x1820bc05c01fc0e206102480fc030004),(41,0xd605d01fc06e01f),(42,0x1fc0f0075832016c0b405482600fe079),(43,62129789313063),(44,50033483751453),(45,0xd806a832017405a),(46,0x71030816c09a028),(47,0xec07402d0152088),(48,7248076835),(49,15839273147),(50,0x1c00d605d02d813007f),(51,0x1d60e706482e016e0a9),(52,0xeb06582ec15609b),(53,0xed06c035415809b),(55,0xeb073833418205a),(57,13691617436),(62,0xec075839c19e05a),(63,0x3b417c0bc05d827013405a),(64,0x3501740b605a026007803a),(65,0x3601aa0c906182d0138098),(67,0xd406102a812406a004),(68,0x6a8334192099),(69,0x75837819a05a),(72,12215287813),(74,0x1bc0d706a832016805a),(75,0xfe071037019c0c205f02a80e006a004),(76,53332622876749),(77,13691789421),(80,17046683768),(81,17047568504),(82,53332152868895),(83,0xc2813805c01e),(85,0x7783ac1ce09e),(89,0x1b00d706302d8166098),(91,53332018438169),(94,0x6f835c15c05a),(95,62129319632943),(98,0xea06a02f01760b50590294130095),(100,696397),(101,0x1fc0d603f018406e01f),(103,0x3ac1820bc05d827413205a),(107,0xd806a83241580a2),(108,13020618931),(113,0x75839c1760b7),(118,0x3a01c00d4052004),(124,0xe706b8324152099),(127,0x1ae0c906082a413e099),(130,0x75833419605a),(131,0x1840ba05501e80e8058004),(133,0x1ae0d406483041700b40548280138099),(137,0x1ce0c105f02dc152096),(138,0xe706b83281880c3),(140,0x1d80eb071033415405a),(142,0x3601920c10548274132094),(145,0x7902a80f006a019),(146,0xd406082ec152054),(150,0xaa04501a8094038012),(152,0x1dc0e706302dc1660a9),(156,0x18403881b4038004),(159,0x13006202e01600a0038004),(160,0xcc06102b80b80500270110078024004),(161,75321915809860),(164,0x6a01fc0e206102b8154092018),(170,0x312071030815406a004),(171,0x75832c18605a),(172,0x39c1c00de06b8350130096),(173,0xc205d828813a09b),(174,0x3c81c40da05d02a80d4032004),(175,0x5d827413605a),(178,0x5d827c13605a),(179,0xc205d828813605a),(180,0x7803a01c00d4065832418c088),(183,0xc281e40ce06102b80dc03c019),(188,0xe706a82d4164095),(189,0x1d60e706b830416e0a9),(193,0xfe06b01840be05b),(194,0x6f032813405a),(196,92367097372725),(199,0x7682a014a0a2),(203,53332421550100),(206,5838987295),(207,0x73830416a0a9),(210,0xd806a832414409d),(212,0xe206102f013005c02c00f0070030004),(213,0xfe06b03200b604f),(215,0x1aa0c906082a413a099),(223,0xea05401b00d4035),(224,0x7103081780b802e0160070032004),(226,0x1d40b404c01a80aa015),(230,5704851476),(235,0x6082dc16a0a4),(236,0x7803a41900a8),(244,0x1e00e605d01fc08c03a),(246,0xeb06b8354182099),(262,0x1e40e206102a812406a004),(268,0x13005802100f0070030004),(275,0x3a01ce0c105c02bc152088),(277,0xe006c8350190098),(278,0x1820bc05b82bc1520a0),(280,0x6b835419a0c9),(294,0x1d00e706b82d41660a8),(303,0xe006c8358190098),(305,0xc105f02ec16a0aa),(309,0x1e00ea0700350190060),(312,62129655439439),(313,14899429466),(334,30789882748973),(335,62129789599789),(353,0xfe07803b01c00bb),(356,61026653888559),(363,0x1a80ba05a026007803a),(369,12483289208),(373,0x17c0b7054829813e099),(374,0x7503200fe048),(375,13020651699),(376,1917114),(384,0x1d60d806b83181840b7),(387,13020602547),(392,0xba05502280f0070035),(395,1540132),(401,0x3c01d40e006b03200fe056),(435,0x7f02f00e006e02f),(441,0x1ae0c205f02e016e0a9),(443,0x7f038819c06e029),(456,0xc805d01b00aa03a),(461,0x67030417e0b7),(469,0x3b01c00d403a019),(472,0x1da0c105f02ec1640ad),(516,0x7803b41d409d),(530,53332421566486),(642,0x1ce0c105f02dc1640a9),(680,0xda05c02a80e006a014),(705,0x7103081780b80570160070030004),(707,0x1d40e006b01fc0d4016),(747,0xe706082ec16e0a9),(780,0x6d02a80e006a014),(853,5),(865,0xf007503980fe06f),(890,0xbe05c02dc1520a3),(891,0xfe07002d015003b),(898,15906726044),(959,0xc105a82c8148094),(964,0xeb05f02ec1640ad),(967,0xc105d82e016a0a4),(968,0xbc05c02d404a015),(973,0x3a01700b405802b0152088),(985,0x7681c40dc030),(999,0x7103701b00c2049),(1012,0xeb06182e816c0b4),(1028,13691789501),(1030,15839223989),(1032,0x6082ec16e09a),(1038,0x7503580fe056),(1040,0xc105f02ec1640aa),(1042,0xec06a8310070035),(1062,11476992165),(1072,15033426016),(1138,0x30417c0bc05c02b41520a0),(1251,0xd806b831816e099),(1281,15772475570),(1296,0x3241700a9050026412c094),(1298,0x1e00ea06a0320168034),(1304,5704851492),(1305,0x5b026c130097),(1309,6912925775),(1323,0xc105d82dc132096),(1327,0x3f81ac0b605a02600fc03e),(1330,0x5d02b01560a7),(1335,69826572509222),(1336,0xc105b82bc152096),(1338,15772123292),(1347,0x710308178092020),(1361,0xc105c02d4164094),(1367,0xee073831815e0a3),(1369,50583239565337),(1397,1540205),(1399,51682885427225),(1406,60480052191267),(1412,0x7103081780b8049),(1414,0x5501c00d4048019),(1428,0x5d0270136097),(1432,0xba05400e806a025),(1435,7584178212),(1477,53332153065504),(1489,0x700284136098),(1496,0x7f03a8168034),(1497,0xeb05f02f01760a3),(1499,30790016966703),(1516,0xb605402600f2039),(1529,6510256205),(1538,0x3f81e00e006b02d8130070),(1541,0x6102f016c09a049),(1548,53332421550153),(1556,0x5501d80e006a01d),(1571,0x7f0398174066),(1587,98966449619093),(1598,15772082339),(1599,0x71030817809201d),(1602,53332018634781),(1611,0x1d80eb07103281740a5),(1624,0x3c01c00d4032013),(1625,30790016950294),(1629,0xc105d82d4148099),(1644,3758530605),(1654,0x7901f00dc06a016),(1661,0xd706082ec16e099),(1675,1941540),(1680,0x1c60c105f02dc152096),(1698,0xef075839c13c097),(1703,0x1ce0c105b82c8152096),(1710,0x6a8310132097),(1714,0x1820bb05b8298132096),(1726,0xd506082ec16a099),(1731,0x6b02d8136097),(1756,0xea05401a806a025),(1773,0x7803a80fe070),(1775,0x7502e80fe03a),(1779,15704998015),(1784,7583735853),(1791,0xba05a02a0074025),(1807,0x1fc0e005d02d015007e),(1832,0x6102f015403a019),(1837,15503630499),(1850,0x7802e80fe070),(1852,0x1c00d605d01fc0be03a),(1862,0x7002e80fe060),(1881,0xc205b8288132097),(1883,0x6a02e80fe054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : fits4 (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).1 yy_delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank3 : Store4 := carry4 6 yy_s2158082 yy_delta3
set_option maxRecDepth 65536 in
private def yy_prog4 : Prog := (q (q (q (q (q (q (q (w 0x24ea011c19f0001 0x1cb434687210722 0x402a83c50072 0x1c7400540138026) (w 0x2c240ae88e68017 0x3e0078ddb0e3a 0x16fc1398a3302b1 0x244135800b001e)) (q (w 0x522026c007144a 0xc8c00885cb15de 0x461358c0505da 0x10400585bf001d) (w 0x494008804d144a 0x4c048826b0456 0x400380390e3e 0x2a8a005c01305e2))) (q (q (w 0xf1417c878f018a 0xda46f3800f8002 0xe400080130016 0x4638f803a8017) (w 0x13c55982a1020d 0x241c49d88d90102 0x540488e8d0e42 0x4e0088039000e)) (q (w 0x241c4a186b9012d 0x41c0e04041928e 0x48c5868e510542 0x24bc473891706ce) (w 0x376c04880150e3a 0x239c0e28128809b 0x6140b4803f0e3a 0x12040ac80eb1466)))) (q (q (q (w 0x269a01fc0150cc2 0x2ec4398803f012e 0x2c38f80910e3a 0x494430804d0b7e) (w 0x5400983830002 0x376c40e80070072 0x494430804d0b96 0xe400380010706)) (q (w 0x2e0098de70026 0xda401c8011001d 0x345a007c0010016 0x18e402b872d0042) (w 0x8c62386b915fa 0x26448f88d91ca2 0x3adc18582490e42 0x3a340058001078a))) (q (q (w 0x39d400780070072 0x2dc0224013801e 0x1ae405f863900ae 0x1aac48f88d91286) (w 0x173c2e88eb70e42 0xe400580231d1a 0x39d4003800f0026 0x1a340df400b801e)) (q (w 0xed45d8872d0e3a 0x3e00580110002 0x5e4009c6c30031 0x98c426877f0e3a) (w 0x4430801b07a2 0x1c00782f90022 0x63c3bf40198016 0x20342048e5b003e))))) (q (q (q (q (w 0x4c17c8001076a 0x4400580190e3a 0x2cc4027400f801e 0x1bdc40f8013920e) (w 0x12b4059401997b2 0x55c24281d9022a 0x187c3888307049a 0x7c1bb8c46803f)) (q (w 0x19439088f30e3e 0x2c003800f0032 0x3c73a800f0066 0x33a005c00f05e2) (w 0xb0a007c001076a 0x2c38f800f0e0a 0xbbc1d8400f800e 0x16442aa806b08a6))) (q (q (w 0x144204807f12d6 0x6c396871d07a2 0xdd41da811f000e 0x1a3416140198002) (w 0xb408383110c5a 0x2ec402781fd040a 0x1aac38f8019024a 0x1c1c188610002)) (q (w 0x66007800b002a 0x35f40f980350249 0x400c80031976 0x13a00cc00f0016) (w 0x1aac38e8bb11b72 0x7e1c180150037 0x2cdc4b58a3112f5 0xc65d8d7d03e6)))) (q (q (q (w 0x2c0008019003e 0x446ed400f801e 0x6601e800f801e 0x10402983670351) (w 0xf2420f86610216 0x18b4346872d00be 0x12401681070622 0x321449c81fd040a)) (q (w 0x24ec043804f0192 0x41ba8721120e 0x1aac43080190ce2 0x3c00a800b023e) (w 0x1bdc0094019800e 0x3c00a86ab0032 0xbc40078033000e 0x1c4304013801e))) (q (q (w 0x28c43c881cc8033 0xf4390893b1272 0xdac00183c5001e 0x39d4000800b0026) (w 0x114c0ad4003801e 0x38c53a855d0096 0x20441f283b51766 0x1ecc161400b8002)) (q (w 0x175c21386c305be 0x41f283b506be 0x3c1c1801a801f 0x2044633800b1746) (w 0x4e00380030002 0x2c009800f0051 0x44088c671746 0x5a007c003000e)))))) (q (q (q (q (q (w 0x69404140138c3e 0xd7c2bf83730dea 0x20c18040178002 0xe6c06b847d00da) (w 0x400b857f18fa 0x3e007803c802f 0x2e4088c670015 0x24ec5598df1020d)) (q (w 0x1c8416b88d9120e 0x3c43086ab0022 0x1484045400f800e 0x1c1403986250d06) (w 0x5940af8167001a 0x239437a82928023 0xbfc5d18821045a 0xd7c1da83e51022))) (q (q (w 0x3c00182f10002 0x1bdc00d401f800e 0x1c007801f0052 0xa340348010801f) (w 0xbfc5d987891042 0x41da83e51022 0x357200fc71f0023 0xbac6a281310862)) (q (w 0x141411b811301b2 0x7c01e40218002 0x52449c40238006 0x47c0218067127a) (w 0x16244e340299276 0x67416283e0805b 0xb473c893d0e6e 0x29bc49c81550f8e)))) (q (q (q (w 0x250c23086b9041a 0x207c194802903d2 0x37fc02740299276 0x207c48380290312) (w 0x6400f800106c2 0x8c0038003001e 0x3fc53880308033 0x62011c10f005a)) (q (w 0x175c6ef40198e42 0x3ac1098d648053 0x1c744d3858714de 0xc003800119f6) (w 0xa41788019001e 0x3e00c80010006 0x3c5d881890035 0xc5a007c7210032))) (q (q (w 0x3c0eb81f3078a 0x12a007c0030002 0x5e000817b002e 0xc390801f128d) (w 0xe0078ddb001e 0x9b2007c6f701d9 0x4640828a65192e 0x440483c7083a)) (q (w 0xb2414e813e8033 0x6e29887cf0dfe 0xbc34680630001 0x7e0018007000a) (w 0x1fa401586dd155d 0x29d405e856d0e22 0x97c40480950e5a 0x12c02d861f00de))))) (q (q (q (q (w 0x12014c03b0002 0xae00082310136 0x2ec65883850151 0x20245758060805b) (w 0x431a806f0282 0x140b78138805f 0xcc4016802f135a 0x297c07a83d507a6)) (q (w 0x2124014802b131e 0xeac12489a5126a 0x23b400f803b1296 0x24744db8007002a) (w 0x5742a840298006 0x2604015c005018e 0x247400a88490052 0x1c00188ed136e))) (q (q (w 0xa401d8e1e8053 0x7e0018007003e 0x302c00e829f0431 0x14c40138c7f150e) (w 0x60c42489710356 0x29d2013c98f014a 0x1644024814d083e 0x10940758027035e)) (q (w 0x26944db81ed131e 0xc0038935002a 0x41ba811f0ce2 0x4b4393804e804f) (w 0x65c2d780c10a96 0x2124013898100b2 0x24740038015134a 0x212402740278006)))) (q (q (q (w 0x240c00a82030dee 0x1c001891d004e 0x11240a18144804f 0x3740c6801b1b0e) (w 0x29d43468173038e 0x14c403788090e5a 0x212400089710096 0x202453a401b926a)) (q (w 0x6c014c1af0112 0xec70f824906ea 0x544d2800103da 0xc4db891d000e) (w 0x16fc0d4401b804e 0x2ca4676827307aa 0x47c0a5811d01d6 0x186405c804906ea))) (q (q (w 0x1466c80bf0d32 0x21242c480f9135a 0x252c61489b7134a 0x1e6c14b813e805b) (w 0xbe12482df176e 0x76138801d0df5 0x29c51080eb1965 0x345c580b90386)) (q (w 0x4e403e82190c32 0xbc00e868d0d36 0x2fcc4d68661044e 0xb44c780cb006e) (w 0x30a404389710092 0x41ba803b1296 0x24d400a89a51092 0x47c33889b7123a))))))) (q (q (q (q (w 0x7c00d8981004e 0x240a006c0070006 0x54424800d001e 0x36001891d000e) (w 0x3e4d9868f0009 0xc4db8007001a 0x44c1f780aa801b 0x11a00acd4f0262)) (q (w 0x26b466c8a3b08da 0x109423080eb002a 0x1744c78009004a 0x21240008249002e) (w 0x2648e88ed06a6 0x16a005c00b0001 0x115c404401b84be 0x14346872d104a))) (q (q (w 0x387c00b80090036 0x344db80010016 0x23b41a98007134a 0x26dc0078003123a) (w 0xaa004c0070006 0x26041a989b71092 0xc48e88ed0012 0xa40254009800e)) (q (w 0x5600080150017 0x3ac00a8a571c3d 0x2694012842508c2 0x240f6898f001a) (w 0x5600180070002 0xfbc1f680ab0025 0x2c00080211406 0x400a80111c3e)))) (q (q (q (w 0x240068003000e 0xc4db8007001e 0x60c6f885828017 0x16bc4b88023131e) (w 0x47c4248c1900b2 0x19c442480868027 0x189c7598d20802b 0x1cb420880190c4a)) (q (w 0x1a34008800106c2 0x544b88049000a 0x34004891d0026 0x269400589810002) (w 0x2600189b7000e 0x240c37b818901d9 0x1c48e88490012 0x1c4db800f0006))) (q (q (w 0x1a3400240098006 0x241e280070e5a 0x2001c0030002 0xb8a001c0030e8e) (w 0x1d1c050871f0076 0x28a002c0030002 0xc00080050e8e 0xc3aa80008007)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready4 : (runProg 6 (evenMask 217) (yy_bank3,get4 yy_bank3 0) yy_prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z1 := (m.pinC 0 0 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z281 := (m.pinC 6 0 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h105 h110 h114 h122 h123 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u65 := Z2
  have u70 := Z248
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u61 Z3105 61)
  have u69 := Z3894
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h188 : occ 188
  · have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
    have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
    have u1 := Z1
    have u6 := Z247
    have u7 := Z281
    have u49 := (R u61 (R u57 Z2923 57) 61)
    have u41 := (R u61 (R u57 Z2924 57) 61)
    have u25 := (R u61 (R u57 Z2925 57) 61)
    have u62 := (R u126 Z3158 126)
    have u206 := (R u188 Z3858 188)
    have u208 := (R u188 Z3859 188)
    have u209 := (R u188 Z3860 188)
    have u210 := (R u209 Z3861 209)
    have u212 := (R u188 Z3862 188)
    have u214 := (R u188 Z3863 188)
    have u207 := (R u208 Z3875 208)
    have u205 := (R u206 Z3881 206)
    have u191 := (R Z3883 u210 210)
    have u5 := Z3893
    have u211 := (R u212 Z3335 212)
    have u213 := (R u214 Z3337 214)
    have u137 := (R Z3401 u205 205)
    have u140 := (R Z3437 u213 213)
    have u143 := (R Z3460 u205 205)
    have u145 := (R Z3477 u205 205)
    have u148 := (R Z3512 u211 211)
    have u154 := (R Z3564 u207 207)
    have u155 := (R Z3572 u205 205)
    have u157 := (R Z3589 u205 205)
    have u161 := (R Z3621 u205 205)
    have u164 := (R Z3656 u211 211)
    have u170 := (R Z3708 u207 207)
    have u171 := (R Z3716 u205 205)
    have u176 := (R Z3760 u210 210)
    have u178 := (R Z3776 u207 207)
    have u179 := (R Z3784 u205 205)
    have u181 := (R Z3801 u205 205)
    have u184 := (R Z3828 u210 210)
    have good : Claims4 f yy_s2158082 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 Z858 50),Z1578,Z2432⟩,⟨⟨(R u71 Z303 71),Z3968,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1034,Z1780,Z2745⟩,⟨⟨Z496,Z4045,Z496,Z496⟩,(R u121 Z1257 121),Z1958,(R u128 Z2890 128)⟩,⟨⟨(R u70 Z661 70),Z4122,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1427,Z2253,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3912,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z909,(R u128 Z1631 128),(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3986,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),Z1828,Z2782⟩,⟨⟨Z528,(R Z4064 u32 32),Z528,Z528⟩,(R Z1318 u122 122),(R u71 Z2004 71),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u71 Z714 71),Z4143,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2276,Z3471⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,Z945,(R u50 Z1696 50),Z2624⟩,⟨⟨Z431,Z4004,Z431,Z431⟩,(R u7 Z1118 7),Z1851,Z2815⟩,⟨⟨Z567,Z4082,Z567,Z567⟩,(R Z1374 u123 123),Z2061,(R u128 (R u126 Z3291 126) 128)⟩,⟨Z768,Z1518,Z2383,Z3551⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,Z986,Z1746,Z2683⟩,⟨⟨Z466,Z4023,Z466,Z466⟩,Z1176,(R Z1902 u69 69),Z2847⟩,⟨⟨Z618,Z4102,Z618,Z618⟩,Z1407,Z2170,Z3319⟩,⟨(R u65 Z824 65),(R Z1555 u32 32),Z2409,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3897,(R u65 Z22 65),(R u65 Z22 65)⟩,Z872,Z1583,Z2439⟩,⟨⟨(R u71 Z311 71),Z3972,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1041,Z1794,(R Z2751 u125 125)⟩,⟨⟨Z504,(R Z4050 u32 32),Z504,Z504⟩,Z1263,(R u7 Z1976 7),(R u128 Z2902 128)⟩,⟨⟨(R u70 Z673 70),Z4127,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u61 Z1437 61),Z2258,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3916,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z919,Z1640,(R Z2537 u114 114)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z3990 u32 32),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u70 Z1089 70),Z1835,(R u126 Z2793 126)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4068,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1322,Z2016,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u71 Z723 71),Z4154,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R (R Z2326 u110 110) u125 125),Z3491⟩⟩,⟨⟨⟨Z187,Z3937,Z187,Z187⟩,Z951,(R u50 Z1705 50),Z2632⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,(R u7 Z1130 7),Z1879,Z2824⟩,⟨⟨Z576,Z4087,Z576,Z576⟩,Z1379,Z2135,(R u128 Z3298 128)⟩,⟨Z778,(R u126 Z1523 126),Z2387,Z3610⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3954 u32 32),(R u70 Z275 70),(R u70 Z275 70)⟩,Z995,Z1754,(R Z2695 u114 114)⟩,⟨⟨Z473,Z4028,Z473,Z473⟩,Z1196,(R u6 Z1920 6),Z2854⟩,⟨⟨(R Z627 u69 69),Z4107,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3326⟩,⟨(R u65 Z832 65),Z1563,Z2413,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z896 u114 114),(R u128 Z1617 128),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z315,Z3978,Z315,Z315⟩,(R Z1051 u69 69),Z1799,Z2756⟩,⟨⟨Z512,Z4054,Z512,Z512⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u71 Z1991 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4132,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,Z2264,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3921,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z928,(R u65 Z1670 65),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z405 65),Z3994,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1097 70),Z1841,Z2807⟩,⟨⟨Z555,Z4073,Z555,Z555⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2028,(R u61 Z3225 61)⟩,⟨⟨(R u71 Z730 71),Z4159,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,Z2331,Z3500⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3942,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z973 u52 52) u148 148),Z1720,(R Z2642 u123 123)⟩,⟨⟨Z450,Z4014,Z450,Z450⟩,(R u71 Z1148 71),Z1884,Z2836⟩,⟨⟨Z580,(R Z4092 u32 32),Z580,Z580⟩,Z1390,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 (R u126 Z3303 126) 128)⟩,⟨Z789,Z1534,Z2392,Z3635⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3958,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1000,Z1768,Z2700⟩,⟨⟨Z480,Z4033,Z480,Z480⟩,Z1212,(R u6 Z1925 6),Z2859⟩,⟨⟨(R Z632 u69 69),Z4112,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1416,(R (R Z2217 u105 105) u123 123),Z3352⟩,⟨Z840,Z1567,Z2421,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R u128 Z1623 128),(R u128 Z2469 128)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3982,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1063 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2765 50)⟩,⟨⟨Z521,Z4059,Z521,Z521⟩,Z1303,(R u71 Z1999 71),(R u128 Z3097 128)⟩,⟨⟨(R u7 Z703 7),Z4137,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2272,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R u65 Z1682 65),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z421,Z3998,Z421,Z421⟩,(R u70 Z1103 70),Z1847,Z2811⟩,⟨⟨Z563,Z4078,Z563,Z563⟩,(R Z1370 u123 123),Z2043,(R u128 Z3245 128)⟩,⟨⟨Z743,Z4166,Z743,Z743⟩,Z1513,Z2342,Z3545⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3946,(R u6 Z261 6),(R u6 Z261 6)⟩,Z978,(R Z1742 u114 114),Z2679⟩,⟨⟨Z457,Z4018,Z457,Z457⟩,(R u71 Z1155 71),Z1892,Z2843⟩,⟨⟨Z610,(R Z4097 u32 32),Z610,Z610⟩,Z1403,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u128 Z3310 128)⟩,⟨(R u1 Z795 1),Z1549,Z2399,Z3644⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3962,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1015,Z1774,Z2730⟩,⟨⟨Z487,Z4039,Z487,Z487⟩,(R u121 Z1249 121),(R u70 Z1944 70),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z648 6),Z4117,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1423,(R Z2221 u123 123),Z3372⟩,⟨Z850,Z1572,Z2427,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3871,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u50 Z860 50),Z1579,Z2433⟩,⟨⟨(R u71 Z308 71),Z3969,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1035,Z1784,(R Z2747 u125 125)⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,(R u121 Z1258 121),(R u7 Z1965 7),(R u128 Z2896 128)⟩,⟨⟨(R u70 Z664 70),Z4123,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2254,Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3913 u32 32),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z911,(R u128 Z1632 128),(R u121 Z2529 121)⟩,⟨⟨Z368,Z3987,Z368,Z368⟩,(R u6 Z1076 6),Z1831,Z2783⟩,⟨⟨Z532,Z4065,Z532,Z532⟩,(R Z1319 u122 122),Z2005,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u71 Z717 71),Z4144,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2317,Z3472⟩⟩,⟨⟨⟨Z162,Z3932,Z162,Z162⟩,Z947,Z1698,Z2626⟩,⟨⟨Z433,Z4005,Z433,Z433⟩,(R u7 Z1120 7),Z1852,Z2817⟩,⟨⟨Z569,Z4084,Z569,Z569⟩,Z1375,Z2062,(R u128 (R u126 Z3292 126) 128)⟩,⟨Z771,Z1519,Z2384,Z3602⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3951,(R u70 Z272 70),(R u70 Z272 70)⟩,Z987,Z1748,Z2692⟩,⟨⟨Z468,Z4024,Z468,Z468⟩,(R Z1184 u32 32),Z1905,Z2849⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,Z1409,Z2188,Z3320⟩,⟨(R u65 Z826 65),(R Z1558 u32 32),Z2410,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,Z1584,Z2444⟩,⟨⟨(R u71 Z312 71),Z3973,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1043,Z1795,(R Z2752 u125 125)⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,Z1269,(R u7 Z1977 7),(R u128 Z2903 128)⟩,⟨⟨(R u70 Z676 70),Z4128,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u61 Z1443 61),Z2259,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3917,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z921,(R u1 Z1644 1),(R u50 Z2560 50)⟩,⟨⟨(R u65 Z396 65),Z3991,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),Z1837,(R u126 Z2794 126)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4069,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1339,Z2019,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R u71 Z726 71),Z4155,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3495⟩⟩,⟨⟨⟨Z188,Z3938,Z188,Z188⟩,Z952,(R u50 Z1707 50),Z2633⟩,⟨⟨Z442,Z4009,Z442,Z442⟩,(R u71 Z1139 71),Z1880,Z2832⟩,⟨⟨Z577,Z4089,Z577,Z577⟩,Z1384,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u128 Z3299 128)⟩,⟨Z784,(R u126 Z1525 126),Z2388,Z3613⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3955,(R u70 Z276 70),(R u70 Z276 70)⟩,Z996,Z1757,(R Z2696 u114 114)⟩,⟨⟨Z474,Z4029,Z474,Z474⟩,Z1200,(R u6 Z1921 6),Z2855⟩,⟨⟨(R Z628 u69 69),Z4108,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u65 Z834 65),Z1564,Z2415,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z898,(R u128 Z1620 128),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3979,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1053 u69 69),Z1800,Z2757⟩,⟨⟨Z513,Z4055,Z513,Z513⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1993 71),Z3052⟩,⟨⟨(R u7 Z691 7),Z4134,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,Z2267,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3922,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z929,(R u65 Z1673 65),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z408 65),Z3995,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1099 70),Z1842,Z2808⟩,⟨⟨Z556,Z4074,Z556,Z556⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z2033,(R u61 Z3226 61)⟩,⟨⟨(R u71 Z732 71),Z4161,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,Z2333,Z3501⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3943,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z975 u52 52) u148 148),Z1721,(R Z2644 u123 123)⟩,⟨⟨Z451,Z4015,Z451,Z451⟩,(R u71 Z1150 71),Z1886,Z2837⟩,⟨⟨Z586,(R Z4093 u32 32),Z586,Z586⟩,Z1391,Z2158,(R u128 (R u126 Z3304 126) 128)⟩,⟨Z790,Z1545,Z2393,Z3639⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3959,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1001,Z1769,(R u61 Z2702 61)⟩,⟨⟨Z481,Z4034,Z481,Z481⟩,Z1213,(R u70 Z1935 70),Z2862⟩,⟨⟨Z633,Z4113,Z633,Z633⟩,Z1417,(R Z2218 u105 105),Z3353⟩,⟨Z845,Z1569,Z2422,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z903,(R u128 Z1626 128),(R u128 Z2471 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3983,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2766 50)⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,Z1307,(R u71 Z2000 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4139,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,Z2273,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z937,(R u65 Z1685 65),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z424,Z3999,Z424,Z424⟩,Z1105,Z1848,Z2812⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,(R Z1371 u123 123),Z2048,(R u128 Z3246 128)⟩,⟨Z746,(R u126 Z1514 126),(R Z2353 u62 62),Z3546⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3947,(R u6 Z262 6),(R u6 Z262 6)⟩,Z980,(R Z1743 u114 114),Z2680⟩,⟨⟨Z459,(R Z4019 u32 32),Z459,Z459⟩,(R u71 Z1156 71),Z1895,Z2844⟩,⟨⟨Z612,(R Z4098 u32 32),Z612,Z612⟩,Z1404,(R (R Z2167 u105 105) u122 122),(R u128 Z3315 128)⟩,⟨(R u1 Z798 1),Z1550,Z2401,Z3645⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3963,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1025 u5 5),Z1775,Z2732⟩,⟨⟨Z490,Z4040,Z490,Z490⟩,(R u121 Z1251 121),(R u70 Z1947 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z650 6),Z4118,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1424,(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨(R u50 Z852 50),Z1573,Z2429,Z3865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3872,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z863 50),Z1581,Z2435⟩,⟨⟨(R u71 Z309 71),Z3970,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1037,Z1786,(R Z2748 u125 125)⟩,⟨⟨Z501,Z4048,Z501,Z501⟩,(R u121 Z1260 121),(R u7 Z1967 7),(R u128 Z2899 128)⟩,⟨⟨(R u70 Z667 70),Z4124,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,Z2256,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3914 u32 32),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z913,(R u128 Z1633 128),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z370 1),Z3988,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1833,(R u126 Z2787 126)⟩,⟨⟨Z538,Z4066,Z538,Z538⟩,(R Z1320 u122 122),Z2011,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u71 Z720 71),Z4146,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3488⟩⟩,⟨⟨⟨Z163,Z3933,Z163,Z163⟩,Z948,(R u50 Z1699 50),Z2627⟩,⟨⟨Z434,Z4006,Z434,Z434⟩,(R u7 Z1127 7),(R Z1874 u5 5),Z2819⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,Z1377,Z2063,(R u128 (R u126 Z3293 126) 128)⟩,⟨Z772,(R u126 Z1520 126),Z2385,Z3603⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,Z989,Z1751,Z2693⟩,⟨⟨Z469,Z4026,Z469,Z469⟩,Z1190,(R u6 Z1912 6),Z2850⟩,⟨⟨Z622,Z4104,Z622,Z622⟩,Z1410,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3321⟩,⟨(R u65 Z828 65),Z1561,Z2411,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,Z1585,Z2450⟩,⟨⟨(R u71 Z313 71),Z3974,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1045,Z1797,Z2753⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,Z1283,(R u7 Z1978 7),Z2908⟩,⟨⟨(R Z682 u110 110),Z4129,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1449 u25 25) u157 157),Z2260,Z3388⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z925,(R u1 Z1647 1),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3992,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),Z1839,(R Z2802 u114 114)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4071,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2022,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z727 71),Z4157,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1505 u32 32) u62 62),(R (R Z2328 u105 105) u125 125),Z3496⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,Z954,(R u50 Z1710 50),Z2639⟩,⟨⟨Z443,Z4010,Z443,Z443⟩,(R u71 Z1142 71),Z1881,Z2833⟩,⟨⟨Z578,(R Z4090 u32 32),Z578,Z578⟩,Z1385,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u128 (R u126 Z3301 126) 128)⟩,⟨Z786,(R u126 Z1526 126),Z2389,Z3632⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3956,(R u70 Z277 70),(R u70 Z277 70)⟩,Z998,Z1760,(R Z2697 u114 114)⟩,⟨⟨Z477,Z4031,Z477,Z477⟩,Z1202,(R u6 Z1923 6),Z2856⟩,⟨⟨(R Z630 u69 69),Z4109,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1414,Z2201,Z3328⟩,⟨(R u65 Z835 65),Z1565,Z2419,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3906,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1621,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3980,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1055 u69 69),Z1803,(R u50 Z2759 50)⟩,⟨⟨Z516,Z4057,Z516,Z516⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1994 71),(R u128 Z3095 128)⟩,⟨⟨(R u7 Z694 7),Z4135,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2269,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3923,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z931,(R u65 Z1676 65),Z2594⟩,⟨⟨(R u65 Z411 65),Z3996,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),Z1845,Z2809⟩,⟨⟨Z557,Z4076,Z557,Z557⟩,Z1354,Z2038,(R u61 Z3227 61)⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,(R u126 Z1511 126),Z2336,Z3505⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3944,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z976 u52 52) u148 148),Z1724,(R Z2645 u123 123)⟩,⟨⟨Z453,Z4016,Z453,Z453⟩,(R u71 Z1152 71),Z1889,Z2838⟩,⟨⟨Z592,(R Z4094 u32 32),Z592,Z592⟩,Z1395,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z791,Z1546,Z2394,Z3641⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3960,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1002,Z1772,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z484,(R Z4035 u32 32),Z484,Z484⟩,Z1215,(R u70 Z1938 70),Z2869⟩,⟨⟨(R u6 Z644 6),Z4114,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R (R Z2219 u105 105) u123 123),Z3357⟩,⟨Z847,Z1570,Z2424,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z905,(R u128 Z1628 128),(R Z2483 u110 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3984,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2777 u62 62)⟩,⟨⟨Z526,Z4062,Z526,Z526⟩,Z1312,(R u71 Z2002 71),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u7 Z706 7),Z4141,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),Z2274,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z939,(R Z1687 u105 105),Z2621⟩,⟨⟨Z425,Z4000,Z425,Z425⟩,Z1110,Z1849,Z2813⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,(R Z1372 u123 123),Z2049,(R u128 Z3247 128)⟩,⟨Z752,(R u126 Z1516 126),(R Z2354 u62 62),Z3547⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3948,(R u6 Z263 6),(R u6 Z263 6)⟩,Z981,(R Z1744 u114 114),Z2681⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,Z1158,(R Z1900 u69 69),Z2845⟩,⟨⟨Z613,(R Z4099 u32 32),Z613,Z613⟩,Z1405,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3317⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1552,Z2406,Z3651⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3964,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1027 u5 5),Z1777,Z2736⟩,⟨⟨Z493,Z4043,Z493,Z493⟩,(R u121 Z1252 121),(R u70 Z1950 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z651 6),Z4119,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1425,Z2250,Z3375⟩,⟨(R u50 Z854 50),Z1575,Z2430,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z866,Z1582,Z2437⟩,⟨⟨(R u71 Z310 71),Z3971,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1039,Z1789,(R Z2750 u125 125)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R u121 Z1261 121),(R u7 Z1971 7),(R u128 Z2900 128)⟩,⟨⟨(R u70 Z670 70),Z4126,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u61 Z1432 61),Z2257,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3915,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z916,Z1634,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z379 1),(R Z3989 u32 32),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1086 70),Z1834,(R u126 Z2788 126)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4067,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1321 u122 122),Z2013,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u71 Z721 71),Z4153,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3489⟩⟩,⟨⟨⟨Z164,Z3934,Z164,Z164⟩,Z950,(R u50 Z1701 50),Z2630⟩,⟨⟨Z437,Z4007,Z437,Z437⟩,(R u7 Z1129 7),(R Z1876 u5 5),Z2823⟩,⟨⟨Z575,Z4086,Z575,Z575⟩,Z1378,Z2117,(R u128 (R u126 Z3294 126) 128)⟩,⟨Z777,(R u126 Z1522 126),Z2386,Z3608⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3953 u32 32),(R u70 Z274 70),(R u70 Z274 70)⟩,Z990,Z1752,(R Z2694 u114 114)⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,Z1194,(R u6 Z1918 6),Z2853⟩,⟨⟨Z625,Z4105,Z625,Z625⟩,Z1411,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3323⟩,⟨(R u65 Z830 65),Z1562,Z2412,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z894 u114 114),Z1586,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3977,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1048,Z1798,(R u50 Z2754 50)⟩,⟨⟨Z510,Z4053,Z510,Z510⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u71 Z1988 71),(R u121 Z2943 121)⟩,⟨⟨Z686,Z4131,Z686,Z686⟩,Z1457,Z2262,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3920,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z402 65),Z3993,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1095 70),Z1840,Z2806⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2025,Z3211⟩,⟨⟨(R u71 Z729 71),Z4158,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1508,Z2330,Z3498⟩⟩,⟨⟨⟨Z190,Z3941,Z190,Z190⟩,Z963,Z1715,(R Z2641 u123 123)⟩,⟨⟨Z448,Z4013,Z448,Z448⟩,(R u71 Z1144 71),Z1883,Z2835⟩,⟨⟨Z579,(R Z4091 u32 32),Z579,Z579⟩,Z1389,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u128 (R u126 Z3302 126) 128)⟩,⟨Z787,Z1528,Z2390,Z3633⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3957,(R u70 Z278 70),(R u70 Z278 70)⟩,Z999,Z1763,(R Z2699 u114 114)⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,Z1207,(R u6 Z1924 6),Z2857⟩,⟨⟨(R Z631 u69 69),Z4110,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,Z2214,Z3351⟩,⟨(R u65 Z837 65),Z1566,Z2420,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3907,(R u65 Z33 65),(R u65 Z33 65)⟩,Z900,(R u128 Z1622 128),(R u128 Z2467 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3981,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1057,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2760 50)⟩,⟨⟨Z519,Z4058,Z519,Z519⟩,Z1298,(R u71 Z1997 71),(R u128 Z3096 128)⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,Z2270,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3924,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z933,(R u65 Z1679 65),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z417 u105 105),Z3997,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1102 70),Z1846,Z2810⟩,⟨⟨Z560,(R Z4077 u32 32),Z560,Z560⟩,Z1365,Z2042,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z739,Z4164,Z739,Z739⟩,Z1512,Z2340,Z3517⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3945,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z977 u52 52) u148 148),Z1730,(R Z2646 u123 123)⟩,⟨⟨Z454,Z4017,Z454,Z454⟩,(R u71 Z1153 71),Z1890,Z2839⟩,⟨⟨Z609,(R Z4096 u32 32),Z609,Z609⟩,Z1402,(R (R Z2165 u105 105) u110 110),(R u128 (R u126 Z3306 126) 128)⟩,⟨Z792,Z1547,Z2395,Z3642⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3961,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1003,Z1773,Z2729⟩,⟨⟨Z486,Z4036,Z486,Z486⟩,(R u121 Z1246 121),(R u70 Z1941 70),Z2875⟩,⟨⟨(R u6 Z647 6),Z4115,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨(R u50 Z849 50),Z1571,Z2425,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z907,(R u128 Z1629 128),(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3985,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1827,(R u126 Z2781 126)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,(R Z1317 u122 122),(R u71 Z2003 71),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z709 u143 143),Z4142,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1477 u125 125),Z2275,Z3470⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,Z942,Z1693,Z2623⟩,⟨⟨Z428,Z4003,Z428,Z428⟩,(R u7 Z1116 7),Z1850,Z2814⟩,⟨⟨Z566,Z4081,Z566,Z566⟩,(R Z1373 u123 123),Z2054,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z760 u32 32),(R u126 Z1517 126),Z2382,Z3550⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3949,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z984,(R Z1745 u114 114),Z2682⟩,⟨⟨Z463,Z4021,Z463,Z463⟩,Z1163,(R Z1901 u69 69),Z2846⟩,⟨⟨Z616,(R Z4101 u32 32),Z616,Z616⟩,Z1406,(R (R Z2169 u110 110) u122 122),Z3318⟩,⟨(R u65 Z821 65),Z1553,Z2408,Z3661⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3967,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1032,Z1778,Z2738⟩,⟨⟨Z495,Z4044,Z495,Z495⟩,(R u121 Z1255 121),(R Z1952 u110 110),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z653 6),Z4120,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1426,Z2251,Z3376⟩,⟨Z856,Z1576,Z2431,Z3867⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    have checked3 : Good4 f yy_bank3 := spliceBase (depth:=6) (n:=217) (p:=yy_prog3) (a:=yy_delta3) baseGood checked2 yy_ready3
    exact refute (finish_target 6 217 checked3 yy_prog4 yy_ready4)
  · have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
    have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
    have good : Claims4 f s2155663 := ⟨⟨⟨(R u65 Z25 65),(R Z1477 u125 125),(R u121 Z2532 121),(R Z3954 u32 32)⟩,⟨(R u70 (R Z280 u69 69) 70),(R u126 Z1517 126),(R u126 Z2787 126),(R Z4077 u32 32)⟩,⟨Z625,Z1892,(R u61 (R u57 Z3117 57) 61),(R (R Z4099 u32 32) u60 60)⟩,⟨(R u71 Z1152 71),(R (R (R Z2323 u105 105) u110 110) u125 125),(R u128 (R u126 Z3294 126) 128),(R Z4166 u60 60)⟩⟩,⟨⟨(R u65 Z26 65),(R Z1479 u125 125),Z2736,(R Z3974 u60 60)⟩,⟨(R u71 (R Z314 u69 69) 71),Z1562,(R u126 Z2788 126),(R Z4087 u60 60)⟩,⟨(R u71 Z727 71),Z1895,(R u61 (R u57 Z3118 57) 61),(R Z4101 u32 32)⟩,⟨(R u121 Z1260 121),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u128 (R u126 Z3303 126) 128),(R u121 Z1260 121)⟩⟩,⟨⟨(R u65 Z27 65),(R u126 Z1511 126),(R Z2747 u125 125),(R Z3990 u32 32)⟩,⟨Z616,Z1563,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z4093 u32 32)⟩,⟨(R u71 Z732 71),(R u71 Z1999 71),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R Z4137 u60 60)⟩,⟨(R u121 Z1261 121),(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3914 u32 32),(R u121 Z1261 121)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u126 Z1516 126),(R Z2751 u125 125),(R Z4010 u60 60)⟩,⟨Z622,Z1886,(R u61 (R u57 Z3116 57) 61),(R Z4097 u32 32)⟩,⟨(R u71 Z1150 71),(R u71 Z2004 71),(R u128 (R u126 Z3291 126) 128),(R Z4159 u60 60)⟩,⟨(R Z1476 u125 125),(R u121 Z2531 121),(R Z3934 u60 60),(R Z1476 u125 125)⟩⟩⟩
    exact refute (finish_target 3 217 (init4 good) p2155663 ok2155663)
