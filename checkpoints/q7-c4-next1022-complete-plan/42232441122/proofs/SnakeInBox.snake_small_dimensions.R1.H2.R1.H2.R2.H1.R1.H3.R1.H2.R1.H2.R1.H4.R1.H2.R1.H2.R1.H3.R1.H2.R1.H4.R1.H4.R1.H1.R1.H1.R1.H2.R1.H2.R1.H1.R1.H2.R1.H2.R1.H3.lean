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
private def s2158082 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195259) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 56630687883331) (lf 131407546245323)) (node (node (lf 1302663) (lf 15704342535) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 15906480331) (lf 16175177961)) (node (node (lf 118209782210711) (lf 128654135607336) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119897) (lf 52232641372183) (lf 3260685)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 69823216672799) (lf 69825364451415) (lf 3375433))) (node (node (node (lf 303109) (lf 12080021509) (lf 303109) (lf 303109)) (lf 10920724715757726105608) (lf 1646665) (lf 16175177963)) (node (node (lf 1204243) (lf 12482723857) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 14027448519) (lf 745531)) (node (node (lf 6789122479188201341064) (lf 139650057355316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 123709622493337) (lf 3277083)) (node (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 9371954918371161129118) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 15033475168) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 128107668906121) (lf 69826438324327)) (node (node (lf 46732801155093) (lf 15704342545) (lf 46732801155093) (lf 46732801155093)) (lf 1387139475112755220) (lf 101553310987325458780586000) (lf 2089201)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 999920078253801626) (lf 3457321)) (node (lf 29139809902627) (lf 12953460897) (lf 195720318058532) (lf 3457381))) (node (node (node (lf 1417361) (lf 12080701492) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 129207314784459) (lf 140203773452495)) (node (node (lf 47830836387863) (lf 119856968712216) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501730326) (lf 1761475) (lf 3219847)) (node (node (lf 10805813397) (lf 16644571256) (lf 10805813397) (lf 10805813397)) (lf 12685107381) (lf 15101305037) (lf 3277117)) (node (lf 810742502202318980) (lf 5167980613) (lf 132506789404841) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 113812943986883) (lf 130857723322570)) (node (node (lf 1695903) (lf 16643981319) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 14832738501) (lf 25233924152)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 1540282755446259734) (lf 3211535)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 123710025195735) (lf 3490121))) (node (node (node (lf 1351813) (lf 12482723845) (lf 1351813) (lf 1351813)) (lf 92919941079177) (lf 1477220814650114056) (lf 15906726061)) (node (node (lf 10403094675) (lf 13422362641) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 14966972619) (lf 1810621)) (node (node (lf 7969822190145161576584) (lf 116560447045686) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 9150593986187843240136) (lf 3277089)) (node (node (lf 8264866511433774596240) (lf 139653010145376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588751483038) (lf 53332690051105) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 15704563818) (lf 110512261243017) (lf 110512261243017)) (lf 10994520702001000833058) (lf 8560262138234951729288) (lf 110621361574202983892762670)) (node (node (lf 99516339626131) (lf 16643981329) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 132505178595529) (lf 17114734785)) (node (node (lf 981886983952621714) (lf 128655343566906) (lf 981886983952621714) (lf 981886983952621714)) (lf 103366643761306) (lf 53332555816989) (lf 3211569)) (node (lf 3557072931) (lf 5033730115) (lf 196819964190758) (lf 3408231))) (node (node (node (lf 1679493) (lf 1572871) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 981897982156300482) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 131951596797976) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 981902380739608722) (lf 3416479)) (node (node (lf 14832607389) (lf 119860189937736) (lf 14832607389) (lf 14832607389)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3350935)) (node (lf 56627600613411) (lf 112713432342723) (lf 136905372803273) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 1105925) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 127007486189767) (lf 130857655943338)) (node (node (lf 139273) (lf 10200743953) (lf 139273) (lf 139273)) (lf 11879702699) (lf 1695823) (lf 16712016057)) (node (node (lf 10330428900450345598984) (lf 116560312827956) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136902151184567) (lf 119311441764553) (lf 3326223)) (node (node (lf 14966841503) (lf 136353804124246) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 140202699612375) (lf 3178833))) (node (node (node (lf 188423) (lf 13422362629) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 128107132035271) (lf 69826572574827)) (node (node (lf 1269907) (lf 14362001425) (lf 1269907) (lf 1269907)) (lf 106114751766697) (lf 16040845519) (lf 8523735103)) (node (node (lf 32437673615379) (lf 126456051843126) (lf 32437673615379) (lf 32437673615379)) (lf 1531963) (lf 1794139) (lf 3178789)) (node (node (lf 1335331) (lf 139653412798566) (lf 1335331) (lf 1335331)) (lf 12953575609) (lf 1585320401457250336) (lf 3318163))) (node (node (node (lf 237585) (lf 16644087928) (lf 237585) (lf 237585)) (lf 129205167038635) (lf 12175256455500821782594) (lf 132507192090799)) (node (node (lf 117110136316053) (lf 92369177608216) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 8855446076609906966672) (lf 1974497)) (node (node (lf 6241394717) (lf 13423345736) (lf 6241394717) (lf 6241394717)) (lf 33539064504349) (lf 53332555767837) (lf 3375413)) (node (lf 3557138469) (lf 13624729795) (lf 128108608413863) (lf 3539303))) (node (node (node (lf 918828892453732484) (lf 14228185172) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 5436448837) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 100066832859176) (lf 87421443301523) (lf 87421443301523)) (lf 1515577) (lf 186923151433748) (lf 3547567)) (node (node (lf 4228128799) (lf 131954818023496) (lf 4228128799) (lf 4228128799)) (lf 12685058221) (lf 69825498701915) (lf 3195205)) (node (lf 30239724199971) (lf 954875284410613892) (lf 1117024664621465800) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 1089553) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 127008023109831) (lf 7315742765)) (node (node (lf 1187977) (lf 12080021521) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 6375989319) (lf 1040475)) (node (node (lf 119307280507029) (lf 126455917625396) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703145) (lf 123709622509721) (lf 3227927)) (node (node (lf 53328528793625) (lf 128657491050586) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309487) (lf 140202699579551) (lf 3424597))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (lf 128104447385737) (lf 128107668906181) (lf 62129856897103)) (node (node (lf 46731190509587) (lf 15033171985) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 62128917192783) (lf 17114718399)) (node (node (lf 120407060603027) (lf 139650191573046) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455803985946) (lf 14832853147) (lf 3162407)) (node (node (lf 11476967587) (lf 136355548954736) (lf 11476967587) (lf 11476967587)) (lf 12953559225) (lf 7315431461) (lf 3514795))) (node (node (node (lf 630813) (lf 1105937) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 120410416455883) (lf 131407411994831)) (node (node (lf 1237015) (lf 12886147096) (lf 1237015) (lf 1237015)) (lf 34638441930775) (lf 1794261) (lf 1144050660901912768)) (node (node (lf 10805813403) (lf 15033958496) (lf 10805813403) (lf 10805813403)) (lf 106115557187741) (lf 14832853205) (lf 3522869)) (node (lf 99517413499043) (lf 4899512387) (lf 127558852591782) (lf 3342701))) (node (node (node (lf 9961593105864873607174) (lf 14630838362) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 7315628109) (lf 1657386792662171696)) (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 121510599237781) (lf 3326217)) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (lf 34638576148527) (lf 53332690001951) (lf 3162439)) (node (lf 88858040197222780681601030) (lf 56629748359235) (lf 1117024664621220008) (lf 3506553))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (lf 100617059377319) (lf 56630687948871) (lf 131407546245291)) (node (node (lf 1433735) (lf 15704580202) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14027432133) (lf 2039929)) (node (node (lf 7895918115861830975622) (lf 131952670539816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279021593) (lf 188022797295686) (lf 3293453)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 11732412989545260630046) (lf 52232909938719) (lf 3408201))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (lf 10920724719606218145800) (lf 44535120453701) (lf 132507057873101)) (node (node (lf 1543675923) (lf 12483436602) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 14966989007) (lf 1702429935492874298)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 119311307448473) (lf 3522847)) (node (node (lf 106113677893785) (lf 128657893703776) (lf 106113677893785) (lf 106113677893785)) (lf 140200551833775) (lf 9371954918370892693662) (lf 3408215))) (node (node (node (lf 79790579942186610048679940) (lf 15435874309) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 15704662122) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 101553901283135817486237712) (lf 2089185)) (node (node (lf 837756402579759250) (lf 119859250413626) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637226) (lf 1810525) (lf 3522857)) (node (lf 2751766563) (lf 7121298999747529801888) (lf 1892455) (lf 3506533))) (node (node (node (lf 1679505) (lf 12214919222) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 129206509461699) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 123155503644696) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036613654) (lf 1761427) (lf 3227907)) (node (node (lf 12684894365) (lf 17047224446) (lf 12684894365) (lf 12684894365)) (lf 12685107373) (lf 15101304989) (lf 3309885)) (node (lf 1368103) (lf 5704851525) (lf 136904835915977) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 118210990497987) (lf 130857723322538)) (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 15906480325) (lf 25233924152)) (node (node (lf 18143619768341) (lf 102266661453876) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297269) (lf 122609976533143) (lf 3244303)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 123710025195727) (lf 3162443))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (lf 128104447402149) (lf 1477224663142154248) (lf 1080994218401956012)) (node (node (lf 1220755) (lf 13422960712) (lf 1220755) (lf 1220755)) (lf 11215841098488869093392) (lf 16040714443) (lf 15839494332)) (node (node (lf 7969822190145161560200) (lf 117659958689846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594024) (lf 9150593986187843240088) (lf 3359011)) (node (node (lf 8265006124671624773776) (lf 128658296356966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588483047582) (lf 53332555735073) (lf 3539287))) (node (node (node (lf 6198790635083801870468) (lf 16107044869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361732267) (lf 8560262142083443769480) (lf 132507192090855)) (node (node (lf 117110136283283) (lf 16644186232) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 123709085556937) (lf 2040049)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 51133398294605) (lf 3244337)) (node (lf 29140078370853) (lf 1450199766641705027) (lf 196819494158374) (lf 3424615))) (node (node (node (lf 1417373) (lf 1572999) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 1053955576194228418) (lf 9372026984762365821102)) (node (node (lf 47832447049751) (lf 136349643374616) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 1744981) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953559221) (lf 1826911) (lf 3547567)) (node (lf 30239724216359) (lf 117111747322053) (lf 136905372803241) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 1089543) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 127008023060679) (lf 1941613)) (node (node (lf 270353) (lf 10201735192) (lf 270353) (lf 270353)) (lf 11879702695) (lf 5436465223) (lf 16711884985)) (node (node (lf 10330428900450345582600) (lf 117659824472116) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107875993) (lf 136903762043093) (lf 3391763)) (node (node (lf 8191210140627843104918) (lf 139652339056726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117047) (lf 140202699612367) (lf 3342673))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 128104984289445) (lf 128107668906183) (lf 62129856929871)) (node (node (lf 1220629) (lf 14362484822) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 8781650092566125297862) (lf 8523604031)) (node (node (lf 10404369013426501156891) (lf 128655075131446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228358203) (lf 12765570287955624935450) (lf 3195173)) (node (node (lf 2617548835) (lf 131957099724906) (lf 2617548835) (lf 2617548835)) (lf 106115691323553) (lf 1585320401323032608) (lf 3375457))) (node (node (node (lf 368657) (lf 17046683653) (lf 368657) (lf 368657)) (lf 102816082649251) (lf 12175328513094859710530) (lf 132507192058063)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 8855446076609906933904) (lf 1974465)) (node (node (lf 4093878293) (lf 14228652116) (lf 4093878293) (lf 4093878293)) (lf 1423171021246398492) (lf 12839366271999406604316) (lf 3391797)) (node (lf 88253503491431971867082756) (lf 1630403) (lf 131407143297191) (lf 3359083))) (node (node (node (lf 253969) (lf 14362001415) (lf 253969) (lf 253969)) (lf 12684992683) (lf 6241787981) (lf 62129856716849)) (node (node (lf 100615582834835) (lf 102265856147496) (lf 100615582834835) (lf 100615582834835)) (lf 31339772813353) (lf 186922681532436) (lf 3383707)) (node (node (lf 6375612447) (lf 136352864600136) (lf 6375612447) (lf 6375612447)) (lf 12685058205) (lf 53332690034719) (lf 3227973)) (node (lf 56628003266595) (lf 954875284611965060) (lf 1117024664621465768) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 1187973) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 7896134315035445444742) (lf 7584194637)) (node (node (lf 1319057) (lf 12080783412) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 7449731143) (lf 1040443)) (node (node (lf 88520954912905) (lf 128654940913716) (lf 88520954912905) (lf 88520954912905)) (lf 106115288703129) (lf 136903762043081) (lf 3277079)) (node (node (lf 53328528777241) (lf 131956025983066) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309471) (lf 9371954918371161194702) (lf 3473749))) (node (node (node (lf 1368199) (lf 14630469637) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 128106595131529) (lf 62129856897071)) (node (node (lf 46732801122323) (lf 15033573472) (lf 46732801122323) (lf 46732801122323)) (lf 31339638464533) (lf 53331750395977) (lf 17114587327)) (node (node (lf 120409073885339) (lf 12886425658) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 121510733373595) (lf 3211559)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (lf 106115557105825) (lf 23891640388) (lf 3375461))) (node (node (node (lf 630829) (lf 1187975) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 129206509478091) (lf 131407411994799)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 1745091) (lf 3162371)) (node (node (lf 10537361557) (lf 15436611686) (lf 10537361557) (lf 10537361557)) (lf 12953559227) (lf 121510733455517) (lf 3359031)) (node (lf 99517413531813) (lf 46734412128323) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 14027432139) (lf 1657386792661942320)) (node (node (lf 118209782161559) (lf 119858042454056) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 121510330671253) (lf 3178765)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (lf 34638576148511) (lf 69825498701903) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 47834058006599) (lf 1925227) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309947) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 98530627489893313900199942) (lf 130307900137643)) (node (node (lf 1695879) (lf 16107044871) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 14832771277) (lf 3080313)) (node (node (lf 7896026202252887867526) (lf 136350717116456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719541) (lf 188022797295638) (lf 3326221)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (lf 11732696719070832476190) (lf 69825364418639) (lf 3424585))) (node (node (node (lf 1122437) (lf 12214255621) (lf 1122437) (lf 1122437)) (lf 10920724719606218129416) (lf 40136939708425) (lf 132507057873069)) (node (node (lf 1234000593027235859) (lf 1572881) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 8781505959783715651750) (lf 16040730831) (lf 1941725)) (node (node (lf 7969822190145161576596) (lf 12886392886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 123709622395033) (lf 3178785)) (node (node (lf 123705863938201) (lf 131956428636256) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833759) (lf 1843297) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 15436128358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 83417800140907063963435012) (lf 16107044881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608667668) (lf 114912858317001) (lf 2089153)) (node (node (lf 981871590655615122) (lf 123157785346106) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 53332555817045) (lf 3162411)) (node (lf 29140078338083) (lf 1597507) (lf 61029808136231) (lf 3539301))) (node (node (node (lf 1286277) (lf 12482723847) (lf 1286277) (lf 1286277)) (lf 4094042157) (lf 129207314800843) (lf 9372026984762366017742)) (node (node (lf 30238650327059) (lf 126454038577176) (lf 30238650327059) (lf 30238650327059)) (lf 105015642742935) (lf 1794243) (lf 3318163)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 12685107357) (lf 14832804045) (lf 3211583)) (node (lf 25841275035683) (lf 5704884293) (lf 136904835915945) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 127007083520195) (lf 1071986469458493610)) (node (node (lf 927837191354318982) (lf 17046683655) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 15906611405) (lf 25233924152)) (node (node (lf 10330428900450345598996) (lf 12886376500) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115288719529) (lf 999917878962077846) (lf 3260687)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 140202833862875) (lf 3195211))) (node (node (node (lf 1105927) (lf 1572869) (lf 1105927) (lf 1105927)) (lf 128104984289447) (lf 1477224663142137864) (lf 1957999)) (node (node (lf 10403111059) (lf 14227767313) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 14966972615) (lf 2089087)) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 9150562459341049888920) (lf 3391779)) (node (node (lf 8265006124671624741008) (lf 131956831289446) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371806279240076607646) (lf 1585320401457348688) (lf 3391835))) (node (node (node (lf 7379382255801213173892) (lf 16107217008) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 8560262142083443753096) (lf 140203907735787)) (node (node (lf 99516339658901) (lf 17046683665) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 132505178579145) (lf 2040033)) (node (node (lf 2214830101) (lf 136351925076026) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 51133398294557) (lf 3309873)) (node (lf 3020234789) (lf 13356277955) (lf 131407277777095) (lf 3457383))) (node (node (node (lf 1679517) (lf 13422878792) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 1679437) (lf 9372026984762097385646)) (node (node (lf 84022336846697872777953286) (lf 139648178307096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 51132995510293) (lf 3482023)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 12953559213) (lf 53332690034775) (lf 3490115)) (node (lf 56628003282983) (lf 918844288368394372) (lf 132506789159081) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 1106053) (lf 1597587) (lf 1597587)) (lf 8486322024707362447494) (lf 127007486173379) (lf 7584194667)) (node (node (lf 401425) (lf 11274616849) (lf 401425) (lf 401425)) (lf 12819243183) (lf 6376005711) (lf 136904768684216)) (node (node (lf 88520954929301) (lf 119858847760436) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297257) (lf 119311441764505) (lf 3522835)) (node (node (lf 1318945) (lf 123159932829786) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 140202699612319) (lf 3375445))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (lf 101716168319113) (lf 128106595147913) (lf 62129856929839)) (node (node (lf 29138736029715) (lf 14630469649) (lf 29138736029715) (lf 29138736029715)) (lf 8855234388183685070992) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 102815008792731) (lf 131953610063926) (lf 102815008792731) (lf 102815008792731)) (lf 4094124075) (lf 122610379350219) (lf 3227941)) (node (node (lf 1306066984232058915) (lf 136355146301546) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12953575601) (lf 15101321425) (lf 3440993))) (node (node (node (lf 630801) (lf 17046741118) (lf 630801) (lf 630801)) (lf 129204361715875) (lf 12175328519692063703115) (lf 140203907735759)) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 8855446076609772716176) (lf 1843393)) (node (node (lf 6241361941) (lf 14362869846) (lf 6241361941) (lf 6241361941)) (lf 106115557187765) (lf 15101305051) (lf 3473717)) (node (lf 95119098552483) (lf 1663171) (lf 130857454854342) (lf 3391851))) (node (node (node (lf 385041) (lf 14362402902) (lf 385041) (lf 385041)) (lf 15906218155) (lf 6241755205) (lf 62129722499121)) (node (node (lf 118207768879251) (lf 12886278184) (lf 118207768879251) (lf 118207768879251)) (lf 31339772813337) (lf 1531274456545656852) (lf 3211529)) (node (node (lf 4228112411) (lf 139651399532616) (lf 4228112411) (lf 4228112411)) (lf 7084401006900703232156) (lf 53332690001999) (lf 3293509)) (node (lf 56628540137507) (lf 1630279) (lf 1080992019110232232) (lf 3449251)))) (node (node (node (node (lf 73733) (lf 10201636888) (lf 73733) (lf 73733)) (lf 22542605918217) (lf 8486466154191170060422) (lf 7584194605)) (node (node (lf 1450129) (lf 12214255633) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 7449862223) (lf 876635)) (node (node (lf 119307817394325) (lf 131953475846196) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184565) (lf 119311441666201) (lf 3326231)) (node (node (lf 10625473221738958618640) (lf 136354072559706) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3490133))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 128107668971721) (lf 69826572574799)) (node (node (lf 29139004497941) (lf 15435874321) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674337476644) (lf 62128917192781) (lf 140203706269886)) (node (node (lf 102815008776339) (lf 109963645616186) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 14967070875) (lf 3227943)) (node (node (lf 93469629776035) (lf 139654620758136) (lf 93469629776035) (lf 93469629776035)) (lf 12953559217) (lf 23891640356) (lf 3391845))) (node (node (node (lf 9887797121271134814212) (lf 10201653272) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 120410282221763) (lf 140203773485263)) (node (node (lf 47830433718291) (lf 116558433779736) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973103861798) (lf 1745043) (lf 3187075)) (node (node (lf 12684861595) (lf 15705047146) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 14832853197) (lf 3391803)) (node (lf 774711505958748292) (lf 5167947843) (lf 130857387475110) (lf 3309935))) (node (node (node (lf 1433745) (lf 15435874311) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 13758980293) (lf 1657386792527724592)) (node (node (lf 100615985488019) (lf 123156577386536) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 990910679573102740) (lf 3195149)) (node (node (lf 86441664369572614550798358) (lf 126458065109076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705591) (lf 69825498701855) (lf 3227975)) (node (lf 96218610196643) (lf 56630151028807) (lf 7449976939) (lf 3162491))))) (node (node (node (node (node (lf 1204357) (lf 3342715) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 98531217785703672605851654) (lf 131407411765419)) (node (node (lf 1433759) (lf 16107233392) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 15906513101) (lf 25233924152)) (node (node (lf 7896026205551422750854) (lf 139649252048936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974313) (lf 188022327394326) (lf 3162383)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 69825364418591) (lf 3457353))) (node (node (node (lf 1220741) (lf 12214902838) (lf 1220741) (lf 1220741)) (lf 97318121824421) (lf 1477224663142154308) (lf 15906726093)) (node (node (lf 10134659219) (lf 1573009) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 13893198023) (lf 1941693)) (node (node (lf 7969822186296669536392) (lf 109963377180726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 136903761928345) (lf 3244321)) (node (node (lf 123708011454617) (lf 136354475212896) (lf 123708011454617) (lf 123708011454617)) (lf 7084410014100092207262) (lf 53332690051153) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 15704342533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438747488291) (lf 8560226109437932765320) (lf 110620845065368920025317422)) (node (node (lf 99516071190675) (lf 16107315312) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 123709085573321) (lf 17114734817)) (node (node (lf 981886983818403986) (lf 126456320278586) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 53332555817037) (lf 3178801)) (node (lf 3020202019) (lf 4765294659) (lf 196819964190790) (lf 3359079))) (node (node (node (lf 1417349) (lf 12483354682) (lf 1417349) (lf 1417349)) (lf 7315267629) (lf 129207314768067) (lf 9372026984762366017710)) (node (node (lf 47830836371475) (lf 128653061865496) (lf 47830836371475) (lf 47830836371475)) (lf 104465954168998) (lf 1794195) (lf 3350935)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 106115557138605) (lf 14832803997) (lf 3277119)) (node (lf 30239321546787) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 118211393167559) (lf 129758144315562)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 8707854109071898132676) (lf 16712016089)) (node (node (lf 10330428896601853558792) (lf 109963242962996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115288719513) (lf 123709622509781) (lf 3293455)) (node (node (lf 14966579351) (lf 131955757547606) (lf 14966579351) (lf 14966579351)) (lf 106115691372719) (lf 123710025195679) (lf 3342667))) (node (node (node (lf 73735) (lf 1572997) (lf 73735) (lf 73735)) (lf 128105521160359) (lf 128106595147973) (lf 62129856929895)) (node (node (lf 1237139) (lf 14228267092) (lf 1237139) (lf 1237139)) (lf 132503030849705) (lf 16040714439) (lf 8523735135)) (node (node (lf 32437539397651) (lf 123157516910646) (lf 32437539397651) (lf 32437539397651)) (lf 9150449853405299277976) (lf 9150593986187843141784) (lf 3522851)) (node (node (lf 8265006124671490523280) (lf 136354877866086) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953575613) (lf 1585320401457348640) (lf 3342685))) (node (node (node (lf 7379454313395251101828) (lf 16643981317) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 1663051) (lf 132507192090831)) (node (node (lf 117108525703317) (lf 17046839422) (lf 117108525703317) (lf 117108525703317)) (lf 101167217803412) (lf 132506252353737) (lf 2040001)) (node (node (lf 4093911069) (lf 139650460008506) (lf 4093911069) (lf 4093911069)) (lf 33539064504365) (lf 53332555767885) (lf 3326257)) (node (lf 3557105701) (lf 13624713411) (lf 131407277777063) (lf 3506535))) (node (node (node (lf 1679533) (lf 14227767303) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 5167996997) (lf 1974385)) (node (node (lf 84023517438318590189256710) (lf 98967321215016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 186923151433796) (lf 3514795)) (node (node (lf 2214846487) (lf 128656283091016) (lf 2214846487) (lf 2214846487)) (lf 12953559197) (lf 53332690034767) (lf 3178821)) (node (lf 56628540153895) (lf 954873085387358340) (lf 136904835670185) (lf 3375481)))) (node (node (node (node (lf 1597603) (lf 1187845) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 127008023044291) (lf 7315742797)) (node (node (lf 663569) (lf 11275477032) (lf 663569) (lf 663569)) (lf 16040468655) (lf 5302214727) (lf 1040491)) (node (node (lf 84122774184073) (lf 123157382692916) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297241) (lf 123709622509769) (lf 3227925)) (node (node (lf 53328528793629) (lf 126458467762266) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117023) (lf 140202699579599) (lf 3391829))) (node (node (node (lf 1122439) (lf 14228168788) (lf 1122439) (lf 1122439)) (lf 128105521160357) (lf 128107132035269) (lf 69826572574823)) (node (node (lf 46730922074131) (lf 14630920282) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320592) (lf 53331750412365) (lf 17114718431)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 4228341803) (lf 14832853195) (lf 3309861)) (node (node (lf 11208532131) (lf 139653681234026) (lf 11208532131) (lf 11208532131)) (lf 12953575585) (lf 8302034753247350751392) (lf 3490145))) (node (node (node (lf 368669) (lf 1187847) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 113813212455107) (lf 140203773485287)) (node (node (lf 7822230220957683957892) (lf 102264782405656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638441930791) (lf 1761493) (lf 16175079617)) (node (node (lf 6241624093) (lf 14631305306) (lf 6241624093) (lf 6241624093)) (lf 106115557187757) (lf 121510733455565) (lf 3506485)) (node (lf 99517145063587) (lf 1613893) (lf 130857454854310) (lf 3309933))) (node (node (node (lf 647185) (lf 14630469639) (lf 647185) (lf 647185)) (lf 11879686309) (lf 7315497029) (lf 1657386792662171728)) (node (node (lf 100615985504407) (lf 116559507521576) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136309) (lf 14832803989) (lf 3227913)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 69825498701911) (lf 3342661)) (node (lf 56628540203047) (lf 47833655337027) (lf 1117020816129196200) (lf 3473785)))) (node (node (node (node (lf 172037) (lf 11275378728) (lf 172037) (lf 172037)) (lf 10920724719606218145828) (lf 8486466157489704943750) (lf 13429734148749316948012)) (node (node (lf 1712273) (lf 12215001142) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 14027448523) (lf 876603)) (node (node (lf 119309428007061) (lf 136351522422836) (lf 119309428007061) (lf 119309428007061)) (lf 101716973658265) (lf 136904298930389) (lf 3490073)) (node (node (lf 106113677910169) (lf 139652607492186) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866543) (lf 9371954918371161194654) (lf 3539285))) (node (node (node (lf 1122313) (lf 15033171973) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 128107132035209) (lf 69826572574767)) (node (node (lf 46731190542357) (lf 15436226662) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337476628) (lf 62128917192777) (lf 2089209)) (node (node (lf 120409073901723) (lf 116560715481146) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 14698504347) (lf 3309863)) (node (lf 1351717) (lf 12953559201) (lf 23891312676) (lf 3424613))) (node (node (node (lf 1286289) (lf 11275395112) (lf 1286289) (lf 1286289)) (lf 1053944579064430763) (lf 129206375243971) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973103861782) (lf 1794263) (lf 3195139)) (node (node (lf 14832345243) (lf 16107700336) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 14832853149) (lf 3178813)) (node (lf 810742502000967812) (lf 5704818755) (lf 132506789404873) (lf 3342703))) (node (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 14832738507) (lf 16175194345)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 1761367) (lf 3244301)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 69823216672815) (lf 52232909938767) (lf 3342663)) (node (lf 100616656707747) (lf 56630687899719) (lf 13355938164705535279146) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24944dfc2f71219 0x270e17882cb1383 0x624e2c2010bb1 0x4a24e3c4e109c6) (w 0x1c2403c49c98626 0x1b7c40187089397 0x7dc4e6c00500f2 0x1b144ac49cf83ea)) (q (w 0x274e1f1896a93a3 0x1c24eac3550689 0x171a4ebc6290c4e 0xfd428149d98f8e) (w 0x1e463ff879093b7 0x277637987ef0d09 0x1e4438349df8f42 0xd0c1c689588f23))) (q (q (w 0x278e0df85bc93c3 0x20343ad49e58c26 0x1a2c16e87ef13cf 0x27ae3ff86fa93d3) (w 0x144f6c05d0db6 0x27c6233860e93df 0x17224f9c6db0009 0x1b8437e49f58c5e)) (q (w 0x1c244fcc05d13ef 0x197c32e808c8e13 0xd8c230807093f7 0x22ec4208699132a) (w 0x27fe1ad895893fb 0x1a644ca813b13ad 0x197425589a90c1e 0x21ec42082a3011a)))) (q (q (q (w 0x26a2500c1891176 0x27864ca869913c2 0xd0c50089d70c15 0x22ec42089e10276) (w 0x120403849e193fe 0x27fe305861104fa 0x183c4eb83650691 0xd241b289fc9403)) (q (w 0x278445d88411402 0x28061b289d693fb 0x26a44f083a10695 0x21045004a0393fa) (w 0x26a450189fb0c16 0xd2443d88bb13fa 0x157403849e193c2 0x139c272801893f7))) (q (q (w 0x140e889ec93fb 0x276637989d893db 0x13c2501c6f30f29 0x27444d44a058176) (w 0x25ea504c699140f 0x280c3d049d393a6 0x282e1f184ee9407 0x1f02506c0e305bd)) (q (w 0xe2c1a24a0f8dda 0x284e05982c09423 0x210434c89fd1329 0x281c4f0825910f6) (w 0x285605984f093c3 0x245a50bc7e90f99 0x273a50cc8e30182 0x1fc250dc0eb01d2))))) (q (q (q (q (w 0x287e3de8a1d9012 0x27844d18697140d 0x18543e985fe93c3 0x6f23e9c7ef0de6) (w 0x2324f2c9e503c6 0x17942ec4a078546 0x9643084a218402 0x281e2578a069447)) (q (w 0x1f1a512c3e30b7d 0xc2c1754a27901a 0x287650e87529453 0x1fb43be4a2b8d16) (w 0x28be20985d8945b 0x100c281849d0b8d 0x1bb43fb868c9463 0x28d63de85be9467))) (q (q (w 0xb02519ca330e81 0x1a3251bc021003e 0x28dc4104a398fde 0x1cf63f6873c946f) (w 0x28ee3c387e90fed 0x28d63f886e91469 0x28f63f987f50fc9 0x28fe2e38a270fdd)) (q (w 0x1e5a520c80d1015 0x1e0e3c18a439012 0x1e6a522c7b90ead 0x291e27987c10fd2) (w 0xbaa524c6ef0f39 0x1d4c1604a4b860e 0x293634587f11012 0x1a22527c36d00e1)))) (q (q (q (w 0x29463cb86e90fe2 0xaf23acc6f10eb1 0x18b42eb4a539456 0x8c00f84f294ab) (w 0x1d06376874094af 0x29663fb8a170b91 0xd1252dc3610689 0x1bac3f94a5d86b6)) (q (w 0x29863dc871e94bf 0x1a240898a638ff2 0x299e40487bc94cb 0x1a22534c8090ea5) (w 0xd4a535c6ef0ff2 0xfd42e3475f8ebe 0x29be37587b494db 0x202a538c29f0119))) (q (q (w 0x104c2ea4a7393ba 0x29de1ce834494eb 0xba253cc2070bad 0x18dc2e44a7b870e) (w 0x29fe1ff85ca94fb 0x16fa540c6370b8d 0x1ef4541c0230042 0x2a1634287f10dd2)) (q (w 0x2892543c57b0d69 0x1bc43a14a89948e 0x1bcc3e385ca8de3 0x15ac2d847439472) (w 0x10b2545c4bf1473 0x16ac2164a8d897e 0x2a46367882c951f 0x2a4e37687c11505)))))) (q (q (q (q (q (w 0x1c4254ac4bf0b61 0xb2a373c0790dce 0xab41e1471186aa 0x8400f8a4c952f) (w 0x2a6e1ff85c69533 0x1d9e38687db0ecd 0x213a54ec0790706 0x1eea542ca91150a)) (q (w 0x20343d04a91944e 0x295c549879a953f 0x1e963fa87a49527 0xbaa549ca931069) (w 0x1f042df4aa183c6 0x175a376c79b0dda 0x290c3f8479b83c6 0x2a8e0f182dc8f83))) (q (q (w 0x1772552c56d0b5d 0x1fdc3424aa783c6 0x1e1e3f487869553 0x1a1252fca5f0d09) (w 0x1e5c555c6e90fe2 0xbaa557c4f3155b 0x7f411f4ab183fe 0x2a6617b8a989567)) (q (w 0x175255aca1f0d09 0xdac1664ab78822 0xc940d381289573 0x27ee2af89fa9577) (w 0x2af617e80410225 0x1c255fc48907e1 0xdbc52745638ac6 0x2b061038240949f)))) (q (q (q (w 0x2b0e1e7847d07e1 0x13c23c5c7ff0f15 0x140a562c7f91492 0x1b744f94ac787fe) (w 0x2b2652385ba93e7 0x13c2565c3e30b75 0xc043444acd8182 0xf0c1c3889e959f)) (q (w 0x26c17882f715a3 0x73c5124ad3813a 0x2b5e37d805c95ab 0x140a56cc69f1145) (w 0x18545654adb8aee 0x2b7e0f185c895bb 0x2b8610b8017083d 0x23c06d80df139d))) (q (q (w 0x229a571c857102e 0x27743e34ae5861a 0x13ca573c5c913bb 0x78c5734ae98182) (w 0x1a5c36088ce95cf 0xaaa576c8c315d7 0x2bbe141808f0e92 0x2bc615f815709e1)) (q (w 0x1402e83e70172 0x1b8436f86fd0ee2 0x108c11d82f115de 0x19e40f183c708e2) (w 0x1f942e485c70cee 0x1fcc37986eb0f8e 0x26404786850fde 0x1d4c42b8817013a))))) (q (q (q (q (w 0x2b8237ec2190f2e 0x8f41218447062a 0x1f442d851b0bde 0x27c04e809900fe) (w 0x19dc4ec87e08a37 0x22cc45d83ff097e 0xf8c45785130a3e 0xf5c2e1851b1156)) (q (w 0xf9c05b810e8a27 0x1bd43ba8005008e 0x1b843728ae30db6 0x1cdc449889f0dba) (w 0xc7c18387310e66 0x1bf4178889b03a6 0x108c24982630476 0x78c0d983c708e2))) (q (q (w 0x17242e386770cf2 0x1bbc3e387e50e3e 0x1fcc3fc86f30dd6 0x144c46586850fde) (w 0x27404c808f0b76 0x1ef40df8857102e 0x231c30a862f0432 0xb82289c8c315da)) (q (w 0x143c44988b301c6 0x146e45782f10a42 0xfd428fc0e30a0d 0x145c22388931166) (w 0x146c1f188ab0a4a 0x26411e824303c6 0xf5c0df809f013a 0x1744f587388a37)))) (q (q (q (w 0x98c143814d03f6 0x19f433b810f0222 0x6cc2838423084a 0x38c42b8817011e) (w 0x22cc17d80e305c2 0x22bc290850f1126 0x179c4558acb07c2 0x22fc10c87bd0a36)) (q (w 0x1bcc3d0875b0b72 0x1fcc37587e50fde 0x1a143fc86ef0e3e 0x109617d82e08847) (w 0x173c35e837705c5 0x27404c823b0486 0x143e17882e085c7 0x15ac2bb88cf05c6))) (q (q (w 0xb8e45988bb0a0a 0xafc1a683c3114d 0x2cc29480d11136 0x26412181210bce) (w 0x146e1bb809d0136 0x1af2370c70900f1 0x19ce31686731472 0x146c372c325114d)) (q (w 0x364341875305ba 0x1e8417180e31126 0x1a143f786f30eb6 0x14a228dc8b3037e) (w 0x48444d85e701a2 0x146c17882f70486 0xb8c06c80e31126 0x6fc04e809b0132))))))) (q (q (q (q (q (q (w 0x1bcc3d0875b0d06 0xb8e45986850fde 0x8ec2f386e50a5d 0x26417181e3047a) (w 0x1a0c45f81bf013a 0x66c08642e38846 0x1cc402e81d3017a 0x7ec39c86dd0df6)) (q (w 0x145413182871126 0x12fc457867d0cee 0xbc44558acb07c2 0x6cc11e823b0bce) (w 0x27404c808f03c6 0x8640df8857102e 0x224a28dc5b9117e 0x2b2c4578515084a))) (q (q (w 0x143c12185e71156 0x6fc04e80990a36 0x1d6c2dc88bf0f7a 0x1bac3f287ef0de6) (w 0x1fe4377871f0fe6 0x143e21188bb0d0a 0x206c11d8201138d 0x6fc04e809910b6)) (q (w 0x1740cd86728a37 0x1e438386dd0df6 0x233c16e80df06ee 0x18cc31886351126) (w 0x12fc45786770a2a 0x205c0478acb07c2 0x1bcc3ad85b910ae 0x1bac3f287b50fde)))) (q (q (q (w 0x19ce13186850fe6 0x2642f38413088d 0x200c36f46e5813e 0x36c002873b0dbf) (w 0x18d444981b303f6 0x19f433b85150ce6 0x2b2c1ec84bf115e 0x146c17886e51156)) (q (w 0x108c45d82e30a1e 0x1a143f986eb0fca 0x8643de8857102e 0xb8e2dc83d7117e) (w 0x227c1038ae50475 0x26457688c705c6 0x22fc0df88c3013a 0x18542dd42e38a26))) (q (q (w 0x108c57588c68847 0xb8e17188c30f7a 0x232c2f286930485 0x26428988bf05c6) (w 0x229a171c1bf013a 0xd8456c431d863a 0xc74289c2cb0a1f 0x73c44d81bf1186)) (q (w 0x230a18ec2e3112e 0x143c16845138a26 0x18d61f285ba8a37 0xdac45346178c2e) (w 0x226c0df85128ce7 0x144e1718897039e 0x14544558acb115d 0xc1444f46938a3a))))) (q (q (q (q (w 0x7bc2e546e5914e 0x1bf633982d08dd7 0x22ca384c6130d55 0x1b44463473189ae) (w 0x145c4558acb0c2a 0x226c0df86fc8a2f 0x1bf61718897039e 0x13bc30985430d55)) (q (w 0x154427847378b76 0x1b6c36e86fb00ba 0x23c39b83df000a 0x1b6e30b8857102e) (w 0x28436d85171175 0x1bf405982c701aa 0x1e5c461805f1036 0x144c39888af1136))) (q (q (w 0x73c0e681c31166 0x145e3de82e3112e 0x13bc2a1850f0d55 0x1a4c45786130b72) (w 0x230c45985170a2a 0x73c44d87bd0f2e 0x146a28bc2e3112e 0x143c44d451b823e)) (q (w 0xb8c44b850f839e 0x2ac06a46939186 0x206c28d869305a2 0x73c44d81bf00be) (w 0x146e46182e3112e 0x6fc28d86730595 0xb8c44b81cf1136 0xc14170889e8a37)))) (q (q (q (w 0xbc4087821d114e 0xf641fb8428843b 0x87407186e487ef 0x1d6c0e7889b0166) (w 0x1bbc38f87ef0de6 0x144c178868b0ff2 0x232c28b82e3112e 0x226c0df82d1063a)) (q (w 0x8761718897039e 0x87444980d105a1 0x146c0e7889b037e 0x225c28782e3112e) (w 0x172210ec8c305c6 0xc0c34642e38c5a 0x876555821c863b 0x19da214c4bf0cf9))) (q (q (w 0xd84168450f897e 0x1bcc3dd85bc8a27 0xf8c52345179016 0x1ef42de451b9596) (w 0x19ce34487f10dd2 0x229a349c20d0bb9 0x2ad42de46db8d8a 0x1b961a686aa8dbb)) (q (w 0xbaa377cab51449 0x139c0a146fb862a 0x1cc654f87508dfb 0x12fc39bc56d0b59) (w 0x1dc62a18a0a8ea3 0x3042828731057d 0x1e84282473181c6 0x1dd607186f38de6)))))) (q (q (q (q (q (w 0x1f1e2828a6b0f51 0x5123f0c0e30a09 0x2c603d805f0162 0x13c2405c6a11145) (w 0x2a7c3f749eb94a2 0x294636185689473 0x1722535ca6f0fe5 0x3ec0944a6f83ea)) (q (w 0x2b6606089ea9557 0x2b8607d830f0251 0x203c571c7f50f95 0x2bae25f85ac95cb) (w 0x1a12576c0c10581 0x2bce5758aef94d6 0x282a57ac6130b75 0x228a374c6e90f2e))) (q (q (w 0x73c2de4af78d36 0x2bee1bb82dc95f3 0x17ca57ec62f0b8d 0x2a7c3d94aff8826) (w 0x2c0606c85088f67 0x2c2581c0d905bd 0x2c635483450a72 0x874354c6150b79)) (q (w 0x1ede3dc87b6843b 0x229a582c7f90b66 0x2c640580b1071a 0x2c60588699119d) (w 0x1e9c3f487cd0b8d 0x2c445b480b8a06 0x2c1e06c81208163 0x141a51fca3f0d09)))) (q (q (q (w 0x1c2c03c4b0987fe 0x87610e88c28e17 0x1ba634286e90fe1 0x13a6009801709d1) (w 0x1e763ce8a45057d 0x1f0634287c109dd 0xd12461c7e90fcd 0xf8c2134a45815a)) (q (w 0x137c0584b0b897e 0x2c3e19283c2961b 0x22ca36dc6db119d 0xd1457b48b3961a) (w 0x2c0e1bb8b0295ef 0x229a3c2c7f50f09 0x1fd43df4b0d8d9e 0x1e663fa87988f7f))) (q (q (w 0x13c2588c1e30b95 0x1e0c2774b138216 0x12fc1ff83e3084e 0x4ac05381068f07) (w 0xe741774b158252 0x1114272841e962f 0x1f041eb83e31156 0x27c04c885b00fe)) (q (w 0x141a58cc5c309fe 0x2c644574b1b81b2 0x1bb637684ee9633 0x48419286d30be5) (w 0x111c3cb84f10166 0x1fc41eb80d91012 0x15dc34287c10a0a 0x26c04c86c5119e))))) (q (q (q (q (w 0x14ac2e188af013e 0x232c45d8b190a52 0x22cc27f85550a86 0x229c0588559161a) (w 0x2c3446589df07ea 0x1c343ed871a963b 0x15e438dc07901da 0x140c1468a1b0146)) (q (w 0x171c51885cb0a0e 0x1e5c3e687a109e2 0xf7c40487e9101a 0x1f043f887f70fde) (w 0x14ac0848b1d0d0a 0x23c40b85431632 0x155445d88cb10ae 0x156445784ff161a))) (q (q (w 0x182258cc8b30162 0x195c58ec6a50a6e 0x232c36088c7043a 0x67210ec0b1161a) (w 0x101c3be87ed0e4e 0x16bc249816f029a 0x23c28185050b5a 0x2c6a393c10910ae)) (q (w 0x874222812307ea 0x2cc3938577119e 0x1e5c3da87a109e2 0x1fd440688ab0f7a) (w 0xf5c1f183df1012 0x1f043f887f30fde 0x26c04c85430d0a 0x155445d88cb013e)))) (q (q (q (w 0x2c42ac88af161a 0x1b6a10ec8bf1166 0x1e841fa85030aee 0x14ac40688ab088a) (w 0x8743f783d707c6 0x2642a186850f82 0x156445784ff013e 0x2c42aa88bb1166)) (q (w 0x2c658c8b0d1196 0x8762e38a910b75 0x8721e7c3cf08d5 0x1ffc383421d87fe) (w 0x1c9e34f89468e0f 0x1bb23bec86b0119 0xec53846ed87c6 0x1ee43e785c68f2f))) (q (q (w 0x3dc17447898f12 0x1bc1ba48ab8722 0x124c281437580da 0x22fe2ba85b11167) (w 0x8d611b82350899 0x1c22b0c5610ac5 0x281a2b1c5670aca 0x28e428445678736)) (q (w 0x18aa467c3ff0d0a 0xbba538c06d00d6 0x81c1734a91841a 0x1de63ff87789633) (w 0x1d1a58dc6c512a5 0x2c7e15580790e0e 0xd2c1a1815d13fd 0x2b9e57382e693ff)))))))) (q (q (q (q (q (q (q (w 0x25f2379c6f30fdd 0xc34173820715ce 0x2c862bb850495cf 0x25ec3f7880d0f42) (w 0x18dc4c080d90dae 0xb9c573820712fa 0x2b9e342830d14f6 0x1af2591c56b0a09)) (q (w 0x1f343d08b2305c6 0x1fdc3f787e9101a 0x78c53d80d90d0a 0xc34173820712fa) (w 0x271a171cae7130a 0x20dc18682e703fe 0xb8e171897710e2 0x260a573c69912f1))) (q (q (w 0x8ea171c2e30d9e 0x2c8e33c81bf054e 0x25ea592c4b50889 0x1b4c4c04b278daa) (w 0x69c29281289653 0x5640d44b2b8092 0x78c11d4b2d82fe 0x19e42e481bf054e)) (q (w 0x1ef43f387cd0b7a 0x1fc43fb88090fd2 0x1a6426f8978965f 0x2614599c9771663) (w 0x2cc44c24b358d8a 0x6fc509812a9663 0x78c120823f0782 0x20343a9875b05c2)))) (q (q (q (w 0x1a1c3f887ef1012 0x1d2c155475385ee 0x1dcc25a87ed0cf6 0xf5c1e383e7088a) (w 0xfd411d81bf0b7e 0x29f454081e303ee 0x18743de87e70f9a 0x2cbc40487e90c36)) (q (w 0x108410c87f10fee 0x9641a1474b8c6e 0x1e2509c9c70f7b 0xe123c8c4c30f22) (w 0x18e431d80790ece 0x1d9e31685d4870b 0x15dc59bc6f30d09 0x1b5459cc98312f6))) (q (q (w 0x17bc06c8b351677 0x2cfe3628984967b 0x2cec59f4b3d967a 0x2d061388342967f) (w 0x41a5a1c5270d29 0xd6c1e18a450302 0x21c41718b3509fe 0x149459c8984968b)) (q (w 0x2d0c4c186c50ea6 0x12459e80d91252 0x61c4ea8911020a 0x13fc1718a45020e) (w 0x2d141de8871166a 0x38c17d81108ea7 0xfe01f804911ba 0x100c2008a1b1675))))) (q (q (q (q (w 0x1b144c28a8114fa 0x25f4456883510de 0x1f342f689810bce 0x260c34287f70fd2) (w 0xb8c4948b350bde 0x25fc32c85d48223 0x67c04684110d2e 0x1092522c871115e)) (q (w 0x81452288dd01c6 0x1fa43e68a7d12fa 0x1fbc406875b0fee 0x261459481e30d0a) (w 0x1c7c01f82410d8a 0x260c34287f90f72 0x2cd41e181950d9e 0xd6c08882e31252))) (q (q (w 0x109602488dc807f 0x18dc53e82db0d69 0x1b144c285771676 0x1fa43e682e31252) (w 0x1fcc3fa880f0fee 0x25f44ed85d885b7 0x1fbc40687a105b6 0x1a1436289850aee)) (q (w 0x27f44bc42db9306 0x29f44be82010d32 0x1b144c282db03c6 0x21c441b8b2b12f6) (w 0x1fa43e682b31302 0x1b3c4c186850fee 0x2cd43a9803f0222 0x4460718b3e807f)))) (q (q (q (w 0x2cd4367803f11ba 0xd0a01fc2e31252 0x12409042db8376 0x1d4e0dc81de8e3f) (w 0x276e054815b01ad 0x27f61a680b3057d 0x29164bb8b1b1661 0x1b144c286b30de5)) (q (w 0x237452280e305be 0x1fbc406875b064a 0x260c17189290d0e 0xfe01f82f1064e) (w 0xc9e142828305b9 0x1d22379c7ed0ee5 0x1dce155805d13ee 0xc9446e81111669))) (q (q (w 0x27de25c867a8223 0x1c0a36fc6df0009 0x284a381c05d0f62 0x18c44bf8871106e) (w 0xa9c384867c9427 0x16c42a181950786 0x284c4bb857715e6 0x1fa43f384bf06b6)) (q (w 0x1fcc3fa87b50fee 0x260c01f89650d0a 0x15dc5994a138d9e 0xf0c0ca85b1148b) (w 0x1ed4509867b054e 0x1fcc3f487f50fce 0x25ec25f86850fee 0x1b144c2835b0daa)))))) (q (q (q (q (q (w 0x1b3c4c1803f12ca 0xb8c49486cf0222 0xa3c14682dc807f 0xfe01f8b288223) (w 0x972147c4b50b61 0x1c1c03c42e384ea 0x284e12883428e0f 0x2c6e13282630579)) (q (w 0x1c2594c6130cf1 0x25fa311c6230c4a 0x62c1a246258d2e 0x1f5640487d48317) (w 0x1a12595c0490255 0x20d438882390e96 0x24a41c68985115a 0xfc1d883b5070e))) (q (q (w 0x2cc64be86cf1306 0x15dc06c850d12ed 0x1d6c35a82df0ad6 0x1fd44068435101e) (w 0x1a1c3f987ef0e96 0x20d4598891105ee 0xe1c4948377115a 0x1b3c4c183b1076a)) (q (w 0xfc1c689850c6e 0x944307474b92fa 0x25fc4fd84650eb7 0x25e430986150d56) (w 0x11043428699165e 0xe2c04688370e96 0xebc43888af0712 0x18dc36789830762)))) (q (q (q (w 0x25f401f838d130a 0x1ad2220c6d512f6 0x1094120474b948a 0x29f434381e305f6) (w 0x1d2a212c7cb0fe6 0x110421287f5101e 0x24a41bb86d512f6 0x1b3c4c183b5070e)) (q (w 0x26144c086370762 0x10964be803f071a 0x7dc220c57d163d 0x19dc53e86b504ce) (w 0x1f9c3e6880f0cf6 0x1fdc3f987e90fea 0x2c9c31b84bf0d0a 0x21bc4c0842512ca))) (q (q (w 0x12441bb8219115a 0x22bc1c4838b011a 0x24a41c6898510e2 0x1b3c4c1803f070e) (w 0x29d2212c6d312fa 0x15dc4bf89770cb2 0x1d9c53986b50d2e 0x1d2e4c184110bce)) (q (w 0x1f2e4388837138d 0x15dc58a87e111b9 0x8043e589770a52 0x24a4438838b0462) (w 0xe344c285a5070e 0x2b6c4bb4231807e 0x17723e5c3f50832 0xedc1d8862d0462))))) (q (q (q (q (w 0x261421286cf0f96 0xe241c5808d071a 0x8c601f8871115e 0x1f3623286590c11) (w 0x1a5c4bc861312fe 0x1fa43f386990cee 0x1d9a3f3c6850fee 0x1e843e587e70462)) (q (w 0x12fc34287ef101a 0x2341bb874b12ca 0x21c445783890716 0xfc212838d130a) (w 0x2c9c36789831302 0x278c388403f8da6 0x109623286088463 0x11123a5c4190bb9))) (q (q (w 0x1240944767898a 0x1f2e13782b68f43 0xf3a3f3c02b1585 0x9c4ed43cf88fa) (w 0x1fce04d8b2c8fd3 0x77a0eec02903b9 0xac1f941df8052 0xfb601583ec87e7)) (q (w 0x84a1f8c02b07e1 0xec10b42138076 0x6ae04d81aa842f 0xada0f0c02903c1) (w 0xe408342b7813a 0x84601d8210820f 0x41210ac03b0429 0xe408141058072)))) (q (q (q (w 0x1fd601e8a068207 0x1320d4c09b0351 0x26c0d7404d806e 0x12e01b804a835f) (w 0xad20d6c09b0359 0x9c06b42b5813a 0x35601380d481af 0x1352268c09f09a1)) (q (w 0xdc02744d5813e 0xfbe01583ee809f 0x106a20ec03d0839 0xf420f441b807a) (w 0x27e04f84d2883f 0x1f2a269c02b157d 0x9c43a947cb813a 0x7e00f80c48ea7))) (q (q (w 0x130a023c01d008d 0x7402140c5812e 0x7600e80448087 0xf9a022c0970981) (w 0xd420343e78046 0x101601a8404880f 0x7ea0fcc03303f1 0xc407641fb8066)) (q (w 0x74e01081d281db 0x672155c0950555 0xc4077419d8126 0x130618788aa81df) (w 0x2b62261c03d0acd 0xcc4e745678602 0x21be0188a1a906b 0x121c2c6370709))))))) (q (q (q (q (q (q (w 0x1c0402e40058dc6 0x1bfe37f805c8dc7 0x1e202ec70500b9 0x1c3c03c47018e1a) (w 0x1c1638a80a480f3 0x5f2052c7130149 0x1cac0da417d8e46 0x1c3e39781b48e1b)) (q (w 0xf2a0dac72d0369 0x201435143cb8eda 0x1c5640386a28e27 0x1a8a391c7fd0d45) (w 0x1ee43d446a39002 0xf2e3dc83ca8e57 0x5f2382c76b0e09 0x1dac387417d8ed6))) (q (q (w 0x1c36406870c8e1f 0x1eb2396c8090eb9 0x2024052472f9012 0x6d640481b4814b) (w 0x1d1239cc7ff0e71 0x1ffc39147458ffe 0x1cce40187328e47 0x1a8a3aec8030f19)) (q (w 0x1fb437b46a39006 0x1c5e3f687168def 0x1cd238cc7ed0e31 0x1fb400247358fda) (w 0x1b8e3ed86e2800b 0x1e2380c7db0e01 0x1da437c40798f62 0x1c763b4871c8df3)))) (q (q (q (w 0x1723a7c7690e9d 0xe400c405d8ed2 0x21604280188073 0x623b4c8110031) (w 0xdc00c402d805a 0xee01d8018806f 0x6201ec03d0031 0x20c00c40818102)) (q (w 0x1dae42c80188107 0x623b6c85b0031 0x219c00c478d90f2 0x1eb642f80188f53) (w 0x623d8c87f0031 0x218400c47b990ba 0x1fb643680188fb7 0x623fec8830031))) (q (q (w 0x222c00c47ff911e 0x200e43d80189003 0x62402c8630031 0x21c400c480790d6) (w 0x203643a80189013 0x23200cc8870031 0x3c046400d801a 0x46008808c801f)) (q (w 0x11a046c8150119 0xbc0214047805e 0x76017801c8087 0x10a017c091008d) (w 0x24400e40438122 0x11e012804c803b 0x13a025c0250095 0xa443e5404d804a))))) (q (q (q (q (w 0x1d4e0148752809f 0xb23b4c01b0ed1 0x9401b402d9026 0x1dae40c876a806f) (w 0x2323b6c81b0ed9 0xe1c52e408d9036 0x1e3641e878c8f97 0x1eb23d4c82b0f51)) (q (w 0x21143d847ad903e 0x1ee640e87b88f63 0x1fb23edc8230fb5 0x21243fe47ed9066) (w 0x1ffe42a87fe8ffb 0x200a400c8511001 0x209c40248039082 0x201e4178806900b))) (q (q (w 0x2032404c8371011 0x213400c480d9072 0x20460e685bc8033 0x9d630482750c21) (w 0x204e01e803b0bb9 0x2056014802705a5 0x49240dc06d0285 0x38c496483d81a2)) (q (w 0x264026484991c2 0x21360c78102809b 0x1a0633f86810c11 0x216604280810b45) (w 0x166e2cf80890b35 0x241c4d886eb1271 0xdf61be89248b3f 0x188e12c86230c15)))) (q (q (q (w 0x6f2375c20b0bb9 0x234242dc29d0542 0x235242ec2fb05f2 0x217642e88f10606) (w 0x217e06983690599 0x218625e84b90dc1 0x112a431c25913fd 0x1832433c4a3095a)) (q (w 0x15b44cf424b8496 0x261a435c9a91326 0x2622436c5710aee 0x21ac43689950b02) (w 0x1a6c34c894290d7 0x23bc17b88f090e3 0xbe417f890890eb 0x21e6343887590ea))) (q (q (w 0x21ee47a82ff1219 0x13c23aec75d08a5 0x15b4489487f8a8a 0xf942774883922a) (w 0x1b8c39448878a9e 0x1c2a447c19d1117 0x1a844cf47198e32 0x1e324e3c69b1157)) (q (w 0x22dc008800d001e 0x25c04985b0916f 0x276e17f8686939f 0x106a4f1c5230885) (w 0x1de43b749ff895e 0xd3c0e582bc940f 0xd3e07d82e88397 0x12ee2a384bb0b59)))))) (q (q (q (q (q (w 0x27323b7c7070edd 0x16ca50dc1ed03d2 0x21f43704a45833a 0x1743ec4a5d917a) (w 0x184c21447d98c3e 0x2afe2a28a0a94e7 0x27e20e5c2ff0395 0x1702561c5510a9e)) (q (w 0x73c5294ad9839e 0x186c25e867695b7 0x2c9e020842c962b 0x2cb6008800d0075) (w 0xd461a880c3057d 0x3ba597c63712b5 0x3be16f81110e32 0x27aa1edc3db09dd))) (q (q (w 0x2b0c1ed80050176 0x1c1c38589cb15ae 0x2b0c1f284f48e33 0x2cc638389cb15ae) (w 0x1a243f88a430e31 0xa1c146821e8e33 0x24404a82249667 0x7a400e8220966b)) (q (w 0x2ce60dd825a8443 0xf8c5058a8f1579 0x1d543c380c10082 0x1d563ab8a611492) (w 0x2dc56b83db0dbd 0x272c56189eb017e 0x2e436f47578e0e 0x13bc1f283df15ae)))) (q (q (q (w 0x1c1c4e58ac313d6 0x247431b8918951f 0x2cee34d8920957b 0xb0a59ec49b0a05) (w 0x28ac0e54b3f8176 0x2d1607d81269687 0x14125a3c7290339 0x2a644124b498146)) (q (w 0x2d2e00788009533 0x1f6a5a6c00f0f59 0x226c0068011001e 0x2d3e0f789e89137) (w 0x2d0a522c8611489 0x28741a84b4385fe 0x22a25a8c2ff0d12 0x1b4c49a4b538856))) (q (q (w 0x99c1554b55924a 0x2d5e25f86770cf6 0x16ba5acc20f0bb9 0x1ca2239c5b108e6) (w 0x16c2380c19d0e02 0x2d6e25f8aeb02a2 0x5bc0ce84bd1115 0x13c2445c5af0b5a)) (q (w 0x2d7e2a88b5d8186 0x6aa5b0c1e314f9 0x2d8e093812902c2 0x21825b2ca9f0f01) (w 0x13644354b67812e 0x49a5b5c4d716d3 0x13644e34b6d8166 0x12f423b867696df))))) (q (q (q (q (w 0x16b40b985b296e3 0x79433a8a4516e7 0x1ca400e870d044a 0x1bfc37186f7000a) (w 0x11dc1ef84ed1376 0x28942de85bf0da6 0xcd44b180c10176 0x1edc0e78adb0582)) (q (w 0x2d445338a690e82 0x1fdc3f787f91686 0x2dbc4c289db0fe2 0x214c4d489bd05fe) (w 0x1a6c48388cd111a 0x7965b28426803b 0x74112c6cf12c5 0x7a42e4401d8d36))) (q (q (w 0xcd600e8b3a83d3 0x13ba33ac2ff12c1 0x186c56c454b8a96 0x1743c9470d87ca) (w 0x141a522c0450e53 0x2b8256cc0350062 0x2cd228cc1a70a32 0x25433d4adb839e)) (q (w 0x230c33b4ae1812e 0x1aa60e786a89687 0x2d461e884a70835 0x3045678a1d057d) (w 0x9c01584fc943b 0x2dd632585d696df 0xe25bbc1a70255 0xafa5bcc00f0022)))) (q (q (q (w 0xa2c1704b7b816a 0x5ec4e54b7d85be 0xc6c38844998932 0xd44fc849896ff) (w 0xc2e18582e68933 0x200a4f6c1c913d9 0x2e0645d800f001a 0xd0a5c1c9e11289)) (q (w 0x299c3f14b85873a 0xd2414d82e2970f 0x28f43434b89868a 0xd2a5c6c6771717) (w 0x107a5c7c34504e6 0x1e742794b91879a 0x1514566479d8182 0x2e5634e89b69727))) (q (q (w 0x2e5e1b8837300e1 0x2e6620084031399 0x16f25cdc0d10599 0xdac4174b9d83a2) (w 0x3dc0904815902a 0x2e7e0138025033e 0x27ba5d0c69b1055 0x30c5d1c3e507be)) (q (w 0x2e9e34d8854974b 0x1e325d4c5e30835 0x2eb62ac8bab8d32 0x2d125d7c6cf105d) (w 0x21525a2c027004a 0xa4c15b4bb18d8a 0x94014823f0486 0x1d541604bb380ce))))))))) (q (q (q (q (q (q (q (q (w 0x2e8442a4755839e 0x2ede2828838976b 0x19ca5dcc2b30485 0xa45dc4bbb839e) (w 0x66c2d94bb9804a 0xb042dc84f4977b 0x2f0612b860a977f 0x27325e1c6d3105d)) (q (w 0x5342784bc587be 0x1dc63b886aa978f 0x2a1a5e4c5670fb5 0x150c2784a878c7a) (w 0x2f361808a1c9797 0x2eda5e7c6c5174d 0xad25dbc0d901f6 0xdac1684bd1852e))) (q (q (w 0x2f56013802917a7 0xe345ebc35b0685 0x296652c868697b3 0x208a5edc1ef05f2) (w 0x3ac2824bd597aa 0x2f7e20185c697bb 0x2ed21e4c3c908a1 0x945bb44518d8a)) (q (w 0x137c0a24b77804e 0xddc1a28187020e 0x19400380d905be 0x11441ad882705ee) (w 0x12ca5f0c7ef13ce 0x174441984d51516 0x85c23285e70cb2 0x51414c825d011a)))) (q (q (q (w 0xb741bb83450686 0xa411d824303c6 0x19c032802500d2 0x2104228835b104e) (w 0x2400386d30032 0x104422340698016 0x19f425a84bf0fda 0x85c32c86090c26)) (q (w 0x2c0048007045a 0x8b6153802b004a 0x19644198a730c11 0x21bc2824a738bce) (w 0x147441c85770802 0x17c431b8a7d0b8e 0x8b411f8a730f62 0x2340a2849108ca))) (q (q (w 0xab41a2834304ba 0x67c03482a70766 0x2f840908127032a 0x285c4f38a9f0f6e) (w 0x1fdc3f787f91186 0x9c012801b0052 0x1a0c40c806700ca 0x11441ad882705ee)) (q (w 0x1b1442a86d51082 0x1c19286d30032 0xbdc343800b0012 0x1b8c3b04065904e) (w 0x55c23a806986a6 0x206400d856709e6 0xb04134822d8182 0xba1d9c0c1143a))))) (q (q (q (q (w 0x28762d98113097e 0x1fc45348a430765 0x2eaa1d9c2f70d0e 0xcc41d9880909b2) (w 0xece00380090016 0x1ee2539c5430acd 0x2400380650766 0x114436288550016)) (q (w 0x28e42834065904e 0x2a2e1928b768767 0x37e1c080df05bd 0x1d8c38184770b7d) (w 0x206400d826d06a6 0x2eec16082bd02a6 0x1a1c3f88a6714d2 0x1eb419881cf05ee))) (q (q (w 0x2c004800700ca 0x1965ea8451104e 0x21421c0c0c10ea9 0x1f82032c0650d9e) (w 0x13643c647558ada 0xfde02183f6904f 0x140a5d5ca39158d 0xd2a2c2c58507f6)) (q (w 0x182a5f0c257073e 0x2ec3824be38532 0x2f9e1cf834297cb 0x140a5f4c4bf0cf5) (w 0x2fae35a82dd0b8a 0x2152032c065105d 0x2c1c2834bed8726 0x14b429483ff034e)))) (q (q (q (w 0x20cc01380251072 0x14b614f8212834f 0x29ea583c39d0d79 0x2fc61878bef81f6) (w 0x1af25f9c295056d 0x2dda5fac65d0b26 0x14940d34bf78a4a 0x194012851916ee)) (q (w 0x1ee41808bd4834f 0x2c0048007034e 0x69e34184eb05e2 0x20ba28cc2cf1045) (w 0xe1c5da41a7834e 0x20bc03288238726 0x1eb417f8bd4976b 0x21144178bb51632))) (q (q (w 0x2c0048007034e 0x1fbc54f82f100ca 0xc045ea8806834f 0x2f560058009000e) (w 0x2ec25fcc2e900c9 0x3ec5db88390aee 0x194411806517f2 0x20743f78a9f05e2)) (q (w 0x20bc0d3884117aa 0x29f45f641a78d0a 0x2400380191766 0x8fc0f180650016) (w 0x18225d9c0250052 0x201a5dbc4650c9e 0x2c0d388510d9e 0x2e820d3c009000e)))))) (q (q (q (q (q (w 0x2f5642a8065070e 0x2fb634d83870f51 0x8fa545c5211515 0x17c441c83ff1622) (w 0xa429185151066 0x2c62588c5c3004a 0xbfc40f80651046 0x2ebc40088150fb6)) (q (w 0xbc40058009000e 0xf04588812a9047 0xf0601380250566 0xffc2d98b250fd9) (w 0x2dbc0ca88390a86 0xac013812b168a 0x1edc545884100ca 0x78c2e583f50ff2))) (q (q (w 0xc0440e83c10476 0xbfc40f80250052 0x285c17888150fb6 0x208c3d886850fee) (w 0x69c4048baf1002 0xae0058009000e 0x145441983ff1071 0x78c2e5802b0a46)) (q (w 0x1fdc50b83c10476 0xa441187b10d0a 0x207417f881f004a 0xbc440a87db0602) (w 0x69c4048baf1002 0x20bc0058009000e 0x69e2b685048057 0x14121e0cb211071)))) (q (q (q (w 0x12d422345158b02 0x205457c87da8b03 0xac34687f114ce 0x208e0058009000e) (w 0x1d8415e8bcf06a5 0x1f6c40c801b0dc6 0x6e00380090016 0x6c16081530579)) (q (w 0x1c00580090fb6 0xf661ec85be8037 0x208c30d861d0035 0x6440a87db039e) (w 0x20bc0058009000e 0xac34687f114d2 0x165c35e401b9786 0x20343168101011a))) (q (q (w 0x21541ff85c905d2 0x6453e87431766 0x81c5dc81e30f62 0x6c40f823f0406) (w 0xa434687f7142e 0x940058009000e 0x20cc417802b00ca 0x6c5d788508037)) (q (w 0x1d0e1c881028037 0xba44158393174d 0x20bc032881594f6 0x1146228882e9033) (w 0x1af436485cf0be1 0x61c3e584508d93 0x20bc03288190206 0x14544134451800e))))) (q (q (q (q (w 0x145600380090016 0x1b2603283930d91 0x233c046820f1089 0x1b24032856b0b26) (w 0x2400388011066 0x14845bb408d8016 0x69c046878c8a43 0x145442a839305ce)) (q (w 0x6c34687ef153e 0x2ebc40088390056 0x2e7c0058009000e 0x1144290884100ca) (w 0x36440a401b905e 0x135c41780650036 0x1fc45218ae88037 0x2361f1802b0d1a))) (q (q (w 0x1462228c2a117c5 0xa60138029011a 0x2ed417480fb0f72 0x1c5d7880100ca) (w 0x6c41b800b0012 0x1b54417408d9066 0x3645908bb08a2b 0x14a4014881d024e)) (q (w 0x23441c85151082 0x1fbc54f801b106e 0x20cc5d788010d1a 0x940058009000e) (w 0x6e417802b004e 0xf02012c4d91011 0x2f5417480d901f6 0x2104417806510aa)))) (q (q (q (w 0x6c41786c517ee 0x81c53e87b08037 0xf0c36982b50032 0xa640f185150fe6) (w 0x1f2c1ad834305ce 0x285c0328067070e 0x1fbc54f801b0fee 0xac36288550d12)) (q (w 0x1c41786cf1002 0x21545d0800b0012 0x84a00dc82f0d8a 0x8b4012402788a2) (w 0x1a64529878d04da 0x2c00480070d36 0x40417740258056 0x1b1401288548053))) (q (q (w 0x73c5dd87f11486 0x1f6c3dc87ad0d0a 0xc14187830d1002 0x2c00480070622) (w 0x20bc00d802b00ca 0x3842c18504800f 0x2e14784448013 0xffc00dc56d0a05)) (q (w 0xf8c5238ad4804b 0x1960e78a4c8057 0xaa033c65b1781 0xc34176402b8182) (w 0x8b60e482c0811b 0xa3e18683871631 0xc460e681c313dd 0x2ccc2e443c18b7a))))))) (q (q (q (q (q (q (w 0x99c4fc445183da 0x114450d89cb043e 0x27b21e0c3110782 0x16b228ac3e507be) (w 0x1a5c3fe45198aee 0x160e34d87a88a43 0xb440ad83b114b5 0xdcc118831903ba)) (q (w 0x1a143f88a670b06 0x8c436788008463 0x204c3d842318ffe 0x8c2364c62d0c6e) (w 0x184c31488070d8a 0x8c6003876d13ae 0x148240ac6570bb9 0xbdc52948198462))) (q (q (w 0x207e17c89ea903b 0x208e0b38bad01a9 0xd0c4fd827105a1 0x1db4411815f028a) (w 0x57e0038a5b0102 0xd0c355823105c5 0xec434d87a902be 0x1ffc1b580830636)) (q (w 0x1eb20afc0070d8a 0x15640ed8809103e 0x1db434c878d13f6 0x206435580070a86) (w 0xdac38882cd0166 0x1b143ff86cf1002 0x1c364481982be 0x207e138825a8d93)))) (q (q (q (w 0x15a427d84f90889 0x20642c144f982ce 0x206636287ff100a 0x57c40c8bed05d9) (w 0xec01c86c50ffe 0x5740a1415f800e 0x9e613c82b682bb 0x27e240ccb430fed)) (q (w 0x1c5004823838a 0x20ae00389d6904f 0x27ea038c00700e1 0x1c527482f800e) (w 0x158600385609067 0x204a2b1c0070ac5 0x1c01e4813800e 0xee003803a807b))) (q (q (w 0xe2042c0070109 0x1c0404039800e 0x20de00388588103 0x218a041c0070105) (w 0x1c3114839800e 0x21060038b2c8c47 0x2e5a422c00716f1 0xf1c2814007800e)) (q (w 0xbac0c6810290a3 0x153c28c485585ce 0x343dc4859897a 0x218e449800f0022) (w 0x2a9a426c0af1099 0x108a467c2dd0c5a 0x17024ebc687143e 0x20122e0c0230042))))) (q (q (q (q (w 0x227c007800d0022 0x27be10285d693db 0x20120acc1590289 0x5aa4fdc4e709ca) (w 0x1f7a500c3590276 0x9f403847df8dce 0xd741af807084fb 0xb2c0b2827c86bb)) (q (w 0x9643074165859e 0xd7e1b0834284fb 0x229a50dc36f1055 0x2e442264a1f8daa) (w 0x1a6445b4a478896 0x1f403d807f09b2 0x4a40538106916f 0x2a7c2c24a4d8256))) (q (q (w 0xdfc31f86b4949f 0x19dc5c385ba9517 0x312553c4bf07c6 0x1a12062c14d0e52) (w 0x5041a447299756 0x2c460f489f295ab 0xba2592ca350d09 0x16ba596c2ef045e)) (q (w 0x185436e4b338332 0x125424e86769687 0x127624e8b3c892b 0x2cf61d581bb0695) (w 0x35a5a2c3f50bb9 0x2dbe0958129014e 0x136c2348a230ed9 0x1fc03184d909ba)))) (q (q (q (w 0x2dde56186f48edb 0x90c12081b703bd 0x2e1e30e8ad696f3 0x6f25c8c1b703b9) (w 0x73c5924b9783c2 0x2e861f287c0973f 0x1c225d3cae50d69 0x1b744654bab8162)) (q (w 0xb2c0df8709161a 0x229c1b580b10636 0x2eb60df86dc8e13 0x229c1b580b10d55) (w 0x2ec65d682ca975f 0xdac5d786130762 0x2ebe58688cb114e 0x184c5868bad1195))) (q (q (w 0x3540548af69767 0x1c2402f8bb305a2 0x22dc453836b175e 0x229c058836b0d56) (w 0x2c3434288ca80bf 0xf0c58181208e13 0x2074160834d0166 0x2bde04e809b0132)) (q (w 0x482581c20705d5 0xddc06c83c313fa 0x8ec0f182dd05c2 0x2bdc0df81cf112e) (w 0x29a404e809b0132 0x1c243f789e70fe2 0x17c44d82f7114e 0x232c03f807d00f6)))))) (q (q (q (q (q (w 0x11dc0344099961a 0x2c9413680c308ef 0x73c5dd82bd0582 0x1fc4534808f102e) (w 0x2b4c45b88af0e12 0x1a6c45188a706b6 0x17c44d8b0d1196 0x22de03f807d00f6)) (q (w 0x225c192809915a1 0x1a6c451835b116e 0x266453809d0136 0x26c18683870785) (w 0x18f45c6409b813a 0xc9c58f409d8972 0x287245bc857011e 0x1c2c0a781570dee))) (q (q (w 0x19e433e811110c2 0x7445d5809d116e 0x23c40b82c1057e 0x230c3f88a6910ae) (w 0x1fe43db8a610fee 0xc0406f8a1f1176 0x2c3446580991126 0x1f403d805f1136)) (q (w 0x1c243f789e700fe 0x1db6316876c811f 0x1db433c8b1b116d 0x2eac355809d0c56) (w 0x231c04780c1115e 0x26c44f80df0da6 0x18403180b106b6 0x29a450f88bb114e)))) (q (q (q (w 0x279c3fb88c30fe2 0x224c18087090fde 0x226c58688cb0132 0x1fc03e807b00be) (w 0x18634d88a30432 0x2c4031c35b0d55 0x299c4538af90c26 0x228c44b87090fe2)) (q (w 0x287c3568061003a 0x1f403d805f1136 0x1f7c324401d80fe 0x1860d985bc80bf) (w 0x172a03dc74f0555 0x344595407d83f2 0x35a03fc31f0a46 0x7fc173408f8026))) (q (q (w 0x26e52184ee8133 0xb4a058c2590c15 0x29b422247098166 0x7600e86da8e9f) (w 0x77236dc3610d55 0x78c52a476d8372 0x30417a82be8fbf 0x3ec18482ea902f)) (q (w 0x21861ce82e690af 0x109e1ff8789084d 0x1e26182839305cd 0x1e5a420c00f1081) (w 0x3c4094797803a 0x224e00e800d0022 0x743be4897956e 0x3400887b08efb))))) (q (q (q (q (w 0x207a44fc01d001e 0xa6459c481f8372 0x229e4218a5c9147 0x1cc2380c0930e01) (w 0xbfc5dd473185ea 0x22de01a8b98915f 0xc4228ac0210a29 0x273c44540218042)) (q (w 0x199404586668623 0x186630c8b9c8ccb 0x210217ec2fd0701 0xa861508381803a) (w 0x90a333c0490481 0x6343fa48418092 0xa5614a82409117 0x1124225848307e1))) (q (q (w 0xb9a463c41f1177 0x11ec26848cb8406 0x150c04d447b893e 0x3d406b812a893f) (w 0x74006884493fb 0x287e0c683a6943b 0x8fa52ac1cf11e5 0x1a5c48d4a5d8402)) (q (w 0x2ade024852a94db 0xd22568c2fb1211 0x1a644904ad38276 0x2c3634b892095ef) (w 0xbba58dc6630d79 0x179c51740ff81fe 0x2e40978704945f 0x2b1a05cc9f90dbe)))) (q (q (q (w 0x4be3e7872b0aee 0x1ea2382c29b04b5 0x74007800d0022 0x182414e825a8f9f) (w 0x20d42e44b1f8c1e 0x3400882309673 0x1a644de4b99803a 0x2e9c53e4bab933a)) (q (w 0x2b942e44ba78c6e 0x1bc0ef4ae58d6a 0x2ebe00a801307e2 0x1d7a0f2c1e50a0d) (w 0x5dc13281530e0e 0x87c15e82c10936 0x172c16e82e108a2 0x279c37887590b92))) (q (q (w 0x16fc3dd87c5144e 0x87e17981ef039e 0x175a0c5c1910315 0x7417585d91116) (w 0x740088b4c88a3 0x20bc23085408937 0xd941b1833d00e2 0x20ac30546f1803a)) (q (w 0xc6c166475f803a 0x741ae488b819a 0x158e00e856286bb 0x2d2e00e80111695) (w 0x137416781d70071 0x155c0384b4d89b6 0x18322abc01d0ab6 0xc4c555455b8c42)))))))) (q (q (q (q (q (q (q (w 0x3c01e85da9557 0x741c0800d0022 0x194c20885da9767 0x9b415e45db8bbe) (w 0x209a329c1d10b7a 0x744154827803a 0x1c600e80709057 0x11a3fac01d0fe9)) (q (w 0x740254047803a 0x20be00e882e8097 0x1582419c01d1065 0x742614561803a) (w 0x4600e80108987 0x3a006c01d0019 0x7441c400f803a 0x188e00e86229073))) (q (q (w 0x1a422c01d1089 0x740b24007803a 0x7600e8a1a82cb 0x286e4d385451339) (w 0xb9a586cb0d1235 0x12b42ee4bb5870e 0x26325dcc6610d7a 0x13644c382590d3a)) (q (w 0x135c26e84db101a 0x2eec5ec89549777 0x1a644c94bbb89ae 0x135c26c89871776) (w 0xd941b180709777 0xd641ab80709783 0xd240c4814486af 0x7641b882d086b3)))) (q (q (q (w 0x2eec35089409787 0x2eee26b84d9130e 0x3a5e7c6130ce5 0x12c222425584aa) (w 0x175c4ff85d897ab 0x2f660eb82ca93ff 0x2f8e42a81ff0075 0x2fde46c82fb1249)) (q (w 0x1ec2509c3631425 0x1c23d8c4e509ce 0xb321b3c36906ce 0xecc3424bf9819a) (w 0x2fee1878a7a8767 0x28725fec2f70d15 0x106a5ffc6610cc6 0x298c08744a18942))) (q (q (w 0x10618180410d1a 0x2c0a087c65d0d79 0x3c4064a63860e 0x2c62600c011001a) (w 0x1cd437f4c03860e 0x196c32c8a1c8e6b 0x301e05b8020980b 0xc141c78a1d05d5)) (q (w 0x1ffa604c3910f2e 0xd12605c00d0022 0xc345814c0d870e 0x105e20b85dc981f) (w 0xe2014c3a50051 0xbbc07f8bff082e 0x3f417740ff8052 0xab411d40fd874a))))) (q (q (q (q (w 0x2ffe10182ec882f 0x30461d183a50021 0x1df2609c30f05d9 0x142c3754c15874a) (w 0x3fe10782ef01fe 0xe02285c0f3065d 0x111a60bc5990b2e 0x76c1694c198fce)) (q (w 0x307632b86bc9837 0x2fe252ec1d714b9 0xafa5fcc07106ce 0x17841204a2b9456) (w 0x3c60542b38566 0xde41bd89ca8bc3 0x61c056810686f3 0x2b4e1ae8ad29817))) (q (q (w 0x27b260fc83505b9 0x308617882f705d6 0x1aaa611c36500e1 0x26fc4eb4c25867a) (w 0x309e484891d1236 0xfbc241842f0965 0x247a614c4d907e2 0x17440de4c27984e)) (q (w 0x309661285408ba3 0x309422c8bc10d55 0x2632616c5931857 0x2612617c98f0846) (w 0xc7c06a4c318c4a 0x1b62619c2cb05a2 0x162c61ac6ab06b6 0x26f2615cc2d1856)))) (q (q (q (w 0xac413f4c378d2e 0x26442bb89a69873 0x9f433284b29877 0x26cc3208ae4987b) (w 0x2e9c4ad4c3f935a 0x6f40f18963187e 0x1b6c35581e10676 0x17bc61e856b0d9e)) (q (w 0x120c13e842f0bc6 0xfc43f383ef00de 0x30ac616801706ee 0x30ae34b89aa974f) (w 0x15dc4d24c2d9362 0x262a61ec9bb131e 0x2b9261fc9a10aee 0xc841654ae583de))) (q (q (w 0x2f661908bd89883 0x241a5d3c4d9174d 0x30a25cfc9bd173e 0x248232ac5930caa) (w 0x1a5c4ae4b9f973e 0x310e34b89b49853 0x1b6c5cfcc29173d 0xcec0de8215070e)) (q (w 0x78210ac08b0d56 0x17b432a82150db6 0xfbc037827d0bbe 0x5c1eb83f10fce) (w 0x17a41f74215974e 0x8565d38017042a 0x85232ac31b1735 0x73c480421589b2)))))) (q (q (q (q (q (w 0x31162c98540974f 0x31141d483af0d55 0x5c1f8806d0286 0x22c04487e70026) (w 0xc141654215842a 0x1aaa624c367188f 0x2ba44744c4b9066 0x25d2574c981123a)) (q (w 0x29fe4c989b114fe 0x50a10ac4d90429 0xe8c0074c4d82b6 0xa6c0de4c4f874a) (w 0x1502628c00f0f2e 0x31440c4c1910312 0x314e00b83ee98a3 0x50c62ac6bb0a81))) (q (q (w 0x75c1ba4c578026 0x1aac36886d50be6 0x137c37585a30d9a 0x50c151854118ae) (w 0x1b46288013001e 0x5c1f887e70312 0x314610a8c53085e 0x314e151829b0c15)) (q (w 0x253449f8bcd11ad 0x316634b89b298af 0x1a1a62dc5890db1 0x28d44b08c5d97ee) (w 0x17b462d8107024e 0x6f40df81e1046e 0x1e5c00986db01ae 0xe641cf838904a6)))) (q (q (q (w 0x2e5a51ac191001e 0x94c51a85ef0db6 0x30940c8800f0f2e 0x1b403784390876) (w 0xf5c1f887e707de 0x8566288215002e 0x28d61cf83a1001d 0x8525cbc2530379)) (q (w 0xf341f7421589b2 0x120c1f943cd885e 0x139c04143f3886e 0x2a4626443789ca) (w 0x31460df823a989b 0x316e4db84231375 0x317e4a7869f136d 0x1a6c630c6971291))) (q (q (w 0x316a62fcc5f18c7 0x10da55ac9bd156a 0x206c1f84c65842a 0x21240dc011001a) (w 0x3152633c4e509ce 0x1f9c0c48c671036 0x206e10a8c6518be 0x148262ac9c112c1)) (q (w 0x62290c011001a 0x139c41b4c69801a 0x1b44635c4e509be 0x1f9c61286bb042a) (w 0x148455a4c6d9036 0x1aec0c486d90b16 0xf5c6368063184a 0x206c3f38c65042a))))) (q (q (q (q (w 0x18c3668c6a80c7 0x1f9c40d8c250d76 0xc7c1664063842a 0x1aee05681028a43) (w 0x206e49c82f71241 0x18a52aca551215 0x22c1d3406389b2 0x25043f088d6956b)) (q (w 0x319634d8940984b 0x31ae4a386371295 0x31b64a6869b1379 0x1a1a637c66b1125) (w 0x1822638c9bd1036 0x1bc58f4c738546 0x319c3f3801107e2 0x31ce3f3818918e6))) (q (q (w 0x31ca63aca2b1241 0x85610a806309b2 0x19b2639c4e70101 0x1aaa63bc5e90bc6) (w 0x18c3f3860f0676 0xb42031c4d9042a 0x13bc4c1421586ba 0x283c52487f70d0a)) (q (w 0x1394269433b8f86 0x18c2ac8063141f 0xb3e18482ce80c7 0x5a60b3816905a1) (w 0xb44165830901a9 0x31ee19a894e98f3 0x19b25a7c2f9169d 0x31f6305860f08ca)))) (q (q (q (w 0x26e263fcc5304a2 0xcec3e089b50846 0x2604211897e9903 0xfc219dc33b1902) (w 0x12ca640c4890ab2 0x19044d94c838b16 0x18c44d54641935a 0xbba320c6410c6e)) (q (w 0x211600688450702 0x140a642c69b1299 0x82450e4c878802 0x322617482e70072) (w 0xbbc17383091099 0x313662682d0909b 0xbbc173850b0071 0x322e127860e8a17))) (q (q (w 0x1a02646c3351275 0x24ea340c4d90fce 0x32464b18c8f8d36 0xf3a649c6c10da6) (w 0x76c16543cf8956 0xbbc18986ba992b 0x1aee422820305ce 0x15042db817f0285)) (q (w 0x182c14c88928b6f 0x1f342ca86b7102a 0x21c3364845983a 0x92e32f824a992f) (w 0x252a64cc69b128d 0xc0446a4c9b8d36 0xa743074c9d85ee 0x12c42a0429d8c12))))))) (q (q (q (q (q (q (w 0x16da64fc14304aa 0x1a7c4da45b78b1e 0x328e34b89329943 0x317a652c69f11cd) (w 0x29c01c458d8b1a 0x30966128922994f 0x32a649c87e111d9 0x2a7c612869b1326)) (q (w 0x32ac3f78c5c9957 0x1bac4094c5d92c2 0x1f846524cab9126 0x48c5968c25124a) (w 0x2a7c617850501b2 0x1a143f887ef14ce 0x32844a64c2f8be6 0xb1c6448a4c9943))) (q (q (w 0x32ac6508c2f01aa 0x1b1435b81ab06ea 0x324c03183d70b26 0x10e435583cd09be) (w 0x15042b583ef0876 0x139c1f8806d0286 0x317c26c87e71902 0x1b40a185410b1a)) (q (w 0x1f9c64084e707e2 0x327c58f414389b2 0x32040a186090c1e 0x1bc03687e709ce) (w 0x32820a1c4d907e2 0x173c0de81bf164a 0xf5c2ca86bd0cd2 0x1bc12f808900c6)))) (q (q (q (w 0x2046498c5f010e 0x139c26c83f10286 0x2abc0aa87c084bf 0x163639a81d2858f) (w 0x2b8459285bb0c3a 0x299c4a982c712be 0x1a143fb88c30fe2 0xae44b08a850c5a)) (q (w 0x1b142f983750432 0x324c03183d7108a 0x6c423686ab079a 0x2043048c8107e2) (w 0x13643f3825f09ce 0x315c48546698286 0x35c09583350e6b 0xdac1dc83bf0bce))) (q (q (w 0x182433486d90cda 0x22404385b704be 0x1b421c843b0286 0xfbc1f987e7069a) (w 0x136427386ab07e2 0x22e20a1cc931902 0x304557425f939e 0x4e4041825a8b6f)) (q (w 0x216c21b413980d6 0x25dc56389648cd3 0x824177485b92fa 0x150409b8070939f) (w 0x19da303c607049e 0x1502133c67b04ce 0xea1e7c6bd079e 0x30be1778381139e))))) (q (q (q (q (w 0x172451881f700f1 0x169c33d4c5795b2 0x324e18382ca9913 0x2502597cb2f12bd) (w 0x232650c9450aee 0x1502652c0390076 0xe2656c18f030e 0x139c61740ad815a)) (q (w 0x32be51d8b26985f 0x32c61c08a1d05d9 0x352659c69b1289 0x32d616882cb0646) (w 0x327a65bc6bf0285 0x183c2738c770112 0x31de14e8609163e 0x317a64fccad0205))) (q (q (w 0xdc465b83ef18ee 0x1aac1b9800708fa 0x11f626c8c810286 0x11f41ba84d907e1) (w 0x50c64086ab0d9e 0x182414e866c8287 0x31de13e808508fb 0x31ba640c595001d)) (q (w 0x3a65bccab0cd2 0x31146404b97972e 0x320619f8253079e 0x150265cc0b3155d) (w 0x1fba65dc13f0b1e 0x16541e747758eea 0x1b6c0a143cf827e 0x3c0fe8b96997b)))) (q (q (q (w 0xb4408f82ca997f 0x134e2698cbc823f 0x33060eb8201172d 0x19523bac7750d09) (w 0x2d0410a4cc386aa 0x122427d855706ba 0x50c03184d3197a 0x134e12c834a842b)) (q (w 0x6f429e85cf0d79 0x2e5a27dcc810696 0xf3c27d82db1772 0x155e19f854089f7) (w 0x2d062e784b1037a 0x1504259833f0ba1 0x20463745d19682 0x201a5a0c083010a))) (q (q (w 0x50c031884509f6 0x7841e687e709ce 0x1bc10a83ef0bce 0x174227dc4d907e2) (w 0x139c5a08cb70b16 0x20744fd45d19976 0x1f6c01d850b039e 0x9f4033849b1002)) (q (w 0x30d465d85d10f9a 0x1aac1a6835b09f6 0x18c2ef85e703c2 0xfbc2738143042a) (w 0x1bc1e687e707e6 0x275a033c4d907e2 0x20400c87fd1842 0xec01c8083010a)))))) (q (q (q (q (q (w 0x26aa27dc8010fb6 0x285c57485c913ae 0x1a143f887f71486 0x260c3ce88ea8a17) (w 0x309c62a850b0ba3 0x78c11781ff1656 0x2c942e8450b8be6 0x21845958c2718aa)) (q (w 0x142c0de81bf046e 0xd2c29e86bd0c5a 0x1b0c64083cf0356 0xfbc21c87e700c6) (w 0x13641f8806d01ae 0x17cc355835b069a 0x139c033814309f6 0xa921e7c3d7042a))) (q (q (w 0x3c3a982330456 0x199465d8c83197e 0xf5c27d83cf186a 0xfcc273821500c6) (w 0x50c26c83cd0fce 0x155a152c0670be6 0x18243078c770d6e 0x13643f384e7054a)) (q (w 0x19e0a186ab00ce 0x1b0434085ed173d 0xfbc355835b00ce 0x13640a1821507ae) (w 0xa962f183ee80cf 0x24e21e6c6bf00cd 0x22344838921043e 0x87c49943cf919a)))) (q (q (q (w 0x246c46088811202 0xba461683cf0d2e 0x6ac0958103079f 0x32b41e7410381ae) (w 0x1b3c34886cd0206 0xcc403183d7079a 0xa9427384df0286 0x10ec21c806d0fce)) (q (w 0x85403383ef0bde 0x27b2081c4d907e2 0x1ec43d682ef043e 0xb43b580850102) (w 0xa743ed803b0072 0x1f9c2f7810304fa 0x139c03382a507de 0x85403183d709b2))) (q (q (w 0x1772031c1430662 0x10a2033c4ad0962 0x2072081c685147a 0x24044998143839e) (w 0xd2a10ac9b51236 0xbb4402421f827e 0xe401d82f105ee 0xb9c11b81bc854b)) (q (w 0xcfc307423783fe 0xcfe0978a9a85db 0x23da1e6c2f911e9 0x31321e7c911039e) (w 0xac473415d82ba 0x25bc480891b12fe 0xc5e18b8c9e8057 0x1564031c4e500c5))))) (q (q (q (q (w 0xfce1ab834687e3 0x3004320833f0fd9 0x1784007889f1702 0x1076332841d0966) (w 0x2592214c35d1969 0x2e3a21dc97b097e 0x1a5c4a744ad8a72 0x283c03144fb9292)) (q (w 0xa6c12e406387e2 0x304a1f8c3450692 0x345a5450b870e 0x174618d8bf88aaf) (w 0x19961cd8399001d 0x1a062a086050691 0x234a3cec3571819 0x9a3d6c2ff0606))) (q (q (w 0xbdc49448458376 0xbdc49349fb9222 0xaac33d4a0f921e 0x21141048c7c95d3) (w 0x3cc01c4845804e 0x13ee34d84fa9697 0xba25cbc69b127d 0x30c1604b9f9812)) (q (w 0xbfc30f87d70e06 0x122e24580628c3f 0x1f5e34b86d312b9 0x18a3b6c2710ed9) (w 0x123a57ac3d715ea 0xcc2e54bb988c2 0x9440384033806a 0x11e623c85ba97f3)))) (q (q (q (w 0x304e0f686450b91 0x25642bb84df12a9 0x2e0e34d8b82984f 0x254a616c6d31149) (w 0x1b4c6134c4d8da6 0x1a6c4794c278da2 0xd0c09d8bf898df 0x1c3554bf9868a)) (q (w 0x2fe45098c2298ef 0x13342ae848e9847 0xd22266c62108c2 0x9840624c7d8a76) (w 0x20bc27885af0b5a 0x187c45740c58a86 0x21ec4868653039e 0x19bc63b86d31506))) (q (q (w 0x190c24985c69903 0x150c06285ad1907 0x2a0c443825f1902 0x290c5348a170f6e) (w 0x1fc43fb87f914ce 0x18842fd866f0d0a 0x31f42ad4c819706 0x31dc417867f04a2)) (w 0x31322adc621000e 0x18c26684211902 0x626c6d10c42 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,13691756725),(4,1540281106178498585),(5,7139943031338187502576794151403552),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1540284404982276166),(14,130307900055741),(15,10182836931263069331474),(16,188186834760201105790816354310),(18,12618036870511374032969),(19,8707921675158453280930),(20,1148536114761744543),(21,70729982767761952366329962),(22,106663500726279),(23,145140367032329),(25,24025817095),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(31,954869236425367636),(32,4464440851152175808532),(33,145138219417609),(34,12396644407632502292552),(35,13423018121),(37,11275534473),(38,13423149193),(39,131954281685163),(46,15089778950057228369924),(47,2555858464789129534723152861593606),(48,195720317820963),(49,129758010237125),(50,544966344794513428),(51,127008559980710),(52,22971841336687916407193604),(56,13691617436),(60,14942214005766452543494),(61,1841999188716781608),(62,886453927976418512920098701346),(63,7859218298442515480729),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,7121298996997744017558),(71,954862087989067925),(76,855785096552456355),(77,229254349103172),(78,38387859393796452039385144),(79,1080987069898670280),(82,1878015339741216787),(86,106663500800151),(88,1071986469458370723),(92,4828646273487268707177574572442548048733716484),(98,32156827448809616652779405555009981356140818202628),(106,954848893111279762),(107,954862087519248530),(111,11437553313642614874137),(118,10256632915856673923090),(119,3456766605433942619774236396733917710283571206),(126,1148518521434792083),(127,631421359645211193615417008303),(129,4464621031975742414896),(130,963870386017198226),(131,963870386419851410),(135,1148547112495603902),(136,1396176911138742319),(143,977384485380456601),(151,13245334258707493216329),(156,66195846798365096429199515),(161,544968543952085033),(172,981873240057274514),(174,6863004037123065208978),(175,873804442729988242),(178,1067465274222354596),(180,121508182917277),(190,130869688240410236721250326),(196,990912328102305951),(197,122608164495519),(206,1297054836638056472),(211,1540284404982276118),(212,1008894837821505688),(213,1008911880453079196),(214,1008911880453079192),(215,1008911880453062808),(218,1878024136908111907),(229,11363739317399145783337),(233,10773132750418941878306),(238,94569275629730),(239,98967590576290),(240,98967590600869),(242,3210093796932524212246),(244,1612349146650714147),(252,10846928735012546469922),(253,10847144907794660253730),(264,819750800968704162),(265,1035923583082487970),(266,74962034712087604405026876),(267,1035927981531652258),(270,4058770141606545268804),(271,986392784549527711),(272,6004246906154133564720970079690776),(274,17047691390),(278,1387139475112747028),(280,8744815143515535458450),(282,65289669010055928265121957),(283,8597038522894575280291),(293,9408902456310104449197),(298,1058459173606678686),(303,193529079644177),(307,1657386792661942317),(314,130857655943341),(316,1080969476370210990),(318,1062978718233223331),(327,1040437629345521833),(330,70124745022643199228035208),(334,129758144315567),(336,131405465313438),(338,58639912743720936706351157),(341,1369121227842879528),(345,72846303896839356083912840),(346,1080961229026328744),(347,1080969475564880044),(355,66526158290973),(359,824258248618221716),(365,855787295844130979),(369,1067481766225600674),(374,8707921659766699942043),(382,3579051196403711025177),(389,1121500773102297254),(392,58488323967010291819049217148701564932),(395,5050864751123136243077158024700050),(398,206716306530329),(403,1396146674501820463),(410,1144037462735388731),(413,9150666053127594803268),(415,4685968447312595968073),(423,968378385838825625),(424,11363577187812761837597),(427,112163139592379),(428,65893504672012992762839186),(430,112162871140533),(431,104466155479210),(435,112163139592373),(442,923343489412317364),(444,118477608298068373619736582),(446,864791192536604731),(448,113261375971486),(450,279808000370303285935342747654),(473,66526292525078),(480,2194800032385321308686015562851482927395126465505192361988),(484,12175256455500821782597),(485,1932084926770348099),(486,864783495552507959),(487,954862088324022309),(492,195717969240100),(493,1531274456545730627),(499,11953868503918762827842),(502,112163609419970),(503,116561655931074),(504,8633923006041897058458),(505,7527140881267734954138),(507,99141657481123815221428248),(514,12027664488512367419458),(515,12027736546106405347394),(523,58337459986447837458366600),(525,963883583378350274),(526,190087290065669511478863138154506783213069797275451538),(527,1035945575865442498),(529,195720653922372),(530,1071986469458632911),(531,4058747614811845632068),(532,616558220159672806966648078482),(539,14698274978),(541,8265096218101628436561),(544,21103462062049277020071906463400984582),(552,8560329686730864517286),(569,1585320401457225760),(571,269891784785365262243360538628),(572,195719311499332),(573,131956429430987),(574,76775645045663053291045066),(581,128107803156677),(586,1657386792527847503),(588,1927017100693637863179502787624964),(589,7600842277073078861864),(590,188023938146383),(591,229263006146628),(592,963885232645791938),(598,995415926924337325),(605,12986944728738533318729),(608,106115154305177),(609,1076469725167837367),(614,8892389109850718150852),(616,1080987069898670284),(617,1058450378587398298),(618,1080987069898653896),(628,119861130461347),(636,4543806986609470246422481086881928),(637,139653681725567),(645,7121285486198660472982),(647,13577312605488510935113),(649,102816485245076),(650,210470662604424519479910858758),(651,25703579684),(652,12987079838376689066064),(653,59379332751380),(655,1540278906014588953),(656,846776247090618516),(662,1035932928931324066),(677,1531273906789916740),(683,1117005968963780728),(685,72846451650955174657614005),(688,15101305004),(689,14832804012),(691,544986138151395353),(704,8560194582591139020881),(705,873800593164091519),(706,1540300897388191817),(710,1541591888941272553707278082113540),(717,1144037465621479638),(719,108208232837426736717086790),(731,544982288719847449),(736,23891640325),(744,918840439003775129),(749,1085494517682479270),(752,1144027566728003710),(771,4848077794194713902457427101769887),(779,195720251088973),(780,195720250826797),(783,28135255866169005540289887816405787170711319740420),(785,8892402629444485013660),(786,128657088569428),(794,195720318197837),(800,1080992568865448047),(809,1603450795893104685),(810,959372836119945369),(818,927846539149631651),(819,70125113957525223174881433),(820,131406337794212),(825,66527701696548),(826,1116998264529788969),(832,586854611204517890820402536602),(841,1071983718196240547),(849,1769983929903431738),(852,1603343596931948585),(861,64685132263725575039074459),(868,7158066364011812626543),(877,129757137559733),(878,8121057316),(879,14499438098204019703812),(880,1582216129875072045039775274549252),(881,14794631044877875544068),(882,15839494205),(883,15089787958356128956422),(884,66526628192329),(885,1071983718196175011),(886,50583239729188),(887,66526158331940),(888,8670969634170108092603),(889,3252549),(891,3252489),(892,3350793),(893,1121496923871953046),(894,986390583580000411),(895,14610163604140780027908),(896,23575750731575332442406918),(897,14942204997467551956996),(898,860289794953273506),(899,14351918195407746891782),(900,846777897163456533),(901,14610172612439680614406),(902,13134590733973505613865),(903,1950081730946039843),(904,869297544769216676),(905,1819523525804507194),(906,1837537924313989178),(907,3252501),(908,90551810737488264529198161018793809208190305908604932),(909,1582161660512826952449269436645382),(910,3350807),(911,60755311598650549368701076),(913,1751969531393949754),(915,126456320319590),(916,544992186069606473),(917,3514711),(918,3416379),(919,3416411),(920,28412966877251568434323481),(921,3219749),(922,74961223073362758620119098),(923,12986944727639021772880),(924,3186983),(926,3252519),(928,3481897),(929,64684652652883257077194898),(930,3186987),(933,1071983719337287846),(935,886430357797342332752749248615),(936,106389641527147773230243913),(937,12080996517),(938,12618009845614806229017),(939,254429258714397746048813600232375155682338060789399556),(940,3547445),(941,1062978718233223341),(942,14499618266382263214146),(943,130857655681180),(947,65289632134584929007206536),(948,106663500726277),(949,106663500726289),(950,11476992165),(951,11990734953972924284934),(952,1531353628295209033),(953,188181697009966716149051817988),(954,544987237797257241),(956,3187015),(958,113262583988382),(961,34155954870292205582065737),(962,3449161),(963,3481929),(964,1148524020133961894),(965,3187019),(966,981891382267494490),(968,2271830445472209030955562512285702),(971,113262516822174),(972,3449173),(973,130857454854183),(974,918840439406518426),(976,65289410679062857581273238),(978,3449175),(980,873800593164091450),(982,810731503931039785),(984,126458535362662),(985,2892119),(987,3514721),(988,873787398353469464),(990,1058450378654703779),(991,3449189),(992,66526628192324),(995,544987237797265430),(997,106115422937242),(998,1062978720179642575),(999,927843789497942074),(1001,13909353998815215566890),(1002,3416427),(1003,16175153279),(1004,277331515939561721611654660100),(1005,873797294629208116),(1007,127558851878951),(1008,1540282755446136857),(1011,14228742341),(1012,116560313409685),(1014,900826588974825544),(1017,123156108107928),(1018,131404995747998),(1022,1053948976305422442),(1023,1144020968852832382),(1024,1116999371088609400),(1025,1008912980031717472),(1026,873798394140835894),(1027,106665514123410),(1028,954869784503271508),(1029,495452590168531014),(1030,963876983758012502),(1032,195720317870121),(1033,1071983717927633042),(1034,1148547113099509926),(1035,11363577188362450542617),(1036,1697919189308506192),(1037,9371765743541136859193),(1038,544968543952085028),(1039,102266259726501),(1041,973043842424403098267788902404),(1043,130307900022971),(1045,15906726044),(1047,14832853164),(1049,13691789501),(1050,2089281327771555914135819929124868),(1051,76775054691294352141205650),(1052,1071985916682657955),(1054,65289853400927223680278678),(1056,70125113957525223174865049),(1058,5152326321881675633140641303953575),(1060,8043600154838470156311),(1062,8228211731660604350630),(1064,1540282755446251587),(1066,7896035226495579521170),(1067,968374537346662553),(1068,106390158108042179646234701),(1069,103371644043211582743494740),(1070,819747501359702073),(1071,959372835851509917),(1072,1148520721666203814),(1073,927837191354384408),(1075,8560293671679284551816),(1077,1144037465285902431),(1078,981902375034560607),(1079,2089303614319446410256819423412228),(1080,14631256191),(1082,819754099503210553),(1084,1693453527530406009),(1085,864790095776915513),(1087,1531277205727518740),(1089,8043744285420178628660),(1091,186923486978125),(1093,869298094323507353),(1095,188180185373013794954013704196),(1097,1071983718733037726),(1099,8781695141206379839646),(1101,927840490963058740),(1103,1035941175671111782),(1105,102266125508775),(1107,569483248557709473859642834972),(1109,139652607492155),(1111,66527701671977),(1113,1540282755446349903),(1115,2089303612203088261587729672962052),(1117,70125667485961969869537416),(1119,12988048112296238112800),(1121,3481969),(1123,4706088545755149233812123208401032),(1125,855785096552505513),(1127,93700274307669568128483383),(1247,864790092622274615),(1248,864791196093849657),(1249,7084396501100978446393),(1250,1044962120431902883),(1251,17047437371),(1252,65288746528717261354745992),(1253,14462598659850004201478),(1254,1582191371073917402547305542893572),(1255,855784546259722390),(1256,17114595424),(1257,1008922878186094661),(1258,869299194237984922),(1259,544997684500004920),(1260,227056533954630),(1261,206716306628649),(1262,2941049),(1263,2809977),(1264,15033917536),(1265,70125556787483129102762137),(1266,1603411770881630247),(1267,3383607),(1268,544969643530838054),(1269,544986138151419924),(1270,927841590474686518),(1271,1071984270166581417),(1272,1062978719374139562),(1273,14351864145614343290884),(1274,1612350796187099174),(1275,13577312605487772590128),(1276,14499483139698522718212),(1277,7822239241349198676025),(1278,35893517129199707563795977033854673032),(1279,8560329699376322068646),(1280,66499000622006432550854804),(1281,2810197),(1282,1531274456545533971),(1283,2679109),(1284,15033172059),(1285,186923151433801),(1286,11437373172956122243097),(1287,7379517383580169338937),(1288,869298094726176922),(1289,129205368479917),(1290,186926976696405),(1291,3481959),(1292,8264952076524132671509),(1293,9150593986731289845845),(1294,113261375897751),(1295,7084410014100092207255),(1296,1121523314097201315),(1297,1071985917487964323),(1298,195718774595620),(1299,3383655),(1300,1121496924677259414),(1301,544968544019193876),(1302,3252551),(1303,1040449724912836774),(1304,1612476689999913039),(1305,19932323896),(1306,1148531167496462499),(1307,169336870731781),(1308,3088727),(1309,3088713),(1310,3088753),(1311,66527836299334),(1312,3383679),(1313,3416405),(1314,1947311891813782304171306845863940),(1315,574473699433001613256558190728),(1316,3514709),(1317,824258248953872534),(1318,534854781291855223646099546248),(1319,1860056470931497033),(1320,9408834892970516381852),(1321,544968544019193892),(1322,837768498012176421),(1323,22817710085),(1324,544996034964029478),(1325,104466155479194),(1326,70126220762172394527023240),(1327,3448953),(1328,3514649),(1329,1040432131384615062),(1330,4464364285010708168712),(1331,3416421),(1332,3416373),(1333,3088737),(1334,128654941085748),(1335,1612349146650828835),(1336,131957302050973),(1337,995362043807047705),(1338,1071984270166909129),(1339,1148521271623344282),(1340,1071984270166646953),(1341,869297544769233046),(1342,1612358493171146790),(1343,108208232837444331050614822),(1344,1612358493171146822),(1345,2916357),(1346,5),(1347,14093884491595690663998),(1348,382846105064603668),(1349,14093884491595489140783),(1350,12101573072442572177416),(1351,31058259120409881109474316434616107871378553749508),(1352,1040435979809480854),(1353,1736709),(1354,12987016787982039982112),(1355,58337681405931764070031520),(1356,100063678734341),(1357,1612349146651091017),(1358,193137688850243785514731831302),(1359,3383639),(1360,101167351906343),(1361,1396207697866981431),(1362,12986944727639021772832),(1363,4169459615997507575881),(1364,3473529),(1365,65289927183393321821347976),(1366,2793593),(1367,66526158290964),(1368,828762948092846230),(1369,70124486727690471777525896),(1370,7637816842660053696670),(1371,614085967338297850455674658953),(1372,106115221594260),(1373,68010047216050380687458440),(1374,8855473082259450224692),(1375,1531277205727518793),(1376,70126220762173494508462216),(1377,118780540864369113610452996),(1378,207264116547604),(1379,1540287703718486089),(1380,59379332710420),(1381,195720318197833),(1382,1531274456545533977),(1383,206716306628633),(1384,6715425557287482589209),(1385,8080592741425252483229),(1386,986391685037899923),(1387,14315015698961427202052),(1388,22951944199),(1389,1333096279584350225),(1390,1603343596932210761),(1391,196823789453415),(1392,202317723713553),(1393,3449191),(1394,38387453520383135225143337),(1395,119860995547220),(1396,911215751445790194743954997288),(1397,12987016787982040137801),(1398,11363577186163292930073),(1399,2891897),(1400,102770058244429643142897684),(1401,4464621025928227291209),(1402,195728707903685),(1403,139650057068596),(1404,195720317935657),(1405,1396220891603853350),(1406,1612350796187099206),(1407,74962256302719313584382120),(1408,1540314091997552710),(1409,1040432681274646678),(1410,1697910392007295008),(1411,1148548761762881719),(1412,1540287703248609302),(1413,12101573072443377524806),(1414,139653681676340),(1415,58337681405927365620793497),(1416,7890743734137888493133911598088196),(1417,12544200348019672162327),(1418,1657386792662081613),(1419,1148520721598955670),(1420,1040435979876753577),(1421,1148544913472209071),(1422,130857656099035),(1423,8707921659766498492578),(1424,1540300898059345942),(1425,7464382347161512546255984665657381),(1426,8120729636),(1427,12101424440460393652249),(1428,1657454962584436784),(1429,65289410679062857581273236),(1430,1049443179064270998),(1431,1080990367292055663),(1432,3791258727433200855252494780795425303132422148),(1433,12986944728738600050713),(1434,1333096278779002897),(1435,66526762426390),(1436,59485184131470611577680754246361939972),(1437,139650056806452),(1438,5152207464826607339253062608076954),(1439,11363577188362316185619),(1440,76775645036653652596768914),(1441,66528037658660),(1442,130857387212871),(1443,1801457994903552024),(1444,1540282755445858323),(1445,873798943896707223),(1446,7859141737248850108564),(1447,544992183921860649),(1448,117661368910023),(1449,12101964876264102830088),(1450,12214730806),(1451,911215751445790204091615789096),(1452,1071983718196240559),(1453,12987016787982039982109),(1454,1531274456545533981),(1455,1531277205324603421),(1456,1612380484343308391),(1457,554662426678488026637833257096),(1458,2810185),(1459,2292152470062705267505270049783812),(1460,1144037465017458783),(1461,139653010858079),(1462,7969822186296669437973),(1463,534854176828936409132123234440),(1464,13577312605487772573765),(1465,1585320401323032607),(1466,1085496718383702182),(1467,80094914636700980019855364),(1468,70124486750212318741995656),(1469,11363464596172608577555),(1470,1396146674501804054),(1471,869297544567750809),(1472,8265069193209423577184),(1473,15033426016),(1474,1148521271623344298),(1475,117269973957713831009583108),(1476,8744810636617775857818),(1477,24764162104),(1478,4464621033075992297528),(1479,104466155413658),(1480,94569275646117),(1481,12544222869319833788441),(1482,139653681234011),(1483,116560715833428),(1484,71637525709722462809505950),(1485,959370087072440473),(1486,195720317935661),(1487,7600927854263769931926),(1488,66526628192333),(1489,1724175665335251888982071854546948),(1490,14124447072712326717601454937149063172),(1491,1053934678895403045),(1492,75264229494198190269325506),(1493,139654621511800),(1494,11073953900),(1495,954871434978828435),(1496,846777897163104364),(1497,8781695141206715383966),(1498,869297544769233062),(1499,1085497268340744399),(1500,71335294317890093301997764),(1501,1744982),(1502,12986944727638283100185),(1503,841892318023973499345259896852),(1504,13691756731),(1505,99517413482644),(1506,14124629654013445302717778970416300036),(1507,1531274456545370141),(1508,480375142882012876927840985113),(1509,186931808477204),(1510,544982288182976537),(1511,130300248522788),(1512,1080995314088116392),(1513,106115020128404),(1514,65289669010057028514939032),(1515,106115624296618),(1516,1121499673456353443),(1517,544996034964021289),(1518,1540282755446136863),(1519,1612349146651091023),(1520,1148547110146531482),(1521,64684689514846208245563538),(1522,15975263202939601338387),(1523,1148521271623278762),(1524,13577312605487772540976),(1525,63477574150375393354602977384137687095),(1526,58640023554810111874711679),(1527,7932969249239876427929),(1528,968380035307593881),(1529,1080969476504428716),(1530,1148547112294277310),(1531,864791194214801465),(1532,8670956115124821655739),(1533,869297544701878422),(1534,206716306645045),(1535,7010591510958125162646),(1536,963883581633183830),(1537,1040435979809628329),(1538,1076489519061254295),(1539,14124589081765086717061592231679492102),(1540,927847638929694901),(1541,117659959255191),(1542,869298094726373530),(1543,1040437629076971670),(1544,1148531167764930743),(1545,1612358492499599401),(1546,9408767324681045205166),(1547,1148540514955804839),(1548,70125519893996081396629640),(1549,6936804533563641110676),(1550,1148547113099706558),(1551,421967250374600801396880600072947041959940),(1552,510083890583760593311727296565),(1553,1058466322647072955),(1554,103371053621283938575827002),(1555,132505849028703),(1556,15705047167),(1557,128658296528998),(1558,1974289),(1559,66196289556262109247160470),(1560,139653681938516),(1561,64080005230591513344573586),(1562,76775940211583180506628283),(1563,139654620708971),(1564,71333744647247422305935524),(1565,9150593984532736573535),(1566,9372026976514685665375),(1567,8486511197879192567903),(1568,1121499673456353444),(1569,136355146358904),(1570,9408830389920309264538),(1571,869298094457921700),(1572,918840439138066596),(1573,129757137699009),(1574,2687559700566053520596915516246242621995597865),(1575,1148531167496429731),(1576,6789194545579405934629),(1577,129758144225455),(1578,1116998272919437369),(1579,8215262357914271178641069148717072),(1580,131957099847792),(1581,13135225826743652696132),(1582,628948501253860543600526557278),(1583,17047568570),(1584,128655343738938),(1585,15704998015),(1586,117660227461206),(1587,14698537122),(1588,72543150109230114912059504),(1589,8855473085557985108026),(1590,139654621249656),(1591,102265856712744),(1592,13873095594086592053374),(1593,120409543688351),(1594,76773430940915565561577492),(1595,129757137698997),(1596,64080005239605309669081234),(1597,9371954898027645567102),(1599,5152326321881675633140641840980141),(1601,1612358492499877967),(1602,136351925133432),(1603,1540287703718486083),(1604,111225344864155834132439088),(1605,1062978718233108643),(1606,9371954901326583201960),(1607,12886425727),(1608,17047224506),(1609,846777347407683748),(1610,846777897163530409),(1611,9372026984762097385631),(1612,126456320483430),(1613,131953878622320),(1614,819738703185780789),(1616,8265105217605241397306),(1617,128655075303478),(1618,58640023550306512717234322),(1619,106663500767381),(1620,103372529342778942411227223),(1621,71939609590682877617750162),(1622,990912328102043799),(1623,13909205359683929710617),(1624,7600914343464887763102),(1625,123157785600096),(1626,75263454537274165730443410),(1628,81921737138244),(1632,69823066983575850637877406),(1633,959372836052836505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2158082,get4 s2158082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2158082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d224dc00d0935 0x312626cc4d0da6 0x1f042d684711906 0x285c3f88a430a86) (w 0x1a143fc87b70fee 0x1f5c62685f6818b 0x9b430f4c27984e 0x73c17f88af14a6)) (q (w 0x221c4a3855b1232 0x1fc45218a690d36 0x133436889a10d0a 0x23fc4be862100c6) (w 0x19bc61388bd1086 0x13643eb85fb0bee 0x156e3218bde899b 0x133636984cd12c1))) (q (q (w 0x1c22fbc5370eb5 0x1184307461f95a6 0x10c21648ff8c3e 0x754127827e95a7) (w 0x9fe0df870883ab 0x10aa384c35717f1 0x25c04888b107fe 0x2f7e13587d88857)) (q (w 0x309e4b3857712d5 0x2b2c44382c717bd 0x2a6c4bb83e30dde 0x309c21586af1706) (w 0x17b43378a830da2 0x1fc45218a670bf6 0x1a143fb8a170f0e 0x10ac3688c3e8857)))) (q (q (q (w 0x10ae26684d909be 0x10ac26f86d11875 0x96433f860a8857 0x28942a88bde8cff) (w 0x2542512ca0b1596 0x19bc4438a250da6 0x1b445c18a830bf6 0x289426f885a944b)) (q (w 0x290c54f87b704be 0x1fc43f787f914ce 0x13642f686d10d0a 0x2002215c42b099a) (w 0x188427284e70cfe 0x10ae3eb842b190a 0x133618c81db0475 0x150233fc0111701))) (q (q (w 0xa6c1a246fd8dfa 0x10ae21589628faf 0x20060ee81b911fd 0x10aa42dc35b18bd) (w 0x58c166442b8da6 0xbdc16f416182c2 0x23fe3a9823a82c7 0x289627284e717c5)) (q (w 0x1742a9c7af0aa5 0x7f60fe84168f5f 0x1e45b3874d15d1 0x1484066882a882f) (w 0x2e061b086db15d3 0x2ee2574cae90d55 0x1c3538bdf8996 0x20ac03186ab0aaa))))) (q (q (q (q (w 0x184c5d84be38aaa 0x31362aa8bb18d56 0x116622c845d083d 0x111422c86a7091d) (w 0x132c02485250aaa 0x3134003848b000e 0x163c5cc431f863e 0x1a0414d82590b16)) (q (w 0x1ac09d8c230c3e 0x15540368c7706e6 0x150430281bc88b3 0x8bc064815b0462) (w 0x31dc1b982cb05a2 0x15ac117c4e500da 0x2eb41b98c9318ba 0x1b463b861308b2))) (q (q (w 0x17c418f855517c6 0xc7e26f842b0be6 0x30cc00981411711 0x29c436e81bf09f6) (w 0x317a22ec6ab0c26 0x17cc18f845d06c2 0x1b6426c85550856 0x3254417431f8856)) (q (w 0xc645d8831906d6 0x11761b5842b0be6 0x1c4462f431f863e 0x2f8c22c8c848917) (w 0xc7c21585f10db2 0x289218fc31f1886 0x139c0af445989be 0xdac16581d709ca)))) (q (q (q (w 0x17cc18f84fb8632 0x155436c431f8856 0x1aaa30fc42b0c0b 0xe645fc4b899056) (w 0x2ec60948a4d143a 0x1d3e31b8af50e9d 0x1fdc5338a1712b6 0x2ec417886870fe2)) (q (w 0x16242c5858f0b6a 0x1494024813b0d02 0x1d3a0d2c1a500da 0x230c50b8677096a) (w 0x18dc3f887f714ce 0x17cc02485898d0a 0x326421585f10a4a 0x1aac30981a50b6b))) (q (q (w 0x17c42f9895f1712 0x10ac36c861f0856 0x2ec6215895e834b 0x18c5ef8bc1191d) (w 0x10ac2f881a50c3e 0x184c41385b48c3f 0x1b645d881a50c3e 0x155435541a58856)) (q (w 0x155c12b83488b6b 0x4ec340858b0b1e 0x15542da882b190a 0x162e21581a50db2) (w 0x18c5ef8bc11909 0x209c642458f8aaa 0x6942c586d90b1e 0x696614842b0be2)))))) (q (q (q (q (q (w 0x16cc1f2857d0f21 0x2cc0ca84f50b5e 0x263a2c5c1270252 0x3642c7cb2109be) (w 0x290c54f87b70b16 0x1a143f887ef0ff2 0x10842a185591302 0x24d22c5c885118a)) (q (w 0x263c55586b102c6 0x1fbc4f38a9f1642 0x68c09480d90d0a 0x1242c586ab1056) (w 0x1b544d2891d064a 0x272a2c5c6450c86 0x74428a89f901ce 0x20ac36e85bb0296))) (q (q (w 0x221c59086ab0c26 0x3145338a43153e 0x30f44c787f10fde 0x148c28e86851302) (w 0x108432186450b16 0x2474442884b118a 0x1832062c6d5134a 0x1d4c23d84d1094a)) (q (w 0x78c1fa823b088a 0x1fdc50b85c90b8e 0x157441782b10d0a 0x163a2c5c0630d56) (w 0x36434287ef153e 0x162c41581a30252 0x1b544d283250092 0x142c49a458b818a)))) (q (q (q (w 0x252c2e481e310de 0x100c34d8a1701b2 0x1fbc59b89d90802 0x1a1461e898f0fee) (w 0x1b54062858b0a3a 0x11f2062c84b118a 0x18c247858b898a 0x20cc00e855d08c2)) (q (w 0xc7c62c80c50b1f 0x10ac2f985f1034a 0x12943a9860c818b 0x78c23d84d10476) (w 0x299c50b8a7d0e9e 0xac434287f10fee 0xc7c2ae882f0c52 0x69436a83250092))) (q (q (w 0x31421585f30be2 0x184c2c445b58d56 0x17cc2f880490b6a 0x6942c780c50856) (w 0x32ca2c4c42b0be2 0xc422c7c80315aa 0x2c8427885af029a 0x2b5463245b58aee)) (q (w 0x16d42c7460d901a 0xfc5cb458f9486 0x27c4306858f0c3f 0xac40ea823b0ea6) (w 0x150c41782610c52 0x1b722c7c3250212 0x1aaa306c6371646 0x1fe43db8a9f0b1e))))) (q (q (q (q (w 0x78c3f88a671506 0x1fbc3fb8a1714fa 0x15745dc458f8d0a 0x1834309858f1066) (w 0x230c50b8a7d03c6 0x10e428e86850fee 0xc7c2c4843d0a46 0x69436a83250092)) (q (w 0x31421585f30be2 0x163e34b89a28b13 0x16b424882830881 0x1d3c25a84d10cf6) (w 0x1edc570803314fa 0x1fe453388c3142e 0x98434287f10fee 0x8642a1855d105e))) (q (q (w 0x216c35544418c6e 0x12428e858f0882 0x23449944418daa 0x1ad406c886f06ee) (w 0x15dc590855b0802 0x183430a89a3131a 0x2b8453e8a8103c6 0x285c5208a9f1506)) (q (w 0x1fdc3f78a671186 0x12422086850fe2 0x17c40d286d5064a 0x31431b842b0be6) (w 0x2d84306408d8b12 0x1a143fb88c3142e 0x124062808d0c26 0x17cc0d283250be2)))) (q (q (q (w 0x9842da408d8856 0x150c2ac882f12fa 0x65400540c59086 0x364281812907ea) (w 0x2a7c3db8af50a0a 0x1fc43f787f914ce 0x137c61f898b0d0a 0x1b544d083250092)) (q (w 0x11065dc8c4a8017 0x14543ce80e91261 0x22f434d85bd128e 0x56c5578a6710fa) (w 0x52c0d1871f0166 0x110430986271056 0x1edc28280c501b2 0x1fbc3fc8a43153e))) (q (q (w 0x25f461f898b0fe2 0x148c21c851d0d0a 0xc94084800b087a 0x30ac36a89a1135a) (w 0x69418f808d1232 0x2e21585f30be2 0x20ba046cc351909 0x253461a80c58bee)) (q (w 0x10e621586d50d36 0x1114251818f0b45 0x2b241fa868107ae 0x1a6c4c1880b129a) (w 0x4a405980cf02b6 0x18dc19280490256 0x17c436a8c3b1372 0x184c4c8842b0be6))))))) (q (q (q (q (q (q (w 0x20ac0d1855f003a 0x2c4d784df0872 0x203c35a4441834a 0x2c8409987a502ea) (w 0x1b8c07480a50e42 0x299c2de81d10a2a 0x29f2052c3e50d36 0x1e8c3e4850510de)) (q (w 0x2cc49b8ac9014a 0x253409d8a010f3a 0x202c34d84010806 0x68c22085231306) (w 0x189c415814b0abe 0x30ec4c884390c26 0x1b544d3853109be 0x222442785f1034a))) (q (q (w 0x18dc18f891f1192 0x2c4d7842b1372 0xa640dd82168267 0x2c0998c42834b) (w 0x4ce34d87348017 0x1ee214cc25115a9 0x75401f82991792 0x129430442998562)) (q (w 0xa6221cc47b09a2 0x235a14cc25113e2 0xa6434d890b159a 0x290c30288330c3e) (w 0x157441786850fe2 0x10ac2f985430ab2 0x4ca14cc00b063e 0x1364355834d1782)))) (q (q (q (w 0x4cc5ef86d88267 0x2c03182991896 0x4ce21585f1063e 0x4cc230858b1771) (w 0x18c21585f10532 0xa6634b88e68267 0x29b414c85670c49 0xc7c2a185590883)) (q (w 0x18922c4c1330016 0x1aac1a68299179a 0x4cc2c484d914da 0x1102099c00b063e) (w 0x150c2ac882f0c52 0x16262498a448533 0x16322c5c6d51219 0x2c5453e826300c2))) (q (q (w 0x299c4618a170cf2 0x1a1436e87f10fee 0x2264410858b122e 0x2812030c91d157a) (w 0xf9428a805d0aa6 0x74423885888aa7 0x16ec57086771502 0x230c50b8a830b7a)) (q (w 0x18dc3f887f714ce 0x2dec3b183528b13 0xf9428a83310e06 0x20ac0a589811936) (w 0xc04442884b118a 0x74456787f114d2 0x136430988e90dba 0x2b3c3f88a670b76))))) (q (q (q (q (w 0x20ac0a5806111d2 0xc7c00581330c26 0x162e21585f30432 0x10140fc80bb0149) (w 0x1cfc002857d07ce 0xf1c5b387770efe 0x12e402e87030dfe 0x29f40e481d10506)) (q (w 0x19dc5b880331502 0x16f42dd8ae10cf2 0x299c4618a171506 0x18dc3f887f70b12) (w 0x1842c586850b1b 0x864298882b0296 0x108418f81330c26 0x18621585f30be2))) (q (q (w 0x124c022807b0f25 0x19dc5408a7d0506 0x285c02b80590cf2 0x1163fb85891186) (w 0x11422085510c49 0x1a1432082190b1a 0xbc37c877680f7 0x2f41e3811307ce)) (q (w 0x16ec54083010336 0x285c530805911ce 0x1634022869714ce 0x14c43f887f70ff2) (w 0x316403d84eb0d0a 0x14c4030864114da 0x2c09986130432 0x17cc2f88421063e)))) (q (q (q (w 0x7442a940458856 0x290c53386730b76 0x18618086870fe2 0x18403dc4d912f9) (w 0x22f430985310b4a 0x2464472884310fa 0x1d5a030c82b0296 0x37c5e68aed04d2)) (q (w 0x15ac60689311516 0x209c09d86810db2 0x304116869b128e 0x26b4421887d117a) (w 0x1ec4d0882b0602 0x18430989a1013a 0x1fbc52089e7135a 0x1a1c3f88a4314d2))) (q (q (w 0xa6448c88e50602 0x10ac099831f0016 0x1160228c2b008a 0x18602286d512c1) (w 0x1ee02280c51909 0x2762de85150b75 0x10ac030807b0119 0x2943d1407b808a)) (q (w 0x137c4c88ac90fc2 0x1a04606856b126e 0x222442785310276 0x3040a586131192) (w 0x260a046c637190a 0x1b6400e808d09b2 0x269c03d882b0abe 0x23ac18f891f00c2)))))) (q (q (q (q (q (w 0x26bc21589b90016 0x2e0228c43008a 0x18636a804592c6 0x26f203dc0bb0a29) (w 0x236022800b08ba 0x18ec3388b731395 0x2f61888504814b 0x272c062c1f30b91)) (q (w 0x2b5c2bc80a513e6 0x2f4443809d13f2 0x30c26f89931462 0x233427784f107be) (w 0x285c533888d10a6 0x1edc3f78a9f0fee 0x150c50281090ff2 0x1a143f88a431242))) (q (q (w 0x20bc13089a9130a 0x13ca06fc9bb1362 0x7ce16081338b72 0x2dba14cc6e518e9) (w 0x1b45dc83bf087a 0x1240318c4b0d56 0x17c42f980df064a 0x18400589bd0856)) (q (w 0x2612022c08d008a 0xa6449088ed14e6 0x11447680c10602 0x23449089bd130a) (w 0x19e2022c4d90016 0x230c31d85c90506 0x101403e40df942e 0x4c45f280e701ca)))) (q (q (q (w 0x19e433e863916ce 0x1dec38a80df0556 0x27e402e873b0e92 0x16ec04e83e507be) (w 0x230c50b81c903a2 0x1fdc3fd86dd14ce 0x261202ec6850fe2 0x52c02e807d89b2)) (q (w 0x248402286131056 0x86429885fb011a 0x23342f884210be6 0x26ec4de888d10a6) (w 0x1844d489b10856 0x28140e940458016 0x1d244f987331586 0x98c15581b30e8e))) (q (q (w 0x316c33c89f507be 0x290c4618a1701be 0x1fc43fb8b4314ce 0x223442988cd0d0a) (w 0x26dc3178615137a 0x26a4022807d1376 0x26c42f9821900c2 0xe2005c42b0016)) (q (w 0x1b04005404581ea 0xe7c41c808280c3 0x25dc54d8964811b 0x1a7c4ae429992fa) (w 0xf0a18fc93b0623 0x3045df442b8562 0x1b7413186788883 0x4a205cc0b90c3a))))) (q (q (q (q (w 0x2cb222ec183031a 0x272a2a9ccb101ee 0x119413a40b98172 0x162e2958bd48b13) (w 0x324a212c65d0849 0x1744ac458d83b6 0x9cc12d458f92a6 0x1aac305842504aa)) (q (w 0x256402e890c8b6b 0x256c43488a512a6 0x1ab42988a3712be 0x1a143f88a690bf6) (w 0x7fc628405d8296 0x163a2fbc7db0b7a 0x256c43488a5105a 0x289402485f712be))) (q (q (w 0x1ab4298805d05e2 0x139421082190bf6 0x1fc453384e709be 0x18a45f9814b0d0a) (w 0xe942da86131056 0x11e22c7cb1d0746 0x7dc547447988ea 0x255432982dd1462)) (q (w 0x24944a98959121a 0x6c44ad8869114a 0x16d4139870502da 0xddc355860b18a6) (w 0x1fdc50b8a4314ce 0x28dc3f78a9f13ce 0x9ce34287f114d2 0x9cc309805d1055)))) (q (q (q (w 0x163c62a8b1d09be 0x182202ec4210432 0x8ba139cc7708c2 0x9cc415823103ae) (w 0x139c35e8b1d00ba 0x136403085f109ca 0x17600586c50016 0x24a44848acd11a9)) (q (w 0x18a464588068b1f 0x139c272882f0a6e 0xe430382368b6b 0x1ae41ba8b2d143a) (w 0x8de32f865d0d56 0x150409b86b90d75 0x197411b882b0c02 0xd445188416826f))) (q (q (w 0x25542e4865303ee 0x24944a98959121a 0x257c4ad8869114a 0x1fdc50b88c314ce) (w 0x29a451b87ef153e 0x5b431686850fe2 0x24ec09b8c550efa 0x139c27280610432)) (q (w 0x197c26c84df0b6a 0x4de005805d0cba 0x137c18385531449 0x5b462b8712846f) (w 0x22843e789411246 0xdd631686ad128e 0x31dc1b984610df9 0xdce0078b990d56)))))))) (q (q (q (q (q (q (q (w 0x21a44aa8a31151d 0x19ec133828512b6 0xce44a9895f15c2 0x230c3f8872d1486) (w 0x1fbc54f87f7142e 0x25641788a850d0a 0x4b412288a30476 0x150430784b5087e)) (q (w 0xdc413c84611772 0x30cc0318c77069a 0x6c40eb822f1056 0xdd41b9816d0102) (w 0x16d409b86b9046e 0x1fdc3f78a17153e 0x136426f84e70d0a 0x17c42fd853109ca))) (q (q (w 0x197c32e862d00c2 0x2c362800b00ba 0x1842f9800b0d86 0x1861d186bc80bb) (w 0x24ea09bc0891569 0x1b1418f422f8d3e 0x258402e800b046f 0x9e6362896080bb)) (q (w 0x17600586c500b9 0x13c403dc0c300f5 0x14dc3148c8a8673 0xbcc48f4371905e) (w 0x13cc0aa87ae85e7 0xea0aaca4309de 0x6fc5444373836e 0xf8c16682cb0166)))) (q (q (q (w 0x105e34d893c86eb 0xea221fcc991361 0x28a4185818d18a6 0x186c0aa430b908a) (w 0x2a6c10e87c90c3a 0xf8c4ba415587c6 0xe4514421d930a 0x154e0078c688a6f)) (q (w 0x85a2dac089192d 0x326c4dd45f1853e 0x6dc06688548bef 0x20ac3538165059a) (w 0x139418582310c4e 0x59636786cb09ce 0x2cbc1be857715c9 0x258c4aa892511ea))) (q (q (w 0x594185c93b12b2 0x137c36786910d9a 0x17da0b2c05d0d96 0x268a1bec05d0d96) (w 0x317a300c98d1642 0xcfc4ac416582ca 0x181631b895112aa 0x25d44c28aa71351)) (q (w 0x24f419f89448c0f 0x258c31b869b1282 0x5960b2843e867f 0x10fc19fc6cf067d) (w 0xdf40b285ef09be 0x17d20b2c05d0d9a 0x32322fac05d0d96 0xcd44a3460d8d9e))))) (q (q (q (q (w 0x174366860c8c3f 0x4bc14c460d82ca 0xa664b2897712f6 0x22e44b581551311) (w 0x109c6324155907e 0x55420b83e3097e 0x29fa0aac6370532 0x1e0406c8a271542)) (q (w 0xf8c25f8b0b03ca 0x25d44c289a907fe 0x10fc29881551326 0x18342f7831506fa) (w 0x17436684df00ba 0x187c367830a82ab 0x59402e85f50bd2 0xcfc2fb415582aa))) (q (q (w 0x5542f785eb087e 0xbf4476415580ba 0x5964908975120e 0x17436684df02a9) (w 0x17626c805d0d7e 0x1a520aac7e90241 0x56c06a41e58652 0x207c30740d58152)) (q (w 0x18545534299853a 0x25644ae89510617 0xdf60718b20867f 0x89220bc3f50b01) (w 0x1b3c64744278d7e 0x7dc2e4443f884e 0x140c2ba84548b03 0x272a1e5c72b0796)))) (q (q (q (w 0x37c59844558c72 0x31631d80c48bd3 0x321a2f5c43f12c1 0x2b5c38c89f30af2) (w 0x17de19288408beb 0x2b5c4e580c513e5 0x1b144de40c593f2 0x5fc0ac460d8d36)) (q (w 0xf2623783c882b3 0x4e2237c3051571 0xac426641398276 0x23632f808c899b) (w 0x30ba30fc5450e6d 0x198c07f462589ca 0x18e61c08c2081ff 0xb7c07580e9183d))) (q (q (w 0xda61b4888a8c8b 0x18e207fc3a301fd 0x18745ce4639943a 0x27e45618b5c8ce3) (w 0x17aa340c8870ce2 0x17ae21f894d0c1a 0x272306c48709a1 0x3c4044695940a)) (q (w 0x4400787ec8d77 0x1a8c4e546e5801a 0x1aea37cc0eb0d47 0x2ffa35dc00d0022) (w 0x1d7c62f46fd8626 0x1c863cc84f08e2b 0x14d441786a50495 0x8fc14982168497)))))) (q (q (q (q (q (w 0x1ec15e42438486 0x23423386108527 0x792046c65f04ae 0x1df20f2c5270bde) (w 0x2f8212bc39f0742 0x1a02046c08d0282 0x2c2a29aca671486 0x1a5c4c6472b87fe)) (q (w 0x78c37d89248e5b 0x2c8453e80d910de 0x229441687a515c6 0xb0e3ac82c28df7) (w 0x74433882650f8a 0x1cde0cd85ae84cb 0x9943b9473f8aa2 0xc5422c4265850a))) (q (q (w 0x1d8c1a98731124a 0x99433c861d0e06 0x79446c80c10e7e 0x1f9440788590d6a) (w 0xcc410c86fb0f6a 0x229441686830bd6 0x202c20084030c0a 0x1afc4b18b2f0aee)) (q (w 0x1b2c4af895312b2 0x12132c95512b6 0x7a437f89cb01ce 0x1a045af8b211826) (w 0x1e9457186710e1a 0x100420187bf0f32 0x2d9a0f4c5771016 0x29245908b5f02ee)))) (q (q (q (w 0x1f0c14282a9153e 0x2be433b86790f76 0x285c5f28b10850b 0x5d459087a70f56) (w 0x2cfc4f9417582ee 0x1f243e8870f14d2 0x272c60981ed0512 0x2b5c3b1835302ea)) (q (w 0x100420189f90e06 0x5d60e785771016 0x16bc3cf814f0585 0x5d4061855116be) (w 0x216435a82850c3a 0x7a43da87e5101e 0x15dc13288f5039e 0x21a4452895f165e))) (q (q (w 0x25544b18959105a 0x1a0c2f5833112b6 0x24344a986cb0d7e 0x7a620085c682eb) (w 0x27b20f6cb8f04b9 0x9961c08a1d162e 0xd1a142c851080d 0x139c3ff42898a76)) (q (w 0x1c409d83f08587 0xec29b434786ba 0xeaa1aec4e709ca 0x296c272843718e6) (w 0x20bc5c0845981aa 0xd8419081db059a 0x9ec63f8a128a6f 0x14de1ae853703ba))))) (q (q (q (q (w 0x144c165832308b1 0xc8e1ae83610a6e 0xd7634185eb02ea 0x20ac65a8c7f1001) (w 0xd7c5ec83490276 0x116612c801306c2 0x1a0c2f5817506ba 0x10721aec6cb0d7e)) (q (w 0x139421b853d03ca 0x121c34185eb027e 0xfc436d848101aa 0xb340ed882f068e) (w 0x17ac1b083211882 0x1db421441e58d06 0xfc41a4806f00d6 0xd1e32086b48643))) (q (q (w 0x77413d85390db5 0x794190813b196a 0x17ac0ba836106ba 0xd1a0f2c4e70d06) (w 0xd7c1bb85170aee 0x29c465a81bf0372 0xd7400986db0c26 0x1a0c2f5836112b2)) (q (w 0x32d2190c1e502ea 0x4c2af882f03b2 0xd1c1908962868f 0x1a0c2f5817506c2) (w 0x79636586bf03ca 0x1b2c19186cb08b1 0x1cb40ba86830bd6 0x1b3c35f81e51326)))) (q (q (q (w 0x796144875a82eb 0x2ac20bac4df02e9 0x9ec0f0428981f6 0xc8e19f895e8643) (w 0xcfe355848f1781 0x232a1a3cc2912c5 0xc8c4a9435d8732 0x25ac56e89a2883b)) (q (w 0x120c2684429934a 0x243222cc44b0892 0x254446c88f505fa 0x145e3eb834885fb) (w 0xabc29bc2030481 0x181630389ba855f 0x1b82303c2f515d9 0x1bee42388811182))) (q (q (w 0x94c386c4e50105 0x1d1e1a5870f89ce 0x4ec0a0876d1969 0x5d23a7c3450686) (w 0xd843a741758d9a 0xa4614883428eaf 0xca62f783290ccd 0x199e20d803b0bb1)) (q (w 0x12be2eb84af0bb1 0x1d6625584a70ba9 0x179420d8a210ccd 0x176415085d48ccf) (w 0x139c27286668543 0x1dde585896e8ccf 0x20ba3c0c62d0839 0x199c0ba44ad895a))))))) (q (q (q (q (q (q (w 0xc5618a8b188ccf 0x118435582ed0a81 0x1cc2176cc230c4e 0x243449288d90aee) (w 0x254c4aa895912c6 0xd0c194834d0e63 0x21c38782971982 0x2d0410085d70cd6)) (q (w 0x179427382ed09ca 0xa5e0ba83150cce 0x157c415825103c9 0x7962ae8bc1105e) (w 0x59214bc4ad052d 0x254c4f0802b0d2e 0x32ac0dd821e8057 0xd7c19041658bba))) (q (q (w 0x1c3c334853f067e 0x2d040b2866b0e8e 0x27c272841b07de 0x5d417684e7052e) (w 0x6ec10f8bb2862b 0x782105c5d70416 0x19a41a1836306be 0x2d04105866b0e1e)) (q (w 0xbb418a85e309ca 0x87e14b817509ce 0x79610f81e5068d 0x87e34781230055) (w 0x196427288390109 0x1e042ea429789ce 0xbb60ba81e5052e 0x2a4417384ab062d)))) (q (q (q (w 0x1cc218ac20d0d26 0xc5e06b868f0246 0xb6c1a683650356 0xbb4510804d0bba) (w 0x5d40428315020e 0xc860f2808909ce 0x4ec3f481ab043d 0x13419084ab0a82)) (q (w 0xc5408382ed1442 0x139c0ba8297010a 0x28843ab81e50112 0x139c0f2808502ea) (w 0x12bc35382da843f 0x1a44095802a85b7 0xb6c2f2804d0d1e 0x22453881ab0fd2))) (q (q (w 0xd845ec874e8057 0x129c19f85410056 0x2141f7821f0942 0x5d40f2829709ce) (w 0xd1a015c4ad09ca 0xac2f188970cb2 0x7940ba808b0112 0x1ddc4d9402b89be)) (q (w 0x1b3c01541e59346 0xec01e85d88057 0x4140d78192807b 0xae365802a820b) (w 0xbaa10fc4e50079 0x20436783ab0d22 0x139421b80390076 0x20aa01dc4e7043e))))) (q (q (q (q (w 0x96435583490276 0xd1c10fc6f106e2 0xa5e0ba802b0076 0xa5a16dc2a30cd5) (w 0xb6c2eb87970716 0xac0ba803b043e 0xd941b08316852f 0x60c0dd8349069a)) (q (w 0x17741c5813f031a 0x178c026841b1956 0x87c16d82970bca 0xec00b866509be) (w 0xee015817509ce 0xa843cb87f50bad 0xa86633803a852f 0x20bc5e0824d0691))) (q (q (w 0x129c349424d8aba 0x9342a042ed8956 0x1a5c1ba896e849b 0x180218ac6051862) (w 0x25c218bc1e516ca 0xc5e18b863106ea 0x30c418b851b12e9 0xc5431684b307ea)) (q (w 0x36409584870166 0xbac42a862b03c2 0x1a3c348861304f6 0x14e40d581bd0d56) (w 0x93409d8341067a 0x17942f1804d05da 0x2241d5820d095e 0x137c009803b0116)))) (q (q (q (w 0xac1508175043e 0x1964511402b8d9e 0x1b2c015403b88ca 0x83459e402b8d9a) (w 0x22c0448c670a7a 0x19e015817500ce 0x1baa0f0c1ed0695 0xa5c15185e30836)) (q (w 0x7b600782530696 0x20da0f2c1e512fd 0xac27284df0d9a 0x2ea40b2421f89ce) (w 0x644269866b0416 0x137c29e81ed010e 0x19c273821f002e 0x24aa015c02b02ea))) (q (q (w 0x1b2c01540678a06 0x21c0f0402b8d9e 0xae35f802a82cb 0x18420bac39f1635) (w 0x196c4f741918cb6 0xe9c3cb829483db 0x4401b420b826e 0x4fc082421f801a)) (q (w 0x94e0cf8b0e820b 0xa5630a88190d09 0xb4a150ca3b0859 0x1afc13c431581a2) (w 0xc5e18482e884f3 0x1c1a190ca9b1311 0x171c1418ad707fa 0x99c5f48a59162a)))))) (q (q (q (q (q (w 0x11c42d64329897e 0x2eb4168433d88ea 0xd8e24b83c8867f 0x2e3a0ccc19916cd) (w 0x2f9a1bac3a1027e 0xc943d043ab8e1e 0x327456888d28793 0x125e0248a4687df)) (q (w 0x128644c8adb1129 0x12b61898049055d 0x8f228dc3a3139d 0xe8435e423d8092) (w 0x22c14b8c1c8a73 0x10a44bd4297810e 0x14f629e87468853 0xd8e2ff83630b75))) (q (q (w 0x14f229fcacb12e1 0x1a7c4a5453d873e 0x18cc1b145e39366 0x1d143c58b310492) (w 0x2d7c28a8ad701ce 0x140c282807b13c2 0x2a7c3ea8a4315b2 0x186421183310fde)) (q (w 0x299c30a85c10c2e 0x2d0c0e486850fe2 0xd8e34f89448493 0x8be4ae853d045d) (w 0x22dc30e81c70db9 0x100407580e9018a 0x8be362822e838f 0x10da211c4d912a5)))) (q (q (q (w 0x15ac28183f50dd6 0x8bc3f78a9f0cbe 0x255221bc59112aa 0x10dc342453d8a06) (w 0x824118443792c2 0x9cc42684e709ca 0x92c1d1865f0b22 0x141420186f88413)) (q (w 0x251c4a089230a06 0x2a7c29e423190ca 0x2342f586850fde 0x14f62b58591045e) (w 0x1c040da84731045 0x24343228b5f066e 0x24944168a431382 0x52c0e343379396))) (q (q (w 0x92c13988871056 0x100445b886f066e 0x1f8407480eb0806 0x257c492895b0a0a) (w 0xd44ac8955105a 0x1ab429882310a7a 0x290c32f85fb0502 0x279c3fb8a170fe2)) (q (w 0x1edc12f87ef153e 0x16442f586850ff2 0x8c62b5822f011a 0x92e117808d1275) (w 0x21ea050c0a10e19 0x882139c2f117fe 0x27e42fa86f50382 0x236437e88f50396))))) (q (q (q (q (w 0xa040b780e108e6 0x1edc3fb874114d2 0x2b1c41688690ff2 0x290c5af85030806) (w 0x2a7c28280d90fe2 0x2b0a070c6850fde 0x22dc2b38aed038a 0x28407089cb0e36)) (q (w 0x100c06c851b04e6 0x256c48685030a0a 0x25644aa8869105a 0xb541d182090496) (w 0x2a7c3db825f0462 0x1fc43f787f914d2 0x17ac140856b0d0a 0x8bc0468591086e))) (q (q (w 0x1412050c6c10846 0x1fdc50b8a31038e 0x1a143f78a9f0a06 0x1afc36280a081c3) (w 0x706018871a8143 0x164c0e2c6c50ef9 0x1722050c0a10b2a 0x290c44381c70c76)) (q (w 0x1a143fb8a170fe2 0x100c20080eb106a 0x140c2d7814d01d2 0x2a7c3db84f10a0a) (w 0x1fc43f787f91486 0x1b1421141c78d0a 0x82640a83108397 0x23d433c82a913f1)))) (q (q (q (w 0x1d7c2f386130296 0x19244ae82970c16 0x1e44e587dd0d3e 0x106c28185790aea) (w 0x2a7c443820907ea 0x1fdc3f78a431186 0x25844af86850fe2 0x2294434882d1276)) (q (w 0xa6c0e584e512b2 0x198c36086c5053e 0x1ab42e18b1b02ea 0x13fc140808b0142) (w 0x82623d8c1882eb 0x15d430c8b5f0dc1 0x26ac4d089190af2 0x8be05086bc8443))) (q (q (w 0x22f44d586170441 0x8c61b083aa8443 0x82a125c3df0795 0x884124420b8092) (w 0x299c45e89ab1232 0x2b643f88a4314ae 0x88634287ef153e 0x1d245af873303a5)) (q (w 0x86c13182ab0ee6 0x185430b81b30cf2 0x1fc45218a671686 0x1a143fb88c315c2) (w 0x285c0d9c62f13ea 0x1fc45218a570fee 0x1b144ae41d38d0a 0x8844f081d30493))))))))) (q (q (q (q (q (q (q (q (w 0x8c4362896112be 0x72c1408531011a 0x1c9a046c1750d82 0x285c14083630366) (w 0x1fc45218a570fee 0x6ce12485eb0d0a 0x295c0708551038d 0x2a7c56c87f11486)) (q (w 0x92c41a40e18fde 0x15e428080e90b96 0xbc41058bf6838f 0x1b9c3c781c705be) (w 0x2d3c47a80e10af2 0x28c44a886bd06ee 0x2294492872b110e 0x1b14030895b12b2))) (q (q (w 0x14c40d985fb0cbe 0x1fe402e8281010e 0x279c3fb8a170f0e 0x2b643f88a4314ae) (w 0x28434287ef153e 0x5d40e5808d0bd6 0x234362895e811b 0x15e45ee408d8d82)) (q (w 0x5d6362895a81c3 0x137c362808d12a9 0x6ce585890e811b 0x110a0e3cb0b12a1) (w 0x1f9c23d8209156e 0x23635f808c8417 0x1b943fe830b0031 0x1aec33f8011001e)))) (q (q (q (w 0x25fc21d82948443 0x1df2118c3231306 0xfdc4f942498cc2 0x1e1c5618ad70dea) (w 0xcec16380bb03a2 0xf8c515881d0fee 0x25c448e89c10d0a 0x26944c789b9126a)) (q (w 0x260446288851096 0x17e408482190462 0xd9423685d9020a 0x6c423581bb069a) (w 0x93452d834b068a 0x234110813f02ca 0x139c31686c109b2 0x1af433084e50836))) (q (q (w 0x1f4c342424b8142 0x247210ac21512c2 0x26e449a89030286 0x8562f38143842a) (w 0x41410a823d0285 0x6e40dd834d06ca 0xd1415b844f048a 0xdd41268a5b0696)) (q (w 0x234124813f02ca 0x28435e862d0d82 0x14fa082c24b09ce 0x1a143f88a670bfa) (w 0x7920a1c9b91366 0x1a143fb87871686 0xd040de81bf12c2 0x17741fa84a7049a))))) (q (q (q (q (w 0x139c44988130402 0x2344a9814309ca 0x17e426c81050742 0x2aba0a1c0a10d82) (w 0x804257416587c6 0x6f61d08bb318ce 0x4ec2af87590a81 0xcac52682fc83cb)) (q (w 0x299c21481bd009a 0x6ac29486850fe2 0xe844a98bb303ca 0x23405086c1020a) (w 0x1360a1896109b2 0x1e1c2ea83f5038d 0x1fc453384290fee 0x1b044a981430d0a))) (q (q (w 0x144a0a1c96109b2 0x1bbc55781bf0166 0x50c4dc897107c6 0x1b0426c804d12a6) (w 0x1364360841c809b 0x34110404d809a 0x1364026862d0cc2 0x4141d086c1011a)) (q (w 0x2342f38896809b 0x126c35487fc8287 0x28d400680111136 0xb7449241bd8742) (w 0x279c0e3c5dd03c6 0x270434284110fde 0x1fc45338377037a 0x1340a1808d0d0a)))) (q (q (q (w 0x71a0a1c1050742 0x279c5a181bf1386 0x10441b086850fde 0x1341bb825712ba) (w 0x257c4b08143020a 0xe8404682490d82 0x141c4aa404d820a 0x258434487ef153e)) (q (w 0x8c42f3820b07ea 0x3dc178832f12be 0x2a44126886101b2 0x296c1a581e10376) (w 0x18b43308265027e 0x13416a8b07073a 0x28436084d9011a 0xc41d98872809b))) (q (q (w 0x15d42814031806a 0x41607b8316806b 0x13c2026c04d063d 0x30446344143817e) (w 0x1320dec3a5189e 0x100c01a404d8d8a 0x71e360895e806b 0x37a0f0c27104b9)) (q (w 0x1a143fb81d30c2a 0x256c4f0895312ba 0x71c18f84d9009a 0x2472026c6c512c2) (w 0x244a0e9c93505ee 0x319a0f2c92b05ee 0x195c1d088930076 0x134c639403b983a)))))) (q (q (q (q (q (w 0x8862728215827e 0x8c62328a2318cd 0x13404686c50efa 0x1ec211ec0a10a72) (w 0x91644f813f09a6 0x1dac2e481f70d45 0x44007803501c2 0x92633f89ed001a)) (q (w 0x1ab429882450442 0x23401d83310bf6 0x92444f42458142 0x285c54f82450742) (w 0x1a1401887f70fde 0xcc42fd86ad0a62 0x18b4050808d0076 0xee026823d0cba))) (q (q (w 0x20bc230813f0a81 0x2fd45098c2304ca 0x300211ec2d5073a 0x8c2110cbf50442) (w 0xe8411042318cba 0x8f4118803b1802 0xee026808d0142 0x155c27283a10429)) (q (w 0x134046803b0462 0x62658e81888077 0x79c0f58bc509e5 0x48c2ba88f50166) (w 0x10cc21a85030bce 0x23642ee83f50836 0xb7c50681e301d2 0x2294416886905ba)))) (q (q (q (w 0x1c58e8ae88247 0x1e4e08bf7079a 0x1c16e81230f35 0x1fbc52189e7153e) (w 0x1b144ac86850fe2 0x13941bb892502da 0x6242308183143e 0x1b14046803b074e)) (q (w 0x1e02681cb045e 0x25445a7820b11e9 0x25644af895b0e56 0x2341d3818906ee) (w 0x1e1c01d805d0d8a 0x28436086850fee 0x1b1449284d9009a 0x13940e58007083e))) (q (q (w 0x221c05c4007845e 0x7a42e481f710de 0x257c4ad803514de 0x2564070893b114a) (w 0x1fdc50b88c30ff6 0x290c52b87ef153e 0x18b449286850fe2 0x195c01d81cb0062)) (q (w 0x1b1402686c1000e 0x195c1d28892800f 0x9d438240b9983a 0x1cac37241238c22) (w 0x19fc35d821f0412 0x1a143fb87870246 0x313c1d2841f113e 0x136435e84e5037a))))) (q (q (q (q (w 0x23405c805d0d82 0x2e40ba41238142 0x18920bac0a1011a 0x32b20c1c08d143a) (w 0x110c4a8418986e2 0x14ac0c4847b0fce 0x3f4177808101ee 0x136454d85c903c6)) (q (w 0x60c31686c50d82 0x1740ba84e5083e 0x1fdc50b803b0246 0x23400380b90d0a) (w 0x1b1460a804d0142 0x2552003c007011a 0x2542003c0070d8a 0x1fc453389531596))) (q (q (w 0x1c1434984110d0a 0x1f342c486110c26 0x1b1423286bd026e 0x1c32e80a10076) (w 0x3112050c4d9009a 0x139c417881f02ba 0x197404485890c22 0x39c5f240fd88ca)) (q (w 0x37c04e812d1396 0x10944178613188a 0x119432e84910b12 0x256c486853516be) (w 0x295c4ac88a5038e 0xc404680fd0d8a 0x1fc45218a670ff6 0x254c4aa86850fee)))) (q (q (q (w 0x1c36284d90142 0x1602003c04d0076 0xa4c277404d8c76 0x17aa046ca4314d2) (w 0x1afc26f803b000e 0xee1e8841a800f 0x221c01a80e10dc1 0x29a454f865316be)) (q (w 0x1fc43f78a671486 0x1a04ec2f717fa 0x3c3fe40078d86 0x242a050c011001a) (w 0x19f207ec8d7102e 0xe8c05c41238fc6 0x197c03040b9983a 0x4de008855280c3))) (q (q (w 0x26da0aecb43186d 0x5bc16f417598c6 0x3844c9418382e2 0x6f6192871e8313) (w 0x71e35b86b90325 0x6c2d683d7082d 0x290c54f87b709de 0x72e3f887ef0ff2)) (q (w 0x2d618080b50581 0x8fa0f3c3251571 0xe408381d703fe 0x30dc5a185e283d7) (w 0x306c038420982ea 0x68c241820b86ce 0x124595844b0892 0x1e5c1e14215864a))))))) (q (q (q (q (q (q (w 0x22c04382ad0482 0xf0c1728216843f 0x79a110c21f0482 0x15b40e5422f8232) (w 0x8c626284468397 0x8f610282ad0481 0x9161b3842b00e1 0x33422584490906)) (q (w 0x67c0408b2b081a 0x297411780f1031a 0x9262f383250092 0x129453c8a75020d) (w 0x104410a844b018e 0x179c11e8249143a 0x85611783250092 0xd9c03882b10441))) (q (q (w 0x22ea110cca707d2 0x2acc00781eb081e 0x14da0f5c01703ae 0x102c50e8107055a) (w 0x329c11084490812 0x31c066811503d6 0x8bc192804901a2 0x7ae1928ab9042a)) (q (w 0x1c424284870d55 0x291c12181db0592 0x85407b80490112 0x67c59580cd01f2) (w 0x886117832503d6 0x1fc1108017118d 0x7ac04480f9033e 0x1fe10a822f0092)))) (q (q (q (w 0x7ae0eb836b1865 0x8860d387b30c3d 0x1214243836b0d55 0x329c1f484450487) (w 0x9260c6824503d6 0x1b1452d882b18bd 0x6341228c0b091e 0x25e454f81a68497)) (q (w 0x25ec342805d0fde 0x1764bb8983007e 0x318c126c6851379 0x290c36287f1163e) (w 0x17452d854309e2 0x92c2468561002e 0x10bc218841f07a2 0x334122806f0492))) (q (q (w 0x67c0c78b2b0166 0x12404480f1031a 0x85411780d9064a 0x17603f85ef1816) (w 0x2ae2078c0070015 0x12402e8a4d022a 0x2d3202ec22f064a 0xc9402e821581a2)) (q (w 0x856192821480bb 0x1d9a124c46f00b9 0xf0c1f48c090812 0x329c0ed823300e2) (w 0x4541b581eb18f2 0x3cc10a8249019a 0x8bc192804900ba 0x68c595405d80fe))))) (q (q (q (q (w 0x85619280cd00ff 0x75c0fe8b7f0759 0x3d419284e10072 0xe207cc0f901f6) (w 0x3d410a81eb09c2 0xe6117805d09ae 0x131430684850d55 0xfa422484450bda)) (q (w 0x1c40ed8c3280bb 0x57c1b58abb00ba 0x31c068821503d6 0x1241928039024e) (w 0x7ac1e9815e80bb 0x49c06380d1042a 0x17401c8049064a 0x167400385a280bb))) (q (q (w 0x76c15885f681eb 0x8561c8825283fb 0xc9406681a30e3d 0x85410b41a38072) (w 0x10241184215844e 0x87c10a83e90022 0x174063811d06e6 0xc94024824106d6)) (q (w 0x17dc0ed807103ae 0x8561928ab90346 0x90c1f483d3088d 0x79c06381eb02be) (w 0x12410a82b100e2 0x8560d1805d0a46 0x87e63c822b1495 0x29043f886b50499)))) (q (q (q (w 0x150c27887951486 0xfc1f8862d15d2 0x166c43583ad0966 0x44059836b0d8a) (w 0xf0c1bb80c702be 0x51422b811f0466 0x1bc1b583250022 0x31c0f5815f023a)) (q (w 0x20ac22f8608823f 0x8cc1e1838b0412 0x1b14044866d037e 0x51c1da8192844f) (w 0x166c11387110476 0x87c10b811f0d8a 0x474078836b064a 0x47e06381eb02be))) (q (q (w 0x8ec0df875f0411 0xa8c14d8389072a 0x47c15683c3053e 0x2ae41b58325023a) (w 0x324c2f8411f864a 0x76c26681eb048a 0x82c03880c7023a 0x85421e8433023e)) (q (w 0xc94024836b0da6 0x148c29285270072 0xe60d1805d0a3a 0x17601c85e703f9) (w 0x57c20683e9088d 0x297412181e7018e 0xe419280490bce 0xe60d1805d00e2)))))) (q (q (q (q (q (w 0x1764c18a1b09e1 0x2ebc22385d30e29 0x207c0ef806b01ae 0xe2c1cb85230242) (w 0x17dc1c0845d031a 0xe41da83b70482 0x4760248325047a 0x90411f82b103bd)) (q (w 0x1c6c0018406823f 0x1b9c3bf85050a06 0x76e0c780f48347 0x1cda0efc6991375) (w 0xff44e641e78a92 0x186c5c341fd87f2 0x82e64a80708413 0x85643888ab129d))) (q (q (w 0x85e34b86991331 0x1a6c4a58a81128d 0x89e4248986843f 0x8ae4bd89d309dd) (w 0x267c117c69b1285 0xf410089fe8463 0x287201ec4e509ce 0x1a6449c42438bb6)) (q (w 0x24e4003892c848b 0x92e2bb856d0493 0x93645a80071199 0x261212bc4e50585) (w 0x97e05980d109e2 0x13e3a9804f0475 0x4be1ff812f1501 0x99603582510ebd)))) (q (q (q (w 0x1df2139c6990bc1 0x17b422542758d9e 0x1b141394293899e 0xac4138823a84e7) (w 0x170c005823e852b 0x1cf416081fb037e 0x3bc38580010146 0x44416e82df0432)) (q (w 0x227c15981368017 0xdc1c086430c7a 0x1784008800f001a 0x1b2432340a38d8a) (w 0x2c3ee85030b8a 0x1abc08880a300f2 0x1dac01b802d0702 0x1e3454f87f114d2))) (q (q (w 0x34007801104e6 0x279c16e8863064a 0x9d42ab86890fde 0x2e36285e10d2e) (w 0x15dc016c4df1801 0x1fbc520800b0d6a 0x9d42ab85e10d12 0x9cc3c686d50cfe)) (q (w 0xddc006800f0022 0x1b2400c400b8d8a 0x2c2be86b50da6 0x1a243f78a4106ee) (w 0x9d42ab86c50bc2 0x3c00886d50cfe 0x27c5dc400b801a 0x47c07885e700c6))))) (q (q (q (q (w 0x20bc12e80711056 0xd0c1a28139052a 0x2c369869b0f52 0x1b142f080370702) (w 0x9cc3c686d504ea 0x3443183251136 0x3292005c00f0022 0x44007800d17da)) (q (w 0x48200cc6c50bc2 0x6fc059823b0776 0xc941a682bd057e 0x28741c088630016) (w 0x443f88a69006e 0x644f6800d001e 0x226c13a85570d12 0x1b1434b85e08017))) (q (q (w 0x189c2ae86aa806f 0xb2031c3771846 0x27b44f38063141a 0x155c34487ef0032) (w 0x1e3401b80a104ea 0x9cc005869b0f52 0x3400786c50bc2 0x1a6c3d4835b0022)) (q (w 0x1784008800f001a 0x64402400b8d8a 0x3444d800b05ee 0x9d42ab8011001e) (w 0x44007815e8017 0x2e3be800b001a 0xb040a9826d08ed 0x6652985bd164a)))) (q (q (q (w 0xaf40a9826d00d1 0xcc400c402d8582 0x299c17f876b0ed2 0x155c4ed87f114d2) (w 0x2c24d81cf04ea 0x3c3be815f1136 0x342c1800d0022 0x1782005c011001e)) (q (w 0x25ba005c00b038a 0x1a644ab400d8c2a 0xd841ac835e801f 0x1b3c00784268023) (w 0x18dc4cd400f8056 0x236a015c6b50d32 0x6b40b5403787c6 0x158c27b8bc280c7))) (q (q (w 0x2861d2800a80d3 0x28e4b1800712ad 0x842077c69b0d42 0x124149411f836e) (w 0x135c29741378a4a 0x20c005413989fa 0x318c62d4083810a 0x82a042c7f114ce)) (q (w 0x54e18c885f06ce 0x26e2040c0810105 0x136c04040838c62 0xdac16581d702bf) (w 0x264a0d6c31909ba 0x21c447689390eea 0xc6416641c598da 0x280c3aa420b86d6)))))))) (q (q (q (q (q (q (w 0x24dc4c8805d133a 0x17636e89a711d6 0x84627384e50101 0x71202ec0b300b9) (w 0xb3402e81bf0e22 0xc6430984fb10d6 0x1b3c0d686d506d6 0x29c3a1405d8d8a)) (q (w 0x1745318c0308de 0x29e270808080bb 0xdac18c82cb03ae 0x87202ec05d09c6) (w 0x24e2042c08518c6 0x317a0e2c8ed05f6 0x3e4526426d851e 0x3e618c8119031a))) (q (q (w 0x3e409484e10a51 0x122c01c83190472 0x2041368319076e 0x5744dc40f9818e) (w 0x2160ba80850d0a 0x8cc1e18159068a 0xe427282cb037e 0x31c0f580f90102)) (q (w 0xc6436286d5019a 0x6b41b586cf00ba 0xb8c008808481f3 0xb2c2ec81bf040a) (w 0x3e4270803d07a6 0x33406381eb0102 0xe4367836b035a 0xb34362831900ba)))) (q (q (q (w 0x174201ec31906d6 0x1b4c01e86270c52 0xe2c005403d80ba 0x216350893e80bb) (w 0xd2207cc27b03b9 0x5840d4411984b2 0x58634e895c82bb 0x2a0bac5990015)) (q (w 0x1a520c6c3a1073e 0x266a0d4ca671486 0x15144cf41df83be 0x22404583a883d7) (w 0x29e27180a68467 0x182c308848108d1 0x1d2a11cc4e109be 0x12ac307426d8cb2))) (q (q (w 0x55c5d142738c16 0x8b42dc80b5058a 0x187455780c10602 0x2b3c3f88a690182) (w 0x193c328800a845b 0x9ee06a82cc84eb 0x2942064c0c90101 0xc241664293800e)) (q (w 0x1c4904295819a 0xa5e48988830aee 0x6662d781990b59 0x241a01bc03711b9) (w 0xa7e1c9838718de 0xd0a148c2910569 0x9be1e1829104de 0xba2148c6d510f5))))) (q (q (q (q (w 0x1f2c137815901e6 0x1b1419a88f306b6 0x29ac54a40f3853e 0x139415241598d0a) (w 0x1a5c480426f8f7a 0x9bc00382a5920e 0x23cc1ad87cb0282 0xa7c0798007066a)) (q (w 0x234443d887505e2 0x1b4c14888ef0602 0x56c00840f390f6 0xd8428983490152) (w 0x85c5ca899e8153 0x248c07e893e82b7 0x85e11b8c5e81fb 0x64211bc6210c15))) (q (q (w 0xee14d8b590076 0x1a4a0c8c1eb1309 0x2a0f5cc4f0832 0x8e2137c65d0cbe) (w 0x99a11cc0a704aa 0x1afc0ad42558c7e 0x1c36783468523 0x92c49542918522)) (q (w 0x33c0d5424b925e 0xba4094812708ba 0xa6e367895e8357 0x266c0038c3d158d) (w 0x1a143f78a9f004a 0x26e44d685a509fe 0x16ba14dc9710536 0x2cda0a7c14f02ae)))) (q (q (q (w 0x334237415781b2 0x1c943bc8406853f 0x16b4428819d0926 0x67628184ef0b5e) (w 0xaa61bf81110d69 0x156406582710021 0x225a008c1670ac6 0x32e0f6800b0cb2)) (q (w 0x143a0afc4dd02bd 0x265c4ca89690c6e 0x1e3a0b3c99f1336 0x1244e441ed8e3a) (w 0x21c07a80608567 0x147428640618116 0x4c08342b5881e 0x5260098148820f))) (q (q (w 0x51a15bc0130289 0x540a240138026 0x5600a80d6828b 0x202057c0af0101) (w 0x50404040ab8156 0x31e063808081af 0x842040c13d0101 0x195c304413d86e2)) (q (w 0x51e00382568283 0x2cca019c0330189 0x2a7c07040c58afa 0xaf626c887084af) (w 0x2bc2161c6d51275 0x11e45d042c58186 0xb7e2a287828593 0x2e92171c6cf1275)))))) (q (q (q (q (w 0xb9627884ef140a 0x512173c45105cd 0xada056c0ad030e 0x2a056c0ad030e) (w 0x29a0a2c38f0722 0x165c0ba42fd938a 0xc4617d811282eb 0x171a18bc3091735)) (q (w 0x25e2146c5cb051a 0x115218fc8e10182 0x12dc2d643238c76 0x16ba195c56f0a8e) (w 0x42e2b681a70216 0x28a19bc3ff12a1 0x1dca051c56d0aee 0x19dc33e8263050e))) (q (q (w 0xcee18d883c84c7 0x167a1a0c5e71581 0x87e3fb8a17043e 0x2a1a5c755124d) (w 0xd361a1839b0732 0xafa1acc5590d55 0x179c4d8436389da 0x101c50383e686cf)) (q (w 0x1a1451e867c86e3 0x1b8c0b98b4686e7 0xa74230870886eb 0x301c476429d8712) (w 0xb4c18c831b120e 0x6fc466888d0166 0x1f1c2d4810c86ff 0x137c4c9410d81ba)))) (w 0x1fe45308303021a 0x10d8322 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696116740),(3,2089179),(4,1540281106178498585),(5,13825851550),(6,1053952271551668296),(7,16711844027),(8,8154420250116736983189),(9,981886984288174235),(10,954870335467126933),(12,7221300426536340583060360768126980),(13,1540284404982276166),(14,130307900055741),(15,10182836931263069331474),(16,188186834760201105790816354310),(18,12618036870511374032969),(19,8707921675158453280930),(20,1148536114761744543),(21,115461271192207011437330494),(22,6247252051825009350696904639512580),(23,145140367032329),(24,14362288135),(25,3991987215282222468387090580906244691193888772),(26,1540287703919812687),(27,954873082366435352),(28,905329640121639065),(29,4827795387310923906688518142222511),(30,1067480118233309353),(31,954869236425367636),(32,4464440851152175808532),(33,145138219417609),(34,968380583385440407),(35,13423018121),(37,11275534473),(38,1612350795918270511),(39,594269254085536595229594140808),(46,927847638929727662),(47,2555858464789129534723152861593606),(48,9408897946663968497839),(49,4543804502870635771214118203359380),(50,544966344794513428),(51,12618536816799457525814),(52,121510330540195),(56,13691617436),(60,14942214005766452543494),(61,25692219556204164505796614),(62,139652674601044),(63,534850852614991881575043637396),(64,873801142920011931),(65,9150665994297548857451),(66,116560715538516),(70,8457992611381862605087017934127110),(71,954862087989067925),(76,855785096552456355),(77,229254349103172),(78,164713781367789105920887681178640851189764),(79,1080987069898670280),(80,1148531167496429742),(81,105559626604631),(82,533621239656033187857368314968307694436358),(83,1761442),(84,981887535252062372),(85,13020446869),(86,119857237680279),(87,13020446871),(88,1071986469458370723),(90,11363739314099469885459),(92,9408897950512796254391),(94,479174399413653635703409560385833331261444),(98,12987079838376688607257),(99,873797844385079445),(100,873797844385112213),(101,8671014676764122488990),(106,116558635663509),(107,986394983572717723),(111,1914091971288031279),(112,1540284404713578527),(118,10256632915856673923090),(119,1572923),(120,136355080093915),(121,810740300024061992),(122,1008928926440472734),(124,130303403532450),(126,762635144131242374202502119482),(127,9408879931715770310831),(129,4464621031975742414896),(130,855784546662342809),(131,963870386755453079),(133,871613154393567495822409670677),(134,513188016605824207419372780137501415342099),(135,1148547112495603902),(136,1396176911138742319),(140,1058449279075770522),(142,38552297629426327288967101697735540889),(143,819750800968704165),(145,1873559574641508400),(151,4685981958111478079561),(153,1531283802394238996),(155,8892344063958369771673),(156,614085967448973804700899147924),(158,15772393691),(160,1148547663124029642),(161,1531274456545337369),(162,113262651236535),(163,14698168446),(164,981886984288190619),(167,1585320401457094685),(169,959378883769442473),(170,524942193886252037197503053960),(171,83021248839767),(172,4464621025928227135520),(173,17047568602),(174,8264970106869923430552),(175,1745058),(176,15705047131),(177,11437526295343385714710),(178,66526158331924),(179,7464555680227807377270070825549914),(180,121508182917277),(186,140202699579566),(190,130869688240410236721250326),(193,1396146674501689375),(196,103372529486879834889445407),(197,122608164495519),(198,140201558532283),(200,9371927890719908044893),(204,479136349937748310581725045918251253547012),(206,32156849911509781574087329005253489014885029478424),(209,3813566279774634013344388869137246595292725254),(210,126456052408487),(211,1540284404982276118),(212,1032474637155720488923407974406),(213,4543794605697329732209195749654664),(214,117110941851817),(215,1008911880453062808),(217,812149118703527018417911021620),(218,1878024136908111907),(222,60755643640043876140630164),(224,193134968324319696343904960528),(226,9371765728147974070329),(227,9408915925874414665878),(229,7647042885508448553198579452928085),(233,8855256909476933795897),(234,71335294173751263377039523),(237,1008928926440472727),(238,94569275629730),(239,139654084640880),(240,1053937981793280162),(242,7896026217644036898873),(243,12986944728738532925465),(244,1612349146651091011),(245,77077802691061419875950755),(246,2711831),(249,102770058352531977319915540),(252,10846928735012546469922),(253,10847144907794660253730),(254,17115291237433247915540746219387142148),(260,14315182367881767813124),(261,106115020169364),(264,1794210),(265,1035923583082487970),(266,17047437498),(267,1917114),(270,1144030867007455301),(271,933483565266195341788210069574),(272,3579078225700204445718),(274,17047691390),(275,8043744286523381202967),(277,12544794893000681193564),(278,20106865618431104442132124938300080132),(279,119859250716762),(280,139652607983706),(281,1144028117692047546),(282,65289669010055928265121957),(283,132507124981930),(284,1071985918360535198),(286,70126220802706440843501704),(289,72846303932862655343345815),(290,139650191286326),(292,100064014581814),(293,1008923976489754678),(294,8456454161),(297,58337681405927365620785305),(298,13577375657530682105901),(299,1860039978256883743),(303,102768066428468579496083548),(305,61146779985810572598452726305787084804),(306,130857655820461),(307,1657386792661942317),(310,1058472920455176358),(311,140203773485214),(313,129758144356522),(314,132507192090782),(316,2089080),(317,7822266265150013268120),(318,1062978718233223331),(319,846777897162416149),(322,6937391252185562132844148886659141),(324,7932928714643200041113),(326,196819494158383),(327,1040437629345521833),(328,2040042),(329,1148539415243096220),(330,846777347407585433),(331,963869282814124084),(332,1062978718233215141),(333,8855473093253559754839),(334,8707921669112817213615),(335,869295345544437913),(336,1697901044883292168),(338,139653681578024),(340,115463853326531619587547183),(341,1369121227842879528),(343,72846340749794557503545480),(345,65289410674559257953902742),(346,8191322756459869184150),(347,981874339568910491),(350,14295711871),(353,15101018170),(354,12545173125540727922717),(355,66526158290973),(356,195721190613069),(359,824258248618221716),(365,9372026984762365821119),(367,34155954870291655826251849),(369,16711630906),(370,6896247071900425673972406426845188),(371,1044962119492493478),(374,1040445327000658083),(377,9150395774467387613225),(382,1044962121572991145),(389,4169459615447751761993),(392,84629271732805453310230536),(394,7859159753297432445081),(395,959370087005331609),(398,206716306530329),(399,8043735262827290992661),(400,108207125960685133325140041),(401,118478899786350502980222982),(403,1396146674501820463),(404,275402994947823593608985523551801567305055614984568836),(405,1585320401255915597),(410,1144037462735388731),(411,900825485503291463),(412,841827035144166993446876348422),(413,65289853441459620326613142),(414,1585320401457225797),(415,846776245681070188),(416,69822882502625414641688712),(419,17047568576),(421,846811439877232581517486129177),(422,927844889882189994),(423,968378385838825625),(424,11363577187812761837597),(427,112163139592379),(428,129757070663868),(430,842274297670394025),(431,104466155479210),(433,93090719587568061933617205),(435,9371995438669890568294),(436,106115020071065),(440,252565158334463871949644275778),(441,544997684567212080),(442,235231578678257042854070321156),(444,118477608298068373619736582),(446,12618144956902162227225),(447,345758956230612967839257359520810165043221),(448,113261375971486),(450,279808000370303285935342747654),(473,66526292525078),(480,2194800032385321308686015562851482927395126465505192361988),(484,65289410719595254227607702),(487,954862088324022309),(492,195717969240100),(493,1531274456545730627),(499,11953868503918762827842),(502,112163609419970),(503,819754098429468729),(505,7527140881267734954138),(514,12027664488512367419458),(515,12027736546106405347394),(527,1035945575865442498),(533,58337681405931763935813792),(540,8855500134100294574284),(543,2039994),(544,841892318023973499345259896857),(556,594281344819634416248291901576),(558,7969853728537095381128),(567,106115154485396),(573,131956429430987),(574,76775645045663053291045066),(586,1657386792527847503),(587,4706088545755149215797724698714265),(588,1927017100693637863179502787624964),(590,188023938146383),(591,229263006146628),(592,1333164457022914577),(598,72846340826355751168843929),(605,12986944728738533318729),(608,106115154305177),(609,1076469725167837367),(616,1080987069898670284),(617,1058450378587398298),(618,1080987069898653896),(628,119861130461347),(636,4543806986609470246422481086881928),(645,7121285486198660472982),(647,13577312605488510935113),(649,102816485245076),(650,210470662604424519479910858758),(651,103366643802266),(652,12987079838376689066064),(655,1540278906014588953),(656,846776247090618516),(662,1035932928931324066),(666,1032560773895185343137299169284),(677,1531273906789916740),(685,1612358492499927119),(689,14832804012),(691,544986138151395353),(706,1540300897388191817),(709,41210611658986027591526183109144150168),(710,846777347407716521),(711,102766516906484831129141302),(730,1144046262788341919),(731,544982288719847449),(756,2605496848000097316891867142147859230226138848314827784196),(768,103371791662201263306391574),(771,11363577185613537116185),(783,12986944727088997507152),(785,8892402629444485013660),(794,195720318197837),(796,7600842271573036965941),(800,1080992568865448047),(809,1603450795893104685),(810,959372836119945369),(824,195720653479981),(825,66527701696548),(826,1116998264529788969),(832,7971868490305941735667032796561412),(841,1071983718196240547),(877,129757137559733),(878,8121057316),(879,14499438098204019703812),(881,14794631044877875544068),(884,66526628192329),(886,50583239729188),(887,66526158331940),(889,3252549),(891,3252489),(893,579387977797812130688010534940),(895,14610163604140780027908),(896,23575750731575332442406918),(897,14942204997467551956996),(898,860289794953273506),(899,14351918195407746891782),(901,14610172612439680614406),(904,869297544769216676),(905,1819523525804507194),(907,3252501),(908,90551810737488264529198161018793809208190305908604932),(911,60755311598650549368701076),(912,231453372358676),(913,1751969531393949754),(916,544992186069606473),(918,128657222787158),(919,3416411),(922,74961223073362758620119098),(924,3186983),(926,3252519),(927,12986944728738130272281),(928,3481897),(936,106389641527147773230243913),(938,12618009845614806229017),(941,1062978718233223341),(942,14499618266382263214146),(943,130857655681180),(950,11476992165),(951,11990734953972924284934),(952,1531353628295209033),(953,188181697009966716149051817988),(956,3187015),(962,3449161),(963,3481929),(964,1148524020133961894),(972,3449173),(978,3449175),(982,810731503931039785),(983,237712598388855283939478208516),(987,3514721),(990,1058450378654703779),(992,66526628192324),(995,544987237797265430),(997,106115422937242),(998,1062978720179642575),(1004,277331515939561721611654660100),(1007,127558851878951),(1008,1540282755446136857),(1012,116560313409685),(1017,123156108107928),(1032,195720317870121),(1034,1148547113099509926),(1037,9371765743541136859193),(1038,544968543952085028),(1039,102266259726501),(1043,130307900022971),(1045,15906726044),(1047,14832853164),(1049,13691789501),(1052,1071985916682657955),(1062,8228211731660604350630),(1064,1540282755446251587),(1067,968374537346662553),(1068,106390158108042179646234701),(1070,819747501359702073),(1071,959372835851509917),(1072,1148520721666203814),(1075,8560293671679284551816),(1077,1144037465285902431),(1078,981902375034560607),(1079,2089303614319446410256819423412228),(1080,14631256191),(1082,819754099503210553),(1084,1693453527530406009),(1085,864790095776915513),(1087,1531277205727518740),(1091,186923486978125),(1095,188180185373013794954013704196),(1105,102266125508775),(1107,569483248557709473859642834972),(1111,66527701671977),(1113,1540282755446349903),(1115,2089303612203088261587729672962052),(1119,12988048112296238112800),(1121,3481969),(1127,93700274307669568128483383),(1151,55617229322867031479206024),(1247,864790092622274615),(1251,17047437371),(1253,14462598659850004201478),(1256,17114595424),(1258,869299194237984922),(1259,544997684500004920),(1262,2941049),(1263,2809977),(1264,15033917536),(1265,70125556787483129102762137),(1266,1603411770881630247),(1267,3383607),(1268,544969643530838054),(1269,544986138151419924),(1272,1062978719374139562),(1273,14351864145614343290884),(1275,13577312605487772590128),(1276,14499483139698522718212),(1277,7822239241349198676025),(1278,35893517129199707563795977033854673032),(1282,1531274456545533971),(1284,15033172059),(1285,186923151433801),(1286,11437373172956122243097),(1287,7379517383580169338937),(1288,869298094726176922),(1289,129205368479917),(1290,186926976696405),(1291,3481959),(1292,8264952076524132671509),(1297,1071985917487964323),(1302,3252551),(1303,1040449724912836774),(1304,1612476689999913039),(1305,19932323896),(1308,3088727),(1311,66527836299334),(1312,3383679),(1313,3416405),(1318,534854781291855223646099546248),(1319,1860056470931497033),(1322,837768498012176421),(1323,22817710085),(1325,104466155479194),(1327,3448953),(1328,3514649),(1329,1040432131384615062),(1330,4464364285010708168712),(1331,3416421),(1332,3416373),(1335,1612349146650828835),(1339,1148521271623344282),(1340,1071984270166646953),(1341,869297544769233046),(1342,1612358493171146790),(1345,2916357),(1346,5),(1347,14093884491595690663998),(1350,12101573072442572177416),(1353,1736709),(1354,12987016787982039982112),(1355,58337681405931764070031520),(1356,100063678734341),(1357,1612349146651091017),(1358,193137688850243785514731831302),(1359,3383639),(1361,1396207697866981431),(1362,12986944727639021772832),(1364,3473529),(1366,2793593),(1367,66526158290964),(1372,106115221594260),(1374,8855473082259450224692),(1375,1531277205727518793),(1377,118780540864369113610452996),(1378,207264116547604),(1379,1540287703718486089),(1381,195720318197833),(1382,1531274456545533977),(1383,206716306628633),(1385,99141657449598617896943640),(1387,14315015698961427202052),(1389,1333096279584350225),(1391,196823789453415),(1392,202317723713553),(1393,3449191),(1395,119860995547220),(1397,12987016787982040137801),(1398,11363577186163292930073),(1399,2891897),(1401,4464621025928227291209),(1403,139650057068596),(1405,1396220891603853350),(1406,1612350796187099206),(1407,74962256302719313584382120),(1408,1540314091997552710),(1409,1040432681274646678),(1410,1697910392007295008),(1411,1148548761762881719),(1412,1540287703248609302),(1414,139653681676340),(1417,12544200348019672162327),(1418,1657386792662081613),(1420,1040435979876753577),(1424,1540300898059345942),(1427,12101424440460393652249),(1428,1657454962584436784),(1430,1049443179064270998),(1431,1080990367292055663),(1432,3791258727433200855252494780795425303132422148),(1434,1333096278779002897),(1435,66526762426390),(1436,59485184131470611577680754246361939972),(1437,139650056806452),(1441,66528037658660),(1442,130857387212871),(1444,1540282755445858323),(1445,873798943896707223),(1448,117661368910023),(1449,12101964876264102830088),(1450,12214730806),(1451,911215751445790204091615789096),(1453,12987016787982039982109),(1454,1531274456545533981),(1455,1531277205324603421),(1457,554662426678488026637833257096),(1459,2292152470062705267505270049783812),(1460,1144037465017458783),(1461,139653010858079),(1462,7969822186296669437973),(1464,13577312605487772573765),(1466,1085496718383702182),(1467,80094914636700980019855364),(1468,70124486750212318741995656),(1470,1396146674501804054),(1471,869297544567750809),(1473,15033426016),(1474,1148521271623344298),(1476,129207381754012),(1477,24764162104),(1478,4464621033075992297528),(1480,94569275646117),(1481,12544222869319833788441),(1485,959370087072440473),(1486,195720317935661),(1487,7600927854263769931926),(1489,1724175665335251888982071854546948),(1491,1053934678895403045),(1493,139654621511800),(1498,869297544769233062),(1499,1085497268340744399),(1501,1744982),(1502,12986944727638283100185),(1503,841892318023973499345259896852),(1504,13691756731),(1505,99517413482644),(1507,1531274456545370141),(1509,186931808477204),(1510,544982288182976537),(1511,130300248522788),(1512,1080995314088116392),(1513,106115020128404),(1515,106115624296618),(1517,544996034964021289),(1524,13577312605487772540976),(1525,63477574150375393354602977384137687095),(1527,7932969249239876427929),(1528,968380035307593881),(1529,1080969476504428716),(1533,869297544701878422),(1538,1076489519061254295),(1541,117659959255191),(1543,1040437629076971670),(1547,1148540514955804839),(1550,1148547113099706558),(1554,103371053621283938575827002),(1555,8265105225301822791752),(1558,1974289),(1562,76775940211583180506628283),(1564,71333744647247422305935524),(1567,8486511197879192567903),(1571,869298094457921700),(1572,918840439138066596),(1578,1116998272919437369),(1580,131957099847792),(1584,128655343738938),(1585,15704998015),(1586,117660227461206),(1589,8855473085557985108026),(1590,139654621249656),(1592,13873095594086592053374),(1595,129757137698997),(1597,9371954898027645567102),(1604,111225344864155834132439088),(1608,17047224506),(1609,846777347407683748),(1610,846777897163530409),(1613,131953878622320),(1616,8265105217605241397306),(1617,128655075303478),(1620,103372529342778942411227223),(1623,13909205359683929710617),(1625,123157785600096),(1628,81921737138244),(1633,959372836052836505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2158082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfc1b4882b042d 0x2234010810d11da 0x150c35581bf119a 0x1fc4521837f09e2) (w 0x24e2086c36b130a 0x324c2d588ed0622 0x241c131802f0072 0x233442984f1021a)) (q (w 0x230c3f88a431352 0x1a143fc8a610fee 0xdac4c2837f037e 0x233442986ff0dee) (w 0x2b2c10e89210b7a 0x299c2dd898507be 0xb2a086c6850fe2 0x4340e689070632))) (q (q (w 0x1fc453385bd037e 0xdac4dd89bd0d0a 0x241a086c92112c6 0x1020d6c1cd035a) (w 0x12fc131802101b6 0x23b437f86f307ce 0xb4c05980d1035a 0x13ac4668853111a)) (q (w 0x6fc1b58c471272 0xf9c10d81028083 0x1bfc06d86f305c2 0x241c47681cd0042) (w 0x10417883190636 0x230c4668853111a 0x1a143f789e70fee 0xdac623893909d6)))) (q (q (q (w 0x147c4c94041837e 0xf1c32a88ed09ae 0x43462389390082 0x258c4d4892106d6) (w 0x6fc2dd87ef153e 0x1a143f88a670b7a 0x264a020c9bb137a 0x6c5dd410389ae)) (q (w 0xf9c1e384d9133e 0x1a143f78a9f09d6 0x214c46686ff0de6 0x17a4203410d897e) (w 0x39e281850501ce 0x4c41bc80e502f9 0x172c383872303f2 0x1ce450b80df15fa))) (q (q (w 0x23b4180811281cb 0x179c20984470092 0x264c20280e51362 0x15142d385ab01ce) (w 0xf7c03d851509e2 0x25d4017810d130a 0x12fc25c87790dee 0x2b5c37f89f9096a)) (q (w 0x7240e8890704c6 0x214c4468041039e 0x290c3fd89a9119a 0x1fbc54f87f71186) (w 0xf5c2de87f914c2 0x1a143f88a670b76 0xb82017c9bd1376 0x14624893901b6))))) (q (q (q (q (w 0x70c181821b1242 0x1e43a682ab115e 0x5cc14387010e16 0xcf42d98373092a) (w 0x11d41ee8471162a 0x2234017805b08da 0x258c4d488cd10a6 0x1fbc4f387f71186)) (q (w 0x6fc2dd87f90f6e 0x1a143f88a670b7a 0xb4a002c9bb137a 0xdac017c31b04be) (w 0x1d3415588af1242 0x65c24a88ed00f2 0x22342d985ad0336 0x1fe43db8a43119a))) (q (q (w 0x1fc453385bd037e 0x19dc1b9828700ae 0x10634287f71186 0x15242a8807d133d) (w 0x26f44dd804100af 0x1ee26c899e8083 0xf9c0cb80df0edd 0x6c42885af06e2)) (q (w 0x2334446899310d6 0x1fbc54f87f71352 0x16434287f90f6e 0x261403d84d70a62) (w 0x290c466888d0672 0x1664de86850fe2 0x12c2228aff0899 0x261203ec2cb0632)))) (q (q (q (w 0xdac01788ed0286 0x1a144b187f11486 0x144403e40db937a 0x66c2d780db16d2) (w 0x24841b5802f11da 0x12e44ba805700b2 0x1402084b5097e 0x16f42dd81bf07ae)) (q (w 0x290c53389631352 0x1a143fc87b70fe2 0xcea002c9bd1376 0x12c27c402f8a46) (w 0xbc654846f02a6 0xfd406c8195096a 0x6c0d385af0b5a 0x2a7c4d4899310d6))) (q (q (w 0x150c3fc87b70fde 0xd6426b899f0aca 0xdac35589bd0d0a 0xbe002861312c6) (w 0x2dc5d181b1014d 0x21ac27784f1017e 0x2334429888d0a62 0x4f44cf4041930a)) (q (w 0x150c30e8a430082 0x26dc309836b0d56 0x97c16640418c2a 0x290c02088ed0636) (w 0x184c1b586ab0a86 0x60c5e3888e8083 0x23b401c890705f2 0x12e4c288cd10a6)))))) (q (q (q (q (q (w 0xbec0cc8b1316f9 0x1042d7804b0e7e 0x26a4429888d1272 0x1fbc4f387f11486) (w 0x26f434287f90f6e 0x1aac2a1861b0c3a 0x1064c2861306d6 0x290c0208a1508dd)) (q (w 0x150c4de86850fe2 0x2614309836b0d56 0x26ec0028963005e 0x206c4e38018805f) (w 0x23b44c985b901f6 0x6445c981a709de 0x299c4668853133e 0x2a7c3f88a691486))) (q (q (w 0x36449086850fde 0xccc0164041930a 0x24e440d881d02c6 0x248453488cd10a6) (w 0x15e5af8ba28097 0x223450282110362 0x1664c288cd10a6 0x18ec2e482830cf5)) (q (w 0x169c2bc8b31080e 0x264c28285750766 0x2b0c476877b01f6 0x164276822d0aa2) (w 0x22342dc83df0096 0x1fc452188cd10a6 0x279c3fb8a171186 0x186c34287ef153e)))) (q (q (q (w 0x1044c280d91242 0x8fa025c9bb0c3a 0x7fc1d9840106ce 0x36407d8b4b1326) (w 0xc8c4fb40598092 0x7ec1bc837b0ee6 0x24e4170816316fa 0xaec4f9871300b2)) (q (w 0x1cec1928aaf0176 0x139447682090e06 0x26c11685511586 0x6fc0e781c9120e) (w 0x104298804b0b7e 0x2334429888d130a 0x1fdc46187f114ce 0x187434287ef13ce))) (q (q (w 0x25d44dd86150c36 0x2eea020c0d91242 0x26a426c899f034e 0x26f434287ef153e) (w 0x258c4d480d90082 0x25d40178005137a 0x79c06e80328083 0x7c412381b48097)) (q (w 0x23417285b906a6 0x1a143f88a430f82 0xcd40cf81bc80b3 0x15143e687130016) (w 0x1344d880590322 0x2cc45f87070502 0x1c0c0f9888f0ec6 0x264c0c48b5f0412))))) (q (q (q (q (w 0x26a44668853111a 0x285c3f88a691486 0x1edc3f78a9f0fee 0x187430986850ff2) (w 0x261430a89b70c36 0x248449c881b0212 0x1245b681f280b3 0x248419a807d864a)) (q (w 0x73c03e8906811b 0x16428e808d005a 0x290c46688531036 0x186c34287f114d2) (w 0x29a02cc9851242 0xc3c5f78c7b0512 0x236108819080fb 0x15e43e680331361))) (q (q (w 0x1f042d783df10d6 0x285c4668853140a 0x1fc45218b5f0fee 0x264c3fc87b7117e) (w 0x1a143f78a9f1352 0xc3c0a282e8817f 0x2f41ba80be81b7 0x1fbc54f88cd10a6)) (q (w 0x264c5af87f90f6e 0x1a143f88a431352 0x183c0dd82ea817f 0x2fc0c8808d08ca) (w 0x1084020807d01b6 0x187430989bd1352 0x1430a89b70c36 0x42449089851376)))) (q (q (q (w 0x26a03ec963061e 0x10b40e7804316ee 0x25d410e84bf0dde 0x2334429810900fa) (w 0x1fdc3c387f11352 0x1430e89bd0d0a 0x1f649089851376 0x23b411683010881)) (q (w 0x214c446892100fa 0x1fc45348a43119a 0x144de89bb0d0a 0x150c27a407d930a) (w 0x11bc355821d0166 0x258c03e836b005e 0x26f434287f11486 0xbe4c280050c26))) (q (q (w 0x26ec210804100b1 0xbc0028963137a 0xbc5468974805f 0x73c56186f50086) (w 0x23b400285bf0c3a 0x233442980c109da 0x1fdc3c387f114ce 0x26a44de89bb0d0a)) (q (w 0x2aba020c921130a 0x23b202cc985043a 0x2234002802f045a 0x10402c88cd10a6) (w 0x26f44dd89851242 0x1063098004805f 0x150c017836b0d56 0x15bc2d6402f92c6))))))) (q (q (q (q (q (q (w 0x4fc50840598972 0x23606b834880fb 0x290c50280570f81 0xd3a02bc6850fe2) (w 0xc7204dc8570a5a 0x9f40a340bf995e 0xd5c03e800a81b7 0xa7406d846108ca)) (q (w 0x2c231860880fb 0x173c106820f018e 0x177460282ea81b7 0x37e1b588a481bb) (w 0x22a42ef83731189 0x4cc04a80971596 0x44c44880d1115a 0x1fe45338a4314c2))) (q (q (w 0x1284049868b0fe2 0x2cc59a80910432 0x39e06f82d081cb 0x128459a81bf01ca) (w 0x1a1c3fb87410432 0x3ee36788a481cb 0x396072810d9192 0x36c06e85cd0ebd)) (q (w 0xb2c41584c10eda 0x22641b5846f06d2 0xbfc4528891113a 0xbc410c830305f2) (w 0x1b5445240db81ca 0x36e06d810c81cb 0xbfc098ca3315b5 0x1f7c11141339192)))) (q (q (q (w 0x1fdc461874115c2 0x36c04a80910d0e 0x183a06dcc2d118a 0x4f43b6856908fe) (w 0x20ac5c480d10596 0x226414f846f06d6 0xbe417f8891113a 0x1b5406d82f10606)) (q (w 0x34608688a50432 0x36e17880df0595 0x37c165831b1149 0x1fe453081131122) (w 0x2cc04880930d0a 0x2322073c0db01ce 0x39e06880e70522 0x226409980d10521))) (q (q (w 0x1a5c46640e781ce 0x1a142a28ac48227 0x16f453381228267 0x6fc61688c50c2a) (w 0x1bec04a809701ce 0x1d4028807301a2 0x346029807700aa 0x39e46686c51149)) (q (w 0x48e07d81311191 0x2242098c36b188d 0xb4418480b314ca 0x2cd40df80930596) (w 0x232411181ef113a 0x229c04a809101f6 0x1dc028805501a2 0x37c039807500a6))))) (q (q (q (q (w 0x232451981231132 0x2e2c57040df81f6 0x6dc06d41238c6e 0x34410c88570136) (w 0x227417f889905e2 0x37c181889105f2 0x19ea04dc0fb1192 0x229c04a80970c6e)) (q (w 0x1dc028805501a2 0x39c039807500a6 0x34436b88c481a3 0x229434287f71186) (w 0x16c2068c0fb1192 0x22e42bb80db95de 0x39c049809701a2 0x26c45880fb1192))) (q (q (w 0xfd42f38b528137 0x22f410385dd14f2 0x225404880970c6e 0x1f92068c62d0136) (w 0x25c33d80df94be 0x25c06d4095812a 0x34457040db8126 0x34655488c30f0e)) (q (w 0x1aac2a18b050d09 0x25431b88bd007a 0x227417b889906d6 0x231436288cd01a2) (w 0x225404980970da6 0x229407288b90136 0xf8c150868a8127 0x2460498091012e)))) (q (q (q (w 0x93204bc1d7014d 0x2e6a07dc56d0aee 0x1b4c462413d86d6 0x1b4c06888c4828f) (w 0x36a068c6c5119a 0x34445240db81f6 0x2334049812281a3 0x229436986c5118a)) (q (w 0x1bec363811281f7 0x3ec45e85e716ea 0x144039809b112a 0x14c03b805500ea) (w 0x22f42f385d680a3 0x14e04d889501f6 0x2314029862d0129 0x28bc458405180a2))) (q (q (w 0x22f402888b901b6 0x14604d889501f6 0x22a404884d71159 0x14606d88b100a2) (w 0x14602880e51171 0x1440f18a7d01cd 0x22e406d88b080a7 0x14435e86c3182e)) (q (w 0x34444e809315f6 0x26c44a820503c6 0x2a8c028405580a2 0x1ac404980d1113a) (w 0x14c45e8055119a 0x1fdc50b80950c5a 0x24c34387ef13ce 0x14608688a5028e)))))) (q (q (q (q (q (w 0x19a029c06f1145 0x117c03840558496 0x9641288081026a 0x1ce14b891680cf) (w 0x236a03ac1351711 0xc7c47488df05be 0x1de50c890d0ace 0x15b401a8b491671)) (q (w 0x159c46f409180a2 0xc7c48a40939226 0x2cb42c780930122 0x286403b858b0886) (w 0x2a7c3fb8a170a56 0x13bc01184f10fde 0x1de34287f11486 0x2d2407681ed08a5))) (q (q (w 0x2442b681a70a66 0x27844ab8955006a 0x1cbc2fd80770212 0x1fbc54f87f7142e) (w 0x290c277802309e2 0x772011c6850fe2 0x259a03bc0b30a42 0xf8c01b89690696)) (q (w 0xde295832d046a 0x9e1778307004d 0xcb401b82350455 0xb3403b852b004e) (w 0x13c405980230a26 0x9441a2812d09de 0x2a7c3f88a430686 0x1ef405386850fde)))) (q (q (q (w 0x1d743bd402392a6 0x15b400d84070a66 0x265c4c5875100b2 0x1edc01189a1135a) (w 0x1fbc3fc872f153e 0x29c1e986850fe2 0x150c2b184850912 0x1b0c362827900ea)) (q (w 0x1824316864d0d7e 0x1c0b685fb1056 0x61c096818b183a 0x1ef404083c500ce) (w 0xd1409a807108da 0x8e1d0834304a2 0x8cc1d482a30075 0xde3678868804f))) (q (q (w 0x21da01dc3130511 0x104c17e40678d32 0x1b1443440758bce 0x223426f806680ef) (w 0xdc444803100ee 0xd7c3b685128063 0x19e18d813c806f 0x1de47b887f11f5)) (q (w 0x1de03b86d511f9 0x27c41524081955a 0x1db407c8081000e 0xdac033831b0596) (w 0x2ae406380b30072 0xe403b40818636 0x240c5a1890080ef 0x1dc41786d31712))))) (q (q (q (q (w 0x76434287f11486 0xb2c1b480b3037e 0xc6c1b580811572 0x2ae203bc03900ce) (w 0x290c27880818166 0x151418d86850fe2 0xbe449486d5125e 0x31a048c65500ee)) (q (w 0x20ac4f8882f03b2 0x1db45a189331712 0x2ae416580cd037e 0x24b436989350636) (w 0xbe401c836b0122 0x1a844a7407780ee 0x26a40c8825e8123 0x2564f58ae68127))) (q (q (w 0x25204dcb8902b5 0x24c04d80958a86 0xdac55c80b3019a 0xc6c34387f11486) (w 0x24e36a807700ce 0xc6c017825f1571 0x1a1c3f88a430da6 0x1b5434b802f8d06)) (q (w 0x2f3c355409b80ee 0x6fc05989eb0a86 0x1a6c4a48b7f1572 0xbc18d809b12fe) (w 0x26e03b86d506d6 0x3461b583691711 0x9440ec89f10119 0x2f44a5408d96fe)))) (q (q (q (w 0x15dc4f585af029a 0x2e0c4148941127e 0x20bc130808d0d36 0x26c06885430d4a) (w 0x1fbc3fc8a9f0f6e 0x4241b586d30d0e 0x1dc36a8093005e 0x2360a6819c805f)) (q (w 0x1b1404984d9005d 0x12c42ee85f2805f 0x111408b82b50127 0x22c207811f0886) (w 0xb6c1e1409b8a3a 0x1db42ee860f17a2 0xe418d84131722 0x11f40ad40db86d6))) (q (q (w 0x122423f809b01b6 0x3342b4806f090a 0x1a0c3558ab90596 0x135c362836b0636) (w 0x19ca04dc039005e 0xdac03b82cb037e 0x26e04d831b0c26 0x6e41af821f0d0d)) (q (w 0x104c20583b7018e 0x1dc2d0850d07ea 0xe401786c50a3a 0x4541b582cb033e) (w 0x1de04d831b1572 0xad408f809310cd 0x45403b808b081e 0x1a0c55c82cb0236)))))))) (q (q (q (q (q (q (q (w 0xbc28e80390636 0x137c369809b06d6 0x32a017c6d5005e 0x28c4aa40778bce) (w 0x144437409392b2 0xc402883848137 0x31e02889f88147 0x1b8a065c0510dfd)) (q (w 0x14403c40cd80a2 0xc438340798062 0x14438540db80a2 0x1444e540e58062) (w 0xc436f40e78062 0x3ee0188b6681db 0x1c62086c0310e01 0x2b0a089c03100a2))) (q (q (w 0x14424c411580a2 0x46e02888b6822f 0x48e02880310781 0x4d601880510a29) (w 0x8601880510041 0x29209ec0510f5d 0x1f62052c03100a2 0x1443b9414780a2)) (q (w 0xce028803282c7 0x7020b9c0510d01 0x14404e417d80a2 0x14429a409d8062) (w 0x14401883288307 0xb6028802c8317 0x64601880510345 0x17e028803100bd)))) (q (q (q (w 0x7f200cc0510031 0x6620cbc03100a2 0x1440d441998062 0x144104419d8062) (w 0xc4028822c8347 0xc40288a9c8353 0x14401882e4835b 0x6f6028888e836b)) (q (w 0x15a025c0510095 0x892018c03100a2 0xbcc49b40518d32 0x26d202bc875120a) (w 0xbdc49940838106 0x2a5a0e0c9b51236 0x70e045830d028a 0x250a041c2910105))) (q (q (w 0x5aa0e6c91506be 0xe8c050416b819e 0x76607c82d08143 0x30e2034c06902bd) (w 0x1cf40fc41e79066 0x1b3c4ab41ed81ca 0x7c60b781bc83df 0x76c07a81850251)) (q (w 0x9dc120418590ce 0x61c09441db847e 0xc9403f417f82fe 0x19617f806480ff) (w 0x7ce4db89d71375 0xf61b5803d0d55 0x85203fc0cf00fd 0x30d415e40cf8d8a))))) (q (q (q (q (w 0x230c2ac850f0c26 0x1a1434c87f7130e 0x1b54369812f1322 0x4be31b86c50d9e) (w 0x4bc19089dd134d 0x4be31b86d50d9e 0x6b614581770359 0x29f40f486b50136)) (q (w 0x285c5208a9f1462 0x2cdc3fb87ef0d36 0x309c4b388310d0a 0x1b3c31b812f12e6) (w 0x2c540f8409b8daa 0x1fdc4618b3704ce 0x5bc282412f8d0a 0x293c097863f021a))) (q (q (w 0x5643f78151153e 0x262c25f868515e6 0x26844d7896d187e 0x1b3c36a809b1086) (w 0x269204dc4d70212 0x1ea097c98f0536 0x1a143f78a9f004a 0x26a44ba89b11326)) (q (w 0x135c097809b137a 0x1b1436a86cf0da6 0xee45bc8c7a80f7 0xd6403e836d077a) (w 0x1b4c07880050c26 0x1f636786c50daa 0x141ec861b0065 0x214c0f381bf016a)))) (q (q (q (w 0x1fc45348a671376 0x26c456787f7142e 0x29204dc261137a 0x141f0818b018e) (w 0x66c04d8907164e 0x16cc13082510ae6 0x158c2b28af300b2 0x12fc4298c350a86)) (q (w 0x1b4c4dd86d51352 0x285c3c388c30602 0x2b3c3fc87b70fee 0x1b144de89b112ea) (w 0x267c06780410d9e 0x1b4c49088ed00fa 0x11c36286d50d9e 0x2af4287404180f6))) (q (q (w 0x2de2023c917121e 0x1f61b683bd0772 0x25a447084bf1779 0x30d41ac8543132a) (w 0xaf4020409b86b6 0xd643098046814b 0x11e48e8699122a 0x30d4309869902cd)) (q (w 0x230c26c86c50d9e 0x10405286850fee 0x62a05ac6d30daa 0x26c31b8301018a) (w 0x25a44cb88e11076 0x230c0238a170d32 0x150c0ef86a50fee 0x1a143fc87b7016a)))))) (q (q (q (q (q (w 0x104052835b09b2 0x1b3c36a86c500f6 0x10436a8b830da6 0x1b1436784d91756) (w 0x54c1d880368083 0x20ac313885f01a6 0xec40088ab8806f 0x158c1288a130152)) (q (w 0x1b4c26c8037186a 0x4636286d50d9e 0x85201bc31b0629 0x441b586c506b2) (w 0x136c1f640478082 0x189c06880d30272 0x10402386a51056 0x182a020c6cf0daa))) (q (q (w 0xffc31685cb13ca 0xe7441c40479536 0x26e0db821280f7 0x29a052c3e50a95) (w 0x2d632b8c1d03d6 0x492062c0ff02e9 0x1bdc06540cf832a 0x3fe0e786068197)) (q (w 0x4a2022c0150089 0x29a092c1a101ee 0x1e43a6403b8076 0x16b414385730556) (w 0x186c25e854706e6 0x16e02d832b162a 0x7e27982c7003d 0x4be0f786851339)))) (q (q (q (w 0x127424a88b31719 0x1fbc54f87f71186 0x46e074811a8273 0xbec4ab803911c1) (w 0x2e7a01cc1ef133a 0x5141e1815d0302 0xe2402e4145860a 0x54e5ed88fa80bb)) (q (w 0xc2452d80d50a25 0x10c07686f482bb 0x5dc0bd850481db 0x5ee36a895682cf) (w 0x1b620c0c6c512ad 0x20e412c864b17ae 0x267c0f7817b045e 0xdac0eb80368317))) (q (q (w 0x255c47088fb122a 0x267417d82f905ee 0x2dac0ab403783de 0x24b410682eb1776) (w 0x26740bd82f1006e 0x18b4349415783de 0x2dac28186b507ea 0xfd4467419b9776)) (q (w 0x2eec5b585030d6a 0x279c54f819b125a 0x55c34487ef1482 0x7bc4ce817b133e) (w 0x55e0c0818b06ee 0x134c2da8365056d 0x19bc43888390f7a 0x1b4c4ab418b933e))))) (q (q (q (q (w 0x6040ab818b1336 0x1b6413a82368317 0x2faa0cdc3870736 0x24b401b8bbb16d6) (w 0x29044f38a9f0336 0x5ec0f7812f0fde 0x62c1bb8157132e 0x60410a8259133e)) (q (w 0x29c12c8272806f 0x2ed43c4823082af 0x1b144cf4181860a 0x2520cdc6970317) (w 0x184c4b486db0072 0x25e40df86dd0dde 0x267443880110e22 0x1b144cf892d03de))) (q (q (w 0x2cc18c819b1332 0x265c31b81530416 0x1b4c4cd81ef133a 0x25649686c5133e) (w 0x1f84579808d0b5d 0x261c43589eb04ae 0x1fc4521817b132a 0x1fe43db87ef153e)) (q (w 0x25e40f7899d0d1a 0x73402e8942811b 0x2e443b6869b04da 0x13c40598bd31786) (w 0xae44bc808d014e 0x1fc452185c3133e 0x25447d82f90d1a 0x1b4c4cd86c5125a)))) (q (q (q (w 0x7bc4ce819b1332 0x54c008823082a7 0x66c4cc86c50a86 0x261c1138b2082a7) (w 0x9b20d0c17b132a 0x174054811f823e 0xdac3de82590712 0x3440d080a7042a)) (q (w 0x1a343f78a9f02a6 0x7bc4ce88fb05f2 0x25449686c5133e 0x1c42054c19b1332) (w 0x2a410a8319012e 0xe404640978d8a 0x2bcc4a189690022 0x150c04b886b0d36))) (q (q (w 0x2542e180a9007a 0x26540f7899d125a 0x2664369899b02f6 0x46362899f0336) (w 0x141406c8a7b0429 0x21ac09787ef153e 0xc14362817b130e 0x6dc05340398022)) (q (w 0x4409880390302 0xb3418c81dc8023 0x57a01cc35505a2 0x13404e4037806e) (w 0xf634287f7142e 0x56a046c8710315 0xde01b80958d8a 0x17240c1828b01cd))))))) (q (q (q (q (q (q (w 0x245441d81670146 0x1fc404683310022 0x2a7c01a87f7142e 0x5ec4ca86850fde) (w 0x267401b8979130e 0x21ac015409783de 0x290404b86c5133e 0x26744cd86850fde)) (q (w 0x25e369817b03de 0xd6c04ec7bd014d 0x25604a8097011a 0xae1bb86d30055) (w 0x15f45af86530225 0xb740fa81f70056 0x290c5348a4113ce 0x1a243f887ef14ce))) (q (q (w 0x267c496849105ee 0xddc1c6838700ba 0x23401b8979012a 0x24540bd89951076) (w 0xae0f7899d0022 0x17413681e313d1 0x245417b809d06ee 0x265c0f7899d0022)) (q (w 0x27201bc35b0056 0xd6c01b892d070e 0x8bc0bd899510da 0x1b140ad86c5133e) (w 0x265c1478870811b 0x2744cc40958056 0x250c1c3835b0d2e 0x1b144cf8095066a)))) (q (q (q (w 0x56a04bc17b0022 0x24b434d8943006e 0xde362899f012e 0x25e07d81bd0b61) (w 0x2760a7814d057d 0x27407d81a31739 0x14642d784b901b6 0x95c3f88a6914ce)) (q (w 0x279c15487f90f6e 0xbdc34487ef1482 0x18f43f0810c813b 0x2e7407d85b1171a) (w 0x1aac5c486130296 0x1a5c4cc809d0a86 0x250c1ad883b1336 0x2a7c3f88a670d36))) (q (q (w 0x261c0bd899504ae 0xaa43fc87b7006e 0x234362899f13ce 0xbdc34487ef1482) (w 0x4448a81ef133a 0x6201bc92d0da6 0xa3c47d808d839e 0x267c41d88710662)) (q (w 0x29a453380370d8a 0xac4cb86890fe2 0x7bc4ce8011122a 0xbfc04a88fa8057) (w 0x1b144cf80370056 0x7bc4ce8011122a 0xae5af80bc8023 0xa5453b80ad05d1))))) (q (q (q (q (w 0x255a01bc309073a 0x12fc56940118022 0x73c08a81470dea 0x1bbc505826b0b6e) (w 0x2d7c4438acb07c6 0x27611289bc812b 0x42051c2e31299 0x3c35f84d900a2)) (q (w 0x254c2a28958801f 0x25543aa88d880a3 0x2b60dc81e08153 0x9ba007c00f087d) (w 0x1c00840fb838e 0x3600689708227 0x17ca08ac5ed092d 0x3c2fc412f801e))) (q (q (w 0x53e00789ae828f 0x247a0a9c00f11d5 0x3c4c1415b801e 0x606007899082f7) (w 0x26e20c1c00f12e5 0x3c49b418b801e 0x68600789b48337 0x25820dbc00f0db1)) (q (w 0x3c42741b9801e 0x73600789a6838f 0xcba0ebc00f1209 0x3c29441df801e) (w 0x7a6007867483c3 0x31b20f5c00f1869 0x3c39a41ef801e 0x7d60078c7083e3)))) (q (q (q (w 0x12078c00f01e1 0x3c02b4005801e 0x7e60078c5480af 0x28a007c00f0381) (w 0x31ac35a41c18d36 0x1a5c0d041fb8d36 0x76c5f98b1883fb 0xba20edc2070682)) (q (w 0x18845db800b0736 0xfd45808b62840b 0x17b408a844b0112 0x5fc0c941158092) (w 0x2c0ca80f708ba 0x45425a84c90b62 0x1fbc3fc8a9f0f6e 0x25540c280930d0a))) (q (q (w 0x12436889590076 0x257208ac5ed095a 0x1a6c49d8697040a 0xbc44b186990022) (w 0xc0446c80f7010e 0x90a0bfc6c103f2 0x179c58181db055e 0x24c2828954830b)) (q (w 0x76e06c819393be 0x7e443d82eb0076 0x243418088d905e2 0x5fe0bf890c840b) (w 0x2841cd81fb12c5 0x17220fdc1f906ee 0x24ea104c5c3165e 0x7ec174420b81de)))))) (q (q (q (q (q (w 0x5fc34287ef1482 0xec04985c305e2 0xe04486830111b2 0x81443d81f90406) (w 0x7ee108801082ff 0x111c1eb84ef00a2 0x290c54f850307ea 0x24c34287f10fde)) (q (w 0x2245b1852312a6 0xec4aa804905e2 0x7fc264830111b2 0x243443d81f9040a) (w 0x1440e5420382fe 0x8244b180070022 0x80c34287f7142e 0x2245b1852312a6))) (q (q (w 0x1244ac82f102fe 0xc0446c803b12aa 0x78c486887b03f2 0x236401d81db040a) (w 0x21ec0fc890d0602 0x254c028802a82ff 0x6aa015c959105a 0x141406c802b0a46)) (q (w 0x290c54f87b70ce2 0x1fc43f787f914ce 0x17b4008895f0d0a 0x2554049817f01e2) (w 0x7e4178803b0092 0x243418088d910f6 0x1504008402b8b86 0x236401d887a81e3)))) (q (q (q (w 0x24c0bfc1f90602 0x1ca44a841ab921a 0x2432015c1ab0056 0xae015895502fe) (w 0x3dc6028b450a11 0x1a5c4ae8b0301b2 0x5fe01d8955040e 0x258c0d5c8610415)) (q (w 0x2a7c01d809302fe 0x256c10386850fde 0x243418088d90056 0xae43d81f905e2) (w 0x5fe10380490309 0x2c620c2c2070355 0x2d2a013c331004e 0x130c5a884151446))) (q (q (w 0xd7458180dd0c72 0x81c013893b1632 0x236401d8421030a 0x6141a382f10602) (w 0xbc40fc887b121a 0x9c07b8b02804f 0x21ec486830111b2 0x5fa013c2f103f2)) (q (w 0x3760248525024a 0xbc406e802712a1 0x2364015887b03f2 0x42013c90d0602) (w 0x25741a380070d3a 0x3de5978a3e81bb 0x3dc092c6c312c5 0x3cc0eb40f792b6))))) (q (q (q (q (w 0x5fe40d809c81e7 0x60a0c2c9fb02f5 0x7940c041ab941e 0x72e54c81c68303) (w 0xdc203fc52300fd 0x1bc0f341d7878e 0x2d606280b483b7 0x46a003c007006d)) (q (w 0x179c08e403781d6 0x46e26c8010818b 0x4208ec4df0021 0x119c00841e588c2) (w 0x80e232801083cf 0x42102c5550021 0x156400842098aba 0x4fe09f8010841b))) (q (q (w 0x4209dc13b0021 0x157c008420f8a76 0x4606b80108423 0x13a206bc53108d1) (w 0x14c40a442158a62 0x4e29880128293 0x131c0278bc10699 0x149402484450996)) (q (w 0x2abc15d85be809f 0x17240f1804f07ae 0x24ec3618963165e 0x1fc4533895301de) (w 0xfd434287f7142e 0xbc443d802712b6 0xac486830111b2 0x1a6408d404f83f2)))) (q (q (q (w 0x1b0c10fc9630437 0x3dc027802b0447 0x492027c0270056 0x1fdc50b8a9b0c6e) (w 0x236401d89550d0a 0x256c027895112be 0x7e443d8301004e 0x2552027c90d0056)) (q (w 0xcdc4aa40f78076 0x4961fa803b026e 0xa340f6800102f9 0x2c242c281790b96) (w 0x2a7c3638963158e 0x1a143fb87ef142e 0x13c09281e9137e 0x256c486830111b2))) (q (q (w 0xac0fc887b004e 0x254429281148003 0x236402782f10002 0x21ec013890d0602) (w 0x236407b802b03f2 0x24340fc887b0602 0x13c42a18c768003 0x9e34287f11486)) (q (w 0x29c0ab818d0f79 0x3de362890c809f 0xa4a08ac61d1021 0x1c1463b815f00d6) (w 0x12a4087845b05da 0x1ae32b860b0282 0x2e406b80531099 0x2d41ea806b0142))))))))) (q (q (q (q (q (q (q (q (w 0x195c30581410226 0x1c40b48c7680a7 0x182440f824f08b6 0x2c1c0508273014e) (w 0x3ea035c1750d7a 0x35c03681af0026 0x57400b81bb0c1e 0xba4183809b0426)) (q (w 0x1ae401481050202 0x44c035865d04de 0x4e26b86c30d8a 0x21c045865f0471) (w 0x484114809a80d7 0x2cc06c82cf05d6 0x290c54f84f10a0a 0x21e18487f10fde))) (q (q (w 0x50a045c1fd0139 0xc1c3b6409b8aa2 0x296c06a82cd05a2 0x2b2050c36106be) (w 0x1c2053c3490a2e 0x35405340ad8412 0x2b610880ac814f 0x1b6a05cc2f502a5)) (q (w 0xbfc07940d7840a 0x15b402540fb8572 0x1ed430f81fa8097 0xa5c080c5050f4a) (w 0x402082c4ff01b2 0x36408282f70496 0x13fc08384ff0b4a 0x1edc30f80f08203)))) (q (q (q (w 0x1a1409387f90fd2 0x1241568b79087a 0x2c07a806f090a 0xbc427f84d1013e) (w 0x40402b83ef0056 0x61425a85a508f6 0x6540aa80f080df 0x15dc28c85b10a86)) (q (w 0xbc430f811302fe 0x12457780f5830a 0x11ec080805707de 0x128c0c284b50b4a) (w 0x33c0ac410580de 0x3c40bf87e90aee 0x1fe43db861f0226 0x6ac26a8685090a))) (q (q (w 0x1bc251810503c2 0xfbc17884ff0202 0x11ec25a818503a6 0x1e6443f406f8b4a) (w 0x2cc3f487b501e2 0x614178812101ea 0x302c11080f0819f 0xfbc27f80cf01b2)) (q (w 0x5405540cf830a 0x33c0c78121011e 0x27c03684850092 0x1bc044819f09a2) (w 0xac17884b508f6 0x5602b83ef0b4a 0x5bc0de82550219 0x230c54f8a4f0a0a))))) (q (q (q (q (w 0x5643fb87ef1526 0x15dc34284bf16b6 0xa1400f406d90b2 0xbdc0748717145a) (w 0x140c282819101ca 0x27e03b893080df 0x18fc037816d01c2 0x1fc45218637093a)) (q (w 0x1fbc54f8697001e 0x1fe43db806d0356 0x4240e981850d0a 0x7e2037c3ef00ae) (w 0x1b140fc40ab8daa 0x3a63378b54819f 0x1ad40bb828b012d 0x4740c0824b166e))) (q (q (w 0x18dc3388a7d162a 0xc044128931048a 0x1fc4533814b1212 0x29043fb8a171186) (w 0x1a143fc87b70fde 0x24bc07481d302fe 0x3c6067819b0156 0x3641eb8cb90e3d)) (q (w 0x2c841fa80f5888e 0x1d40c08055002a 0x1fbc54f80f10bce 0xbc403f81850d0a) (w 0x5fc02b804903f2 0xfbc055892f019e 0x2c82078c19b01d2 0xbc40c2801501ea)))) (q (q (q (w 0x2a7c0c085e70092 0x24bc0bf86850fde 0x2ac02b807501d2 0x56067819b07de) (w 0x148c526808908b1 0x2ac02482f1002a 0x15c03a85e701d2 0x15200ac19b07de)) (q (w 0x1fbc54f801507ea 0x2ac02b80750d0a 0x1a5c00740158336 0x135c047804480ab) (w 0xbc428e83c90256 0xfbc02b804903f2 0x1ad2022c0f10336 0x29f42ad8089835a))) (q (q (w 0x1fbc34d8a171482 0x92c3428b370fee 0x24c431b80450302 0x2ac067817f002a) (w 0x560cd80e903a6 0x29f434d8089166d 0x12e404f819b0c6e 0x1edc34b85b1001e)) (q (w 0x1fbc3fc8a171482 0x5fc02b86850fee 0x3a40e9892f019e 0x7e400a819f032a) (w 0xfbc055824b0302 0x1a6408e40158336 0x33c0bf8015008b 0x1a8434d8248802b)))))) (q (q (q (q (q (w 0x7e41ad80899246 0x27e36981f8811f 0x25a074c13b02d5 0x19ec30e861b0c7e) (w 0x5c41e182a706e6 0x2bcc54a819502a2 0x1fdc46184bf0d66 0x3c634287f90f6e)) (q (w 0x248c49480e91711 0x1a6c2a18195012a 0x299c4128af3152a 0x1fdc3c387f11486) (w 0x1a5c34c87f90f6e 0x612074c19b0d0a 0x3a412584d7012a 0xfbc4128697001e))) (q (q (w 0x299c067817f011e 0x1fdc3c387f11486 0x74c484892f0d0a 0x66c00a81ab013e) (w 0x23e1bb80f0802b 0x560fc86d50029 0xf22074c2030c11 0x4640fd40f18a3a)) (q (w 0x2bda080c13b01eb 0x3dc59d410581ee 0x41c080890a820f 0x7e4415801d020a) (w 0x3dc586801505ee 0x402082c01505ee 0x684051882b003a 0x7e434b869b0d32)))) (q (q (q (w 0x7e4362817f020a 0xfbc05c815a803b 0xb6435a40b9802a 0x245c0398b2100de) (w 0x27c0fc89130daa 0x5417b80f71242 0x1be3f78a9f1482 0x24642f3808f0355)) (q (w 0x7e417882d70b92 0x3dc49080b90212 0x5417b882100ae 0x18740658042811f) (w 0x2b2c25f842d058e 0x179c0d583e3110e 0x208405c81090432 0x299c02b801505ee))) (q (q (w 0x1fdc3c387f11486 0xc1e3801e8087 0x28b43a68b57080a 0x7dc07280790e2e) (w 0x1ad42be85c90b8e 0x42410c808f150e 0x15c07b89210172 0x285c46187f11486)) (q (w 0x24643f78a410fee 0x2af400a82f70086 0xd6c36a89170086 0x24840fc869b1216) (w 0x74c00a82f701ee 0x27c0c2806f09fe 0x90456f89188007 0x6aa00fc04900ea))))) (q (q (q (q (w 0xbc4158801f0ee2 0x242c1ad801d0172 0x15c07b89210d36 0x7e0fc801505ee) (w 0x10e07b820903d5 0x15200fc01f00e1 0x1a64021801f0202 0x1fc4521801d00de)) (q (w 0x2ac00187f7142e 0x1a6c485835b030a 0x7e407b8921013e 0x6ca00fc01505ee) (w 0x1bc03a85d507ea 0x245c00f862d157a 0x1fdc3c380030156 0x61402b80f71242))) (q (q (w 0x5417b809f03a6 0x1a6410640038d0a 0x242c1ad86ab003f 0x248400e81f90d36) (w 0xc00a82f701ee 0x10e32c80e88007 0x17242e381f7032d 0x1340b1406f94de)) (q (w 0xd4c066876080eb 0x15203cc5510a9e 0x1ba047c1f90082 0x1edc5028aeb0afa) (w 0x1f943f5879915c6 0x3b4216406f8c6e 0x30c03a8b7107b6 0x2b8c3908a0514de)))) (q (q (q (w 0x99c5f487990f0a 0x1be31b84bf00de 0x9440ed81bf0dd9 0x15c4108820900e2) (w 0x68403787b515d6 0x8640fc85430d2e 0x2e4084801500ae 0xc0ad81c7003a)) (q (w 0x28c047818503d6 0x53c36a81cd0d36 0x60c0c5801d03f2 0x56067817f0006) (w 0x1694037c1eb0381 0x3c041830a80eb 0x5fc00e8074801f 0xfca03ac003019e))) (q (q (w 0x9443ad805d041e 0x7402181c10107 0x1a64108820900e2 0x1d400781f90006) (w 0xc0c580150306 0x5fa007c0cf02fe 0x3c0bd80cf003e 0x169400e806f0006)) (q (w 0x3e067817f0006 0x7e400786d50399 0x1a640bf400f8006 0x5610481f90d8a) (w 0x147402489fd01e1 0x1be0d288fe803f 0x1b1436a81eb03dd 0xc00a81f9003a))))))) (q (q (q (q (q (q (w 0x2c0628252802b 0x179c11e80430872 0x9cc04140758092 0x1d40f7806f0107) (w 0xc178805503aa 0x7400786d50092 0xac435688330172 0x15c00a821100e2)) (q (w 0x1b140bf869903f2 0x5441986ab03f2 0x1822001c01d03f2 0x1b4c001400f83ce) (w 0x188c008400383f2 0x183a007c13b001e 0xebc174401183ca 0x1ac0094015861e))) (q (q (w 0x760b081128027 0x2e24069833f0371 0x15606e86ab0c26 0x15e2b685711325) (w 0x99202ac06900a9 0x82a034c02304de 0x2a202ac05506c2 0x24944ac86891472)) (q (w 0xfec2bf850280d7 0x2a7c34c89751326 0x9d2037c68d0fde 0x3282007c00f027e) (w 0x7410f40758d36 0xde0268036803b 0x195c10081470ba9 0x11c4ad408f902a)))) (q (q (q (w 0x6c1fa808f12a2 0x299c50b8a9f12b2 0x1a1c3f887f70fde 0x154089802b1776) (w 0x964111821f0d82 0x11e0dc815f003a 0x14cc2a381d70b75 0x4b44ac856d0036)) (q (w 0x184c22781190922 0x2c45118365031a 0x170c32b875f1072 0x23e12c811309d6) (w 0x256c0c980371249 0x1fdc50b81b112be 0x2a7c04786c11506 0x1fc4533872f0fde))) (q (q (w 0x2eec26b802b0d12 0x88c10f80470842 0xde02a815f003a 0x44c01b801b1411) (w 0xac34487ef153e 0x87c1118bbb00aa 0x77c09789e2806f 0xbbc174847b03fe)) (q (w 0x61c20f83eb04fa 0x9bc32e8bc1104e 0xe7403d8b8509a6 0x96400b86c100aa) (w 0x1cbc54f808f006e 0x1a243f887ef14ce 0x154111802b1776 0x10840af84d7043e))))) (q (q (q (q (w 0x82c0dc801d008e 0x7610e81f2802f 0x362de86ef0019 0x1c201bca2303f5) (w 0xdc0f28bc10202 0x161c07587c6806f 0x1a6c161404798ca 0x17e088805e80ab)) (q (w 0xde06b8629006d 0x2e24301813b0691 0xd8410280d7006e 0x72409e81b4806f) (w 0x19c400c82c50592 0x1a6401b8001121a 0x1fc45338a4314d2 0x20b44a9895f0d0a))) (q (q (w 0xcc41a385a5002e 0x31c0d186348003 0x6e201bc0e701b6 0x81c17340018002) (w 0x402a407b8bce 0x2d72000c6d112c6 0x72c41040558a9a 0x600081b6811f)) (q (w 0xdc01882831911 0x1a6c00c8b5f0392 0x29a4521857b0afa 0x1fdc50b8a7d1186) (w 0x1a143f88a670ce2 0x27e05686aa806f 0x7ea051cbc101e9 0x3c05181e504fa)))) (q (q (q (w 0xd1c0008c910c42 0x1b0c000c9630d32 0xe7400380a0801f 0x1e000801706c2) (w 0x2822050c01712a5 0x3c08980a38a8a 0x772054c0a10002 0x5c03b8069042a)) (q (w 0xd8400080230226 0x3c4e880008047 0x534026810c80d3 0x4242d780e112b6) (w 0x1ac04989550046 0x285c3748951124a 0x144c3f78a9f0fee 0x1a143fc87b700b2))) (q (q (w 0x2cc16682f10152 0x1b04089895f0266 0x3c4ac800101ba 0x13a011c3610142) (w 0x6fc01186dd0c26 0x256409980b30a26 0xd8400781130142 0x8e10580dd0002)) (q (w 0x44c01180070109 0x762027c0170002 0xf5405780c914c6 0x18a4415825b0c22) (w 0x195c02982150d4e 0x1840038113002e 0x28c02740538002 0x1ae00780010226)))))) (q (q (q (q (q (w 0x42c0ca808711ad 0x2a7c4a0856d154a 0x13c43fc87b70fde 0x14c35087f11486) (w 0x3c342800700c2 0x44c03580dd0046 0x14e034804f0002 0x3e4014814900c5)) (q (w 0xb4414a83071722 0x1a94314882b059a 0x14c05a80130d4e 0x1fc452184f10166) (w 0x44c035804f0d0a 0x1c007800101ba 0xb2003c1b90046 0x13bc0ce813501de))) (q (q (w 0x25640288887140a 0x29a40508a5700aa 0x5c34487f11486 0xac00080f70226) (w 0x60dc8007001e 0x1eb407940078daa 0x1c41288082801f 0x410882091056)) (q (w 0xd6c0808b888027 0x4e00980178002 0x1d454f869b1849 0x403e86aa8047) (w 0x1a6c6508c248053 0x29c55c402b808a 0xb6000836b0e22 0x1e2027c6990025)))) (q (q (q (w 0x3f400c8acd04d2 0x1a6c485893f11ae 0x290c533808f1966 0xc34487f114d2) (w 0x146027821b000e 0x242c4a38637006d 0x1e40cc40379296 0x2f34576873f04d2)) (q (w 0x24cc473891b0552 0x316404780030d2e 0x15dc022872c80a7 0xcc401f8b8300a6) (w 0x29043f88a690002 0x1fe43db87ef13ce 0x86c00380030d12 0x1460288c6300a2))) (q (q (w 0xc6410d804f0059 0x8a016c00100a2 0xb434287ef008a 0x35401c4023800e) (w 0xb600089d51426 0x238c48b80ff11f9 0x6201cc92f12f6 0x29a45338911079e)) (q (w 0x1463428a850fe2 0x14e469808d11a1 0x235447880c100c9 0x244a030c9291212) (w 0x14c3f088f901fe 0xcc40308051008a 0x2a7c3f88a6914ce 0x21743428a850fde))))) (q (q (q (q (w 0x9ea028c21b0046 0x94450983490762 0x5c108820900e2 0x14400bc00106b6) (w 0x237a028c21b0d32 0x1cc4bb88f901fe 0x29a401c8577008a 0x8c10d86850fe2)) (q (w 0x86c0308051000e 0x1ef401640398046 0x5a016c00106b6 0x5e10d80390d32) (w 0x1a6408e837d1319 0x2a7c34b89a311ce 0x217400386870fde 0x5c65180170046))) (q (q (w 0x1a1c3f78a9f0056 0x5e011885d000e 0xd8c2dd861303d5 0x744018854300f2) (w 0xfc58680190392 0x29a454186990236 0x1fc45338b830002 0xc00383310d0e)) (q (w 0x299c0064023809e 0x1a140df803f0fe2 0x8c0178b7f1986 0x3602780170002) (w 0x1a5c5868ba70031 0x299c53480239506 0xcc400188790fe2 0x25bc377897e8057)))) (q (q (q (w 0x2dfc66181bf1686 0x4006802b005e 0x3162006c04f002e 0xaf4006c00d009e) (w 0x11c15480968057 0xefc2f3801f006e 0x184c355802906de 0x150c03c83630b76)) (q (w 0x7240e880490062 0x641648b5f127a 0x1a6c485893f012a 0x1e1c5218001064a) (w 0x17ec3fc87b70fee 0x29a45418b830056 0x1fbc52089e714ce 0x1a1c00b81090fe2))) (q (q (w 0x7e003800d0006 0xcd452a80191215 0x299c5348a83003e 0x3400186870fe2) (w 0x85c0068089000e 0x1c5c1401f801a 0x1bbc13f81648053 0xaf434d893f127a)) (q (w 0xc6c017836b001a 0x5e0008017003e 0x326a00fc0670001 0x57a006c00d002e) (w 0x41c3835b0f7a 0xa9c59481ea802f 0x10ac1e186410ac6 0xe1c1ad830d051e)))))))) (q (q (q (q (q (w 0xcc4011402b8002 0x1a1c3f88a6914ce 0x1a1c3fb88c30056 0x43e580170fe6) (w 0xaa018c007001a 0x5c018800f01be 0x1c00087cb0fe6 0x1e2015c2bd001a)) (q (w 0x242c49f8acd0ce2 0x13c34d81f111ae 0x290c5338b831506 0x1c01586850fe2) (w 0x10ac04c825c8057 0x1f2c3f98bd70386 0x4186835b070e 0x1c015800d042e))) (q (q (w 0x3c19a80228063 0x299c534802b0062 0x3e00386850fe2 0xd6c1c387bd03f5) (w 0xc634c802b8002 0x24f201bc00d057a 0xec03d894100da 0xe0a01cc93f0212)) (q (w 0x250435a81670516 0x5cc3b2803b1942 0xe44a3863714fa 0x290c533882905aa) (w 0x29043fb8a170fe2 0x1fe43db87ef153e 0x6201cc93f0d0a 0x29a401c80fb14aa)))) (q (q (q (w 0x242c34287f114ce 0xc4000830f1052 0x1c006800f0052 0x3182014c69b006e) (w 0x78c2854037851e 0x26ac3008a7d01b2 0x1fbc50b8a9f0d2e 0x45f886850fee)) (q (w 0xa4007800d000e 0x40068037042e 0x3ec011400f8052 0x1fc45338a69161a) (w 0x1a6c014800f0d0a 0x1b74309809e801f 0x6fc1b5858d0d32 0x2f5a011c0010262))) (q (q (w 0x24fa014c001070e 0x1aac1068209004e 0xa436e86130d32 0x2cc1b580230eda) (w 0x3c09881bf08de 0x3e34d800d0002 0x3434d80311295 0x360078c59001e)) (q (w 0x8ea007c3350119 0x440f288a30532 0x4419836d077a 0x264c26b89848023) (w 0x24e44d487551726 0x1fbc54f87f11486 0x23b4490800703ea 0x2efa011c11b001a))))) (q (q (q (w 0x9e00280c10352 0xc4298023130a 0x7d43f88a691486 0x3447689bb1242) (w 0x99c0de4023800e 0x2d6c54a84bb00be 0x25d403784bf004a 0x264c070805710a6)) (q (w 0x16bc2a18b88804b 0x1240948195077e 0x364012807f0a46 0x135c4c98057034e) (w 0x24e400189a91376 0x2a7c4f387f71186 0x7d43fc87b70fde 0x4242fd800d000e))) (w 0x12c001064a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,192),(1,12215287865),(2,1144046261780856940),(3,225),(4,1540281106178498585),(5,13825851550),(6,139654083895417),(7,484613270925540782105936909233839426314244),(8,584378729908308879775714312282),(9,15772115034),(10,869298644213506198),(11,129206911983799),(12,881506399723674387580610445316),(13,1540284404982276166),(14,628946084140181156975929663544),(15,14295670937),(16,2804202359321729925138),(17,9372026953422660108409),(18,42207857226372155845046413392555745371),(19,31060344453809026902910874232860198511253370642436),(21,129205167120474),(22,8670924582230647283864),(23,7416460412427028340857),(25,487303126865505672410533518177031822655492),(26,1540287703919812687),(29,118209782292633),(30,2454451367624149532526646026215428),(32,1058472370565087425),(33,1062978720179544154),(37,2194797022514043103888589569218801808575974876384942284804),(38,1612350795918270511),(42,1531273906789720093),(43,1144031959606616155),(44,12987016787981905911887),(45,911230258850786995621155414056),(46,113262651236539),(47,6287858971573520410712555204829214),(61,1040442027190706345),(63,7859218305039585222809),(64,106115221594133),(69,17047568504),(70,881506399723674387580610486276),(72,139650460008539),(74,59157542643819237600562998638696374276),(77,1531277205324406809),(78,17046683768),(82,186923084324941),(86,14832468058),(94,479174399413653635703409560385833331261444),(95,4464472393944639283225),(104,1058466871664615577),(109,213860246470686),(125,92367097372725),(129,139652271947862),(138,195720653414441),(139,235231579674516340720154148868),(141,1744986),(142,1761370),(143,581901641863243770922637000869),(145,32705069070835729072779648942522450199650622390276),(152,106115154485412),(153,544988887333380116),(154,3136257270044453732370),(156,113945723119710774787432504),(162,554659404400850506356599685272),(177,22971398560786952654913540),(196,103372529486879834889445407),(204,58488323967010291819058233144317779972),(209,1747458785141817348),(211,1540284404982276118),(222,22971214034791723016847364),(224,12483289208),(226,9371765728147974070329),(250,1693493110083321982),(262,14832803930),(270,1144030867007455301),(286,70126220802706440843501704),(313,129758144356522),(345,65289410674559257953902742),(395,959370087005331609),(403,1396146674501820463),(410,1144037462735388731),(424,11363577187812761837597),(473,66526292525078),(567,106115154485396),(591,229263006146628),(649,102816485245076),(689,14832804012),(809,1603450795893104685),(824,195720653479981),(911,60755311598650549368701076),(928,3481897),(938,12618009845614806229017),(963,3481929),(987,3514721),(992,66526628192324),(1008,1540282755446136857),(1045,15906726044),(1091,186923486978125),(1119,12988048112296238112800),(1121,3481969),(1267,3383607),(1282,1531274456545533971),(1286,11437373172956122243097),(1291,3481959),(1304,1612476689999913039),(1313,3416405),(1331,3416421),(1332,3416373),(1359,3383639),(1362,12986944727639021772832),(1367,66526158290964),(1375,1531277205727518793),(1383,206716306628633),(1441,66528037658660),(1455,1531277205324603421),(1468,70124486750212318741995656),(1470,1396146674501804054),(1476,129207381754012),(1509,186931808477204),(1533,869297544701878422),(1543,1040437629076971670),(1597,9371954898027645567102),(1610,846777897163530409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2158082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1f0409a86a10031 0x15409985450176 0x26a44298025130a 0x29a45218a670006) (w 0x248400381f50fe2 0x214c00c4025801a 0x29a40e7833514ce 0x241c00181f50fe2)) (q (w 0x1c0068921004a 0x2aba012c11b0033 0x58a014c2c10b72 0xa9c1938b7904c2) (w 0x17c33c40318432 0x279c3fb88c30272 0x3645be40378fde 0x2cc0cf80db0e3e))) (q (q (w 0x6f4014800b117e 0x184c30e81a30086 0x179c11e8031006e 0x62401e88871362) (w 0x25d4024811d1326 0x4c4a78351012a 0x26a44298001064a 0x290c53389390006)) (q (w 0x1fdc3c387f114d2 0x1edc3f78a9f13ce 0x26ec49081f50ff2 0x261400c81090bf6) (w 0x1c0068023004a 0x2c00789068017 0x29a4533800310a6 0x248400381f50fe2)))) (q (q (q (w 0x18540024003801a 0x1c001800b936e 0x12a001c00d1376 0x26c43298a310802) (w 0x6c0d380d9181e 0x135c02d89930012 0xc0442980010432 0x230c3f88a6914ce)) (q (w 0x1fbc54f87f7142e 0x23b456787f90f6e 0x5c63d811b1242 0x1c4d480031376) (w 0x344dd800b001a 0x214c0134009800e 0x261453483011376 0x2b3c3f88a430012))) (q (q (w 0x1c006892111da 0x150c0ca8aa48013 0x148c00a8b890566 0x4607804100fe) (w 0x3e003800d1352 0x3640078bfb18f5 0x264c00189a9034e 0x1fe43db87ef153e)) (q (w 0x400484d70d0a 0x2c08d800d000e 0x3e00689bb000e 0x264c02b86710179) (w 0x214c02a85450076 0x214c04a40158212 0x1e1c3f88a4314ce 0x5e2fd86850fee))))) (q (q (q (q (w 0x2f41ef85790065 0x1fdc50b8a050f82 0x221c5af87f90f6e 0x1fc453386711486) (w 0x1a143f78a9f006a 0xc3c00886aa8033 0x642a1802b0002 0x264c4d880050c26)) (q (w 0x25d4024803b00f6 0x24844298015002e 0xc004830f0212 0x1fc45218a670002) (w 0x1fe43db87ef153e 0x26a400789850d0a 0xe00689bb000e 0x241c19a80fb0119))) (q (q (w 0x299c49088530006 0x1c34287f114d2 0x1c4dd800b001a 0x2600f8003801a) (w 0x1fbc54f87550205 0x2447681c50d12 0x3449c80071352 0x261404081328013)) (q (w 0x3400389a90012 0x2e00180010632 0x3e35586130009 0x32540564011841a) (w 0x3c000831906d6 0xc1b580070016 0x42005c00d0002 0x4001836b0012)))) (q (q (q (w 0x47a004c00d000e 0xb4289805d0712 0x264c05980910002 0x24e454f88ed0eaa) (w 0x15cc0cc400f936e 0x1402681230c3a 0x845a1800f1362 0xf7c476809b016e)) (q (w 0x25d43e08059005e 0x2afc2a28133014a 0xc4d488530002 0x290c53387ef1376) (w 0x1fdc50b87410fe2 0xbe434387f90f6e 0x261449c800b120e 0x3e003800d0012))) (q (q (w 0x2fc476849f01a1 0x8744ba801d097e 0x26ec00189a90002 0x241c17c86870fe2) (w 0x244c289390016 0x45a008c007001a 0x26c1d98b7d022a 0x1f840718a0d110e)) (q (w 0x26a4429811d1326 0x1fc45218a671376 0x1a1c3f78a9f13ce 0x24e4005890705f2) (w 0x3c0038009130a 0xc008802f11da 0x512004c00d0002 0x158c138827704e6)))))) (q (q (w 0x2d0c4db882b1712 0x11bc1b5831701a6 0x2e0008131037e 0x143098bcb0d55) (w 0x261434287f11486 0x2423780b30016 0xdac003800d1376 0x2001c0010006)) (q (w 0x702001c0030d8a 0x1b1404e86990026 0x22a002c0030002 0xc00080050d8a) (w 0xc36980008007 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h105 h114 h122 h123 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2158082 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3867,(R u1 Z15 1),(R u1 Z15 1)⟩,Z928,Z1760,Z2729⟩,⟨⟨(R u71 Z308 71),Z3969,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u70 Z1941 70),(R u128 Z2896 128)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,Z1391,Z2188,Z3376⟩,⟨⟨(R u71 Z717 71),Z4119,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1553,Z2394,Z3652⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z975 u52 52),Z1799,(R u126 Z2781 126)⟩,⟨⟨Z368,Z3987,Z368,Z368⟩,(R u71 Z1155 71),(R u71 Z1991 71),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z574,Z4062,Z574,Z574⟩,Z1416,Z2262,Z3446⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,Z1576,Z2432,Z3716⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,Z1002,Z1845,Z2817⟩,⟨⟨Z437,Z4005,Z437,Z437⟩,(R (R Z1293 u25 25) u58 58),Z2033,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z625,Z4080,Z625,Z625⟩,Z1468,(R Z2326 u125 125),Z3512⟩,⟨Z847,(R u128 Z1633 128),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3780⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3948,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,Z1886,Z2849⟩,⟨⟨Z481,Z4023,Z481,Z481⟩,(R (R Z1346 u25 25) u59 59),(R u121 (R u105 Z2104 105) 121),Z3320⟩,⟨⟨(R u70 Z670 70),(R Z4099 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u126 Z1514 126),(R u126 Z2369 126),Z3602⟩,⟨(R Z897 u114 114),(R u50 Z1705 50),Z2680,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z1773,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3973,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R u70 Z1949 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z527,Z4048,Z527,Z527⟩,Z1404,(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨⟨(R u71 Z726 71),Z4124,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1562,Z2409,Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3911,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z980,(R (R Z1823 u44 44) u52 52),(R u126 Z2788 126)⟩,⟨⟨(R u65 Z399 65),Z3991,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,(R u71 Z1999 71),(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z578,Z4066,Z578,Z578⟩,Z1421,Z2270,Z3472⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,Z1584,Z2439,Z3722⟩⟩,⟨⟨⟨Z187,Z3930,Z187,Z187⟩,(R Z1025 u5 5),Z1849,Z2832⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,Z1312,Z2043,(R u128 Z3299 128)⟩,⟨⟨(R Z632 u69 69),Z4085,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2333,Z3546⟩,⟨(R u50 Z854 50),(R u1 Z1647 1),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3786⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3953 u32 32),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),(R Z1900 u69 69),Z2855⟩,⟨⟨Z490,Z4028,Z490,Z490⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2112 105),Z3331⟩,⟨⟨(R u70 Z679 70),Z4104,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1519,Z2377,Z3613⟩,⟨Z902,Z1720,Z2690,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,Z1778,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3979,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),Z1958,(R u128 Z3096 128)⟩,⟨⟨(R Z552 u44 44),Z4052,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1408,Z2251,Z3390⟩,⟨⟨(R u71 Z732 71),Z4129,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1566,Z2420,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z987,Z1831,Z2808⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3995,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1200,(R u71 Z2004 71),(R u61 Z3226 61)⟩,⟨⟨Z592,Z4071,Z592,Z592⟩,Z1428,Z2276,Z3488⟩,⟨⟨Z792,Z4157,Z792,Z792⟩,(R u128 Z1620 128),(R (R Z2460 u44 44) u64 64),Z3756⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3934,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1039,(R Z1874 u5 5),Z2836⟩,⟨⟨Z463,Z4015,Z463,Z463⟩,(R (R Z1320 u89 89) u122 122),Z2061,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u6 Z648 6),(R Z4090 u32 32),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1487,Z2342,Z3563⟩,⟨(R u50 Z863 50),(R u65 Z1679 65),Z2630,Z3792⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3958,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),(R u6 Z1918 6),Z2862⟩,⟨⟨Z501,Z4033,Z501,Z501⟩,Z1375,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3339⟩,⟨⟨(R u7 Z694 7),Z4109,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1525 126),Z2385,Z3633⟩,⟨Z909,(R Z1744 u114 114),(R Z2694 u114 114),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z951,Z1789,(R u50 Z2760 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3983,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z557,Z4057,Z557,Z557⟩,Z1412,Z2256,Z3425⟩,⟨⟨Z746,Z4135,Z746,Z746⟩,Z1571,Z2427,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z993,Z1839,Z2812⟩,⟨⟨Z428,Z3999,Z428,Z428⟩,Z1269,Z2019,(R u128 Z3246 128)⟩,⟨⟨Z613,Z4076,Z613,Z613⟩,(R Z1449 u25 25),(R u105 Z2309 105),Z3498⟩,⟨⟨(R u65 Z824 65),Z4162,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u128 Z1626 128),(R u50 Z2560 50),Z3763⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3941,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,Z1880,Z2844⟩,⟨⟨Z474,(R Z4019 u32 32),Z474,Z474⟩,Z1328,(R u121 (R u105 Z2096 105) 121),(R u128 Z3315 128)⟩,⟨⟨(R u70 Z661 70),(R Z4094 u32 32),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1510,(R u126 Z2361 126),Z3570⟩,⟨Z876,(R u50 Z1696 50),(R (R Z2644 u113 113) u123 123),Z3817⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3962,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),(R u6 Z1925 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,Z1384,Z2156,Z3359⟩,⟨⟨(R u7 Z704 7),Z4114,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1545,Z2389,Z3642⟩,⟨Z919,Z1749,(R Z2699 u114 114),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,Z929,Z1763,Z2730⟩,⟨⟨(R u71 Z309 71),Z3970,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z3052⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,Z1395,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3378⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1555 u32 32),Z2395,Z3653⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z976 u52 52),Z1800,Z2782⟩,⟨⟨(R u1 Z370 1),Z3988,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1417,Z2264,Z3467⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,Z1578,Z2433,Z3718⟩⟩,⟨⟨⟨Z162,Z3927,Z162,Z162⟩,Z1003,Z1846,Z2823⟩,⟨⟨Z440,Z4006,Z440,Z440⟩,(R (R Z1294 u25 25) u58 58),Z2034,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R Z627 u69 69),Z4081,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2329,Z3515⟩,⟨(R u50 Z849 50),Z1634,Z2594,Z3782⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3950,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),Z1890,Z2850⟩,⟨⟨Z484,Z4024,Z484,Z484⟩,(R (R Z1348 u25 25) u59 59),(R u121 (R u105 Z2106 105) 121),Z3321⟩,⟨⟨(R u70 Z673 70),(R Z4101 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u126 Z1516 126),(R u126 Z2371 126),Z3603⟩,⟨Z898,(R u50 Z1707 50),Z2681,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,Z1774,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3974,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u70 Z1950 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,Z1405,Z2214,Z3385⟩,⟨⟨(R u71 Z727 71),Z4126,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1563,Z2410,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3912,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z981,(R (R Z1824 u44 44) u52 52),(R Z2802 u114 114)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3992,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1184 u32 32),(R u71 Z2000 71),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z579,Z4067,Z579,Z579⟩,Z1423,Z2272,Z3477⟩,⟨⟨Z789,Z4153,Z789,Z789⟩,Z1585,Z2450,Z3724⟩⟩,⟨⟨⟨Z188,Z3931,Z188,Z188⟩,Z1034,Z1850,Z2833⟩,⟨⟨Z457,Z4010,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),Z2048,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z633,Z4086,Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),Z2334,Z3547⟩,⟨Z856,(R (R Z1661 u41 41) u49 49),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3787⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3954 u32 32),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),(R Z1901 u69 69),Z2856⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,(R (R Z1372 u89 89) u123 123),Z2117,Z3333⟩,⟨⟨Z682,Z4105,Z682,Z682⟩,(R u126 Z1520 126),Z2382,Z3620⟩,⟨Z903,Z1730,Z2691,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,Z1780,Z2753⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3980,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R u128 Z3097 128)⟩,⟨⟨(R Z553 u44 44),Z4053,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1409,Z2252,Z3403⟩,⟨⟨Z735,Z4131,Z735,Z735⟩,Z1567,Z2422,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z990,Z1833,Z2809⟩,⟨⟨Z421,Z3996,Z421,Z421⟩,Z1207,Z2005,(R u61 Z3227 61)⟩,⟨⟨(R Z604 u5 5),Z4072,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u61 Z1432 61),(R Z2298 u41 41),Z3489⟩,⟨⟨(R u1 Z795 1),Z4158,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1621,(R (R Z2461 u44 44) u64 64),Z3758⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3937,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1041,(R Z1875 u5 5),Z2838⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,(R Z1321 u122 122),Z2062,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R u6 Z650 6),(R Z4091 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1505 u32 32) u62 62),(R Z2353 u62 62),Z3564⟩,⟨Z866,(R u105 (R u65 Z1681 65) 105),Z2639,Z3801⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3959,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),(R u6 Z1920 6),Z2869⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,Z1377,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3341⟩,⟨⟨(R u7 Z695 7),Z4110,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1526 126),Z2386,Z3635⟩,⟨Z911,(R Z1745 u114 114),(R Z2695 u114 114),Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,Z952,Z1794,(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3984,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R u7 Z1977 7),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,Z1413,Z2257,Z3427⟩,⟨⟨Z752,Z4136,Z752,Z752⟩,Z1572,Z2429,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,Z1841,Z2813⟩,⟨⟨Z431,Z4000,Z431,Z431⟩,Z1283,Z2022,(R u128 Z3247 128)⟩,⟨⟨Z616,(R Z4077 u32 32),Z616,Z616⟩,Z1456,Z2311,Z3500⟩,⟨⟨(R u65 Z830 65),Z4164,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1627,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3942,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),Z1881,Z2845⟩,⟨⟨Z477,Z4020,Z477,Z477⟩,Z1339,(R u121 (R u105 Z2098 105) 121),Z3317⟩,⟨⟨(R u70 Z664 70),(R Z4096 u32 32),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1511 126),Z2362,Z3572⟩,⟨Z882,Z1698,(R Z2645 u123 123),Z3823⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3964,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z510,Z4039,Z510,Z510⟩,Z1385,Z2161,Z3372⟩,⟨⟨(R u7 Z706 7),Z4115,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1546,Z2390,Z3644⟩,⟨Z921,Z1751,Z2700,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3871,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,Z1768,Z2736⟩,⟨⟨(R u71 Z310 71),Z3971,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),(R u70 Z1946 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z524,Z4045,Z524,Z524⟩,Z1402,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3380⟩,⟨⟨(R u71 Z721 71),Z4122,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1558 u32 32),Z2399,Z3654⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z977 u52 52),Z1803,Z2783⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3989 u32 32),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1158,(R u71 Z1994 71),(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z576,(R Z4064 u32 32),Z576,Z576⟩,Z1418,Z2267,Z3469⟩,⟨⟨Z778,Z4143,Z778,Z778⟩,Z1579,Z2435,Z3719⟩⟩,⟨⟨⟨Z163,Z3928,Z163,Z163⟩,Z1004,Z1847,Z2824⟩,⟨⟨Z442,Z4007,Z442,Z442⟩,(R Z1295 u58 58),Z2038,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R Z628 u69 69),Z4082,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2330,Z3517⟩,⟨Z850,Z1640,Z2613,Z3783⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3951,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1071 6),Z1892,Z2853⟩,⟨⟨Z486,Z4026,Z486,Z486⟩,Z1365,(R u121 (R u105 Z2107 105) 121),Z3326⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u126 Z1517 126),(R u126 Z2372 126),Z3608⟩,⟨Z899,(R u50 Z1710 50),Z2682,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z939,Z1775,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3977,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),(R u70 Z1951 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z550 u44 44),(R Z4050 u32 32),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1406,(R Z2221 u123 123),Z3386⟩,⟨⟨(R u71 Z729 71),Z4127,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1564,Z2411,Z3663⟩⟩,⟨⟨⟨Z88,(R Z3913 u32 32),Z88,Z88⟩,Z984,(R (R Z1825 u44 44) u52 52),Z2806⟩,⟨⟨(R u65 Z405 65),Z3993,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1194,(R u71 Z2002 71),Z3211⟩,⟨⟨Z580,Z4068,Z580,Z580⟩,Z1426,Z2273,Z3479⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,Z1586,(R (R Z2456 u44 44) u64 64),Z3735⟩⟩,⟨⟨⟨Z189,Z3932,Z189,Z189⟩,Z1035,Z1851,Z2834⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),Z2049,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u6 Z644 6),Z4087,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2336,Z3550⟩,⟨(R u50 Z858 50),(R u65 Z1670 65),Z2626,Z3789⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3956,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1905,Z2857⟩,⟨⟨Z495,Z4031,Z495,Z495⟩,(R Z1373 u123 123),Z2135,Z3335⟩,⟨⟨Z686,Z4107,Z686,Z686⟩,(R u126 Z1522 126),Z2383,Z3629⟩,⟨Z905,(R Z1742 u114 114),Z2692,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z949,Z1784,(R u50 Z2754 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3981,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z554,Z4054,Z554,Z554⟩,Z1410,Z2253,Z3410⟩,⟨⟨Z739,Z4132,Z739,Z739⟩,Z1569,Z2424,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z991,Z1835,Z2810⟩,⟨⟨Z424,Z3997,Z424,Z424⟩,Z1212,Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z609,Z4073,Z609,Z609⟩,(R u61 Z1437 61),Z2304,Z3491⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4159,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u128 Z1622 128),(R u128 Z2469 128),Z3760⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3938,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1043,(R Z1876 u5 5),Z2840⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,Z1322,Z2063,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R u6 Z651 6),(R Z4092 u32 32),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1508,(R u126 Z2358 126),Z3568⟩,⟨Z872,(R u105 (R u65 Z1684 65) 105),(R (R Z2641 u113 113) u123 123),Z3803⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3960,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2875⟩,⟨⟨Z504,(R Z4035 u32 32),Z504,Z504⟩,Z1378,(R (R Z2143 u44 44) u58 58),Z3352⟩,⟨⟨(R u7 Z700 7),Z4112,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1528,Z2387,Z3639⟩,⟨Z913,Z1746,(R Z2696 u114 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z954,Z1796,(R u50 Z2766 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3985,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),(R u7 Z1978 7),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z566,Z4059,Z566,Z566⟩,Z1414,Z2258,Z3430⟩,⟨⟨(R Z760 u32 32),Z4137,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1573,Z2430,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,Z1842,Z2814⟩,⟨⟨Z433,Z4003,Z433,Z433⟩,(R (R Z1291 u25 25) u58 58),Z2025,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,Z1457,(R u105 Z2315 105),Z3501⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4166,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u128 Z1628 128),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3776⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3944,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),Z1883,Z2846⟩,⟨⟨Z478,Z4021,Z478,Z478⟩,(R (R Z1344 u25 25) u59 59),(R u121 (R u105 Z2100 105) 121),Z3318⟩,⟨⟨(R u70 Z667 70),(R Z4097 u32 32),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,(R u126 Z2363 126),Z3591⟩,⟨(R Z894 u114 114),(R u50 Z1699 50),(R (R Z2646 u113 113) u123 123),Z3824⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3967,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,Z1389,(R Z2169 u122 122),Z3373⟩,⟨⟨Z709,Z4117,Z709,Z709⟩,Z1547,Z2392,Z3645⟩,⟨Z925,Z1752,(R u61 Z2702 61),Z3865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3872,(R u65 Z21 65),(R u65 Z21 65)⟩,Z933,Z1769,Z2742⟩,⟨⟨(R u71 Z311 71),Z3972,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u70 Z1947 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z526,Z4047,Z526,Z526⟩,Z1403,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3382⟩,⟨⟨(R u71 Z723 71),Z4123,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1561,Z2401,Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3910,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z978,(R (R Z1820 u44 44) u52 52),(R u126 Z2787 126)⟩,⟨⟨(R u65 Z396 65),(R Z3990 u32 32),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u71 Z1997 71),(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z577,Z4065,Z577,Z577⟩,Z1419,Z2269,Z3471⟩,⟨⟨Z784,Z4144,Z784,Z784⟩,Z1581,Z2437,Z3721⟩⟩,⟨⟨⟨Z164,Z3929,Z164,Z164⟩,Z1015,Z1848,Z2829⟩,⟨⟨Z450,Z4008,Z450,Z450⟩,Z1307,Z2042,(R u128 Z3298 128)⟩,⟨⟨(R Z631 u69 69),Z4084,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),Z2331,Z3545⟩,⟨(R u50 Z852 50),(R u1 Z1644 1),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3784⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3952,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1073 6),Z1895,Z2854⟩,⟨⟨Z487,Z4027,Z487,Z487⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2109 105) 121),Z3328⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1518,(R u126 Z2374 126),Z3610⟩,⟨Z900,Z1715,Z2683,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,Z942,Z1777,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z315,Z3978,Z315,Z315⟩,(R u7 Z1130 7),Z1952,(R u128 Z3095 128)⟩,⟨⟨(R Z551 u44 44),Z4051,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1407,Z2250,Z3388⟩,⟨⟨(R u71 Z730 71),Z4128,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1565,Z2412,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3914 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z986,Z1828,Z2807⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3994,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1196,(R u71 Z2003 71),(R u61 Z3225 61)⟩,⟨⟨Z586,Z4069,Z586,Z586⟩,Z1427,Z2274,Z3486⟩,⟨⟨Z791,Z4155,Z791,Z791⟩,(R u128 Z1617 128),(R (R Z2458 u44 44) u64 64),Z3749⟩⟩,⟨⟨⟨Z190,Z3933,Z190,Z190⟩,Z1037,Z1852,Z2835⟩,⟨⟨Z460,Z4014,Z460,Z460⟩,(R (R Z1319 u89 89) u122 122),Z2054,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨(R u6 Z647 6),Z4089,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1486,Z2340,Z3551⟩,⟨(R u50 Z860 50),(R u65 Z1673 65),Z2627,Z3791⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3957,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R u6 Z1912 6),Z2859⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3337⟩,⟨⟨(R u7 Z691 7),Z4108,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1523 126),Z2384,Z3632⟩,⟨Z907,(R Z1743 u114 114),Z2693,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,Z1786,(R u50 Z2759 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3982,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,Z1411,Z2254,Z3415⟩,⟨⟨Z743,Z4134,Z743,Z743⟩,Z1570,Z2425,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z992,Z1837,Z2811⟩,⟨⟨Z425,Z3998,Z425,Z425⟩,Z1213,Z2013,(R u128 Z3245 128)⟩,⟨⟨Z610,Z4074,Z610,Z610⟩,(R u61 Z1443 61),(R u105 Z2307 105),Z3495⟩,⟨⟨(R u65 Z821 65),Z4161,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u128 Z1623 128),Z2483,Z3762⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3940,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,Z1879,Z2843⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,Z1327,(R u121 (R u105 Z2093 105) 121),(R u128 Z3310 128)⟩,⟨⟨(R u6 Z653 6),(R Z4093 u32 32),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1509,Z2360,Z3569⟩,⟨Z873,Z1693,(R (R Z2642 u113 113) u123 123),Z3816⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3961,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),(R u6 Z1924 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z506,Z4037,Z506,Z506⟩,Z1379,(R u105 Z2150 105),Z3353⟩,⟨⟨(R u7 Z703 7),Z4113,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,Z2388,Z3641⟩,⟨Z916,Z1748,(R Z2697 u114 114),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z973 u52 52),Z1798,(R Z2777 u62 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3986,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u71 Z1988 71),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z569,Z4060,Z569,Z569⟩,Z1415,Z2261,Z3437⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,Z1575,Z2431,Z3715⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,Z1001,Z1844,Z2815⟩,⟨⟨Z434,Z4004,Z434,Z434⟩,(R (R Z1292 u25 25) u58 58),Z2028,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1462,(R u105 Z2320 105),Z3505⟩,⟨Z845,(R u128 Z1629 128),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3778⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3946,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1054 u69 69),Z1884,Z2847⟩,⟨⟨Z480,Z4022,Z480,Z480⟩,(R (R Z1345 u25 25) u59 59),(R u121 (R u105 Z2102 105) 121),Z3319⟩,⟨⟨(R u70 Z668 70),(R Z4098 u32 32),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,(R u126 Z2365 126),Z3598⟩,⟨(R Z896 u114 114),(R u50 Z1701 50),Z2679,Z3825⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3968,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,(R u70 Z1940 70),(R u128 Z2890 128)⟩,⟨⟨Z516,Z4042,Z516,Z516⟩,Z1390,Z2170,Z3375⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1552,Z2393,Z3651⟩,⟨Z926,Z1754,(R Z2723 u49 49),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
