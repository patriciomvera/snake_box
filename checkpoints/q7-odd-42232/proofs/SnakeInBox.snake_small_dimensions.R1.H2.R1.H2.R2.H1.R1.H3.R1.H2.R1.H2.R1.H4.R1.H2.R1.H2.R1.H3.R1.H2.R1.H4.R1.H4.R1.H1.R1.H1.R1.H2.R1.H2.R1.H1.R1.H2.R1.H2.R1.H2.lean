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
private def s2172469 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12483436602) (lf 286739) (lf 286739)) (lf 10920724719606218129416) (lf 8560262142083443769540) (lf 1859763)) (node (node (lf 927837191354318982) (lf 116560447045686) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 14295802005) (lf 3260687)) (node (node (lf 18143619751945) (lf 139653010145376) (lf 18143619751945) (lf 18143619751945)) (lf 106115288703129) (lf 105785658228184424664121374) (lf 3473751)) (node (lf 106113677910169) (lf 869299194036617376) (lf 1117024664621465800) (lf 12482723845))) (node (node (node (lf 303109) (lf 16643981329) (lf 303109) (lf 303109)) (lf 8560118009301034107016) (lf 981897982156300482) (lf 876603)) (node (node (lf 12013723795) (lf 128655343566906) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 119311441764553) (lf 3227941)) (node (lf 7969822190145161576596) (lf 105015911276715) (lf 9371954918371161129118) (lf 3506533)) (node (lf 12013887651) (lf 5704818755) (lf 7584194667) (lf 15704563818))) (node (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 5302214727) (lf 2040049)) (node (node (lf 117110136348821) (lf 119860189937736) (lf 117110136348821) (lf 117110136348821)) (lf 34638441930791) (lf 9150593986187843141784) (lf 3178813)) (node (lf 1286173) (lf 69823216672815) (lf 7315431461) (lf 3457393)) (node (lf 810740302977712260) (lf 56630687948871) (lf 69826438324327) (lf 12214255623))) (node (node (node (lf 1417349) (lf 100067638165556) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 53331750412365) (lf 3482023)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136309) (lf 1745053) (lf 3424585)) (node (lf 10805829787) (lf 140200551866543) (lf 127008828350631) (lf 3416479)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 9372026984762366017742) (lf 15435874311)))) (node (node (node (node (lf 1335429) (lf 14227767313) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 8560262142083443769480) (lf 25233924152)) (node (node (lf 401425) (lf 126456051843126) (lf 401425) (lf 401425)) (lf 8855234388183685070992) (lf 188022797295686) (lf 3522835)) (node (node (lf 10330428900450345582600) (lf 139653412798566) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614280857) (lf 123710025195679) (lf 3211615)) (node (lf 8265006124671624773776) (lf 1450199766641705027) (lf 1117024664621220008) (lf 13422362629))) (node (node (node (lf 1351813) (lf 92369177608216) (lf 1351813) (lf 1351813)) (lf 129204361732267) (lf 5436448837) (lf 8523735135)) (node (node (lf 46730922074131) (lf 13423345736) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337476628) (lf 123709622509721) (lf 3457321)) (node (lf 1269787) (lf 104466155454634) (lf 193520556818512) (lf 3424615)) (node (lf 3020202019) (lf 97926090784102505085681668) (lf 7584194605) (lf 16644087928))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 14027448523) (lf 1974465)) (node (node (lf 1237015) (lf 131954818023496) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 14967070923) (lf 3277119)) (node (lf 10805813403) (lf 106115691405495) (lf 195720318058532) (lf 3375481)) (node (lf 30239321546787) (lf 113812943986883) (lf 110621361574202983892762670) (lf 1572871))) (node (node (node (lf 1679533) (lf 116560312827956) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 101553901283135817486237712) (lf 3178761)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119897) (lf 53332690034767) (lf 3195211)) (node (lf 10671579287) (lf 7084410014100092207262) (lf 8781695141208057757862) (lf 1105925)) (node (lf 127005875298467) (lf 1477224663142154308) (lf 9372026984762097385646) (lf 16107044871)))) (node (node (node (node (lf 1597575) (lf 15033171985) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 12175328519692063703115) (lf 16712016089)) (node (node (lf 1450129) (lf 139650191573046) (lf 1450129) (lf 1450129)) (lf 12550840499) (lf 122610110881943) (lf 3211553)) (node (node (lf 119307817394327) (lf 136355548954736) (lf 119307817394327) (lf 119307817394327)) (lf 9150449853405433594024) (lf 122610245099679) (lf 3408225)) (node (lf 2617548835) (lf 13624729795) (lf 131407411962027) (lf 14362386518))) (node (node (node (lf 188423) (lf 12886147096) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 13758980293) (lf 17114718399)) (node (node (lf 46731190542357) (lf 15033958496) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 136904298930389) (lf 3211569)) (node (lf 102815008776339) (lf 855786745484361882) (lf 1843423) (lf 3391851)) (node (lf 3557105701) (lf 918844288368394372) (lf 69826572574827) (lf 1105937))) (node (node (node (lf 368669) (lf 117659019165736) (lf 368669) (lf 368669)) (lf 3288719399) (lf 13893198023) (lf 3162371)) (node (node (lf 47830836387863) (lf 119860995244116) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552530086) (lf 1843419) (lf 3178821)) (node (lf 1286293) (lf 106115691372719) (lf 196819964190758) (lf 3473785)) (node (lf 56628540153895) (lf 127007486189767) (lf 140203907735759) (lf 14227767303))) (node (node (node (lf 1433745) (lf 126455917625396) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 8855446076609772716176) (lf 3195149)) (node (node (lf 118209782210711) (lf 128657491050586) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 69825498701911) (lf 3375445)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 132506789404873) (lf 1089553)) (node (lf 8486322021408760414342) (lf 128106595147973) (lf 62129856716849) (lf 17046683655)))) (node (node (node (node (lf 873787397950718084) (lf 15704342545) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 120410416439491) (lf 1040491)) (node (node (lf 1234000593027235859) (lf 117660227125306) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12282388643) (lf 118761685827734) (lf 3391779)) (node (lf 119307817394325) (lf 9150449853405299277976) (lf 140202699579551) (lf 3375461)) (node (lf 12013838499) (lf 1613893) (lf 130857656139946) (lf 15033475168))) (node (node (node (lf 1237127) (lf 119856968712216) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 1679557) (lf 2089201)) (node (node (lf 117108257235091) (lf 16644571256) (lf 117108257235091) (lf 117108257235091)) (lf 828761849185206420) (lf 136903761928345) (lf 3391797)) (node (lf 837756402579759250) (lf 1564735) (lf 15504007331) (lf 3342703)) (node (lf 99517145063587) (lf 56629748359235) (lf 62129856897103) (lf 11274616839))) (node (node (node (lf 1286289) (lf 128654135607336) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 16040714439) (lf 3227907)) (node (node (lf 47832447049751) (lf 131955623329876) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 1843413) (lf 3211591)) (node (lf 4228112411) (lf 140200686117023) (lf 131407277777063) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 127008023044291) (lf 140203773485263) (lf 14630469639))) (node (node (node (lf 1695879) (lf 139650057355316) (lf 1695879) (lf 1695879)) (lf 62125695672361) (lf 186922681532436) (lf 3326221)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184567) (lf 52232909938767) (lf 3490133)) (node (lf 53328528793629) (lf 12953575585) (lf 128108608430249) (lf 12080021509)) (node (lf 22542605918217) (lf 128107132035269) (lf 1657386792661942320) (lf 11275477032))))) (node (node (node (node (node (lf 548899) (lf 1572881) (lf 548899) (lf 548899)) (lf 97318121824421) (lf 7969930299079227113608) (lf 1851570)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 118761551593620) (lf 3293455)) (node (node (lf 10330428900450345598996) (lf 128658296356966) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184565) (lf 105785658223678075989245982) (lf 3490135)) (node (lf 106113677893785) (lf 1597507) (lf 1117024664621465768) (lf 12483338298))) (node (node (node (lf 565253) (lf 16644186232) (lf 565253) (lf 565253)) (lf 1400875) (lf 1053955576194228418) (lf 745531)) (node (node (lf 801725406134829203) (lf 131953878499386) (lf 801725406134829203) (lf 801725406134829203)) (lf 1482805) (lf 136903762043093) (lf 3162407)) (node (lf 7969822186296669536392) (lf 105015911276699) (lf 9371954918370892693662) (lf 3539301)) (node (lf 15235113123) (lf 5167980613) (lf 7315742797) (lf 16107044869))) (node (node (node (lf 79790579942186610048679940) (lf 139648178307096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 6375989319) (lf 2040033)) (node (node (lf 6641530511650192507012) (lf 123158724870216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638441930775) (lf 9150593986187708924056) (lf 3277117)) (node (lf 2214830101) (lf 69823216672799) (lf 23891640388) (lf 3482023)) (node (lf 810742502000967812) (lf 98530627489893313900199942) (lf 69826438291535) (lf 12214919222))) (node (node (node (lf 1679493) (lf 102266661453876) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 62128917192783) (lf 3514795)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 1008926177527169180) (lf 3457353)) (node (lf 10805829783) (lf 140200551866527) (lf 131407143297191) (lf 3359103)) (node (lf 127005338443943) (lf 1646665) (lf 9372026984762366017710) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 14228267092) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 8560262142083443753096) (lf 25233924152)) (node (node (lf 663569) (lf 128655075131446) (lf 663569) (lf 663569)) (lf 8855301943827497320592) (lf 188022797295638) (lf 3227927)) (node (node (lf 88520954929301) (lf 131957099724906) (lf 88520954929301) (lf 88520954929301)) (lf 106115288604825) (lf 140202833862871) (lf 3318163)) (node (lf 8265006124671624741008) (lf 13356277955) (lf 1925227) (lf 13422862408))) (node (node (node (lf 1613957) (lf 98966247473176) (lf 1613957) (lf 1613957)) (lf 102815948431523) (lf 7315529805) (lf 8523604031)) (node (node (lf 46731190509587) (lf 14228652116) (lf 46731190509587) (lf 46731190509587)) (lf 1387139475112755220) (lf 136903762043081) (lf 3522857)) (node (lf 32437539397651) (lf 104466155454618) (lf 193520556818464) (lf 3457383)) (node (lf 3557072931) (lf 112713432342723) (lf 13429734148749316948012) (lf 17046683653))) (node (node (node (lf 6198790635083801870468) (lf 12886278184) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 14027448519) (lf 1843393)) (node (node (lf 30238247673875) (lf 136352864600136) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 14967070875) (lf 3350935)) (node (lf 10537361557) (lf 106115691405487) (lf 1892455) (lf 3408249)) (node (lf 56627600613411) (lf 118210990497987) (lf 132507192090855) (lf 1572999))) (node (node (node (lf 918828892453732484) (lf 117659824472116) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 114912858317001) (lf 3211529)) (node (node (lf 100615985488019) (lf 139652339056726) (lf 100615985488019) (lf 100615985488019)) (lf 66524279021593) (lf 69825498701915) (lf 3342667)) (node (lf 12819095707) (lf 9371810785588751548590) (lf 1044962122311188646) (lf 1089543)) (node (lf 127005875364007) (lf 1477220814650114056) (lf 1974385) (lf 16107233392)))) (node (node (node (node (lf 1335443) (lf 15033573472) (lf 1335443) (lf 1335443)) (lf 128105521225897) (lf 113813212455107) (lf 16712016057)) (node (node (lf 1712273) (lf 12886425658) (lf 1712273) (lf 1712273)) (lf 12148170915) (lf 122609976533143) (lf 3244321)) (node (node (lf 119307280507017) (lf 139654083887216) (lf 119307280507017) (lf 119307280507017)) (lf 9150449853405433594008) (lf 140202699612367) (lf 3440993)) (node (lf 1306066984232058915) (lf 15235342531) (lf 131407411765419) (lf 14630469637))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 1679563) (lf 17114587327)) (node (node (lf 46732801155093) (lf 15436611686) (lf 46732801155093) (lf 46732801155093)) (lf 101716973625493) (lf 123709622493337) (lf 3244337)) (node (lf 120407194820755) (lf 33539064504365) (lf 15101272225) (lf 3309933)) (node (lf 3557138469) (lf 954875284410613892) (lf 62129856929871) (lf 1187975))) (node (node (node (lf 630813) (lf 119858042454056) (lf 630813) (lf 630813)) (lf 4228259887) (lf 14966972619) (lf 3187075)) (node (node (lf 47832447000599) (lf 123159530176596) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530070) (lf 1794261) (lf 3195205)) (node (lf 1302559) (lf 106115691372703) (lf 196819494158374) (lf 3506553)) (node (lf 56628003266595) (lf 127008023060679) (lf 140203773485287) (lf 14228185172))) (node (node (node (lf 1695889) (lf 128654940913716) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 1744981) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 131956025983066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297269) (lf 53332690001951) (lf 3391829)) (node (lf 14966841503) (lf 12953575609) (lf 132506789404841) (lf 1187973)) (node (lf 8486322024707295297670) (lf 128107668906183) (lf 62129722499121) (lf 17046757502)))) (node (node (node (node (lf 1089541) (lf 15704662122) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 129206509461699) (lf 1040475)) (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 999917878962077846) (lf 3522851)) (node (lf 119309428007061) (lf 1531963) (lf 9371954918371161194702) (lf 3391845)) (node (lf 15235063971) (lf 4899512387) (lf 130857655943338) (lf 15435874309))) (node (node (node (lf 1368199) (lf 123155503644696) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1695823) (lf 2089185)) (node (node (lf 117110136283283) (lf 17047224446) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 9150593986187843240136) (lf 3522869)) (node (lf 981871590655615122) (lf 34638576148527) (lf 15772442819) (lf 3375473)) (node (lf 99517413499043) (lf 56630151028807) (lf 62129856897071) (lf 11275395112))) (node (node (node (lf 1417361) (lf 131952670539816) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 16040845519) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 136353669906516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1515577) (lf 1843405) (lf 3227975)) (node (lf 4228112407) (lf 105015911309487) (lf 128108608413863) (lf 3195259)) (node (lf 96218610196643) (lf 127008023109831) (lf 140203773485231) (lf 14630838362))) (node (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 11215841098488869093392) (lf 186922681532436) (lf 3162383)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 69825364451415) (lf 3539285)) (node (lf 53328528793625) (lf 12953526449) (lf 136905372803273) (lf 12080685108)) (node (lf 26940786647049) (lf 128107668906181) (lf 1657386792527724592) (lf 12080021521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1573009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 8560226109437932765320) (lf 2039929)) (node (node (lf 139273) (lf 119858981978166) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 1761367) (lf 3326223)) (node (node (lf 10330428896601853558792) (lf 131956831289446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101716973658265) (lf 123710025195735) (lf 3539287)) (node (lf 123708011454617) (lf 4765294659) (lf 1080992019110232232) (lf 1572869))) (node (node (node (lf 1122437) (lf 17046683665) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 1053962173398221003) (lf 1702429935492874298)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (lf 31339638464533) (lf 119311441764505) (lf 3211559)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 1843297) (lf 3359079)) (node (lf 1351717) (lf 5704851525) (lf 7315742765) (lf 16107217008))) (node (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315365933) (lf 7449731143) (lf 2040001)) (node (node (lf 7822122132367603810436) (lf 126457259802696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973103861798) (lf 1794139) (lf 3309885)) (node (lf 4093911069) (lf 11732412989545260630046) (lf 23891640356) (lf 3506545)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 69826438291503) (lf 12482723847))) (node (node (node (lf 1417373) (lf 12886376500) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 62128917192781) (lf 3547567)) (node (node (lf 100615985504407) (lf 128657222615126) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 1826911) (lf 3490121)) (node (lf 12819112095) (lf 140200551833775) (lf 1071984270166999238) (lf 3383707)) (node (lf 127005875314855) (lf 44535120453701) (lf 8855513644349823500462) (lf 15704342535)))) (node (node (node (node (lf 1204359) (lf 14362484822) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 1663051) (lf 25233924152)) (node (node (lf 1187977) (lf 131953610063926) (lf 1187977) (lf 1187977)) (lf 8855301943827363070096) (lf 188022327394326) (lf 3277079)) (node (node (lf 84122774184073) (lf 136355146301546) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184553) (lf 122610245099727) (lf 3342687)) (node (lf 8265006124671490523280) (lf 13624713411) (lf 13355938164705535279146) (lf 14227767301))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 7315497029) (lf 1720444884026638398)) (node (node (lf 46732801122323) (lf 14362869846) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 119311441666201) (lf 3162411)) (node (lf 102815008792731) (lf 104466155389082) (lf 1585320401457250336) (lf 3506535)) (node (lf 29140078370853) (lf 117111478853827) (lf 1957999) (lf 17046741118))) (node (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 96768634470564) (lf 14966989007) (lf 16175079617)) (node (node (lf 47830433718291) (lf 139651399532616) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091751) (lf 14698504347) (lf 3547567)) (node (lf 1286299) (lf 106115691405471) (lf 61029808136231) (lf 3424633)) (node (lf 30239724216359) (lf 127007083520195) (lf 132507192090831) (lf 13422362631))) (node (node (node (lf 9961593105864873607174) (lf 119858847760436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 132505178595529) (lf 3227913)) (node (node (lf 118208171532435) (lf 123159932829786) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719541) (lf 53332690034719) (lf 3178833)) (node (lf 14966579355) (lf 9371810785588751548574) (lf 1071984270166769830) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1477224663142154248) (lf 62129856946257) (lf 16643981319)))) (node (node (node (node (lf 1597587) (lf 15435874321) (lf 1597587) (lf 1597587)) (lf 128105521160329) (lf 129206375243971) (lf 16711884985)) (node (node (lf 1204243) (lf 109963645616186) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 122060287959238) (lf 3277089)) (node (node (lf 119309428007063) (lf 139654620758136) (lf 119309428007063) (lf 119309428007063)) (lf 9150418326558640242840) (lf 140202699612319) (lf 3490145)) (node (lf 11208532131) (lf 15235375299) (lf 129207851638955) (lf 14630821978))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 14027432133) (lf 140203706269886)) (node (node (lf 46732801187861) (lf 15705047146) (lf 46732801187861) (lf 46732801187861)) (lf 101167217918116) (lf 119311307448473) (lf 3309873)) (node (lf 120409073901723) (lf 33539064504349) (lf 15772475619) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 954875284611965060) (lf 62129856929839) (lf 10200743943))) (node (node (node (lf 630829) (lf 123156577386536) (lf 630829) (lf 630829)) (lf 7449485359) (lf 16040714443) (lf 3195139)) (node (node (lf 47830836371475) (lf 126458065109076) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 1794253) (lf 3227973)) (node (lf 2214846487) (lf 140200686117047) (lf 1612349146650951718) (lf 3539321)) (node (lf 56628540137507) (lf 118211393151171) (lf 131407411994831) (lf 14362001415))) (node (node (node (lf 1302663) (lf 131953475846196) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 22817710148) (lf 3260685)) (node (node (lf 7895918115861830975622) (lf 136354072559706) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 69825498701903) (lf 3424597)) (node (lf 8191210140627843104918) (lf 106115691323553) (lf 136904835915977) (lf 10201636888)) (node (lf 1384489) (lf 119310502125705) (lf 1657386792662171728) (lf 10201735192)))) (node (node (node (node (lf 73733) (lf 16107044881) (lf 73733) (lf 73733)) (lf 8560118005452542083208) (lf 129207314800843) (lf 1040443)) (node (node (lf 10403094675) (lf 123157785346106) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 122060220711062) (lf 3178789)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 8265145767599913156766) (lf 3424613)) (node (lf 11476983971) (lf 46734412128323) (lf 129207784521898) (lf 15436128358))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 5436465223) (lf 2089153)) (node (node (lf 99516339658901) (lf 116561655005256) (lf 99516339658901) (lf 99516339658901)) (lf 101167217803412) (lf 9150593986187843240088) (lf 3359031)) (node (lf 981886983952629915) (lf 34638576148511) (lf 15772442787) (lf 3408241)) (node (lf 99517413531813) (lf 56630687899719) (lf 69826572574799) (lf 12080021511))) (node (node (node (lf 1679505) (lf 136350717116456) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 8781650092566125297862) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 139652204838996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772813353) (lf 1843357) (lf 3375433)) (node (lf 6375596055) (lf 105015911309471) (lf 131407143526599) (lf 3219847)) (node (lf 100616656707747) (lf 7896134315035445444742) (lf 140203773452495) (lf 15033171975))) (node (node (node (lf 1695903) (lf 12886392886) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 14564368581) (lf 3211535)) (node (node (lf 18143619768341) (lf 131956428636256) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 52232909938719) (lf 3359063)) (node (lf 53328528777241) (lf 12953526433) (lf 132506789159081) (lf 12214255621)) (node (lf 10920724719606218145828) (lf 128107668971721) (lf 16175194345) (lf 12080783412))))) (node (node (node (node (node (lf 1204357) (lf 13422960712) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 8560262138234951729288) (lf 3080313)) (node (node (lf 270353) (lf 123157516910646) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 52232641372183) (lf 3358995)) (node (node (lf 10330428900450345598984) (lf 136354877866086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280873) (lf 123710025195727) (lf 3359067)) (node (lf 8264866511433774596240) (lf 5033730115) (lf 1117020816129196200) (lf 1572997))) (node (node (node (lf 1220741) (lf 17046839422) (lf 1220741) (lf 1220741)) (lf 102816082665643) (lf 5167996997) (lf 2089087)) (node (node (lf 29138736029715) (lf 139650460008506) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674337476644) (lf 123709622509769) (lf 3227943)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 53332689952801) (lf 3408231)) (node (lf 2751766563) (lf 5704884293) (lf 7584194637) (lf 16643981317))) (node (node (node (lf 79791760605864921497911300) (lf 100066832859176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686315) (lf 7449862223) (lf 1974497)) (node (node (lf 7822230220957683957892) (lf 128656283091016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973103861782) (lf 1558297154224209946) (lf 3211583)) (node (lf 4093878293) (lf 11732696719070832476190) (lf 23891312676) (lf 3252619)) (node (lf 25841275035683) (lf 98531217821735768159698950) (lf 110620845065368920025317422) (lf 12483354682))) (node (node (node (lf 1679517) (lf 109963242962996) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 62128917192777) (lf 3383707)) (node (node (lf 118208171548823) (lf 131955757547606) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119913) (lf 53332690034775) (lf 3162443)) (node (lf 14966595743) (lf 140200551833759) (lf 1071984270166999206) (lf 3441023)) (node (lf 127005338427555) (lf 40136939708425) (lf 9372026984762365821102) (lf 15704580202)))) (node (node (node (node (lf 1335431) (lf 14630920282) (lf 1335431) (lf 1335431)) (lf 128105521160357) (lf 12175256455500821782594) (lf 25233924152)) (node (node (lf 1319057) (lf 136351656640566) (lf 1319057) (lf 1319057)) (lf 12282405043) (lf 1540282755446259734) (lf 3490073)) (node (node (lf 119307280507029) (lf 139653681234026) (lf 119307280507029) (lf 119307280507029)) (lf 136901614182553) (lf 140202699612375) (lf 3375457)) (node (lf 1335331) (lf 15235326147) (lf 131407411962059) (lf 14228168788))) (node (node (node (lf 73735) (lf 102264782405656) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 14027432139) (lf 17114718431)) (node (node (lf 29139004497941) (lf 14631305306) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740197) (lf 136903762043033) (lf 3178801)) (node (lf 120409073885339) (lf 102816283967642) (lf 193520556703776) (lf 3539303)) (node (lf 3020234789) (lf 7822338331541218279556) (lf 62129856929895) (lf 1187847))) (node (node (node (lf 368645) (lf 116559507521576) (lf 368645) (lf 368645)) (lf 1433647) (lf 16040730831) (lf 1144050660901912768)) (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 122060489179290) (lf 3490115)) (node (lf 10805813397) (lf 140200686117051) (lf 196819964190790) (lf 3449251)) (node (lf 56628003282983) (lf 118211393167559) (lf 132507192090799) (lf 13422878792))) (node (node (node (lf 1302673) (lf 123157382692916) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 8855446076609906966672) (lf 3178765)) (node (node (lf 118209782145171) (lf 126458467762266) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974313) (lf 53332690001999) (lf 3342673)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 1071983720075411622) (lf 1187845)) (node (lf 8486285992611741450374) (lf 1477224663142137864) (lf 62129856946225) (lf 16644104312)))) (node (node (node (node (lf 1597603) (lf 15436226662) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 129207314784459) (lf 136904768684216)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 122060287959190) (lf 3359011)) (node (lf 88520954912905) (lf 9150449853405433495704) (lf 140202699579599) (lf 3514795)) (node (lf 11476967587) (lf 1017924579749298371) (lf 130857656139978) (lf 15033171973))) (node (node (node (lf 1122439) (lf 117657945423896) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 1712333) (lf 2089209)) (node (node (lf 99516071190675) (lf 16107700336) (lf 99516071190675) (lf 99516071190675)) (lf 101167217918100) (lf 123709622395033) (lf 3375413)) (node (lf 120409073868947) (lf 1423171021246398492) (lf 15504007363) (lf 3309935)) (node (lf 95119098552483) (lf 1630279) (lf 69826572574823) (lf 10201653272))) (node (node (node (lf 9887797121271134814212) (lf 126455112319016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243499) (lf 14966972615) (lf 3219847)) (node (node (lf 47832446984211) (lf 128657088397396) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 1794205) (lf 3162439)) (node (lf 6375612447) (lf 140200686117039) (lf 128108608643239) (lf 3162491)) (node (lf 56628540203047) (lf 127007486173379) (lf 131407411994799) (lf 14362402902))) (node (node (node (lf 1433735) (lf 136351522422836) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 22817710100) (lf 3293453)) (node (node (lf 7896026202252887867526) (lf 139652607492186) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719513) (lf 69825498701855) (lf 3473749)) (node (lf 1318945) (lf 12953575601) (lf 136904835915945) (lf 11275378728)) (node (lf 26940786663461) (lf 128106595147913) (lf 1657386792662171696) (lf 11274616849)))) (node (node (node (node (lf 172037) (lf 16107315312) (lf 172037) (lf 172037)) (lf 8560118009301034123400) (lf 129207314768067) (lf 876635)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 123709622509781) (lf 3195173)) (node (lf 7969714099905612644488) (lf 4094124075) (lf 9371954918371161194654) (lf 3457381)) (node (lf 12013854883) (lf 5167947843) (lf 1071985919098699946) (lf 15704342533))) (node (node (node (lf 1122313) (lf 128653061865496) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 6376005711) (lf 17114734785)) (node (node (lf 117110136316053) (lf 117661166649416) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 9150562459341049888920) (lf 3522871)) (node (lf 981886983818403986) (lf 69823216705591) (lf 1053968771877191842) (lf 3441009)) (node (lf 774711505958748292) (lf 56630687883331) (lf 69826572574767) (lf 12080701492))) (node (node (node (lf 1286277) (lf 139649252048936) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 1712209) (lf 3449251)) (node (node (lf 87421443301523) (lf 119861129461846) (lf 87421443301523) (lf 87421443301523)) (lf 31339772813337) (lf 1745101) (lf 3408201)) (node (lf 6375858207) (lf 140200551866551) (lf 131407143526567) (lf 3309947)) (node (lf 127004935774371) (lf 8486430125394151096454) (lf 140203773452463) (lf 15033491552))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 14564368533) (lf 3244303)) (node (node (lf 18143619768329) (lf 136354475212896) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703145) (lf 69825364418639) (lf 3424599)) (node (lf 10625473221738958618640) (lf 12953460897) (lf 136904835670185) (lf 12214902838)) (node (lf 10920724715757726105608) (lf 128107668906121) (lf 16175145137) (lf 12215001142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f448bc2e110c9 0x246e16d82b51233 0x126248ec1e50ad5 0xbec092491f81d2) (w 0xe3c1c685969243 0x249633e806c9247 0x1b432a875d0cf9 0x7540eb8927800a)) (q (w 0x24ae31e88b09253 0xf24496c419072d 0x24c61e98494925f 0xcaa48ec6011239) (w 0x1c942a749338522 0x1bb63ac86ec926b 0x24de33387490c0d 0x1bb433d49398dfa))) (q (q (w 0x24ee1a788b08ddb 0x1d2449ec7650d79 0x250630682c5127f 0x19444a1c7590cdd) (w 0x251e002894580ae 0x252629d853d0031 0x252e29d841f0b39 0x1542328c6510009)) (q (w 0x195c338494d8b5e 0x19f44a8c057129f 0x176c2ec808092a7 0x23b430d890112ab) (w 0x14f400c81370262 0x1e642ce859b0a76 0x11544abc8130fbe 0x204c3ef82710102)))) (q (q (q (w 0xd84480495982d6 0x106c47680810c36 0x256e40987df083e 0x23b430d86371201) (w 0xca44ac859892bb 0x1e643ef894912b3 0x644a5895c92bf 0x1e643ef895f053a)) (q (w 0x20ec25a848292bb 0x1404c80a7014a 0x230c33e86570caa 0x7540eb83bd00da) (w 0x15442a784f9090e 0x1a1c3838725098e 0x182447087490cce 0xe4417084e3093a))) (q (q (w 0x23e42198383071a 0x174c443801910de 0xa74148840d0b5a 0xca44ab8599052e) (w 0x4b41b1816d02d2 0x20443ee879702a6 0x1e643ef89490252 0x186c480895d11fe)) (q (w 0x53409d412991da 0xa744ac41298252 0x2524094894b0032 0x2402094c7df0f32) (w 0x23b4194861b1276 0x4a60948137053e 0x4b614e829f0031 0x23b42ce841f065e))))) (q (q (q (q (w 0x4a43ef87990c36 0x4a41b1832c898f 0x6233ec4c71202 0xcb414e829f12b6) (w 0x19f44aa859f065e 0x1f7c3cc84c71202 0xcba263c1291026 0x4a4263867d8c02)) (q (w 0x140d989448253 0x1a1e3338934898f 0x11da383c6670de1 0x14d43014797815a) (w 0x135426b806a8fbb 0x24ee4098799126b 0x186c4a2c92b1201 0x8bc49d88ed12ab))) (q (q (w 0x1c1c37e41298252 0xb12383c48b08ee 0xe9423a493b83a2 0x256606982c692af) (w 0x18d24adc6610e3d 0x11da4aec3630a32 0x1d0c395495f814a 0x36406b892892c3)) (q (w 0x25963b0874a92c7 0x14e430149678e36 0x25ae1cc854692d3 0x25124b6c5a10b19) (w 0x4a609488fb0c32 0x624a2c2270659 0xe561ca896f8a72 0x2024b8c2710101)))) (q (q (q (w 0x25c24b9c5df08b2 0xe942a3497188b2 0x25de3b2872492eb 0x25e614782f305a9) (w 0x18344b2c9650d71 0x25f6250849892f7 0x13e627c83c10911 0x19fc4bfc7470db5)) (q (w 0x260e1e9856a9303 0xf0424484470a9d 0x261e38d8546930b 0xaaa4c4c3d312f9) (w 0x183a4c5c021003e 0x262c3bc498d8e92 0x263e3a386a69317 0x264614d82990031))) (q (q (w 0x264e37187430ea1 0x261e3a5865d130d 0x12724cac3bb0a9d 0x1d3c39f49978a1e) (w 0x25dc3a449998e9a 0x1d943b1499b8a9e 0x267e3b086f2933b 0x198c37c46df8dbe)) (q (w 0xa3c17782d48df3 0x1d8435c82aa9343 0x182a4d1c60d0e96 0x2696379865d0e96) (w 0xa9a35dc6650d75 0x144424e49a792f6 0xa3c17682d29353 0x8c00f84789357)))))) (q (q (q (q (q (w 0x143420e84ce935b 0x1aa633086a8935f 0x26c63a889610aa1 0xcaa4d9c29705a5) (w 0x145c04049b5852e 0x26e60b9836e936f 0x1d4c4ddc7170d1d 0x26fe3b0871a937b)) (q (w 0xcda4e0c7610d71 0xedc2a746c18d82 0x271632f87129387 0x15924e3c26d0101) (w 0xd7c19549c987a6 0x7942b349cb852e 0x26ce1a489b2939b 0x153a4e7c5b70aa1))) (q (q (w 0xd544d549d18b6e 0x8c01085469357 0x1d2c32e871b13a7 0x13d431649d58c0e) (w 0x199633286aa93af 0x154a355c26b0651 0x26364c686670e4a 0x14b24ecc1370661)) (q (w 0x277623389db89ca 0x133a4efc6450f09 0x18042cc49e1826e 0x2796233852c93c7) (w 0x196e036865b0d09 0xe02342c2910569 0x7c4d149e78502 0x4dc051401f8042)))) (q (q (q (w 0x27ae1de854e93d3 0x1b2634087350d91 0x1e9a4f6c06d068a 0x1bf24eac9df13aa) (w 0x1d3c37f49df8eca 0x27be37e84888dff 0x267c23d49f18cce 0x27d629a856493e7)) (q (w 0x1bdc330871f0a8d 0x1c7e0e285668cc3 0x14aa4fbc99f0e95 0x1d0c37149f989ce) (w 0x19743a5860693f7 0x11e44ffc6f313fb 0x76e0ed821c9403 0xb8400f4a038372))) (q (q (w 0x28164b38606803f 0x1592503c4a50931 0x6140924a0987a2 0x135c09c4a0b8616) (w 0x2836267849d013e 0xeba507c4390765 0x137403543af8872 0xbd40f2821e89bb)) (q (w 0x284e05080f29423 0x28561c684310765 0x11da373c7590dcd 0x122250bc7530df2) (w 0x194c3284a19877a 0x286e1d285428ca3 0x182a50ec0b308ed 0x19bc02b4a1f85d2))))) (q (q (q (q (w 0x288e31088009443 0x286a512c5790ac9 0x7142a84a278b42 0x7cc00b83e09453) (w 0x28b617a88049457 0x154449bc9370e49 0x28c60598478945f 0x28ba519c0af0551)) (q (w 0x18e44134a2f838a 0x28de40d8a358c32 0x94404186b104f5 0xea405584769473) (w 0x19c4369800500ae 0xf9451c86570caa 0x17d42fb83850852 0x1c9439f85510a9e))) (q (q (w 0x1d243a686670cbe 0x1ebc3b780830c0e 0x28aa32bc1f50de6 0x86c110840505fa) (w 0x1c43d984ab0afe 0x24c048808d00e6 0x17d4343873a8ce3 0x203440983bd08ce)) (q (w 0xe9440584a30962 0xe642a58671100e 0x12c605481048947 0x17dc0c8823d0cad) (w 0x197c392873f0aa2 0x181c3a4874d0cce 0x6942a184a31046 0x207c2d085af0e36)))) (q (q (q (w 0xb22251c81b146e 0x127c3fa880d01a6 0x195e40582db0966 0xedc338c0d30919) (w 0x129c20287f5101a 0x195c1d28807096e 0x23410d8221038a 0xe640d280930122)) (q (w 0x15c4a186a28caf 0x8f412a814303b2 0x17ec2fa8105020e 0x64424683e507ce) (w 0x34c3d7876f0106 0x203417280d30592 0x202c259849f0fea 0x15e44038a1b0746))) (q (q (w 0x205c0fa871b0cae 0x199c37e86bd0a82 0x1d3432f873f0e92 0x181c3a986630d1e) (w 0x195e17282c887cf 0x156431a83390595 0x24404682170442 0x1b4e16d82c88597)) (q (w 0x139427888270596 0xb2e40688130916 0x23c39dc3811009 0x1b24a1c3390122) (w 0x276c31a495392a6 0x20122f8c5ad0be2 0xb144a18a2b8616 0x1bf416580d30fea))))))) (q (q (q (q (q (q (w 0x181c3a486670d7a 0x12ea4a1c80d034a 0x4743fe8579017e 0x250c16d82e10442) (w 0xb2c06480d30fea 0x694048808f011a 0x199c37e86bd0c0a 0xb2e40686070e92)) (q (w 0x85c2bc8a2b0981 0x23416581c50436 0x181440b81a50122 0x5f408142cb87ce) (w 0x1a7402b81b5015e 0x76435186530cde 0x129411e82550fea 0x119c40585fb0bea))) (q (q (w 0xb6c4038a1b0746 0x64410d82170af2 0x2440468083038a 0x7d40d287af0ede) (w 0x1fd2057c541102e 0x286c40584a50cae 0x1b4c1108579100e 0x694048808d015e)) (q (w 0x1af42a088170e36 0x197c39f87490cce 0x1d4c331868f0e9a 0x2be1f388130c0e) (w 0x139434ec4670a51 0x156c2bc849d100e 0x24404682170442 0x17c2369c0c9034a)))) (q (q (q (w 0x194c337805702fa 0x33c19c806d0cf6 0x16d43fa8827058a 0x17d425285b30b62) (w 0x286c1d184671016 0x15043d7876f0106 0x1c4c3a486670d7a 0x181c3a6865f0e7e)) (q (w 0xf4c20240cf847a 0x17c6049808d0af2 0x1a94329c75d0ca9 0x6440ec80cb000a) (w 0x129406785b50fea 0x119c40585fb0bea 0x17c44038a1b0736 0xb2c05786d305b6))) (q (q (w 0x1c4c39f83e71026 0x1dbc303874d0cbe 0x205c0fa871b0f5e 0x85a057c5410732) (w 0x2bc3ff81e5145a 0x2440468a37103e 0x128c40b81a51036 0x33e2d08542815f)) (q (w 0x1c6c0678a35103d 0x882057c0af1036 0x2bc41185770c2a 0x24404684a3102e) (w 0xc0c40240af834a 0xf9e1488a228597 0x206c1f382cb0569 0x1fe40d887fd034a))))) (q (q (q (q (w 0xf9c15a42cb815e 0x2c44a344a39036 0x1ebc3b780830152 0x19561d385428be3) (w 0x694251466f8b46 0x2bc3fc81b10ffa 0x183449f82c68947 0x201c50d880a8d4b)) (q (w 0x1ffa369c4ad094a 0x154a49fc80505da 0xf6440b894383a2 0x643ff8397076e) (w 0x18041498295051e 0x1c9415d87b30ee6 0x28ae3fc87490cce 0xaea516c2db0c1d))) (q (q (w 0x11fc40d8a3587ce 0x284c24e4a378ffa 0x108c1c882bb051e 0x1642718a2b0992) (w 0x1cc03787b300ba 0x128c5168525034a 0x6c43fe82cb1046 0x203451b80af0ff2)) (q (w 0x2bc3fc81a50362 0x1684323881e9457 0x206c25388071436 0x28b61cc84749437) (w 0x1bcc50d88131456 0x6c44068a371016 0x1c6c05787f9034a 0x28dc40586f312be)))) (q (q (q (w 0x69405787f90362 0x28ae2a084749437 0x286c25286d31016 0x1b4e38d86f3101a) (w 0x17c250dc11b0575 0x19bc23a84770742 0xf9c0d28a1b0fea 0x6c43fe871b1016)) (q (w 0x2bc3fc81af034e 0xf9c15a881b0de6 0x6c43fe81a51036 0x1ffa1f3c0af0ff2) (w 0x7e440282ed0592 0x150a0fcc2db020a 0x34c49f45f18746 0x6c43fe80a503f2))) (q (q (w 0x1a3c3a486670d7a 0xb6c30687530cc6 0x1b4c05787f90946 0x206c51a82cb1046) (w 0x1fe40d887fd034a 0x2fc51a41f9815e 0x69440d81f90fea 0x1fe41f381b10ffa)) (q (w 0x16b42a840af815e 0xb2e175860e83f3 0x17ea057c9fd015d 0x119c2fa43e788ce) (w 0x198e21184ce8947 0x1d2c32e871b0a89 0x7a42b546d38c16 0x27f60f4856e927f)))))) (q (q (q (q (q (w 0x151250dc63d1009 0x5742964a35940a 0x2816502897482bb 0x1ada51bc2fd05a9) (w 0x139c29446b793be 0xaa251dc4671473 0x34c059848b0d6e 0x199c37e848a8d6f)) (q (w 0x28fe069848a947b 0x11da520c6231001 0x277c3a44a43934a 0x291e0d88546948b) (w 0x290a4e2c9c50e99 0x286c2914a49814a 0x14c6039806f0a62 0x1ecc3b9853712dd))) (q (q (w 0xe4c1c7840492df 0x4c00a853e9497 0x293e0ea8550949b 0x290a528c0e90249) (w 0xbdc0924a538166 0x1d3c3944a5581d2 0x203a52cc76714af 0x209c29885050c36)) (q (w 0x296e0e885508a0b 0xaaa52ec57f0ff2 0x12ac30b4a5f8166 0x15d4255840894c3) (w 0x298e049808d07a6 0x1a744e2c9c50c0d 0xe5c096860294cb 0x1ecc3b9853507a6)))) (q (q (q (w 0xf0c4c0806c94cf 0x153c12c8343070a 0x205c2db862d0aa2 0x14a41cc846314ce) (w 0x1d8c379871308ea 0x199c32e865f0e4a 0x20c3a4874b0e9a 0x186440d84850f5e)) (q (w 0x2994403861d1002 0x25dc37849818c0e 0x29423b854f14cf 0x4b430189490146) (w 0x1dcc1db84930796 0x299c23a4a698f66 0x10241cc8a5d14cf 0x24c0468a690806))) (q (q (w 0x16dc53188170956 0x206c4058a63102e 0x209c30e88010c32 0x1974379895694bb) (w 0x1c4634e871114d3 0x26044118a5d100e 0x2606413880b09ca 0x167c3018297046d)) (q (w 0x1c402d80170a76 0x14f417e81ee94bb 0xa5c30182d305b2 0x18b430e83391002) (w 0x153c394865f0ece 0xecc20183b70926 0x16dc30c881b14ba 0x12ac53188170bd2))))) (q (q (q (q (w 0x1c43d9805d0ee6 0x1394049808d00e6 0xb6217ec8270bd6 0x200420182970922) (w 0xecc30e8339076e 0x2974316854f038a 0x205c2f485b70aa2 0x1cc038805d0ee6)) (q (w 0x209c2728093011a 0x1874400465f8bd6 0x197c29a8603052e 0x1d8c30c881b104e) (w 0x181c3a486670e4a 0x1c4440382fd1046 0x26043ff84e51016 0x16427184c90996))) (q (q (w 0x14c4282881300ba 0x192440242fd904e 0xbf617e8505903e 0xbf4285850f09c5) (w 0xbf602e80590a62 0x120a285c1b10a89 0x2fc18b45318732 0x3a450343118622)) (q (w 0x14c605285308cbf 0x160a388c5af0a9d 0x1364290476387a6 0xbf4039806f09a6) (w 0x277c38742fd9436 0x16462c882388e1f 0x1dcc4b789490bc9 0x260603980710f66)))) (q (q (q (w 0x107c4a58327099d 0x281e06482c6864f 0xe941cb83cd100d 0xcb426680cf0732) (w 0xc9c40d85e50472 0x182c3a5865d0e36 0x1c402d84d31016 0x180440f82fd00e6)) (q (w 0xa743d98773025a 0x1ff414b87ff05c2 0xeb42c0465d8522 0xedc3fc83970436) (w 0x70c2a8854f03a2 0x244046805b0ee6 0x1d243338725102e 0x164c2e981f30c12))) (q (q (w 0x138c09d832d0472 0x17402d80590cba 0x18d42d6807100de 0x1dcc096860105fa) (w 0xb8414f829d0f66 0xa443fe82970ffe 0x180a02ec63b1046 0x180a32ec1371302)) (q (w 0x197409d80130b22 0x18d402e83290656 0x1c4037805b00b2 0x16842a2405d85fa) (w 0x172057c0af0b23 0xc9c096405d8c72 0x17631b805c8cbb 0x198a333c403100d)))))))) (q (q (q (q (q (q (q (w 0x1c52331c015026e 0x1d4c29787158e2e 0x1741a788048e4b 0x186c41349819482) (w 0x1cac2a749819302 0x290624487010e86 0x4724c0c981101d 0x266c3034a5d8192)) (q (w 0x298e33f806c9337 0x29ae16389630589 0x1d2a057c0af1035 0x11d2534c60714d2) (w 0x27dc23a49a5934a 0x4b411b49f78c0e 0x29be3a1874094db 0x180a538c9610e01))) (q (q (w 0x27c1954a739292 0x29de0798a1314eb 0x29e623383a507d1 0x205c1e98a7b900e) (w 0x1b8c24a83b713a2 0x181c3a887430e56 0x134440984d31016 0x286c41382fd1302)) (q (w 0x29fe185838094fb 0x541ec80f30939 0x283420f80189503 0x127407782970532) (w 0x206a542c6031507 0xa5c54188010c42 0x1274077896f0c06 0x1dcc3d984c307a6)))) (q (q (q (w 0x29f430282fd00de 0x4e24b7c98109a2 0x1bc02c82970536 0x1dcc3d989909507) (w 0x181c4c983e89323 0x119c1db8a87874a 0x12b40748807093a 0x202c53e82fd12de)) (q (w 0x25be4c084d11026 0x16dc50dca1b104d 0x2a2640b83b70a9e 0x12740778949015d) (w 0x2a263b987b31512 0x2a12545c9910c05 0x2a1603787730f66 0x206c30182971445))) (q (q (w 0x1d0c3958a89150a 0x1d2c3b0871b0ea2 0x260453e896f0c0e 0x119c5434a2385fa) (w 0xedc1e58a85900e 0x1cac5448a231516 0x1d443b087430e36 0xbf44b786070e96)) (q (w 0x1344409880b14fa 0xabc189496f9302 0x209c10f821b0c7a 0x7140e885b70ff2) (w 0x24404685530a9e 0xf7c25683f30ffe 0xedc30287b300e6 0xf2c53d42af902e))))) (q (q (q (q (w 0x1b8c3958603055e 0x29f430387510e86 0x260426888131016 0x2a12157c3b712de) (w 0x202c1db82af07a6 0xabe4c084d11026 0xb84163833f1435 0x6440082930ffa)) (q (w 0x288e3b987b3025a 0x288c506841f015d 0x127406480a100de 0xce439d40a18ffe) (w 0xa443fe82e1058e 0x1d9438d86bd0142 0x181c3a587490ec2 0x1bc3d98a13022a))) (q (q (w 0x1ffc53e8091011e 0x260424e80c912de 0x286157860305fa 0x4dc26785950661) (w 0x1864400881b1292 0x18043b987b30c3a 0x205c4e18a0c855f 0x16b405785350b1e)) (q (w 0xabc413863500ba 0x1d8438d82fd00de 0x1d443a1872b0e96 0x29f44c080a10c0e) (w 0xabe2ca832e80bb 0x27c31e84cf06d2 0x260417e807100de 0x1dcc3d989490c02)))) (q (q (q (w 0xacc4f483688e77 0x87c10d863d0626 0x12b41f981d10ff2 0x12741db83df0aa6) (w 0x23403780730e76 0x18144c082fd0122 0x1dcc4a486010ffe 0x14d40f988170a76)) (q (w 0xace29e87b300e2 0xdc409b82af099d 0x1dcc3d989490566 0x180417e807100de) (w 0x181c3a887430e56 0x29f44c0896f0142 0x1d8438d80af00ba 0x134c53e86070e96))) (q (q (w 0x17640685051302 0x166420f81a114d9 0x1afa050c6030b2e 0x2ec15b42af8d9a) (w 0x141625089308567 0x133a35fc74f0dc1 0xe4426746e18b2a 0x1fe632288048e77)) (q (w 0x264202ec05d1046 0x1c7239dca830e76 0xa5c301471d8e9e 0x1bd63a786f49003) (w 0x2341db83bd0ccd 0x7142a946678126 0xfa436f8474901b 0x1b7e23383bd074a)))))) (q (q (q (q (q (w 0x27ba40dca710911 0x1d241cc87650cce 0x24c6278860713ee 0x4e44b7c35f05b1) (w 0xe443ff84cf0e76 0x7140648963002a 0x26142a9848d07c2 0x201c39586fd0806)) (q (w 0xe843a187650cce 0x1d443a48399074a 0x1dbc039860713ee 0x20c03780590f66) (w 0x12143d78093011a 0x32424640598a96 0x24c402c882680df 0x198423a40599016))) (q (q (w 0xc2c324858280e7 0x1bcc23b80a5023a 0xe640648761080a 0x181c4fb848b0e96) (w 0x23431e882709e2 0x152c4058093011e 0x204c02c84bb097a 0x121426882fd1046)) (q (w 0x260426987f900ba 0x208c49c83b7100a 0x1cd434646618ff2 0x13cc03680db0d02) (w 0x122412d8963012e 0x153c4c28553091a 0x1bcc39586fd08ee 0xe843b087430eca)))) (q (q (q (w 0x27dc3a587510e92 0x12f407d86610c0e 0x1ebc041876f00b2 0x1344409882305fa) (w 0x134c40584850ff2 0x28202cc05d1302 0x207c05785350ba6 0x16c3b987b30c72)) (q (w 0x26043fc882300e2 0x1d1c349817e80b7 0x5540a183c50db6 0x122c294852b087a) (w 0x3ec3d780830912 0x47c1db806e80e3 0x13c4413805b0806 0x1bf423b80a500e2))) (q (q (w 0x201c38d86f30e26 0xe843b0874f0eca 0x1d343a48399074a 0x23430389f70e96) (w 0x204c4118093011e 0x134c40587f909a2 0x16e40b805d1302 0xedc24484f11435)) (q (w 0x1d9440384030dfa 0x1d241cc83a5097a 0x23430389f700b6 0x134c40584850126) (w 0x2604268881300ba 0x16602c87f91046 0x19ea02dc38d0845 0x188444f405d8eb2))))) (q (q (q (q (w 0x1c63e5808080df 0x6c4041c3a500e5 0x225c4ab8894811b 0x9c01584828143) (w 0x36e01d89c6815f 0x1b9438b872d0a9d 0x21cc310886285fb 0x199e30f88848cc3)) (q (w 0x19ee1a980e505a5 0x14b4349c43d0911 0x136c26e46db89de 0x138426f806a89b7) (w 0x1b9629c893e89bb 0xef43038a45091d 0xdb403d836a8de7 0xdb60f282d086d7))) (q (q (w 0x1abc36bc7590dad 0x18f4455473b8786 0x1b402e86ae8edf 0x17433447af84f6) (w 0x9841c0466980da 0xa5c51782d08ff3 0x201e51e8748900b 0xb440f2880511a9)) (q (w 0x122a402c2f5052e 0x1d9437e881789e2 0x1934469881f8e92 0x23542db88d90192) (w 0x26cc168880503ca 0x1936303829705ea 0x18d2402c4e50915 0x1bf440281f983f2)))) (q (q (q (w 0x1d243a187650e56 0x26cc06486070ea2 0xb440f288d5038a 0x193446e82f5052e) (w 0x7e628b81f88c9b 0x235a37ec41b072d 0x79446a85c114e6 0xa5c16889b301de)) (q (w 0x15443e9878f05ea 0x78404081f911ba 0x26cc07887d31016 0xb440e281e511aa) (w 0x1d0c39582f5052e 0x193446786070ea2 0x193630d88d083f3 0x191446d48058a1a))) (q (q (w 0x9d410b41f983f2 0x100a411c5f7034a 0x192c469482788be 0x24fe32488d89263) (w 0x61a4c0c9370aa5 0x85a4c8c1610292 0x18d24e3c275038a 0x6944e349e98a1e)) (q (w 0x1cac2a285f70aa2 0x1d843a1871b0e82 0x252a4e3c74b0ea2 0x125428680810466) (w 0x2524301812d0796 0x186430d88d711a2 0x27be3e9880b0f1e 0x27ba506c3cb0929))))))) (q (q (q (q (q (q (w 0x233c07184ad01ce 0x24d24f7c63d11ba 0x235c4688a1b845e 0x202c3c786190c36) (w 0x1f4c0798169065a 0x28be14f8a749447 0x288e46e81f91446 0x288a51ec16314ed)) (q (w 0x185a4f7c63d13de 0x1acc13d4a238afe 0x1b5422f87470bf2 0xe641c283a90806) (w 0xedc10b81a50a8e 0x273c4e881c503ae 0x16a438d87410e56 0x271c3b087430b4e))) (q (q (w 0xf8c0fa874b0ea2 0x92449a46b38b6e 0x2dc194813b0d0a 0xb8443482911266) (w 0x18f446e86b30c12 0x20243c6880b11b2 0xdfc0c081f91102 0x4940a78a2311b6)) (q (w 0x1e3c25680490246 0x101c38d896a94db 0x26343a583b70ec2 0xa44194496b8c12) (w 0x25ac170886914e3 0x6540f981a504ce 0x15f410f8221038a 0xdfc51188db14da)))) (q (q (q (w 0x7e4440854b0fa6 0x233c2568049024a 0x26441c0496b93de 0x9240e14a238656) (w 0x2644148829d065a 0x29b610b83811446 0x2342539c2350651 0x201430d80810a22)) (q (w 0x1274402c7d31016 0xffc5368a758502 0x7141db8499094e 0x18f446e89cf13a2) (w 0x202c3c7857d11b2 0x18243a887430e56 0x7e4440883505ca 0x26dc31a44a791b6))) (q (q (w 0x8bc196495d92ba 0xa4414e89910386 0x235c3258a230702 0x8640d285450b42) (w 0xedc53a880b0f1e 0x1c6c4e789d1038a 0x1d0c395874b0ec2 0x20d417286090ea2)) (q (w 0x1b210cc1f91102 0x24fa376c4690dda 0x129c31e88dd0432 0x27bc467864511b6) (w 0x1b241a3421992d6 0xd1e2dc85bb00da 0x1254073844d0101 0x87c20481e30932))))) (q (q (q (q (w 0x15e41e984ad0092 0x1b262bc8a60894f 0x129c0fc8a3d0701 0x1f4c467821911aa) (w 0x78c402496b9016 0x288c300856b093a 0x129c4b5880b0c96 0x1f4c405863d11ba)) (q (w 0x86446a857907a6 0x113424a44a7919e 0x12407384090102 0x25ae3e9880b095a) (w 0x18042b581c50591 0x28bc07981690656 0x18243a487650d7a 0x236c4b5883505ca))) (q (q (w 0x22043e980c90d92 0x23542bc83d303f2 0x129c14088cf0432 0x2576317895c8d93) (w 0x12744ae880511b9 0x129c14086c912bb 0x86446a83d31016 0x257210cc7d3119e)) (q (w 0x1d9435e82c90192 0x1f4c40586090e92 0x1b264038606894f 0x192c46d88d309e2) (w 0x25ae31e88dc92bb 0xb9408349b792ba 0xfc024883501a6 0xefc4b1895c820f)))) (q (q (q (w 0x23744e889cf0782 0x20243c687d10c7a 0x15f446c857911aa 0x181c3a887430e56) (w 0x220410c857f11b6 0x17542b2495d83f2 0xf4430c88d70a6a 0x1f4c40581810102)) (q (w 0x20d4069865693df 0x273c46a81e313de 0x1af43a887430e56 0x71430387490eca) (w 0x87c31e88dd127e 0x1d4c38b868f020e 0x5dc32288db0c0e 0x7e444082190702))) (q (q (w 0x12441a410792ba 0x186c49a88d08433 0x202c3c7863d11ba 0x26da083c1070506) (w 0x674194468f81a6 0x12408e495d833e 0x27be0cb81c2936f 0x235c49a82330499)) (q (w 0x288e405878f0b42 0xe1413d84630e75 0x150c2fb85f50366 0x8cc194473b8a8a) (w 0x5a432e832a947b 0x201424e8a2f01e6 0x1cec2d088d71446 0x75c1db861b11a2)))))) (q (q (q (q (q (w 0x23744e789d10b6e 0x233c32588d30ede 0x1f4c40487d10f1e 0xdec18583e303ea) (w 0x1d043a587610e36 0x18243a887430e56 0x7e444082ff10d2 0x83c16d830d11b6)) (q (w 0x23642bc88d5020e 0x18ac403420f8afa 0x34c163863d11ba 0x1af41858835041e) (w 0x220430487490eca 0xb6c18688db03f2 0x944162420f820e 0xf4c4fa437b84a6))) (q (q (w 0x16dc2d888d511ae 0x252c096465d8b5a 0x168446b8a1b0652 0x23443e9880b0f1e) (w 0x1cec4e8476f8c36 0x15b430086aa8e77 0x23541e981e30ad6 0x20243e8824f0e76)) (q (w 0x233c32e83e303ea 0x273c0eb873a8d57 0xe540b484ce8e77 0x714517856b01e6) (w 0x23541e984a7093a 0x1dbc35588050e76 0x192c469861b11a2 0x1e3c31e88dd0cba)))) (q (q (q (w 0x7d43e988090fa2 0x1d8438d830b07c6 0x1d0c39587410e96 0xbfc43486090ea2) (w 0xc3446d81f91102 0x233c107810705b6 0xe563a386d4841f 0x24fa253c9e30651)) (q (w 0x253c358420f841e 0x83a32ec27b00ae 0x220418588350d1e 0x41e083830d03f2) (w 0x62107c6530009 0xcac11a830d8262 0x15c38586768ca7 0xc36186832a8cef))) (q (q (w 0x129c040812d0ca5 0x8242b783db07b2 0x14bc0bb83810502 0x119c3e9880b0f1e) (w 0x181c3a6874f0e26 0x191446d8107117a 0x16c446b85350b5a 0x2992104c5b711aa)) (q (w 0x824467865389e2 0x191446d8107117a 0x1a3e3b785f48413 0x1d443a187410412) (w 0x192c46984670c0e 0x41c45e863d11ba 0xc32104c64511b6 0x25743fc8081025a))))) (q (q (q (q (w 0x159c1ed83d902ee 0x235c29a85650a5e 0x16b42db85b111aa 0x1a3c3e9880b0f1e) (w 0x1d0c3a787410e26 0x119c30387510e9a 0x41c45e864b11a6 0x2374104864511b6)) (q (w 0x194c469412d8c7a 0x41c45e812d119e 0x18f446e864511b6 0x6ac0ec412d8c96) (w 0x3fc08082c90556 0x82c2b783b707da 0x235416d81f50fa2 0xb2407f83ec8203))) (q (q (w 0x159c2b281c5076e 0x19fc3a386a70202 0x14d4297817b00da 0x16f42d888d511ae) (w 0x1f442d685bf0b6e 0x1a3c23382db1012 0x1d8435c88d308ce 0x1d0c37187410e96)) (q (w 0x1d343a787130ea2 0x287c3a487650d7a 0xbfc434864b11b6 0xc2c41a81f91102) (w 0x191408388bd025a 0x96c162410192d6 0x40449f410784ba 0x4b622f852c8203)))) (q (q (q (w 0xca202ec05d00d9 0x186446b41f9845e 0x9760b6832a8413 0x49a186c7610e61) (w 0x1acc30346538092 0x20243c686850422 0xd24440834f11ba 0x236c080837306ee)) (q (w 0x233a108c8d50c8a 0x139427880c90936 0x1d9c35e862d058e 0x1acc3a7876507ee) (w 0xb84304874d0e92 0x20243c6821110d2 0xddc1a488810672 0x16dc32288db06e6))) (q (q (w 0x2354080834f11ba 0x252409b89ae8423 0x8bc278859d119e 0x1d9c49a841d0c5a) (w 0x23442d0874f11ae 0x181c30d89c70e9a 0xce43c7821107fe 0x202c1a5834d0102)) (q (w 0x191446d83730fa6 0x4041a788dd0b6e 0x84632588d311aa 0x233c1ffc3cf0929) (w 0x19fe31684e509e2 0x7141728219043d 0x1ca43a689cf0c12 0x127404f80f28433))))))))) (q (q (q (q (q (q (q (q (w 0x233c25683cf135e 0x186c27284f111a2 0x1864316867f11ae 0x84410c874f0ece) (w 0x20419c864b11a6 0x1f4c405834b069a 0x236c1bb83491102 0x23642db83730c8a)) (q (w 0x2354080834f11ba 0x86627b87ae8423 0x273c316824103ae 0x1cac3b385f90bea) (w 0x1d343a1874f0e82 0x16dc23386070ea2 0x236410888bd1262 0xce40fa88090fa2))) (q (q (w 0xd2c1a680810876 0xd3c46e87d31016 0x236c08083491102 0x84632488d50c8a) (w 0x165a33fc5350add 0x1074347c5350baa 0x186446888d70d4f 0xd2c1a680810c36)) (q (w 0xd3c46e87d31016 0x15ba080c1010422 0x11ac201421187b6 0x1aae0248124869f) (w 0x2852359c29706d9 0x10c402d46b98056 0x1af6047899080b7 0x6fa0e0c0290381)))) (q (q (q (w 0xa40e141bf8052 0xed601583b48387 0xeca1d8c02b0761 0xec0f743b38056) (w 0x7ce01d81f283df 0x6220f8c03b03e1 0x2441454189811e 0x3e601c80f88517)) (q (w 0x3da0f6c03b03d9 0xe407a40f78072 0x3ce01c80f281eb 0x61a36ac03d12e1) (w 0xdc0264187811e 0x636047818c809b 0x62a025c0370095 0x244146408f811e))) (q (q (w 0x24604882888317 0x312063c027018d 0x9c06140c5804e 0xa26049846e8187) (w 0xf7a049c09308e1 0xf41ee428d807a 0xf7e01e83e087bb 0x283a1f0c0391425)) (q (w 0xac1d7446f8056 0x11c612489ee875f 0x11a2023c01d008d 0x7402144698116) (w 0x7600e80448087 0xf12022c0230751 0xd41e343a9806a 0xf0e01a83c2878b))))) (q (q (q (q (w 0x6d20ecc03303b1 0x22413d41b58042 0x5fe043817e84f7 0x25ca06ec03101b9) (w 0xbdc33d43c7807a 0x1b8e2d789ea8cf7 0x294a38dc0111501 0xcc494472985d2)) (q (w 0x1cc601889628e57 0x121a3c5b7068d 0x19d402b40058cb2 0x19ce33980568cb3) (w 0x1b202bc67900ad 0x1a0c03646758d02 0x266344809880db 0x64a33cc6970325))) (q (q (w 0x1a640c946818d36 0xe2636783888327 0x1892341c75f0c49 0x1d6c31246898eae) (w 0x1a5e38b87028c4b 0x2621c4c7170711 0x1b3434040998d9a 0x19e63b286788d03)) (q (w 0x1a8a0c9c7610325 0x1d6435646998eb2 0x1a263ac86888d37 0x1ba234fc75d0d3d) (w 0x1d7431246a38eba 0x19b63a3866c8c4b 0x1a82345c7470d15 0x1d1c00246a18e8e)))) (q (q (q (w 0x196639a8658800b 0x1b233ac7350ce9 0x1b2c02b406d8e16 0xe601c801880af) (w 0x6203cc0790031 0xb400c46ad8ed2 0xde01b8018805b 0x6201dc03b0031)) (q (w 0x1d400c403d807a 0x1de03b801880eb 0x62365c7b10031 0x1f6c00c46cd8f66) (w 0x1ba63e380188d9f 0x62381c7bb0031 0x1edc00c470b8fc6 0x1cd63df80188e2f))) (q (q (w 0x6239dc7cf0031 0x1fcc00c47418fce 0x1d1e3f780188e87 0x623a6c7df0031) (w 0x1f2c00c474f8f86 0x1d663e980188eaf 0x623adc7d70031 0x3404040198fd6)) (q (w 0x3e0078080801b 0x202008c0110101 0xbc02340818eda 0x10e0178042808f) (w 0x11a00ec02f0039 0x2140214047810a 0x76042801c8087 0x12a026c0250099)))))) (q (q (q (q (q (w 0xa4238404b804a 0x1ab600d86ac88e3 0xda016c76b0059 0x1dc43654037804a) (w 0x1b363b986cc8d97 0x26d2040c7730101 0x1e54367475d8692 0x1ba63c186e88d9f)) (q (w 0x1c2a381c7770e05 0x1dd438b470b8f3a 0x1cd63bd87348e2f 0x1d0239dc78b0e75) (w 0x1eb43a147418f42 0x1d1e3d487468e87 0x1d3a3a6c7990e99 0x1e1c3ab474f8efe))) (q (q (w 0x1d663c787588eaf 0x623adc7910eb5 0x6bc2a240198f4a 0x1d8620f83968ebf) (w 0x21fc14c829b0e75 0xf401d856e8ecb 0xa401382bc8ed3 0xe401d82d68edb)) (q (w 0xfcc2c4476f8542 0xb4a3b9c5670ade 0xa54301478d81de 0x180c0cd82b48f2b) (w 0x14dc2b247a18526 0x1ec629d86028f5f 0x146a3d9c5fd0b2d 0x180a28dc51f00fa)))) (q (q (q (w 0x148a28fc53d0526 0x250c44847b780f6 0x14823ddc85f1212 0xcfc43e47bf80f6) (w 0xf401c84988f87 0x1f2e22985968f8f 0x15ba3e7c2350b31 0xb8c41441e783ce)) (q (w 0xbac41647d385ca 0x123a3e9c7d3108e 0x30415b47d781a6 0x119423189528fb7) (w 0x113422b84088fbf 0x145c28c80108fc7 0x1fae114859a8fcf 0x240447584e711ed))) (q (q (w 0x13ac27888de8fdf 0x23b427d88e08fe7 0x226a3f7c7ef0fe6 0x211a3fcc61d0c36) (w 0x2182402c84505c2 0x201640282e305ce 0xb9c43248078c12 0x139c43548099096)) (q (w 0xe9c23a480b90da 0x24c632c86949253 0x1a2c531493f82fe 0x250e31188f68d17) (w 0x16943af49498c3a 0x3400786ce929f 0x14b2407c80f0022 0xfb24b1c08b010e))))) (q (q (q (q (w 0xb9c304496b88ce 0x25ce30082d292e3 0x1a7213bc2770bf1 0x231a387c4890e1e) (w 0x1b424c8c90b08ce 0x6b415346d78dae 0x3a416941ad8666 0x1b4602e86d08667)) (q (w 0x26d60e781cb124d 0x125a4e3c17f0a5d 0x27be25289e381d2 0x27042a385310555) (w 0x283e0d88531937e 0x6b2509c8090c11 0x6c42a441ad85ce 0x286e0d889a6942b))) (q (q (w 0x288e2d384650be9 0xea529c04107dd 0xaa2530c011001a 0x1662536c335016a) (w 0x22ca53ac53d045a 0x1a2c06e4a778b6e 0x11d2345c2c7020e 0x2b4521439d873a)) (q (w 0x28841d3847a94f7 0x96c0fe4a7d80ba 0x224100425b84aa 0xf6c5304085810a) (w 0xf4c24c4a8183d2 0x14345304a83895a 0x7a654081e9093a 0x83a1f5c3a507d5)))) (q (q (q (w 0xe9c1d08a210156 0x1744928a4308ea 0x21cc2d888749503 0x21d42db8870950b) (w 0x2a2630e8878950f 0xab2545c4450911 0x5fc36d4a8d815a 0x6b64bd81ac951f)) (q (w 0x1df24bdc0e90245 0x3c3a3401f803e 0x2a4600787028efb 0x2a4e46a85b711b1) (w 0x34008800f0e69 0x7444a047fd8ffa 0x271e3ef89c6952b 0x29b20d6c2e70359))) (q (q (w 0x2a5e173860b12ca 0x223219ac3351465 0x9ea519c87d0c92 0x119c2fa85f90482) (w 0xcc0d881fe9533 0x19d434a4a9b805e 0x14f43014a9d82fe 0x1a92550c299153f)) (q (w 0x119449846a58192 0x14ac294815502fe 0x24c605a847682ff 0x2a8e1c583f10761) (w 0x22d2225c44b0511 0xa643ab4aa58b42 0x53c0c44aa78536 0x1f7a554c123024a))))))) (q (q (q (q (q (q (w 0x119c42647df8116 0x2aae2698948909b 0x2ab6232842d0be9 0x2abe29481570a5d) (w 0x8040e385f3138e 0x1434a801d0cf2 0x244c33986590cda 0x151c324842d0742)) (q (w 0x2cc05689750a8a 0x286c155831f1176 0x270435487150362 0x1d4c0d68a97137e) (w 0x25c43a587510e92 0x24541738aab11ba 0x20943f887ab1202 0x22ea00ec61d10be))) (q (q (w 0x187400e81ad8c8a 0xe3421883b0803b 0x8060e58550838f 0x2a22218c4ad13c5) (w 0xde416b401d803a 0xe9c2d38a148be7 0x15e02b86ee8cf3 0x1a5601a80310919)) (q (w 0x1bbe0c284a914a9 0x17e2042c1b10109 0x17d2044c08b0112 0x6c42c849c794de) (w 0xe4422883dc942b 0x287c4b282a89437 0x26c06149658166 0x2a260c2812694ab)))) (q (q (q (w 0x2a5e00780110071 0xb22555c6010b2d 0x2492558c2c704b2 0x2ad62218ab382be) (w 0x2ade29b85390e81 0x18d255cc16901e5 0x1a1255dc5170bba 0x254455a4abd8602)) (q (w 0x6ac2634ab5806a 0x3c006874c898f 0x4a444e48139026 0x2afe1af83288253) (w 0x182239ec9bf0e79 0xf7a560c5f51332 0x187c4874ac38716 0xefc1e08926958b))) (q (q (w 0x2b2605f82b6958f 0xda2565c1b30a89 0x39408e4acd82d6 0x2b3e01380250302) (w 0xa5c568c61d0f05 0xe844a34ad38f5a 0x6ac05a8ad5874e 0x1eb256bc7970366)) (q (w 0x112c2054ad98c3a 0x186c367444b880e 0x19143c34adb89a6 0x9c012897a95bb) (w 0x2b7e31e87ac92f7 0x87411082610515 0x2b8603080250052 0x1e42571cad10f59))))) (q (q (q (q (w 0xa1c1104ae58916 0x1b3c275879895cf 0x2400384d309b2 0x5b41964ae98016) (w 0x6c43694aeb82e6 0x2bbe1e9879c95db 0x2b9e012802915cd 0x1c56e860b0e8d)) (q (w 0x14ba578c00b0012 0x150423d4af382fa 0x8cc2cc4af58556 0x2be6324878695ef) (w 0x12b408f837d0245 0x35c065875b0eea 0x2c00480070192 0x1db21bec027004a))) (q (q (w 0x2bee3bd87750602 0x193c52180ad0152 0x1d1c3138af90a4a 0x2c004800715ba) (w 0x12841be8ae495fb 0x2bc574869d0e76 0x277c38a8afd0eb2 0x6457887490ea6)) (q (w 0x193c0058009000e 0x2b743138af90a4a 0xb843b6877a86fb 0x1d1c1be8afd85b6) (w 0x2c004800715ba 0x12a6254849686fb 0x1e1c1be864b0f31 0x2bfe31e878686fb)))) (q (q (q (w 0xdf61be8b018f5a 0x2c0e0f0835105ad 0x2c163c584670a5d 0x241be8ad30e9d) (w 0xdf631e80070016 0x1e1a569ca3b0f21 0x5dc295437d86fa 0x2b7457e8746960f)) (q (w 0x2bf60058009000e 0x18c22984c90841 0xe844934b098016 0x2c362318a809617) (w 0x122423a83850751 0x134c3c8897f0f1e 0x1b3c2a5851114c6 0x17a404083410686))) (q (q (w 0x116c135862d0c36 0x165c2ce84630b5a 0x1e6458485290d3a 0x18643a087570c96) (w 0x1dac2728aff0f5a 0x2be400c86010ee2 0x277c4ce874b133e 0x2bc43a987150e92)) (q (w 0x2c004800715fa 0x118c05a8a9c95ff 0x14a42958a430e52 0x134426987990f1e) (w 0x2be400c87710ed6 0x2bf457887530e2a 0x240038add0e8e 0x186c31586cf0016)))))) (q (q (q (q (q (w 0xa4439a83430682 0x24003833f0dd2 0x125a580cb010016 0x1ca439a4b09895a) (w 0x1294569878a961f 0x1b3c0be8775096a 0x2bc26c84d30f32 0x640a184770eb2)) (q (w 0x1c543a5899f15f2 0x1c57e8af10ea6 0x1cea569c00b0012 0x139c233875b0942) (w 0x1e64367852b0a5e 0x6405784d909a6 0x2bc43a9871515f2 0x2c004800715fa))) (q (q (w 0x2d40588afa9623 0xf4c020878a95f7 0x34c3ad849d0212 0x1c0c38b81d10f3a) (w 0x1dec3b682ff0602 0x2c443c78afb0552 0x26ec3a589c115a6 0x3241628aff0ea6)) (q (w 0x1d2449e8b01058e 0x1c3ab8afd15e2 0x1e3a569c0090016 0x2c143cc4afb88ee) (w 0x51c5888afa960b 0x1d2c4cf8ad3028a 0x2c12569cafd15e2 0x6405784d9096a)))) (q (q (q (w 0x2bc43a9871515f2 0x2c004800715fa 0x61425b811e95f7 0x14aa582c027004a) (w 0x1cec582879909e2 0x2bec3c789f7074a 0x1eb406487530e2a 0xb1c06987750c7a)) (q (w 0x2bc43a4893d1602 0x1d5c56e874715fa 0x2bee004800b000e 0x13fe2de84ff0c59) (w 0x4740e6830b0eed 0x9c0128177153a 0x1c3ab87710ed6 0x2c163ba80090016))) (q (q (w 0x18f43d684ff15f6 0x2be400c80d901a6 0xb1c06482c5133a 0x2bc43a4893d1602) (w 0x2c003875715fa 0x17e227fcad30012 0x1e2c33a846706f6 0x12a4256868d0f32)) (q (w 0x1dac3ba80dd0d16 0xdf457c80190ee2 0x1d6c24b875114de 0x2c0416380c909fe) (w 0x2bf45788749127a 0x2bfc0058009000e 0x153c57784c281bb 0x1d444b0862d15d2))))) (q (q (q (q (w 0x12741db8497133a 0x32457f84ff0eb6 0x1d2449e8b01058e 0x1c56e8afd15e2) (w 0x14b21bec00b0012 0x1e2c261846715d2 0xdf42db879d07a6 0x1c5457c80190f32)) (q (w 0x1d6c24b849d0ea6 0x2c0416380c909fe 0x2bf45788749127a 0x2c004800715ba) (w 0x1d5c07d864b15fe 0x19d60058009000e 0x372346c5bd13ad 0x1e2c346846702ba))) (q (q (w 0x1dd425484ad0f32 0x267457c80190cea 0x1d6c24b87530e2a 0x2c0416380c909fe) (w 0x2bf45788749127a 0x2bfc0058009000e 0xf4c4b5878a81bb 0x3fc1be85b70f3a)) (q (w 0x1e643468b0501f6 0x1d444fd8af90032 0xedc56982c5133a 0x18f43d680dd02aa) (w 0x32427f875b093a 0x2c041638aff0eae 0x2bf45788749127a 0x192c0058009000e)))) (q (q (q (w 0x2c00480070eae 0x3fe174896481bb 0x1d5c0aac63d15b1 0x3743a782970f06) (w 0x3760058009000e 0x57606480e915c9 0xaea132c2650121 0xdf606e80270052)) (q (w 0xb8c254c9b10c11 0xdf43bd44ff83a2 0x19d606c848a86fb 0x103a3b5c3c10a9d) (w 0x18f45714387870e 0x9c0128a88881f 0x180c29a858092cb 0x9c0128127095a))) (q (q (w 0xf3c201496b81ba 0x14bc22f84670e76 0x644b581770222 0xa1c07c82390102) (w 0x87410b816904be 0xce40e2832b0652 0xa406482c70592 0x940058009000e)) (q (w 0x181406e80610056 0x1e64207877f05c2 0x1d2449e830b0c96 0x11724b5c7530e2a) (w 0x156c3c5809313ba 0x7cc20e85790baa 0x4ec13382390102 0xb1419c832b0652)))))))) (q (q (q (q (q (q (q (w 0xa410b8221038a 0x18402f802500c6 0x1e64207877f01ba 0x2400386490032) (w 0x1a3c0f940638016 0x1cc4245455b8012 0x12b43c884f1077e 0x16042db89cf0a9e)) (q (w 0x156c10e868f0e16 0x20409d843b083a 0xa0419583290472 0x5dc0c0806306ea) (w 0x1c544b5811d0246 0x1d4c4b0893d13be 0x6c01487510e92 0x18402f8027004a))) (q (q (w 0xb8430280dd0ee2 0x192c3cc840f0efe 0x192400c863d0f5a 0x2c00480070616) (w 0x17e3bf82e10c12 0x18e19b86590d85 0x2c3948adb0eb1 0x1c5c1bac0070012)) (q (w 0x2c004800700be 0x123202fc63d0f5a 0xc2c4b2455b948a 0x19dc21685468d1f) (w 0x6c12283370d8a 0xaac15381470ee2 0x1d2c4df89c115da 0xc6c0d882e10c12)))) (q (q (q (w 0x24003805f0e06 0x17e207877f0016 0xdf23bfc1ed0add 0x19143d4405f80be) (w 0x139c51f405f80be 0x26c626986ce92d7 0x275e11983610661 0x2624eec27106dd)) (q (w 0x119c2fc4a89815a 0x17e02f878695a7 0x1232572c3550f59 0x12ec1de818514ba) (w 0x9c0128791097e 0x9b40f741858f16 0x29761af8634897f 0x2ba617b80e91365))) (q (q (w 0x18d2577c5fd0c69 0x165a578c5d90a26 0x12dc4b24afb88b6 0x259425b818495fb) (w 0x61602f80250dde 0x1c5c377c2e906f9 0x2c0048007030a 0x616302847305b6)) (q (w 0x1e1a3bdc2b90ef5 0xd245714185830a 0x1e1c02f8ae386aa 0x1c0c173837c95ff) (w 0x6143ce8aff06da 0x3740058009000e 0x1d244ef82db00be 0x17c06e82d2830b))))) (q (q (q (q (w 0x1e442788ade86fb 0x17c1be80e902ba 0x277c16d805f15c6 0x1e6437787750e92) (w 0x5763038787030a 0x6457089cf15c9 0x17c0058009000e 0x94014821d038a)) (q (w 0x10742e68596830b 0x1bbe322875686fb 0x1c005815d0f52 0xd24568415d8012) (w 0x1ba2570c7ad00be 0x1a3a572c61d0692 0x203410e468f8966 0x1e2c2c08791077a))) (q (q (w 0x9401484b5094a 0x2b8c1b6480d8a96 0xb9c3bb805f01ba 0x2b743a3876d0e6a) (w 0xb6c0058009000e 0xdfc40681269603 0x20360138025050e 0xef429788270e75)) (q (w 0x49c4bd81770f22 0x1e6402f802b004e 0xedc3a987150d1e 0x203410b81c50aa6) (w 0x9401482e90eea 0x1db439a82e70eee 0x181c3a8896105b6 0x2b743a38b010e16)))) (q (q (q (w 0x24003815d0eb2 0xef43c8402b8016 0xac25a84a50f16 0x203410b81c50aa6) (w 0x1c2c303875112c2 0x1ddc01280291602 0x1cd4174877505ce 0x2b743a382db0eda)) (q (w 0x24003815d0eb2 0x122a015c7870016 0x205c3c8415d89ce 0x13ee27d848a8d1f) (w 0x1cd2406c45f0809 0x1d2c4df876d0a16 0x24003802b0c1e 0x55419b48278016))) (q (q (w 0x6c32c86c3054e 0x2400587350ee2 0x51c153401b800e 0x2439a801b0556) (w 0x151a00dc0070016 0x16a400d41558736 0x1cd40d888270b4e 0x2400380190eda)) (q (w 0x1d2c4e087870016 0x6e57c802b0c1e 0x3c404085170c69 0x1544169875b0b5a) (w 0x26340c287ad077a 0x7143858019139e 0x8740f081e515ce 0x1d444b0801b0eee)))))) (q (q (q (q (q (w 0x2400380290c1e 0x17c06e80250016 0x6e3c587870056 0x6e00d8add0f51) (w 0xb4c3c1835515b1 0x17c06e81859366 0x103c3c346598f0e 0x18fc2ac8580881f)) (q (w 0x1d7420745598c6a 0x17c32c80f502d2 0x26c207ac0070f0e 0x1c004800b09f6) (w 0x17c1aa8558881f 0x2040f5879c89f7 0x17c27285130de6 0x1c3a3878b09f6))) (q (q (w 0x2592040c00b0012 0x20436744b38966 0x1eb41aa82d102ba 0x1d244ef80dd081e) (w 0x1e44015801b0c1e 0x240038add0e8e 0x1e6402f8acf0016 0x2063c380f50966)) (q (w 0x37404080c90309 0xb42040c78700be 0x3d602f80dd0ab2 0x13ac34e86490f49) (w 0x3d43d684d30d9e 0x17c06e82d30922 0x2c00380090f16 0x2b8c057849f0f32)))) (q (q (q (w 0x1c543c3805f0102 0x2b743a3860f0ea6 0x6c0058009000e 0x267c518401b8056) (w 0xe94015860f0e96 0x37401380290ef6 0xb4c07487170053 0x1d1c02f80dd15fe)) (q (w 0x2c004800715ba 0x2063c5801b0f1e 0x2b7a057c64b0f0d 0x1dd409180c9102e) (w 0x2bc3cc84bb0052 0x6c3c780810f22 0x1d1c307874913be 0x24003878b15ba))) (q (q (w 0xac01380250016 0x3a4347401b8f0e 0x1eb457082d30192 0x1e643c3805f01ba) (w 0x6c3c3863d15fa 0x7944e7870a8037 0xe0432480910032 0x99c0e280af0d7a)) (q (w 0xd243ae832905a2 0x258402f80dd00c2 0x1d244ef801b0ea2 0xac31e87ad0c16) (w 0x1c3c386450e8e 0x1eb4568800b0012 0xb6200dc7870c7a 0xdd43d6402581e2))))) (q (q (q (q (w 0x1d1c39a87170c7a 0x1c17c82ed05ee 0x6c02f800b0012 0x13f424540078f0e) (w 0x4b4201400981a2 0x6e27384888017 0x6c44d14027877a 0x14d42eb8af68053)) (q (w 0x17e17a82d68057 0x18617a83490d65 0x2060d781a7128d 0x96c2a840af8a8a) (w 0x9044a840d1839e 0x3764da892503fa 0x3d624684430915 0x20405780d101b9))) (q (q (w 0x14d42e58568815f 0xe9c1d084c681bb 0x6162788528825b 0x1c2a12dc61d0dd1) (w 0xbe62d685b70ed2 0x15ba1bac61d0e85 0x2aca207c5350ba6 0xb844d34443887e)) (q (w 0x127e1718a428923 0x12ce0a88adb0189 0xca449a82490575 0x1b34259814d0276) (w 0x1c148893300ea 0xc041b9861d0dd2 0x1c0a259c63d0e86 0x134c0de8759093e)))) (q (q (q (w 0x1b3430d86cf126a 0x1a1415b80a5000e 0x1d0c32287470522 0xbe224fc4b30c7a) (w 0x92411b42f9800e 0x120423f84028977 0x96a263c15109c6 0x18f43a1874f093e)) (q (w 0x127c57282d6893f 0xe431e87430966 0x1ba224fc0070076 0x19243ab437586ea) (w 0x13ee25a811e8967 0x1d3c14b863d06e9 0x13ec38b8a3f0eae 0x14ac39d8177098e))) (q (q (w 0xf401b84e70d3a 0xa2426986cf0072 0x1d244ef807909be 0x1d3430387530e2a) (w 0x1d1c259801909b2 0x1cea1bac0070dde 0x12744be84e50d3a 0x1d4c38a83750eb6)) (q (w 0x1d3437787470c0e 0xf4259801909b2 0x1d421bac0070072 0x2b5c23b44b3938e) (w 0x1ae003806a89f7 0x136a27ec0071269 0x1c26e44db800e 0x1566003876889bb))))))) (q (q (q (q (w 0x1f1a01ec0070079 0x1c01d4569800e 0x1e600380788077 0xe22e5c0070edd) (w 0x1c03a4039800e 0x1de003807680eb 0x29820f4c00703d1 0x1c54b463f800e)) (q (w 0x19661c28488800f 0x1c5a347c4650309 0x1fd40078011001a 0x18244b380ce8d67) (w 0x8c01085488d87 0x34008874e8a93 0x159a366c7ff001e 0x52409d46ef83c6))) (q (q (w 0x1cd61488ac88de7 0x1da618383090095 0x1db614e829f0e9d 0x31239cc65b0e71) (w 0x5441d7876f802a 0xb5425f82d2875f 0xe4c1c885968ee3 0x2b0c205477587be)) (q (w 0x26c07c47778812 0x18b23bdc127024a 0x7b23c1c3410b7e 0xe3c1d8478792ba) (w 0x17d439e85428f17 0xeca39ec467074a 0x15c234478f871e 0x4dc19740578286)))) (q (q (w 0x1e46100865088d3 0xb4a3ccc9870c0d 0xf7a3cec2d90416 0xe4c14647a58726) (w 0x1eb60bd852a8f53 0x25623e3c5a11469 0x111c2fa47f5927a 0x111c545443f887e)) (q (w 0xdb617a836c888f 0x1b723ffc97906dd 0xedc33f46dd93e2 0x209e503849c8cff) (w 0x70a49ac3910519 0x251e110821f032a 0x4aec5a91441 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,7600842271575050961040),(4,1540281106178498585),(5,7139943031338187502576794151403552),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,1540284404982276166),(14,1144037462735388731),(15,100063678734341),(18,7932955736241568268447),(19,12618036870511374032969),(20,544966344794513428),(21,129208119943343),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,11953868503918762827842),(35,145140367032329),(37,92369178460297),(38,109961364504713),(43,18610835009308336381578962550992797700),(44,145),(45,128656686538949),(46,14351918195407746891782),(47,7121298996997744017558),(48,1040437629345521833),(49,22971841336687916407193604),(53,112161730035856),(54,14942214005766452543494),(55,126456320319590),(56,927847088032825488),(57,5704810532),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,1541626550355567458638367574507524),(65,5704851492),(66,1333096279584350225),(68,202317723713553),(70,46734143561769),(71,1008911880453079192),(72,1080961229026328744),(73,1080987069898653896),(76,1950072933779144723),(80,1531340434961809466),(87,2194800032385321308686015562851482927395126465505192361988),(97,810733705035423890),(98,954848893111279762),(99,954862087519248530),(103,195720653922372),(104,108209781791902498289950756),(109,927846537807249552),(110,8892389116999288537254),(121,819742003801809042),(122,188022327468054),(123,963870386017198226),(124,963870386419851410),(127,544982288182976537),(128,954869236425367636),(131,1396176911138742319),(148,15033172026),(150,1724175668055445663579429754945540),(170,195717969240100),(174,1540284404982276118),(191,58488323967010290048089726279456260100),(194,1585336894333050960),(195,1008894837821505688),(196,1008911880453079196),(197,1080969475564863656),(198,1008911880453062808),(201,1878024136908111907),(214,17047691390),(218,10773132750418941878306),(223,94569275629730),(224,98967322140834),(225,98967590576290),(227,13624737989),(236,10847144907794660253730),(237,70124486727690471777525896),(243,8781690634857772081315),(244,4685778901167257960827671687643280),(246,819750800968704162),(247,1035923583082487970),(248,1035927981128999074),(249,1035927981531652258),(252,1058450378587521197),(256,1612349146650714147),(260,128657088569428),(263,14499438098204019703812),(264,8781690634858913194150),(268,21103462062049277020071906463400984582),(301,873800593164091519),(302,1004407183059075231),(306,1080995314088116392),(315,13577312605486631477289),(317,1369121227842879528),(324,1080987069898670284),(325,1080969475564880044),(326,1035941177416278210),(343,3547447),(345,959367887847833747),(357,206716306530329),(380,68311466874590560183525487),(382,180877045588038),(390,3416427),(392,74961259993875254596665493),(403,8670969634170376511667),(409,7932955736791659724953),(410,11363460092572981239833),(419,279808000370303285935342747654),(423,65289632134584929007206536),(437,1144019871287689398),(438,8523265061247782371497),(442,959373385271623826),(445,1396146674501820463),(446,1085496717980950735),(451,12175256455500821782597),(452,1932084926770348099),(458,3252549),(462,186922681606211),(468,12027736546106405347394),(471,954873085387014293),(472,112163609419970),(473,116561924366530),(474,116561924391109),(481,12027664488512367419458),(482,12027736550504854511682),(483,9408915964909761839248),(494,963883583378350274),(495,1035945575865442498),(496,819753549076562071),(499,13577312604388260913200),(501,1477227411921223688),(511,999917878962151625),(519,1148547113099509926),(536,999917328266616985),(543,1657386792527847503),(545,118478235568433871456436230),(547,188023938146383),(549,594281344819634415148780257416),(564,986391134678106259),(567,14228693186),(568,12080996517),(584,544968543952085028),(591,873804442729988242),(593,13577312605488510935113),(595,1071985916682657962),(596,544996034964029478),(600,84627943571731897357852680),(601,1697919189308506192),(605,837765199679496354),(607,1035932928931324066),(611,554663031731783739946193559688),(621,15100903568),(622,14295597200),(636,1540287703517159503),(637,841824918933614791095574642692),(638,14698250384),(639,544996034964021289),(642,1040453574143418569),(645,195720317935657),(653,1144037465621479638),(655,15772065955),(664,15385557452095024963620),(676,23891640325),(684,8781690634857503539346),(685,207263780880406),(692,972895730032459922),(712,195720653922340),(741,480378166082176798266108428434),(760,195720318132297),(761,7121271975399778427030),(786,1769983929903431738),(799,7600842276523591581840),(806,119860995547220),(808,14351864145614343290884),(809,65289410679062857581273236),(810,195720318197837),(811,11437526291493953937430),(812,1540282755446251587),(813,15089787958356128956422),(814,188181697009966716149051817988),(815,968391031162069145),(816,128655344173108),(817,70730351788226115544768659),(818,3547433),(819,119858982117430),(820,9777125665127778091014),(822,3252489),(823,195720251088973),(824,1540278906014588953),(825,14610163604140780027908),(826,1540282755446136863),(827,14942204997467551956996),(828,13134590733973505613865),(829,869295345343127705),(830,124807120502938),(831,1071985919433949255),(832,1950081730946039843),(833,1819523525804507194),(834,102816686710948),(835,227056533954630),(836,1751969531393949754),(837,3456766605433942619774236396733917710283571206),(838,14093884491595690663998),(839,12987079847173117632589),(841,1540282755446349903),(842,22951944199),(843,3514711),(844,3186983),(845,3186987),(846,1585329197751713865),(847,3219749),(848,3252517),(849,3219787),(850,680110068347633719),(851,129208120205519),(852,3481897),(853,65289410679062857581273238),(854,106663500726277),(857,927837191354384408),(859,232759024658444849163868217369),(860,14228742341),(861,3547445),(862,123156108107928),(863,3449161),(864,1747430194417074204),(865,544997684500004920),(868,66526762426390),(869,106663500726289),(870,927841590474686518),(871,981891382267494490),(872,11990734953972924284934),(873,66527701696548),(874,1076469725167599760),(875,2679109),(877,12988048112296238112800),(878,180875971715142),(879,4169428084752130941001),(880,8670992153819391287450),(881,13208377722364716834889),(882,1044962120432017571),(883,3187019),(884,873800593164091450),(886,2271830445472209030955562512285702),(887,8781695141208057569449),(889,981873240057274514),(890,3449173),(892,3514709),(894,8670987641972017627331),(895,3449175),(897,873790697559441448),(899,423386199433068564),(901,1035934577795940454),(903,4169401061505099178054),(904,1612350796187099206),(906,3514721),(907,873787398353469464),(909,69823657405494696363671704),(910,3449189),(911,1071984270166999079),(914,207264452050976),(916,66526158168089),(917,2089281327771555914135819929124868),(920,2089303614319446410256819423412228),(922,959369537316626585),(924,13540261456164526620678),(925,900826588974825544),(926,4169459615997507575881),(928,1053948976305422442),(929,1144020968852832382),(931,1116999371088609400),(934,1008912980031717472),(935,873798394140835894),(939,106665514123410),(940,954869784503271508),(941,963876983758012502),(942,106115422937242),(943,195720317870121),(944,8670987648569087393987),(945,74962256302719313584382120),(946,900826590115070006),(948,1121498024188706953),(949,1612349146651091023),(950,873801144262352950),(951,954870333856481429),(952,69520023853916902279889046),(953,614090803816416128959495078054),(954,8781708651456378814663),(955,574473699433001613256558190728),(957,534854781291855223646099546248),(958,614080526323379183558149144696),(959,589329282504743889796995547298),(961,14093884491595489140783),(963,7010605021207184343207),(965,124808261599429),(966,7932955736791659724947),(967,124808798503109),(968,7890743734137888493133911598088196),(970,15168086163),(971,186922681409555),(972,8120729636),(974,8597038522895112151190),(976,12349513891),(978,1035952723227951303),(980,1035952722691031239),(982,1585320401456848921),(983,1071984270166769859),(984,15772180658),(985,1085496718450770122),(987,9371954918370892693679),(989,108208232837426736717086790),(991,9371954918371161129135),(993,864791192536604731),(995,66528037658660),(997,1071985919098872015),(999,1071985919098577059),(1001,819747501359702073),(1003,12617996332615760011289),(1005,959367887847833757),(1006,15772475570),(1007,2292152470062705267505270049783812),(1009,8560293671679284551816),(1011,9408843898519362584720),(1013,1071985917487866029),(1015,1144037465285902431),(1017,981902375034560607),(1018,15237402452140289875993),(1020,14631256191),(1022,927840490963058740),(1023,5152348591502575220045060232167574),(1024,15168135351),(1026,819754099503210553),(1027,1693453527530406009),(1028,864790095776915513),(1029,8043744285420178628660),(1030,8560194582591139020881),(1031,981897980142665818),(1033,8265069193209423577184),(1035,1540300898059345942),(1037,197368646131782),(1039,1697926885017313302),(1041,7464382347161512546255984665657381),(1043,93699942342885263777660983),(1062,7379454296350136082472),(1163,864790092622274615),(1164,864791196093849657),(1165,7084369477304190967865),(1166,8560329690579088072873),(1167,972895730301067417),(1168,65288746528717261354745992),(1169,130857655902403),(1170,14462598659850004201478),(1171,1582191371073917402547305542893572),(1172,22817710157),(1173,17114595424),(1174,8338914723447854104771),(1175,8338914723448055431363),(1176,186922681409565),(1177,104466155479194),(1178,1035941177617612999),(1179,2941049),(1180,2809977),(1181,11437445230550160171049),(1182,3383607),(1183,188180185373013794954013704196),(1184,544969643530838054),(1185,139652607492155),(1186,855786745283059866),(1187,70124486750212318741995656),(1188,17047437371),(1189,129207314702506),(1190,1612350796187099174),(1191,195720250761257),(1192,14499483139698522718212),(1193,1582216129875072045039775274549252),(1194,15033172059),(1195,22817710153),(1196,11437373172956122243097),(1197,3481957),(1198,117269973957713831009583108),(1199,22818234453),(1200,3481959),(1201,193520556818449),(1204,15503605923),(1205,12618009845614806229017),(1206,13355951676603929018410),(1207,9408681751339450286230),(1208,206716306628649),(1209,1022421581367271574),(1210,195718774595620),(1211,3383655),(1212,1121496924677259414),(1214,968391031363518614),(1215,3252551),(1216,66527366266918),(1217,8560329705974398525606),(1218,1612476689999913039),(1220,1040449725718405270),(1221,169336870731781),(1223,3252519),(1224,8855491107651666583633),(1225,3088713),(1226,1612349146651025481),(1227,1148538315932745878),(1228,3088753),(1229,66527836299334),(1230,3383679),(1231,3416405),(1232,824258248953872534),(1234,66526158291000),(1235,544968544019193892),(1236,986406529182982294),(1237,1148524020133961878),(1238,22817710085),(1239,1058466323385409690),(1241,869297544769233046),(1243,60755311598650549368701076),(1244,9371950397727291392174),(1245,3514649),(1246,3088665),(1247,3416421),(1248,3416373),(1249,196825936937063),(1250,2891897),(1252,8781695141208057897161),(1253,140200283398298),(1254,8781695141208057634985),(1255,1612358493171146790),(1256,1612358493171146822),(1257,2916357),(1258,5),(1259,9408897926320587399322),(1260,8080529691030267969683),(1261,1585389670891126816),(1262,9372022455321329320094),(1263,3383639),(1264,999919527357014163),(1265,999917878961954969),(1266,12987016787982039982112),(1267,7121298997547902509216),(1268,1148548761561784510),(1269,1612349146651091017),(1270,193137688850243785514731831302),(1271,999917329071923353),(1273,229253879201812),(1274,1071985919501590726),(1275,8120868932),(1276,1585320401255981088),(1277,3481929),(1278,8781690634857772146851),(1279,2793593),(1280,66526158290964),(1281,70124486754715368412176520),(1282,66526158331940),(1284,8781695141208057831625),(1285,68010047216050380687458440),(1286,999917878962102467),(1287,15385557452095024963625),(1288,70126220802705891154796680),(1289,1693459025088544889),(1290,1603343596931948585),(1291,25300738068),(1292,1540287703718486089),(1293,117661368910023),(1294,186922681409561),(1295,206716306628633),(1296,14315015698961427202052),(1297,1657386792662081613),(1298,8781690634857973596329),(1299,1603343596932210761),(1300,196823789453415),(1301,186924292284453),(1302,22818627669),(1303,104466155233427),(1305,12214730806),(1306,8121057316),(1307,9187302805307043135638),(1308,1585320401255981136),(1309,12987016787981838770249),(1310,1058450378587521199),(1311,1540282755446136857),(1312,495452590168531014),(1313,66526158192660),(1314,3088727),(1315,195717633581097),(1316,81921737138232),(1317,8560311681679344820360),(1318,128658297348243),(1319,1612349146650828835),(1320,65289927187904618030112904),(1321,12101424440460393652249),(1322,810733705035440277),(1323,3449191),(1324,3137895),(1325,1612349146650828841),(1326,1148548761762881719),(1327,11363577186163292930073),(1329,14610172612439680614406),(1330,544997683829129289),(1331,24092778564),(1332,8120868937),(1333,421967250557172199599835668075926960259076),(1334,11363577187812761837597),(1335,3481969),(1336,104466155479210),(1337,1058450378587521187),(1338,130857655705763),(1339,1035933475935232111),(1340,12101573072443377524806),(1341,544982287914541075),(1342,462798143642073377909074563627525817286660),(1343,7121298993149453271193),(1344,3791291394540425290104393029911012724640366596),(1345,1040449724912705686),(1346,8855491096657959706676),(1347,8855473082259450224692),(1348,15975263202939601338387),(1350,11363577188362316185619),(1351,7140255018518497261797663989530648),(1352,510089935508051612032952303656),(1353,8855473099851636269140),(1354,4464575970687949660201),(1356,911215751445790204091615789096),(1357,1333096279584350215),(1358,193132549993065123368197554182),(1359,15772041379),(1360,15772082339),(1361,128106796474565),(1362,128655746277485),(1363,106665514295475),(1364,554662426678488026637833257096),(1365,130857655943347),(1366,13577312605487772573765),(1367,193520556703775),(1368,1396146674501804054),(1370,1927017100693637863179502787624964),(1371,1053969321632612458),(1372,819740354534367378),(1373,1148544913002586302),(1374,869297544567750809),(1375,1148520721599053994),(1376,4464621033075992297528),(1378,139653681234011),(1379,17115575191167699038926681480905146372),(1380,959367887847833753),(1381,195720317935661),(1382,7084410014100092207259),(1385,13577312605487772540976),(1386,1724175665335251888982071854546948),(1394,58640023554810111874711679),(1396,968380035307593881),(1397,122608097247391),(1398,544994932298260521),(1399,1148550411768807614),(1400,1148547112294277310),(1401,1585320400517308441),(1402,102770058352531977319915540),(1403,1071985919098577071),(1405,1058470172212977866),(1409,7121271975400382472342),(1411,193524851810398),(1412,999917328266371222),(1413,14124629654013445302717778970416300036),(1414,254429258892820042354252371722205441966422970788265988),(1415,58639543808839462515548185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2172469,get4 s2172469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2172469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e624b2c195037d 0xa3c30149678362 0x261e52c862c92f7 0x28d2061c0150185) (w 0x6640e1498d834a 0x10b4031419985aa 0x118c2de8ac0885b 0x172639c85c89347)) (q (w 0x9ea39cc1910a89 0x1a660ec86990d5e 0x180a4d8c63d06d1 0x2fc32949b58522) (w 0x31a4e3c305096a 0x77416849f18026 0x1a0e33b8682940f 0xaea518c99f08e9))) (q (q (w 0x29415e4a61817e 0x2a5e4e184029517 0x7b2559c197037d 0xbc416a419f833e) (w 0xb42561c28f01d2 0xfa2567c29706be 0xb4217ec3bd05fa 0x18fa1f4c2ed06aa)) (q (w 0x16406d463f801e 0x44007855881b7 0x28242acc059001a 0x1c602c80709413) (w 0x3c00680110e15 0x14d455b4ad180b2 0x2ae604f8ab8956f 0x24d225dc1970975)))) (q (q (q (w 0xa5c55f493588a2 0x2b5e17a8b02957f 0x110a0f3c53903cd 0x116c3e544438116) (w 0x2a760438a9c8f97 0x2bb235bc2df0d6d 0xd45634ad985ce 0x4b6010812c958f)) (q (w 0x5fa010c0210101 0x1fc2f1408192c6 0xa6c3c6417f8bc2 0x16962d28aca8bc3) (w 0x9bc2f1c0590c7d 0x1e3602482208c7f 0x87a36ac16f0da9 0x10d41d94adb84c6))) (q (q (w 0xf7c56ec4070812 0x53c024812295bf 0xa22047c189011e 0x1a224c449085e) (w 0x2312003c059001a 0x4e2570c90514f2 0x53409c4ae3813e 0x5bc1b44ae7899e)) (q (w 0x2be60d8884895db 0x872211c4330845 0xc3c3294afd83be 0x2c06076807495ff) (w 0x12f2581c61910e5 0xb944304b058092 0x2c4e30c88789623 0x18d2571c16915c5))))) (q (q (q (q (w 0x3bc16c4b158bbe 0x260e2bc8982962f 0x83c055812b0131 0xe44210409992a2) (w 0x13c450c40ab88a2 0x8da095c72d0d2e 0x165c2cd853d04d2 0x2c6e27f88489633)) (q (w 0x16742cb826b046d 0x23d430d8914963b 0x16dc4c389ce963f 0x18b452c8550930f) (w 0xbcc04d82b694b3 0x70a4bcc29b12f2 0x5400983b300d2 0x2c8e13781ec9643))) (q (q (w 0x2c96300856b0f5e 0x8fc0a3805d0d81 0xa9c155844502b6 0xb1416480d103fa) (w 0x199435d85510aa6 0x1c643918977127a 0xb740e881b10a8e 0x9760b9825c81a3)) (q (w 0xd84194826b0c69 0x199604d80f2888b 0x265c360c14d15c5 0x2ca622a8b27899e) (w 0xb542b586d50acd 0x4454846d580b2 0x16427e4a9180b2 0x127425680f289fb)))) (q (q (q (w 0x12e40254b2b892a 0x1642ba84050802 0x137602c84dc965b 0x1df602c80110ef9) (w 0x120a597c2fb0665 0xbec5284b31894a 0x3c01e856c94a3 0x1642f1800d0022)) (q (w 0x151412282a69667 0x1640354b358366 0x13602c804c80d7 0xf1a025c0590095) (w 0x16426d43c780b2 0x1f9e02c87e689b7 0x32008c0590021 0x164007400d80b2))) (q (q (w 0x7a602c81e8801f 0x21ca02cc0590ed1 0xd2416847699626 0xad418882ba9627) (w 0xcbc0b5813a8623 0x8c6118800e966f 0x2ce641882e510f9 0xb522ffc5ff0499)) (q (w 0x156c3034b3b83ca 0x26ce17b89b28ab7 0x166c2cb81a3046d 0x8de170860c8347) (w 0x183614a82930e85 0x4740a485330311 0x1f9c24e41498246 0x17742ef80068313)))))) (q (q (q (q (q (w 0x183c4de81048a67 0xe24dec2eb0082 0xa2a59ec5390a6e 0xa2e10f821d0496) (w 0x44006800f0eb5 0x2d0620f8b1c967f 0x146407885630939 0x1a8635086729687)) (q (w 0x2d162eb85d5000d 0xb525a3c0a90041 0xa3c1768351000e 0x12725a4c35301b6) (w 0x443a14b4b81de 0xbd459d4b4d801a 0x2d461ec856e969f 0xe2012c3670049))) (q (q (w 0x2c5c2998b3d16a2 0x32299c02505b2 0xf25a9cb4b0a2e 0x3ac16c4b5587b2) (w 0xf540c440eb86ce 0x14645a94b578022 0xf3448e4b4b9696 0xd9c0084b538af2)) (q (w 0x78416c4b5986ca 0xffe25083fe96b7 0x2b425aec2f705ad 0xa6403a4b5f826a) (w 0x2d8e1b3807096c3 0xa6c00681eb162d 0x14cc24981e6962f 0x15ba0f3c1eb05b2)))) (q (q (q (w 0x79c300829916aa 0x146428b8b1703d6 0x15bc59e899683cf 0x146428b80068a67) (w 0x101258bc5051312 0x9b40f64b658d72 0x2da605f8b3096cf 0x12725b5c1bd0579)) (q (w 0x174c31a4b6d81da 0x2bf60dc8afc96df 0xeac202842f072d 0x183630682ba885f) (w 0x87a5b8c2910575 0x2d325b9c2870ae6 0x27c07c4b4d801e 0x2adc3854b7582d2))) (q (q (w 0xbe617c85b70b62 0x21d443989170d85 0x213a48bc87710c2 0x82446e4b77942a) (w 0xaec18280c496f3 0x186448a4b7b856a 0x9325bfc90d16fb 0x2b6443a4b818506)) (q (w 0x23fa5c1c85b1222 0x180a5c2c8e909e2 0x18644814b87853a 0x23f25c5c9091713) (w 0x2e3648988e709e2 0x2e3e47c84f111c5 0xad252cc1d114b1 0x259c42f4b91860e))))) (q (q (q (q (w 0x22d24b3c879122a 0x18644864b938c32 0x2e5e1808ac8972b 0x21cc5ccc1b110b1) (w 0xfec1f884949737 0x2e7e17682b4973b 0x3a5d0c14b0271 0x16625d1c36706ca)) (q (w 0x2e9e1388ba584d2 0x18225d4c6191215 0xd8c0074bab9672 0x10d41da4bad86c2) (w 0x2745d043f987f2 0x243c06789129743 0x229c310890e975f 0x2ece30c88a09763))) (q (q (w 0x2ec65d88bb58c3a 0xa3c15b4bb78c66 0x2eee48c88b89773 0x625dec1d11299) (w 0x15dc3bf4bbf801a 0x224417088788eff 0x2f0e57c88629783 0x1e215cc28f0571)) (q (w 0xda25e2c05b071a 0x1b8c45b4bc780fe 0x1b8e45688a91166 0x2f2644c8a3f105d) (w 0x228a5e5c61d1131 0x21e25e6c89f0b6e 0x187448a4a85950a 0x179c2ac4bcf914a)))) (q (q (q (w 0x12542578ab897a3 0x2f043044bd3893a 0x1fac58c4bd5922a 0x5ac09c4bd784e2) (w 0x11d446d4bd9829a 0x256c37c87510c0e 0x2edc2674bdb8e42 0x1ae4237801517b2)) (q (w 0x5ac02d84ce976f 0x2f64267405b80fa 0xa6414d807897b3 0x2ede2698bb697bb) (w 0x15ba5efcae3099d 0x545ec4be183ca 0x1d25f1c6b908de 0x134c5f14be58146))) (q (q (w 0x1e3c3e5801097c7 0x5cc269843908de 0x2edc5f184c917ae 0x2f8e22d8010976f) (w 0x2e7a15cc2f10571 0x27dc44b4b9f851e 0x2fa65e7801d17cf 0xaec15a82f10189)) (q (w 0x225c30e88dc97d7 0xa4c14a856897db 0x44138856e97df 0x2fc60b9850d01b6) (w 0x2f625f9c01d114d 0x1d25ecc015083e 0x2fd6301851f052a 0x31254ac2e31529))))))) (q (q (q (q (q (q (w 0x2fde15a82bd052a 0x2fa45fccb9f0c9d 0x165c22d85e897f7 0x143c24a4bfd8992) (w 0x3006269846e97ff 0x2f96300853d17c9 0x15a20e0c29d0381 0x300e301829f053a)) (q (w 0x117202dc17300b5 0xd8c00885130ba2 0x117400845d186c2 0x26964d288dc980b) (w 0x9340d287991171 0xdba603c26904c6 0x19242e88c071002 0xe2c1c6839900b6))) (q (q (w 0x13f41fc8c01071e 0x8bc2ce45d1976e 0x2edc27e85d1180f 0x134c600838f071a) (w 0x133c19186028ba3 0xd8428980109813 0x243406789109817 0x235a606cbdb13ee)) (q (w 0x2f6c60688d9019e 0x1744606c39917b7 0x133c0b98be28ba3 0x16745d38923064a) (w 0x1742192c38f071a 0x2edc600832509a6 0x9a4131824c8ba3 0x70614881c097c7)))) (q (q (q (w 0x30224f0c9e100f1 0x7043014c099816 0x2004322836f17c6 0xed42bf8c0909fa) (w 0xe3c1c685d10872 0x2edc600832500b6 0x1a74454405b89a6 0x24142e0890a864b)) (q (w 0x16dc2d889028b83 0x187445245c18b82 0x3bc29e80388ba3 0x16725dbc4990c06) (w 0x1662604c53d045a 0x224a118c53d0462 0x18744494c0b803a 0x25a2608c8bb181f))) (q (q (w 0x6f415a4c138526 0x2d8614d8b60982b 0x1faa60bc13300e9 0x187444f47eb8bb6) (w 0x306e30e88a29833 0x307617082e91059 0x307e2cb826b0b39 0xada610c6191115)) (q (w 0x26c01c4c23862e 0x2f265e4887a8137 0x30964488a3f1085 0x6d2613c7491755) (w 0x258c40846a18d42 0x17e412085f492c7 0x239451f883e8483 0x238c51f883c9853))))) (q (q (q (q (w 0xa3c17782b4907b 0x29de53b88b69857 0x30b644e84f11131 0x17a57dc41d15f5) (w 0x932617c0390076 0x30ce1148c3184fe 0xe25c2cb851229 0x264c5294c35813e)) (q (w 0x30de30e889c9327 0x31261cc9f71155 0xc2615d82b50612 0x30ee14782f3056d) (w 0x1eda61ec19b037d 0x307c2f447b780fe 0x2945004c3f8b2e 0xaec08d82b49883))) (q (q (w 0x310e1488b968237 0x2f42622c2350661 0x311e03b807900ea 0x2242624c20704e5) (w 0x1fc442f887901a2 0x28544234c4b904a 0x313e14e8c46989b 0x15ba628c539170d)) (q (w 0xf9a629c45708b6 0x180a1f3c6071332 0x291c42c4c55853e 0x1d2c4df861910e6) (w 0xa746224a479426 0x29ce14e8a72988b 0x170462bc12b13d5 0x243c46388e511f6)))) (q (q (q (w 0x31241264c599206 0x89c6184c49844e 0x17fc0e083289863 0x21a40d8884e8383) (w 0x99c135856e8bff 0x16842d8873c98b7 0x1b8e37188b498bb 0x141e28385090021)) (q (w 0x4262fc45b0bcd 0xcc2630c50d0a22 0x13f2198c29d0456 0x18745f34c63845e) (w 0x26964d2891497cf 0x11d419f87f50de1 0x23a4452888f1082 0xc044d28be711b6))) (q (q (w 0xcfe327838105b6 0x15e41cc8be917f2 0x91c3d98c3f076a 0x134c6318b1d0976) (w 0x3184008851502ce 0x252c57d8c1f0a0e 0x5c264843900b6 0x223a283cc01071e)) (q (w 0x241c42e887701a2 0x192452387ed1042 0xcac499829712ce 0xa3c5f540d18636) (w 0x15f40688bb08feb 0x16c1cc83b50ae2 0x134c28384cb0872 0x141c60640d18c72)))))) (q (q (q (q (q (w 0xed2068c4d301a2 0x34421c857b09a6 0x1ce5cd80728a0f 0x2e2c62588ab0c32) (w 0x24cc14b864512cf 0x2ff45d8831b0656 0xe3c1da857f0aea 0x13442698c010f6e)) (q (w 0x132c21c805b0732 0x34431b850701a2 0x269621c83b48f6f 0x251427e4a4789a6) (w 0x1e3c0038c3f1762 0xfec1f885750932 0x143428884d3148e 0x16c28387b70a1e))) (q (q (w 0x34426584c90872 0xfc62bd83b481a3 0x2f12283c5750769 0x133c198832b053e) (w 0x15ee1138c048663 0x2dc414882490651 0x291e14883088f6f 0x22f257dc61918b1)) (q (w 0x2ec25c5c8d308ce 0x2e6e09c807d187e 0x15f42fe857b0381 0xed41fc8aa300b6) (w 0x344267813509fa 0x134c35c84390766 0x4413e8c488383 0x7042c1817f08ba)))) (q (q (q (w 0x2a8c02d8c07026a 0x133c27e83f90f1e 0x1ae421c83b301a2 0x1ecc5d8417f89a6) (w 0x1ae421c817f0f1e 0x30fc5ed41c189a6 0x5fc09c807d0382 0x135c00a878f0732)) (q (w 0x10e41d980d1099e 0x22e20bfc4d30d72 0xe640bf863d1872 0xa444b3417f89a6) (w 0xc6c60388010c06 0x1ae427e878f0732 0xed40bf86450afe 0x1e3c5cd84d30872))) (q (q (w 0x1ae426784d7002a 0x134c21c83b307e2 0x5fc31b817f01a2 0x301c2b88bda82ff) (w 0xe6435c878f076a 0x134c27e817f0872 0x9245fd833e8383 0x2f6c5f4894b048e)) (q (w 0x58427e805b0732 0x2b8c00a81391352 0x135c068838d099e 0x13440e08c010716) (w 0x10e41da85790ae2 0x133a09cc17f09a6 0x2f6a0e0c011026a 0x4e45b78aef09a6))))) (q (q (q (q (w 0x5fc068805b0732 0x16c269850680b7 0xada02dc43902fe 0x9a411c40d18606) (w 0x4209cc933065e 0xd245ae427d8832 0xcfe5d38a3c8607 0x1db21c6c5cf15ed)) (q (w 0x343be43f1852e 0x141e497807887f3 0x30fa2b8c3cb072d 0x107c1cb859708b2) (w 0x11a614f84688af7 0x10661918419099d 0x1db642482e310f5 0x1df617382eb1055))) (q (q (w 0x1e3e43482e11101 0x1ece43382e110fd 0x24be24e83f3092d 0x242c47d89910be9) (w 0x264630e889692cf 0xaaa551cb4905a5 0x16ac3998677016a 0xf0c2a945ab85ce)) (q (w 0x2a02001c0030396 0x192445a41cb89ee 0x92455947338c32 0xe4bf80029503) (w 0x2ace01a80330aa5 0x153a571c22f00d5 0x17142a84aef8c52 0xc5314af7839e)))) (q (q (q (w 0x13c427a84f70396 0x1d2c4df89d3133e 0x1d444b08af71566 0x72e29d87608007) (w 0x20c427884311159 0x10c627288b110fa 0xc094c61d0251 0x22c2001c64707c6)) (q (w 0xf0c57747618c92 0x13d427b8a6312fe 0x151c1d0876109e2 0x191c1f18003035e) (w 0x2bdc559874b137e 0x200a001c75112c2 0x22aa001c0030c92 0xe00185478c92))) (q (q (w 0xb8c17586490861 0x10c400186088863 0x4d454840038c8e 0xa741be833f065e) (w 0x252c23487030a7a 0x2122218c4fd045e 0xc21887038c3a 0xcfc5af832e8007)) (q (w 0x1c2c29e829d06fa 0x13f4117894b08d2 0x1ccc2c380031832 0xcfe266832e8007) (w 0x14ac294823b00ad 0x153a02bc4fd08ee 0x14a4218c5c3087a 0x274c494896300ae)))))))) (q (q (q (q (q (q (q (w 0x26fc4cf89610e2a 0x181c3a587510ea6 0x166a3b0c1290bd6 0x13f42fe822f067e) (w 0x1d842a3433f8522 0x2a422a3c64707c6 0x10c402b45fd801a 0x267c4fb85290852)) (q (w 0x1c543a889610e96 0x161a218c6070ea6 0x16aa001c0030a8e 0xb9c56c89a7048a) (w 0x227c19f88710362 0x267c4e0861d1252 0x215c46a86070e96 0x17ac00188150f36))) (q (q (w 0xe26987330b16 0xcfe29d841f0ae1 0x322a3c5c30ed5 0x22e22b8c5110466) (w 0x932001c6490006 0xa141178587837a 0x6dc502873a8b57 0x191e1268469034a)) (q (w 0x107c1be838d0381 0x8b4126438d8a76 0x14ec5a041b7836e 0x6945454761802e) (w 0x11a40db87468ed7 0xa645034747845e 0x191c2348758940f 0x13f4142822f036e)))) (q (q (q (w 0x21c2974647871a 0x18740504a8b8116 0x2a4611485988143 0x2bbe45f84f11185) (w 0x1744142838d0e8d 0x134c323438d89fa 0x29a444b46478afa 0x18743238b41912a)) (q (w 0x191e001857d09a6 0x19f6117867d180d 0x181c3a5899f0142 0x13f426984c90996) (w 0x132c33e40a18afa 0x191a33ec4fd0992 0xe34050c0030142 0x19f42e840038006))) (q (q (w 0x231a001c0a10006 0xc39940a18c32 0xe365268c548007 0x174617f81bd042d) (w 0x204a323c9f30e95 0x89c19447338022 0x27ce134832a9027 0x22ea5aec29d065d)) (q (w 0x2fba001c6490006 0x53c15b4a0d941a 0x2d7e17082c6829f 0x2fba5cdc471042d) (w 0x12b45b48b97075a 0x2f9e268864e978b 0x6dc0f94be98006 0xa0c2e88c33173e))))) (q (q (q (q (w 0x2fae02484fd037a 0x135c5f7c1bd17ed 0x2fde17f84d309fa 0xc2c1858117d6) (w 0x99c1264beb97d2 0xad41498bf983e6 0x6f414185d1173e 0x2fdc02482ff09fa)) (q (w 0xc2c0858317d2 0x2fee49b89ce97ef 0x2a5e2db817f152d 0x14bc1d384f70dd9) (w 0x2940bb847b0a56 0x62376c123024a 0x205c473833f01c6 0x277c38a86ed0192))) (q (q (w 0x1d2c3a48753133e 0x236453a860700b6 0x20741f184d309fa 0x23f418580490fd2) (w 0x17142e185ad0c96 0x23645c684308b8b 0xf8c2e284b5095a 0x192c47e87a3103a)) (q (w 0xa24227859a8863 0x85c20184710892 0x15442a781c5076e 0xa0c303875112c2) (w 0x12402d84d509fa 0x1716218864b0616 0x71439883031119 0x258406488a30aa2)))) (q (q (q (w 0x1a1c1df83c10c3a 0x239c3a887490d92 0x17142568607171a 0x1e8c40e864b0862) (w 0x16045f48bf71752 0x166a218c0030b06 0xa2410b844f08e2 0x273c54b81c50892)) (q (w 0xa0c303875112c2 0x1245fb84d509fa 0x16045f4864b0616 0x171621880030b06) (w 0x1a1e3a68469186d 0x11dc29581430101 0x2f2a376c4f1102e 0x1a1a3adc75b08d2))) (q (q (w 0x2642343c99f0dda 0x1d6c3438bfd8202 0x6dc10b84711296 0x3ec27e823b0506) (w 0x208c51a46878616 0x277c343475b8b6e 0x26fc4e987530e2a 0x25844e781c50e96)) (q (w 0x12b430387490ea2 0x1245fb85c5096a 0x160c2c08be90c96 0x23ea2e2c4310006) (w 0x94410c46878c32 0xa242fc85290876 0x2acc4e78a9708be 0x29bc4b087150112)))))) (q (q (q (q (q (w 0x8ec30387510ea6 0x16dc0fa84d509fa 0x192c02484ad0d0e 0xce402f888a8433) (w 0xefc31680c90e62 0x239427888170a8e 0x7143ad85a111f6 0x274c04489cf13a2)) (q (w 0x29bc4b0899d13be 0x1d2c3a88749137e 0xc2c02482190c0e 0x160c2c08be90c96) (w 0x171421885b70006 0x38c4af81228433 0x6dc3a5870b133e 0x13f446a82830c0e))) (q (q (w 0x16c19f830b09a6 0x8ec37644318092 0x1e6c26984fd11aa 0xedc0bb800a8b8b) (w 0x122c0648489024a 0x1d4c4ef871502fe 0x2e3c47186070e92 0x23e418580490862)) (q (w 0x1c542e2400b8c96 0x1d243a9899f13be 0x12b430388e30e96 0x23e448280fb0016) (w 0x2fa410c8b890c96 0x2e00185830b02 0xa0c3a3853b0af5 0x16c30e88a509fa)))) (q (q (q (w 0x5fe5f480030b06 0x6740f942198016 0x8645ca443184ce 0x8bc234400b8016) (w 0x86458787168433 0x15ee14181b70202 0x1124144844f0b2d 0x8bc4a5857a8b8b)) (q (w 0x1a1e50e882e8af7 0x2ff42bd861d10c6 0x181c3a5899f17ce 0xc2c184d309fa) (w 0x20fa2bdc00b17ee 0x1ca410446ed8c32 0x2fdc2698b030dda 0x28a005c57b0016))) (q (q (w 0xa6c077892f0996 0x5fe005817e8413 0x15ee2a2812d0a85 0x2e005817f1729) (w 0x4b20bfc64b17d1 0x252c3a1470b815a 0x26da38bc22f0432 0x252c3a180e10be6)) (q (w 0x75410b889108e2 0xc7c3288193038a 0x1eac3cc82a70742 0x181c3a589c10fe2) (w 0x21e4185804911ba 0x2bd451080a51456 0x2094536857b0b4e 0x27044df87f10f56))))) (q (q (q (q (w 0x181c3a5899f0f2e 0x1d0a0eac87911ba 0x2492104c33f0412 0xc7e2dd85ed155e) (w 0x1542238c0810915 0x194449281d383a6 0x254451084f3063e 0x261423889290af6)) (q (w 0x29405a820911d6 0x2f0423a84770742 0x1fc43d5882503aa 0x1d444b089bf00b6) (w 0x1d4c38a874913be 0x267c43c879701f6 0x240446e86070e96 0xa0c0db8717114e))) (q (q (w 0x244c48484fd0476 0x245400185810b06 0x2fac5f4817f0016 0x210c39488dc82ff) (w 0x2fac48a817f10f2 0x17da0bfc4d30016 0x29bc2dd855104a2 0x1e5c0da41d592c2)) (q (w 0x1abc35886510d3e 0xe8411e827b0322 0x7545d785f7129a 0x26fc4cf8a6f12c2) (w 0x181c3a587510f8e 0x168448a87f10f56 0x826489890f0b5e 0x5fc10484d311b9)))) (q (q (q (w 0x2c484858303ea 0x12f420140038006 0x5fe07180388017 0x180a104c6390005) (w 0x68629e85990342 0x17b609b86e108d1 0x17ce1b08a7300ed 0x235446789eb1179)) (q (w 0x224c31088b48dc3 0x1d1e14183808e2f 0x18d219ac3350fbd 0xc74535475b8bca) (w 0xe8427d82e1134e 0x13ee17f82b6863b 0x1e6e17f81b90579 0x16a451a823d0bed))) (q (q (w 0x5bc09240998132 0x264492482382ca 0x238e20e85968133 0x252a515c3cf17fd) (w 0x11645944a6b8492 0x133c6048c16952f 0x11541cb8078955f 0xbec0a44b0388b2)) (q (w 0x219439488310092 0x133c04f809d1156 0x2f64038841d00f2 0x18d41b383650342) (w 0x5260de8c2a813f 0x8242c0809f09fa 0x21f204fc00309a6 0x32419c81a1858e))))))) (q (q (q (q (q (q (w 0xc72587c92f13d2 0x21944568c39130a 0x1f24401887d1156 0x258418ec99f1166) (w 0x1d244ef893d0ea2 0x27045dd898b1126 0x16045dd8b0f0e96 0x24f400184d30412)) (q (w 0x6f45f14b0f8e92 0x24bc4f48aed09fa 0x18d45f183689653 0x8540054b89837a) (w 0xa5415d82b5016e 0xa243ba81cb00ea 0x16c53a8b8900fa 0xc27e84d5037a))) (q (q (w 0x160404f8b0f1652 0x181c00184d30412 0x20b2005c0030c7a 0x27e4408861143a) (w 0x2242fc8b0d1161 0xb2445588b70066 0x262c04f82c70676 0x27044498a6f127a)) (q (w 0x1d443a48275133e 0x2eac0c781b70e96 0x3c407380391776 0x324003815301da) (w 0x8242c0833f125e 0x134c2ed85d90b5a 0xc27e805b0476 0x2f7c3ce409f8016)))) (q (q (q (w 0x72a10ac6010b1e 0x22cc553854f076e 0x135c2d682150c06 0x2584001863100b6) (w 0x1d2a10ac6070ea2 0x24f43a88961063a 0x262c303874913be 0x270444982151776)) (q (w 0x2c04f86070e96 0xe4497409f89a6 0x3b40034215867e 0x2aba076c92f042a) (w 0x22ca10acbf50b1e 0x72c1db831d8a9e 0x16c2d68071042a 0x258400185d90bb6))) (q (q (w 0x13f404f86070ea2 0x18ec001863d0016 0x2e10485830006 0x2f1a02dc3650c69) (w 0x1884449409f80fa 0x85631e87168413 0x2e45c800b0006 0x2a19dc63d1171)) (q (w 0x1c2a005c0030c7a 0x1c2e23b833f816a 0x21da360c6c1099d 0x24d4360477585ba) (w 0x54079479d892a 0x1dc429d809a94eb 0x147c1478c3b0c06 0x1e7424b4aa785e6))))) (q (q (q (q (w 0x2abe0ca803a8f3b 0x2422586c61d1129 0x299c4f54b0f9832 0x92c15d4a67874a) (w 0x3441b582730316 0x7c404d858f0b2a 0x147c30186c101da 0x28344978b9d154e)) (q (w 0x12ac24a83cb079e 0x2332068c5850016 0x2efa076c8dd074a 0x16bc487418b801e) (w 0x9b40f941f18b82 0x161660d891284e7 0x165646c83a51191 0x29dc3e184f114b1))) (q (q (w 0x22ec456887d1096 0x24be30e88908f87 0x2a9c44987c31161 0x190406886450c86) (w 0x19042c240d18016 0x205c47d47c38016 0x3445d84a5991ca 0x2a9e308879c81a3)) (q (w 0x22a44568c571161 0x12bc5f74b298b6e 0x15fc3ce84d709fa 0x2272183c00b060e) (w 0x187444c889518ae 0x2c3a257c8bb0b6e 0x191425740d181a2 0x3442bf8307161e)))) (q (q (q (w 0x34600586430f86 0x21e4466808d10bd 0x190c3228c0a811b 0x1b82068c0d10016) (w 0x22f446788d30256 0x230c53388e0860f 0x119c17e8bca895f 0xc1c2578b0d074a)) (q (w 0x1b7c48042fd8b6e 0xbf447588cd11ba 0x3442bf87c3161e 0x3442bf8aa70016) (w 0x18dc00586430016 0x185a005c4d30016 0x52c06240d1861e 0x27c31a40c5813a))) (q (q (w 0xc1e25c8afe85fb 0x2332187c5a10e79 0x23ac48489010dbe 0x22d418788a88c2f) (w 0x185c48946df9162 0x20f4444461791ba 0x1cf606988168dc3 0x23123e1c3b71019)) (q (w 0x23e44828903061e 0x18dc0d6480d91aa 0x20f43228c0e907b 0x299e0eb8550917b) (w 0xe2424484ef0821 0x16ec0e943898d2e 0x104645e88b883a7 0x194234bc30b0f19)))))) (q (q (q (q (q (w 0x2544510892503a6 0x187431e891483a7 0x5860b086f28f1b 0xe1a1d7c481075d) (w 0xbb45dc4387884e 0x1bce29e87ce884f 0x7c23e7c53913f9 0xa0c2e841f18a96)) (q (w 0x7a60f581e88ba3 0x2c920f5c50f164d 0x14dc5f849fd802e 0x79e2ef81e6954f) (w 0x313a09cc2910271 0x189c57d4aff8c02 0x3ae14d80ea95f7 0x2f920f8c5eb03e1))) (q (q (w 0xf645534b0d8a76 0x79e1b281e6954f 0x2b2a57fc29f15fd 0x24c44a84b258b52) (w 0x1042593c929164a 0x104645e88a50f1a 0x1d622bdc7970af5 0x3c39d478d801e)) (q (w 0xc3a5c4c00d0022 0x18944924b958b5e 0x34008878c8c4b 0x2ee6398894c8f1b) (w 0x11da5e3c5991761 0x1fac27e4bcb8dea 0x9840f94bdf8992 0x167a110c221043a)))) (q (q (q (w 0x8cc2f9853b083e 0x107c0e045f38bb6 0x12e42bf80d097c7 0xd841b1807081a3) (w 0xa7c09b89d697cb 0xa5c51b45f38be6 0x26fc4cf8b2693af 0x2f9e1de8a78946f)) (q (w 0x21f25f4c61911c9 0x32439881c513ae 0x1bfc52b8817139e 0xab24ebc8030f0a) (w 0x8fc39182ad8d76 0x14aa11fc1b3164a 0x8fc32e46bb82fa 0x7e427e423f84a6))) (q (q (w 0x21f45f5c2970e47 0x19dc36283370d6e 0x1aec11f85f70b52 0xce406888310166) (w 0x1a3c30c862d116a 0x275c389873f0ece 0x1814208831b03ea 0xf0459488030f0a)) (q (w 0x29dc2788a41077e 0x22ac45886371176 0x22b44598641116e 0x249406a800481a3) (w 0x205c57b82010ce6 0x2c9433c8b271262 0x1c7437a86ff14ae 0x13c452083bf0782))))) (q (q (q (q (w 0x24c40ad87de8403 0x9e44ef86f9102e 0x17dc38c872104a6 0x1e4211fc50b0bea) (w 0x1c0438289611512 0x5660ad8159102e 0x1a044e08a8d0ca1 0x73c12b87270e5e)) (q (w 0xcdc0ac892515ee 0x254433b8a210d8a 0x13c452083bf0782 0x51415641598362) (w 0x2d4498852b0df6 0x18b411f85a902b2 0x1c4c39f87670d1e 0x34442581b10402))) (q (q (w 0x200c45b8a7709e2 0x22ec45887850f92 0x104418d88b3115a 0x22ac32086370c0a) (w 0xefc2a740d190ca 0x1b341f8896e82b3 0x73e2f18011000e 0xcb2100c6590751)) (q (w 0x26d4068423f899a 0x1ffa129c6050822 0xec03b80750072 0xa4427e821903f2) (w 0x95e54084688433 0x94c29d853d0431 0x866302841101a2 0x2a0452342798c6e)))) (q (q (q (w 0xa4409c832f00ca 0xab62e0862c8273 0x2e441f8c1bd09f9 0x181420880d10522) (w 0x277c30c8a588a17 0x19e42c8890e8cf3 0x11dc37886f712b6 0x3240528707171a)) (q (w 0x69417987711876 0x4e4097830916f2 0x3441488253149a 0x9e428586050822) (w 0x102457d861685e7 0x16602c86150c26 0x217a156c4f10559 0x244c4878891177a))) (q (q (w 0x26744bb82ad1212 0xadc05284770de2 0x22c403f828900b2 0xce45bc82f306de) (w 0x2a040df8a7100d2 0x4e409a812f0612 0x293429f83930a16 0x1044068829104a6)) (q (w 0xc2202cc2790c0a 0x4c26b84fd0376 0x181420880d10522 0x166320863700b2) (w 0x164475821917d1 0x301a02cc6450c6e 0x19f419340d1847e 0xa7414f85690273))))))))) (q (q (q (q (q (q (q (q (w 0xa7c14e87568433 0x1d5a09cc6030272 0x17b211fc53d0a76 0x4dc4d7832f0ae2) (w 0x16409c8601047e 0x4e655c84ce80b3 0x21fa11fc6df116d 0x2224443888d172a)) (q (w 0x2e4c45d42539116 0x2b7202cc05904f3 0x24a156c407071e 0x2202049c45d09aa) (w 0x8fc455425384a6 0xc2621184ce85e7 0x23ea02cc0591821 0xe3e47e88c3144e))) (q (q (w 0x102420384350511 0x125c49a81388847 0xa7454f4139892a 0x15a64f9832e8a17) (w 0x1622b8c1e1043d 0xb7c52f40598c8a 0xf401c849c8b23 0x1f9440c89528c2b)) (q (w 0x18dc02c46178f3e 0x1ec03e8be28cf3 0x1a0604688dc8cfb 0x19e235bc29f13b1) (w 0x97c19446798c86 0xf7401d856a8dbf 0x159c22c856a8df3 0x15ac31f85648df7)))) (q (q (q (w 0x1bfe53c88c68c7f 0x78c2b385ad05e5 0xbce33c85770382 0x13342b289450bcd) (w 0xbcc2b3c4fd0722 0xa7414f86f9064e 0xbce33c85770c06 0x1d343ac8c5d0e75)) (q (w 0x14dc55b87430032 0x135433146f98a72 0x1c1629a86f90e03 0x342179c67905e6) (w 0x702068c4fd045e 0xf342b3856b03c6 0x15dc30180d115fe 0x10120e0c2f30cf2))) (q (q (w 0xa24331803d006e 0x14e429a84d51802 0x15dc17981c10a6e 0x34413c41c18cf2) (w 0x159e2f3877e85e7 0x3441cb84cd128a 0xf4596470789fa 0x300414486630df2)) (q (w 0x14dc29c853509aa 0x70633c81c105e6 0x15ac2b2826f0bcd 0xf5c13e809285e7) (w 0xa7414f8aff1606 0x1f426a83b50c06 0x24e33c80d100fe 0x175413c427d8382))))) (q (q (q (q (w 0x1f413e85751412 0x9f60e0867900fe 0x14e403c81370655 0x70413e86010a6e) (w 0x2d545e941c18cf2 0x9f63018801053a 0xed629b85390c29 0x2d54198870705e5)) (q (w 0x198c14e8aff04fa 0x135406888010c06 0x198c1da427d89fa 0x9f626a827d0a6a) (w 0x12ac51783b50125 0x9f41ed8495093a 0x1852049c6790382 0x24b20e0c011001e))) (q (q (w 0x1bfc485427d87ae 0x1914049433191f6 0xec01e856a8127 0x24e32080928077) (w 0x133c193839105e5 0xee01d86030646 0xc9c2cc807513b9 0x15ba190c3210c8a)) (q (w 0xe442b3827104da 0xc8c2678321188e 0x315401d86031002 0xc8613885e68077) (w 0x24c33c8c510075 0xf420286f88077 0x11bc1448663006e 0x14d429c853709aa)))) (q (q (q (w 0xea191c6790076 0x19e419185750e0a 0x180c20c80788077 0x2e1c049803b18aa) (w 0xc9e2d0885a8647 0xe940d8854300e6 0x28411f8a8512ea 0x2de423b86f712b6)) (q (w 0x2de4052808d00e7 0x79405182b5165a 0x2362b682cf059a 0x8fc54280b30dd9) (w 0x38445d807316f2 0x155c309897905aa 0x2342bb857500e7 0x11a4124864506de))) (q (q (w 0x1fc03e809309fa 0x112423785350c02 0x4dc267845108aa 0x19e429c853700f2) (w 0xee320803b0646 0x21a44398a2710cd 0x190c01d409390ea 0x180c400819e8077)) (q (w 0x115c22d85650aee 0xec33c807f18a6 0x148c5aa863e8143 0x132c19642cd8c86) (w 0x148c5aa8aa718b6 0x31546238bd10c86 0x862191c6790076 0xc8c32185230c22)))))) (q (q (q (q (q (w 0x180c62a803b059a 0xcc446b42198cf2 0x186447286dd059b 0x244c38788cc8647) (w 0xf3419188eb1202 0x1d427282f3076e 0x1444284867918aa 0xbce01d80a10432)) (q (w 0x15d41db83230d01 0x179c179877f0aee 0x1424288817301a2 0x26d4400821900f6) (w 0x19e4050803b09ca 0x1592050c67918a2 0x220a10cc45708b6 0x190405042f38912))) (q (q (w 0x1d414f832a8143 0x9ac35b80768647 0x99c35b426b98be 0x9ac599856d00ee) (w 0x36c190856c84d7 0x95c046426b84d6 0xcac237836f03ca 0x116c03c856d026e)) (q (w 0xec135807f089a 0x14d429c85370c02 0x23632186790142 0xf459981370ad1) (w 0xec046855d08ae 0x28429c85370c02 0xdbc195408d8cf2 0x1be409b86010ad2)))) (q (q (q (w 0x2342ba80a10c86 0x15dc03942578cf2 0x19e429a85750df2 0x190c12b80a10c02) (w 0x1ce3208645011a 0x1cc09a81730645 0xec05085370a72 0xf5c2b2403b8cf2)) (q (w 0x18dc01d40738bba 0x2361b08b148077 0x1bba050c41f15cd 0x36c56d42578bae) (w 0x1ec2135c09f06d2 0xa8600a80170542 0xcc60068011006d 0x219450a884d10a9))) (q (q (w 0x1e21b7c9670bea 0x177417e43b58a6e 0x2dc4124832e85fb 0x60453f43d78522) (w 0x1ce29b80728833 0x9f629b827d0021 0x11be2d084b30c0d 0x1d444df8a6f06dd)) (q (w 0x284c45c436f8e96 0x1d21b7cb8306de 0x1b8a255c5370a72 0x12ce303875112c2) (w 0x86a284c0bf0579 0xbc41694557837a 0x159e4f588e08abb 0x94451083bb00b9))))) (q (q (q (q (w 0x2b4c2548a230a9e 0x133a254c4670482 0x14e403b41338266 0x10122b6c6030a6e) (w 0x14a22bac5830096 0x263415d45778852 0xe1e22083868bcf 0x204a220c17b0fbd)) (q (w 0xc2c355461186c2 0x11441c883088c27 0x190e35e83808c83 0x198e60e8b111055) (w 0x2b9a33cc36516b5 0x1fda340c07d083a 0x18d2042c7fb010a 0xe3c46946ab86c6))) (q (q (w 0x13f42658944871f 0x150a35bc3610997 0x21521c3c58d070e 0x163647d886f142a) (w 0x1b7648586211145 0x29f411285b3070d 0x288406a869b0dce 0x122c19f8931025a)) (q (w 0xc344cf86950912 0x33c18d874913be 0x16842a4866f0b4a 0x6ac303874b137e) (w 0x22ac45680d58f8e 0x181c3a9871512c6 0x2c944948682844b 0x89446b879f1262)))) (q (q (q (w 0x1d2c4cf89bf0c4e 0x181c3a9871512c6 0x93c45b88650636 0x277c34a870a844b) (w 0x1d243e380cf115a 0x181c3a5899f137e 0x1d4c38a89631156 0x1b7433088b50c0e)) (q (w 0x134c27284c5044a 0x15b2112c8b90a1e 0xd841488933026e 0x152645a82250412) (w 0x227c43d89851771 0x12c203456d8c42 0x19e41788583097a 0x15b4147836505a6))) (q (q (w 0x33c1cc83a10d6e 0x258c3a88961137e 0x26b425987530e2a 0x12241db874b133e) (w 0x894455848b0192 0x181c3a489df09ca 0x8962a484d30a1e 0x24144c2866f00ad)) (q (w 0x25844df822511fa 0x1d4c38a89630ea2 0x267c4d684b307c6 0x277c27288ab0e96) (w 0x134c28786070e92 0x6a451a40578a92 0x35c0e98ac70b52 0x22d20d4c3bf01b2))))))) (q (q (q (q (q (q (w 0x15e28788ad00ae 0x15e02b86b70821 0x15c269803b0411 0x15e31e8639116a) (w 0x15a112c4d31155 0x18f4038405797be 0x15c28a85130967 0x6a42dd855080af)) (q (w 0x25843a5899f1252 0x36439586070ea2 0x50c06b83c1077e 0x11dc24584890a56) (w 0x1d4c4cf89df0e2a 0x6a6303874b0e92 0x1662287c63d0449 0x224c31088b50a6a))) (q (q (w 0x2342ef863d04d2 0x13f2289c057162a 0x11245b245158c22 0x169449889528a93) (w 0x23e443884f309de 0x15c31a456d9206 0x240c337856c8b4b 0xa4428a456d902a)) (q (w 0xe261d083888bbf 0x352135c04904d5 0x205448188710ada 0x1d2c4cf89ad137e) (w 0x181c3a489df0d2a 0x24c434f81b481ab 0x8f413d865d0d62 0x19bc0c885f703ee)))) (q (q (q (w 0x267c4df87c70b42 0x1d4453780890e96 0x6d62d7894d0c0e 0x267c4d6875112c2) (w 0x22d22b6c6070e96 0x3542b686218c7a 0x177c31e88b9116e 0x143c12784c50be6)) (q (w 0x1ba06ac5130c72 0x1d444b0824f036a 0x181c3a5899f135a 0x6a2037c6210822) (w 0x1a543a5899f135a 0x1caa0d4c74913be 0x121c06b85530712 0x9ac59c41b589e6))) (q (q (w 0x1bac0da82c705b6 0x212c0d484f30cb6 0x22a431a8339152a 0x21f45f38929130a) (w 0x16c45988b11006 0x1bc2c585db0c7a 0x2c127807b098a 0x1d444b089fb0ea6)) (q (w 0x1d2c4cf89ad127a 0x181c3a489df0d2a 0x143c06a841100ae 0x18f445b406f8a26) (w 0x19d2037c63900de 0x18f445940d589e6 0x23602b808d0353 0x1be31e806f1159))))) (q (q (q (q (w 0x153c1db8b2b047d 0x15c2f9870100f6 0xd844f485ad00fe 0x182c3a8896100de) (w 0x177c31c863d1232 0x1452046c08d0a1e 0x822046c08d052e 0x18f445a808d0c7a)) (q (w 0x82653c8866836b 0x2e92127ca791151 0x6d42ed8b150a6a 0x28403b426b80ae) (w 0x2e9c31a40a180f6 0x2c1420043898bb6 0x121e35c84490a92 0x87c10d83f10625))) (q (q (w 0x8c2189c4ad07ea 0xfc62ed807b00fe 0x1e7426180e3132d 0x13f21fac4d30f52) (w 0xc4c24b45138b0e 0x246416380c9132e 0x21f454a884b0a26 0x181c3a4893d1166)) (q (w 0xe241fa80570016 0x98c13483f10142 0x1bc4f4833904da 0x18f42ed805b04d6) (w 0x15c03f808d036a 0x2361db8a7880df 0x18dc31e806f1171 0x235c5c5846e80df)))) (q (q (q (w 0x165411f80a191b6 0x16b431c84d317b6 0x1c20dac0570c6a 0x1f1c344423f8bba) (w 0x2d451086510356 0x2ab434a88650f2e 0x29bc4ef858d0112 0x1d443a489bf133e)) (q (w 0x24643038a430e96 0x22b445588b90046 0x27f2044c57917b6 0x7240c94263890e) (w 0x2d43a58a210ca2 0x290c1d3833f14f6 0x216c43a89190c0e 0x1fa43d18911111a))) (q (q (w 0x2245ed88ab103a 0x8ec11182630af2 0x13f43018383065a 0x133c49983090c82) (w 0x131411f81350956 0x18e4269806f0c4e 0x177438085ad0636 0x2260da80570c6a)) (q (w 0x64e26989a504f9 0x6d60c9896900f1 0x22ac5ed83a51151 0x2802131c4d30c72) (w 0x77c37d426b874a 0x2945b8427d8a72 0xa740c980788613 0x9f424389e08327)))))) (q (q (q (q (q (w 0x15e4599807307a2 0x1ce037805709a6 0x1ff42fe8a150e81 0xd8c5d6800d0022) (w 0xc4e1da850684fb 0x15bc0e282c510f9 0x24f4189c3130a72 0x218219fc3d10e92)) (q (w 0x32416387c10e16 0x4dc52180a50146 0x1b0c1cc833f053e 0x24f43a5899f0f8e) (w 0x22d448c86070e92 0x1d2c4df833904fa 0x1d443548919010a 0x134c03788ab0c0e))) (q (q (w 0x2241b1826300e6 0x2dc18940858c72 0x246c5b882b5062e 0x1f1c06781a50732) (w 0x1d2449e874b137e 0x22d41e882910c0e 0x98c039833917ca 0x21431c808906c6)) (q (w 0x8fc31c88b71172 0x1ce044836300de 0x17740e781350655 0xafc52e835f052e) (w 0x1ce02b806f00e6 0x245a042c5b308dd 0x1f52044c867074a 0x33e01a80310ab6)))) (q (q (q (w 0x3d20e7c4ef0911 0x3d602e865101ae 0xd4018848d0fa9 0x98e072855c847f) (w 0x1c5a13bc5b504ed 0xa3c131407380e6 0x2c6058847684c7 0xd9c5d18b59177d)) (q (w 0x1ce31e807284fb 0x22da0e7c3c1039d 0x92411c43138c72 0x15b42d081d4867f) (w 0x22ac45a86070ea2 0xc4c26980731166 0x2ac2039c63d1172 0x288400280f501ae))) (q (q (w 0xb8443a40f58ce6 0xb844354389911a 0x6540f943a79106 0x238c2ac43b58d2e) (w 0x2dbc2e9853506c6 0x1d42f680d087e3 0x19f41fac135188a 0x13f4117859a88df)) (q (w 0x18f4038848d883a 0x15c355807300de 0x141e2378ad08957 0x1b2c2a881d70c49) (w 0x4400781cf01aa 0x144e39986cd001a 0x189c262850708de 0x1bc1f8831b0b16))))) (q (q (q (q (w 0x144c568450780ae 0x25844ef850706c6 0x181c06787510e92 0xc6c2c58627098a) (w 0x16b402b806f07e2 0xfc603984ab0bb2 0x2cfa255c35f17d5 0x1232237caf108de)) (q (w 0xd8c237448d8bb2 0x12ac24683f1167e 0xfc6039806f00ae 0xfe433e836307e9) (w 0x1bc02b83f1091a 0x2c2c23c43f180e6 0x212c05281c9039a 0x12242bc811f09de))) (q (q (w 0xedc1ee83f307ee 0x71406b88310ade 0x1f2416282c712b2 0x246208fc8030f0a) (w 0x47c38f41c997ea 0x24f44ef81c9058a 0x181c3a58749133e 0x14d40a9863d1162)) (q (w 0x2bb45ec833910fa 0x1bc1f8836902ca 0x143c02b85a50c7a 0x121c425411f80e6) (w 0x22cc5f388a9152a 0x133c19c88b1116e 0x2c31e806f159a 0x181c3a889fb07e2)))) (q (q (q (w 0x21f426980570c72 0x143c08f83df0c7a 0x1cc02b85a517b2 0x24a404c411f87e2) (w 0x5642a881d70e62 0x22dc45981cf149e 0x22c406a88931006 0x1d444b08a6f0eaa)) (q (w 0x267c4d6874913be 0x27da04cc6070e96 0x21f20b2c1cb0732 0x143c06785ad0132) (w 0x18e408f85d307e2 0x156204cc63d00e6 0x2dbc2e9853506ce 0x15245f38b88823f))) (q (q (w 0x2b9c399878d0662 0x2b44303875113f6 0x2e8c1b383df001a 0x134c31a8bd904fa) (w 0x1bc08f800b0c72 0x47c0d441c980ae 0x83a0d4c05700de 0x2b74384803f0962)) (q (w 0x122c25e883b0a02 0xb4406480e505b6 0x1d345b0818f05b2 0x7141db80eb02ca) (w 0x15440a9854f130a 0x189c2628733095e 0x26ec3a489df0016 0x26b40d481590ea6)))))))) (q (q (q (q (q (q (q (w 0x1d2c4cf850f019e 0x25841f881c90b5a 0x26408f86070ea2 0x134c039805700de) (w 0x25844e18164807f 0x1d92075c6070ea2 0x645f38ae70a92 0x178c00782d90662)) (q (w 0x15c2698007001a 0x22a20b2c2bf00de 0x1b0422486b90802 0x71416c80e5097a) (w 0x18e426989eb0aa2 0x5945b085ad0c7a 0x6a401f80eb07be 0xfc40e485ad0016))) (q (q (w 0x143c3a8896113f6 0x1bc04c811f0c0e 0x2d8c03980570c72 0xfe04c806f0c7a) (w 0xfe01f863d1159 0xaea04cc0730d4e 0x133c2cd8ba10976 0x27c5ec8bdd00fa)) (q (w 0x176431e841d0c6a 0xe8427981d2813f 0x25423a872908e2 0x24a459289310d02) (w 0x200c18988b310ca 0x18f421d89ad1162 0x33c02b806f013e 0x25843a5899f137e)))) (q (q (q (w 0x1c543a489df0ea2 0x22ac45686070ea6 0xfc31e84d30132 0x7b201fc07307e2) (w 0x16ec5334073833a 0xfc401f84108133 0x1c1e38996807f 0x22d44b688b6813f)) (q (w 0x18f45d5874b061a 0x26a4073840d0b5a 0x133c19682230c82 0x18e42f2809f026a) (w 0x15c037803f13d2 0x133c32089a901e2 0x18e42f2809f026a 0xfc037805713d2))) (q (q (w 0x2eb40088614813f 0x1c0404f80eb86c6 0x27e01f806f00ae 0x252c0758a730c29) (w 0x3ae27e822f08d2 0x1c5a0b2c00d0381 0x22da04fc63d013e 0x23220c7c8b1049e)) (q (w 0x63c45541a992ae 0x182c0c7c75113f6 0xedc1e98bf51232 0x2f641ac816f132e) (w 0x134c5b78535023e 0x27c075863902ca 0x47e02b806f007e 0x22ca0e0c54f11a9))))) (q (q (q (q (w 0x39c58441c99336 0x163c09986148397 0x722099cbf50a3e 0x27a42d6863d076e) (w 0x21920e6c11f007e 0xb240eb8831066a 0x22cc0e4887d006a 0x22dc44982750bf2)) (q (w 0x8ec0db898b1162 0x13f44e08a6f127a 0x15d43a587510e92 0x4cc2618b391756) (w 0x1ae406480e70072 0x26a424a841f0892 0x54c0e68b6d03d6 0x18f403780eb02ca))) (q (q (w 0x134c01f89e90b5a 0x47c04f80570c72 0x7364cd88f88267 0x27ec0e6899b15c1) (w 0x181c3a889610382 0x3c44cb83b709a6 0x16b431c81650266 0x1bc01f811f13d2)) (q (w 0x155445941c180ae 0xf2c5b082d9038a 0x181c3a889610382 0x4cc0788997076e) (w 0x18f408f806f02ca 0xfc4f485ad00ae 0x4cc1ac82248267 0xfc02b806f02ca)))) (q (q (q (w 0x1f7c53688648383 0x196c38685030a52 0x16ec54588931566 0x22cc0e488b10b72) (w 0x25843a589c1116e 0x1d4c4ea87150ea2 0x2c320e4cb391756 0x8ec0e48bf51492)) (q (w 0x12140a98639076e 0x2ce40b584c50c4e 0x5bc4cb828d0396 0x7041ac80eb17b2) (w 0xd9c08f809f09fa 0x1bc01f81650266 0x64c0da409f80ae 0x265c03e80e3095a))) (q (q (w 0x682075c3db092a 0x2ce45d58749127a 0xce403782fd01d6 0x265c064863d1576) (w 0xfc02b809f07b6 0x2d2c167853281d7 0xf6c2ee899701d6 0x27c01f806f1576)) (q (w 0x23642d780a081d7 0x2162050c8d711aa 0x1edc145836f064e 0x13f40898115021e) (w 0x265c24a8a5b038a 0x16b422c880d0aa2 0x160431e806f13d2 0x134c303875112c2)))))) (q (q (q (q (q (w 0xfc02b863901d6 0x1c440d44113813e 0xe3c1db82cd15c2 0xada08fc4d30c72) (w 0x43c5af80890522 0x265c24a80c9022a 0x2840898339023e 0x267c4fd8961127a)) (q (w 0x1d2c3a88749137e 0x3ac26982530c0e 0x15c31e803f0c72 0x2242568a2a8113) (w 0x4e2044c09f007e 0x2caa050c4d30986 0x22405083cf071a 0x27c03e803f00ae))) (q (q (w 0x26c44f4408981d6 0x1f40378089152e 0x1be04f803f00ae 0x1b6435185a1070d) (w 0x22dc459899b0786 0x26fc1868383116a 0x88c115874b0a7e 0x2afc400860707c6)) (q (w 0x125427e80e90986 0x29742d68459132e 0x134c21d8485098a 0x3ac04f803f0c72) (w 0x1c5c02b806f0c7a 0x63c30340578c7a 0x18f40f583b7079e 0x134c02b841d091a)))) (q (q (q (w 0xcec04f803f0c72 0x15e5a18024807f 0x254a01fc637007d 0x24c449481cf01aa) (w 0x267c4e089df166a 0x8dc3a58749137e 0x18ec01f406f85c2 0x212c1758830807f)) (q (w 0x3400787408113 0x176c02d409f8022 0x286008818a80b7 0x243a075c03f04f1) (w 0x18644894113976a 0x4b208ac90b007e 0x2af45d8411f9262 0x69406b811f10f2))) (q (q (w 0x2ebc3e3848b184a 0x224448788dd11d6 0x6cc369411f8fe2 0x2a3a099c9a30c2e) (w 0x16a44a886170d22 0x1e7c17089310266 0x257c15b41338d1e 0x21cc18082910273)) (q (w 0x28fc06c8c290266 0x222c4728a590f06 0x2ed430c88d711f6 0x277c38a8963023e) (w 0x1d4c4df899f133a 0x1394303874b0e92 0x13f46188bb0823f 0x243c5a687c7034a))))) (q (q (q (q (w 0xfc08f850d0a22 0x27c1a584ca8267 0x143428886190226 0x454099803f023e) (w 0x3aa08ac0eb09a6 0xfc5bf81150c96 0x45606a88ea81d7 0x227a08fc10d0935)) (q (w 0x4ce2e0861d1636 0x217c48481f109fd 0x29ac3b041338266 0x226c275889c82cb) (w 0xa320c5c4d309b2 0x5d20c7c5d90ba6 0x2f820c9c62f0c62 0x8f434c41a18c02))) (q (q (w 0x1f0a0c8c19104a2 0x11d400d85290732 0x1d4c4cf89df0e2a 0xaaa0d4c74b0e92) (w 0xada053c2e9014e 0x70618581b5852a 0x7261ef801501f1 0x3e40dc81dd0439)) (q (w 0xc2c15b41cb8072 0x2df43e386dc839b 0x17a455581138226 0xa4401e83910792) (w 0xc1c0d281cd052a 0xa041bf82bd0f36 0x3e20e6c30b050e 0xa5414781f300f6)))) (q (q (q (w 0x1fc03d81c883bb 0xf240e541c983e6 0x19ec07081e1000e 0x1a5c0ca81dd0392) (w 0xc2c02481cd043e 0xe45018006839b 0x38c1e783cb01ce 0x7361858049039a)) (q (w 0x10d40eecb6b00d5 0x194c20484070306 0xe020f5c30b0092 0x1ec140821f01b6) (w 0xb3c0f940db80fe 0x7c606d821f0702 0x3e2111c28f09f5 0x1f41118225836a))) (q (q (w 0x12b425b830b0512 0x2f6c49981a28447 0x3e403e816f0bd2 0x10141cc83b3002a) (w 0x7c414385490446 0x12dc185804901b6 0x12e40878111096a 0x12b45ba81b9037a)) (q (w 0x70608781c08447 0x106410681cd085d 0x12421380f902de 0x70401c84ad021e) (w 0x180415b41c18372 0x8340e682228457 0xa5407c816f0832 0x8ac0e082b7084e))))))) (q (q (q (q (w 0xaf4185810f095a 0x6a20e0c30b021e 0x18f40e041a989ce 0x73623584048383) (w 0xe041e682030ad5 0x37c0b78075167a 0x44415e80db000e 0x15e4185804915fa)) (q (w 0x87a088c10f0382 0x892111c1e30502 0x13ea112c5791422 0xaf4101856b0c02) (w 0x12b400383d1044a 0x7042bc8223021e 0x442087c0490616 0x1aa087c10f00fa))) (q (q (w 0x101c21a81118e8e 0x194c1e680bd0812 0x37c0b7818100ea 0xc2c0248afd021e) (w 0x272407c41c18af2 0x2dc22782ad139a 0xf440f58409017e 0x15e411181c1000e)) (q (w 0x706087830b0092 0xeac035828303e1 0xf3c56e41f18136 0x6e40ed800f0396) (w 0xa042b841db802e 0xf241e5800701f2 0x76c04d81f1080e 0x2fc05b80bd0216)))) (q (w 0x704087830b0092 0xf2c249861483b7 0x6e40f081c901c6 0x1241408697043e) (w 0x43c0f581c10616 0x393 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(2,14647012050793696116740),(3,113261375897751),(4,1540281106178498585),(5,1049465171914481850),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1540284404982276166),(14,1144037462735388731),(15,100063678734341),(16,188186834760201105790816354310),(18,9408807852129016660127),(19,12618036870511374032969),(20,544966344794513428),(21,129208119943343),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,136903896236219),(30,109414427410578),(31,2089179),(33,145138219417609),(34,11953868503918762827842),(35,145140367032329),(37,11275534473),(38,13423018121),(43,77077839584549566758142111),(44,9372067512210538848468),(45,1148547112495407279),(46,14351918195407746891782),(47,7121298996997744017558),(48,1040437629345521833),(49,22971841336687916407193604),(53,13691617436),(54,14942214005766452543494),(55,164713781367789105920887681178640851189764),(56,113262583988382),(57,819750801170038951),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,7139687984254185796885952914972676),(65,5704851492),(66,544997684500103247),(68,864783497633407033),(70,12101960390808229814345),(71,4543794602070552273357612181078166),(72,1080961229026328744),(73,107603253436816251594113076),(76,1612350795918270511),(77,106663500767381),(79,1053955574180593770),(80,1080977171944816752),(83,11363739314099469885459),(85,119860459299015),(87,2194800032385321308686015562851482927395126465505192361988),(88,186922681212953),(97,878300893853974677),(98,116558635663509),(99,954862087519248530),(103,14362288135),(104,1058470171944403131),(106,1540284404713578527),(109,70124818809619494066192520),(110,8892389116999288537254),(117,9150666053128334041270),(118,1144030867007455301),(121,819742003801809042),(122,255943100267599583776071213641346715519662077262217220),(123,963870386017198226),(124,963870386419851410),(127,544982288182976537),(128,954869236425367636),(131,1396176911138742319),(135,65591642174505509195030679),(136,61662338099343635409797276),(137,9372063014109140434980),(138,103372529486879834889445407),(141,977380636888432793),(143,67103352950434543527174281),(148,15033426016),(149,13245334258707493216329),(150,210470662604424519479910858758),(153,5152326321277028057706164309073975),(156,1531325040523886677),(164,100617462063273),(167,828761849185181853),(170,195717969240100),(172,1612349146651091011),(174,1540284404982276118),(176,119857573224594),(178,1058466322043060389),(191,968380583385440407),(194,1585336894333050960),(195,1008894837821505688),(196,9408807860376494784662),(197,959368983734902842),(198,1008911880453062808),(199,9408915967108852539586),(200,459394102711345189),(201,9408915925874414665878),(204,55617340021346421800476822),(207,819753550150434983),(208,8781690619463602692265),(209,8781708636061336715436),(212,933476914734918036279056326741),(214,17047691390),(218,101167217672339),(219,1058442681066528931),(223,94569275629730),(224,69822882543156711306502295),(225,98967590576290),(227,13624737989),(228,4706016738280329567209666074828948),(229,38551952793794094280593498954238410888),(230,70125335413043445706031240),(231,1540287703919812687),(233,32702359267591966461027046038783956510260336836612),(234,1914091971288031279),(236,10847144907794660253730),(237,4706016738280329540182020996653205),(238,7527100343922078220436),(243,9408879931715770310831),(244,69823546725023656029962390),(245,4706053878899987038217068958916756),(246,819750800968704162),(247,1035923583082487970),(249,1035927981531652258),(252,1058450378587521197),(256,6937391252185562132844148886659141),(260,812149118703527018417911021620),(263,14499438098204019703812),(264,8781690634858913194150),(266,17114677434),(268,1044962122311393487),(272,574473698252265855907775398024),(273,70126220802706440843501704),(280,1071985917756203166),(287,22952984583),(288,1657386792661942317),(299,8671014676765800259753),(301,873800593164091519),(302,122608097312927),(305,855784546662342809),(306,1080995314088116392),(309,66526158331924),(313,1035932929870848162),(315,13577312603837364035625),(316,17047568576),(317,1369121227842879528),(324,1080987069898670284),(336,1058453127299514548),(343,3547447),(345,959367887847833747),(348,824258248618221716),(357,206716306530329),(377,12618536816799457525814),(380,7158066364011812626543),(385,7121285486198660472982),(388,102816485244949),(391,4169459615447751761993),(392,614082641869812574307917037732),(393,17114333296),(398,1612415123321634886),(399,65139311481449363752120155634839715846),(400,9372026984762365821119),(401,7158192487343716556954),(402,12987408653377698799710),(409,7932955736791659724953),(415,1053937981793280162),(419,279808000370303285935342747654),(423,65289632134584929007206536),(437,1144019871287689398),(438,8523265061247782371497),(442,959373385271623826),(445,1396146674501820463),(446,1085496717980950735),(452,8855256909476933795897),(458,3252549),(462,186922681606211),(467,7896026217644036898873),(468,12027736546106405347394),(471,109964384469141),(472,112163609419970),(474,38552277329681633377334761016601665689),(481,12027664488512367419458),(482,12027736550504854511682),(491,842272647731691668),(495,1035945575865442498),(496,819753549076562071),(499,4464621031975742414896),(500,9408708772937415934118),(501,1477227411921223688),(508,1117005968963780728),(511,999917329072120009),(519,1148547113099509926),(524,7121298993149453263001),(529,594281344819634416248291901576),(531,106115154485396),(534,269891784785365262243360538628),(536,126456052408487),(543,1657386792527847503),(544,18777313034753681551416683047986184196),(545,14462675240287337824262),(546,1148539963320975535),(547,188023938146383),(548,131956429430987),(549,594281344819634415148780257416),(568,58492968678424516077053820713075671044),(584,544968543952085028),(591,873804442729988242),(593,13577312605488510935113),(595,1071985916682657962),(596,275402994947823593608985523551801567305055614984568836),(601,140201558392990),(605,102266259726501),(607,1035932928931324066),(611,554663031731783739946193559688),(621,1843372),(622,1745068),(636,1540287703517159503),(637,869294245831581844),(638,1794220),(639,544996034964021289),(642,1040453574143418569),(644,959367887847719065),(645,15772115107),(653,1144037465621479638),(655,15772065955),(664,15385557452095024963620),(675,1612358492499927119),(683,70124376051731828506411144),(685,66526292525078),(691,108207125960685133325140041),(692,102816284008602),(698,5030631862445380626379100524970136),(699,1585320401457225797),(701,881516070650737554236553428998),(706,139654084378736),(712,11363577185613537116185),(725,8892389092256921264297),(736,1080992568865448047),(738,8855495625552864878796),(740,2555858464789129534723152861593606),(741,480378166082176798266108428434),(744,7121258459103539544200),(752,968378385838825619),(753,113261375971486),(755,815249399022035052),(760,195720318132297),(766,927837192025522216),(767,954862088324022309),(774,9371819787288971477118),(776,1148520721263485101),(777,65289410719595254227607702),(778,999917327796682898),(799,8560329705973794521246),(801,67706967197416781753049240),(803,207263646646292),(806,119860995547220),(809,65289410679062857581273236),(810,195720318197837),(811,11437526291493953937430),(812,1540282755446251587),(814,188181697009966716149051817988),(815,968391031162069145),(817,819754098429468729),(818,819742003801809045),(819,119858982117430),(820,9777125665127778091014),(822,3252489),(823,195720251088973),(824,1540278906014588953),(825,14610163604140780027908),(827,14942204997467551956996),(828,9408663734191960432790),(829,869295345343127705),(831,1071985919433949255),(834,102816686710948),(835,12544623723221774450741),(837,3456766605433942619774236396733917710283571206),(838,14093884491595690663998),(841,1540282755446349903),(843,70125113998057619821199513),(846,1585329197751713865),(848,1541591888941272553707278082113540),(850,680110068347633719),(852,3481897),(854,106663500726277),(857,927837191354384408),(861,1585320401456832537),(862,123156108107928),(863,3449161),(865,544997684500004920),(868,66526762426390),(869,106663500726289),(870,927841590474686518),(871,981891382267494490),(872,11990734953972924284934),(874,574474002033287802400930152614),(875,2679109),(877,12988048112296238112800),(879,855786745484419247),(880,103371644043195086847918174),(882,1044962120432017571),(884,873800593164091450),(889,130857655820451),(890,3449173),(894,8670987641972017627331),(897,102265856712744),(901,102761830924513524303659014),(904,1612350796187099206),(906,3514721),(909,69823657405494696363671704),(913,1058466321707524274),(914,207264452050976),(920,2089303614319446410256819423412228),(921,1008919577906888800),(922,959369537316626585),(924,195720317820963),(926,12618144956902162227225),(931,7121298997547768291488),(935,873798394140835894),(940,954869784503271508),(941,631421964218832994419017760942),(942,106115422937242),(943,195720317870121),(945,74962256302719313584382120),(948,139653681676340),(949,101167216762901),(950,6863008542919232012345),(951,954870333856481429),(953,614090803816416128959495078054),(954,9150395774467387613225),(955,574473699433001613256558190728),(957,534854781291855223646099546248),(958,810731503931039785),(961,14093884491595489140783),(963,7010605021207184343207),(965,124808261599429),(967,7822239241349198676025),(970,15168086163),(971,186922681409555),(972,8120729636),(973,869294245227552916),(976,12349513891),(978,1035952723227951303),(982,1585320401456848921),(983,1071984270166769859),(984,15772180658),(985,7379517383580169338937),(989,108208232837426736717086790),(991,9371954918371161129135),(995,66528037658660),(997,129207784693967),(999,1071983718196240547),(1001,819747501359702073),(1003,12617996332615760011289),(1005,959367887847833757),(1006,15772475570),(1007,2292152470062705267505270049783812),(1009,8560293671679284551816),(1011,1148540514955976878),(1013,1148547111153164461),(1015,1144037465285902431),(1017,981902375034560607),(1018,7822243745501468131474),(1020,14631256191),(1022,927840490963058740),(1024,15168135351),(1026,819754099503210553),(1027,1693453527530406009),(1028,864790095776915513),(1029,8043744285420178628660),(1031,981897980142665818),(1035,1540300898059345942),(1037,197368646131782),(1039,1697926885017313302),(1041,7969853728537095381128),(1043,93699942342885263777660983),(1054,2039934),(1118,2039994),(1166,8560329690579088072873),(1167,972895730301067417),(1168,65288746528717261354745992),(1169,130857655902403),(1170,14462598659850004201478),(1171,1582191371073917402547305542893572),(1172,22817710157),(1173,17114595424),(1175,139650191024182),(1176,186922681409565),(1177,104466155479194),(1179,2941049),(1180,2809977),(1181,11437445230550160171049),(1182,3383607),(1183,188180185373013794954013704196),(1184,544969643530838054),(1185,139652607492155),(1187,70124486750212318741995656),(1188,17047437371),(1189,129207314702506),(1191,195720250761257),(1192,14499483139698522718212),(1194,15033172059),(1195,22817710153),(1196,11437373172956122243097),(1198,117269973957713831009583108),(1200,3481959),(1202,94569275646117),(1205,12618009845614806229017),(1208,206716306628649),(1209,1022421581367271574),(1213,15168102581),(1214,968391031363518614),(1215,3252551),(1216,66527366266918),(1217,8523413693780588830886),(1218,1612476689999913039),(1219,4685981958111276548134),(1220,1040449725718405270),(1221,169336870731781),(1223,3252519),(1224,116560715833428),(1225,13909205359683929710617),(1226,1612349146651025481),(1228,3088753),(1229,66527836299334),(1230,3383679),(1231,3416405),(1232,824258248953872534),(1235,544968544019193892),(1237,1148524020133961878),(1238,22817710085),(1241,869297544701878422),(1243,60755311598650549368701076),(1244,9371950397727291392174),(1245,3514649),(1246,4464440851152175808532),(1247,3416421),(1248,3416373),(1250,2891897),(1251,7859218298442515480729),(1253,140200283398298),(1255,1612358493171146790),(1256,1612358493171146822),(1257,2916357),(1258,5),(1261,1585389670891126816),(1263,3383639),(1265,999917878961954969),(1266,12987016787982039982112),(1267,7121298997547902509216),(1270,193137688850243785514731831302),(1271,999917329071923353),(1272,954862087989067925),(1274,1071985919501590726),(1275,8120868932),(1276,1585320401255981088),(1277,3481929),(1278,70126220825230486764150952),(1279,2793593),(1280,66526158290964),(1282,66526158331940),(1283,855785096552456355),(1284,71939646596776409353797790),(1285,68010047216050380687458440),(1286,8191327264457543295155),(1287,15385557452095024963625),(1290,1603343596931948585),(1291,25300738068),(1292,1540287703718486089),(1293,117661368910023),(1294,186922681409561),(1295,206716306628633),(1297,1657386792662081613),(1298,8781690634857973596329),(1300,196823789453415),(1302,22818627669),(1304,27985092676),(1305,12214730806),(1306,8121057316),(1307,126045016344620517864636420),(1308,1585320401255981136),(1309,12987016787981838770249),(1310,1058450378587521199),(1311,1540282755446136857),(1313,66526158192660),(1314,3088727),(1316,81921737138232),(1317,8560311681679344820360),(1319,1612349146650828835),(1320,65289927183393321821347976),(1321,12101424440460393652249),(1322,810733705035440277),(1323,3449191),(1324,103371791662201263306391574),(1325,1612349146650828841),(1326,1148548761762881719),(1327,11363577186163292930073),(1328,959366238378950809),(1329,14610172612439680614406),(1330,544997683829129289),(1332,8120868937),(1334,11363577187812761837597),(1335,3481969),(1336,104466155479210),(1337,129205368479907),(1338,878301993499820183),(1339,1080990367292055663),(1344,11476992165),(1345,1040449724912705686),(1346,9372026982009962094644),(1347,8855473082259450224692),(1352,1071985919098478765),(1353,8855473099851636269140),(1356,911215751445790204091615789096),(1357,1333096279584350215),(1358,23575750731575332442406918),(1360,15772082339),(1361,62266800982128803282567318),(1362,128655746277485),(1364,554662426678488026637833257096),(1366,13577312605487772573765),(1367,106663836426386),(1368,1396146674501804054),(1369,24025817095),(1370,1927017100693637863179502787624964),(1372,100065961246871),(1373,1148544913002586302),(1374,869297544567750809),(1376,4464621033075992297528),(1377,968374537346662553),(1378,139653681234011),(1379,2089303612203088261587729672962052),(1380,959367887847833753),(1381,195720317935661),(1383,1148520721666203814),(1384,1035941175671111782),(1385,13577312605487772540976),(1386,1724175665335251888982071854546948),(1387,869295345141883030),(1388,66527701671977),(1391,4706088545755149233812123208401032),(1393,1058458075168858268),(1394,58640023554810111874711679),(1396,968380035307593881),(1397,122608097247391),(1399,8265105225301822791752),(1401,1585320400517308441),(1402,102770058352531977319915540),(1404,837761893560393765),(1406,70126220762172394527023240),(1408,968380583385489559),(1411,193524851810398),(1415,139653413290086),(1417,7121285486749557342374),(1418,1148544913472209071),(1419,9408879927317589729454),(1420,8781708636061672358060),(1422,8670987639222433054882),(1423,139654621511800),(1424,954871434978828435),(1425,1076460377775333538),(1426,195720653479981),(1427,973128477820549521680449536004),(1429,67103315993896003271114898),(1431,7932955736241568293017),(1432,968391031027605652),(1434,1603450795893104685),(1435,65893504667504445333143698),(1436,864791194214801465),(1437,8523224525002509721750),(1438,127008827957394),(1439,963883581633183830),(1440,954873084648562746),(1442,1076489519061254295),(1443,14124589081765086717061592231679492102),(1444,927847638929694901),(1446,1144027566728003710),(1447,8523265057399156056214),(1448,8781690634858913095846),(1449,8523301092793580413097),(1450,1040449724778561682),(1451,9408807858725817925782),(1454,102815747039386),(1455,11437526295343385714710),(1459,860287595661549730),(1460,968391031027835033),(1461,828761848849703060),(1464,102816485245076),(1465,72846303896839356083912840),(1466,117659959255191),(1467,107602220121856116385284149),(1469,64079746962663682528739474),(1472,869289847248199844),(1473,9150666023437828227180),(1474,9372063005311704694879),(1476,927851486079336520),(1478,9372026976514685665375),(1479,8486511197879192567903),(1483,959372835650158745),(1484,1053934678895403045),(1485,55617229322867031479206024),(1486,1049460773398061253),(1487,106115154485412),(1491,129207784431791),(1492,131957099847792),(1495,13135225826743652696132),(1496,17047568570),(1497,128655343738938),(1498,15704998015),(1499,71032361864182091096711346),(1501,1116998272919437369),(1502,13208377722364716572713),(1504,9371765743541136859193),(1505,837768498012176421),(1506,7933059328929609195673),(1507,1144045162403938474),(1508,103371053621283938575827002),(1509,28253528084),(1510,8855473085557985108026),(1511,139654621249656),(1514,13873095594086592053374),(1515,1058456975925788847),(1526,139652205330516),(1529,9371954898027645567102),(1532,69519950035412661203927202),(1533,572023680713678886),(1537,1017932277471527099),(1539,1058470170803527853),(1540,129206173671587),(1543,12886425727),(1544,17047224506),(1545,15503630499),(1546,828761849185280169),(1549,131953878622320),(1551,129207784521903),(1552,128655075303478),(1553,614076294640320210780992766100),(1555,1855588611807969401),(1557,100617462030500),(1558,8265105217605241397306),(1559,58640023550306512717234322),(1562,106663500800151),(1563,123157785600096),(1566,124806113853605),(1567,76775645041156704616169674),(1568,81921737138244),(1569,959372836052836505),(1574,107601113317211693811941429),(1577,1040455773703495846),(1581,1040455772025512107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2172469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c1e481b50395 0x76c0f581c9000e 0x1e087830b0092 0x8840de843700d5) (w 0x394024807d0eee 0x194c05e80e70382 0x43c18580070302 0x72400b8ade8393)) (q (w 0x1f40738181138e 0x7040878049000e 0x6e41498b7a800f 0xeac21b84028393) (w 0x4440e4809b0397 0x277c0ae41db82de 0x181c005874911a2 0x233c46d810111a6))) (q (q (w 0x7ae30389148017 0x18f43a58b1d176a 0x2c4998477133e 0xf7c1c884db002e) (w 0x44403481db0f4a 0x5c432980a5017a 0x1f406f816f0302 0x43c064830b0092)) (q (w 0x1c2bf8b750382 0x37e01f80028017 0x1dec07c810b0369 0x43c18580490016) (w 0x3e414a84fa8017 0x2c4e380bf0302 0x3e605f84fa8017 0xd3a0dac4270015)))) (q (q (q (w 0xe041d58b490792 0x26c0de820d00d6 0x2f408581c90fea 0x38414780f9036a) (w 0x43c18580490016 0x60c329400b800e 0x1aa07cc30b017a 0x7cc20185d10756)) (q (w 0x14820dac07f089a 0x3a402481b50c96 0xe41e5863d01ce 0x2f1407c80e30392) (w 0x1c2bf80df0016 0xf2c595810f0382 0x39c07c81c90072 0x2c5e280e301d2))) (q (q (w 0x15e45fc4007821e 0x17441418b9f0d2e 0x127c0e5806b037a 0x2dc05f80f90392) (w 0x12418580070246 0x99c2cf8bb08017 0xe4c1c8821704de 0xa0431e81611266)) (q (w 0x184c0c083c90022 0x2fc07c81c9093e 0xc2c0038123016e 0xac430140398092) (w 0x72424f83930072 0x48c05b80bf01f2 0xde400380490616 0x88201cc0070c26))))) (q (q (q (q (w 0x16427e8003037a 0x4456b8039007e 0x282c00583cd0792 0x72424f86130302) (w 0x48c05b80bf01f2 0x2e024830b000e 0xe628e803f0a45 0x1660de82830d2d)) (q (w 0xc2c02483b5043d 0x43e1a9841881f3 0xc2c05e8183136d 0x43c0f94183800e) (w 0xe431a410f8406 0x3e403f826f04da 0x12b425b80071356 0xf240e641b58016))) (q (q (w 0x127a0e0c3ab0022 0x43c0e041cb816e 0x2dc08c8aaf01b6 0xc2c024821f0016) (w 0x1a5c0de806b0372 0x99c5e340db8306 0xa440c081b504de 0xadc4db80f90c02)) (q (w 0x12410f80db084e 0x127a06dc0070616 0x1e6c14a81810382 0xc2c02482b7136e) (w 0xac411040f9800e 0x10dc5258603051e 0x3e405b81c9093e 0x36c141828100d6)))) (q (q (q (w 0x2c25a830b0092 0x81c4d040db8306 0x18b40f5410f8fea 0x1bc44cf899d0e96) (w 0x117408085ad08ee 0x18f428d87ef06e2 0x2dc24f8011014a 0x18041cb41b58672)) (q (w 0x8340da83808373 0x4420981b90236 0x72424f81190616 0x10540d1411b816e) (w 0x8341c0834d0226 0x1f42f48069034a 0xddc0ba41a38c7a 0x68c3428217027e))) (q (q (w 0x7cc08d863d0a36 0x46406f830b021e 0x43e05b81c9093e 0x694089853b0b31) (w 0x9a41a58357042e 0xa041c0826d04e2 0x4640e4849f021e 0x6e2087c30b016e)) (q (w 0x1e6c14a849f0866 0x43e185810f056e 0x7240888c2b04e5 0x2dc08c81bd0ba2) (w 0xfcc08781dd00d6 0x192406d83fb07fa 0x12e4003830b0092 0x2c25684b5096e)))))) (q (q (q (q (q (w 0x15e402c40078306 0xeac202400b800e 0x3e405b849f079a 0x15e457e8223086e) (w 0x1ac003830b0092 0x2f1a003c1830016 0x2c8420285610ac6 0x12ec0e18065018e)) (q (w 0xd341ac84b5023a 0x1a5c2f1882302de 0x1c1bb8379043e 0x2e024830b0446) (w 0x1a8202cc61b1225 0x17dc39c823d03ee 0xeec49340db8a8a 0x7944c140f98772))) (q (q (w 0x4462d3895c821f 0x3cc00a84df0761 0x46660a806a8227 0x46e3fc8943114d) (w 0x5be30c861b11e1 0x60e45189d1113d 0x5c408941a38c3a 0x21ea089c499092a)) (q (w 0x187444d41b58c3a 0x22420e1c8f70383 0xfc44241c98c36 0x13c427381cd9122) (w 0x2fc23b88dc83b7 0x2c8c2b541eb814a 0xef409589d083e3 0x80e11785988257)))) (q (q (q (w 0x1c2106c61b1699 0x206c2aa42218c8a 0x1ff452f86b2844b 0xb6c17f830b034a) (w 0xdc2f1821f0436 0x86e008800f001a 0x27a06ec57301b9 0x18f4106422b8c32)) (q (w 0x6945028b88841b 0x86c10b80df0af2 0x178c1ba875906ee 0x44007800d006e) (w 0x8aa11bc22107f2 0x180411b85cb01a2 0x2d34305874b1382 0x1b3c11083f90c7a))) (q (q (w 0x340078011041a 0x85a068c6b30616 0x872115c2830492 0x7640d2854b0006) (w 0x404b898f0556 0xb1c0fa868b14c6 0x282000c107058a 0x170c2de8ad116e6)) (q (w 0x3c00680370bc6 0x25e31e8b4d0022 0x12242a682f90b8d 0x25c03680010e6e) (w 0xb42f18629020e 0x1d2c4e086cb006e 0x4410686cf13be 0x1acc185800d001e))))) (q (q (q (q (w 0x182c3a4893d058a 0x2d3430c822107f2 0x185459f40018c7a 0x431684e509e2) (w 0x2d343058749133a 0x192c399822107f2 0xce4006800f0022 0xbe400c40018c7a)) (q (w 0x13dc316802d8c92 0x1d244ce83390002 0xfe431e8b4d0c16 0x4432587330442) (w 0x13f2000c00d001e 0x187437483290456 0x2d3401b85e30002 0x1ff410686cf0c7a))) (q (q (w 0x3406886b30616 0x30ba000c00f0022 0x44007800d15ca 0x1b3201bc63d169a) (w 0xb2000c0370002 0x2d34008800f001a 0x18645a6402d8c7a 0x86c3ac40978c7a)) (q (w 0xc27e828309a6 0x2704008800f001a 0xfe431e860b0e96 0x288c32e40038442) (w 0x1e0c0be82410bf2 0x2e2427289e508ce 0x1ab42f189830c2a 0x18f45a681f50d96)))) (q (q (q (w 0xdc366864b0e66 0x3c00680110032 0x2cfc069881e8033 0xc06e85350032) (w 0x178c0168097013e 0x1c543a88a6f007a 0x1b3400086cf0ea6 0x182c3a4899d006e)) (q (w 0x2d34106822107f2 0x3c32587330c7a 0x1d3a000c011001a 0x1ff400082e1006e) (w 0xfe4008800f001a 0x3c24f40018442 0x1c4000800d0022 0x51c122842c8003))) (q (q (w 0x269c2a287990556 0x51c12280628007 0xa00cc2ab054e 0xb9c36586ad0636) (w 0x25c43a589c1137e 0x17f40d8822107f2 0x1c424f87fd0002 0x96c0068011001e)) (q (w 0x6008800f001a 0x600084b31699 0x22ba006c5a1118d 0x1f8c211400f8c36) (w 0xa4459b8a708023 0x1914007883c805b 0x16dc479400f8076 0x20ca01bc62d0c36))))))) (q (q (q (q (q (q (w 0xd9c000403b874a 0x29440b3808e807b 0x18e02489e301d2 0x1c645d803f115d) (w 0x7b2047c61d0c46 0xbc41994097832a 0x28658c8634813f 0x2068c2470121)) (q (w 0x46203bc07900ee 0x1da03cc2ff0fb6 0x16c4488407580ea 0x125c1e984c280ef) (w 0xb9444840dd893a 0x72c15b41199086 0x51e30085370a72 0x20e5c34d0001))) (q (q (w 0x7b62ea81d98bae 0x225a106c34d0651 0x86431f421b8c46 0x88611a8b5c8433) (w 0x22d20a7c14f030d 0x146400041878c3e 0xd8c1b080008457 0x26fc4cf857a846b)) (q (w 0x91630d88ba846f 0x36a02cc05911e5 0x2cea06dcb250b52 0x10e4241424f923a) (w 0x8462ea821084a3 0x94e2cc84550b39 0x212dc291065d 0x1d2134c5cd0b9e)))) (q (q (q (w 0x31415b426d853e 0x2f417882b684df 0xa4c14a807484e7 0x13c401f887884fb) (w 0x14a2140c86b1016 0x1592143c52b0882 0xec41a41f183e2 0xd24381885e8077)) (q (w 0x1b7c048428b86aa 0x91c1944091852e 0x24614b83810122 0xb4a146c64b1011) (w 0x1d74048816101c2 0xa2c31e801d1092 0xa5c31188488123 0x2162048c8530122))) (q (q (w 0x1c8c01f885f0c32 0xfc00e8849052e 0x201416d828b0122 0x211417488291012) (w 0x2464048649051a 0x2b0c074867b03d1 0x52c01640e1851e 0xa445b8832f013a)) (q (w 0x5bc56288f6813b 0x28e05180748297 0x22120b0c2151761 0x120a0b7c87b0c46) (w 0x44c0f4c1710cca 0x7c2089c4950932 0x856147829516aa 0x20efc1df1305))))) (q (q (q (q (w 0x11d2145c5d90bb6 0x52a01dca1d0076 0x191413c428d8c6e 0x1eba146c28d007e) (w 0x14e403a429587b2 0xa4c10a429f8a6e 0x76c44142158c02 0xacc14f41db910e)) (q (w 0x38c59e42938c02 0xa7e32288b681c7 0x2862153c2dd141d 0x9c479803f171a) (w 0x1214303874913be 0xa7c48889050a4a 0x514295429f9192 0xd04083862c828b))) (q (q (w 0x2ec124802c855b 0xb60a884dd09a6 0x54600085d51411 0x1d2136c29d04d9) (w 0x54214ec5e1140e 0x16dc52d415184ae 0x1e543d8807484af 0xace3f384948563)) (q (w 0x16a163c0491241 0xe603f807b0072 0x16e1e784ad0935 0x4ea079c01301e5) (w 0x4c09f42cd8026 0x3de00a80f68027 0x4fa09dc0150275 0x54063413f802a)))) (q (q (q (w 0x25604a8074802b 0x1d2063c29b00e9 0x2dc03a4137826e 0x2e605c8074816f) (w 0x1d2077c0ef00e9 0x2ec03a41318262 0x2ee14c80c680eb 0xa3c04f40c796a6)) (q (w 0x9ce1478272813f 0x2eda14cc1310645 0x17ac099429b8176 0x36e02a80da8267) (w 0x26a0e9cab303a5 0x18a04dc5370a72 0x1eb2031c2fb095a 0x1fe445342dd89ee))) (q (q (w 0xbf64ef80d485f3 0x224a183c4d30ff1 0x147c03a430d8c8a 0xb4636a82d08647) (w 0x4ea193c4390761 0xb3209dcc3502d2 0x2a8a09dc13b02d2 0xd4c0004331851e)) (q (w 0x38c10c433586a2 0x38e24c849501ce 0x866288850d0001 0x3bc16785370add) (w 0x145c11542cf8f9e 0xcee1788ac88457 0x23421a7c53701dd 0x300a1a8c8390166)))))) (q (q (q (q (q (w 0x118429443558a6a 0x3f4295435789d2 0xac207ec4e702ba 0x13c403843598a3e) (w 0x95432e407189ce 0x8f62fa85fb047a 0x1d444b081a30f75 0x14dc29c80748347)) (q (w 0xc9e193848286c3 0x1c9a1b3c075056d 0xd6c0004369854e 0x10821adc32906ba) (w 0xdbe2cc859d08aa 0xdba1b8c26d0c05 0x120a1bac0170a7a 0x118c04243778172))) (q (q (w 0xea436b8044810b 0x181c4cc85fa86ff 0x217c5a38842870f 0x29415e82ff0602) (w 0xe360d288250fe2 0xe341c7ca170c0d 0xe8443c854511ba 0x1d2c4df854311ba)) (q (w 0xe3645d89150c0e 0x26f21c9c23b09b9 0x119c11e80210196 0x210c3398395008a) (w 0xaf405280bf0726 0x11cc41287ab0fe2 0xe4e0d28b9f1122 0xb2402281f707cd)))) (q (q (q (w 0x8433980cb072a 0xc0442f8843035e 0x1fc41c982db05fe 0x1d4453788250f56) (w 0x11cc3038749127a 0x6be0d28b9f1122 0x14144c4817101e5 0x3cc33888ea81e7)) (q (w 0x1d442182ff0f76 0x18344668b97056a 0xe0c1cd838504fa 0xe345cf8891035e) (w 0x258445d890110f2 0x150c3a489df0ea2 0x1d2c4df8545034a 0x3ce48989150c0e))) (q (q (w 0x75447589891211 0x5ec29387df0cb2 0x1fc408281090192 0x6be23388cd0f56) (w 0x6c47584a10905 0x6ba1c1c4d311ee 0x1d244ef875105d2 0x6be30387531376)) (q (w 0x15e40e285531211 0xc2c0248697042e 0x85c14184dc842f 0xe0c05281af1086) (w 0x25842398045070a 0x181c3a489df0ea2 0x209433983950732 0x6be23388cd0f56))))) (q (q (q (q (w 0x11c0d7870b11b9 0x8f433984670cda 0x3cc0d881b310be 0x240441287ab0fe2) (w 0x1d44537899f1176 0x26fc2a18545034a 0x245448986070e96 0x224406582c881e7)) (q (w 0x7dc43c8005173e 0x9ec56c81a705d6 0x2a74531806d0d6a 0xe1c21f815704aa) (w 0x10a451185770a5e 0x1fc40798055073e 0x22ec48088250f56 0x1d2449e875114de))) (q (q (w 0x6942a187530e2a 0x181c3a589bf0a8a 0xaf2002c913122a 0x21e4065c30103d6) (w 0x1b435a827b15b2 0x5f40bc843f1086 0x20943f8852f0a52 0x6943a98715133e)) (q (w 0x1443a589bf0a8a 0x29bc2fa838704aa 0x245448986070ea2 0x55e26988f681e7) (w 0x1140bc81d50da1 0x6c32c852b06fe 0x20943f888eb0fde 0x1d244ef87511202)))) (q (q (q (w 0x14c30387530e2a 0xedc2634045898a 0x19a2029c2170092 0x424484804703aa) (w 0x1aec174898909da 0x14c4218a5502fa 0x137426f80a50506 0x131402284a10906)) (q (w 0x20943f888dd02ae 0x26ec3a889611202 0xe6430387530e2a 0x217c15188cd0282) (w 0x20943f881b10e16 0x2454303874b133e 0x1d8c2054045834a 0xad417f804b0806))) (q (q (w 0x2c446e4047941a 0x1d2c4cf80cb1086 0x14e48a86071176 0x1fba023c4a1008d) (w 0x1394029804709a6 0x32c421817d0a56 0x118c466804510f2 0x14079845f08ce)) (q (w 0x15142a181a50732 0x267c4df88bb1202 0x181c3a987150e96 0x2b52002c9151226) (w 0x3340e940459262 0x13a429440478d76 0x191c305405388c6 0xad415d82db014a)))))))) (q (q (q (q (q (q (q (w 0x336136832e8197 0x120a079c137065d 0x27da061c3ad0186 0x1d2c4cf8797008a) (w 0x12fc19940458c0e 0xb2a084c28f1586 0xeb424141419326 0x2084322880282f3)) (q (w 0x7563258802835f 0x2c4a10bc28f07d1 0x1c94303423d852e 0x75440880870116) (w 0x27bc22b8334810f 0x22e0748b2f12fa 0x6ba0eac5af1581 0x76c1794087810e))) (q (q (w 0xa06140886e835f 0xcac53987b10261 0xd44c042cb86c6 0x1f12179c7ed0066) (w 0x19143e443338c3a 0x22c1e580ba86c7 0x181c3f6408b8cbe 0xbce1b182f28707)) (q (w 0x1f621c6c0310591 0x12b407143938c36 0x1f22071c57907a6 0xd41f543958c7a) (w 0x24f41c64035805e 0x1f221c6c0330e92 0xc24082439b8692 0xc41cd809f0f6a)))) (q (q (q (w 0x7fc0d287531376 0xbc01987510d52 0x1fc4199838d0f82 0x2a6c3de402f872a) (w 0x18243a886a9005e 0xe4a017c3630fda 0x1ed43de87c901c2 0xb8c17582e70f82)) (q (w 0x1fb417987e1005e 0x33c1ca87f106c6 0xe0a017c3630fda 0xd43e6409f86c6) (w 0x27ec4ef823f01c6 0xbcc3f087510e92 0x27c01787b90fa2 0x93c372834e813f))) (q (q (w 0xf4c2bc82f5021e 0x38432b87c081c3 0x27ec49e80350f9a 0x181c06787510e92) (w 0xbcc3f080330062 0x27c3da802f0f72 0x1f243e883630fda 0x134c1c987f0805f)) (q (w 0xbe01787c90c7a 0x2e5c4ff8477109d 0xc0415b80a5000e 0xce14887028063) (w 0x9f401ac0bf02f1 0xce0038032813f 0xc4019863d10bd 0x18f44974031800e))))) (q (q (q (q (w 0xb8c00382910eda 0x12d401a40338062 0x267c09c403584fa 0xcc18086070e96) (w 0x2e5c01882e31102 0x6ec05b40318066 0x1f1c445894b09fa 0xadc15a81a51502)) (q (w 0xce324888d0602 0x224401982910369 0x5ba019c007007e 0x2202019c0330522) (w 0xadc5cb80a51486 0xce01883010066 0xd2c538825f0701 0x2fc04f82b6819f))) (q (q (w 0x229a04fc301096a 0x290c32640e18c46 0xadc05281eb020b 0x1d2c4cf811b0522) (w 0xc404f83010c12 0xa440b2827c821f 0xc040f582b7057a 0xa440f582b68273)) (q (w 0x1d2c4cf813902c2 0x186409cc3010c12 0xada0b2c031021e 0x187445082911492) (w 0x4e4180816511ae 0x3ca0b2c031021e 0x2af411781bb1296 0x11c4451416f8522)))) (q (q (q (w 0x13c4521852b0286 0x4a43c08899112e 0x13f411d816f0c3a 0x1d4c4ef871502ca) (w 0x3ec32486090e92 0xc4325810f0272 0x97c068410f813e 0x43e31e810e81a3)) (q (w 0x1f2c62981330b09 0x24f41648521038a 0x12643a480c901ce 0x9f450683cb0c12) (w 0x4ce25686010522 0x6fc2c1819b0add 0x100c086805b08b6 0x1fc1e780970802))) (q (q (w 0xc841c0410d895a 0x2a042b7859d04ca 0xc040a383d312ca 0x30fc0a54139800e) (w 0x10cc0868139187a 0x138c03484370872 0x4cc15b82b5017a 0xcc01883010c0a)) (q (w 0x1c0878bc50c7a 0x29c40d18608817b 0xde405b8197021b 0x126c1db83d30796) (w 0x18f425680310a42 0xad40c08007021e 0x2f418082b70216 0x160c0a3856e8273)))))) (q (q (q (q (q (w 0x16c04b87e308b6 0x42c09c807f079e 0x181415b82b5022e 0x43c25680070602) (w 0xcc0188133017a 0x1924003810f0c7a 0x9fc5eb838080b7 0x86406784fd0992)) (q (w 0x2f6324830101d6 0xce41e586a50935 0x92c0dd8381016e 0x12b450682b509fa) (w 0xc430280bd0602 0x2832019c10f0066 0x181401982b7017a 0xce08784ad0602))) (q (q (w 0x2834540894b01d5 0x192415e82b704fa 0xf2c3d080b6817b 0x432008c4ad0022) (w 0xad41db83791502 0x37c0088a0d0936 0x2f408b810b1506 0x16c01f86490066)) (q (w 0xc400383010c0a 0x1262008c10f095a 0x39c09040318276 0x192c00840338302) (w 0x16e10881d88023 0x2f62bc853502a1 0x33e2cc8c5b00e5 0x67c10582070579)))) (q (q (q (w 0x9f4147856f052a 0x22c403888ac81bf 0x3ae043873080e3 0x4360178087068d) (w 0x19da087c08712a1 0x21c0364117810e 0xbc02e406d805e 0x21c531405d810e)) (q (w 0x21c4924133805e 0xbc1074139805e 0x54601787de828f 0x2ad20b2c02f1539) (w 0x21c563416f810e 0x66e017844282f3 0x2be043802f015d 0x4b601780870259))) (q (q (w 0x8601780870041 0x68e0178087063d 0x74a0dac0870cb9 0x21c59341d3810e) (w 0xbc043806e83b3 0xbc04380f480df 0x7ae0438a3681eb 0x7fe043802f0951)) (q (w 0x2b5200cc0870031 0x1722103c02f010e 0xa105c087005e 0x21c07c4003810e) (w 0xbc14340f9805e 0xbc0438236841f 0x44604381108433 0x27b206dc08701b5))))) (q (q (q (q (w 0x24fa11bc02f010e 0x21c023423f810e 0xbc0438044808f 0x11630d81ac805f) (w 0x201442e8775111d 0x139c01f88f4810f 0x93e47f88e9170a 0xd6c079841d1811)) (q (w 0x3ce124894b0176 0x6203bc0771219 0xb84445425f8b46 0x279a132c90d10e6) (w 0x9fe03f82f5066a 0x7ba03bc28d00ed 0x18d416c82ef0abe 0xf82143c97b12e6))) (q (q (w 0xd9401e428d82e2 0xbae12684dc807b 0xcea179c30516d5 0x9443c54305851e) (w 0xc2628b83fe84a3 0xc7e05f82f309b9 0x4ca190caeb0a41 0x6e4136433392fe)) (q (w 0xcee32288ae8373 0xd1e10e824b043d 0xa21a7c6c311f9 0x8b41ba402985ce) (w 0x8b626f84dd09a6 0xd6e48786c31225 0xd8e31e864b0039 0xdd605c83cb098d)))) (q (q (q (w 0x2cc409183ad02fd 0x137c11685c506ea 0x2e40bf812286eb 0x12411683750a76) (w 0x134c32583630616 0x2e4128837686c7 0x125a128c53b0a7a 0xdbc11480010f96)) (q (w 0x247c150437582fe 0x2cc401983750716 0xf5437e40338616 0x10641a982a086eb) (w 0x2ac085849a8543 0x14845d38c1f0e8e 0x2e41ba82a10002 0x8b414180330902))) (q (q (w 0x18f432584dd09be 0xce185825109a6 0xd8c31e84d305f1 0x47c201410b894a) (w 0xdd459885c50642 0x12941d683cb0a76 0xde41b98120823f 0x9b405c817f0652)) (q (w 0x134c116822f023e 0x192c08584dd09be 0x125205cc4a50c7a 0xdbc055841b0642) (w 0x2992055c22f180e 0x2f3c44a889d0316 0xcc5f98c1b003a 0x137426f84d30156))))))) (q (q (q (q (q (q (w 0x191425280b904a2 0x46a019c63d0c96 0x134c46f40ab8c7a 0x23fa05cc12b0c36) (w 0x191405c8567126e 0x8da05cc5b70c96 0x3ac085c25902b6 0x26144e781590c5a)) (q (w 0x18744b0899d13be 0x181c36487510e92 0x232c57788bf0f12 0x192c32285b70172) (w 0x23145c78a648173 0x192c05c88f9120e 0x2e632480330c8a 0x47e473829f11f9))) (q (q (w 0x1d244ef802702ad 0x233448488eb0c0e 0x47c05c89151202 0x192c32286490066) (w 0x169c0e940278c7a 0x694053800502aa 0x26fc48987ab1702 0x1d444b0874b1382)) (q (w 0x8ec48a8909143e 0x7fc08781a2814f 0x217c52980050746 0x8bc276817d014e) (w 0x2994029852f0476 0x240423387ab09ba 0xba432489130c96 0x1d444b089fb14de)))) (q (q (q (w 0x233450f87530e2a 0x191431e89151212 0x210c26988f70156 0x29e013863d10f2) (w 0x230441c846715e5 0x21b2055c4d311da 0x7fa05cc61b09a6 0x2ac2db82e905ba)) (q (w 0x230447788390f26 0x29bc05c89610c36 0x1d4c38a80590ea2 0x9c05384d30c0e) (w 0x4a4324864b0c7a 0x134c58f80a70c96 0xada013c63d0c8a 0x7e404e8373005a))) (q (q (w 0xa4426984dd045e 0x276180850880b3 0x16431e84d30235 0x6540f74027804e) (w 0x1ce1338072814f 0x2002055c36914b5 0x79c11540b98a6a 0x4860d88590823f)) (q (w 0x1ad200ac01502fd 0x954276827b00da 0x169c23283870a52 0x15602a83571446) (w 0x21f2095c28f0fb9 0x9f415841558c7a 0x222c01f866682af 0x5f61e9849c82b3))))) (q (q (q (q (w 0x111c21f86931581 0x1d244ef875114de 0x90c215810e82ff 0x4e20c5c5f90bee) (w 0x62c2fc854f087a 0x35e06b81788317 0xb9445780071071 0xcc2003c33b11ea)) (q (w 0xcd41c0814f02c6 0x72a0a7c2ed051e 0x116c00041638696 0x214a0b9c27102e6) (w 0x3145b8417989fe 0x19aa0cac2f11266 0x122a021c043028e 0x22ba0a3c15b02be))) (q (q (w 0x22c429415b8c96 0x8f410b81c28117 0x18f447b415f85da 0x1fe20e1c6190347) (w 0x18f447b82b70522 0x1c08241cb85fe 0x23440d28a051182 0x23d43fc80590d0a)) (q (w 0x18f447b88850676 0x29417f81c311e2 0x23bc2db81790396 0x1924479833b11ea) (w 0x1e442863d11ee 0x23dc30182910381 0x23c431e80070a6a 0x2fec47740078386)))) (q (q (q (w 0x1c0af81c50256 0x1924479863d11ee 0x70c478833b11ea 0xadc17f81be800f) (w 0x2212082c2910576 0x20e417082e70116 0x1c4368a1f0c12 0x1ba045c33b11ea)) (q (w 0x181c3a889610132 0x57e3fc81a280df 0x12520bcc63d0295 0x7e426e41a389ca) (w 0x5c414b8a748387 0x70c136849512fa 0x26740d180370672 0xcc250808b0e92))) (q (q (w 0x18f447b8649000e 0x5e42a5802702be 0x267408580368117 0x181c364874901d6) (w 0x237c3f783bf0a8e 0x15442a783b70116 0x23d418d815b0f26 0x18f447b85b70676)) (q (w 0x24dc0af864911e6 0x4e2045c33b11ea 0x4342a881eb04b2 0x1c4368793028e) (w 0x25843a5815f0636 0x1d244ef81cf0ea2 0x237c0ad88ed0c0e 0xcec47a808b11a2)))))) (q (q (q (q (q (w 0x23dc3f7803681d7 0x1d244ce80eb0c7a 0xcec47a88f30c0e 0x17d2075c64902b6) (w 0xba4081852715ea 0x12b4064883906a2 0x23041db8495093a 0x27044cf8a6913a2)) (q (w 0x1d444b08a6f0e96 0x23d430387531376 0x23440ad88ed0676 0x23dc47984e50b6e) (w 0x12440da818a8207 0x2ba4442834314b6 0x1b1419b80ff1072 0x9645928a23022e))) (q (q (w 0x40c01b85511262 0x1e4c31e88f70b6e 0x57c18d800710da 0x1d2c4cf89bf01d6) (w 0x26743a8896114de 0x192447986070e92 0x56c476833b11ea 0x250201bc08b11a2)) (q (w 0xce40b18211038a 0x8cc407408b8a6a 0x9b419583290262 0x2e7426140eb94e6) (w 0x8bc2c981b909ba 0x5a4073832b065a 0x7142b7856b00b6 0x182c3a4893d0592)))) (q (q (q (w 0x14d424a849d0192 0xf64075405b85c2 0xb84045805b07b6 0x23d4003886d02b6) (w 0x16e01b88ef0676 0x139402d80b91109 0x23bc0ad88ed0fe6 0x2d145a840ff806e)) (q (w 0xdb402f80bb01e2 0x14d40f28211066a 0x23dc07f81c08207 0x3fe31e814b0c7a) (w 0xdc47780610ff1 0xe0432480d0821b 0x186405c88f081a3 0x23dc086801d1136))) (q (q (w 0xdc47780070c7a 0x16c0a5411782b6 0x45c442861d1136 0xaa202dc63d11ee) (w 0x2b2a08bc1450286 0x17408b81510222 0x26fc0c2852b08c6 0x1c5417e874b1382)) (q (w 0x267449e82ad0ea6 0x23cc170860b0e92 0x237c0ad88ed0f26 0x3fc31e88f700b6) (w 0x1c436833b11ea 0xa02dc8850c92 0x18442980ff8362 0x23dc3c987f90636))))) (q (q (q (q (w 0x27044df805b0c7a 0xdc477860b0e96 0xcec47a800710da 0xb9c0868852822f) (w 0x18f447b805b022e 0xcec47a800710da 0x436498847080b7 0x56c242863d0a35)) (q (w 0x1f2c290411780b6 0x2342098c53502b6 0x6ac0d984dd005e 0x1e4c575822f0006) (w 0x1d2c4e089bf1292 0x2214170811b0c12 0x21b430c88f10206 0xcec47a88f7000e))) (q (q (w 0xdc477805b0c7a 0x23c4098811711be 0x16c31e88f70c32 0x162208dc03711de) (w 0xf642b583151506 0x3ac3ae819f01a2 0x59c0b8825d15d6 0x70403e834d02da)) (q (w 0x237c31e88f70bd6 0x23c429a805b022e 0x18243a589bf142a 0x214c19d88f505ce) (w 0x23bc003886d0236 0x200406740d1806e 0x14841ed845b18a6 0x2854478853501a2)))) (q (q (q (w 0xb9c304874b137e 0x56c08d88530382 0xcec47a800710da 0x45c46f863d11ee) (w 0x1e01b88ef00b6 0x1e003864911e5 0x18f4003807f0f7d 0x1372003c15b00b6)) (q (w 0x201bc4a7045e 0x4ec169405b879e 0xbc41af82731396 0x1c45740cf8522) (w 0x8bc142824c800f 0x3ae0d6891481a3 0x1a08bc30d1149 0x142c0774045808a))) (q (q (w 0x11208dc2970f62 0xc2022c63709a6 0x9b4603894b0722 0x8bc194832d0c02) (w 0x3e022800e8063 0x1160398b670659 0x4c6456896b1061 0x22f209dc197067d)) (q (w 0xa3424c400f801e 0x64c1454145892a 0xf2c146897c8297 0x1a0a8c27d141a) (w 0x34464415b807e 0x57e0fb8190801b 0x22e20b3c22704b5 0x28f20b4c00f1672))))))))) (q (q (q (q (q (q (q (q (w 0x180a0b6c22b0c66 0x1d4193417184fa 0x62e007858282f3 0x16020c8c00f0b11) (w 0x3c4834193801e 0x67e0078840832f 0x236a0d1c00f10ed 0x3c26141ad801e)) (q (w 0x70600788e88367 0x232a0e5c00f0981 0x3c48841e7801e 0x7fe007888e83ef) (w 0x243210bc00f0629 0x3c3274227801e 0x8f600788b8846f 0x23fa121c00f0f4d))) (q (q (w 0x3c42e424d801e 0x956007831884a3 0x1dca12ec00f062d 0x3c5e74271801e) (w 0x9ee007831084e7 0x2e0a142c00f17a9 0x3c2ba428d801e 0x160078004853f)) (q (w 0x308a06ec00f01b9 0x3c12742a1801e 0x21e0078086849f 0x992154c00f1775) (w 0x187408b400f801e 0x18745e6862c84cb 0xac630c8226855b 0xdf4000835d05a5)))) (q (q (q (w 0xd7445a8973052e 0x1c30e88930c32 0x1ec16d88bb0c36 0xaa4174883101ca) (w 0x133c00342dd8c72 0x2d440b9849c85cb 0xb5c30080bb07b2 0x22b20b9c1e51676)) (q (w 0x32449c80710916 0x66217cc06305af 0xbe4024821d068e 0x20c416d82a91012) (w 0x21920ccc86505d2 0xab445d421d85ba 0xaa419c803d06ba 0x152c53b8550855b))) (q (q (w 0xbe6047889285bb 0x267415682d3052e 0xb6c10e86070e92 0x20c403180710a96) (w 0x7842f1886505d2 0x8760cc88090552 0x12241db8a2d0809 0x1d2c3a4899f13be)) (q (w 0x12d445580710c0e 0x12416d807d1552 0xba44188063115a 0x219440482a908da) (w 0x6a400342ad843a 0x258416e88bb007e 0x22ac15686070ea2 0x87403e8aa9096a))))) (q (q (q (q (w 0x22b402488b105b6 0xaa4174883100c6 0x6640e288651012 0xba4418806305ae) (w 0x66640482a910ca 0x22c43c2810d1155 0x12d458382c6821b 0x2c9424580c9021a)) (q (w 0x26fc4cf89df0e2a 0x181c3a587490ea6 0x1c40cc857d116e 0x20241548063115a) (w 0x219417488311162 0x1c54038869c80c7 0x43645886070ea6 0x22a445b8a651161))) (q (q (w 0x234455419980c6 0x66427289ef093a 0xaa445b810d01d2 0x1d444fd82e91062) (w 0x22c403188a90c0e 0x3cc068406390ca 0x22d430d800709fa 0x18e445d82f90c32)) (q (w 0x18e03188090552 0x303a046c0e902e5 0x123a068cb3b052e 0x3240728b450cfe) (w 0x79430c88b501a2 0xbe2068c08d115a 0x1c406888bb159e 0x181c3a489df011a)))) (q (q (q (w 0x20c403188b303ca 0xaa416d886505d2 0x134400340639012 0xfc30f800681a3) (w 0x3ce45a827901cb 0x3aa048c09104a1 0x1e3c0d6410d9782 0x6663d981e682e7)) (q (w 0x77a0d4c3a70381 0x7c12141df8a72 0x23617d808c803f 0x8420eec2ff03b9) (w 0xa4410642118a6a 0x87629b8b50841b 0x81a156c53b06e9 0xbc408440238046))) (q (q (w 0x81e1c2837e8213 0x35a01fc03f019d 0xd40a840cf81b2 0x2e2bc800a81af) (w 0x37a01dc4730075 0x13c06d40d98c02 0x5c1ec81f0809f 0x105c00340db8a6e)) (q (w 0x54620f800681bf 0x1a0f8c50d000d 0x144400342d7883a 0xbf626a800685bb) (w 0x1a186c4d3000d 0x4bc0034135826a 0xc462668006825f 0x1a18ac4d7000d)))))) (q (q (q (q (q (w 0x131428d4007826e 0x4f6262813c826f 0x109218bc4c50841 0x13141664319898a) (w 0x4e2628012859b 0x138a09fc4c5027d 0x128406b4321898a 0x13e028804e81af)) (q (w 0xde1848235006d 0x1662028c63d10c9 0x16a43af407380e6 0x2c5402b8000864f) (w 0x15e08f8abb0c6a 0x1272195caa5116d 0x177408f83db059e 0x2dc179411f807a))) (q (q (w 0x11440d980a10212 0x3bc24e8497079e 0xa3c55086030a76 0x8ac31a803d14ba) (w 0x4c0a541098c76 0x167418b8067031a 0x65400b853d033a 0xb4c17780a703de)) (q (w 0x18c4012826301e2 0x56c08485d90516 0x4e31d863d051e 0x114409e80650141) (w 0x5ac01e835f0c62 0x3bc0518287093a 0x4c3d88aa10646 0x4e115828f02b6)))) (q (q (q (w 0x99c2cd8433062d 0x180c29d80ef05b2 0xa3c0ad85db0462 0x5e1b2807b00fe) (w 0x8a012c63d0655 0x81405340238152 0x32415c82d5023a 0x277c23b848b014a)) (q (w 0xa3c3a58749133e 0x394113403d85e2 0x1fe30c80ea80cf 0x2050c2b101d5) (w 0x374051c2dd03e2 0xf5c0b380b70136 0xbf429b806b000e 0xa446098603062a))) (q (q (w 0xaec1778a808137 0x29c449980c5056e 0x96c2b4813a814f 0x39617e806a81bb) (w 0x3c60a682cd0376 0x19e113806700fd 0x39203fc0c501b9 0x47c02b40dd862a)) (q (w 0x19e4115849c80af 0x67a05dc0bb01de 0x79402f40ef85be 0x14dc1ec839680bf) (w 0xa8c17380908213 0x11e2738046823b 0x141447584e70619 0x141208fc90109ca))))) (q (q (q (q (w 0x23ac250898903d2 0x47c2bb82070fae 0x27c5cf88431122 0x1f1c0428399034a) (w 0x21e445d8901175e 0x26fc23983e30c32 0x1c543a489df0e96 0x43208fc58b0ea6)) (q (w 0x271451c815b030a 0x13c434e413b88be 0x25fc10089f6827b 0x22220a6c4890266) (w 0x54c06a8167817a 0x16dc22385bf029a 0x1d244ef8619001e 0x1d4c38a813d0332))) (q (q (w 0x21c1c481730c0e 0x5ae32582a8829b 0x28ca0c2c63d0551 0x72418a41958bd6) (w 0x31044db419d830a 0x205c20280c90732 0x12416d81730276 0x1d244ef81a90af2)) (q (w 0x38c443810d0c0e 0x7fc331816b010e 0x1f4211413b830a 0xb6c09d84b50ef6) (w 0x15e40ca816b0092 0x7fc331808701c6 0x4ec1db81ae8277 0x38c303874913be)))) (q (q (q (w 0x7fc331816b010e 0x67e30c800e8277 0x43433182a90066 0x6be0ff8195030a) (w 0x49c0d789f10029 0xaa416d84ad0c26 0x7fc33180870092 0x42c3164015833a)) (q (w 0x26744e785470217 0x1d443a4861d12c2 0x6a40ed86070d92 0x4ec44485b7002a) (w 0xe240b58185021a 0x1b2200ac1ff032a 0x16dc4e7861d0216 0x3c231816703fe))) (q (q (w 0x267438a86190a5a 0x1d443a4875312c2 0x61408680870c0e 0x5dc0ca8389110e) (w 0x6a415480150302 0x7fc331816b03b6 0x49e0198c208217 0x1d4c38a89db0929)) (q (w 0x198c256845f0c0e 0x1e641528a008277 0x22020b3c1ff10c2 0xaa40868167024e) (w 0x6140ff86630216 0x4ec2014127832a 0x49c1cc899b076e 0x38c25688890b6e))))))) (q (q (q (q (q (q (w 0x12400a81770216 0x221c0c2810d010e 0x6541c4866302d6 0x18740e6401583fe) (w 0xaa2085c87b0c46 0x18ac53241278c92 0x59e53281fe8277 0x76c019895702e5)) (q (w 0xaa430c800f02ce 0x267c0c2810d0cc6 0xe2444386070e96 0x7fc00a8199024e) (w 0x165a00ac2a90c96 0x2664251416785ae 0x12b430941958c0e 0x3bc0d140e781ce))) (q (q (w 0x18b2077c0150cc6 0xa0440b814d0586 0xaa4435864b10de 0xb840288879024e) (w 0x1d244ef899d002a 0x15e409d8198829b 0x21e4160855110e2 0x54170808700a2)) (q (w 0x15e453481988277 0xe144fb419d810e 0x25fc35a8a990786 0x153c0eb813300da) (w 0x1a3431684f70aa2 0x14443c81f50276 0x1d444b08a6f010e 0x6744388749133a)))) (q (q (q (w 0x674543801505c2 0x21e4154864b10de 0xe2400a82e100a2 0x49c0b9814d090a) (w 0x87c514887080db 0x662099c04901c6 0xb6c141813312ae 0x54170808701de)) (q (w 0xbf418a806b0552 0x1d2c4cf814d0c36 0x5cc036875112c2 0x54170805110f2) (w 0x27d41db82088267 0x2a14543814d01c6 0x5ac43781330b5a 0x3bc3a889fb00da))) (q (q (w 0x5cc043805110f2 0x5417081270712 0x186c186406d8c0e 0xb840288879024f) (w 0x1aa036c06d002a 0x59a06fc59701be 0x2099c5350baa 0xb5c0a881630532)) (q (w 0xac29a86f30b2e 0x153c0eb80f88057 0x6d207cca4f0aa2 0x9c0cf413b8132) (w 0x13dc07c414d8552 0x295c38a87970d3a 0x16dc39f87450dea 0xe7402183ee81f3))))) (q (q (q (q (w 0x293c05a813b155a 0x1afc52b8bcb0f2e 0x3e41208ad30dea 0x20a021c5b708ce) (w 0x1ac1178b81034a 0x1a74275831505fa 0x186411380430e26 0x5404381f50552)) (q (w 0x68c12180ef01f6 0x45c0a6817300da 0x65c325824d0c3a 0x1b40f381f70552) (w 0xc3a00ac185021a 0xcb2007c00f00ee 0x8bc60381630622 0x14d409982650087))) (q (q (w 0x186c18a82fd00d6 0x79c00782a900da 0x43403681f7002a 0x49c086400f830a) (w 0x1b400781ad030a 0x3c325824c801f 0x432007c06d0552 0xbf4154863d0c36)) (q (w 0x20e2188b9a802b 0x1714000800b0831 0x15e411185350266 0x1c197400b8092) (w 0x10a07cc6010a76 0x20c08bc0f904a6 0x67c0db800b04e6 0x192c024806d05b6)))) (q (q (q (w 0xa0c31380ef001e 0x21c00a831500d6 0x18f4086861b0552 0x604073400b8552) (w 0x54429d8596801f 0xaa4324800a802b 0x16dc01581968017 0xae2d681f700ee)) (q (w 0x1e00a86f3000d 0x180429e853b06cd 0x1de1a788fa80db 0x2652041c00d0a85) (w 0x1cd417c40878b72 0x222073c16905b6 0xad4060806b037a 0xa3c16d8305056e))) (q (q (w 0x1e62044c23d01ce 0x137c04440c18732 0x8ac58b875a8113 0x39e1848611046a) (w 0x16ac13d802d0541 0xaea016c4dd0522 0xaca077c7b10646 0x71c1d8838b0fd6)) (q (w 0x3aa086cb69094a 0x5c009413b8c36 0x5e14780138fba 0x7520a6c18702b5) (w 0x23f447c871107ca 0x59e03b88fb1186 0x23aa0b4c7111165 0xa820b5c4e709d6)))))) (q (q (q (q (q (w 0xa445b88173837a 0x5ce0b982ba830b 0x1c6a0ccc18509b9 0x42418c807d08a6) (w 0x6760cc816080fb 0x67e186861b1589 0x22dc45880710649 0x136430787530e2a)) (q (w 0x6a611e80890c72 0x1f40b841af833e 0x5a445a407d86c2 0x44c1db807d116e) (w 0x1d444b084df061a 0x8f404486390c1e 0x67c0d7847f075e 0x22cc2d7819480fb))) (q (q (w 0x22d445488b702d3 0xa3c012805702ce 0x1d444b081af00fa 0x67c31c84d90c1e) (w 0x5a203ec23d0112 0x22a445a88b70656 0x5a603e819c82cf 0x5a414780250bcd)) (q (w 0x67c31c823d00fa 0x5a634e88b680fb 0x1d4c4df87150106 0x125427286090e96) (w 0xe641d8838b00ee 0x1f40d78b69094a 0x8f4044819f0c72 0x203bc4df09b2)))) (q (q (q (w 0x165c2cc841b0452 0x5d203ec53b04d2 0xb407b836b027e 0x138411b807d031a) (w 0x1364186813709ba 0x1f6122830c805b 0xf642cb85ad0639 0x6a408983b70722)) (q (w 0x11fc03a853b12f6 0x1d444b08077045a 0x8f4044807d0c1e 0x120c0a589228107) (w 0x36207bc1cb01ee 0x174c1ec85990452 0x2d5a06cc27d0c02 0x18041f0828b1522))) (q (q (w 0x29bc56988b68227 0x16642d688a90ea2 0x2a6209bc275048e 0x26402e8a5b0d5e) (w 0x16b4454887d00a6 0xaf412488b30b32 0x4dc2ab825d116e 0x44c03d815303e6)) (q (w 0x3dc45880d90326 0x5cc300827d027e 0x1374116830d0332 0x13840c6804d00ee) (w 0x1c543a8896114de 0x1f431c860f0ea6 0x20c04484d9047a 0x1ec40e58178809b))))) (q (q (q (q (w 0x1364026828f002e 0x13603e8077045a 0x22dc4568a3b1161 0x1d4c38a830d1152) (w 0x137c026810d0c1e 0x18e426c807709ba 0x13611e808900fa 0x255203bc18b0895)) (q (w 0x309c4ef815b0262 0x67c31d823d02b2 0x12c1b0807680f7 0x18e414781490c06) (w 0x39c0b040778c76 0x11fc03b807b01ae 0x13426e84df0902 0x67403bc19f0c72))) (q (q (w 0x9451a823c80f7 0x1dc14782bb034a 0x960cf863900f6 0x29840d280c10905) (w 0xd605f84b5006a 0x96026823d004a 0xa44165828b0405 0x1dc311889280ef)) (q (w 0xc3403a853b00fa 0x1d6012822d09ba 0x188c417896b1131 0x183c3a489df1162) (w 0x9f406b802d02aa 0x22403a818502e6 0x1374186804d047a 0x166a016c02509b2)))) (q (q (q (w 0xa2422480758bb2 0x1e94228807480ef 0xa7c23e840880eb 0x3bc124807700ea) (w 0x18e400b86030316 0x5243ee804b00fa 0x137426f802d051e 0xd4012804d09b2)) (q (w 0x4c200bc23d009a 0x21f4458860b148a 0xb603284dc804b 0xd60e3878b0b39) (w 0x1e003813504d1 0x17c2025c61d1859 0x1364038404d8b4e 0x1d40b488a880eb))) (q (q (w 0x18243a9871512aa 0x18e400b815b00c6 0x1de11e84d900fa 0x14d42078a2500e5) (w 0x1022039c0b90ba6 0x117c17581250426 0x14a4117804902ee 0x1f203dc1a513f2)) (q (w 0x1cc45a40838626 0x1d424483b700ee 0x18c305874913be 0x56c30f84d9002e) (w 0x53403e407380fa 0x137403d88568113 0x1b8425a8a0f0a62 0x12241db815d0192)))))))) (q (q (q (q (q (q (w 0x6ac04c80ce80f7 0xc6c03d800310fa 0x1c543a88961137e 0x1dc495815d0ea6) (w 0x56c03a848900a2 0x262c041874913be 0x18c305874b1382 0x1f4039801709b2)) (q (w 0x15402340778112 0x2c941df88310012 0x7d417d88b309f2 0xe455082d303de) (w 0x1dc14b835f05b2 0x258453789bf0112 0x12243a987150ea2 0x1d244ef815d0192))) (q (q (w 0x14403a892b02b6 0x1d2c4e0898b0106 0x5c26c80630c16 0x8f4456807d00e6) (w 0x15e14b805680e7 0x78c16480c90311 0xa5410e8191038a 0x1f742e9826d07b2)) (q (w 0x24f40ad887d030e 0x18c31c86090e92 0x1cc02b801709b2 0x63c52e405780fa) (w 0x9540f080bb0456 0x46c3d8897305b2 0xd7c40082970a16 0x8d4156837680eb)))) (q (q (q (w 0x137c1178031006a 0x129428584dd09c2 0x13b40bd89e48063 0x264579810f0272) (w 0x134418807510fa 0x119c0438b250062 0x22c445b88b302ce 0x1cc028815b1152)) (q (w 0x1d4c38a875112c2 0x1d2c4df805713a6 0x5c26c80630c12 0x6e200bc07d0c72) (w 0x39c13683ad0796 0x18e40ad84dd0632 0xa62018c4df0612 0x18bc14584950796))) (q (q (w 0x8d401880370a16 0x1cc00b84a10612 0x5e17c823d00fa 0xfb419e83330789) (w 0xc60af81fb058a 0x362a28a050019 0x34201ac1070415 0x44432a40378c36)) (q (w 0x13609c805d021e 0x15e40f280c705a1 0xdc45d40578a6a 0x7e00f8778806f) (w 0xba039c037046d 0x1874017c0030356 0x1d2c4df8b251382 0x8ec01140758c0e))))) (q (q (q (q (w 0xbf423a847700d6 0xbf45714023862a 0x303c003825b062a 0xba03bc27900e6) (w 0x22ac432802f966a 0x27044df801f0636 0x1dc031860b0e96 0x22ec17c8017006e)) (q (w 0x8bc18a806a806f 0xbf414b832f00ef 0xdc608807b800e 0x33201bc27900e6) (w 0x374172822f02a2 0x1dc196407d800e 0x8cc07c8ba680ef 0x88403e80771372))) (q (q (w 0xbf413c8073000e 0x1e01b80eb04ca 0x3ac003807b04c9 0x186c13c8073006e) (w 0xde31d80079176 0x5c1af803f014d 0x22aa01fc28f000e 0xa443ee4073802e)) (q (w 0xdc495800680ef 0x50c04c816480f7 0x3ec29580d51166 0x9403888ad00ee) (w 0x277c3a8896110fa 0x1d4c38a80530e92 0x29415b82db0c0e 0x18e40ad88b7071e)))) (q (q (q (w 0xdc458800701e6 0x209a012c29100e6 0x18d40008339079e 0xb6c012816d088a) (w 0x1d24052893d056e 0x21f44548607071e 0xb2c145807314d2 0xbe407980070522)) (q (w 0x9401f821a804b 0x5e00b800702b6 0x3f40bb803d105d 0x277c44c84e713f2) (w 0x11dc3a987150e92 0x4ac311874b133e 0xdc303803f0072 0x1c0ad80f3004a))) (q (q (w 0x3cc009807b002e 0x8f4012828f000e 0x4b404780188027 0x24a43cb84750432) (w 0x270403989ad1262 0x144305874b133e 0x4c01b8063000e 0x4e3258007847a)) (q (w 0x13fc44b8101109d 0x220446a8a930c3a 0x21a40808b76802f 0x296c481402591ae) (w 0x24201bc88b10b2 0x35c03c40398efa 0x51201ec00709be 0x14d41aa860307b2)))))) (q (q (q (q (q (w 0xa0c0db8116807f 0xc5417e806b045e 0x18745a04051800e 0x18e093861b00a2) (w 0x12c4ef861d1791 0x18746168bc88097 0x9f460a80de80e3 0xbfc29a8015062a)) (q (w 0xec0804073800e 0x1d2c4df8093133e 0x1c09380630c0e 0xada01dc06302c2) (w 0x1de148868500fe 0x18c01d82ff176a 0x14201dc127000e 0x1a1c44b40638c36))) (q (q (w 0x267c03cc61d10c6 0x49c005860b0e96 0x544172407b80c6 0x2f455c8b0100fb) (w 0x1da203fc1df02fa 0x1c080801f00ea 0x2ea4093800b00f6 0x7e03d8bb500f6)) (q (w 0xbfc093806300ed 0x28a03bc007003e 0x1ce039807f0bae 0x2c3c2db8a4f0045) (w 0x21ec41786bb00e6 0x7c30d89910c3a 0x25843a5899f0076 0x30dc3a987150ea2)))) (q (q (q (w 0x1dc00981270c0e 0x1dc30387490096 0x8e03b8c1b0026 0x132025c4eb186d) (w 0x2642a8804f0162 0x21ec417889f0b6e 0x13dc4c8861d13a6 0x7c0398c3709ea)) (q (w 0x29bc3a5899f137e 0x181c025875112c2 0xec03b8023024e 0x1d244ef80710026) (w 0x306c03b80130c0e 0x1dc5da401f80ee 0x314082401f803e 0x1c148893303f2))) (q (q (w 0x21bc09088548047 0xee44388d31076 0x26fc43485ff0005 0x181c4ea874b1382) (w 0x98432180448097 0x1f414c40458f0e 0x175c0f680a3026a 0xfc539804504e2)) (q (w 0x1f4c00985350116 0x28744224045800e 0x2a1c27f8870809b 0x1360268121009f) (w 0x1ce41580ff1051 0xc6c0258045009a 0x1f4c4ea899f137e 0x1d2c4e082170c36))))) (w 0x11600f81270c0e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13825851550),(1,881506399723674387580610445316),(2,1144046261780856940),(3,192),(4,1540281106178498585),(5,12215287865),(6,107603253436809649221967908),(7,7933005281334423445657),(8,7416460412427028340857),(9,225),(10,130857655885914),(11,594280739913899155174139568212),(12,762604010232545086754993242116),(13,1540284404982276166),(14,1144037462735388731),(15,76775644802432384294183033),(16,2804202359321729925138),(17,71032214177633462549495960),(18,881484037953926996332246868052),(19,1058472370565087425),(20,66524010586132),(21,72542670462333159729913946),(22,1745053),(23,881506399723795985870262542340),(24,2010866128473955322008690377259969445321113666165447925797),(25,72544220114983424798130329),(26,6287858971573520410712555204829214),(27,108207494967663788334891114),(28,810740302104961081),(29,762638771867931909923997417568),(30,7933059328928870998185),(31,71032915271017247389696152),(33,71032730758528419392495706),(34,345766766398445653954008471066544117325879),(35,2194797022514043103888589569218801808575974876384942284804),(37,64079710024113145187352632),(39,594280738733010263341384761385),(40,129205167005786),(41,1585329197751689295),(42,911230258850786995621155414056),(43,8671010156670679965865),(44,1058463023373967541),(45,968384434159337630),(46,213860246470686),(47,8523265061247782297750),(48,1040437629345521833),(49,129205167005823),(51,1917048),(53,13691617436),(54,1058470721297514677),(55,2454451367624149532526646026215428),(56,103371422682268403370229887),(57,59156893240295875694225869177104826372),(58,38387859393783804903989252),(60,12544740835510159868031),(64,7139687984254185796885952914972676),(66,544997684500242511),(70,1040449723704877209),(74,13020446739),(75,819750800968704165),(76,1612350795918270511),(77,69823731192480337386446938),(78,959372835650044057),(79,959377234502000793),(80,17047568504),(85,65289853067617963254128681),(87,32705069070835729072779648942522450199650622390276),(88,186922681212953),(91,873797844385079445),(97,65289853477496115269173400),(101,6678523085584603979844),(107,7933059328928870998195),(109,8560329699925742239912),(110,1409114),(112,139650460008539),(113,1040449724912836761),(114,11544002650),(117,17046683768),(118,1144030867007455301),(120,815242253203390619),(122,3813849393540614601613152230402033262247772164),(124,8670992134574649393242),(127,881506399723674387580610486276),(128,954869236425367636),(129,8671010164367865340073),(132,1040449724980166851),(133,12483739702),(135,1769956437951479812),(136,1747458785141817348),(138,103372529486879834889445407),(140,9371765728147974070329),(142,92367097372725),(143,4204036236689339800485801721858467917938343988),(144,11363577185613537157145),(147,1745023),(148,15033426016),(150,3136257270044453732370),(151,102814874558554),(153,129208120107098),(156,215509513912350),(157,17046634587),(158,12987079847173117632585),(160,4464472393944639283225),(162,7969961822626277384344),(163,188022327336991),(164,100617462063273),(167,67707446826272947663405208),(168,129206240960602),(171,1058470170266607778),(174,1540284404982276118),(176,1917114),(177,113262651236539),(181,1144031959606616155),(183,235231579674516340720154148868),(191,113945723119710774787432504),(193,108207716328594869120974906),(200,131957033337000),(203,15436021862),(205,1765463286167887918),(208,8781690619463602692265),(209,12080578612),(214,14228062292),(218,22971398560786952654913540),(223,94569275629730),(224,14362280022),(225,1058463023172640946),(231,1540287703919812687),(233,487303126865505672410533518177031822655492),(236,118790097390203799033257988),(238,7527140876318724554900),(245,15386354534255434309636),(246,131407411994782),(251,16107110512),(252,1058450378587521197),(255,12214796342),(262,869297544567799967),(263,7139687984254185805901948531187716),(264,1058472920455176358),(266,8560329699924802691240),(273,70126220802706440843501704),(274,4058747618660606066726),(287,22971214034791723016847364),(289,983045),(294,15033368672),(295,123159664590943),(296,11275272232),(297,129207784562858),(299,13208440776058034642985),(301,102816485294234),(303,762604011376243219324985442308),(306,12483289208),(309,66526158331924),(311,7822248249102035017880),(313,17047175288),(315,13577312603837364035625),(318,13020602547),(319,869295345141883040),(320,1008923976355536948),(322,1693493110083321982),(326,1080962877890625644),(329,1040456322788032693),(333,8670942610373790417079),(334,7932973754488771240105),(339,15385557452094957854761),(343,3547447),(344,15704514680),(355,65289410674559257953902742),(382,1679450),(385,7121285486198660472982),(386,117110270763161),(387,14295711871),(390,1744986),(394,1286234),(399,117110136447129),(400,1008922878455021659),(403,195720653414441),(410,113262651236535),(428,129207784349874),(429,76775645036595923336593464),(440,15168192699),(445,1396146674501820463),(451,544997684567212080),(455,8120868884),(531,106115154485396),(568,58492968678424516077053820713075671044),(622,1745068),(639,544996034964021289),(655,15772065955),(685,66526292525078),(736,1080992568865448047),(809,65289410679062857581273236),(823,195720251088973),(846,1585329197751713865),(852,3481897),(862,123156108107928),(877,12988048112296238112800),(906,3514721),(922,959369537316626585),(926,12618144956902162227225),(931,7121298997547768291488),(942,106115422937242),(948,139653681676340),(949,101167216762901),(951,954870333856481429),(971,186922681409555),(995,66528037658660),(1001,819747501359702073),(1027,1693453527530406009),(1167,972895730301067417),(1172,22817710157),(1176,186922681409565),(1181,11437445230550160171049),(1182,3383607),(1187,70124486750212318741995656),(1191,195720250761257),(1195,22817710153),(1196,11437373172956122243097),(1200,3481959),(1205,12618009845614806229017),(1218,1612476689999913039),(1219,4685981958111276548134),(1230,3383679),(1231,3416405),(1241,869297544701878422),(1243,60755311598650549368701076),(1247,3416421),(1248,3416373),(1255,1612358493171146790),(1257,2916357),(1258,5),(1263,3383639),(1275,8120868932),(1276,1585320401255981088),(1277,3481929),(1278,70126220825230486764150952),(1280,66526158290964),(1282,66526158331940),(1283,855785096552456355),(1293,117661368910023),(1294,186922681409561),(1295,206716306628633),(1304,27985092676),(1311,1540282755446136857),(1324,103371791662201263306391574),(1327,11363577186163292930073),(1332,8120868937),(1334,11363577187812761837597),(1335,3481969),(1336,104466155479210),(1337,129205368479907),(1344,11476992165),(1368,1396146674501804054),(1374,869297544567750809),(1378,139653681234011),(1387,869295345141883030),(1396,968380035307593881),(1401,1585320400517308441),(1402,102770058352531977319915540),(1404,837761893560393765),(1411,193524851810398),(1415,139653413290086),(1426,195720653479981),(1434,1603450795893104685),(1447,8523265057399156056214),(1455,11437526295343385714710),(1464,102816485245076),(1472,869289847248199844),(1483,959372835650158745),(1484,1053934678895403045),(1487,106115154485412),(1492,131957099847792),(1497,128655343738938),(1502,13208377722364716572713),(1505,837768498012176421),(1526,139652205330516),(1529,9371954898027645567102),(1545,15503630499),(1549,131953878622320),(1552,128655075303478),(1558,8265105217605241397306),(1569,959372836052836505),(1574,107601113317211693811941429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2172469 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20b442380b30051 0x21aa014c88110c2 0x1cc51f88510242 0xc6c014804b008a) (w 0x277c3a589c1137e 0x1f4c30389d50e92 0x9ba025c127003e 0x8bc0fc825b06e6)) (q (w 0xa4418a82fd00d6 0x186c025804d800e 0x48441b404b824e 0x11414088cf10a2) (w 0x1d2c4e0803b09e2 0x4c00f81270c0e 0x7c09380290096 0x8e53980228053))) (q (q (w 0x49c014861b0099 0x2164090883e8053 0x1da43a589c10c32 0xa40038127004a) (w 0x7c403874b137e 0x222c6268860804b 0x1d2c4df8029004a 0x97a012c01f100e)) (q (w 0x216c43a828d0362 0x270401287a31216 0x7c3e988070e96 0xda012c0290636) (w 0x1cf447240378b82 0x20fc01b861b0136 0x277c093861911f6 0x18243a8874912c2)))) (q (q (q (w 0xa400f87d30026 0x960148c21004a 0xa64df89c10005 0x1d2c3c0886315f2) (w 0xde3e98807003a 0x64408483fb0289 0x9f410a815107b2 0x2c3a01dc5350c06)) (q (w 0x212430d803b04ae 0x18243a889610c3a 0x9401b80710fa6 0x4c304874913be) (w 0x94085801f0fa6 0x940b080251836 0xbf4021806a803f 0x9600385350266))) (q (q (w 0x5c03a804f1089 0x186c1868315004a 0x1d2c4df800713a6 0x94a00bc0630c12) (w 0x58c078861b01f2 0x2a04538820d04b6 0x218201bc007157a 0x274c00b884701fe)) (q (w 0x1d2c4df89c1006e 0x18c18d801f0c12 0x5c01b800a802f 0x1da200bc01f00c6) (w 0x186c1868101005e 0x26fc00389c113a6 0x2c18d86090e96 0x26fc0064037802e))))) (q (q (q (q (w 0x181c0d281010e96 0xdc0088abd1886 0x3600b801f000e 0x18643b48b990005) (w 0x26fc4e0803793a6 0xc6c00588070e96 0x231c50288d68087 0x2af462181a50f8e)) (q (w 0x1c00680430022 0xa2006c017003e 0x201c42d874b0362 0x2c43a861b00a2) (w 0x5e00687a30636 0x232446c81a51409 0x5c0088059157a 0x2ea4006801f000e))) (q (q (w 0x5e183800d801a 0x1874431802f112d 0x26fc4e089d3002e 0x3400586090e96) (w 0xa60098128802f 0x2254502876b04d5 0x34183861d112e 0x7c00b83010022)) (q (w 0x85450d400d800e 0x2a040c889fd0b3a 0x1b4013831f04fa 0x1c1808b97013a) (w 0x1c1a481c2802f 0x1d1c26e401f852e 0xbe003834905ea 0x27044df831b006d)))) (q (q (q (w 0x1af401786090e96 0x34003875d003e 0xbc01c40438026 0x1c3ae86bd0086) (w 0x30a017c00d0026 0xbd4250829d005a 0x30c14d402d800e 0xcd426e83cf00ca)) (q (w 0xb6003802d0942 0x1e2017c02f060d 0x181c3a5899f00c6 0x297c4314043805e) (w 0xe45e18bed105e 0x12e09780e4808b 0x1d7414b81f90c36 0x10c00e80450692))) (q (q (w 0x1d2c4e0800d000e 0xbe009802f0c0e 0x9fc3a38a070471 0x1d7414b86bd0652) (w 0x58400382f50692 0x10e009802f001a 0x10c01c801d006d 0x1d2c4df89c1005e)) (q (w 0x12a017c0130c0e 0xd243ae829703f2 0xc1c01cc61b000e 0x4f444a4043801a) (w 0x11604680571132 0xd12025c4ad123d 0x2264316814704b2 0x764363804b185a)))))) (q (q (q (q (q (w 0x16dc53489cf112a 0x1140c1889f076e 0x267c4df8781057e 0x26743a889610e96) (w 0x1d4c38a874913be 0xa022c8970c0e 0x2704022811d1786 0x218c303874b137e)) (q (w 0xe400382f70f02 0x4c006802f0052 0x2b5c02d40298086 0x3e074804b001e) (w 0x2eca014c61d0051 0x714181404380c2 0x240c52c89cf0192 0x1d244b089df0c32))) (q (q (w 0x1c57486070ea2 0xa4017800d0026 0x1c006804302c2 0x47401b402f8052) (w 0x1d2c4df89c10ed2 0x1874014802f0c0e 0x52430d80dc8053 0x1c1a48328805f)) (q (w 0xc341c78896806f 0xbc54080370c36 0x2e7c21380a5051e 0x187400680070052) (w 0x167419081508053 0x2dc0df853b00d2 0xb4013402f9502 0x228a016c0070206)))) (q (q (q (w 0xa4006861d0072 0x3fa006c0291752 0xc540124029803a 0x13741178b80806f) (w 0x1c18d8019034a 0x7d402a800501c2 0x4c48089130f56 0x14d41b84019801a)) (q (w 0x1c0c8802701b6 0x10c25082a68087 0x237400c885f17e6 0x24044b58a1d11d6) (w 0x27044cf800b1122 0x277c3a88a6f0e96 0xa143a987150e92 0x3442188790026))) (q (q (w 0x2cc57a4019861a 0x6446e8045800a 0x1d2c4e0899f0016 0x344218879050a) (w 0x1a7446640198026 0x2c1c092404b82d6 0x32402584b50092 0xcc475816b02ba)) (q (w 0x1d244ef89011226 0x4c14287530e2a 0x12e003830b001a 0x27dc09686230005) (w 0x2374498838f015a 0x26fc00587ab0096 0xa143a589c1133e 0xa025c00d10f2))))) (q (q (q (q (w 0x6c400e89bf0f56 0x2c142874b1382 0x3443c804b10be 0x12e18680038026) (w 0x13e15585411401 0x2d7c295819b0a5d 0x194c09181770192 0x169c087804f014a)) (q (w 0x24240028b350132 0x24043d584ad01c6 0x229c536830b1226 0x8ec0da405b8092) (w 0x7d413a837b128e 0x5fc01a85f680c3 0x1d2449e875114de 0x26dc0648ab0806b))) (q (q (w 0x1b6c052818100ba 0x4cc11f804f0002 0x18401a85a90222 0x24a448485790446) (w 0x16c475811500de 0x29b44ab88cd0092 0x1c1858051114e 0x224400589010f56)) (q (w 0x1d2c4e0899f137e 0x277c49e875112c2 0xa143a987150e92 0x3ec2c5891310f2) (w 0x6402588dd0006 0x217a000c013001a 0x2c3d580010052 0xa143a589c1137e)))) (q (q (q (w 0x600688790026 0xe48785a10009 0x3448980130002 0x17c1a981ec8003) (w 0x11a00ccb4f0342 0x242459a8985077e 0x5741db80c90032 0x15447580090036)) (q (w 0x1eac00381f5005a 0x1d2c4e089bf05d2 0x277c3a8896114de 0x287c3a987150e92) (w 0x2fcc18688791086 0x24040008913003e 0x244c001800d0026 0x112004c013001a))) (q (q (w 0x2446e89c105d2 0x210c50f874b133e 0x26009800d10f2 0x12d4163817713f1) (w 0x24040038019004e 0x2fca00cc013001a 0xedc06480191366 0x4480801b02ba)) (q (w 0x1c543a489df11d6 0x2401986070ea6 0xc340068013000e 0x3448980130006) (w 0xe8427981d28033 0x25843cb89f708e2 0x24c43a987150ea2 0x26fc592899f1252))))))) (q (q (q (q (q (q (w 0x1d244ef81cf0e96 0x15c47589090c0e 0x1eac53488cd001e 0x2417b80fb10f2) (w 0x6446e80070002 0x3448980131202 0x7408e80fe8003 0x21e43d5800110be)) (q (w 0x181c3a589c1137e 0x244c001800d0026 0x512000c00d0026 0x13841ec81dd08fe) (w 0x147c301815709be 0x2b1400382ff0526 0x1d244ef896b11d6 0x224442181190c16))) (q (q (w 0x1cd400b81608007 0x1c17f8009813e 0xf4475400f8002 0x277c487896b004e) (w 0x182c00287490b42 0x3c42181190006 0x4c4808913000e 0xe00688910002)) (q (w 0x29415b829101c1 0x3400188dd071e 0xe000800705fe 0x11ec3b7801101d9) (w 0x77415a80a504fa 0x37418a82fd037a 0x267c46e800705fe 0xc18686070e96)))) (q (q (q (w 0x1f1a001c00d0002 0x304c48780950042 0xd62007c00700b2 0xc41c340178a6a) (w 0x16843e3808504ee 0x3c4538017121e 0xfb40a083850746 0x10410a80db15e6)) (q (w 0x4466819108ce 0x1d444fd8a6f1226 0x152c3a98715127a 0x1d244ef896b11d6) (w 0xc42f82e30c12 0x3444880131202 0x35c00b890e801f 0x25ac475800f023e))) (q (q (w 0x415189011226 0x4c304874913be 0x2244001885f05c6 0x22007c54b001a) (w 0x400788430602 0x382004c00d000e 0x24245de890f00b2 0x244c00080070012)) (q (w 0xb8c304875112c2 0x34448800310be 0x25c1084009861a 0x8c5b881630696) (w 0x23ac05280e1000e 0x22444ef884312d6 0x13b4107400f921e 0x1404c80af0b52))))) (q (q (q (q (w 0x843e3800f1212 0xe8442180b10152 0x23344fb80530022 0x1c4ab838f1252) (w 0x244c00089010f56 0x1d2c4cf89bf0e92 0x1c543a889610d52 0x217c17186090ea6)) (q (w 0x2446e88910006 0x28c2007c013001a 0xb8c304874b01da 0x2374448800310be) (w 0x5ba00bc00d0012 0x2c42ad8ab1064e 0x28fc06989591252 0x244c3d5803b11d6))) (q (q (w 0x24f43a5899f137e 0xb8c304874913be 0x2374448800310be 0x44421800f0012) (w 0x340038001002e 0x45405880f48033 0x69c46e87ab11d6 0x6c04d81608037)) (q (w 0x1f1c337894f0742 0x210c00c890f06b6 0x240400380170022 0x267c4df89130002) (w 0x1d244ef893d0e96 0xc42f82e30c12 0x3400488dd1122 0x32a008c00f0026)))) (q (q (q (w 0x7f413e81a50a82 0x243c2d685ef002a 0x145de81d109fe 0x237400780111212) (w 0x1d4435489610012 0xc42f82e30c12 0x244c00080131122 0x94c0a74003801a)) (q (w 0x1b426e82490496 0xbb418287c7121e 0x160038b9f034a 0x294002838f11b9) (w 0x344898003084e 0x600380010026 0x4001c63d000d 0x186c02882648003))) (q (q (w 0x26000800581d6 0xfc0cb85b70155 0x1c01980430942 0x7fc12881a303ee) (w 0x186c01b400d8002 0x3e00080eb04e6 0xb2405a862b0101 0x2c9409082ab1276)) (q (w 0x26fc4e08715055e 0x273c393872d0e5e 0x6b4007819703a2 0x2c0ff8273001a) (w 0x3ac12681f70486 0x68c00482510362 0xe413940098002 0x24005c00101d6)))))) (q (q (q (w 0x1c31e80048013 0x18f405040058002 0x160008007000a 0x14006c649000d) (w 0x3ac00582b0800b 0x1c32480030002 0x3600680008017 0x7ac09c400f8142)) (q (w 0xd041a187270782 0x7444c389cf044a 0xc54012802b032e 0x70412782730c36) (w 0x3c324800903ee 0x7fc121800701d6 0x68c00282510016 0x1c31e800d035a))) (q (q (w 0x18f400680eb024e 0x340334009800e 0x1c31e813a8017 0xbc15b400f801a) (w 0xc541808abd0376 0xa44007804d01ba 0x2c0048005000e 0x1c31e80eb04ca)) (q (w 0x1641324005801a 0x2c324800101d6 0x240028003000e 0x26) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h105 h110 h114 h122 h123 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u110 Z3198 110) 126) 128)
  have u94 := (R u128 (R u126 (R u110 Z3200 110) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172469 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3988,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z977 u52 52),Z1846,(R u121 Z2943 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4066,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1194,(R u110 Z2161 110),Z3386⟩,⟨⟨Z538,Z4146,Z538,Z538⟩,Z1413,Z2406,Z3721⟩,⟨Z771,(R Z1634 u94 94),(R Z2694 u114 114),Z3911⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4009,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1003,(R Z1900 u69 69),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u65 Z408 65),Z4085,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1263,Z2251,Z3491⟩,⟨Z576,Z1465,Z2432,Z3782⟩,⟨(R u65 Z835 65),(R u50 Z1701 50),(R u50 Z2754 50),Z3930⟩⟩,⟨⟨⟨Z161,Z4029,Z161,Z161⟩,(R u6 Z1073 6),(R u7 Z1971 7),(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z466,Z4104,Z466,Z466⟩,Z1327,Z2274,Z3598⟩,⟨Z633,Z1552,(R u50 Z2560 50),Z3829⟩,⟨(R Z895 u114 114),Z1763,Z2817,Z3949⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4048,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),Z2013,Z3335⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,Z1379,(R u126 (R u110 Z2374 110) 126),Z3654⟩,⟨(R u71 Z714 71),Z1575,Z2636,Z3875⟩,⟨Z929,Z1798,Z2853,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,Z1850,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4071,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1212,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3410⟩,⟨⟨(R Z553 u44 44),Z4157,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1417,Z2412,Z3752⟩,⟨Z789,(R (R Z1661 u41 41) u49 49),(R Z2699 u114 114),Z3915⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4015,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1034,(R u6 Z1918 6),(R u61 Z3225 61)⟩,⟨⟨Z425,(R Z4090 u32 32),Z425,Z425⟩,(R (R Z1292 u25 25) u58 58),Z2256,Z3512⟩,⟨Z580,(R (R Z1476 u94 94) u125 125),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3787⟩,⟨(R u50 Z852 50),Z1715,(R u50 Z2766 50),Z3934⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R u70 Z1089 70),(R u71 Z1988 71),(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z474,Z4109,Z474,Z474⟩,(R (R Z1346 u25 25) u59 59),(R u110 Z2304 110),Z3610⟩,⟨(R u70 Z661 70),Z1561,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3858⟩,⟨Z900,Z1773,Z2832,(R Z3953 u32 32)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4052,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),Z2034,Z3351⟩,⟨⟨Z510,Z4129,Z510,Z510⟩,Z1391,Z2384,Z3663⟩,⟨(R u71 Z723 71),Z1581,Z2643,Z3896⟩,⟨Z939,(R (R Z1820 u44 44) u52 52),Z2857,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,Z993,(R Z1876 u5 5),(R u128 Z3095 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4076,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1249 121),Z2203,Z3470⟩,⟨⟨Z560,Z4162,Z560,Z560⟩,Z1423,Z2421,Z3759⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),Z2739,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4019 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,(R u70 Z1938 70),(R u128 Z3246 128)⟩,⟨⟨Z434,(R Z4094 u32 32),Z434,Z434⟩,Z1303,Z2261,Z3546⟩,⟨Z618,(R Z1480 u125 125),(R u128 (R u110 Z2464 110) 128),Z3803⟩,⟨(R u50 Z860 50),(R Z1742 u114 114),Z2808,Z3941⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4038,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u71 Z1997 71),Z3317⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,(R Z1370 u123 123),(R u126 (R u110 Z2358 110) 126),Z3632⟩,⟨(R u110 (R u70 Z677 70) 110),Z1565,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3862⟩,⟨Z907,Z1778,Z2840,Z3957⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4057,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),Z2063,Z3373⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,Z1404,Z2388,Z3707⟩,⟨(R u71 Z730 71),Z1586,Z2679,Z3901⟩,⟨Z948,Z1828,Z2869,Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4005,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,Z1889,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4080,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1257 121),(R (R Z2220 u105 105) u123 123),Z3479⟩,⟨Z566,Z1427,Z2427,Z3775⟩,⟨(R u65 Z826 65),Z1693,(R (R Z2748 u118 118) u125 125),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4023,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),(R u110 (R u70 Z1949 70) 110),(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z451,(R Z4099 u32 32),Z451,Z451⟩,(R Z1319 u122 122),Z2269,Z3564⟩,⟨(R Z627 u69 69),Z1534,(R u121 Z2529 121),Z3825⟩,⟨Z873,Z1749,Z2812,Z3945⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4043,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z3321⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,(R Z1374 u123 123),(R u126 (R u110 Z2367 110) 126),Z3644⟩,⟨(R u7 Z700 7),Z1570,Z2627,Z3866⟩,⟨Z921,Z1786,Z2846,Z3961⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4062,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1176,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3380⟩,⟨⟨Z526,Z4141,Z526,Z526⟩,Z1408,Z2393,Z3713⟩,⟨Z743,(R u128 Z1623 128),Z2683,Z3907⟩,⟨Z954,Z1837,(R (R Z2884 u52 52) u64 64),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3989 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,Z978,Z1847,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z315,Z4067,Z315,Z315⟩,Z1200,(R (R Z2167 u105 105) u122 122),Z3388⟩,⟨⟨(R Z550 u44 44),Z4153,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1414,Z2408,Z3722⟩,⟨Z777,Z1640,(R Z2695 u114 114),Z3912⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4010,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,(R Z1901 u69 69),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z417 u105 105),Z4086,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1269,Z2252,Z3498⟩,⟨Z577,Z1466,Z2433,Z3783⟩,⟨(R u65 Z837 65),(R u50 Z1705 50),(R u50 Z2759 50),Z3931⟩⟩,⟨⟨⟨Z162,Z4031,Z162,Z162⟩,(R u6 Z1076 6),(R u7 Z1976 7),(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z468,Z4105,Z468,Z468⟩,Z1328,Z2275,Z3602⟩,⟨(R u6 Z644 6),Z1553,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3830⟩,⟨(R Z896 u114 114),Z1768,Z2823,Z3950⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4049,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),Z2019,Z3337⟩,⟨⟨Z504,Z4126,Z504,Z504⟩,Z1384,(R u110 Z2377 110),Z3656⟩,⟨(R u71 Z717 71),Z1576,Z2639,Z3880⟩,⟨Z931,Z1799,Z2854,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,Z1851,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4072,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1213,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3425⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1418,Z2414,Z3756⟩,⟨Z790,(R u65 Z1670 65),Z2700,Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4016,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1035,(R u6 Z1921 6),(R u61 Z3227 61)⟩,⟨⟨Z428,(R Z4091 u32 32),Z428,Z428⟩,(R (R Z1293 u25 25) u58 58),Z2257,Z3515⟩,⟨Z586,(R (R Z1477 u94 94) u125 125),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3789⟩,⟨(R u50 Z854 50),Z1720,(R Z2777 u62 62),Z3937⟩⟩,⟨⟨⟨Z188,(R Z4035 u32 32),Z188,Z188⟩,(R u70 Z1095 70),(R u71 Z1991 71),(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z477,Z4110,Z477,Z477⟩,(R (R Z1348 u25 25) u59 59),(R u110 Z2306 110),Z3613⟩,⟨(R u70 Z664 70),Z1562,Z2594,Z3859⟩,⟨Z902,Z1774,Z2833,(R Z3954 u32 32)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4053,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),Z2038,Z3352⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,Z1395,Z2385,Z3670⟩,⟨(R u71 Z726 71),Z1582,(R Z2644 u123 123),Z3897⟩,⟨Z942,(R (R Z1823 u44 44) u52 52),Z2859,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,Z1879,(R u128 Z3096 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4077 u32 32),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1251 121),Z2214,Z3471⟩,⟨⟨Z562,Z4164,Z562,Z562⟩,Z1424,Z2422,Z3760⟩,⟨(R (R Z814 u25 25) u49 49),(R u65 Z1682 65),Z2742,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,(R u110 (R u70 Z1940 70) 110),(R u128 Z3247 128)⟩,⟨⟨Z437,(R Z4096 u32 32),Z437,Z437⟩,Z1309,Z2262,Z3547⟩,⟨Z619,Z1486,(R u128 Z2480 128),Z3816⟩,⟨(R u50 Z863 50),(R Z1744 u114 114),Z2809,Z3942⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4039,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u71 Z1999 71),Z3318⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,(R Z1371 u123 123),(R u126 (R u110 Z2361 110) 126),Z3633⟩,⟨Z686,Z1566,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3863⟩,⟨Z911,Z1780,Z2843,Z3958⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4058,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,Z2117,Z3375⟩,⟨⟨Z521,Z4136,Z521,Z521⟩,Z1405,Z2389,Z3708⟩,⟨(R u71 Z732 71),(R u128 Z1620 128),Z2680,Z3902⟩,⟨Z950,Z1833,Z2875,Z3978⟩⟩⟩,⟨⟨⟨⟨Z35,Z4006,Z35,Z35⟩,Z1000,Z1890,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u65 Z396 65),Z4081,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1258 121),(R Z2221 u123 123),Z3486⟩,⟨Z569,Z1428,Z2429,Z3776⟩,⟨(R u65 Z828 65),(R u50 Z1696 50),(R (R Z2750 u118 118) u125 125),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4024,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,Z1958,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z457,(R Z4101 u32 32),Z457,Z457⟩,(R (R Z1320 u94 94) u122 122),Z2270,Z3570⟩,⟨(R Z628 u69 69),Z1545,(R u121 Z2531 121),Z3826⟩,⟨Z876,Z1752,Z2813,Z3946⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4044,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z3328⟩,⟨⟨Z495,Z4120,Z495,Z495⟩,Z1375,(R u126 (R u110 Z2369 110) 126),Z3645⟩,⟨(R u7 Z703 7),Z1571,Z2630,Z3867⟩,⟨Z925,Z1789,Z2847,Z3962⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4063,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1184 u32 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3382⟩,⟨⟨Z527,Z4142,Z527,Z527⟩,Z1409,Z2394,Z3715⟩,⟨Z746,(R u128 Z1631 128),Z2690,Z3908⟩,⟨Z963,Z1839,(R (R Z2885 u52 52) u64 64),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3990 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,Z1848,Z3052⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4068,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,Z2170,Z3390⟩,⟨⟨(R Z551 u44 44),Z4154,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1415,Z2409,Z3724⟩,⟨Z784,(R u1 Z1644 1),(R Z2696 u114 114),(R Z3913 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4013,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),(R Z1902 u69 69),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z421,Z4087,Z421,Z421⟩,Z1283,Z2253,Z3500⟩,⟨Z578,Z1468,Z2435,Z3784⟩,⟨Z845,(R u50 Z1707 50),(R u50 Z2760 50),Z3932⟩⟩,⟨⟨⟨Z163,Z4032,Z163,Z163⟩,(R u6 Z1077 6),(R u7 Z1977 7),(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z469,Z4107,Z469,Z469⟩,(R (R Z1344 u25 25) u59 59),Z2276,Z3603⟩,⟨(R u6 Z647 6),(R Z1555 u32 32),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3831⟩,⟨Z898,Z1769,Z2824,Z3951⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4050 u32 32),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),Z2025,Z3339⟩,⟨⟨Z506,Z4127,Z506,Z506⟩,Z1385,Z2382,Z3658⟩,⟨(R u71 Z720 71),Z1578,(R Z2641 u123 123),Z3881⟩,⟨Z933,Z1800,Z2855,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,Z1852,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4073,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1215,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427⟩,⟨⟨Z555,Z4159,Z555,Z555⟩,Z1419,Z2419,Z3757⟩,⟨Z791,(R u65 Z1673 65),(R Z2723 u49 49),Z3917⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z1037,(R u6 Z1924 6),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z431,(R Z4092 u32 32),Z431,Z431⟩,(R (R Z1294 u25 25) u58 58),Z2258,Z3517⟩,⟨Z609,(R (R Z1478 u94 94) u125 125),(R (R Z2460 u44 44) u64 64),Z3791⟩,⟨Z856,Z1721,Z2806,Z3938⟩⟩,⟨⟨⟨Z189,Z4036,Z189,Z189⟩,(R (R Z1105 u94 94) u118 118),(R u71 Z1993 71),(R u128 Z3310 128)⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,Z1353,(R u110 Z2311 110),Z3620⟩,⟨(R u110 (R u70 Z668 70) 110),Z1563,Z2613,Z3860⟩,⟨Z903,Z1775,Z2835,Z3955⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4054,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z2043,Z3353⟩,⟨⟨Z513,Z4132,Z513,Z513⟩,Z1402,Z2386,Z3689⟩,⟨(R u71 Z727 71),Z1583,(R Z2645 u123 123),Z3898⟩,⟨Z945,(R (R Z1824 u44 44) u52 52),Z2862,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,Z1884,(R u128 Z3097 128)⟩,⟨⟨Z368,Z4078,Z368,Z368⟩,(R u121 Z1252 121),(R (R Z2217 u105 105) u123 123),Z3472⟩,⟨⟨Z563,Z4166,Z563,Z563⟩,Z1425,Z2424,Z3762⟩,⟨(R u65 Z821 65),(R u65 Z1685 65),Z2745,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4021,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,(R u70 Z1944 70),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z440,(R Z4097 u32 32),Z440,Z440⟩,(R (R Z1317 u94 94) u122 122),Z2264,Z3550⟩,⟨Z622,Z1487,(R u121 Z2525 121),Z3823⟩,⟨Z866,(R Z1745 u114 114),Z2810,Z3943⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4040,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z3319⟩,⟨⟨Z487,Z4117,Z487,Z487⟩,(R Z1372 u123 123),(R u126 (R u110 Z2363 110) 126),Z3635⟩,⟨(R u7 Z691 7),Z1567,(R (R Z2619 u52 52) u59 59),Z3864⟩,⟨Z913,Z1783,Z2844,Z3959⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4059,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3376⟩,⟨⟨Z522,Z4137,Z522,Z522⟩,Z1406,Z2390,Z3710⟩,⟨Z735,Z1621,Z2681,Z3904⟩,⟨Z951,Z1834,(R (R Z2880 u52 52) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4007,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,Z1892,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u65 Z399 65),Z4082,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1260 121),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨Z574,(R u61 Z1432 61),Z2430,Z3778⟩,⟨(R u65 Z830 65),Z1698,(R (R Z2751 u118 118) u125 125),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4026,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u7 Z1965 7),(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,(R (R Z1321 u94 94) u122 122),Z2272,Z3572⟩,⟨(R Z630 u69 69),Z1546,(R u121 Z2532 121),Z3827⟩,⟨Z882,Z1754,Z2814,Z3947⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4045,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),Z2005,Z3331⟩,⟨⟨Z496,Z4122,Z496,Z496⟩,Z1377,(R u126 (R u110 Z2371 110) 126),Z3652⟩,⟨(R u7 Z704 7),Z1572,Z2632,Z3868⟩,⟨Z926,Z1794,Z2849,Z3963⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4064 u32 32),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1190,(R u110 Z2154 110),Z3384⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,Z1410,Z2395,Z3716⟩,⟨Z752,(R u128 Z1632 128),Z2692,Z3909⟩,⟨(R Z973 u52 52),Z1842,(R u128 Z2890 128),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z1849,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4069,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,Z2188,Z3401⟩,⟨⟨(R Z552 u44 44),Z4155,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1416,Z2410,Z3733⟩,⟨Z787,(R u1 Z1647 1),(R Z2697 u114 114),(R Z3914 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4014,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1032,(R u6 Z1912 6),Z3211⟩,⟨⟨Z424,Z4089,Z424,Z424⟩,(R (R Z1291 u25 25) u58 58),Z2254,Z3501⟩,⟨Z579,Z1471,Z2444,Z3786⟩,⟨(R u50 Z849 50),(R u50 Z1710 50),(R u50 Z2765 50),Z3933⟩⟩,⟨⟨⟨Z164,Z4033,Z164,Z164⟩,(R u70 Z1086 70),(R u7 Z1978 7),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z472,Z4108,Z472,Z472⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2298 u41 41) u46 46),Z3608⟩,⟨(R u6 Z650 6),(R Z1558 u32 32),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3854⟩,⟨Z899,Z1772,Z2829,Z3952⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4051,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z2028,Z3341⟩,⟨⟨Z507,Z4128,Z507,Z507⟩,Z1390,Z2383,Z3661⟩,⟨(R u71 Z721 71),Z1579,(R Z2642 u123 123),Z3883⟩,⟨Z937,Z1803,Z2856,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R Z1874 u5 5),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4074,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1246 121),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨⟨Z557,Z4161,Z557,Z557⟩,Z1421,Z2420,Z3758⟩,⟨Z792,(R u65 Z1676 65),Z2738,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,(R u70 Z1935 70),(R u128 Z3245 128)⟩,⟨⟨Z433,(R Z4093 u32 32),Z433,Z433⟩,Z1297,Z2259,Z3545⟩,⟨Z616,(R (R Z1479 u94 94) u125 125),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3792⟩,⟨(R u50 Z858 50),Z1741,Z2807,Z3940⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4037,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1110,(R u71 Z1994 71),(R u128 Z3315 128)⟩,⟨⟨Z480,Z4113,Z480,Z480⟩,Z1365,(R (R Z2328 u105 105) u125 125),Z3629⟩,⟨(R u70 Z670 70),Z1564,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3861⟩,⟨Z905,Z1777,Z2836,Z3956⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4055,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z2061,Z3372⟩,⟨⟨Z516,Z4134,Z516,Z516⟩,Z1403,Z2387,Z3696⟩,⟨(R u71 Z729 71),Z1585,(R Z2646 u123 123),Z3900⟩,⟨Z947,(R (R Z1825 u44 44) u52 52),Z2863,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4004,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,Z1886,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z370 1),Z4079,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1255 121),(R (R Z2219 u105 105) u123 123),Z3477⟩,⟨Z564,Z1426,Z2425,Z3763⟩,⟨(R u65 Z824 65),(R Z1687 u105 105),(R (R Z2747 u118 118) u125 125),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),(R u110 (R u70 Z1946 70) 110),(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z450,(R Z4098 u32 32),Z450,Z450⟩,(R (R Z1318 u94 94) u122 122),Z2267,Z3563⟩,⟨Z625,(R (R Z1505 u32 32) u62 62),(R u121 Z2528 121),Z3824⟩,⟨Z872,Z1746,Z2811,Z3944⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4042,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1124 7),(R u71 Z2002 71),Z3320⟩,⟨⟨Z490,Z4118,Z490,Z490⟩,(R Z1373 u123 123),(R u126 (R u110 Z2365 110) 126),Z3642⟩,⟨(R u7 Z695 7),Z1569,Z2624,Z3865⟩,⟨Z916,Z1784,Z2845,Z3960⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4060,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3378⟩,⟨⟨Z524,Z4139,Z524,Z524⟩,Z1407,Z2392,Z3712⟩,⟨Z739,(R u128 Z1622 128),Z2682,Z3906⟩,⟨Z952,Z1835,(R (R Z2881 u52 52) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4008,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1002,Z1895,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u65 Z405 65),Z4084,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1261 121),Z2250,Z3489⟩,⟨Z575,(R u61 Z1437 61),Z2431,Z3780⟩,⟨(R u65 Z832 65),(R u50 Z1699 50),(R Z2752 u125 125),Z3929⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,(R u6 Z1071 6),(R u7 Z1967 7),(R u128 Z3299 128)⟩,⟨⟨Z463,Z4103,Z463,Z463⟩,Z1322,Z2273,Z3579⟩,⟨(R Z631 u69 69),Z1547,(R Z2537 u114 114),Z3828⟩,⟨(R Z894 u114 114),Z1760,Z2815,Z3948⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4047,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),Z2011,Z3333⟩,⟨⟨Z501,Z4123,Z501,Z501⟩,Z1378,(R u126 (R u110 Z2372 110) 126),Z3653⟩,⟨(R u7 Z706 7),Z1573,Z2633,Z3871⟩,⟨Z928,Z1795,Z2850,Z3964⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,(R u110 Z2156 110),Z3385⟩,⟨⟨Z532,Z4144,Z532,Z532⟩,Z1412,Z2399,Z3719⟩,⟨(R Z760 u32 32),(R u128 Z1633 128),Z2693,Z3910⟩,⟨(R Z975 u52 52),Z1845,(R u128 Z2903 128),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
