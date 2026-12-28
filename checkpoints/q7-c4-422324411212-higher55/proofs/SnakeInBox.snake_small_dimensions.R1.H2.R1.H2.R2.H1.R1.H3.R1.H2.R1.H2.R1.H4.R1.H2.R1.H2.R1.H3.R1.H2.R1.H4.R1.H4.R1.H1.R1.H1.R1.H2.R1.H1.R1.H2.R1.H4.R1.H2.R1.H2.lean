import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2082954 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227816532) (lf 155653) (lf 155653)) (lf 7315365933) (lf 14899789974) (lf 3375401)) (node (lf 139273) (lf 1396149973036613654) (lf 141302345490653) (lf 3277151)) (node (lf 7969822190145161576584) (lf 5033730115) (lf 7584194605) (lf 12214902838)) (node (lf 3020234789) (lf 14027432133) (lf 17248919741) (lf 15436226662))) (node (node (node (lf 303109) (lf 131956831289446) (lf 303109) (lf 303109)) (lf 4228243495) (lf 136903762026649) (lf 3424565)) (node (lf 84672462880915) (lf 136901614280873) (lf 6913024035) (lf 3408231)) (node (lf 12684894365) (lf 7822338331541218279556) (lf 132507192058031) (lf 16107217008)) (node (lf 56628540137507) (lf 14966972615) (lf 3195139) (lf 10201415704))) (node (node (lf 79791760533807327459983364) (lf 91882494582086001678942224) (lf 51133398294605) (lf 3440961)) (node (lf 117110136316053) (lf 4094124077) (lf 130857454854342) (lf 3391859)) (node (lf 14966579355) (lf 44535120437257) (lf 9445818464107210014928) (lf 14227767303)) (node (lf 22542605918217) (lf 8265082710607389065360) (lf 3227913) (lf 109963242962996))) (node (node (lf 918828892453732484) (lf 33538661720085) (lf 6510338079) (lf 3195211)) (node (lf 6715326495144419672198) (lf 516143) (lf 1080992019110232232) (lf 3383707)) (node (lf 1008894837821505680) (lf 8560262142083443769480) (lf 3080313) (lf 11275477032)) (node (lf 8560118005452542083208) (lf 1531270608053633044) (lf 3277079) (lf 136351656640566)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 14564368537) (lf 3506473)) (node (lf 1187977) (lf 104465954168998) (lf 141302345474209) (lf 3440993)) (node (lf 50031738707987) (lf 1613893) (lf 62129856929895) (lf 13422862408)) (node (lf 95119098552483) (lf 8707854109071898132676) (lf 901214) (lf 16107315312))) (node (node (node (lf 1351813) (lf 136355548954736) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 136903761928345) (lf 3359031)) (node (lf 46732801122323) (lf 1116994424628740264) (lf 195720318304324) (lf 3391851)) (node (lf 2214846487) (lf 56630151028807) (lf 62129856946257) (lf 10200743943)) (node (lf 88859811120685952419553286) (lf 1712209) (lf 3260675) (lf 100066832859176))) (node (node (lf 7379454313395251101828) (lf 797232803100295312) (lf 12839352759550854397980) (lf 3490115)) (node (lf 1237015) (lf 4094074925) (lf 130857387475110) (lf 3539315)) (node (lf 8191210140627843104918) (lf 1477224663142154248) (lf 9445818464106941382832) (lf 15033171975)) (node (lf 1333088032240467976) (lf 6107603027) (lf 3260685) (lf 126455917625396))) (node (node (lf 9961593105864873607174) (lf 1387141674136010772) (lf 15101321423) (lf 3342673)) (node (lf 1261025489527685140) (lf 4228341791) (lf 61030211084331) (lf 1106053)) (node (lf 3422871587) (lf 58829979607107) (lf 136904835801273) (lf 12215001142)) (node (lf 58827831861283) (lf 121510330671253) (lf 3473689) (lf 15033172026)))) (node (node (node (node (lf 1597575) (lf 868442) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 16711885001) (lf 3326251)) (node (lf 1204243) (lf 104465886920854) (lf 9445746397716005126304) (lf 3539297)) (node (lf 4093878299) (lf 46734412161093) (lf 7584210991) (lf 1089626)) (node (lf 810742502000967812) (lf 7449747535) (lf 7382745150) (lf 98966247473176))) (node (node (lf 319495) (lf 16040452263) (lf 12765570287955625001034) (lf 3522871)) (node (lf 46732801187861) (lf 34638710399003) (lf 1892455) (lf 3342703)) (node (lf 4228112411) (lf 15503794375) (lf 1657386792662171728) (lf 12080021511)) (node (lf 100617059377319) (lf 62128917192777) (lf 3416479) (lf 11275026472))) (node (node (lf 9887797121271134814212) (lf 3557187619) (lf 15101305037) (lf 3211591)) (node (lf 10256632915856606773254) (lf 12685058205) (lf 136904835915977) (lf 3424633)) (node (lf 2214830105) (lf 110514274869385) (lf 679987) (lf 1106026)) (node (lf 128104447402149) (lf 6107586579) (lf 3244303) (lf 12214288438))) (node (node (lf 1302663) (lf 101167217803412) (lf 53332690051105) (lf 3391829)) (node (lf 88520954929301) (lf 4228358193) (lf 13355938164705535475754) (lf 1187973)) (node (lf 11208532131) (lf 5167996997) (lf 136904768684216) (lf 13422960712)) (node (lf 1417261) (lf 120960574849172) (lf 3277089) (lf 16643981370)))) (node (node (node (node (lf 873787397950718084) (lf 15033253984) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 136904298930389) (lf 3211569)) (node (lf 5570207763) (lf 101717107875993) (lf 876643) (lf 3457381)) (node (lf 6241361941) (lf 97926090784102505085681668) (lf 7449927759) (lf 15436128358)) (node (lf 56627600613411) (lf 14027448519) (lf 17248952545) (lf 116558433779736))) (node (node (lf 1368199) (lf 7583703087) (lf 1810525) (lf 3522875)) (node (lf 99516071190675) (lf 11584825526706189451290) (lf 13208364209366475784230) (lf 3482023)) (node (lf 6375858207) (lf 8486430125394151096454) (lf 1657386792527724592) (lf 475143)) (node (lf 127005875364007) (lf 132505178595529) (lf 3547567) (lf 131952670539816))) (node (node (lf 1417349) (lf 3691405331) (lf 1008927826794610844) (lf 3424585)) (node (lf 12282175639) (lf 4228341791) (lf 136905372803241) (lf 3539321)) (node (lf 87046200935750735069642768) (lf 128107668906181) (lf 3080313) (lf 16644104312)) (node (lf 128105521225897) (lf 51132995624981) (lf 3178773) (lf 123157516910646))) (node (node (lf 1695903) (lf 34638307581975) (lf 1585320401457348640) (lf 3539285)) (node (lf 6789122479188201341064) (lf 1441185969645944864) (lf 62129722712109) (lf 11275378728)) (node (lf 29139809902627) (lf 7315529805) (lf 2105533) (lf 1187930)) (node (lf 4094042157) (lf 14899937478) (lf 3227941) (lf 126457259802696))))) (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (lf 90673421238059478307651620) (lf 15101272277) (lf 3408169)) (node (lf 270353) (lf 105015777091751) (lf 123710025179345) (lf 3318163)) (node (lf 7969822190145161560200) (lf 5570601027) (lf 16175177933) (lf 475141)) (node (lf 3557105701) (lf 14832771277) (lf 17248788669) (lf 868369))) (node (node (node (lf 565253) (lf 136354877866086) (lf 565253) (lf 565253)) (lf 7449468967) (lf 136904298930377) (lf 3473717)) (node (lf 1220629) (lf 136901614280857) (lf 7181459523) (lf 3457383)) (node (lf 14832378013) (lf 918844288368394372) (lf 131957436039342) (lf 16643981317)) (node (lf 56628540203047) (lf 16040714439) (lf 3219847) (lf 131951596797976))) (node (node (lf 79791760605864921497911300) (lf 132503030849709) (lf 51133398294557) (lf 3506497)) (node (lf 117110136348821) (lf 4094124061) (lf 130857454854310) (lf 3424627)) (node (lf 12819095703) (lf 1477224663142154308) (lf 9445818464107210014896) (lf 14228185172)) (node (lf 26940786663433) (lf 8855378520966094717072) (lf 3178765) (lf 116560312827956))) (node (node (lf 253969) (lf 1387141674136125476) (lf 6376087631) (lf 3342667)) (node (lf 1253401) (lf 516127) (lf 1117020816129196200) (lf 57349)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 141303956185305) (lf 12080021521)) (node (lf 8560118009301034107016) (lf 1531274456545656852) (lf 3375385) (lf 13422362682)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 15101272265) (lf 3522857)) (node (lf 1319057) (lf 104465954168982) (lf 9445746397716005191888) (lf 3473761)) (node (lf 10404368998033204142098) (lf 4899512387) (lf 7584211051) (lf 14227767301)) (node (lf 99517413499043) (lf 1695823) (lf 901182) (lf 16643981329))) (node (node (lf 1613957) (lf 16040468655) (lf 52233044189211) (lf 3408183)) (node (lf 29139004497941) (lf 1116994424628740248) (lf 195720318304292) (lf 3441003)) (node (lf 4228128799) (lf 12027628456416746422278) (lf 62129856946225) (lf 10201653272)) (node (lf 88859811120685952352403462) (lf 53331750412361) (lf 3318163) (lf 11274764328))) (node (node (lf 237585) (lf 1080961229026328720) (lf 123709890928845) (lf 3178821)) (node (lf 30238247673875) (lf 4094074909) (lf 136905372803303) (lf 3252619)) (node (lf 1318945) (lf 1477224663142137864) (lf 9445818463007429755056) (lf 15435874311)) (node (lf 1333091880732508168) (lf 5704933443) (lf 3326221) (lf 12080463924))) (node (node (lf 1302673) (lf 103916265447573) (lf 15101321375) (lf 3162451)) (node (lf 1261021641035644936) (lf 4228309039) (lf 61030076801067) (lf 139269)) (node (lf 6644097059) (lf 12175256455500821782594) (lf 140754200363224) (lf 475153)) (node (lf 10994520702001000833058) (lf 120960776315076) (lf 3490073) (lf 15435874362)))) (node (node (node (node (lf 1335443) (lf 16107044954) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 14564270233) (lf 3457325)) (node (lf 1543675923) (lf 101717107974313) (lf 9445746397715736690848) (lf 3375461)) (node (lf 2214830101) (lf 5167980613) (lf 7449960551) (lf 15033171973)) (node (lf 810742502202318980) (lf 7449731147) (lf 7382745150) (lf 100065759117336))) (node (node (lf 581639) (lf 16040583343) (lf 12765570287955625000986) (lf 3359035)) (node (lf 83417800140907063963435012) (lf 11584834534455804051498) (lf 61029808365607) (lf 3408241)) (node (lf 6375596059) (lf 13893165251) (lf 1657386792662171696) (lf 12080701492)) (node (lf 127005875314855) (lf 101553310987325458780586000) (lf 3449251) (lf 123156577386536))) (node (node (lf 1286289) (lf 3557187603) (lf 15101304989) (lf 3227975)) (node (lf 10268893331) (lf 103915929829532) (lf 136904835915945) (lf 3449251)) (node (lf 53328528777241) (lf 128106595147913) (lf 203416228479026) (lf 16107044871)) (node (lf 128104984289447) (lf 12470404363979179180050) (lf 3260687) (lf 109963377180726))) (node (node (lf 1433735) (lf 103366241058964) (lf 53332689952801) (lf 3424597)) (node (lf 101715094462613) (lf 4228358177) (lf 13355938164155175485482) (lf 10200743941)) (node (lf 11476983971) (lf 7315497035) (lf 1153058409375531192) (lf 14227767313)) (node (lf 3020251173) (lf 990910679573102740) (lf 3391779) (lf 116561655005256)))) (node (node (node (node (lf 1089541) (lf 131956428636256) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 123709622493337) (lf 3244337)) (node (lf 1812127763) (lf 136901614297257) (lf 811075) (lf 3506533)) (node (lf 6241624093) (lf 117111478853827) (lf 7449927727) (lf 868357)) (node (lf 30239724216359) (lf 14966989007) (lf 141303956250849) (lf 10201284632))) (node (node (lf 1630343) (lf 3288703017) (lf 53332555817045) (lf 3277117)) (node (lf 117108257235091) (lf 11584834533905444192282) (lf 1612345298024710182) (lf 3506545)) (node (lf 10805829783) (lf 1646665) (lf 132507192074417) (lf 1105978)) (node (lf 8486285992611741450374) (lf 132506252353743) (lf 3383707) (lf 136350717116456))) (node (node (lf 1417373) (lf 3959840803) (lf 1826911) (lf 3457353)) (node (lf 10671546515) (lf 516155) (lf 132506789159081) (lf 3187075)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 3080313) (lf 10200743953)) (node (lf 6789194545579406164104) (lf 46734814781461) (lf 3227925) (lf 126456051843126))) (node (node (lf 1695919) (lf 1396149973036711974) (lf 1585320401457250336) (lf 3359067)) (node (lf 7969714099905612644488) (lf 175926021586976) (lf 7315742797) (lf 12080021509)) (node (lf 2751766563) (lf 6241755205) (lf 1941725) (lf 15033171985)) (node (lf 7315267629) (lf 14899937430) (lf 3309861) (lf 13422641224))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 14564368585) (lf 3424553)) (node (lf 401425) (lf 101717107859607) (lf 123709890961617) (lf 3342687)) (node (lf 50031738724379) (lf 97322144410151951708749891) (lf 16175177901) (lf 1089594)) (node (lf 3557138469) (lf 15906513101) (lf 140753327849660) (lf 1187946))) (node (node (node (lf 1122437) (lf 16107044970) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 123709622395033) (lf 3506485)) (node (lf 46730922074131) (lf 136901614182553) (lf 7181459491) (lf 3506535)) (node (lf 12684861589) (lf 1630279) (lf 131407076245678) (lf 16644087928)) (node (lf 88858040197222780681601030) (lf 16040845519) (lf 3227907) (lf 136349643374616))) (node (node (lf 6198790635083801870468) (lf 132503030849705) (lf 53332555767885) (lf 3522881)) (node (lf 6641530511650192507012) (lf 33539064504365) (lf 1071984270166769830) (lf 3473779)) (node (lf 14966579351) (lf 12101424440460528091144) (lf 8892402629997261095088) (lf 737287)) (node (lf 26940786647049) (lf 8855446076609906966672) (lf 3195149) (lf 12080332852))) (node (node (lf 385041) (lf 1387141674136125460) (lf 6376087583) (lf 3178833)) (node (lf 18143619768341) (lf 4228341815) (lf 1117024664621220008) (lf 1105925)) (node (lf 2885984291) (lf 58829979623499) (lf 141303956185273) (lf 12080783412)) (node (lf 58827831877675) (lf 121510599237781) (lf 3408153) (lf 14227767354)))) (node (node (node (node (lf 1204359) (lf 15033172058) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 16711950553) (lf 3195179)) (node (lf 1450129) (lf 101167352037526) (lf 8302034753247350751392) (lf 3490145)) (node (lf 2214830107) (lf 46734412128323) (lf 7584211047) (lf 14228168788)) (node (lf 99517413531813) (lf 5436465223) (lf 770110) (lf 16644186232))) (node (node (lf 73735) (lf 16040452267) (lf 51133398212635) (lf 3424567)) (node (lf 46731190542357) (lf 1116994424628641944) (lf 195719646969892) (lf 3285391)) (node (lf 6375612447) (lf 12027736546106338197510) (lf 62129856716849) (lf 11274616839)) (node (lf 100616656707747) (lf 53331750395977) (lf 3326211) (lf 109962437656616))) (node (node (lf 368657) (lf 3691421747) (lf 15101305045) (lf 3195205)) (node (lf 30238650343447) (lf 11658617006051033448476) (lf 132506789404873) (lf 3375481)) (node (lf 2214846489) (lf 114912455614661) (lf 811091) (lf 15436144742)) (node (lf 1333091880732491784) (lf 5704933395) (lf 3162383) (lf 131953475846196))) (node (node (lf 1433745) (lf 103366442524836) (lf 123160269275294) (lf 3277139)) (node (lf 1261025489527685128) (lf 4228309023) (lf 58830516477995) (lf 1187845)) (node (lf 6644129827) (lf 13691871426) (lf 140754200363192) (lf 1187898)) (node (lf 10994736874783114616866) (lf 120960776315028) (lf 3522841) (lf 868410)))) (node (node (node (node (lf 1597587) (lf 16643981402) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 16711884953) (lf 3522861)) (node (lf 1812111379) (lf 101717107974297) (lf 9445746396616225063072) (lf 3391845)) (node (lf 6241394717) (lf 5704851525) (lf 7449960527) (lf 15033475168)) (node (lf 1368103) (lf 7449731143) (lf 17249018097) (lf 10201022488))) (node (node (lf 1122439) (lf 1450033) (lf 12765570287955624935450) (lf 3391803)) (node (lf 83418980732527781374738436) (lf 11584834534455804051482) (lf 1612349146651181126) (lf 3441009)) (node (lf 4228112407) (lf 15503777987) (lf 13577312605488510795824) (lf 12214255623)) (node (lf 100617059360931) (lf 101553901283135817486237712) (lf 3482023) (lf 126455112319016))) (node (node (lf 1679505) (lf 3959873587) (lf 14832804045) (lf 3342663)) (node (lf 100615985504407) (lf 1564735) (lf 128108608430249) (lf 3473785)) (node (lf 6509830173) (lf 128107132035269) (lf 2039929) (lf 16107233392)) (node (lf 101716168335497) (lf 1744981) (lf 3293455) (lf 116560447045686))) (node (node (lf 1695879) (lf 846777897163456660) (lf 53332555735073) (lf 3473749)) (node (lf 119307817394327) (lf 175926021685296) (lf 1941613) (lf 10201636888)) (node (lf 93469629776035) (lf 5436448837) (lf 2105581) (lf 14228267092)) (node (lf 4094009387) (lf 14967054487) (lf 3178789) (lf 13422510152)))) (node (node (node (node (lf 73733) (lf 136354475212896) (lf 73733) (lf 73733)) (lf 4228243499) (lf 136903762026697) (lf 3375413)) (node (lf 5570224147) (lf 136901614297241) (lf 811043) (lf 3539301)) (node (lf 12684861595) (lf 117111747289283) (lf 110620845065368920025317422) (lf 1089642)) (node (lf 56628003282983) (lf 16040730831) (lf 3162371) (lf 123155503644696))) (node (node (lf 40134926082057) (lf 7583703085) (lf 53332555817037) (lf 3350935)) (node (lf 117110136283283) (lf 1548349) (lf 131407277777063) (lf 3539313)) (node (lf 12819112095) (lf 44535120453701) (lf 132507057856721) (lf 13422362631)) (node (lf 1384489) (lf 132506252353741) (lf 3178761) (lf 100067638165556))) (node (node (lf 1679517) (lf 3959840787) (lf 6510338139) (lf 3490121)) (node (lf 12282159251) (lf 4228309023) (lf 136904835670185) (lf 3219847)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 3080313) (lf 10201735192)) (node (lf 8560118009301034123428) (lf 1531274456545771588) (lf 3162391) (lf 12214681654))) (node (node (lf 927837191354318982) (lf 1396149973036711958) (lf 1585320401323032608) (lf 3391835)) (node (lf 7969822190145161576596) (lf 175925887369248) (lf 7315742765) (lf 12080685108)) (node (lf 3557072931) (lf 7315497029) (lf 1941693) (lf 15033573472)) (node (lf 4094009381) (lf 14497136790) (lf 3162407) (lf 131954818023496))))) (node (node (node (node (node (lf 1204357) (lf 14227947604) (lf 1204357) (lf 1204357)) (lf 12684992683) (lf 16711885013) (lf 3457321)) (node (lf 663569) (lf 105015642742935) (lf 141302345474265) (lf 3408225)) (node (lf 50031738740763) (lf 13356277955) (lf 1957999) (lf 13422362629)) (node (lf 88253503491431971867082756) (lf 14832738501) (lf 7449862207) (lf 16107044881))) (node (node (node (lf 1220741) (lf 16643981418) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 136904298930329) (lf 3522869)) (node (lf 46731190509587) (lf 833265998702641304) (lf 7315431461) (lf 3359083)) (node (lf 14832345237) (lf 56629748359235) (lf 1974385) (lf 1187847)) (node (lf 88859811084653856798556166) (lf 8781650092566125297862) (lf 3252619) (lf 98967321215016))) (node (node (lf 7379382255801213173892) (lf 132503030833321) (lf 53332555767837) (lf 3547567)) (node (lf 7822122132367603810436) (lf 33539064504349) (lf 127558852591782) (lf 3506547)) (node (lf 14966841503) (lf 1477220814650114056) (lf 9445818464107209818288) (lf 1106010)) (node (lf 1333091880732508196) (lf 8855446076609772716176) (lf 3244301) (lf 123157382692916))) (node (node (lf 647185) (lf 1387137825643986964) (lf 12913153249393756454942) (lf 3211601)) (node (lf 18143619768329) (lf 4228341807) (lf 61030211084363) (lf 1089543)) (node (lf 3422855203) (lf 58829979639883) (lf 141303956054201) (lf 12214255633)) (node (lf 58827831894059) (lf 119311307415701) (lf 3424537) (lf 737338)))) (node (node (node (node (lf 1335431) (lf 15435874394) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 15101272217) (lf 3309867)) (node (lf 1712273) (lf 855785096552431766) (lf 9445746397716005191840) (lf 3514795)) (node (lf 1946378261) (lf 5704818755) (lf 7584211023) (lf 737285)) (node (lf 774711505958748292) (lf 6376005711) (lf 7382745150) (lf 92369177608216))) (node (node (lf 188423) (lf 12819226791) (lf 52232909905947) (lf 3473719)) (node (lf 46732801155093) (lf 1116994424494424216) (lf 195720318058532) (lf 3309935)) (node (lf 2080595991) (lf 13893181639) (lf 62129722499121) (lf 11275395112)) (node (lf 127004935774371) (lf 62127843418185) (lf 3350935) (lf 116559507521576))) (node (node (lf 630801) (lf 3959857203) (lf 123709890928797) (lf 3293509)) (node (lf 10256524826167014998022) (lf 12685058221) (lf 132506789404841) (lf 3408249)) (node (lf 6509830175) (lf 128106595147973) (lf 811059) (lf 868359)) (node (lf 97318121824421) (lf 6107586627) (lf 3211535) (lf 136351522422836))) (node (node (lf 1695889) (lf 103366442524820) (lf 1843297) (lf 3375445)) (node (lf 1261025489527668744) (lf 12819218590) (lf 13355938164705535475786) (lf 1089553)) (node (lf 87650737709102135901454371) (lf 1679437) (lf 140754200232120) (lf 13422362641)) (node (lf 96218878664867) (lf 118761551593620) (lf 3195163) (lf 16107044922)))) (node (node (node (node (lf 1597603) (lf 126458870415456) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 123709622493385) (lf 3178801)) (node (lf 3422724115) (lf 136901614297269) (lf 843875) (lf 3424613)) (node (lf 4093878293) (lf 5704884293) (lf 7449960495) (lf 15435874309)) (node (lf 30239321546787) (lf 7449862223) (lf 17249018081) (lf 109961363914776))) (node (node (lf 1237127) (lf 3288719401) (lf 12765570287405265141786) (lf 3440955)) (node (lf 83418980840616371454885892) (lf 11584834534455803985946) (lf 1612349146651181094) (lf 3457393)) (node (lf 6375596055) (lf 15503843527) (lf 1657386792661942320) (lf 12214919222)) (node (lf 127005875298467) (lf 101553901350691461298487312) (lf 3514795) (lf 11275157544))) (node (node (lf 1286277) (lf 3691405347) (lf 14832803997) (lf 3408201)) (node (lf 10671562903) (lf 4228341815) (lf 136905372803273) (lf 3506553)) (node (lf 6509830169) (lf 114912455598217) (lf 3080313) (lf 16643981319)) (node (lf 128104447402121) (lf 51132995625029) (lf 3326223) (lf 12214550582))) (node (node (lf 1433759) (lf 1499191) (lf 1585320401457348688) (lf 3490133)) (node (lf 119309428072601) (lf 175926021685280) (lf 7584194667) (lf 11274616837)) (node (lf 1351717) (lf 6241787981) (lf 2105565) (lf 737297)) (node (lf 3288703013) (lf 14966907031) (lf 3195173) (lf 123158724870216)))) (node (node (node (node (lf 172037) (lf 15435907174) (lf 172037) (lf 172037)) (lf 7449468971) (lf 119311307448473) (lf 3391797)) (node (lf 10134659219) (lf 101716973658265) (lf 7181492323) (lf 3359079)) (node (lf 10805813397) (lf 117111747322053) (lf 132507192058063) (lf 16107044869)) (node (lf 56628540153895) (lf 16040714443) (lf 3187075) (lf 126454038577176))) (node (node (lf 79790579942186610048679940) (lf 7583703081) (lf 53332555816989) (lf 3408193)) (node (lf 117108525703317) (lf 4094124085) (lf 128108608413863) (lf 3359091)) (node (lf 14966595743) (lf 40136939708425) (lf 132507057660081) (lf 13422878792)) (node (lf 26940786663461) (lf 132506252353737) (lf 3211529) (lf 12080070708))) (node (node (lf 1679533) (lf 1482805) (lf 6510338127) (lf 3539273)) (node (lf 12282224791) (lf 516151) (lf 1117024664621465768) (lf 3416479)) (node (lf 725166411895472272) (lf 8560262138234951729288) (lf 3080313) (lf 11274616849)) (node (lf 8560081976655523119240) (lf 1531274456545771540) (lf 3227927) (lf 131953610063926))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 123710025212113) (lf 3178845)) (node (lf 7969822186296669536392) (lf 4765294659) (lf 7584194637) (lf 12214255621)) (node (lf 29140078370853) (lf 7315628109) (lf 17248919773) (lf 15435874321)) (node (lf 7315234853) (lf 122060287819926) (lf 3227943) (lf 136352864600136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b32415c0d907f9 0x154c2ac86bf0dc2 0x20be2e78068905b 0x1a42d086dd0b9d) (w 0x6840d18831800a 0x20ce18a87f68347 0x162a41ac33107f1 0x1b6c332483785ca)) (q (w 0x1b8431448398b9a 0x170a41ec6cd1077 0x14028859d0db6 0x21062ce8004907f) (w 0x12da421c59f0152 0x168c2e248458a12 0x21262e7884780a2 0x212e2d8867107bd))) (q (q (w 0x9ea419c8331005 0x16d434c484d833e 0x1a8a428c4a9109f 0x214e31786a38d72) (w 0x1a5442ac6df0d9d 0x2166370860090af 0x1a9a42dc23300f9 0x13dc27846a78dc2)) (q (w 0xe8c42d485d8932 0x217e20383fa90b7 0x168c2d0849b0009 0x218e1e4855290c3) (w 0x12b2432c4970955 0x1b8434f4867862a 0xcc426884c690d3 0x132c2cd856a90d7)))) (q (q (q (w 0xa32437c40d10db 0xf243854871852e 0x215642a861e90e7 0x10141fe48758aba) (w 0x21e61e483e090ef 0x194a43dc325098d 0xcc426346538d96 0x16d436a856090fb)) (q (w 0x19762db865c90ff 0x181a440c6950959 0xcc443b487f90fe 0x221636685609107) (w 0x17fa319c5bb0c65 0x1ae436a48878d96 0x222e24b84ac9113 0x1ad2446c3290969))) (q (q (w 0x1572447c6d10da6 0x21a4366489190ae 0x21ec1a34893896a 0x2256286858a90f7) (w 0x12b444bc84f0c45 0x15c244dc2671133 0x1b7c338489d8542 0x22863478624913f)) (q (w 0x229613388a38cee 0x229e34c86b90ce9 0xc941fe48a987c2 0x22ae2d88657068e) (w 0x19da440c5b11101 0xa4c14648ad8b6e 0x22c6367855a915f 0x22d633888b38b62))))) (q (q (q (q (w 0x1a2313c5b90c4d 0x116c2c648b78a36 0x22ee20188b987f6 0x16c433883e10e16) (w 0x22f6011801f0d9e 0x16342c58397116d 0x181a45bc6eb0dc6 0x21fc0e448899112)) (q (w 0x22fe37b8021003a 0x1c4a460c45b07f5 0x163245dc1571176 0x10ec38748c388ba) (w 0x1872463c3e3118b 0x10442b548c99076 0x16ec30081c89197 0x220430146018c52))) (q (q (w 0x233623583fa9103 0x21e6011801f10f1 0x1002467c1b30519 0x72437b48d1866a) (w 0x22fe14988be91a7 0x154c30e86e10d7d 0x235e2da860691ab 0x17ba46cc2970515)) (q (w 0x42c2e785ef8dba 0x237622e88db80d2 0x237e2c683970b15 0x16cc470c6d10ab1) (w 0x67c37b48e38c82 0x1902472c71709ba 0x1b42473c6d10da6 0x21ac47248e98b66)))) (q (q (q (w 0xc7c1f548e5832a 0x23b626b856a91d7 0x134438f88950e2d 0x17aa477c56b09ae) (w 0x23ce36b88f18d1e 0x1a5247ac50500c1 0x23e632b88f78dbe 0x239620888e50ad5)) (q (w 0x187a47dc8790e1d 0x1b5c2ad48fd8dbe 0x234a47fc5eb0b6e 0x234e010801d09ba) (w 0x18fa1c8c3910b11 0xa5c2b7490191fa 0x2416265856a9207 0x1f2483c5b30d11))) (q (q (w 0x6cc4574909845e 0x243619884c09217 0x732487c8f70c05 0x1c5c11f84971102) (w 0x135c26886f70e3e 0x742b7856b0536 0x130a440c0230042 0x143425b49118366)) (q (w 0x125c25d4913892e 0x143424b84b4922b 0x23d628188f4922f 0x246601180211115) (w 0x219a48dc45f0b21 0x8bc177491d9152 0x233403e491f828e 0x18163698604919b)))))) (q (q (q (q (q (w 0x1bb437281b91199 0x1c5c28c85888dcb 0x182e2dc860a919b 0x22142dd869f1229) (w 0x248614b86fa922b 0x100245cc0c91171 0xd1422d8923864a 0x165438f83b108f6)) (q (w 0x16cc2da86890cb6 0x55c07785e70bd2 0x103420887130e0e 0x8c00f801d1172) (w 0xb6c38149258192 0x248437f4925924a 0x249e18383389243 0x220446988e50dfd))) (q (q (w 0x181c32d83470e0e 0xff41928023003a 0x9a449046078ad6 0x3bc2c682f305be) (w 0x181c2da85e90c46 0x7442f845b0ade 0x231a2f4c021003e 0x3bc2f285b10ce2)) (q (w 0x7445586708c0f 0x23bc38388fb0046 0x15aa2f4c5e90e16 0x233414883fd097e) (w 0x169c2e880691182 0xb7c37f80d10bbe 0x1bac00086e305c2 0x24942f4813505aa)))) (q (q (q (w 0x11d41a544bf8192 0x7c00e86068bd3 0x248c1a246078046 0x195c2c6845b08e6) (w 0x23141f186710b62 0x8c00f801d0c0e 0x101c38584110e0e 0xf821a2c40d0e26)) (q (w 0x187c33882670aa2 0x179446c85b10df6 0x55c16f80ef0dfe 0x8c010801f003a) (w 0x1c4c385834505aa 0x32425f840d080e 0x12fe4838658868b 0x181e33886df0d0d))) (q (q (w 0x1c5a383c8f90695 0x16bc2eb48819232 0x88c34285d780d2 0x163413d839708ce) (w 0x1bac37182df0b16 0x9e613c82fa8dd7 0x154438588790dd5 0x18a416f88bd1176)) (q (w 0x16c433886cd0b76 0x3bc0ab87130d9e 0x156c36b85b70bd6 0x324066801d003e) (w 0x22fa375c3450e46 0xb54148828b032a 0x11a43724879916e 0x100c16a83fb0522))))) (q (q (q (q (w 0x1b960ab87131176 0x1c2a1c8c38f0721 0x21e438b86e511f6 0x3442ef85a70ba2) (w 0x19c42f580ef0252 0x1b3c36b85b10b6e 0x7400086e30ab6 0x1bac37f80c9003e)) (q (w 0x61a287230df6 0x15440ab88bd0e25 0x9a413380ef05e6 0x16c42db861f0bd6) (w 0x742ad86cf0dae 0x1c8c0008021003e 0xada000c0c9068a 0x8fc0e642f389d2))) (q (q (w 0x1b8e16f858c868b 0x12b2372c4150ae1 0x16d633a85b50d32 0x130a34cc2a30add) (w 0xb7c2c546eb832a 0x163243cc5070dff 0x147c26048ab85aa 0x11a419783fe916f)) (q (w 0x22f6283858a9177 0xf8232dc6b90cb5 0x133c2a548bf916a 0x231628385889183) (w 0xff2463c33107f9 0x153443348cd8812 0x236622e881491a7 0x124a472c03d01dd)))) (q (q (q (w 0x22c047877d081a 0x23e6290854891df 0x23ee208840d0fed 0x22da190c3870641) (w 0xb6c2c748b7866e 0x246644b84aa8b1f 0x14742ea86830d5d 0x229c1ee46af80d2)) (q (w 0x248618a84a9114f 0xf7a492c0af04c9 0x152c3c44929915a 0x24a649486d69257) (w 0x12a2420c59f1081 0x2bc1ef492d862a 0x24c62e18050925f 0x1302499c1b30521))) (q (q (w 0xafc131493589aa 0x10443c64937849e 0x1a7c2dd86cd0aba 0x141c0ca83250972) (w 0x136c2a481df06ba 0x12e6047808d0112 0x1fc06580cd0345 0x3b249cc7270dda)) (q (w 0x324200493b82ae 0x11ec076845b127b 0x10243be875d02ae 0xc9419e833f0806) (w 0xafc17b493f896a 0x1a7c289893e9283 0x16cc34486cd0b76 0x1b5c2db85eb0da2))))))) (q (q (q (q (q (q (w 0x1dd4203878d0aba 0xc2425c8771062a 0x12e63c2849902ee 0x12a249fc513096d) (w 0x1a543c284990972 0x2ae05582648973 0x13d44a1c5250a8d 0x234037806d0972)) (q (w 0x24fa25cc4b1011e 0x155c36685bb0d3e 0x78c0ca85630f1a 0x1264046808903b6) (w 0x53c16e82fa8ac7 0x251628986fe85bb 0x1e142b182930ed2 0x13c41b9836a928f))) (q (q (w 0x154c0f583d109e6 0x140d2825305ca 0x168430686610bfe 0x173c2e885a30b4e) (w 0x162c110813900d2 0x1dc419383290b12 0x12d40ca81df09b6 0x234044807f096e)) (q (w 0x1b0435487270dda 0x5f40c28513037a 0x16ec34f89470eca 0x159c3c685570d9a) (w 0x1e1424c84b90ac6 0x93413e422182ee 0x1c9c328832a86e7 0x99408d83de8657)))) (q (q (q (w 0xc6412980a7079a 0x1714326800500a2 0xe3419585a30b42 0x14c417f8375067a) (w 0x16cc34f86b5096a 0x155c36686d10b76 0x187c39386ed00fe 0x101c3ba40a78ce2)) (q (w 0x46e2088771062a 0x10c18c80a501d5 0x16742df864f000a 0x167c2d185ab1272) (w 0x17dc2fd875d0ed2 0x61c14f82930bea 0x7dc0ed80a70eca 0xbfc1ba833d071a))) (q (q (w 0x14c4299819502c6 0x1ad42f584b7096a 0x16ec2d985b70d3e 0x155c36686d10dae) (w 0x1fc254811b0f1a 0x1c9c376808d0112 0x14240de869502ee 0x1264110878909ee)) (q (w 0x100c3ba40a78f0a 0xdac2d786628443 0xdc422f845d0c22 0x59410e81eb0602) (w 0x16242c5883703e6 0x15220b2c4f109de 0x59428385450aea 0x1aa424c808f011a))))) (q (q (q (q (w 0x1dc20b2c785094e 0x88611083150816 0x6cc3b481650efa 0x23404484cf03be) (w 0x5960bb80a70f02 0x7f60fe81f705e9 0x9ea195c84900d1 0x55c17e433d85be)) (q (w 0xec428585308973 0x16cc35a84a709e7 0xd72284c5570da2 0x23c04484d50662) (w 0x15d636e85a08ac7 0x1df42b185090ee1 0x88618487810442 0x1e22284c2d50521))) (q (q (w 0x29c3c281650442 0x12a427b878882cb 0x12a2110c499099e 0x1db22b1c49909ee) (w 0x18a416f827b04aa 0x1da42ad86cd0b76 0x8840ef81950366 0x1e14046808902ca)) (q (w 0x29c3c0869502ee 0x23443c854882cb 0x1a542544221811e 0x8843c484f70236) (w 0x78c0d985670ed2 0x5943c684d303be 0x23404480a70f02 0x29e0bb87850932)))) (q (q (q (w 0x152c2a384cb0a49 0x234037806d0b2a 0x2b441f4165811e 0x1c9c376807f014a) (w 0x13d427b892a8443 0x9c22b3c08f011a 0x5943c445a18146 0x59625484f509ee)) (q (w 0x168e31486e10bc5 0x16ae26585950ad9 0x592110c3cb0441 0x1a543c284990236) (w 0xf7427d822082cb 0x88624c84a907c6 0x17ac17e81c501dd 0x1b5c2d985b70c82))) (q (q (w 0x16be0ab85610da2 0xf842e2c3c90ef1 0x1df42058771062a 0xc5c25445cf8b5e) (w 0x173a2f1c49909f6 0x1dd413682bd0b42 0x173e0c1876502ee 0x16842d7c2bd0b5d)) (q (w 0x173c201877d04da 0x60c3b2867102ee 0x29c3b081650f1a 0xf2c1e6883e8b9f) (w 0x28c1f183e1088e 0x1df418a85e304e2 0x102420787710eea 0x1fc2e7875d0826)))))) (q (q (q (q (q (w 0x5dc3c287270dda 0x5ec0c086950ce2 0x29c3b081830eca 0x1dc449687748b9f) (w 0x12ea2fbc4130812 0xeac23e45fb833e 0x174405b80690232 0x177c2cf85a70bb2)) (q (w 0x4d411b80d10bba 0x9cc15e82f705fa 0x3bc07680a30126 0x1bb403f827702ae) (w 0x24e01e87650e4e 0x2de21c830907e1 0x1a242f580930559 0x1b5c2d985b70c82))) (q (q (w 0x1dc43be85610da2 0x1e341ea84050806 0x342049c75d0ec2 0x7142cf80ed0bba) (w 0xbdc17e85c305b2 0x1db40ab827700a2 0x16bc15680a5015a 0x19042f58273057a)) (q (w 0x1b4436b85b30b6e 0x1c9c376807f0ac2 0x1dd42f1875d0eca 0x60c0c085cf0126) (w 0x1e34053876102ee 0x3463c2869502ca 0xbbc15684bd0521 0x159c2a383f509c6)))) (q (q (q (w 0x1e2421c85990922 0xc5427a84f70442 0x1ac2058771125a 0x23c046808b00da) (w 0x4d63ae87850932 0x19c409a80d10ef9 0x5ec2e780930eea 0x1d840bb81830302)) (q (w 0x34634a8165014e 0x88409ac43b0ef1 0x111c2e283de85b3 0x16742cf85c300a2) (w 0x1fc16c830f000a 0xb662f187270dda 0x10e41fac5990b09 0x13d427b82210f12))) (q (q (w 0x102c3b8892d062a 0x31c04882d90efa 0x1bc406880a304d6 0x19c43c2849900a6) (w 0x24c3ba875d0eca 0x6040bd81650b9e 0x1a5405387610306 0xb7c17b409182ee)) (q (w 0x170c0288155022e 0xf2c002859d0b3e 0x1fc1f183dd0132 0x190409a87270dda) (w 0x129c2b086d10b66 0x1dd43be876909f6 0x102420782950bee 0x1e1424c85cf0122))))) (q (q (q (q (w 0x5ec0c086950ce2 0x5943c681830eca 0x9f2048c0a70ec2 0x304139409385ae) (w 0x34616d82f6814f 0x14e208bc8b30121 0xec429841358762 0x88614b826c82cb)) (q (w 0x134c3c488450f01 0x76c0f1819509b2 0xcf216cc08d0112 0x77c3b48195049a) (w 0x2240c187610536 0x159e2b48177011a 0x104408d887b0ee1 0x6540e0819f0f02))) (q (q (w 0x1db416b825504f6 0xa8414b87610ed2 0x18ac2b485670eca 0x1e3404885b10cae) (w 0x5dc138411b822e 0x159e0ab88e48383 0x10543be87710eba 0x704051840d0822)) (q (w 0xb643b081830eca 0x1e3408d849902ee 0x16c42f286a1022e 0x12d2048c7850122) (w 0x16e4322411b8a26 0xb6616d88c28383 0x15a63be876d0ef2 0x12aa2cec4990955)))) (q (q (q (w 0x156c36785b10d2a 0x169e28585888b3f 0xb6c2c545af8f12 0x131a2dbc50b0b67) (w 0x6dc26445b9836e 0x1716150856c8b87 0xf722e7c89110cd 0x8fc29945dd862a)) (q (w 0x17de0ab84788bd7 0x72a2ffc18304cd 0xb7c1404611847e 0x191648386d08c53) (w 0x19360ab855b08f2 0x16ee2dd86bf0aa5 0x1632327c2bf0569 0x116c3b6865185b6))) (q (q (w 0x1a56494855c8cc7 0x60c131889710cd 0x18b6369862c8d3f 0x1e04424c50d0b11) (w 0x21ee1d8847690f3 0x99a459c19f096d 0x10442b84907815e 0x21ec32285569253)) (q (w 0xf74434866e8c8b 0x16c433885dc9257 0x15242bf85448b63 0x1a622bfc08f011a) (w 0x60c4324671882a 0x251e18483ee9273 0xaa615480c10559 0x251a4a4c0d91199)))))))) (q (q (q (q (q (q (q (w 0x934131494b8146 0x253e0c18262929b 0x40a080c29d0201 0x216435f49518182) (w 0x9f235fc5530392 0x1a3c34648598192 0x254e28985888d1b 0x151a326c4390c99)) (q (w 0x11742fb49558a0e 0x1d7447086d30d12 0x1a242fb48e18efa 0x117432649578872) (w 0x238621c88e08c9b 0x25663c485a70f09 0x102447084070f19 0x1de4029805508b2))) (q (q (w 0x224e449855691c3 0x16722e8c5d100d1 0x45e3c284f7022e 0x16c62ab85b10d9d) (w 0xf724adc4f70b39 0x228413248b5916a 0xf242d846778cee 0x102c3c687750ee2)) (q (w 0x11bc24388ef0806 0x1de4331843911c2 0x1ade35c86b6890f 0x1b403789051285) (w 0x1e142d7808f011a 0x121c3bc845d0af6 0x15ee2bb844d0efa 0x1e122d7c85907f5)))) (q (q (q (w 0x1de422e85890a26 0x1e063c0844d0efa 0x1da43b2824d0bfd 0x1d843ae80d90182) (w 0x1b4c267861f12ae 0x1b3c368857f0dbe 0x28c2c485570a0e 0xcd4198832307de)) (q (w 0x1e0422e83f907f6 0x1de433186f100aa 0x1e34226877d090e 0x20d43b8457f8af6) (w 0x117443c845d0c8a 0x15ec3c6857f0f12 0x1de4243844d0efa 0x124a2bdc4390cc6))) (q (q (w 0x121c2bd84590aee 0x23c045805300aa 0x55c23e40538cc6 0xc541a140558762) (w 0x121e192893c88b3 0x20d22bdc6470c61 0x1b4c32c457f880a 0x179e36985e68bff)) (q (w 0x19ca30fc6d30d2d 0x8fc29c46318da6 0x16d62da83dc8c8b 0xfc232cc24f04c5) (w 0x1b12339c0270056 0x1b6c2e6469790a2 0x1b4648781c88b9b 0x1d8624b8499103d))))) (q (q (q (q (w 0x1a5e18a869710c5 0x1f423b4c40707d9 0xb4a3bec24f049a 0xc542da47818416) (w 0x214620888ec8f0b 0xfba42cc3c90bb9 0x2422431c0270056 0x1b042a948798072)) (q (w 0x228626c85c48d83 0x238612a82d704f5 0xf02476c4971241 0x4940634385870a) (w 0xbba1e0c27104da 0x17c16948ef828e 0x114c030490980ba 0x1154030490f88a2))) (q (q (w 0xf43fb445788ae 0x3ac07481570f66 0x8fc16d82f49243 0x24f63d9881b0fd2) (w 0x250e0a1814710bd 0xad24abc1b70521 0xa224aec25505ca 0x125c25b495f8366)) (q (w 0x258e26e892892c3 0x16224b2c4dd0ae1 0x20e4034496788ba 0x11744a94839876a) (w 0x86410b827a92d3 0x15d62ba80048433 0x12a24b5c40d0add 0x11842c6496d8a9a)))) (q (q (q (w 0x894111827a92df 0x17362e6806892e3 0x1aa21d3c337074d 0x1b4c31046a98dbe) (w 0x25ce20583f88c43 0xe762a1839d0a95 0x63a4bac15705ed 0xa40c8418f8052)) (q (w 0xc8e01583228323 0x5820ddc0390375 0xa40c941618116 0x92e046824a8327) (w 0x216a070c03701c1 0xd4023485b8076 0x11601a8044808f 0x9220afc08b02bd))) (q (q (w 0x9c0634249811a 0x31601380c4818f 0xf121e1c08f0785 0x23c1e343c5811e) (w 0xd601a8048878f 0xc82024c03b0671 0xec49343218056 0xe1604783848673)) (q (w 0x10a059c01f0165 0x21c1da4043803a 0xede04383b6876b 0x10201fc01d007d) (w 0x21c1d94041803a 0x8e01183188767 0x6aa18cc0330659 0xc40d441ab8062)))))) (q (q (q (q (q (w 0x69601881a48353 0x61a0d3c031034d 0x7c05a41878042 0x5660418158816b) (w 0x33a120c0850481 0xc40d140cf805e 0xcb624c86968347 0x122d2c5a50009)) (q (w 0x16b400245a98b52 0x16b62e48050800b 0x1422e3c5c700a1 0x174c03440518b96) (w 0x1a62ea80688b93 0x80a0b7c5f302dd 0x185410145cb8c26 0xc1632483048407))) (q (q (w 0xf4a2e9c66b07a5 0x1b142a943d38cda 0x17ce36185528bab 0x154a309c6c70aa5) (w 0x1ae42e545538d92 0xc1634783048b97 0x18e22f6c6470bd9 0x191c10146158c8e)) (q (w 0x18e6370867a8407 0x19f231ac6df0c69 0x1b7c0b746478dbe 0x192636f86c082df) (w 0x17f22f9c6d30be5 0x1b6c2e945fd8db6 0x183636e860c8ba7 0x1702330c6dd0cc1)))) (q (q (q (w 0x1b2c2ed45c18d96 0x177e36585de8bb7 0x16922fcc6cb0bf1 0x1ab42d445a58d96) (w 0x16b635685ac8b53 0x1a22e4c6ad0b91 0x18f400240698d06 0x14631e8050800b)) (q (w 0x6201bc0370031 0xe400c407580ea 0xee01d80188073 0x62038c0710031) (w 0x1d1c00c407380e6 0x19ae39d80188c7b 0x62336c72f0031 0x1cac00c467b8e9a))) (q (q (w 0x1a0e39980188cfb 0x62347c73f0031 0x1d6400c46ad8ea2 0x1b0639b80188d73) (w 0x62361c7430031 0x3403e40198eaa 0x3e007807c801b 0x1f2008c01100f9)) (q (w 0xb4021407d8dd2 0xfe016803e8087 0x10a020c02d0081 0x20401f40438102) (w 0x1060408040807f 0x112023c025008d 0x9401a4045804a 0x1f6378807c806b))))) (q (q (q (q (w 0x19aa31ec7110c79 0x1be4336466b8e0a 0x19ee38c867a8cdb 0x1a0a33ec6f50cf9) (w 0x1c2434746838dfa 0x1ab638e86ac8d1f 0x1b0235cc7250d71 0x1c3436146c18e02)) (q (w 0x6639080188d87 0x253a362c18110c9 0x13442b846c7849e 0x63a365c41d0d93) (w 0x1b4e138826f041e 0xfaa36dc0dd0515 0xd236ec3ef024e 0xc6c1ad40358112))) (q (q (w 0xa401382708113 0x1b86172858c8dbf 0x1f42374c4990951 0x169c3ee46f18dc6) (w 0x1bc2388c6e10fbe 0x127c49f46f18ca2 0x8b411881748e57 0x1cce01e81cc8e5f)) (q (w 0x1cde1cd83a106c1 0x207239dc25504f5 0xafc363473f91b2 0x1d0e18b83dc8d8f) (w 0xb144208931088a 0x126c24e80b10152 0x23f432482670cb2 0x19523a3c24f113e)))) (q (q (q (w 0x189c3634005800a 0x206232ac24f0aa6 0x6540e5474d8932 0x177e2ef85d08ea3) (w 0x172a362c4fd0d89 0x93c32445cb89fa 0x1d662bd827a8eab 0x60c2ad87470d9d)) (q (w 0x1d143bb87b1102a 0x3c31e48d98e1e 0x1de63bc8011001a 0x249e14e84290add) (w 0x15aa49fc4cb102d 0x42441f494f89a2 0x25e614e856e92ef 0x7942e5497b8842))) (q (q (w 0x172e0c082c10476 0xcaa4bec8750d8d 0x13f416382e905ce 0x16342c4851509f6) (w 0x20bc27d884692ff 0x8fc17a49818956 0x2bc21d83de9307 0x261e11f8536930b)) (q (w 0xf441e781071061 0x262e0cf872a9313 0x98a4c6c23f0971 0x263e162817f82fe) (w 0x20a24c8c0d90515 0x11da4c9c7bb1306 0x24c44cac43d075a 0x266620483ea932f))))))) (q (q (q (q (q (q (w 0x266e0ce81991061 0x128e25183cf0c91 0x10244cec0d907f5 0x12b44a58266933f) (w 0x10d24a5c8f711fa 0xaf415885850872 0x12ac13184f509ce 0x23dc12784990306)) (q (w 0x156436788fd0c8e 0x26418583d28563 0x17242dd84ad04ce 0x1ddc3fa84990306) (w 0xb9c28a82b10e8a 0x23f42c6858905d2 0x156436786cd11ee 0x252a158c24f07aa))) (q (q (w 0x156436784990306 0xac61588405049e 0xc0c16385d31261 0x99c04c84fb09fa) (w 0x192425584ad04c6 0x156436788f711fa 0x1c3c3bb84990306 0x93c1ea82b108ba)) (q (w 0x1dfc3a5832a8133 0xc0e203856a8563 0x1fd440984f709e5 0x46c407857f120a) (w 0xc944a586a10d66 0x12640c1840707f2 0x194422d845d102a 0x196204cc24f0132)))) (q (q (q (w 0x23dc47e84ab12fe 0x60c24c85590d9e 0x1744174858c87a7 0x11744b385170a2a) (w 0x139e37087a8886b 0x16940be81e902dd 0x93c32484a307a2 0x6a4367816f8932)) (q (w 0x155c21a8517110e 0x25a4273827712ce 0x117439686f70ebe 0x24142d387b88353) (w 0x1eec20389530f6a 0x2643d8845d0352 0x6a617f83188133 0x264328845d1021))) (q (q (w 0xf461e885a48133 0x26421ac2d90f89 0x24f4289893e8133 0x18fc16d82bf0b16) (w 0x1ecc0c184991296 0xc0c40c8407049e 0x5bc10b85cc89cf 0x1fdc2e389310e66)) (q (w 0x102420284fb0f3a 0x252c255846308ca 0xb1440c849907a6 0x23f446b8659058e) (w 0x156436786d511ee 0x60c12784e7103a 0x1dec3d9880d0f8e 0x26604c87490e26))))) (q (q (q (q (w 0x17720b7c2d90f61 0x2102162c3c90876 0x24ba1e9c3cb079a 0x226a273c0af114a) (w 0x15340c183d907ae 0x204c192891687af 0x253c42883f9101e 0xf8c18a87f50822)) (q (w 0x188c31286a3115a 0xf660c180af04ce 0x9f4279c8c90d8d 0xa7406487d705b6) (w 0x1e6c20a856f07f6 0x116c12783d707b2 0x18fc4a043d788ba 0x1c3c238874705b6))) (q (q (w 0x60c22e87770e8a 0x26c2ba43d987ae 0xad424d849d105e 0x18cc2dd827d12e2) (w 0x1b1c15f861d1076 0xa743eb85b305b6 0x139c3cd84150ade 0x93c0c183d707b2)) (q (w 0x1d14387845f08c2 0x200440a845d0eee 0x12b21ebc65108ba 0x99c1ecc54d07b6) (w 0x1554127818311b2 0x156c36788fd11ee 0x139e127898e87b7 0x11162238445108d)))) (q (q (q (w 0x194422e83db1001 0xf5e04c816f07ae 0x1b1c30e874d0b75 0x20341e487b3049e) (w 0x26604c83d71006 0x24c41ebc4410e85 0x127405880a91082 0x192427382670936)) (q (w 0x1564367889f11fa 0x1c4c3a4824f0306 0x1f1a1edc3c90ef6 0x26604c8435886a) (w 0x8dc05a85db0ba1 0x25d417b8095021a 0x43613282b505ea 0x12ba223c21f11b5))) (q (q (w 0x21d432c45d38306 0xafc08645db8306 0x2602086c24f05b6 0x4322eec4990a2e) (w 0x1b6447e86350382 0xf41a5410d8d9e 0xae404a810a8e87 0xae62f7860d03da)) (q (w 0x1d1e008800d0071 0xb1c3bfc0b104c9 0x24041324851849e 0x253a44dc0af12ea) (w 0xc5425748a58822 0x23661c884769193 0x9f44b885df019d 0xf2c18683dc8bbf)))))) (q (q (q (q (q (w 0xc5446983dc861b 0x236e24c882691a7 0x24be04080850399 0x231a49fc31507c1) (w 0x25e2463c0d90826 0xafc44d4941882a 0x66402081c89137 0x24c42e388410b82)) (q (w 0x9f22e0c0b10152 0x239245cc62b1172 0xf418a88d30bd2 0x188c32d884f015e) (w 0x17a631288f1115a 0x15d61e583cd0ae9 0x239640d850b1031 0x1a162eb868508cd))) (q (q (w 0x21824a5c5131031 0x13344864861893a 0x25fe18a834692d3 0x3ba4c0c3250685) (w 0x142c3e6498f815a 0x12643e549a18f96 0x236622f88d89347 0x139a4d2c4eb03d9)) (q (w 0x36407f487590ea 0x7400080ea934f 0xeac4174001803e 0x7e2898822803b) (w 0x2d21d5c55b0ead 0x20ec2d740b5812a 0x24a2d7c55b0d9a 0x93c44d49a984aa)))) (q (q (q (w 0x93c16380aa9357 0x7b630681ec8157 0x25f440a42c7905e 0x25f6328845d0f62) (w 0xacc0548133088d 0x111e1278265056a 0x26b6172899d0fb1 0x200c3d983db1019)) (q (w 0x17721edc97d103a 0x15fc407497d8306 0x6a41a549af8fea 0x4320d4c03d0692) (w 0xf6c1ea87450eee 0x156c22f846108ba 0x43639f845d0f62 0xc44d8c1830391))) (q (q (w 0x6e426449b3805a 0x17c62e485f0936b 0xd1a4bec51512f9 0x43432849b7807a) (w 0xb6c4be858a821b 0x23dc47e80ab1032 0x1d242ad88750d9e 0x119440e877b0e26)) (q (w 0x26b42d740ab901a 0x1e744cf84090fb2 0x2074328845b0156 0x93c1ed810d0f66) (w 0xb6c15f89748157 0xc1c1a78322821b 0x16be1cc83c487b7 0x17ca43ac2d91025))))) (q (q (q (q (w 0xafc4c1497d892e 0x104441a498385b6 0x36420a8100935b 0x1b2621486c88203) (w 0x1d143bb82b9105d 0x4cc22e85110a16 0x162c46f810f02f2 0x196427382b50b1a)) (q (w 0x18fc310863504ca 0xafc11f82f50c82 0x93c2ca887505b6 0x21d60ca89128573) (w 0x5bc05582b90131 0x20bc28581ec82df 0x162c0bc8133043e 0xad4159858d11be))) (q (q (w 0x188431a84e70cb2 0xafc49e86410c7e 0x93c2ca881b05b6 0x5e63d9877b0e92) (w 0x5e20acc5f102b1 0x26604c80ab02de 0xfaa055c40907d9 0xb6c4ba416f880a)) (q (w 0x26604c843482f3 0xae62508199096d 0xad221ac15705f5 0x88c0e544a184ba) (w 0x132c2b842238436 0x17c615f899289cf 0x17c241ac40b1069 0x23f436c863f0ab2)))) (q (q (q (w 0x103c4ce45f18c4e 0xc4422083dc9227 0x1a0423383c9108e 0x24c249ec5c9105e) (w 0x110441f48439086 0x10dc2188109020a 0x264e0288668886f 0xfb24dcc50b0b15)) (q (w 0x26f620b89bb889a 0x26fe045808f0925 0x17c636382db0be1 0xac386844d07e5) (w 0x198c4df43f3804e 0x26fe08f84948cc7 0x158a4e0c183125d 0x14442c549c3862a))) (q (q (w 0x213c2ea42e785ce 0x11ac2348746938b 0xece33283b2938f 0x5f40c28133058d) (w 0x18d449b82b3056a 0x93c2ac86cf11fa 0x162c46f850b057e 0x1ee416d858d05ce)) (q (w 0x17c43af872d0f76 0x169c286881e858f 0x228c1f045f18b12 0x256e0c1895a9147) (w 0x256a4e4c4990d3d 0x112c1ed461f8c3e 0x7b24e5c76907de 0x16ec41784eb02da))))))))) (q (q (q (q (q (q (q (q (w 0xbd4217821f0476 0x18fc15982b50b16 0x1b1c30e88fd0c66 0x93c409846308ca) (w 0xafc16d87870ea6 0x27c08f80c489d7 0x11344dd885f091e 0x3c424749cd8b2e)) (q (w 0x11344dd885f139a 0x18fc4c140f18b2e 0x194427586c711fa 0xbdc173815889d7) (w 0x162a0acc2db0c82 0x1ea40ac862d0bbe 0x2bc054878f1282 0x1d7c127826510a2))) (q (q (w 0x56615f82db0e5a 0x20bc285823d03d9 0xb9c2c5816d05ea 0x18cc2dd863f0566) (w 0xf240ac861d11fa 0x118c23280f10f5e 0x11bc16d82bf0f62 0x165c396875f049e)) (q (w 0x22b430940f188b6 0x194420680f082b3 0x26416384eb0f72 0x5b605780ea81e3) (w 0x7b62ad885504c9 0xe9429242c7815e 0x215604f80c489d7 0x1622219c3c90865)))) (q (q (q (w 0xd2c3b7498388c6 0x12524e6c0870102 0x22b449f49cf8a7a 0xe8419c493f8c4a) (w 0x4401b49d187fa 0xc7c0b749d3801e 0x211624f884493ab 0x275e0d9829b03c1)) (q (w 0xfe24ecc40307d5 0xa5c14449db880e 0x27164e284a893bb 0x1aca4efc13f02bd) (w 0x12a42f5c5eb11ee 0x1562359c4990a16 0x18aa447c531111e 0x19dc1f049e18c92))) (q (q (w 0x26161e489848cef 0x278e16b89e104f9 0x279616782d100c1 0x16724f3c0c104dd) (w 0x100c1f6459d830a 0x27ae09f816093d3 0x27b618b830f107d 0x16be1af85af06c5)) (q (w 0x40c07f813b02c1 0x27c62a683e093df 0x269e0138025134d 0x10544f9c2a50add) (w 0x99c2a688a293eb 0x228e0c1831510ce 0x7840f182270495 0x27de02c80250052))))) (q (q (q (q (w 0x17a60c185e904cd 0xc5432085ff0695 0xea44aa49f9807a 0xd2c25b84f5046a) (w 0x196c35184a90396 0x18ac31788f711ae 0x72e24b819f0e76 0x61a321c65d0c85)) (q (w 0x3e24aac3d30bea 0x60c2cf49fb8296 0x27fe198871893fb 0x1b0a500c55b0d71) (w 0x25c42c54a038ce6 0x117c2c442eb85d6 0x143c48d49718a1e 0xba6174896e9237))) (q (q (w 0x19ca4b7c40310c5 0x12644164a058872 0xc06180836a940f 0x1c361841907e5) (w 0x218a1b5c00b0012 0x282e3618a09880e 0x24361841b07e5 0x18ea1f9c0070016)) (q (w 0xddc1a145ad8b5a 0x33413e43438626 0x4dc2c640cd85da 0x8a176c2ed04fa) (w 0x192c2de8041015e 0x10628a85cc8047 0xdde07585a304fd 0x19aa2d1c0af0bd1)))) (q (q (q (w 0xf2431e45e9857e 0x1374384831507c2 0x165c2b7856b054e 0x38c0058009000e) (w 0x2bc12f8625115a 0x189620688630e1a 0x2c00480070bd1 0x18ec31282648c77)) (q (w 0x1c340578701049a 0x19aa312c40d10c6 0x2c004800705ae 0x26ac335463b8e02) (w 0x1c54504870d0c97 0x2c004863b0c4a 0x193431e4625800e 0x2bc361864d8ce6))) (q (q (w 0x76c33681c301de 0x9ec17d8195046a 0x20ec47881c10c76 0x156c36686d70db2) (w 0x934012802902ae 0x1c0412f80e30556 0x2400386250d72 0x25bc38a42ab8016)) (q (w 0xf2434a42ab8556 0xaac38680af0c7a 0x2400386250d72 0xb1c50142ab8016) (w 0x9340058009000e 0x163446f8684858f 0x10e42f482c68ce7 0x1c31286b90556)))))) (q (q (q (q (q (w 0xaae380800b0012 0xbda163c4d30ae1 0x1dfa312c55b11ce 0x221c0d346858596) (w 0xbb425985d102d6 0x20ec2c588df04f6 0x1b9c36786cd0c92 0x12644f1416b8dde)) (q (w 0x1c7431e80c90792 0x103c12683fb0e0a 0xfcc003800b0012 0x12ce38082ab0dea) (w 0x12940f984ed086d 0x128c32486590566 0x22e447e86350c8e 0x6c382871d057e))) (q (q (w 0x103c12686ef0dce 0xf2422d870105be 0x18f415586f507e6 0x1c00580090966) (w 0x154c0cf87588557 0x129620488628947 0x1c542c6845d0c79 0x2c38082df0556)) (q (w 0xfba155c0070012 0x218c36144b38812 0x5fe164817e89db 0x196611f83b10a6d) (w 0x1c8234ac2bd04e5 0x67c11f871910da 0xa8415e866d05ea 0x1c014827104e6)))) (q (q (q (w 0x1c04013800b0012 0x5aa3acc2ab0dfa 0x24003863d0792 0x6f4431870d0016) (w 0x86407d8561055a 0xaf417b82f50296 0x94014827104e6 0x32415586fd004e)) (q (w 0x5ae2aa870104fa 0xa8c15e89750cf9 0x1d6413882730e2a 0x1c014816b0e4a) (w 0x1bf4013800b0012 0x5ae380827b0556 0x10da10cc5951209 0xf7424d842b085a))) (q (q (w 0xc540e681f30c92 0x6411f82b50566 0x1b9c00d82190e0a 0x190430286310dde) (w 0xaf431f86470c6a 0xa8c33e803d04e6 0xa413882a10cda 0x1c15586fd004e)) (q (w 0x18f41e4800b0012 0x21ac43187090e1a 0x19b40cb819f0e32 0x1c01482710542) (w 0x1bf4013800b0012 0x1c0413d81950556 0x19044748a0102d6 0x2c004800702d6))))) (q (q (q (q (w 0xdfc2ba83dc82d7 0xc5c44584a902f6 0x12dc1ca882f108e 0x1bbc373801b0976) (w 0x241433d849709da 0x1c8438a87590b36 0x8ec0a6815702a2 0xbdc17a8237047e)) (q (w 0xa8c15e866d0cfa 0x1c9413882730542 0x1a8c32086d90ab2 0x18b42bd88f7113e) (w 0xa40b5862b0c5e 0x9c0058009000e 0x5ae31d82ab0dfa 0x1c040b582550cd5))) (q (q (w 0x5ae00380090016 0x32c056819b11b9 0xbb415a88df0b1a 0x18d407680ef0e76) (w 0x190431f85e70c5a 0x1c240ab803d02f2 0x1034208870d0e2a 0x5ac37786e71412)) (q (w 0x19f4150866d057a 0x95416f82710546 0x2400587050e02 0x9c0148273000e) (w 0x9ca0f9c2ab0dfa 0xaac37e80270052 0x3240ca8280872b 0x1bd414f80f903b6)))) (q (q (q (w 0x8fc0a581570df2 0xaf417a82f7046a 0x1b6441d81c1072a 0x94014855f0d9a) (w 0x1c0415586fd004e 0x1c0f986b90c76 0x24b21cac00b0012 0xd2a216c31513e2)) (q (w 0x1c2418a842d0a5e 0x39c201840b0e1a 0x1be414f867d01ca 0x9f417a82f7047e) (w 0x227c32d883b0382 0x1b5436686d911ee 0x158415e82550d9e 0xa413882730e0a))) (q (q (w 0x5ac15586fd004e 0x7cc35c863b0e02 0x1c540058009000e 0xa434a40e5872a) (w 0xaac1cac6fd004e 0x9ec0b185a4886f 0xf341e583d90b8e 0xf8c1ee81130aa2)) (q (w 0x1bbc373801b062a 0x20ec367889f11ee 0x70421b82f70d9a 0x18ec380855b0db2) (w 0x2400381f30d72 0x129415641138016 0x211c30c8241037a 0x3940f986ef0036))))))) (q (q (q (q (q (q (w 0xa415586fd04e2 0x106c37a43cb804e 0x5ac0aa81510e2a 0xf3410b83ca879b) (w 0x18ec39d866a8797 0x1ae42ad86cd1076 0x2c004800703e6 0xf2c36143cd8e02)) (q (w 0x70417b82f50226 0xf3431d855b0db2 0x1c0f986b9086e 0x9f2089c00b0012) (w 0xa7c12a867d01ce 0x70c37c82710e0a 0x44c18983790696 0x1bf40138029079a))) (q (q (w 0x20ec36a865b0556 0xbd40fd82f70d9a 0x156c36c81c1086e 0x2400381f30d72) (w 0x39e31d87010016 0x11d413ec38d076d 0x70c18a834b068e 0x85c1e582410e1a)) (q (w 0x186436a865b01ca 0xbdc08a88470cce 0x70421b82f503f6 0x7cc35c855b0db2) (w 0x18ec0058009000e 0x1bbc073837f0036 0xd1c1c685cc8387 0x61c0e282370696)))) (q (q (q (w 0x95c2d2830b095a 0x9ec094854f04b2 0x24c42fc81c30502 0x39c08a837f0b8e) (w 0x1bbc373801b03f6 0x196c36788f70556 0xbd4366883b0daa 0x1b640e0843705ee)) (q (w 0x1ae431d87010ab6 0x2c004800703e6 0x1c340df88c881cf 0x211c30c83cb0482) (w 0x1bbc00d8113022a 0xbdc36788f701ca 0xbd407383cd042e 0x156c36c81c1086e))) (q (q (w 0x2400381f30d72 0x77a089c63b0016 0x219437c8719099e 0x9401481f70476) (w 0x1b3c47b80e50e42 0x1b640e082f5046a 0xf340ca863b0ab6 0x7cc35c843701ce)) (q (w 0x4560058009000e 0x69c12088870c35 0x12a40b181bf092e 0x4540898313095e) (w 0x39407383cd042e 0x10dc17a86cf11ee 0x1ae42ad86d90382 0x2c004800703e6))))) (q (q (q (q (w 0x55c38a40e58c76 0x1c209840b0cfa 0x1a3c0b5800b0012 0x70421b82f701ca) (w 0x1ae431d855b0db2 0x2c004800703e6 0x39e11781ba81cb 0x1632089c2290495)) (q (w 0x1bf208ac12b025a 0x44c0ed412984e2 0xbe2095c1b312be 0x9416a828713f6) (w 0x275a0b5c0e5004e 0x394012802909a6 0x6ee4c880e4834f 0x6fe0728415134d))) (q (q (w 0x3fc09d83f302c1 0x15c01380250206 0x19f202bc40907aa 0x2402b87150c9a) (w 0x2435c80070016 0x28244b7800b000e 0x1904086866a80af 0x1c06480e90bce)) (q (w 0x55c057800b0012 0x2c004864a8387 0x70c14582d5000e 0x15c38681bf0cfa) (w 0x2c36f868301ca 0x25aa0dfc009000e 0x6fe0df87150b2e 0x16401280290255)))) (q (q (q (w 0x21d40ed412b81ca 0x16401280290226 0x4ac33d86d50d46 0x2c00380090a4e) (w 0x16443a828880b3 0x1a8c072812b0cf6 0x6fc35c85610daa 0x149c0058009000e)) (q (w 0x19b44ad86ac80b3 0x158436788f700b2 0x2400381bf0d72 0x5fc42140598016) (w 0x126c1bf83e10d0a 0x174c2a6854f093a 0x6c18a886711a6 0x44e0c186ef0dce))) (q (q (w 0x99c0bf80af0b81 0x60c37786e70036 0x17040fd81cc8257 0x1b9c00d80af0046) (w 0xc3c18b81830dde 0xb2416585c68047 0x21042d2802304d2 0xc3c095825304a2)) (q (w 0x19ec49c888b062e 0x60c089868f099a 0x2c004801b000e 0x24c2011c6ef0dce) (w 0x15441e9837f0d0a 0x1b9c00d83e107c6 0x4ae47e889f0dde 0xfc0bfc327068d)))))) (q (q (q (q (q (w 0x211c49885bf1082 0x70e37786e70036 0xd2c42085bd007d 0x70c1bc837f061a) (w 0x4ac05480af0162 0x12a443381ff02fa 0x1c2433d8315092e 0x8c37c84db099e)) (q (w 0x1b9c00d80590e42 0x227c47b80570e1a 0x196c46b86cf11fa 0x6fc35c85610daa) (w 0x8e0058009000e 0x4a201fc0d500f9 0x8e01380290046 0x6ea02cc3251229))) (q (q (w 0x2bc13086f502d6 0x219c0be81850256 0x19ec11a8497125a 0x1be40f081b303c6) (w 0x227c47e81c10226 0x158436786d911ee 0x3940128029062a 0x6fc35c80570e1a)) (q (w 0x8c0058009000e 0xee4197835c80fb 0x2a6011802b004a 0x7040f1823505e9) (w 0x156c2ed86d90df2 0x1ae4012802905aa 0x1a0c15f8023037e 0x24003800b0dbe)))) (q (q (q (w 0xfc37a41138e0a 0x99437c80af0362 0xa2436788fd0d8e 0x2a408985610516) (w 0x1c34072807d0d1e 0x93c0df86b900ae 0x2c36f8683057e 0xfe3828009000e)) (q (w 0x141c28684c10e31 0x941ae83a9130e 0x245c4ff40578056 0x1adc3518057064a) (w 0x27dc33685610daa 0x1ae4011803f0032 0x2c0048007037e 0x1c2403e81288047))) (q (q (w 0x8e01380290046 0x6c12982511081 0x144c2c5403f8dce 0x228c2a7886680af) (w 0xb6c02b407d8306 0xc3c01f89308153 0x1bbc00d837d0227 0x16cc28986ac8253)) (q (w 0x1c140058009000e 0x5fe01e817e82d7 0x71a0ddc2bf0729 0x9a20dfc23b0302) (w 0x3ba0c2c2c9030a 0x16f4498804302a2 0xc5c18a830f007e 0x1bbc00d855107c2))))) (q (q (q (q (w 0x4ac4b6403f815e 0x4ae44f88f707c2 0xd7c0ab840b0e29 0x1354021833101de) (w 0xc54423868f0b7e 0x1a140be812b062e 0x227c47e803f04ce 0x2c004801b000e)) (q (w 0x2bc377802b004a 0xa6c500403f8df2 0x2400380e50046 0x23c401f40438016) (w 0x1be402186cf0dae 0x44a01fc16b0e32 0xb2c1f08113862e 0x23f413382690aa2))) (q (q (w 0x4ae377801b113e 0x94198841106bd 0x1baa0e1c4d10056 0x8fc29b81c70a0e) (w 0x76e0c1816b0e32 0x1c18a81c30d1d 0x5ac38c800b0012 0x97c07181bd055e)) (q (w 0x1c220f0c03f0046 0x188c0e1884f1146 0x70e0c1855104ce 0x1f618a88a900f9) (w 0xabc0e181e107c1 0x8c12f80e3037a 0x5ac38c80af007e 0xb2c08984ac83c3)))) (q (q (q (w 0x189c13382690a9e 0x78433a8679109e 0x1bbc00d803f0306 0x76c00c403f815e) (w 0x13441b183a9077e 0x1f438a868f0846 0xabc11d81c30972 0x18fc36780430cda)) (q (w 0x188c47e86b711ae 0x1c01f82c9030a 0xac012800b0012 0x38c0b587190046) (w 0x244201fc0af04be 0x11341f84043899e 0xbf40ab81138e2a 0x6cc26781df046a))) (q (q (w 0x9c0128029055e 0x5ac38c80230056 0x1b0c071825f01ca 0x1c0058009007e) (w 0xfc3618a090c82 0x70e003800b0012 0xdac336898d0e29 0x2c0048007034e)) (q (w 0xd04502847c834f 0x32426a80ed0e12 0xb5411a829103be 0xa40ab897505fa) (w 0x2401f86c3004a 0x1a2432080070016 0x3940b587190366 0x23dc47885630226)))))))) (q (q (q (q (q (q (q (w 0xabc2b086cf0dae 0x70c00c81a70d72 0x1c64011802b004e 0x1b0c071825f02d6) (w 0x1c0058009007e 0x242f4871d0c82 0x282a00cc0070016 0x2804003800b0012)) (q (w 0x2401f801911d2 0x1ab200cc0070016 0x158436a87050b96 0xa4c33682970d72) (w 0x39401180190dfa 0x960058009000e 0xf43a1827d068d 0x1b640e080d08053))) (q (q (w 0x1c14b86b90ac2 0x1c140dd800b0012 0x8c07280190dfa 0xfe22689e88057) (w 0x2400380270d86 0xac0ab87150016 0x1ac428e88470bc6 0x86c2eb823f105e)) (q (w 0xb6c46f858b05ea 0x5ac37786e70036 0x1b640e086cf11ee 0x1ae4149866d0ac2) (w 0x2c0048007052e 0x53438281bb004a 0x6437e802b02a2 0x192200cc02301ca)))) (q (q (q (w 0x4ac1ec80b10252 0x1b0a00dc8f7095a 0x27f427e801b094a 0x1584367871d0932) (w 0x1ae4341866d0306 0x1bd414e82950532 0x2400380230032 0x1f2003c0e50016)) (q (w 0x108c4a74009815e 0x5f412882668017 0x6040bd883e8033 0x9cc150818e8037) (w 0x1c030402384de 0x9e00388f4804b 0x243a015c0070781 0x1c22b4061800e))) (q (q (w 0xee003803a80fb 0x1d201cc0070071 0x1c01b4075800e 0x1c60038070806f) (w 0x1d1a039c00700e5 0x1c4e940b1800e 0x39600389c681a3 0xcaa003c00713c9)) (q (w 0x4940624113847a 0x156442b85628253 0x45410d882e8257 0x18920a6c58b11be) (w 0x514070416b88e2 0x122a0d3c57f1106 0x20e20ddc3bf082e 0x236423b8131044a))))) (q (q (q (q (w 0xc5c18a84330b1a 0x259c45a86470d1a 0x11742ab86cf0dae 0x70e1e783d08263) (w 0x1120edc40707d5 0x22720f0c2a10546 0x5406341e389a6 0x49e093832103e7)) (q (w 0x39e14680e70515 0x7fe3e8898b0fd9 0x15b210bc4f709dd 0x1b1a125c4d90536) (w 0xfb2128c1831232 0x103433142598182 0x155c42b84ac8503 0xaae0fd82f4850f))) (q (q (w 0xb26138809f0055 0x218442385011259 0x2b40528441105e 0x16241f088b50a1e) (w 0x1c9c03f86ed0792 0x155c367889f11ee 0x12740c342f9862a 0x1b3c47b81168617)) (q (w 0x12442cc87890aae 0x14c047808b091a 0x16142cc8958822f 0x45e029811708b6) (w 0x151c3c482e305f1 0x1dd43b882250a0e 0x102c2c685890eba 0x1bc3bc840f0806)))) (q (q (q (w 0x116c046806d00d6 0x14c047808b0922 0x10343c6406b8cc6 0x12ba035c66300d6) (w 0x157436788f70122 0x102c3ba8771062a 0x1ac27a86630806 0x1d92035c2810f1a)) (q (w 0x28c057817704e6 0x13d42c0842d095e 0x24f2036c3150eba 0xbd40968151047a) (w 0xb6c17388df05ee 0x1b408b82bd0eda 0x11bc393807f0dda 0x102c3b884030eea))) (q (q (w 0x704367889f11ee 0x103c3ae855d0db2 0x23c4ac845b091a 0x165c3c6808b00a6) (w 0x14e03585990f12 0x1ae1c783970a61 0x162a036c03d0689 0x44a037c2e10a36)) (q (w 0x934132407f8472 0x23622e86e28117 0x24c2029c0530ad1 0xb8c2c6408f8a02) (w 0x902089c4610123 0xde423e411783f2 0x80417e41f986fe 0xc5c45a423983f6)))))) (q (q (q (q (q (w 0xa0621084e68483 0x7343a184a70269 0x1a2c30285ff0d6e 0x8fc1d8847b0d12) (w 0xf7209ac03d02ae 0x5406241cd92da 0x9fe300827e85f3 0x58e24e81630955)) (q (w 0xc3600981710055 0x7320d6c1ad0511 0xb320e6c89f11ee 0x7141a542cd8b5a) (w 0x1da404f885e8643 0x30414f82708683 0xb2400980e6868b 0xa54146435d8056))) (q (q (w 0x3c058436381b2 0xdae02988788163 0xde63dd81b31045 0x46a1c7c1450521) (w 0x126410b411b893e 0xac638b82b0842f 0x3c21cac0311335 0x8400d40f184be)) (q (w 0xf0627e859c8037 0x2c21e5c4f70d65 0x37c1fd40b180a6 0xf4611880b0879b) (w 0xa221ecc14310b5 0x125c25443e38362 0x14c00680d087e7 0x10b60c187aa81a3)))) (q (q (q (w 0x10ce3df82550f79 0x10c411283930d5d 0xe4e31c858d0b12 0xfe221bc1b90985) (w 0x136c2a54457881a 0x129628987ca88eb 0x57a253c32f07f1 0x143409844ab823e)) (q (w 0x4c64b3843b0792 0x164225dc4d510f9 0x113c01244e785be 0xc8a276c0530896) (w 0x14be1f683f1082e 0x9ec0e382f104c5 0x1a7441d860b0c4e 0x125c0c184ad0d26))) (q (q (w 0x1b4444541c7833e 0x14c604f80e085e3 0xf64261456387f6 0xf66029828d098e) (w 0x15a63ec819f102d 0x279a2c0c2991321 0x14c01245918242 0x1676029885a804b)) (q (w 0x112023c053008d 0x14c013404580a6 0x1860298060804f 0x4203ec05300f9) (w 0x14c006401180a6 0x3e029800e801b 0x1a072c05301c9 0x14c0f0400780a6))))) (q (q (q (q (w 0x95c0cb833c80a7 0x80610082aa83c3 0xaae2c588df0d5d 0xaa613682a904e5) (w 0x23522d6c3650655 0x10d22dec6c7092e 0x277c2454435847e 0x145c02045bf892a)) (q (w 0x106c27683ec8083 0x131626a84c48b83 0xf42b088f301d5 0x31c02d818e8bb7) (w 0xa4c1f1402b8056 0xd1c13e834a818f 0xf8e090815e84fb 0x171a2f4c29312bd))) (q (q (w 0x83412445f98bf2 0x6a106c5490a82 0x5444c7401b814a 0x8a611485468a93) (w 0x15fc202839b0111 0x180619a84c88113 0xa4230cc3350075 0x1b74062461b87ee)) (q (w 0x1014253462587de 0x18e605189e8894f 0x17ae4ad84f70bd5 0x25da262c3310989) (w 0x304259463b820a 0x18f60c682748967 0xfb41c3807d000e 0x192e20484b30182)))) (q (q (q (w 0x16ea204c40904b1 0xe1c24a464d84ba 0x4ac3e546638702 0x1a72335c7cf0f9a) (w 0x1264143466d8382 0x20844a98824850f 0x71e12681c68cf7 0xbba00fc01f104d)) (q (w 0x1eca33ec07b00f2 0x5c19145698ad2 0x1a1601e87068d07 0x1fb43f8812b0fdd) (w 0x1a3e24c87ec8d17 0xccc01d46958132 0xfec1fc80d101ba 0x129625287c88667))) (q (q (w 0x1efa199c4030665 0x144c2c9442d885a 0x193e127864e8d5b 0xa32000c0010de5) (w 0x7fc3d546af8592 0x13243b041ff8fd6 0x1ae644886e88d67 0x9c2114c2330451)) (q (w 0xa4c13846c3852a 0x201c02b88048da3 0x1b9e0a180d08dbf 0x1bae41085131049) (w 0x1bac286850b103d 0x1bb616d87ec8dd7 0x122a377c2db0fd5 0x1f521aac35906aa))))))) (q (q (q (q (q (q (w 0x1df4219435985ca 0x1bce16f87d08867 0x5d22f8c5f10cf5 0x634136467b83de) (w 0x1be60c481748deb 0x1922156c2ad0da5 0x9543f046fd84aa 0x22fc08c88b48e03)) (q (w 0x61e2fc81868233 0x17e640c8845102d 0x1fba382c29304d9 0x3c43e547078b4e) (w 0x3c43e647098fda 0x12ac24740f18fde 0x1c4438387ec8e1b 0x1c561d080488e23))) (q (q (w 0x163437685130ddd 0x1c7620d82588e33 0xa42390c2db0fc5 0x1fa2392c28901e6) (w 0x2382054c8170152 0x22643634727833e 0x1f223a3c4970306 0x1ef23acc7b50d8e)) (q (w 0x1c423aec7a71166 0x143437f476588b6 0x1dc628587ec8edb 0x1eac3df850b0bd5) (w 0x1dd604c870901e2 0x1eac3f581c70fa1 0x201c4a287d4838f 0xb7c3ed4779900a)))) (q (q (q (w 0x1dfe16f87de8efb 0x151a3c4c2df0fb9 0xe942a3478d8492 0xb7c3f048398736) (w 0x1f0c0c187ae907f 0x1c6638c85889087 0x1eda422c29304dd 0x1f2a2e9c6e90ba6)) (q (w 0x148a2e9c5d30dd2 0x2314264485b874a 0x1fa2432c1b910c7 0x67c3ea48758ca2) (w 0x262c3ec48798f5e 0xcf243ec7b31032 0x67c4c5824d10a6 0x2246375858a90a7))) (q (q (w 0x16243bf850d0ef9 0x54419548998b1a 0xd241ba83b69147 0x38c06743b7868e) (w 0x175c33483b6819f 0x4bc04d81a2876f 0x24e12a864f0126 0x1fb2097c5b30fc9)) (q (w 0x122a0d1c7eb0a26 0x11ea454c3bf0816 0xdfc25448b9822a 0x67428d8960918b) (w 0x11f41ba83f2833b 0x1b3c47b815703f2 0xbea1bac6d70d1a 0x11da28dc083010a))))) (q (q (q (q (w 0x1df42c543b5876a 0x235632887be88ef 0x23763f4824f0f8d 0x128a479c2bf05e9) (w 0x93c2dd44a384aa 0x12b444b894c91eb 0xf4c3268840921f 0x193620f825887a7)) (q (w 0x244608f812104dd 0x1f4248bc6f50049 0x167a48cc5b30dfe 0x16cc3f84939892e) (w 0x25362a883de928b 0x1eda069c0d3006d 0x1c9c3f0494f8d8e 0xafc0f649599046))) (q (q (w 0x25b60c6870492d7 0x1e82462c37b1189 0x1ee24b7c81902ae 0xad24bac7df0e4e) (w 0x144c40349778c6e 0xd661ac87e4930f 0x72a4c5c01501c1 0x24720e5c03d05ca)) (q (w 0x9bc13680a302ee 0xc540e5491d862a 0x25e62138978931b 0x240a2d0c1770b41) (w 0xc543fe498f8846 0x24a4cdc4a91012 0x165c4c7409385ae 0x5660ac83dc931f)))) (q (q (q (w 0x39a4d3c2db1355 0x13dc3e540e781ba 0x1efc2f587ec938f 0x13cc4ba45eb8f56) (w 0x1ee43f788210f9a 0x125c18a815892eb 0x86c1d6832a93a7 0xba42d982c10586)) (q (w 0x5e417d88d908fa 0x55c16d86410d12 0x275e152857085d3 0x10342b549df882a) (w 0x2796152856c93c7 0x1e4a2b9c2a50ae5 0x1f543de87d91136 0x1fec34f87b69137))) (q (q (w 0x1f044d587968d3f 0x11e24f8c7210fee 0x21417e49f7829e 0xfa409342fd8106) (w 0xc061b88300824f 0x2552044c32f0111 0x2140a640218042 0xdc628a85dc829b)) (q (w 0x192a223c397088d 0x4c07345dd853e 0x165426c89e481cf 0x2494363878e8c97) (w 0x1faa4aac2bf049e 0x13744eb49e58ca2 0x54c23c44298852 0xec403f853682a7)))))) (q (q (q (q (w 0x275e24b891c8a6f 0xe601b80390519 0xdda4fdc36b0519 0x13dc3ef4377815e) (w 0x271c3e649fd8fba 0x259614d8964938f 0x19663f186590f55 0x24924f8c9f10fc5)) (q (w 0x200c3ce87c7057e 0xa8c37249ff8fd2 0xd7c1c083c48dcb 0x2bc077435f86c2) (w 0x1504115824886c3 0x1c9c3d94a018a96 0x2642501c7e90fb2 0x27ee06c829d13f6))) (q (q (w 0x10020c9c1930e5d 0xcaa01bc03b006e 0xcae38d874f0f06 0x15aa502c9871009) (w 0x152a504c9f309c2 0x127c2784a0b8416 0x131c1e884c0941b 0x283e2858806898f)) (q (w 0xde008800f006d 0x130a508c2330a45 0x1676263836b0b3a 0x1fea1a6c34d0919) (w 0x2022509c7fd0a16 0x243fe4a0f941e 0x130a50ac7a30f72 0x1302115c22b044e)))) (q (q (w 0x21ea260c3a1074a 0x24440b044bf897e 0x244615186c88987 0x15aa015c02b0da5) (w 0xf644af4a178b2e 0x15aa50cc1b30536 0x1faa50dc41d09ba 0x10844f947598eb2)) (w 0x174e42b85d293e7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18791727109),(2,12064467880474358890500),(3,13691756725),(4,3136315827835799674905),(5,1153058409308496073),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,169328347734036),(13,14124589081765086717061592231679492102),(14,970574310239565118282926260230),(15,136354877866095),(16,210474893807931214330339803142),(17,9187325324954648723604),(18,13691617436),(19,16175177884),(20,6815701749346197538292087801585689),(21,64079857656638373778096274),(26,13423149193),(27,999912378652147858),(28,873799495061880978),(29,109414427410578),(31,15101239444),(32,14352066847730554765318),(33,1085498367583641769),(34,11275534473),(35,13423018121),(36,1035941177416278210),(40,15089778950057228369924),(41,136901614280841),(42,12987016787981905764377),(43,7181492286),(44,109409527980070),(48,15101305004),(52,14942214005766452543494),(53,1657386792527847503),(54,10920981438528873594905),(55,843823),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,14832804012),(63,2292105426830165765949484571869188),(68,8523355142587386716296),(69,1387141674270367764),(70,6510305335),(71,117269973957713831009583108),(72,770079),(73,427446162526816703371777089616536173412356),(76,123157383282747),(83,959370086870974617),(84,126458870456416),(85,120960574496916),(88,113261375971486),(89,10182836931263069331474),(90,10182981046451346538517),(91,117107921231941),(98,810733705035423890),(99,855784546662473897),(102,1396146124410314777),(103,1252084811061977106),(104,113261375897751),(105,106663500783767),(112,819742003801809042),(114,1013432523383169186),(115,1035929081647267987),(120,131953476305008),(128,1121496923267866760),(134,1441205211032363033),(137,794655),(138,270367),(139,11216124833512066236456),(140,544982289659494429),(141,196819762864198),(147,995405482033348757),(148,851279295821291666),(149,66528037658692),(151,14227980372),(152,36573806509520914040881158),(154,4169401061504159391769),(166,1765445142078300166),(169,12986944728738600034329),(172,3615976216347537866802),(175,88521290514584),(176,123156108132508),(177,195720317820963),(178,13577312605488510935113),(181,4464548967234610380860),(182,10330559516384411435016),(183,120960574890180),(188,1441205211099521049),(191,99135717566478937183559705),(194,169328347815956),(195,1541591888941272553707278082113540),(199,94569275629730),(200,98967590576290),(201,8818354411384903893155),(206,196819493969961),(209,15435948090),(210,10846928735012546469922),(211,8523355139287576412306),(212,812187196989004174504354979865),(213,10847144912193109418018),(214,855785096552456355),(221,77380144799411771899814089),(223,162730741145638),(224,3547457),(225,14647124667723489001476),(227,8486322021402115784757),(229,5192893576766296567811674495852569),(230,1878060424416108612),(237,136903963353284),(240,170427993628707),(241,1121523315305259177),(246,544968543817842708),(249,954870333856481429),(252,1585326998728319008),(254,175926021562405),(255,1612415122651021370),(256,175929175818285),(257,130870204740245898366631972),(262,77380144857964063808143528),(267,1630365194897940554),(268,136905372786904),(272,1121499673590669476),(273,1333126515751460872),(276,9445818463005819003055),(277,127558852419759),(284,175929175679008),(288,544986138151632973),(292,97318457409704),(293,1153058409979240617),(296,486442639785631785),(300,990910679572979865),(316,11806163931544514986007),(318,831994842449487004186045874184),(319,16624574878776999966588936),(320,9187564043225441697945),(323,66527634685988),(340,74961259975859206752632996),(341,277330609097560008754959876102),(342,74960116246193741512245396),(344,569483248557709473859642834972),(348,1612349146650714147),(354,1531277205727518793),(355,1121523315305283753),(356,7822248249101095469207),(358,188185324230183448801647394820),(364,6510305339),(366,1441205210763886623),(371,7583785007),(372,8518852221709310283328531567001604),(373,170427993702447),(374,170427993702431),(376,3800335546501367627784),(377,777459896384585245913946480666),(380,878300893853974677),(382,21475328017),(384,1486237360290619461),(385,140754200363221),(386,129660910084843282132140099),(389,10773344423999743262757),(390,7822248249101296885912),(396,1468229558850871362),(400,99134869016251545336225829),(401,112163609419970),(405,32039412254162035220398108),(406,3984978655114875707442),(409,68010268667058955740266654),(412,1035941177416278213),(414,170427993702438),(416,1121518367771631763),(417,1477231810236194886),(418,959366237774971033),(422,557140121178950016089791701152),(426,77379849651506592546889925),(428,116560447045695),(430,569516497928940579173858312344),(431,594281344819634416248291901576),(432,10330559516384881221640),(433,100617462005913),(437,113262516822174),(440,59152897424827229599024308766847844356),(441,1396149973036736534),(442,13909308955671109672985),(443,210466431364114420570983153672),(444,9150409311109021220904),(450,1067476271016558792),(455,1004407182790541471),(456,663631),(457,562165081495519316631958159016609311752198),(458,2089281327771039405301756061679620),(462,9445818463007429746864),(467,8781690632659420176586),(469,25234964487),(473,14315105791298295660616),(474,7140240110045289805723028951760968),(475,446469076539516715548335977590522587971590),(480,195720250826797),(481,1080978823360118984),(482,1080987069898670284),(483,1080987069898653896),(485,62129588174889),(486,122060287697055),(488,131405465313438),(489,8377598313280522735265044985069572),(491,1531273906789957709),(492,8560329686730864517286),(493,128106796474565),(497,103914654646424),(505,195720318345284),(506,1085497267669663932),(516,120960574726297),(532,136902687924377),(534,98967321264165),(537,12215287859),(538,11806425167262480932889),(539,1071984270166646959),(546,118780540864369113610452996),(547,28685404098480700806685067872293032376065285292038),(555,136904298971334),(556,1477227412391010374),(570,77380144848943669944123561),(571,126456051908710),(579,14898749463),(592,11584834534455803854867),(593,31133455786244406585516073),(594,126455917699124),(595,122060086567113),(597,88521290481813),(601,117111143178393),(604,1441205211099430937),(605,127007083274406),(607,12138466560591400763465),(608,127558852796623),(609,1008907483748769950),(610,1071983718397452454),(611,1044962120969011358),(627,7382745143),(629,131407076384942),(630,123709890928812),(633,170978017976361),(644,100616455241791),(653,21475344401),(663,8302025742198999892116),(664,819742003801809045),(667,4103490942438335451143823484400086621796483076),(676,1261054626854281224),(681,237501088940082),(689,8191327246312715518101),(691,10330613570576129925140),(692,8486511180289757937703),(697,9445854489604351402137),(698,14499523693536048365572),(701,3547447),(703,127008492921033),(704,104465886945433),(711,7382745147),(712,7859141737248313286809),(718,1044962120968954014),(719,66527702040612),(720,101167216762901),(721,29319587400939201322360857),(722,14647012050793696116740),(723,7584178270),(724,14794586003383372529668),(725,136905372786872),(726,145655974592827369775372087065332959723524),(727,594281344819634415148780257416),(728,544986138151632969),(729,901179),(730,3615976216347537866788),(731,7584178235),(732,1044962120432017571),(733,227055728476210),(734,3800398606792762212393),(735,77379554481080115716653208),(736,1013427025690697876),(737,1071983718196240547),(738,1153058409375244457),(739,14610163604140780027908),(740,14794640053176776130566),(741,1914088669464338473),(742,14351918195407746891782),(743,544989436686442532),(744,14610172612439680614406),(745,1697956026840350788),(746,233103042428978),(747,15089787958356128956422),(749,4464440851152175808532),(750,117110136447129),(751,421968579602586680676597562990033339809798),(753,195720251088973),(755,3449113),(756,1040435979809628329),(757,810740299487625274),(758,3547417),(759,3219739),(760,16108011614),(761,231453774987314),(763,1585320401457348633),(764,13208904707843220570150),(765,13208332681418425950249),(766,3186983),(767,3449161),(768,130857387450534),(770,3449129),(771,2892117),(773,3547433),(774,3219755),(776,1333127614860410888),(777,235302065684530),(778,3547451),(780,127006948999314),(781,1004412131062767782),(783,1896077572711030825),(784,3449141),(786,7969952814327376576658),(787,3547445),(788,170427993604118),(790,3449143),(792,3449173),(793,3383611),(794,3416379),(796,123709823819797),(797,15121510078609214046209153087049875460),(798,6936804533563641110676),(801,2695489),(802,1657386792527724585),(803,3416411),(804,229254751731762),(805,136905372278937),(806,990909029500231833),(807,1414164371814653978),(808,770107),(809,3252551),(810,441397847418904617),(812,111228554858842235081596986),(813,3481929),(814,3514697),(816,3219787),(817,9445746394416463519904),(821,1117024661063368756),(822,2924865),(824,140754199945369),(825,29017540363932835590045702),(827,25692699239116721896177684),(829,788225053687054499),(830,1695935),(833,112163609419939),(834,13171335596735547645977),(837,136355548528698),(838,3514721),(839,811066),(842,123157383282787),(843,3984938122718229372978),(844,1153058408301502617),(847,495226794509727067508165746738),(849,3481959),(851,3383659),(852,3416427),(854,58830785069118),(855,64079857665652720126951576),(857,130855172620387),(859,3481969),(860,66527702114372),(863,29621708071789027054092296),(864,873798394140835894),(865,824258248618221716),(866,1603340298128564265),(867,169328750534697),(868,1121523314298650777),(869,1121523315104096440),(872,824258248953856148),(873,828761848514101396),(877,104465954168979),(878,118761551593629),(879,126458064961598),(880,6308716599),(881,770103),(882,136904768397465),(883,113262516879511),(884,195720318378052),(885,16108011631),(886,868415),(887,15435874367),(888,1491038),(889,12214329402),(890,846777897163530409),(892,779216205366214819),(894,1878054926186668087),(895,901175),(896,1116992771199557683),(898,846777347407683748),(899,131948576751674),(900,131953476305002),(902,633893310382813303042351497365),(904,16107618398),(906,1035950523265114306),(908,1884254),(910,1013430876733087897),(912,13422362687),(914,855784545655660693),(915,1396172513293557801),(917,196819762864166),(919,131403384914083),(921,10920801280799883427865),(923,8560293671679284551816),(925,1396149973305188390),(927,136354475212895),(929,12101424440460393652249),(931,463908148974362665),(934,15033196640),(936,1333157302144147464),(938,1878054926186668085),(940,1387235141148278886),(942,886420080894709274208111444020),(944,1884259),(946,16107954358),(948,136903963353236),(950,7584145463),(952,7584211002),(954,131956429193384),(956,126458065764436),(958,126456051843135),(959,131953610063935),(960,103915929870492),(962,3615976216347537907748),(964,12214681663),(966,633898146676459625114821296296),(1045,118760544854169),(1046,66527030820914),(1047,14462598659850004201478),(1048,1582191371073917402547305542893572),(1049,1008922878186094661),(1050,127008694321353),(1051,7382458423),(1052,9445818463006825767088),(1053,3383607),(1054,3088695),(1055,136351656640575),(1056,14351864145614343290884),(1057,954862088324022309),(1058,846777347407683732),(1059,14499483139698522718212),(1060,7584145502),(1061,1878051627853299732),(1062,11437445230550093021225),(1063,3481957),(1064,1387155418434150429),(1065,481941788668895273),(1066,810733705035440277),(1068,1531274456948449353),(1069,131957436178606),(1070,1630365194897940522),(1071,136904097570966),(1072,1769969080590188548),(1073,127006881923166),(1074,1040440377856090206),(1075,1603335349118509092),(1076,3383655),(1077,136904701452454),(1078,1121528813870391512),(1079,136905372786913),(1080,1121496924677259414),(1081,116554340130821),(1082,15033172062),(1083,117111478861974),(1084,7822239234750920949799),(1085,12987016787982040137801),(1086,13208877663159403208800),(1087,2433145),(1088,23892639749),(1089,127007888842902),(1090,3375225),(1091,3252519),(1092,3088681),(1093,195719982514212),(1094,13208364209366475857993),(1095,544997684701659216),(1096,16108011582),(1097,544996034964373574),(1098,7584145470),(1099,2924853),(1100,131956831862878),(1101,4543784692807397481114136585093170),(1102,1121523865061073065),(1103,3416405),(1104,1153058409979224233),(1105,12961514535936590303655315639092953092),(1106,140754200355017),(1107,1607835650211070020),(1108,9445818456959444811977),(1109,1564766),(1110,3514709),(1111,824258248953872534),(1112,3407993),(1113,13208364209366475661353),(1114,544986138151632964),(1115,132506722296015),(1116,1585320401457250335),(1117,1013428677307342998),(1118,1957950),(1119,544982289659494420),(1120,77380144848956314797605033),(1121,6510305342),(1122,195719647174733),(1123,127007083389081),(1124,1603340846676647972),(1125,140754200363209),(1126,117111277166742),(1127,1040432681274646678),(1128,127008492773526),(1129,13135613054937746448420),(1130,12080365620),(1131,3481897),(1132,193520556802127),(1133,16643981411),(1134,123157382692915),(1135,647230),(1136,170428262178854),(1137,2629753),(1138,131956428628064),(1139,3088705),(1140,3449209),(1141,990910679573176521),(1142,3984960641266122113097),(1143,14966841518),(1144,3514649),(1145,1441185969578876976),(1146,1860040527677186101),(1147,3416421),(1148,77380144830941916288123055),(1149,136903761068104),(1150,3416373),(1151,2302073),(1152,2629941),(1153,1153058408301519029),(1154,1153058409979633880),(1155,11363577184513824161817),(1156,13758865588),(1157,1040432131384615062),(1158,130857454854345),(1159,3615868116210773565476),(1160,1121523314298626201),(1161,123709957791897),(1162,66527366266918),(1163,7527118359970660556956),(1164,1491054),(1165,62128917176382),(1166,56826302738912110654931017),(1167,14966841511),(1168,84633072415181350237290516),(1169,14899396679),(1170,11363577188362316300313),(1171,1153058407294886041),(1172,136904768561336),(1173,1616842849465811012),(1174,1603340847549161545),(1175,162730472669201),(1176,14315015698961427202052),(1177,1040435979809530006),(1178,1071983718397690025),(1179,169328750534692),(1180,66527702081572),(1181,1261061223655587848),(1182,31057980358372640541359629491766387821254132416516),(1183,1391659019605188628),(1184,140754199961753),(1185,136903493410975),(1186,16643981422),(1187,118761551200325),(1188,117111277412505),(1189,123152752238688),(1190,1531274456545517588),(1191,1387201051320868917),(1192,65289853400927223680278664),(1193,7181492318),(1194,11363951037711070486581),(1195,1040435979809480854),(1196,93700901641122298884218921),(1197,1603343596931948585),(1198,1414163272303042586),(1199,1040435979876753577),(1200,196819964190758),(1201,136902688047273),(1202,1121515067961434281),(1203,7382769755),(1204,132507124949193),(1205,544967994062028820),(1206,846777347407716521),(1207,123155503726625),(1208,7584096335),(1209,123709957939398),(1210,8855473083362519089264),(1211,15495544278082228994074),(1212,1153058408905498777),(1213,1153058408100192409),(1214,231454110531634),(1215,1477227411921223688),(1216,1477290084553793604),(1217,7382720591),(1218,12544222869319833788441),(1219,116555682472020),(1220,15121652085187000624538223610226065412),(1221,878301993499820183),(1222,5192893576766739312187441661943833),(1223,1121520015763759285),(1224,104465954168985),(1225,12433447803443052937220),(1226,12986944728738533318729),(1227,64474697443937685959584797351156514820),(1228,120960574849177),(1229,107603253337730456816025698),(1230,122060287697049),(1231,122060086370457),(1232,131953475838004),(1233,12080406580),(1234,90069069184355891866329122),(1235,436895897058975769),(1236,170428262178838),(1237,3579051190356799823897),(1238,136904701624521),(1239,999916222110449736),(1240,1333094629511577608),(1241,162731278016519),(1242,1071983718196240559),(1243,12101392913613734617113),(1244,7584178238),(1245,123709555384468),(1246,123709353959572),(1247,77379554481080115716661397),(1248,162731278016529),(1249,1603343596932210761),(1250,486442641329258546),(1251,131953475821620),(1252,32341901949979622751223849),(1253,75264229467177692486492308),(1254,180333329285137),(1255,633898146639552635517456285856),(1256,8486506695383976550550),(1257,3800443657084633423922),(1258,120960574922953),(1259,56826302738914859434000457),(1260,123709823819972),(1261,136904097571014),(1262,1121500773102297254),(1263,136904768299161),(1264,170980635459634),(1265,140754200363233),(1266,15435874398),(1267,959370087072440473),(1268,123709823819924),(1269,123160268906652),(1270,1724175665335251888982071854546948),(1271,67707815720607179921850504),(1272,8265042163913600966728),(1273,1153058408100077721),(1274,140754199847065),(1275,1585320401457348639),(1276,11843192545275223023641),(1277,1121509569195131033),(1278,131953610039350),(1279,93095553206533555581878322),(1280,77380144848956864553386152),(1281,11437990232083286253664),(1282,126458065182804),(1283,66527634800690),(1284,77380440014875343441166489),(1285,77380144848956864553525421),(1286,13355938164705535516714),(1287,131955623321684),(1288,131957436039359),(1289,131954818015304),(1290,594271671346753880898440675381),(1291,136904768757976),(1292,1121523866067722409),(1293,1153058408100339881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082954,get4 s2082954 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082954 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215e3f484b90f29 0x1f8c21684990b9d 0xb044234a1d8fda 0x211c16082f4943f) (w 0x1ffa510c51b00fe 0xc5445f4a23862a 0x8f427c8532917f 0x7dc27e859e847b)) (q (w 0xde006803683ef 0x171227cca03102d 0x288c405453389a6 0x85e28582168b8b) (w 0x40a0ddc5990375 0x30c15184210b22 0x257c0d983d88207 0xbdc11b88a287b3))) (q (q (w 0x16841f0459185ea 0x23dc44f88c90b43 0x134c50c48a3862a 0xd4e1a980349433) (w 0x20c20a9c43f02a5 0x23a194c3270652 0x754262408f89fe 0x36c2368737074a)) (q (w 0x36e0d388830afe 0x5442f871507f9 0x69e1f78625013e 0x75626c85950605) (w 0xfb400a84550645 0x276a27fc53101c2 0x13fc03c81450672 0x274442f4715880e)))) (q (q (q (w 0x28960d3871513a3 0x27cc26982a10536 0x101c50d83030ade 0x274620389d093e7) (w 0x75450dc45b0be1 0x3143b44a2789a6 0x276c1ed805d08aa 0x274438a80dd144e)) (q (w 0x6b2513c4dd09a6 0xce401d807b05de 0x1ec477403b860e 0xc7401c846d035a) (w 0xe400389168073 0xfe42cb87690186 0x274406e80df0076 0x27cc26e856509a6))) (q (q (w 0x160c37a4039880e 0x1c54513803900fa 0x27cc2b284dd13a2 0x15dc0ed403989a6) (w 0xe64f980390077 0xee02f83db0075 0x13dc4fe878906e5 0xb7c1b941ad938e)) (q (w 0x160e3e087d3063b 0x1f7a0b2c1ad02c9 0x6b63bf87cd06e6 0xc763e3831d0fb1) (w 0xec1fc845b1131 0x26044ed403b880e 0x1ad42ff889908b6 0x160c18e81650762))))) (q (q (q (q (w 0x12d423b41658dd6 0x226422d89db064a 0xc76375862f0d46 0x1d8418e81650359) (w 0x76c18489d10192 0xee2cb803b00fa 0x4044a181d7051d 0xe8436e89eb08da)) (q (w 0x3644cf894913a2 0x134c01c85dd0076 0x75420384dd0aca 0x289201cc9f30b2e) (w 0x1bac48c403b880e 0x15c414d81d502cb 0x13fa0d6c039080e 0xc761fe83f9028a))) (q (q (w 0x17406287650681 0x1da418e83070646 0x36c44e81d503b6 0x15c414d8597035a) (w 0xe44ef89f3080e 0x1f5a01cc9f30aee 0x278a062c7d908ba 0x8ac47c40db8b36)) (q (w 0x7561de8a00835b 0xf72115c2db0de5 0x20021a0c8031066 0x2343cd43a1811a) (w 0xc543e944778f26 0x1a2431883dd011a 0xf240ab845d08f2 0x15d40cd801c89bb)))) (q (q (q (w 0x1cec0f080cd0e86 0x18c431685ff07ba 0x1fd412a82e9062a 0x1f5c3bb87e70f62) (w 0x8ac26e87450e1e 0xba61d087d4803b 0x5621d0c477003a 0x20cc1e482550e9a)) (q (w 0x1f64401880d0fd2 0x132c372886f0742 0x9f21d0c2190822 0x13f432e80510cd2) (w 0x95424c832d0c26 0x11042218833007a 0x23ec3f488190792 0x8643ce880d0822))) (q (q (w 0x1c4c26585270dca 0x200c3ec87b30ef6 0x20dc3f3447790de 0x1f9226ec43b0fae) (w 0x141c26e87d5106e 0x6b61c281ad041a 0x1ec43fa89f902f1 0xba421d879b0fce)) (q (w 0xaf41678a010752 0x104445b81ad0b0a 0x11dc37282190b2a 0x6b621c886f0996) (w 0x30c1f886830045 0x161428280270a06 0xe041f840238b2a 0x9ac2be80071402)))))) (q (q (q (q (q (w 0x165420e8023059e 0x83626585ab0432 0x6a406582ff0009 0x3b40f083490e86) (w 0x55c2f3862d0bfe 0x8340d64005807a 0x19443e841a98872 0x6a415085aa835b)) (q (w 0x1b4c04f802a8353 0x6a414b85aa813f 0x836490879c8353 0x161210cc2c3143d) (w 0x4a6226803f0252 0x122c249812302bd 0x264409e84c28247 0x27ba080c2a30202))) (q (q (w 0x101c15181030182 0xec434289c285ff 0xa5c1d04349862a 0xff20d4c5ab0352) (w 0xe1626084c7028a 0xe861fb8145098d 0x11de01380c3007d 0x16f2249c3870ed1)) (q (w 0x116c01b44c3849e 0x163428486c0806f 0x3406880b10dc6 0x3601b8011001e) (w 0xeda007c20503bd 0xd4c1ff4011807a 0x4041b180d903ae 0x216201bc6e5082a)))) (q (q (q (w 0x2c621d887b0c0e 0x13442bf873706bd 0x1e5a068c4070662 0x25544214101862a) (w 0x75e12f82bf04c6 0x1e4a102c40d142d 0x1ef41a38671007a 0x1a8435287550cba)) (q (w 0x116c2c9411b8236 0x1f74289822b07f2 0x103408d87db064a 0x125c2cb83c9062a) (w 0x8a08dc7d30fb6 0x26ec2b7802384d6 0x46c3ea8419089a 0x1f743d480db09ae))) (q (q (w 0x1f442cb87d71142 0x1624112858c81b7 0x89620d89ba8237 0x26fc2df42638182) (w 0xce400a862484d7 0x30c01240158092 0xd7e14a899086a7 0x32072c0e50801)) (q (w 0x21b21dbc5210a3e 0x1cc00643ff884e 0x20a2038c07100ea 0x11743fb40738a16) (w 0x137622e86e080eb 0xfe2260c4c1098d 0x1cbc42d85230746 0x30c22783ec898f))))) (q (q (q (q (w 0xfec09d848c889f 0xe841fc44ff88d6 0xfe4234850987fa 0x1be2291c3350a43) (w 0x1fba007c189001e 0x1cea0c4c8490ca2 0xa422b2c25513c2 0x25e22b8c13d0276)) (q (w 0x247c01b45758b2e 0xde14e899106c6 0x9a412982cb13d9 0x660c282670032) (w 0x616267829307b1 0xcf2129c4d313bd 0x1ec2134c7d510f2 0x11341fa42cb909a))) (q (q (w 0x1fec39089b887b3 0x4043cc43f58ffa 0x160e33183da8203 0xcc44d683a50a11) (w 0x1f1a208c41109a2 0x25f43ac45098bee 0x1ab22cdc4330c42 0x23440845bd85ca)) (q (w 0x203a2fbc7dd1032 0x1bc422e80c50596 0x154c456857b0682 0x3163b0822b0c26) (w 0x1eac3c789a70f5d 0x243ca42cb8f4e 0x1f421a0c24f0fca 0x1c2312c4331136)))) (q (q (q (w 0xb6c3f340a18142 0x1eac12787a68c63 0x1a0e4f887f28cc7 0x1a1603c80770a49) (w 0x1f9a356c5951195 0x1b763f486c1811a 0x190430e810d13fd 0x17da372c5f30b76)) (q (w 0x10cc36e86e50932 0x1f1c26e87be8bef 0x1f0a26ec5f70f8a 0x200a2fbc7c50792) (w 0x26ac3f342e985d2 0x17dc17483c9101a 0xba6115862509ba 0x126426ec43b02b1))) (q (q (w 0x1e843ce81010792 0x10cc17487990f36 0x14243c841018496 0x16d444f81830d0e) (w 0x117421d831507ba 0x1f1a125c2cb0d06 0x1ecc3fb879d0012 0x2404086424b8496)) (q (w 0x1ebc3f287990d8e 0x168a086c7c31006 0x1ec43e2879b0682 0x434125880d0fea) (w 0xf24086424b8d2a 0x1e6c2d18800821b 0x43440687f50f62 0x40412585510bee))))))) (q (q (q (q (q (q (w 0x16542b5840d0d5a 0x1f5c4c6880e8203 0x1ec43cd87e71002 0x10ec062410d8fea) (w 0x8ac2b282550ad2 0x1fa2062c3c90ec2 0x72062c0c5011a 0x3143c987d90876)) (q (w 0x1de400ec1a9021a 0x40414b88a10352 0x15ac2b686ad081a 0x1b743e840c58b2a) (w 0xa7432580990203 0x15b406284270546 0x15ac20385950ad6 0x130c3e140c58b2a))) (q (q (w 0x6a63f287af100a 0x1f8c3d684c30ff1 0x132c252424b8f82 0x214c3fd42cb818a) (w 0x1f043d687d30ff2 0x26c419f888a85d3 0x125c0cf85fb0306 0x1a8c46b862b11ee)) (q (w 0x144c3db433f8c5e 0xcfc1a0c2df0b26 0x1f42213c0c509b2 0xba421387a90d8e) (w 0x31426c84cb09ae 0x1d72174c62b11fa 0x18bc35182e9094a 0x125c06284cb09b2)))) (q (q (q (w 0x1ef439387be85d3 0x109e06284d90f4e 0x136416f884d0681 0x109c0d6824d018a) (w 0x178406741ad85d2 0x10342b785a9054e 0xb7c0f0837309f2 0x132c0d689e4819f)) (q (w 0x14c41f741ad818a 0xfe41fe831d028a 0x21f404687b083c3 0xba631786a30bf6) (w 0x213418ec0570f6d 0x8ac2a8854d05d2 0x1134011803e8683 0x205a011c0c509ae))) (q (q (w 0xd044078373811a 0x109e02b87dc8683 0x8c1a084a58fb6 0x101c2b781e1064a) (w 0x132c26c803b0456 0xd062ca80c509ae 0xfb41f7845507b5 0x116c42f83f901e6)) (q (w 0x1654338856f035a 0xd04079c421018a 0x17c281878c8683 0xf6c03d83a30732) (w 0x116c38c4015802a 0x240c0d3801507f2 0x136426584d712f6 0xd042038595018a))))) (q (q (q (q (w 0x4a425589ce8683 0x1e6a094c44d007e 0x1eba1d1c7990792 0x1fca27cc7b10792) (w 0x20122b4c7f50792 0x193a2b6c80f0792 0x1b1427d82b90c76 0x261c42786a30c66)) (q (w 0x944311861d100e 0xf3c3f281d705b6 0x1c2c3b987411002 0x132c2b685510a9a) (w 0xd0427c85951282 0x241a0ebc0c509b2 0x60c0eb8867112e 0x136427c85510a9a))) (q (q (w 0xe8c06284d70ad2 0x75e1a085951282 0xf2415cc0571021 0x1f9416c88028747) (w 0xb541d183cf9002 0x1034015817113ba 0xa5c481835d01ce 0x16544a081d70bee)) (q (w 0x132c1a0856d09b2 0x261c45941d7818a 0x1534134862f0d46 0x13643ea84f90aa2) (w 0x31426583410ada 0x1654086426983ae 0x135c1a084cb09b2 0x9a41e481d7018a)))) (q (q (q (w 0xcfe19f833c8747 0x67c1d186710bee 0x75c13483c90fae 0xd0427c85690ada) (w 0x132c26c85950aa2 0xcfa0ebc0c509ae 0x1f14134c24d033e 0xcfe3d887d7101e)) (q (w 0x1a7c19383690609 0x9ec0e382bf0126 0x154c309857b0c2a 0x1bdc3af846305be) (w 0x75c26b824d04d2 0x136424b83150996 0x15943df4093818a 0x24c3d382df033e))) (q (q (w 0x125c06281d709b2 0x1ef426181c68127 0x136418a80930f52 0x6b406284cb03ae) (w 0x31426c84cb067e 0x126c08480ce8127 0x187448782b51076 0x166c3ac82bf0c6e)) (q (w 0x60c232845d038e 0x1ed43be824d062a 0x1c5c3e4874b0fb6 0x6b40eb85950126) (w 0x31426c84cb067e 0x2426187948127 0x1efc1e98664819f 0x10ec32e827d02fe)))))) (q (q (q (q (q (w 0x1a4c34d81990882 0x149c44582f10b6a 0x1bec3988497062a 0x119449e4199807a) (w 0x164c0ce854908c6 0x1a6c43488ad11e2 0x6a0d6c03d0d26 0x19741f0854902fe)) (q (w 0xf418a88ad11e2 0x97423283288037 0x184c0ce84b50b26 0x6b42f1801b0d4a) (w 0x1efc16d82cb0f96 0x1bec3988763092e 0x75c0cc818102f6 0x2164303850882f7))) (q (q (w 0x5ec237843b08ba 0x24c4a080cf0f22 0x16ea067c1d70b2a 0x2bc1f0866f0cc6) (w 0x125c06787a70f1e 0x16540498941062a 0x33e06281d709b2 0x1f243da80090f3d)) (q (w 0x1f14004879a82f7 0x13640bd80cf0f62 0x25040eb80c50996 0x19c2049c5950126) (w 0x72067c0930b2a 0x165406284d709b2 0x7604983d5019e 0x6b42f1801b0d49)))) (q (q (q (w 0x68c3f681ff0302 0xbc43b587390e06 0xc540cf803d0396 0x61c433401b8456) (w 0x110c220869309fa 0x274c2dd86970342 0x1eac3db82550aca 0x8ac00d86f70ebe)) (q (w 0xd1c1c682b08037 0x11042e580cd0e86 0x66c31586570886 0x159432481590baa) (w 0x1fac40f803d04aa 0x8ac18a801b0f6a 0x1e3c25187948037 0x11bc06d801b0f3e))) (q (q (w 0x16541158761003a 0x75c06284cb09b2 0x6e067809304be 0x1ecc32e83a90e85) (w 0x10ec34d82290f3a 0x24742da84ad0afa 0x277406f82ef0ec2 0x5dc015817110e2)) (q (w 0x240c1ae80e7081a 0x1654067801b052e 0x75c06284cb09b2 0x6e1ea8093062a) (w 0x2034445866d02f1 0x275c2068177057a 0x43414b890306ba 0x75c26b85950f36))))) (q (q (q (q (w 0x203c26c831507aa 0x19c43f380c50996 0x6e2ca80930036 0x7603a86510fc5) (w 0x23ec48184a30fa5 0x11bc3f187210496 0x1fe424b81d70b2a 0x135c00d87ad0996)) (q (w 0x1f8a015c0c509b2 0xac00e409385b2 0x31426b801b0fea 0x19e431380188037) (w 0xa3a00cc0af0b6a 0xf435f401d81ea 0x135c265803a8057 0x21e401540cf818a))) (q (q (w 0x1fcc3d787991086 0x135c26c8497019e 0x10cc00d81d7018a 0xac01d88048057) (w 0x6c06284d70996 0x125c1ac85648057 0x13643ea87e510f2 0xee00d81d7018a)) (q (w 0xc740cf873b0d81 0x8c19282e91406 0x101c2b781e10456 0xec3b084d709b2) (w 0x31426585950056 0xdca067c22b084e 0x203c203856f0046 0xac00d88050fb6)))) (q (q (q (w 0x33c06284cb0b2a 0x132c402802381e6 0x8c01d801b018a 0x2640d185888047) (w 0x544ed812908b6 0x69c4e880dd01be 0x132c26c81a9080e 0x6c0eb80c509ae)) (q (w 0x562ca80231282 0x240c203840d079d 0x8c00d8595002a 0x6e1b385ac802b) (w 0x1f943ca89850f7d 0x6bc25d40238fce 0x206427b881a8057 0x110c42585e48077))) (q (q (w 0x15d43ef40998a92 0x1f8a062c0151036 0x1fa43f787ab0692 0x33e3f687e50f2a) (w 0x1fba06dc29b058d 0x16ca073c7ed1372 0x2432079c7e5141e 0xa94163410d8822)) (q (w 0x252c40b41298842 0x436268810c82e3 0x5ee30c83f712ad 0xcdc4ce814713f5) (w 0x5ea0bfc4151056 0x2674415817f0db6 0x3c20bdc29d082a 0x12244a840f184a6)))))))) (q (q (q (q (q (q (q (w 0xa8c20a825905fe 0x206c046881282ff 0x105407886990b2e 0x204a078c17b0fbe) (w 0x61e412849909ba 0x97c078892712e9 0x22ac14541998852 0x117444c80d9053a)) (q (w 0x165c40d80f11026 0x117440941998332 0x165c01b881b1132 0x3c40cc87cd0ce2) (w 0x66606086c2806f 0x5fe01a817f0ce1 0xde07880371411 0xdc2cb808d1035))) (q (q (w 0x11740c440379026 0x204c4108037018a 0x22ea01bc41501e2 0xdc3d140c58816) (w 0x110418888b481e3 0x4c07041898792 0x2e605c80708027 0x1c205dc0bb00e1)) (q (w 0x2f403840dd81ba 0x2f622681ba80e3 0x111a04cc0ad0131 0x11a41fc40e190a2) (w 0x14820cec3c30732 0x27da0cfc3310816 0xfdc43141a188c2 0xb842c541a988b6)))) (q (q (q (w 0x60446441ad8a22 0x86c2e641bb8a02 0x19fc22441c7872e 0x231412041cb8b9a) (w 0x7fe22e85f083af 0xf0c03c839b0e19 0x92e00a87ee8483 0x17aa129c7eb0eda)) (q (w 0x1fbc2868965131e 0x138212cc0150846 0x165c50b856f0536 0x1fac12c840d002a) (w 0x17c2129c2530fa2 0x94c3f4845d002a 0x8143f442538fce 0x9a61e587ec84b3))) (q (q (w 0x1fbc269828f8f56 0x13443f183150996 0x285a12cc25304b2 0x23a151c4d10846) (w 0x14dc29c85110b9a 0x22e203fc3b100fe 0x10ec3f342b188c2 0x5ec3e8425984b2)) (q (w 0x94c09a879509ce 0xe43d5850f08be 0x8ac07342c78fd2 0xb2e129817b01cf) (w 0x76c4ed83091301 0x1e540ab847b08b6 0x1aec2ff868d0596 0xec429384390d6a))))) (q (q (q (q (w 0xb2e12c87e50fd2 0x12e411c82610599 0x182c0e080ef00da 0xf411f81570bda) (w 0x1a44158807e8473 0x1ce43d586450472 0xe41d887030ed6 0x1f9416387e90f2a)) (q (w 0x196203fc2cb04b2 0x1fc09482cb0ee2 0x1fa412982590fca 0x654435407f8676) (w 0xb74320862d067a 0x66c0e5423984a6 0x1904316833d011a 0xbec23886e28337))) (q (q (w 0x8fc3b587390336 0x9643f281290f56 0x8fc11c891b04a6 0x1eac21987d10456) (w 0x1b2c0948911053a 0x66e12982590fca 0x94c0de804501a1 0xe43d541cb8a4e)) (q (w 0x1fc3f1819b0396 0x1fe3f482590fca 0x1f9a0cdc43f0fcd 0x1fa40cd807f087a) (w 0x256c3f6407f8496 0x99c311884f0337 0x10cc21689e90146 0x21b43f784390f7e)))) (q (q (q (w 0x10642b584d30f56 0x94c12c87e500fe 0x16fc1c0819c8473 0x98620c81db089e) (w 0x15ac269823902fe 0x106443684390016 0x94c12c87e500fe 0x9a2005c07f0b2e)) (q (w 0x1fbc21c81db0612 0x94c06d87ab10da 0x9643f284190016 0x15dc1f5400b80fe) (w 0x58203fc4071206 0x40c4a880d50b2e 0x25ec060803501fe 0xa5c36581290842))) (q (q (w 0x5c249832281ab 0x83c36581e3031e 0x101c14b827104de 0x1d0a07fc25300fe) (w 0x1fa41d8845d097e 0x1f9c2cb87950fc6 0x35418487ef0016 0x1b2c2d581e30f56)) (q (w 0xf9c4818253052e 0x15ba03fc07f01fe 0x190206ac4190b2e 0x8ac21a82c7000a) (w 0x94c25887030e72 0x1fbc3e887e90762 0x94c36587e30b56 0x1606a879500fe)))))) (q (q (q (q (q (w 0x143d5840703c5 0x9e4308400584a6 0x179c30281c101da 0xf402a86890d22) (w 0x149c11f80d10fc6 0x55c3d5800b04a6 0x1f4412587950fd2 0x14150805300fe)) (q (w 0x8ac4dc87ec800b 0x1443787ef00fe 0x24440bf400584a6 0x1612980050252) (w 0x40412983ff01cd 0xa042cb877480a7 0x4a4029829d12f6 0x72a029c00504a6))) (q (q (w 0x1f8c268841d142e 0x94c00a87ef00da 0x14e30580530f2a 0x1a7400a819b0fdd) (w 0x1eac00287bf00a6 0x1601c8005085a 0x14e13b801501cd 0x94c3e8817b019d)) (q (w 0x2864002801500a6 0x1b612980530fa2 0x1b420680db051d 0xc5412980530fa2) (w 0x543f780050fca 0xa74364406d8fc6 0x1b4268892880ff 0x6401140cf84a6)))) (q (q (q (w 0xa5c14d87bf085a 0x2c381876b0e72 0x1fc3ca83c90d1e 0x94c02987d100da) (w 0x1fa406780050fca 0x94c03682a30fce 0x2e2328090800b 0x20aa00cc5191119)) (q (w 0x91c23a4023881e 0x13341dc854080a7 0x1fe06c88ce80db 0xff41fc80d70981) (w 0x1fe14c807e8123 0x1492067c44b0ed1 0x32068c543073a 0x11d206ac46908d6))) (q (q (w 0x60c13f40d7877e 0xef41c385be81b7 0xa544f340e780ba 0x40623583cc81ff) (w 0x1b9a081c469094d 0x26e438441298466 0x165c2ba89f50456 0x165c34c4161806e)) (q (w 0xfba0b0c161081a 0x11ac298898b0646 0x5fe206845707fa 0x5842cb844d04c1) (w 0x69c26982a68307 0x15bc181818302c2 0xe042df4183881a 0x60c09383db00ba))))) (q (q (q (q (w 0x60e206830302c2 0x76a0cdc40d1395 0x404255844d0b06 0xc0c0b0819b0306) (w 0x6a42704183881a 0xc0c2b7829b050a 0x60c22b840d07fa 0x5fc29880ce8337)) (q (w 0x115c1fe846b0336 0x165c0b0840d0306 0x3e0d7800e819f 0x141c29687510991) (w 0x1734020898282c3 0xc54374417f8016 0x66e01b8a148307 0x142c37584d30e11))) (q (q (w 0x1344269825f0336 0x23920cdca0f0dd6 0x2044338859705b2 0xde00280370a16) (w 0x56413e84431325 0x195c27e84fb030e 0x192434b803d062a 0x3c440987b90ffa)) (q (w 0x142c24c871f0f0e 0x283c37584d109a6 0xd1c1928160830f 0x209430186570696) (w 0xdc3d0803d062a 0x134c3db84d10ff6 0x11042e341618dd6 0x2942d283dd015a)))) (q (q (q (w 0x6ec1f0849b093a 0x58447b889f0c92 0x1edc3fd87a1062a 0x1d3c38d87831022) (w 0x268401b8187104a 0x1bac26884d30336 0x14a41a540a5941e 0x190431f85ff1146)) (q (w 0xaf4376823f05ea 0x9543ee8297123a 0x2401e89a1000a 0x134c3db88250a9e) (w 0x1bac26887fb062a 0x227c2d084ac82c3 0x6ac0df418791ee 0x199433480510bfa))) (q (q (w 0x18fc32b817904fa 0xdbc04c81870c06 0xa5c48e82bd000e 0x204c3dc87df007a) (w 0x145c38f878701e2 0xc5426984b10a16 0x153c37584d11426 0x2684002825b04aa)) (q (w 0x14650780a50336 0xdc02881610f41 0x283c052819b1342 0x204c2858810806f) (w 0x1174328800480a3 0x33c052c8e50133 0x1bac26883c9141e 0x54c4cb40f180a2))))))) (q (q (q (q (q (q (w 0x54e22e823b02fe 0x266472809900a1 0x2620a9c68902a5 0xdc37584d1019e) (w 0x814052403781e2 0x2da01bc051006e 0x3bc3a180550146 0xec4478865d0d1a)) (q (w 0x16fa028c03d02ae 0x182202ac3bd0896 0x494012405180a2 0x96c2dd4099841e) (w 0x51400940a5893a 0x20c2009c57f1106 0xd205bc7570e46 0x3c607c80fd084a))) (q (q (w 0x3e601284ed11d5 0xaf42ac88e705f9 0x1e2c43f89c081fb 0x1564444892e82c3) (w 0x66e07e8272830f 0x146a0d3c2bd05f9 0x9b414a876705be 0x704077875b034e)) (q (w 0x155c36b86d911e2 0x66c05180810106 0x6a627b85348337 0x149c01b8085010e) (w 0x19402580630656 0x6ae0268067009e 0x69c16b82210ecd 0x6ac35e81c10a36)))) (q (q (q (w 0x1e2c00a87870ed6 0x187c35a419b8336 0x12c031832b0356 0x134033804f00ca) (w 0x543c3819b0ec6 0x5860cd876302c2 0x543c380370351 0x21c49786050d6a)) (q (w 0x12c031832b010a 0x134033804f00ca 0x61a025c16102ee 0x12c3c5816102ee) (w 0x1361e48a068097 0xd7a027c31b07d5 0x6342e0406385aa 0x3b2032c0c1068a))) (q (q (w 0x3f4137406791fe 0x1b5c47880ef0146 0xa4c04080830ac2 0x21e3ad804b0ebe) (w 0x1b640e0806305f5 0x21c2ad80850106 0xbf415f876a80c7 0x1d8c2ad86d90382)) (q (w 0x238c28d406380c6 0x18e031876705be 0x179c01c83610ee5 0x1d9c16f82fb0c82) (w 0xa9414d87630eb6 0x21404080830542 0x12c3af80630f16 0x18c01c878a8103))))) (q (q (q (q (w 0xbea043c04b0ebe 0x1dbc18a89cd0c86 0x1dcc3b582db12c6 0x2140418081010e) (w 0x12c3af80630f16 0x204c00a88148097 0xc4019891480c7 0x16cc00240818eae)) (q (w 0x20c289874e8107 0x11a448940818102 0xbc0ab80668107 0xbc3144067805a) (w 0x1cb401c8740810b 0x543a981350162 0xe62cb874908ba 0x1ca40bd808d0e69))) (q (q (w 0x1d24040874b0072 0x43439e40398b2e 0x1d14040874b0072 0x21e26985728073) (w 0x93404380db0e59 0x105433887350e62 0xc4016802f02f6 0x21e040874b0072)) (q (w 0x1cd43a0824d06ed 0x134c50c87310606 0xc4016802f0a66 0x1ca4040874b0072) (w 0x1443a4408d810e 0x24143a980cf0c22 0x1cf4018802d080e 0x2043a58039114a)))) (q (q (q (w 0x21c394808d0e5a 0x1d24437875280a3 0x17b4305893b0c22 0x1d0418a83470cbe) (w 0x1ca4046872d00a2 0xe4452873d010e 0xc4016802f0066 0x24201cc0810e96)) (q (w 0x14626a83310826 0x21e016803312fd 0xc4366883b0109 0x25a44bf873c810b) (w 0xb6c3a9858b0a0e 0x1d2c3a080330c22 0x1b5446b865b0102 0x23639c802d0062))) (q (q (w 0x246016802f02d9 0xe43ab808d0ab1 0x2c601c83aa811b 0x196c02880870e79) (w 0x1d04040874b0daa 0x146058808d0e5a 0x1d5c042c0850ab5 0xedc50840b18072)) (q (w 0x1cf441a84c508d2 0x242c2f480df010e 0x1cc405887350366 0x1b5c32d88f10122) (w 0x19c2ad87490daa 0x23439680510e52 0x1d5c040874b0e82 0x28c01f40518072)))))) (q (q (q (q (q (w 0x1d2436b88f101d6 0x36439480670ac2 0x1d5c028802d005e 0xfc02840878072) (w 0x19c3a480eb0146 0x1b5c478802d005e 0x23601c87570ab2 0x2343948299119d)) (q (w 0x21e040874b010e 0x72439881770331 0x156436a88d71366 0xe43ab8031005a) (w 0x21c018c72d00a2 0x2340338728811b 0x32033c0390eae 0x15fc081845b10ca))) (q (q (w 0x404040874b0662 0xd1a040c0510806 0x28c36a865b128e 0x20439e85db0ac2) (w 0x1d2420180310e52 0xcc043872d00ce 0xe43ab802d005e 0x21439a402d80a2)) (q (w 0xb601c8757005a 0x257415d81f51349 0x27404d860f0c92 0xbb41cb85df00d2) (w 0x1b8417289a905d6 0xb431a8255106e 0x1c043f8402f8096 0xfac07383228063)))) (q (q (q (w 0x13b41a9852e8067 0x146266819e8073 0x24c2033c04b0729 0x12c42340698096) (w 0xb402585c88103 0xb402585d6810b 0x12c01685cc810f 0xb402585d0811b)) (q (w 0xb4025882e8123 0x27601688408137 0x2622058c02d0b49 0x177a067c02d0096) (w 0x38206dc02d0096 0x2182070c04b005a 0xb41b840e7805a 0x12c22240eb8096))) (q (q (w 0x3f6016814c81df 0x4c2086c02d0385 0xe4a098c04b005a 0x10209ac02d0096) (w 0xaaa020c02d0096 0x820a6c04b005a 0xb45104021805a 0xb4025801082c3)) (q (w 0xb402585908023 0xb402589ec82db 0x23e025808e82f7 0x71a0c3c04b0431) (w 0x6a0ccc04b005a 0x54a00dc04b005a 0x5fa0a9c04b005a 0x19ca0bfc02d0096))))) (q (q (q (q (w 0x2da016c02d0096 0x234034404b8096 0x27604e8068816f 0x1ce01b8073104d) (w 0x63e1088017031d 0x22dc1db84370019 0x67e16c87aa8337 0x69e1fe80c91351)) (q (w 0xfb20d4c08d0765 0xa7c31e41ab80e2 0x4f409d828a835f 0x79400d41bb8956) (w 0x11dc1ec401b83ce 0x133428f83a0837f 0x70e4b4857f1106 0x69604888870349))) (q (q (w 0x20420e3c9c31021 0x155403186311372 0x1e6c4cf87d680c7 0x72622e845b1002) (w 0x26a0e5c12b1035 0x51c1b541db8c1a 0x1401b85b283c7 0x79404e4015802a)) (q (w 0x13c412d836906ca 0xde35385bb09de 0x7d613583810481 0x26a102c2e70059) (w 0x752085c10b0bde 0x7f449c405f80be 0xc5435c41d58402 0x23840cb802e8403)))) (q (q (q (w 0x65e366883b0d9e 0x68636b868d0341 0x8461b284410861 0xeb4239818705ed) (w 0x954066802c8433 0x3363cd87e705ca 0x16e429180dd07f9 0x8862058331099a)) (q (w 0x80627a82011021 0x2562119c8730219 0x156c40a423989e6 0x43c085424180c6) (w 0x193c10f8133012a 0x188431a82650566 0xafc12786410c7e 0x5540ab80b4812b))) (q (q (w 0x119c13280e10c9e 0x90436788fd0c6a 0x86c2ec80850d02 0xbdc17a81150332) (w 0x16cc32888df012a 0x21615f824f0c62 0x2560b1825704f5 0xbaa05ac0d51225)) (q (w 0x1f9c41d80cd04aa 0x11ac29840cd910a 0x3862bf888313d2 0x42e22d86310b19) (w 0x15fa027c04f0355 0x2002099c8010216 0x22520d5c10b017a 0x203c0d588130c62))))))))) (q (q (q (q (q (q (q (q (w 0x98c06641338266 0x11bc3f380850f8a 0x33603188151002 0xa54032803512a1) (w 0x52c0a8879b0836 0xb6c09982c305ee 0x1f5c04287c51002 0x86c0164065819a)) (q (w 0x70417b82f5025a 0x156432885b30db2 0x104408412d85b6 0x18e4074414b8b66) (w 0x2042074c115026e 0x4de1ec84f50dd2 0x12a425786450615 0x4dc409808f075e))) (q (q (w 0x52c2fa80690626 0x3fc226879b01d2 0x19409682bd0582 0x1adc47881c10ca2) (w 0x1b5436b86d911ee 0x2143e285590d9e 0x1f5c400846f0e1e 0x1fd40318815019a)) (q (w 0xb2032c7e70266 0x204412a851705da 0x20ec16f87e71232 0x11bc13b855b0d9a) (w 0x2042047c063102a 0xc5419040cd8a2e 0x133c21c87b111a6 0x151c2a185850752)))) (q (q (q (w 0xbec17b8235057a 0x23dc44f865b0382 0x156c36786d50db2 0x19411087f50402) (w 0x204c2cc8063102a 0x203a047c08f0fae 0xb408a808f0572 0x11bc2c58507019a)) (q (w 0xefc2058122811f 0x23e318808e819b 0x155c36788f7038d 0x1940478063102a) (w 0x3a608588350fea 0x2540fe80210c91 0x1b6447b883b0382 0x9542cf86cf0d9a))) (q (q (w 0x205403282d70abe 0x125c0de825f00c6 0x863f380e9101e 0xc340d8805901c9) (w 0xa4c35782c9032a 0x1640bb859e80b3 0x42c01087d71226 0x18c40a806507aa)) (q (w 0x86074880f092e 0x23c01084f71021 0x16608a82fa8043 0x8fc2378631040a) (w 0x23c2ac86d90382 0x1ec43f38063102a 0x2143f340218042 0x20da010c0210f8a))))) (q (q (q (q (w 0x5ac32840658082 0x126c18c408f85b6 0x15fc3fa88c50686 0xdec40083f3101e) (w 0x1a4077865306fe 0x86c0cc809b0122 0x196c0e085b305f6 0x1b3c36a86d911ee)) (q (w 0x118422f84710ab6 0xb0416d870f08b6 0x84406808f0586 0xb6c2c68063102a) (w 0x8641ba89ae811f 0x86c0cc809b00d2 0xbec23e82c10586 0xb6c387815702f2))) (q (q (w 0x1b640e086d70d1a 0x2034328845b0b66 0x65c3d840958042 0x2543cd81c90bba) (w 0x156c0d0865111be 0x2143e282db07aa 0x18c40a8021101a 0xc06d4095811e)) (q (w 0xe46f8255005e 0x242c40789231229 0x65406c8063102a 0x234405c402f86c6) (w 0x203c05cc1b70da6 0xd8c01782950572 0x1e6c00187d701b2 0x68436780850f8a)))) (q (q (q (w 0xb6c2d9883b011e 0x156c366865108b6 0x840318815101a 0xc5c0fc81cc805f) (w 0xb04161819900d2 0xbc0ab817905f6 0x1b3c40082db0e1e 0x1b5c346808f0342)) (q (w 0x19442d986d90382 0x8440680950ab6 0x863f38063102a 0x272017c2470425) (w 0x1fc2031c36906ca 0x17cc4bb4005800a 0x7aa042c24f020e 0xf24010408f83b6))) (q (q (w 0x27622e86f0812b 0x6e278801b09dd 0x18a06dc94f0f95 0x1fc44138109020a) (w 0x5ea031c0150e46 0x2b61ee83df015a 0x138a043c0870d61 0x5426f40e5802a)) (q (w 0x42e00a84e481d3 0x1e92096c0151045 0x543e74133802a 0x52e00a880a826f) (w 0x20a20b5c0150ffd 0x543f0417b802a 0x68600a8826832b 0x20720d5c0150e45)))))) (q (q (q (q (q (w 0x543dd41b7802a 0x72600a82ae838f 0xde20e6c0150e7d 0x5433541db802a) (w 0x7e600a82a883d7 0x20fa100c0150d15 0x545114205802a 0x86e00a85c48433)) (q (w 0x236a10fc0151289 0x540254241802a 0xc600a80308097 0x8e2125c0150559) (w 0x5400f4239802a 0x36414c828c802b 0x78e2c081e3003f 0x1b2126c45513a9))) (q (q (w 0x354199406d8a3e 0x8461e4821084a7 0xf1a07cc41701f1 0x17402a419d833a) (w 0x17609381f480ab 0xd7a093c23702a5 0x5ea0a9c363045e 0xfb20fac1a109ee)) (q (w 0x55c40d422f880a 0xb640db41578f46 0x8de01081b7800a 0x2de0aa814f016d) (w 0x22e09b808b0329 0xd8c06c88ef0171 0x2e614a835f02a6 0x53e0f381e90095)))) (q (q (q (w 0x55608980410b15 0x145c08988df0135 0x87404742578b16 0x151c25e8238811f) (w 0x2ec0e381750a96 0x14c103820b026e 0x3e4003809902be 0x1418f831b027e)) (q (w 0xfac24a83ed024a 0x166422683d9077e 0x13d420b81f5017a 0x20ec0d34053846e) (w 0x22c191861d060e 0x1415e81951212 0x26602a80068117 0xfb4051808b0182))) (q (q (w 0xfac045c44d0b32 0x4fe1ec844d0806 0x14c11b84f503ea 0x164c231808c80a7) (w 0x41427481e700d2 0x18dc15a82b3020e 0x4162748836811b 0x444083806500d1)) (q (w 0x6ac08282bb0566 0x154c30a84fd09f6 0x90401082e50792 0x14c0a581950342) (w 0x1502029c031000a 0xe22032c3bb074a 0x8da082c355073e 0x91c4604107889a))))) (q (q (q (q (w 0x19d432d89b7038e 0x4cc242832507ba 0x10e448981010802 0x37c110816b0296) (w 0x133c3a181c68223 0x151c2a1865b0752 0xedc1ee82430cea 0x244c0888133001a)) (q (w 0x10e4110816b0436 0x841e480610b32 0xb8c04241118296 0xaf40d28137000a) (w 0x39410981bd018e 0x8a42a3854b045a 0x6419283f9090a 0x166413b84b512c2))) (q (q (w 0x18412182150042 0x24aa00cc12d02d6 0x5dc0b380190436 0x3340b589d30f0a) (w 0xf242cc8439001a 0x244c096814b0042 0x151c12380e48033 0x1a14242840b0a82)) (q (w 0x166412080190202 0x13d4088801500c2 0x660838053046e 0x2162c982db0009) (w 0x212063c11b02fd 0x212083c45b002a 0x18412185470a0e 0x120422d84f501aa)))) (q (q (q (w 0x6611b801908fe 0x1e406280d90199 0xc9c03381c680f3 0x4dc25a84b70e0a) (w 0x19bc127825d10d2 0x1e141ee815902ee 0x52c1c581ab062a 0x1423283c902d6)) (q (w 0x54042859900f2 0x8421c844d0296 0x4b40d0849f020e 0x19e11b80530032) (w 0xacc1938109029d 0x1a8431b84b50c9e 0x4dc12787550be6 0xb6c03382bd059e))) (q (q (w 0x119403c816b000a 0x5424f8107010a 0x641c58053025a 0xf2403085990342) (w 0x8dc010844d0296 0x2413a813680cf 0x100409981f3050a 0xcdc1b686010106)) (q (w 0xf2403d80d5074e 0x82c10481c70296 0x1b42a3816b048e 0x114422980670a3e) (w 0x1664226802100c2 0x8dc27a80190776 0x133c124401980a6 0x147c2a385410416))))))) (q (q (q (q (q (q (w 0x72033c07b0776 0x124424583e301ee 0x7430d89b4803b 0x14ec03b82290372) (w 0x16140298a010492 0x13d411b85990032 0x4ec09e8932803b 0x514499406d8922)) (q (w 0x914006806d028e 0x16140338053003a 0x13d411b85990032 0x12440a3838e803b) (w 0x152c1db84bd0ae2 0x1664029801d0a8e 0x7627a8019046e 0xd407d84830291))) (q (q (w 0x6e40d981c9001a 0x4ca01ac2910516 0x6cc14180f10012 0x2609b84b103b6) (w 0x5ac036c9c9038d 0x24fc4924079826e 0x21614c8133015e 0xd4004828d00f2)) (q (w 0x4dc12783bf02d6 0x93c042816a8013 0x257c0948042806b 0x240368137006a) (w 0x4940028137049e 0x94003811d0242 0x741df83bd02d6 0x19c0d08053057a)))) (q (q (q (w 0x6411b85990b0a 0xa64023400989ea 0x35c26781dd03be 0x90432a81c703b6) (w 0xb3c1058005026e 0x14c2588009041e 0x13d411b85990b0a 0x2422004c0950032)) (q (w 0x180401983db02a6 0xedc0cd81b9136a 0x70c1f58101001a 0x17cc046401d8806) (w 0x6ac12084fb09fa 0xd609b824f0342 0x19c004801d0295 0x8dc27a85990b0a))) (q (q (w 0x2152004c0530032 0x16641fe80230132 0x8e01f81250806 0x3e41df834f1415) (w 0xfac09280230672 0x16642c28403007e 0x2400c84f500cf 0xf8a036c053046e)) (q (w 0x102c148849501b2 0x1dc2c2822700f3 0x2162cc83bf0452 0x2142a3823100f1) (w 0x16642c283bf0452 0x1d1c09b407780ee 0x39402f8007000a 0x1e62cc812d038e))))) (q (q (q (q (w 0x2494310808d0041 0x93c16d814b0356 0x4ca042c137000a 0x13f427d8085003e) (w 0x13d42cc8585057a 0x8a4144401f8362 0x16640038293077a 0x86c03c801f0362)) (q (w 0x16140d0806d00ee 0x8dc27a80190b32 0x4ca00fc00900a6 0x13f427d8085016a) (w 0x14c00f81a1057a 0x8dc00c85990b0a 0x64029806709ea 0x1b600484f5046e))) (q (q (w 0x74c45781430511 0x151c2a0824903b2 0x1b400382cf077a 0x2400f800d0a4a) (w 0x8dc2cc858500a6 0x6ea00fc4f50032 0x1b44248848b01ea 0x74c0e7806500db)) (q (w 0x1b2032c2930776 0x194068883903a2 0x1ec14982890516 0x4142a340658776) (w 0x17c12480e51072 0x1c167867d00ca 0xeec03d85990b0a 0x52c201848a80bf)))) (q (q (q (w 0xd42c983c908b6 0xaf4010800505b6 0xeec00a85990b0a 0x64004801f00be) (w 0x2627a823700a6 0xe6c1e2401983ea 0x15fc022835b0706 0x10140b784b30662)) (q (w 0xd620f83ea803f 0xfe2029c1e90575 0x1284025405f870a 0x6c1b380630586) (w 0x13c40f384ef0356 0x6e00281a10032 0x86a025c8c30041 0x127c4e2830913b2))) (q (q (w 0x6447640638032 0x11340a583c90872 0x6a032c16b0042 0xb6c2c781e908ca) (w 0x642778369000a 0x17cc31b86ab141a 0x52c1e481f10032 0x144c24f8021089a)) (q (w 0x2674091401b80c2 0x163c22d840b0202 0xefc00d80050062 0x6e2cc851300ca) (w 0x1a4c0c1805102d5 0xf2400c82410b76 0x8422680658296 0x1b6018801b025a)))))) (q (q (q (q (q (w 0x113423f83bb0221 0x44203bc0610a0a 0x150428f824301aa 0x141422685990a96) (w 0x1b400d812d00c2 0x1b400d812d00ee 0x1b6453818280c3 0x184266816b0436)) (q (w 0x52c1e4801b025a 0x6421c8021089a 0x52c00c806c8037 0x186110821b02d6) (w 0x22a40a588ed02d5 0x4b400a858f08b6 0x6c2cc801900c2 0x22a2030c14b0792))) (q (q (w 0x166403185bd08b6 0x72c40c40638036 0x1de16781ae80db 0x15203cc95303b5) (w 0x1ee2cc80558806 0x4fa042c1cd0de1 0x113c2df8027077e 0x11342cc84030e3a)) (q (w 0x26e40bd4085810a 0x6840ca82df010a 0x9cc422818e810b 0x9c28180c30072) (w 0x1a01cc3d90a0a 0x2142cc803900aa 0x1cc10f4055846e 0x8dc131805500e7)))) (q (q (q (w 0x2160b8891880ab 0x256115808d9186 0xaec04881e90219 0x118c21785170c6a) (w 0x1bfc41686cf08ca 0x126412a85590dc2 0x1c4c40c87e90fb2 0x154010822b013a)) (q (w 0x13fc3b285628133 0x78418383230702 0xfc20181bf07d6 0x1e5205ac4090132) (w 0xb6c3f487ab0ace 0x3361c0819c818b 0x123422d86510401 0x33618480cd01a3))) (q (q (w 0x30c08083eb02be 0x3fc01c803f0806 0x23942d94039816a 0x1c1c37640d58fd2) (w 0x354025845d05b2 0x834243801081af 0x5c428b80430f66 0x1e743f485b30a0e)) (q (w 0x117403a84631032 0x1b5432d852708b6 0x1d600586d711e2 0xb5439085e90189) (w 0x23c403a87190b1a 0xa1c40c40758dae 0x1f8c0938732818b 0xb640cf87ed0f2a))))) (q (q (q (q (w 0x9cc1848177018a 0x1d4051884507e2 0x1b5446b88e901fe 0x3fc36b88f10002) (w 0x117438c40e58ac2 0x15407280d681e3 0xe605a80390042 0x2d6139818d0495)) (q (w 0x117447286ff0fb1 0x133c00740e58e22 0xcd4038818b03f2 0xf9404a804703c2) (w 0x113401080e500fa 0x62c05a400f8072 0x1f4007807184e6 0x113406b400f8072))) (q (q (w 0x8403a80390042 0xe422680550ac2 0x3aa03ac0a3001e 0xdf446f816d0586) (w 0x2c2cf82db0b66 0x1ecc3f480c50932 0x11e205ac8190f3a 0x1c8408d8995016e)) (q (w 0x1a34461845d11b2 0x1b3c47b80b50dae 0x9cc0bb86d90382 0x7c4010843900ea) (w 0x158436b88f10002 0x15403e800f12da 0x1562007c039089a 0x1f643d987e9032e)))) (q (q (q (w 0x30407f8077013a 0x113402a800f01c6 0x3e01c807d0042 0x3c22680e102c9) (w 0x6d433d4039837e 0xe40808103001a 0x1014226804f0316 0x30c007824d004a)) (q (w 0x1b60ff806c8073 0xd442a284eb07f1 0x5cc0f781df06ae 0x9c26d8247005e) (w 0x15400981f900da 0x13c0c583090042 0x5bc1268025080a 0x4e0618039001e))) (q (q (w 0x131c03683310b85 0x3c40548818805f 0xbc03ac1c300db 0x84184818b0026) (w 0x101402a816f009e 0xe4061824d004a 0x135402f4013801e 0x7e2028331003e)) (q (w 0x7c37589670109 0x70c04a402f801e 0x840078039005e 0x16ba017c01307d2) (w 0x1d4202801f01d2 0xfa4017896d008a 0x9401c80130042 0x4e00780c3049a)))))))) (q (q (q (q (q (q (w 0x7e009822f001d 0x284197814108d9 0x62c06e887707f6 0xfbc18d827300e2) (w 0x26f400f807d080a 0x3a009c00f0026 0x23200fc0130c9a 0xc6c11580d31106)) (q (w 0x8403e818b07de 0x107c4de80a7003e 0x3c00980c101fe 0xfac2bc805c801f) (w 0x1c22a803f0806 0xb3c07c4013801e 0x22f42a3401f85a2 0x1b640e082f5046a))) (q (q (w 0x166428183bd0ab2 0xaf402a801f0026 0x264007822b000e 0xe040af80d08027) (w 0x100c1f581010612 0x1c22a801305a2 0xb6c3f7401f801e 0x1c03d801e804b)) (q (w 0x7dc034401f801e 0x1e740cc81510932 0x2c461858d0b16 0x417a82f712de) (w 0x1b5c36c88f10382 0x215c093819e805f 0xb6c2f487e90f2a 0xb5403687210dda)))) (q (q (q (w 0x23a41b782bd005e 0x23c400086d90382 0x154003855b0dae 0x3c0098021003e) (w 0x4e0078007049a 0x4a00fc2db0fd1 0x3c00384550812 0x3e047885c800f)) (q (w 0x7ac100843312d5 0x28c1f58309000e 0x4e226803f0806 0x8140bd89b90341) (w 0xc1c0f040138026 0x11341f585990066 0xfb2017c0130806 0xefc2df8495023e))) (q (q (w 0x105c00985990073 0x7b2017c44d005e 0x2fc01383d9057a 0x13e00384330146) (w 0x3242ac883d1351 0xc1c3de87bf119a 0x24244cc8323009e 0x2ac05f802707b2)) (q (w 0x4c0178007089a 0x9c04583d8809f 0x13c0558999017e 0xbc20d844d0026) (w 0x2ec1e88174809f 0xc6c11288390a8e 0xb4c3c08207041e 0x56c01383d9006a))))) (q (q (q (q (w 0x2f41df849502ba 0x106c02780130b32 0x4e2268007005e 0x12ac22680cd07d5) (w 0x4c01f84030202 0x220c50d83fa805f 0xac0c985c2806b 0xd341fc402b8662)) (q (w 0x16c01585f0809f 0x116c01a885501ba 0x40c18d800d009e 0x1c22683eb005e) (w 0x4c20181010956 0x42c2ce402b807e 0x26740f180350672 0xfc05d81b50e4a))) (q (q (w 0xc1c0808083001a 0x113420183eb1056 0x36009802b01b2 0x166422684170071) (w 0xbe0d881de8057 0x14fc01785d30ab1 0xf640c884f50a7a 0x1254129802300b6)) (q (w 0x11c00b830705f2 0xfc2cc80330956 0xc2400680130202 0x1c226840307d6) (w 0x9c00e83d8805f 0x20c05f83070092 0xfac01f85991056 0x77a00ec403089a)))) (q (q (q (w 0x71c03c853d0a7e 0x116c12883d90322 0x684120802300b6 0x123c0048137000a) (w 0x5c18382f9092a 0xcc2558047005e 0x342cc8007003a 0xfac0098101007e)) (q (w 0x9a004c44d0806 0xac0818067017e 0x2401f844d0442 0x1d52004c013001a) (w 0x42421780fd01ce 0x70415a88f305ee 0x156436786d90c6a 0x1fa43e3801f057e))) (q (q (w 0x3622e871311ba 0x1a405b843f08f1 0x162406383c10a2a 0x265438187ed0236) (w 0x23dc34682d911aa 0x21d42ad86cf0dae 0x1c0048021001a 0x8400688750126)) (q (w 0x6da006c0070012 0x36010800d0012 0x18d4324842f0c9d 0x205c24b85590d9e) (w 0x23743f487c7003e 0x4e22d845d0afe 0x11b406e80450111 0x231c06f85c3126a)))))) (q (q (q (w 0x3c4441857f0662 0x21d42c486f10a0e 0x2400680210026 0x1e0048237000e) (w 0x142c0358139001d 0x1a2004c5a71372 0x841e4817f0232 0x178c2d984fd0a2e)) (q (w 0x126436788f71336 0x1fbc4048557062a 0x1c0bd871f0ffa 0x142c4e1812e801b) (w 0x155c36788f707ea 0x3c2db8004801f 0x20b2006c007001a 0x26c06583c901ce))) (q (q (w 0x9541768003005a 0x162c38d87dd1352 0x582001c1a111be 0x26c1e481890232) (w 0x3e46f81ad005a 0x116449683250d65 0x45417d852d0a56 0x141c38d81b3001e)) (w 0x4e18a81a10b16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(1,8458532382557139437157992750342190),(2,983098),(3,213),(4,911233280870165614511945777186),(5,745503),(6,16107765867),(7,435581536524387475478245916237765116411908),(8,54500619694765224065958981640206401561),(9,32522069188424963781506137422283298824622256406587),(10,15436021871),(12,983149),(13,1085491220086456427),(16,90),(18,16107044927),(20,6815701749346197538292087801585689),(24,12214796339),(27,562164749229097570219575013296928326828036),(29,131956428611680),(32,213862461562910),(33,1085498367583641769),(37,794686),(38,544994384891519026),(40,132506655137993),(41,94904624722235779904200730),(43,7181492286),(44,175926021586975),(48,4888617851577551481692101452455995),(49,4888617823769453648881486806835250),(50,596756922703625699604396990514),(52,1747438439814627332),(55,843823),(57,1966200),(63,127005875314841),(64,1769956437951479812),(67,201765618565150),(72,217708537167902),(77,215509513912350),(79,64079857656638373778096279),(82,227054654545955),(86,6896247071901495585128682184916996),(88,1787965338231652356),(89,10182836931263069331474),(92,1040432131384606873),(103,225330175238654026754770034692),(106,16107962464),(109,1387207652551770171),(117,881446859610486471638445686788),(119,14499577742232557813764),(121,16107864148),(137,794655),(139,11216124833512066236456),(140,544982289659494429),(141,770095),(149,66528037658692),(150,15436021862),(151,14227980372),(152,544992186270965845),(153,10201530392),(154,8376912496917237589239450678476830),(155,12080578612),(165,14228062292),(166,4132548110150694977566),(170,213862193045566),(171,1080987066072694817),(177,195720317820963),(181,13422755912),(188,1441205211099521049),(191,213862192996398),(193,1603340848153141321),(194,1085494516071702697),(195,1769956439092584452),(196,544985588395778121),(202,12214796342),(208,983146),(209,15435948090),(210,23576045938032805247467550),(212,29017208394613598349279262),(213,983045),(214,925743),(219,15033368667),(224,3547457),(227,11275272232),(234,1441218408124760109),(235,13134626769917887266893),(254,175926021562405),(256,16106684474),(257,130870204740245898366631972),(264,12765628835850292469837),(267,199019188805706),(268,109959216537669),(272,1085494518890438839),(273,1333126515751460872),(277,1491007),(281,1788045606406217762),(286,1657386792662163501),(299,215511460487230),(354,1531277205727518793),(373,170427993702447),(377,777459896384585245913946480666),(384,1486237360290619461),(405,32039412254162035220398108),(406,3984978655114875707442),(456,663631),(474,7140240110045289805723028951760968),(491,1531273906789957709),(537,12215287859),(594,126456051515446),(711,7382745147),(723,7584178270),(728,544986138151632969),(729,901179),(737,1071983718196240547),(743,544989436686442532),(753,195720251088973),(764,13208904707843220570150),(794,3416379),(803,3416411),(804,229254751731762),(807,1414164371814653978),(808,770107),(810,441397847418904617),(813,3481929),(814,3514697),(816,3219787),(827,25692699239116721896177684),(838,3514721),(849,3481959),(852,3416427),(859,3481969),(879,126458064961598),(884,195720318378052),(885,16108011631),(886,868415),(887,15435874367),(888,1491038),(894,1878054926186668087),(908,1884254),(912,13422362687),(917,196819762864166),(938,1878054926186668085),(944,1884259),(1046,66527030820914),(1050,127008694321353),(1053,3383607),(1082,15033172062),(1088,23892639749),(1095,544997684701659216),(1096,16108011582),(1097,544996034964373574),(1103,3416405),(1108,9445818456959444811977),(1112,3407993),(1119,544982289659535380),(1131,3481897),(1135,647230),(1142,3984960641266122113097),(1144,3514649),(1146,1860040527677186101),(1147,3416421),(1150,3416373),(1161,123709957791897),(1164,1491054),(1174,1603340847549161545),(1179,169328750534692),(1190,1531274456545517588),(1204,132507124949193),(1208,7584096335),(1209,123709957939398),(1229,107603253337730456816025698),(1233,12080406580),(1244,7584178238),(1282,126458065182804),(1294,7379508369783844937786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082954 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1edc11f8059001d 0x1c6c18a80030026 0x1b5432d86cf11ee 0x6b436c81c11076) (w 0x22440d085570d9a 0x20943f688070dda 0x11bc003800d0ff6 0x36043851c8007)) (q (w 0x19da007c3c907ad 0x6a2009c133015e 0x223c0958391062e 0x7622d8834802f) (w 0x16cc37587ef0ca2 0xb8c00b401f8fde 0x13dc28581ad1372 0x194400e8890802f))) (q (q (w 0x7c00b87ed0dda 0x1cc19d846f01e6 0xbda001c0070006 0x53200bc2fb022e) (w 0x14a00ec2eb0932 0x2443248233085e 0x201c3f2851704aa 0x7f4040401f8c6a)) (q (w 0x6242e7809b0232 0x1f8c3818517062a 0xf2432482550fda 0x153c00e401f803e) (w 0x1bc446f800b003e 0x1b6441d81c11232 0x7625886cf0d9a 0x246200fc5270ab2)))) (q (q (q (w 0x18d415e892d05e6 0x28c367827311ee 0x16342ab81770856 0x12642e785b1117e) (w 0x1f743e887d30792 0x1c028801f0faa 0x25a400e401f8042 0x156429389190a0e)) (q (w 0x1f5402687dc803b 0x1c00f8433003a 0x7611580030042 0x24641e486fd0345) (w 0x156411586cf0dbe 0x743b080070042 0x7600e822b094a 0xc401080650341))) (q (q (w 0x7e00e80070006 0xc401083c900c5 0xc00f812d000a 0x6840ca80070296) (w 0x1994014401d803a 0xa4059401f862a 0x17643328119012e 0x5fc3248315117e)) (q (w 0x268c3d387c10bc6 0x8e47b83c90f96 0x27a013c3150051 0x100426485c3050a) (w 0x145c008845b064a 0x1e6432885070a2a 0x1f943f987af025e 0x1b5432d846f100e))))) (q (q (q (q (w 0x178c00f40118aba 0x1eac3f187950082 0x7ec034402b8fda 0xc3c17a81190dd2) (w 0x26c12e80b1030e 0x145c020882d0122 0x70436788f70932 0x29446f858b0db2)) (q (w 0x88a016c55d0d9a 0x1e8400687fb007a 0x3c016400d8f6e 0x157400586cf113e) (w 0xac006802d8792 0x1b3c47b858b11be 0x436a865b11ae 0x157400586d711e2))) (q (q (w 0x1e540bf801e8003 0xb84390800f0f56 0x4400086ed05b6 0x227c258846f0016) (w 0x157436a865b0d9e 0x149c00381850172 0x7400182210042 0x193c0be80ce8003)) (q (w 0x23f431a8755126e 0x4bc36785150a2e 0x1f0c24c82db0ab2 0x3638588070fca) (w 0x1f8c3ca80af117d 0x141c021400f8f7e 0xf2400782db0b16 0x23d4011400f80fe)))) (q (q (q (w 0x16cc06d84990a2e 0x196c47e83c9143a 0x156436786d50d9a 0x149c237800d001e) (w 0x1c01080010442 0x4ba000c01d0006 0xb43f5400d940a 0x1b3c47b88810dde)) (q (w 0x75c013400f8aae 0x1c843ca81a50cca 0x15c2d9816902fe 0x20b4289872b00de) (w 0x196c36788f70792 0x155c00586d50d46 0x4419289728023 0x11bc00785131126))) (q (q (w 0x2b4221832a801f 0x75412d825d00de 0x1fb440f87a103ae 0x118c489800f0dda) (w 0x220438c800b08b6 0x1b6447b889f0382 0x9dc2ab882d0d9e 0x3429383c90ec2)) (q (w 0x400e8003000e 0x126432a40018042 0x60411d8202801b 0x199c040818703ca) (w 0x1a6c34e865d0052 0x4cc22184410306 0x2e4030816b0432 0x4dc0c281c70442)))))) (q (q (q (q (w 0x74001852708de 0x64003814b0356 0x8400080050342 0x71c03f8012801f) (w 0xafc127800d062a 0xf24007822102d6 0x1c0a5801d0042 0x400280030342)) (q (w 0x110c01b8692801b 0xc5447684a904ba 0x5ac1e4849f065a 0x842c7845b1152) (w 0x14006812d002a 0x1c0a581ab0b32 0x684001801b0032 0x71407540018002))) (q (q (w 0x5c07682c30582 0x1e8c0ab817905f6 0xfe420084130192 0x23c40e0899b0662) (w 0x1b3c36b86d911ee 0x145c24c871f1036 0x162c0aa845b0c2e 0x1fbc2ab81130b1a)) (q (w 0xe40d8825004a 0x11741008301042d 0x198428585a70b66 0x1608981ad0136) (w 0xacc15b810f1299 0x13a4034818701de 0x18d42d9815504ae 0x13f42ab86cf113e)))) (q (q (q (w 0x943f7800309f6 0x3cc40d871f104a 0x164b880048007 0x1aa400286ed0095) (w 0xc458800101aa 0x1fba001c0070002 0x22006c6eb0b66 0xec2fc823d02c6)) (q (w 0x1b3c35488f71032 0x16cc36a86a30d6e 0x143f640098dd6 0x1bac2d9800d0012) (w 0x1b3c35480010006 0x1fa2001c0730aae 0xb43f440058b66 0x11742c388030e26))) (q (q (w 0x40038819000a 0x21d2002c02108ba 0x19443f240098002 0xb141da400d800e) (w 0x1a34367889f0876 0x3410880090dae 0x149c0bf85150cca 0x162436786470006)) (q (w 0x4c409a40098236 0x201c40c83c90876 0xc29380070012 0x84000800b000a) (w 0x6da001c5570d9a 0x180210002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h32 h44 h50 h52 h58 h59 h61 h63 h64 h107 h114 h125 h126 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2082954 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u6 Z1077 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3508⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1347 u28 28) u59 59),Z2464,Z3754⟩,⟨Z578,(R u1 Z1647 1),(R u50 Z2766 50),Z3910⟩,⟨(R u50 Z858 50),(R u70 Z1944 70),(R u126 Z3199 126),Z4004⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4154,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),Z2265,Z3566⟩,⟨(R (R Z417 u89 89) u105 105),Z1416,(R u57 Z2503 57),Z3786⟩,⟨(R u70 Z673 70),Z1741,Z2839,Z3932⟩,⟨Z913,(R u71 Z2002 71),Z3319,(R Z4027 u117 117)⟩⟩,⟨⟨Z163,Z1186,Z2334,Z3616⟩,⟨Z463,(R u32 Z1483 32),(R (R Z2641 u113 113) u123 123),Z3835⟩,⟨(R u71 Z727 71),Z1812,Z2906,Z3957⟩,⟨Z954,Z2059,Z3353,Z4051⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1286,(R u63 Z2392 63),Z3663⟩,⟨Z521,(R u63 (R u32 Z1543 32) 63),(R Z2696 u114 114),Z3881⟩,⟨(R Z789 u96 96),Z1850,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3982⟩,⟨Z1001,(R (R Z2141 u44 44) u58 58),Z3427,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1095 70),(R u107 Z2253 107),Z3514⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1370 u89 89) u123 123),Z2477,Z3760⟩,⟨Z599,Z1693,Z2807,Z3916⟩,⟨Z872,Z1952,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4008⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4162,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),Z2269,Z3572⟩,⟨Z431,(R Z1423 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3803⟩,⟨(R u7 Z691 7),Z1752,Z2862,Z3943⟩,⟨Z923,Z2011,Z3323,Z4033⟩⟩,⟨⟨Z190,(R Z1210 u96 96),(R Z2354 u62 62),Z3629⟩,⟨Z474,(R u32 Z1492 32),(R (R Z2646 u113 113) u123 123),Z3841⟩,⟨Z735,(R (R Z1824 u44 44) u52 52),Z2910,Z3963⟩,⟨(R (R Z975 u28 28) u52 52),(R u57 Z2070 57),Z3376,Z4057⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1295 u28 28) u58 58),(R u107 Z2413 107),Z3696⟩,⟨(R (R Z550 u28 28) u44 44),(R u63 Z1550 63),Z2704,Z3898⟩,⟨(R u1 Z806 1),Z1869,Z3098,Z3986⟩,⟨Z1022,Z2161,Z3436,(R Z4082 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4135 u109 109) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1102 70),(R u107 Z2257 107),Z3525⟩,⟨Z368,(R (R Z1374 u89 89) u123 123),Z2485,Z3764⟩,⟨(R u6 Z641 6),Z1704,(R u63 Z2815 63),(R Z3922 u109 109)⟩,⟨(R Z896 u114 114),(R u7 Z1968 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z4016⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1155 71),(R Z2297 u61 61),Z3579⟩,⟨Z440,Z1431,Z2594,Z3825⟩,⟨(R u7 Z700 7),(R u107 Z1780 107),(R (R Z2880 u52 52) u64 64),Z3947⟩,⟨Z929,Z2028,Z3331,(R Z4039 u109 109)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z1225 57),(R u126 Z2369 126),Z3644⟩,⟨(R Z500 u43 43),(R u126 Z1526 126),Z2681,Z3860⟩,⟨(R u32 Z751 32),Z1829,(R u57 Z2928 57),(R Z3970 u117 117)⟩,⟨Z981,(R u57 Z2083 57),Z3385,(R Z4063 u93 93)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1319 u89 89) u122 122),Z2439,Z3708⟩,⟨Z554,(R u32 Z1589 32),(R Z2722 u61 61),Z3902⟩,⟨(R u65 Z821 65),(R u6 Z1912 6),(R (R Z3102 u122 122) u123 123),Z3992⟩,⟨Z1057,(R (R Z2168 u105 105) u122 122),Z3472,(R Z4087 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4142 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1118 7),Z2261,Z3546⟩,⟨(R u1 Z377 1),Z1409,(R u57 (R u50 Z2493 50) 57),Z3780⟩,⟨(R u6 Z651 6),Z1715,(R u63 Z2823 63),Z3928⟩,⟨Z902,(R u71 Z1991 71),(R u126 Z3304 126),Z4021⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1172 32),Z2329,Z3596⟩,⟨Z450,(R Z1453 u61 61),(R Z2617 u52 52),Z3830⟩,⟨(R u7 Z706 7),Z1795,(R (R Z2885 u52 52) u64 64),(R Z3951 u93 93)⟩,⟨Z942,Z2043,Z3339,Z4044⟩⟩,⟨⟨(R u70 Z275 70),(R u57 Z1232 57),(R Z2377 u109 109),Z3654⟩,⟨(R u107 Z510 107),(R u32 Z1537 32),Z2691,Z3864⟩,⟨Z761,Z1839,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3974⟩,⟨Z995,Z2124,Z3412,Z4069⟩⟩,⟨⟨(R u71 Z312 71),Z1339,(R (R Z2458 u44 44) u64 64),Z3715⟩,⟨Z574,(R (R u32 Z1611 32) u64 64),Z2757,Z3906⟩,⟨Z847,(R u6 Z1921 6),(R u126 (R u125 Z3188 125) 126),(R Z3998 u109 109)⟩,⟨(R u6 Z1071 6),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3491,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4115,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1079,(R u107 Z2250 107),Z3509⟩,⟨(R u7 (R u6 Z317 6) 7),Z1353,Z2466,Z3756⟩,⟨Z579,(R u1 Z1649 1),(R u126 Z2793 126),(R Z3911 u93 93)⟩,⟨(R u50 Z860 50),(R u70 Z1946 70),(R u126 Z3200 126),(R Z4005 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4155,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),Z2266,Z3568⟩,⟨Z421,Z1417,(R u57 Z2505 57),Z3789⟩,⟨(R u70 Z674 70),(R Z1742 u114 114),(R (R Z2856 u117 117) u127 127),Z3933⟩,⟨Z916,(R u71 Z2003 71),Z3320,Z4028⟩⟩,⟨⟨Z164,Z1193,Z2336,Z3618⟩,⟨Z466,(R u32 Z1484 32),(R (R Z2642 u113 113) u123 123),Z3837⟩,⟨(R u71 Z729 71),(R (R Z1820 u44 44) u52 52),Z2907,Z3958⟩,⟨Z957,Z2060,Z3372,Z4052⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1291 u28 28) u58 58),(R u63 Z2396 63),Z3670⟩,⟨Z527,(R u63 (R u32 Z1544 32) 63),(R Z2697 u114 114),Z3895⟩,⟨(R u1 Z795 1),Z1851,Z3095,Z3983⟩,⟨Z1003,(R (R Z2143 u44 44) u58 58),Z3432,(R Z4078 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1097 70),(R u107 Z2254 107),Z3515⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1371 u89 89) u123 123),Z2482,Z3761⟩,⟨(R Z602 u5 5),(R u50 Z1696 50),(R u63 Z2808 63),Z3917⟩,⟨Z876,Z1958,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z4009⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1146 71),Z2280,Z3574⟩,⟨Z433,(R Z1424 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3805⟩,⟨(R u7 Z694 7),(R Z1768 u43 43),Z2863,Z3944⟩,⟨Z924,Z2016,Z3326,(R Z4034 u93 93)⟩⟩,⟨⟨(R u6 Z255 6),(R Z1213 u96 96),Z2366,Z3632⟩,⟨Z477,(R u32 Z1493 32),Z2678,Z3854⟩,⟨Z739,(R (R Z1825 u44 44) u52 52),Z2911,Z3967⟩,⟨(R (R Z976 u28 28) u52 52),(R u57 Z2072 57),Z3380,(R Z4058 u117 117)⟩⟩,⟨⟨(R u71 Z301 71),Z1307,(R u107 Z2415 107),Z3697⟩,⟨(R (R Z551 u28 28) u44 44),(R u63 Z1552 63),Z2713,Z3899⟩,⟨(R u1 Z808 1),(R Z1874 u5 5),(R (R Z3099 u122 122) u123 123),(R Z3987 u93 93)⟩,⟨(R Z1025 u5 5),(R (R Z2164 u105 105) u122 122),Z3437,(R Z4084 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4136 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,(R u107 Z2258 107),Z3531⟩,⟨(R u1 Z370 1),Z1403,Z2486,Z3775⟩,⟨(R u6 Z644 6),(R u50 Z1705 50),(R u63 Z2817 63),Z3923⟩,⟨(R Z897 u114 114),(R u7 Z1974 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z4017⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1156 71),(R Z2299 u61 61),Z3589⟩,⟨Z442,(R Z1450 u61 61),Z2607,Z3827⟩,⟨(R u7 Z701 7),(R u107 Z1783 107),(R (R Z2881 u52 52) u64 64),Z3948⟩,⟨Z933,Z2033,Z3333,Z4040⟩⟩,⟨⟨(R u70 Z271 70),(R u57 Z1226 57),(R u126 Z2371 126),Z3645⟩,⟨(R u107 Z504 107),(R (R Z1528 u93 93) u96 96),Z2682,Z3861⟩,⟨Z752,Z1835,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3971⟩,⟨Z984,(R Z2086 u43 43),Z3386,Z4065⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1320 u89 89) u122 122),Z2444,Z3710⟩,⟨Z556,(R u32 Z1590 32),(R Z2726 u61 61),Z3903⟩,⟨(R u65 Z830 65),(R u6 Z1915 6),(R Z3103 u123 123),Z3993⟩,⟨(R u6 Z1063 6),(R Z2169 u122 122),Z3479,Z4102⟩⟩⟩,⟨⟨⟨⟨Z35,Z4143,Z35,Z35⟩,(R u7 Z1120 7),Z2262,Z3547⟩,⟨(R u1 Z379 1),Z1410,(R u57 (R u50 Z2496 50) 57),Z3782⟩,⟨(R u6 Z653 6),Z1721,(R u63 Z2824 63),(R Z3929 u117 117)⟩,⟨Z903,(R u71 Z1993 71),Z3307,(R Z4023 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1174 32),Z2330,Z3602⟩,⟨Z451,(R Z1454 u61 61),(R (R Z2618 u52 52) u59 59),Z3831⟩,⟨(R u71 Z717 71),Z1799,Z2892,(R Z3952 u93 93)⟩,⟨Z947,Z2045,Z3341,Z4045⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1234 57),Z2382,Z3656⟩,⟨(R u107 Z513 107),(R u63 (R u32 Z1538 32) 63),Z2692,Z3866⟩,⟨Z772,Z1847,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3979⟩,⟨Z998,Z2126,Z3415,Z4071⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1344 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3733⟩,⟨Z575,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u50 Z2759 50),Z3907⟩,⟨(R u50 Z849 50),(R u6 Z1923 6),(R u126 (R u125 Z3192 125) 126),Z3999⟩,⟨(R u6 Z1073 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3495,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1086 70),(R u107 Z2251 107),Z3510⟩,⟨(R u7 (R u6 Z318 6) 7),Z1356,Z2472,Z3757⟩,⟨Z590,Z1661,(R u126 Z2794 126),(R Z3912 u93 93)⟩,⟨(R u50 Z863 50),(R u70 Z1947 70),(R u126 (R Z3210 u122 122) 126),(R Z4006 u117 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4158 u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1130 7),Z2267,Z3569⟩,⟨Z425,Z1421,(R u57 Z2506 57),Z3791⟩,⟨(R u70 Z676 70),Z1746,(R (R Z2858 u117 117) u127 127),Z3934⟩,⟨Z919,(R u71 Z2004 71),Z3321,Z4029⟩⟩,⟨⟨Z188,Z1196,Z2340,Z3619⟩,⟨Z468,Z1486,(R Z2643 u113 113),Z3839⟩,⟨(R u71 Z730 71),(R Z1821 u44 44),Z2908,(R Z3961 u109 109)⟩,⟨Z963,Z2061,Z3373,(R Z4054 u109 109)⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1292 u28 28) u58 58),(R u63 Z2398 63),Z3689⟩,⟨Z528,(R u63 Z1547 63),(R Z2699 u114 114),Z3896⟩,⟨(R u1 Z798 1),Z1860,Z3096,Z3984⟩,⟨Z1013,Z2156,Z3433,(R Z4079 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4132 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R u107 Z2255 107),Z3519⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1372 u89 89) u123 123),Z2483,Z3762⟩,⟨(R u6 Z635 6),Z1698,(R u63 Z2811 63),Z3918⟩,⟨Z882,(R u7 Z1965 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z4010⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1152 71),Z2285,Z3575⟩,⟨Z434,(R Z1426 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3823⟩,⟨(R u7 Z695 7),(R Z1772 u43 43),Z2869,Z3945⟩,⟨Z926,Z2022,Z3327,Z4036⟩⟩,⟨⟨(R u6 Z256 6),(R u57 Z1220 57),(R u126 Z2367 126),Z3633⟩,⟨Z480,(R Z1506 u62 62),Z2679,Z3858⟩,⟨(R u32 Z745 32),Z1826,(R u57 Z2926 57),Z3968⟩,⟨(R (R Z977 u28 28) u52 52),(R u57 Z2074 57),Z3382,Z4059⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1317 u89 89) u122 122),(R (R Z2432 u109 109) u127 127),Z3703⟩,⟨(R (R Z552 u28 28) u44 44),(R u63 Z1553 63),Z2719,Z3900⟩,⟨(R u1 Z811 1),(R (R (R Z1903 u69 69) u109 109) u117 117),(R (R Z3100 u122 122) u123 123),(R Z3988 u93 93)⟩,⟨(R Z1027 u5 5),(R (R Z2166 u105 105) u122 122),Z3439,(R (R Z4085 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4137 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,(R u107 Z2259 107),Z3534⟩,⟨(R u1 Z373 1),Z1404,Z2487,Z3776⟩,⟨(R u6 Z648 6),(R u50 Z1707 50),(R u63 Z2820 63),Z3924⟩,⟨Z898,(R u7 Z1977 7),(R u126 Z3301 126),(R Z4018 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1163,(R Z2300 u61 61),Z3591⟩,⟨Z443,(R Z1451 u61 61),(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨(R u7 Z703 7),(R u107 Z1786 107),(R Z2883 u64 64),Z3949⟩,⟨Z935,Z2034,Z3335,Z4042⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1229 57),(R u126 Z2372 126),Z3651⟩,⟨Z506,Z1534,Z2683,Z3862⟩,⟨(R u32 Z755 32),Z1837,Z3052,Z3972⟩,⟨Z985,Z2117,Z3388,Z4066⟩⟩,⟨⟨(R u71 Z310 71),(R Z1321 u122 122),Z2450,Z3712⟩,⟨Z560,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2753,Z3904⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1918 6),(R u126 (R u125 Z3186 125) 126),Z3994⟩,⟨(R u6 Z1065 6),(R u107 Z2203 107),Z3488,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4144,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1124 7),Z2263,Z3563⟩,⟨(R u1 Z383 1),Z1411,(R u57 (R u50 Z2497 50) 57),Z3783⟩,⟨(R u70 Z667 70),Z1724,Z2829,(R Z3930 u117 117)⟩,⟨Z905,(R u71 Z1994 71),Z3317,Z4024⟩⟩,⟨⟨Z161,(R u32 Z1178 32),Z2331,Z3613⟩,⟨Z457,Z1481,Z2627,Z3832⟩,⟨(R u71 Z720 71),Z1800,Z2897,Z3955⟩,⟨Z951,Z2051,Z3351,Z4048⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1235 57),(R u63 Z2385 63),Z3658⟩,⟨(R u107 Z516 107),(R u32 Z1540 32),Z2693,Z3868⟩,⟨Z778,Z1848,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3980⟩,⟨Z999,(R (R Z2138 u44 44) u58 58),Z3422,(R Z4072 u117 117)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1345 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3735⟩,⟨Z576,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u50 Z2760 50),Z3908⟩,⟨(R u50 Z854 50),(R u6 Z1924 6),(R u126 (R u125 Z3193 125) 126),Z4000⟩,⟨(R u6 Z1074 6),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3498,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4118 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1091 70),(R u107 Z2252 107),Z3512⟩,⟨(R u7 (R u6 Z319 6) 7),Z1365,Z2473,Z3759⟩,⟨Z596,(R u65 Z1670 65),Z2806,Z3915⟩,⟨Z866,(R u70 Z1949 70),(R u63 Z3231 63),Z4007⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4159 u117 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),Z2268,Z3570⟩,⟨Z428,(R Z1422 u96 96),(R u50 Z2560 50),Z3801⟩,⟨(R u70 Z677 70),Z1749,Z2859,Z3940⟩,⟨Z921,Z2005,Z3322,Z4032⟩⟩,⟨⟨Z189,Z1202,Z2342,Z3620⟩,⟨Z469,Z1487,(R (R Z2644 u113 113) u123 123),Z3840⟩,⟨(R u71 Z732 71),(R (R Z1823 u44 44) u52 52),Z2909,(R Z3962 u109 109)⟩,⟨(R (R Z973 u28 28) u52 52),Z2063,Z3375,Z4055⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1293 u28 28) u58 58),(R Z2404 u43 43),Z3690⟩,⟨Z532,(R u63 Z1549 63),Z2703,Z3897⟩,⟨(R u1 Z800 1),Z1866,Z3097,Z3985⟩,⟨Z1019,Z2158,Z3434,(R (R Z4081 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1100 70),(R u107 Z2256 107),Z3524⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1373 u123 123),Z2484,Z3763⟩,⟨(R u6 Z638 6),(R u50 Z1701 50),(R u63 Z2814 63),(R Z3921 u109 109)⟩,⟨(R Z894 u114 114),(R u7 Z1967 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z4015⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1153 71),Z2289,Z3577⟩,⟨Z437,(R Z1427 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3824⟩,⟨(R u7 Z697 7),(R u107 Z1777 107),Z2875,Z3946⟩,⟨Z928,Z2023,Z3328,Z4037⟩⟩,⟨⟨(R u6 Z257 6),(R u57 Z1223 57),Z2368,Z3639⟩,⟨(R Z496 u43 43),(R u126 Z1525 126),Z2680,Z3859⟩,⟨(R u32 Z749 32),Z1828,(R u57 Z2927 57),(R Z3969 u117 117)⟩,⟨Z978,(R u57 Z2081 57),Z3384,Z4060⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1318 u89 89) u122 122),Z2435,Z3707⟩,⟨(R (R Z553 u28 28) u44 44),(R (R (R Z1584 u93 93) u96 96) u127 127),(R Z2721 u61 61),Z3901⟩,⟨Z814,Z1905,(R (R Z3101 u122 122) u123 123),Z3991⟩,⟨Z1031,(R (R Z2167 u105 105) u122 122),Z3443,(R Z4086 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4141,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z2260,Z3545⟩,⟨(R u1 Z376 1),Z1405,(R u57 (R u50 Z2490 50) 57),Z3778⟩,⟨(R u6 Z650 6),(R u50 Z1710 50),(R u63 Z2821 63),Z3927⟩,⟨Z900,(R u7 Z1978 7),(R u126 Z3302 126),Z4020⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1168 32),(R Z2302 u61 61),Z3593⟩,⟨Z446,(R Z1452 u61 61),(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨(R u7 Z704 7),(R u107 Z1789 107),(R (R Z2884 u52 52) u64 64),Z3950⟩,⟨Z939,Z2035,Z3337,(R Z4043 u117 117)⟩⟩,⟨⟨(R u70 Z274 70),(R u57 Z1231 57),(R u126 Z2374 126),Z3653⟩,⟨(R u107 Z507 107),(R u32 Z1535 32),Z2690,Z3863⟩,⟨(R u32 Z758 32),Z1838,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3973⟩,⟨Z987,Z2122,Z3390,(R Z4068 u109 109)⟩⟩,⟨⟨(R u71 Z311 71),Z1322,(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨Z572,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u50 Z2754 50),Z3905⟩,⟨Z845,(R u6 Z1920 6),(R u126 (R u125 Z3187 125) 126),(R Z3997 u109 109)⟩,⟨(R u6 Z1069 6),(R u107 Z2214 107),Z3489,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4153 u117 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1126 7),Z2264,Z3564⟩,⟨(R u65 Z396 65),Z1415,(R u57 Z2499 57),Z3784⟩,⟨(R u70 Z670 70),Z1730,Z2838,Z3931⟩,⟨Z907,(R u71 Z2000 71),Z3318,Z4026⟩⟩,⟨⟨Z162,(R u32 Z1181 32),Z2333,Z3615⟩,⟨Z460,(R u32 Z1482 32),Z2630,Z3833⟩,⟨(R u71 Z721 71),Z1803,Z2901,Z3956⟩,⟨Z952,Z2054,Z3352,(R Z4049 u93 93)⟩⟩,⟨⟨(R u70 Z279 70),Z1269,(R u63 Z2390 63),Z3660⟩,⟨(R u107 Z519 107),(R u63 (R u32 Z1541 32) 63),(R Z2695 u114 114),Z3875⟩,⟨(R Z786 u96 96),Z1849,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3981⟩,⟨Z1000,(R (R Z2140 u44 44) u58 58),Z3425,Z4073⟩⟩,⟨⟨Z315,(R (R Z1346 u28 28) u59 59),Z2463,Z3742⟩,⟨Z577,(R u1 Z1644 1),(R u50 Z2765 50),Z3909⟩,⟨Z856,(R u6 Z1925 6),(R u126 Z3198 126),Z4003⟩,⟨(R u6 Z1076 6),(R (R u107 Z2221 107) u123 123),Z3501,Z4110⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
