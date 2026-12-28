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
private def s2473765 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 11879686315) (lf 5704933395) (lf 2072763)) (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 68725718605909) (lf 3277089)) (node (lf 50031738740763) (lf 105015911309471) (lf 843875) (lf 3506533)) (node (lf 88253503491431971867082756) (lf 58829979623499) (lf 8389500973) (lf 15704342533))) (node (node (node (lf 565253) (lf 116559507521576) (lf 565253) (lf 565253)) (lf 12819243183) (lf 120960776315028) (lf 1153060608667254972)) (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (lf 434217) (lf 121510733455517) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 1612349146651181094) (lf 3408241)) (node (lf 127004935774371) (lf 7315497029) (lf 7449960527) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 131953475846196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91882494582086001678942224) (lf 15101272265) (lf 3187075)) (node (lf 117108257235091) (lf 855787295844155546) (lf 6376087631) (lf 3342663)) (node (lf 12819112095) (lf 1630279) (lf 128108608430249) (lf 3473785)) (node (lf 128104984289447) (lf 7449731143) (lf 1657386792662171728) (lf 16644104312))) (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 3557187621) (lf 9150593986187708924056) (lf 3244301)) (node (lf 12282175639) (lf 103916399665309) (lf 12986944728738600452128) (lf 3490133)) (node (lf 1008894837821472912) (lf 1477224663142154248) (lf 13355929156955920744490) (lf 11274616837)) (node (lf 129204227498147) (lf 53331750395977) (lf 9445818464106941382832) (lf 14228267092)))) (node (node (node (node (lf 1335429) (lf 116558433779736) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 51132995624981) (lf 138554170359994)) (node (node (lf 270353) (lf 138552693194836) (lf 270353) (lf 270353)) (lf 104465886920854) (lf 53332555767885) (lf 3408169)) (node (lf 87421711769747) (lf 4228358193) (lf 7181492323) (lf 3424615)) (node (lf 99517413531813) (lf 12175328513094859710530) (lf 139104396091597) (lf 16644087928))) (node (node (node (lf 1613957) (lf 128654135607336) (lf 1613957) (lf 1613957)) (lf 16040452267) (lf 14967054487) (lf 770110)) (node (node (lf 1220629) (lf 131957099724906) (lf 1220629) (lf 1220629)) (lf 8120606761) (lf 139103322218701) (lf 3391803)) (node (lf 10805813397) (lf 46734412161093) (lf 128108608413863) (lf 3506545)) (node (lf 100617059360931) (lf 14027432133) (lf 110620845065368920025317422) (lf 13422362631))) (node (node (node (lf 630801) (lf 109963377180726) (lf 630801) (lf 630801)) (lf 797232803100295312) (lf 14564270233) (lf 3318163)) (node (lf 99516339658901) (lf 4094124061) (lf 123710025195727) (lf 3490121)) (node (lf 12819095703) (lf 12027736546106338197510) (lf 136904835670185) (lf 3375485)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 1657386792527724592) (lf 10201735192))) (node (node (node (lf 647185) (lf 136351925076026) (lf 647185) (lf 647185)) (lf 3557072917) (lf 52232909905947) (lf 3162383)) (node (lf 6715326495144419672198) (lf 851282596235411612) (lf 141302345490653) (lf 3277149)) (node (lf 2886000675) (lf 128107132035271) (lf 7584194667) (lf 12214255621)) (node (lf 1053944578930204834) (lf 101553310987325458780586000) (lf 679987) (lf 15033573472)))) (node (node (node (node (lf 1597575) (lf 128653061865496) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 1531274456545771540) (lf 208915598770236)) (node (node (lf 1319057) (lf 131956025983066) (lf 1319057) (lf 1319057)) (lf 3691421721) (lf 68725987057693) (lf 3244331)) (node (lf 2214830107) (lf 1441185969645944864) (lf 195720318304324) (lf 3359083)) (node (lf 1368103) (lf 1053955576194228418) (lf 1135037413930401964) (lf 1187847))) (node (node (node (lf 1122439) (lf 100067638165556) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 14899937430) (lf 141304224751857)) (node (node (lf 46731190509587) (lf 138554572243056) (lf 46731190509587) (lf 46731190509587)) (lf 991257) (lf 8265136760400524181660) (lf 3350935)) (node (lf 14832345237) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 3473779)) (node (lf 6715398561535624495238) (lf 1695823) (lf 131407411994831) (lf 15033171975))) (node (node (node (lf 9887797121271134814212) (lf 126456051843126) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3557187619) (lf 123709622493337) (lf 3482023)) (node (lf 6641530511650192507012) (lf 68723570860077) (lf 14967070927) (lf 3178833)) (node (lf 6509830175) (lf 13893165251) (lf 1117020816129196200) (lf 3473789)) (node (lf 1400875) (lf 14966972615) (lf 132507057856721) (lf 12080783412))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 12617949348) (lf 14967087323) (lf 3293455)) (node (lf 720660063086346376) (lf 516155) (lf 141302345474265) (lf 3408225)) (node (lf 11476983971) (lf 128107668906181) (lf 7315742797) (lf 13422362629)) (node (lf 7315234859) (lf 132506252353741) (lf 141303956185305) (lf 15704662122)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 121510599237829) (lf 17249050845)) (node (node (lf 3422724115) (lf 128657893703776) (lf 3422724115) (lf 3422724115)) (lf 991287) (lf 123709890978005) (lf 3178801)) (node (lf 4093911069) (lf 13356277955) (lf 195720318058532) (lf 3539307)) (node (lf 56628540137507) (lf 7315497035) (lf 7584211047) (lf 11274616839))) (node (node (node (lf 40134926082057) (lf 119858847760436) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 15101272277) (lf 141304157634800)) (node (lf 46732801187861) (lf 11584834534455804051482) (lf 1826911) (lf 3178821)) (node (lf 6375596059) (lf 918844288368394372) (lf 132506789404873) (lf 3375481)) (node (lf 1384489) (lf 7449747535) (lf 1080995317913600174) (lf 15704342535))) (node (node (node (lf 1286277) (lf 138550679928886) (lf 1286277) (lf 1286277)) (lf 3959840787) (lf 136904298930377) (lf 3211529)) (node (lf 100615582834835) (lf 8389107741) (lf 53332690051153) (lf 3375445)) (node (lf 6509830169) (lf 1646665) (lf 59930565173291) (lf 139269)) (node (lf 10994520702001000833058) (lf 1712209) (lf 9445818464107210014928) (lf 12483436602))) (node (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (lf 103366241058964) (lf 53332555817045) (lf 3162395)) (node (lf 972865490711117960) (lf 4228341815) (lf 9445746397716005191840) (lf 3375461)) (node (lf 3557072931) (lf 8560262138234951729288) (lf 7584194605) (lf 15033171973)) (node (lf 4094009381) (lf 8855446076609906966672) (lf 16712007896) (lf 16644186232))))) (node (node (node (node (node (lf 548883) (lf 100065759117336) (lf 548883) (lf 548883)) (lf 11879686309) (lf 6107586627) (lf 1925339)) (node (node (lf 927837191354318982) (lf 128657088397396) (lf 927837191354318982) (lf 927837191354318982)) (lf 12752183462) (lf 51133398294557) (lf 3178789)) (node (lf 50031738707987) (lf 105015844192430) (lf 876643) (lf 3539301)) (node (lf 95119098552483) (lf 58829979639883) (lf 139104396091627) (lf 16107044869))) (node (node (node (lf 1122437) (lf 119858042454056) (lf 1122437) (lf 1122437)) (lf 16040468655) (lf 118761551593620) (lf 7449862207)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 434201) (lf 123709890928845) (lf 3359031)) (node (lf 10805813403) (lf 4899512387) (lf 1612345298024710182) (lf 3441009)) (node (lf 100617059377319) (lf 7315628109) (lf 7449960495) (lf 12214919222))) (node (node (node (lf 7379454313395251101828) (lf 136351522422836) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849709) (lf 16711950553) (lf 3195139)) (node (lf 99516339626131) (lf 1548349) (lf 6376087583) (lf 3408201)) (node (lf 14966595743) (lf 56629748359235) (lf 136905372803273) (lf 3506553)) (node (lf 128104447402121) (lf 7449862223) (lf 1657386792662171696) (lf 16912449543))) (node (node (node (lf 918828892453732484) (lf 126456320278586) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187605) (lf 1794139) (lf 3260685)) (node (lf 10671546515) (lf 139100906021045) (lf 1585320401457250336) (lf 3539285)) (node (lf 2617548835) (lf 1477224663142137864) (lf 13355938164155175485482) (lf 11275378728)) (node (lf 102816082649251) (lf 62127843418185) (lf 9445818463007429755056) (lf 14630469649)))) (node (node (node (node (lf 1597573) (lf 119856968712216) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 46734814781461) (lf 2072701)) (node (node (lf 401425) (lf 123159932829786) (lf 401425) (lf 401425)) (lf 104465886920854) (lf 68725987057749) (lf 3506473)) (node (lf 837756402579759250) (lf 4228358177) (lf 7315677253) (lf 3457383)) (node (lf 774711505958748292) (lf 113813212455107) (lf 139104396091565) (lf 16912449541))) (node (node (node (lf 73735) (lf 131952670539816) (lf 73735) (lf 73735)) (lf 12819226791) (lf 14564253847) (lf 7382745150)) (node (node (lf 15944596496403) (lf 136355146301546) (lf 15944596496403) (lf 15944596496403)) (lf 8120606745) (lf 139103322218653) (lf 3440955)) (node (lf 12684894365) (lf 5167980613) (lf 131407143297191) (lf 3359091)) (node (lf 127005338427555) (lf 14832738501) (lf 132507192090855) (lf 14227767303))) (node (node (node (lf 237573) (lf 116560447045686) (lf 237573) (lf 237573)) (lf 1080961229026328720) (lf 16711884953) (lf 3350935)) (node (lf 117108525703317) (lf 8389107771) (lf 123710025195679) (lf 3162443)) (node (lf 14966579351) (lf 13490512067) (lf 1117024664621465800) (lf 3391869)) (node (lf 1044928033423917192) (lf 16040730831) (lf 141303419363561) (lf 11274616849))) (node (node (node (lf 385055) (lf 138550948364346) (lf 385055) (lf 385055)) (lf 33538661720085) (lf 12765570287955625001034) (lf 3211535)) (node (lf 1253401) (lf 1135011022429847708) (lf 141302345490649) (lf 3318163)) (node (lf 3422871587) (lf 128107668906183) (lf 68727060930667) (lf 12214902838)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 203416228479026) (lf 15435874321)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 1531270608053633044) (lf 208915598639164)) (node (node (lf 1450129) (lf 136354072559706) (lf 1450129) (lf 1450129)) (lf 8120623157) (lf 68725718556749) (lf 3309867)) (node (lf 1946378261) (lf 4765294659) (lf 195720318304292) (lf 3391851)) (node (lf 56627600613411) (lf 1053962173263995074) (lf 1957999) (lf 1187975))) (node (node (node (lf 1237127) (lf 102266661453876) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 14497136790) (lf 141304224751841)) (node (node (lf 46732801122323) (lf 138555109113976) (lf 46732801122323) (lf 46732801122323)) (lf 8120508441) (lf 9298167940976811278492) (lf 3473729)) (node (lf 14832607389) (lf 117111478853827) (lf 127558852591782) (lf 3506547)) (node (lf 8486285992611741450374) (lf 5436465227) (lf 131407411994799) (lf 15033491552))) (node (node (node (lf 1286289) (lf 128655075131446) (lf 1286289) (lf 1286289)) (lf 3557187603) (lf 136903762026697) (lf 3514795)) (node (lf 7822122132367603810436) (lf 68723570860061) (lf 14967070879) (lf 3211601)) (node (lf 2214830105) (lf 15503777987) (lf 1117024664621220008) (lf 3506557)) (node (lf 58827831877675) (lf 16040714439) (lf 132507057660081) (lf 12214255633))) (node (node (node (lf 1433745) (lf 126457259802696) (lf 1433745) (lf 1433745)) (lf 12617949332) (lf 14967070923) (lf 3326223)) (node (lf 972865490711134356) (lf 516151) (lf 141302345474209) (lf 3440993)) (node (lf 93469629776035) (lf 128106595131529) (lf 7315742765) (lf 14227767301)) (node (lf 3288703013) (lf 132506252353737) (lf 140754200363224) (lf 16107044881)))) (node (node (node (node (lf 73733) (lf 100066832859176) (lf 73733) (lf 73733)) (lf 7449600047) (lf 119311307415701) (lf 16980484317)) (node (node (lf 5570207763) (lf 131956428636256) (lf 5570207763) (lf 5570207763)) (lf 3691323417) (lf 139103322218715) (lf 3195187)) (node (lf 4093878293) (lf 13624713411) (lf 1892455) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 7584211023) (lf 11275395112))) (node (node (node (lf 79790579942186610048679940) (lf 123157382692916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62125695672361) (lf 14564368585) (lf 141304157634784)) (node (lf 83417800140907063963435012) (lf 11584834534455803985946) (lf 6510338139) (lf 3195205)) (node (lf 6375858207) (lf 954873085387358340) (lf 132506789404841) (lf 3408249)) (node (lf 10920688686960707141640) (lf 6375989323) (lf 1080995317645164718) (lf 16107044871))) (node (node (node (lf 1417349) (lf 109963645616186) (lf 1417349) (lf 1417349)) (lf 92484965266054652776169490) (lf 123709622395033) (lf 3227913)) (node (lf 10268893331) (lf 68723570810925) (lf 53332689952801) (lf 3391829)) (node (lf 87046200935750735069642768) (lf 44535120453701) (lf 61030076801099) (lf 1187845)) (node (lf 10994736874783114616866) (lf 53331750412361) (lf 9445818464107210014896) (lf 13422362641))) (node (node (node (lf 1695879) (lf 138551887888456) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 68725987057755) (lf 3195163)) (node (lf 1269787) (lf 4228341807) (lf 9445746397716005126304) (lf 3391845)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 68727060930637) (lf 15033475168)) (node (lf 7315234853) (lf 8855446076609772716176) (lf 140754200363224) (lf 16912449553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102264782405656) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 6107586579) (lf 1925307)) (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 12752183446) (lf 68725718605901) (lf 3227941)) (node (lf 10404224882845128286226) (lf 105015844192414) (lf 811075) (lf 3359079)) (node (lf 99517145063587) (lf 58829979607107) (lf 132507057873101) (lf 16107217008))) (node (node (node (lf 1220741) (lf 123156577386536) (lf 1220741) (lf 1220741)) (lf 11745452199) (lf 120960574849172) (lf 901214)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 991285) (lf 139103322218709) (lf 3522871)) (node (lf 10537361557) (lf 46734412128323) (lf 131407277777095) (lf 3457393)) (node (lf 127005338443943) (lf 14027432139) (lf 7449927759) (lf 12482723847))) (node (node (node (lf 237585) (lf 138550545711156) (lf 237585) (lf 237585)) (lf 132503030849705) (lf 15101272217) (lf 3219847)) (node (lf 117108525670547) (lf 4094124085) (lf 12913153249393756454942) (lf 3424585)) (node (lf 10671579287) (lf 56630151028807) (lf 136905372803241) (lf 3187075)) (node (lf 792726454291169416) (lf 14027448523) (lf 13577312605488510795824) (lf 16912539772))) (node (node (node (lf 253969) (lf 128655343566906) (lf 253969) (lf 253969)) (lf 33538661834789) (lf 52233044189211) (lf 3293453)) (node (lf 12282159251) (lf 139100905971885) (lf 1585320401323032608) (lf 3359067)) (node (lf 2885984291) (lf 114912455614661) (lf 1071986469458493610) (lf 12080021509)) (node (lf 129204361715875) (lf 62128917192781) (lf 811091) (lf 14630920282)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 51132995510293) (lf 68726792364093)) (node (node (lf 663569) (lf 126458467762266) (lf 663569) (lf 663569)) (lf 450613) (lf 53332555767837) (lf 3162411)) (node (lf 981871590655615122) (lf 4228259873) (lf 7315677221) (lf 3506535)) (node (lf 810742502000967812) (lf 129206509461699) (lf 1135039063399416012) (lf 16912523388))) (node (node (node (lf 319495) (lf 136350717116456) (lf 319495) (lf 319495)) (lf 16040452263) (lf 14966907031) (lf 7382745150)) (node (node (lf 29138736029715) (lf 138554169589866) (lf 29138736029715) (lf 29138736029715)) (lf 335897) (lf 139103053717709) (lf 3506491)) (node (lf 14832378013) (lf 5704851525) (lf 130857454854342) (lf 3391859)) (node (lf 127005875298467) (lf 15906480325) (lf 132507192058063) (lf 14630469639))) (node (node (node (lf 630813) (lf 119858981978166) (lf 630813) (lf 630813)) (lf 1080961228892078224) (lf 123709622493385) (lf 3416479)) (node (lf 117110136316053) (lf 33539064504349) (lf 15101321423) (lf 3195211)) (node (lf 14966841503) (lf 13893181639) (lf 1117024664621465768) (lf 3416479)) (node (lf 1044931881915957384) (lf 13893198023) (lf 132507192074417) (lf 11275477032))) (node (node (node (lf 647199) (lf 116561655005256) (lf 647199) (lf 647199)) (lf 11363464594523139899412) (lf 12765570287955625000986) (lf 3244303)) (node (lf 88520954929301) (lf 1564735) (lf 141302345490641) (lf 3342687)) (node (lf 6644129827) (lf 128106595147913) (lf 62129722712141) (lf 12482723845)) (node (lf 3288703019) (lf 101553901350691461298487312) (lf 2039929) (lf 15436226662)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 12544200348022960848916) (lf 1711436585126035516)) (node (node (lf 1712273) (lf 138553095848026) (lf 1712273) (lf 1712273)) (lf 450601) (lf 68725718556701) (lf 3326251)) (node (lf 4093878299) (lf 5033730115) (lf 195719646969892) (lf 3441003)) (node (lf 56628003282983) (lf 5436448843) (lf 62129856929895) (lf 10200743943))) (node (node (node (lf 1368199) (lf 109963242962996) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 122060287819926) (lf 141304224686305)) (node (lf 46731190542357) (lf 34638710399019) (lf 9298154428528259072156) (lf 3522881)) (node (lf 2214846491) (lf 117111747289283) (lf 130857387475110) (lf 3539315)) (node (lf 8486322021408760414342) (lf 5436465223) (lf 1080995317913796814) (lf 15435874311))) (node (node (node (lf 1417361) (lf 131953610063926) (lf 1417361) (lf 1417361)) (lf 3959873587) (lf 119311307448473) (lf 3547567)) (node (lf 7822230220957683957892) (lf 8389107765) (lf 1008928926708908190) (lf 3260753)) (node (lf 53328528777241) (lf 15503843527) (lf 1925227) (lf 3539325)) (node (lf 58827831894059) (lf 16040845519) (lf 141303419314385) (lf 12215001142))) (node (node (node (lf 1695889) (lf 128656283091016) (lf 1695889) (lf 1695889)) (lf 12148048020) (lf 999920078253801626) (lf 3227925)) (node (lf 972861642219094152) (lf 516143) (lf 9445746397716005191888) (lf 3490145)) (node (lf 1351717) (lf 7969930299079227113608) (lf 8389533805) (lf 14630469637)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 17181909224) (lf 16107315312)))) (node (node (node (node (lf 172037) (lf 102265856147496) (lf 172037) (lf 172037)) (lf 11879702699) (lf 120960776315076) (lf 16980484285)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 8120623145) (lf 121510733455565) (lf 3375413)) (node (lf 6241361941) (lf 13624729795) (lf 61029808365607) (lf 3309935)) (node (lf 96218610196643) (lf 7315529805) (lf 7584210991) (lf 12080021511))) (node (node (node (lf 110512261243017) (lf 126455917625396) (lf 110512261243017) (lf 110512261243017)) (lf 7583703085) (lf 16711885013) (lf 141304157569248)) (node (lf 83418980732527781374738436) (lf 11584825526706189451290) (lf 6510338127) (lf 3211591)) (node (lf 10805829787) (lf 954875284410613892) (lf 136904835915977) (lf 3424633)) (node (lf 97318121824421) (lf 7449731147) (lf 1076488969238724782) (lf 16107233392))) (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 136904298930329) (lf 3178765)) (node (lf 100615985504407) (lf 68723570810909) (lf 1585320401457348688) (lf 3424597)) (node (lf 725166411895472272) (lf 1477224663142154308) (lf 13355938164705535475786) (lf 1187973)) (node (lf 96218878664867) (lf 62127843434569) (lf 8892402629997261095088) (lf 13422960712))) (node (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (lf 34638307680295) (lf 53332555816989) (lf 3277083)) (node (lf 50029725442067) (lf 4228341791) (lf 9445746397715736690848) (lf 3424613)) (node (lf 3557105701) (lf 8560262142083443753096) (lf 68727060930605) (lf 15435874309)) (node (lf 7315365933) (lf 6107603027) (lf 2072811) (lf 16912621692))))) (node (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 1744981) (lf 1794235)) (node (node (lf 139273) (lf 136353669906516) (lf 139273) (lf 139273)) (lf 12282282134) (lf 68725718605853) (lf 3227943)) (node (lf 10404368998033204142098) (lf 105015844126878) (lf 811043) (lf 3408231)) (node (lf 99517413499043) (lf 12175256455500821782594) (lf 132507057873069) (lf 16643981317))) (node (node (node (lf 1351813) (lf 126455112319016) (lf 1351813) (lf 1351813)) (lf 12819226795) (lf 990910679573102740) (lf 901182)) (node (node (lf 84672462880915) (lf 138553901154406) (lf 84672462880915) (lf 84672462880915)) (lf 3557105689) (lf 123709890928797) (lf 3359035)) (node (lf 12684861595) (lf 5704818755) (lf 131407277777063) (lf 3482023)) (node (lf 127005875314855) (lf 13758980293) (lf 7449927727) (lf 12483354682))) (node (node (node (lf 368657) (lf 102266795671606) (lf 368657) (lf 368657)) (lf 132503030833321) (lf 16711885001) (lf 3227907)) (node (lf 117110136283283) (lf 4094124077) (lf 15101321435) (lf 3457353)) (node (lf 12819095707) (lf 12027628456416746422278) (lf 132506789159081) (lf 3219847)) (node (lf 1044931881915957412) (lf 14027448519) (lf 1657386792661942320) (lf 10200743953))) (node (node (node (lf 385041) (lf 131953878499386) (lf 385041) (lf 385041)) (lf 33538661834773) (lf 51133398278171) (lf 3326221)) (node (lf 12282224791) (lf 139100905971869) (lf 123710025212113) (lf 3391835)) (node (lf 3422855203) (lf 128106595147973) (lf 1941613) (lf 12080685108)) (node (lf 837765199746654370) (lf 62128917192777) (lf 811059) (lf 15033171985)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 3288719403) (lf 1531274456545771588) (lf 208915598770268)) (node (node (lf 1187977) (lf 128657491050586) (lf 1187977) (lf 1187977)) (lf 3691421737) (lf 68725987057741) (lf 3195179)) (node (lf 981886983952629915) (lf 499745) (lf 7315431461) (lf 3539303)) (node (lf 810742502202318980) (lf 981897982156300482) (lf 1135039063399415980) (lf 139271))) (node (node (node (lf 581639) (lf 138549740404776) (lf 581639) (lf 581639)) (lf 16040583343) (lf 14899937478) (lf 7382745150)) (node (node (lf 46730922074131) (lf 136355548954736) (lf 46730922074131) (lf 46730922074131)) (lf 991273) (lf 139103053717661) (lf 3522875)) (node (lf 12684861589) (lf 5704884293) (lf 130857454854310) (lf 3424627)) (node (lf 127005875364007) (lf 8707854109071898132676) (lf 132507192058031) (lf 14630838362))) (node (node (node (lf 630829) (lf 123157516910646) (lf 630829) (lf 630829)) (lf 3959857203) (lf 136904298930389) (lf 3449251)) (node (lf 117110136348821) (lf 68723570860085) (lf 15101321375) (lf 3342667)) (node (lf 53328528793625) (lf 15503794375) (lf 1080992019110232232) (lf 3441021)) (node (lf 1044931881915941000) (lf 16040714443) (lf 141303419347177) (lf 12080021521))) (node (node (node (lf 9961593105864873607174) (lf 119860189937736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 12765561280206010400794) (lf 3260687)) (node (lf 119307817394327) (lf 4228341815) (lf 123709890961617) (lf 3375457)) (node (lf 11208532131) (lf 128107132035269) (lf 8389501035) (lf 12483338298)) (node (lf 3020251173) (lf 132506252353743) (lf 3080313) (lf 15704342545)))) (node (node (node (node (lf 1597603) (lf 138548666662936) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 1531274456545656852) (lf 17249050861)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 450585) (lf 105180088500219139439820828) (lf 3522861)) (node (lf 6241361947) (lf 5570617411) (lf 1603340847549022244) (lf 3457387)) (node (lf 56628540153895) (lf 5167996997) (lf 7584211051) (lf 10201653272))) (node (node (node (lf 1630343) (lf 116560312827956) (lf 1630343) (lf 1630343)) (lf 7583703087) (lf 14899789974) (lf 141303956250849)) (node (lf 46732801155093) (lf 11584834534455804051498) (lf 9298167940976408625308) (lf 3547567)) (node (lf 4228112411) (lf 117111747322053) (lf 136905372803303) (lf 3252619)) (node (lf 8486322024707295297670) (lf 6376005711) (lf 1080995317913796782) (lf 15436144742))) (node (node (node (lf 1679505) (lf 136351656640566) (lf 1679505) (lf 1679505)) (lf 3959840803) (lf 136903762026649) (lf 3383707)) (node (lf 1237015) (lf 8389107757) (lf 1843297) (lf 3342673)) (node (lf 6509830173) (lf 8486430125394151096454) (lf 61030211084331) (lf 3383707)) (node (lf 58827831861283) (lf 8781650092566125297862) (lf 141303419314353) (lf 12482723857))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 1810525) (lf 3277077)) (node (lf 972865490711134344) (lf 516127) (lf 8302034753247350751392) (lf 3514795)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 7584194637) (lf 14630821978)) (node (lf 7315267629) (lf 8855378520966094717072) (lf 17181909208) (lf 16643981329)))) (node (node (node (node (lf 303109) (lf 109962437656616) (lf 303109) (lf 303109)) (lf 11879702695) (lf 990910679573102740) (lf 141304224522429)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 8120623129) (lf 139103053766869) (lf 3391797)) (node (lf 6241624093) (lf 111063963566275) (lf 1612349146651181126) (lf 3375473)) (node (lf 100616656707747) (lf 6241755205) (lf 7449960551) (lf 12080701492))) (node (node (node (lf 6198790635083801870468) (lf 128654940913716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7583703081) (lf 14564368537) (lf 3162371)) (node (lf 99516071190675) (lf 11584834533905444192282) (lf 6510338079) (lf 3227975)) (node (lf 10805829783) (lf 954875284611965060) (lf 136904835915945) (lf 3449251)) (node (lf 128104447402149) (lf 6375989319) (lf 1974385) (lf 16643981319))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 4094074931) (lf 136903761928345) (lf 3195149)) (node (lf 10671562903) (lf 103916399665325) (lf 1585320401457348640) (lf 3473749)) (node (lf 1008894837821505680) (lf 1477220814650114056) (lf 13355938164705535475754) (lf 10201636888)) (node (lf 102815948431523) (lf 62128917192783) (lf 9445818464107209818288) (lf 14227767313))) (node (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 11437260579116744491030) (lf 51133398294605) (lf 3490077)) (node (lf 50031738724379) (lf 105015911309487) (lf 9445746396616225063072) (lf 3457381)) (node (lf 3557138469) (lf 1663051) (lf 8389501005) (lf 15436128358)) (node (lf 90673421238059478307651620) (lf 5704933443) (lf 2072795) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x108a45ac2af1035 0x61413a48b7819a 0x22ee06384229173 0x1d3a45ec0e10865) (w 0x230630788bf8c9e 0x19aa461c66b00dd 0x1403786430e8e 0x231e1968870918b)) (q (w 0x1842464c34f085d 0x23362ba88cb85aa 0x1b42467c2f90c4d 0x1ce42f748d18e8a) (w 0x234433448d38cae 0x1a8e3ab86a291a3 0x14431f87450cb9 0x2e446bc00511ab))) (q (q (w 0x18fe31f800491b3 0x197a46dc5950a41 0x19ac32fc0510c8a 0x140bf88d491bb) (w 0x237e32b86d891ab 0x1bfa463c8c710fd 0x238e28888e18ca2 0x1c2a472c0a90821)) (q (w 0x1d3439d470b8e4e 0x8bc04148e78df6 0x1c463ab871091d3 0x23ae281856f0ab9) (w 0x23b628185690abd 0x1ae21e9c3d311d1 0x76235cc6cb0e8a 0x10f421848e9841e)))) (q (q (q (w 0x190c282800491df 0xff42f546458c8a 0x23ce280851291e3 0x1c1247ac32d0a29) (w 0x18dc2f948f78eae 0x110c47dc53711f3 0x23fe21d843291fb 0x14ca35fc7370d7d)) (q (w 0x194c3644901869e 0x240e1a788fe8d93 0x1a1a353c6570d4d 0x140428a46878e6e) (w 0x241e1a2851e920b 0x1c8a484c47b0c25 0x1ce2485c73d0e7e 0x243e28f890d91ee))) (q (q (w 0x1b6a488c5990c4d 0x1c9c36f49138e9a 0x245e20989158dfe 0x194c37049198a2a) (w 0x1b8625c86288ca7 0x18a248dc4d3086d 0x1934383491d8976 0x247e2cc86fb0a42)) (q (w 0xa1a490c4470be5 0x10f42fb4923834e 0x249e21e85f8924b 0x1cec494c74d0e95) (w 0x24b61a984369257 0x1072497c48b082d 0xb2c3094931866a 0xe2e1c5831e9267))))) (q (q (q (q (w 0x19ac33dc7470cf5 0x189a335c06f020e 0x17e249ac6290786 0x1d1433c49378a92) (w 0x24e6327873c8cf3 0x10d249dc3370839 0x150c2f9493d869e 0x25062c58062927f)) (q (w 0x1b0c4a1c74d0df5 0x251e2638430928b 0x1a7a4a4c4b90c49 0xee4312469f8e9a) (w 0x252e1a0851e8773 0x1bca4a6c5370be5 0x253e36e84e50c9e 0x137a4a8c22b0105))) (q (q (w 0xd3c29649538976 0x255e0d3852e92ab 0x256628085990a41 0x147a4adc5010a45) (w 0x257e2cc895d8a02 0x25024b0c8bf0db9 0x7c48245898b12 0x12f431649058042)) (q (w 0x245e48b88f49283 0x258e0a6822b060d 0x183a4b2c5a50c49 0xc641ab49678aea) (w 0x1b6c3a686f092d3 0x253e4a7841692d7 0x1df24a2c94506c5 0xb3c15c496d920a)))) (q (q (q (w 0x1bc325867292df 0x8400e892e8ce7 0xee61db83b8925f 0x18424b8c5570575) (w 0x25d616589738aea 0x1be24bbc53712d9 0xbcc314497991ee 0x25f622585f892f7)) (q (w 0x1b7c32886ff0a29 0x25fe17986268dff 0x1e024c0c9130e75 0xbb431449838ade) (w 0x261e2d6852c930b 0x2626266834d0869 0x19444c5c7410bdd 0x164c31346518d8e))) (q (q (w 0x1b1e39386c6931b 0x19344c7c73b0bdd 0x264e20986db1323 0x17ba4cac19f050d) (w 0x14ec2f1499791ce 0x266e2c986249333 0x10ca4cec34f0865 0x179447a499f887e)) (q (w 0x1fa422184fc9343 0xcf24d1c091012a 0x110c43849a58756 0x16bc0d849a7888e) (w 0x5c1a9852d0a66 0x16b407380829353 0x26a429684370b5e 0xd544c349a986a6)))))) (q (q (q (q (q (w 0x16bc0d5852e930f 0x26b60d381cc9357 0xcf24d7c16f04e9 0x1b2a4d8c31b074e) (w 0xbc431546cb8e8a 0x19c4375871c9367 0x103a2d4c06f0b52 0xcb4288871d922a)) (q (w 0x26d64c8874a922b 0x230437e49b78c1e 0xcb44ddc5111373 0x26fe16a8612937b) (w 0x27063a986530821 0x18fa4e1c56f0c1d 0xcb4288463f8c82 0x271605b84108c83))) (q (q (w 0x1424e3c8c10e79 0x69c145465d8cba 0x272e2a0852c9393 0x24c0478547039d) (w 0x273e2cf8520939b 0x1c124e8c59f0fe1 0x6444e8852111a6 0x1f8421e87f9038a)) (q (w 0x14444e687dd065a 0x1fc42818093011e 0x177a469c6fb02ea 0x234c2b389cd8b7a) (w 0x254049807500e6 0x1c144e748d38a36 0x1fe42f787390cae 0x7140e781910be2)))) (q (q (q (w 0x27462818093011e 0x158c2af8399070d 0x1fc44e888d293a7 0x10f43f048d382ea) (w 0x274622387dd065a 0x1c1429081910389 0x1fe42f787390cae 0x24c047851113a2)) (q (w 0x15a42ca86fb02ea 0x1fc428188d30fea 0x275621c87e091a7 0x8540ec86490d25) (w 0x189c467866502ca 0x7e42c980510abe 0x184424885dd073e 0x1543fe85910c1e))) (q (q (w 0x254049808500ae 0x1d2c38985030eb6 0x1b3a324c7f10a1e 0x12ec34a83870c96) (w 0x76418a8397097a 0x233c0f78165042a 0x157c2ae86250c4e 0x177430b85e08c97)) (q (w 0x24c324864b0b26 0x143c3898503012a 0x11043ee46178fe2 0x1fa4324c9d5065a) (w 0x7240d387d50c2e 0x1fb4049808f0a76 0x1ba30bc17511a6 0x1a560ab864b91ba))))) (q (q (q (q (w 0x23761f385970b81 0x1cf432787230a1e 0xd3c1bb49d58bde 0xdde04a808f0a82) (w 0x1f72321c7470c85 0x19243f4837713aa 0xa2a1bbc3210fda 0xddc3fa464985da)) (q (w 0xdde46987f10c2e 0x14ec28885690fe9 0x15a428846178a06 0x73a4ebc50313ab) (w 0x24c04783770c2e 0x1fb437d81750fe2 0x14fc0e7437791a6 0x234c3f683770ff2))) (q (q (w 0xdde0ba8093011e 0x178c2ef85370b79 0x24c03a80730c62 0x15bc3084617812a) (w 0x2766054827491a7 0x15a43fe86170fe9 0x185e28885670ade 0x14dc4edc6310be9)) (q (w 0x140c4e8861693bb 0x144230bc6fb0fe2 0x27462818571065e 0x1f3430b82b30ff1) (w 0x100446b461786ee 0x105c209848d07fe 0xcb44e882750152 0x11143ee87e10fd2)))) (q (q (q (w 0x185c3e48449087e 0x1fc43c8875b010a 0x5ec37d86db02ea 0x1f340be87d102ee) (w 0x18d4310437786ee 0x1bee245860e8c2f 0xdda4efc32b0a21 0x23c0e749919322)) (q (w 0xf9c2e449e18126 0x27961f385c093c7 0x1fb245fc8bf0df9 0x151429f87f511b6) (w 0x23c0e281cf0322 0xbb431348db8126 0x104c46f872a93cf 0x234a46fc3fd11e2))) (q (q (w 0x5d413a49e9917e 0x112c15687c893d7 0x140c0ba88db0f9a 0x193438389910ff2) (w 0x144a1bbc7f106ee 0x147a327c64f0dfa 0x195435a48db8b3e 0x1ad6178891c8cab)) (q (w 0x18042ff87d90fca 0x140c28949918fd2 0x27be2cb862493db 0xbc431349f18fea) (w 0x14ca4fac59713e7 0x6b429a49f7835a 0x27ee4cb851293f3 0x23d24fec7f10a06))))))) (q (q (q (q (q (q (w 0x23c4d649ff932e 0xcb42074a018126 0x281611f85c29407 0x184a503c15909bd) (w 0x3dc3e44a098586 0x282e048808f0562 0x195e32b872b0bd5 0x12d2162c2c50571)) (q (w 0x15c02984b7098e 0x38407280d28e57 0x3da506c0530eba 0xbc43144a0f81c2) (w 0x12e430087d91423 0x17f43f8472b8e56 0x285639f87089427 0x137250bc5990c49))) (q (q (w 0x65c2904a1987ce 0x287622385f89437 0xd3c29e844706f5 0x288604a808f143f) (w 0x288e20788f70db1 0x280a512c5670a21 0x17da36dc64d0db6 0x5f44794a278896)) (q (w 0xdde1bb89fc9453 0x3da4cfc0e1133d 0x1f543e480e1087e 0x24404782990562) (w 0x2440478a0e93fb 0x28b631e85f29457 0x184c517c9290de1 0x11c426a4a3189be)))) (q (q (q (w 0x1c421e85f709d2 0x1caa519c72b00ea 0x1cae51987f913fa 0x10fc519c0cd01f1) (w 0xa4c14f87d10f92 0x1c7a14fc091011e 0x15d44e3471f8eae 0x19343a5860e938f)) (q (w 0x28d616786128c9b 0x24404784571465 0x1bd637b86f4946f 0x281a51cc59f0c49) (w 0x1cf42f74a3b8976 0x1cfc3798a3a947b 0x28ee3f487c9147a 0x28f623b86f3140d))) (q (q (w 0x284a51dc4771475 0x1fe2509c7f513de 0x12c421f8a3b087a 0x28ee3f2805300ae) (w 0x17ba487c90f0bdd 0x19b403749c7938e 0x17bc36d873a8cdb 0x28fe2b489ec8db7)) (q (w 0x1fe4520c2b10f91 0x13c44d18a43888a 0x13c63958a3b09ae 0x26062f78981081d) (w 0x14ba392c7270e49 0x27f43fc49a38342 0x11dc4e34a3b8c6e 0x13f451d87f50ffa))))) (q (q (q (q (w 0x12cc39580950122 0x2916278805300ae 0xa843e48a370fa1 0x1fb429f87cd055a) (w 0x10bc2fc834112be 0x1cfc3848a450ff2 0x1fd42ba860f0e9e 0x1ff425984fd1476)) (q (w 0x244029805708ee 0x1c26278872b012a 0x25344e64a3b8c32 0x254049807300ea) (w 0x17f430d87f113e2 0x1fa427887e50976 0x186e51d8709094a 0x167c2ef85830fe1))) (q (q (w 0x253604a80930b26 0x1f24070829f0fa9 0x17bc39e873f147a 0x1f9439584bb0862) (w 0x1c2425287e909e2 0x13f214fc61b0ff2 0xa7c25884b50c32 0x244029805709e2)) (q (w 0x139214fc72b012a 0xa7a258c3e702b2 0xcb41ae44b58bfe 0xcb420b44f187ce) (w 0x14042ba86408c37 0x1f2407087d48e13 0x1a9635b86a48e7b 0x1f624e6c6030fe1)))) (q (q (q (w 0x46426f49f18c0e 0xa7c49989f09477 0x11dc39d874d0e96 0x10ec464474b8ffa) (w 0x12d43a585ee93e3 0x1b1639f86c4896b 0x1d2e30383070505 0x1e4c1a98019035a)) (q (w 0x1d7603980710eba 0xd5c00b81b30e95 0x17e431e85450a86 0x1e4c03a875d0bee) (w 0x39421e807300e2 0x12dc21e88ef085e 0xa7c395805300ae 0xbaa3a5c4b50ff2))) (q (q (w 0xa8c3e882730c0e 0x28343e4805500a6 0x126422184311456 0x1fe414f872b0e96) (w 0x165c4e6474b896a 0x18dc17986270fea 0x14c02b84b709fa 0x1d2c3ea80950122)) (q (w 0x1cac25a87f9053e 0x1f2414b87d48ebb 0x12d43fc874b146e 0xa343e8475d8eba) (w 0x1d2e3a587d50eba 0x15c21e8443096d 0x1d2c25a87f900a6 0x1bf2029c29f0bfe)))))) (q (q (q (q (q (w 0x193439044b58e7e 0x230436e464d8b82 0x1b7237ec32d081e 0x15d437e46dd8e7e) (w 0x1d2e11f85c88dfb 0x144237fc6ff081d 0xe423aec51f12f2 0x238c39847938636)) (q (w 0x19a63a286688fa3 0x230628085031141 0x23c2471c149086d 0x10823e8c32d0fa2) (w 0xcb437f48f1887a 0x24fe223893e92f3 0x25424e6c3fd1405 0x1cb42f54951806a))) (q (q (w 0x28362a285f48e5b 0x219248ac5011229 0x4bc0694a378596 0xc1a51ec27504e2) (w 0x12ac0314a45829a 0x12b40314a478952 0x28ec30944af895e 0x28ee3a786f30922)) (q (w 0xc0e182807d0605 0xc160a4814d11dd 0xae2524c1ad0515 0xa0a525c25505f2) (w 0x1842c74a4d834e 0x24a4390458d8b1a 0x293e2e186110b1f 0xc7a290c5010a41)))) (q (q (q (w 0x152450e438d871a 0x1c1638f870494a3 0x184238fc575149d 0x12e42174a538586) (w 0x295e2b5888294ab 0x1ba52cc4bb0c49 0x28e2468c3eb11a2 0x15244904a5b8976)) (q (w 0x297623d860e9243 0x294a52fc3410a59 0x1d1c35d4a538aea 0x190e32180048d77) (w 0x29861a08a550c49 0x21f2531c4430bed 0x15ac3084a6588f6 0x29a62f2851094cf))) (q (q (w 0x199602886eb0cc9 0x1ba535c4bf0c51 0xd541eb46698cd2 0x16142c3806294db) (w 0x1c4e3a687128b0f 0x10ba350c73f0d41 0x1c9c38b4a6f8882 0x1c9e01e837a8e2f)) (q (w 0xf2e2ed83cb0bc5 0x92a538c3550a69 0xa44d842018402 0x1e4e1d387929363) (w 0x6320c5c0270315 0xa419f418d804e 0xce60148338867f 0x6ca19ec0290679))))) (q (q (q (q (w 0xd40db41b3806a 0x6d601a81b4836f 0x63a0afc09102bd 0x24c125418f804e) (w 0x6c601a81b08497 0xf4a074c03301d1 0x7b447443d3806e 0x106018804083db)) (q (w 0x58201fc031007d 0x2440ae41618122 0x936049824c82bb 0x352124c0930491) (w 0x9406940d5804a 0x34601280d081a7 0xfe21fbc09507ed 0x2541fa43f9812a))) (q (q (w 0xfee04a83fa87eb 0xcea018c0310085 0xdc1ab40438052 0xa601489a48677) (w 0x25a21abc53f1401 0x112c51548e9806e 0x806049820092d3 0xfaa05dc01d0175)) (q (w 0x2341f643eb811a 0xee00d803a87db 0xcc21f4c08d07d1 0xbc1a443318042) (w 0xd1e01783468693 0x6020cdc02d0335 0x7405e4181803e 0x56e044815a817b)))) (q (q (q (w 0x26a2120c08b0481 0x14043ae49a58022 0x1f4628187d08ebb 0x142002c6470009) (w 0x198402846478cc6 0x14633380508cc3 0x1ba331c66f00dd 0x19fc090406f8ce2)) (q (w 0x7fe34b81fe8243 0x17aa12dc69b04b5 0x1cbc2f546678e62 0x19c639985ea8cdf) (w 0x4822f5c7350bd5 0x1adc35741218dee 0x7fe35b81fe8cff 0x1aa234bc7570dc9))) (q (q (w 0x1d34373469b8e9a 0x1abe3a6872c8d53 0x1a32337c73f0cdd 0x1d1c347468d8e8a) (w 0x1ade3a386cc8d1f 0x196a12dc74704b5 0x1cdc33a465b8e6e 0x1a1639b86848ceb)) (q (w 0x1b52002c7370009 0x1c6c32346cd8e36 0x198e38d86628c8f 0x142037c6eb00dd) (w 0xcc00c40518d62 0x1ee03d80188067 0x6201ac0350031 0x1dc00c4037806e)))))))) (q (q (q (q (q (q (q (w 0x1e603c801880ef 0x62358c7af0031 0x1e6c00c46d58f4e 0x1b9e3db80188dcb) (w 0x62375c7970031 0x1f0400c46f78f3e 0x1cb63d980188e37 0x62397c7c50031)) (q (w 0x1ef400c47318f46 0x3600680828033 0x20a007c00f0105 0xac01d40118022) (w 0x8c020403b810e 0xfe011803e8083 0x802018c0230061 0x1ddc3584083843a))) (q (q (w 0x8763b786d48403 0x1b9a358c7630dc9 0x1d7c37546d58efe 0x1b9e3b386f68dcb) (w 0x1cb2375c7890e35 0x1e3439746f78ef6 0x1cb63b587308e37 0x17e200cc7850031)) (q (w 0x1cc6229872f8a7a 0x9d413982090315 0xdc01a85348e67 0x1cde02f810a8e6b) (w 0x107239fc0e50509 0x200a3a2c4230262 0x1ffa3a3c2ad052a 0x1d1e3a3881b052e)))) (q (q (q (w 0xdd2018c08f0061 0x9413a43758666 0xbe4314474d804e 0x15d42b788a88eaf) (w 0x1dbe28185108ebf 0x14423bbc97b108d 0x1dfe460877b8ade 0x214a3c2c5950ab9)) (q (w 0x1e363ab885513de 0x273a3bbca110eed 0xcc21947978a12 0x6ac29a479b806e) (w 0x8a411681728f3f 0x1e8e2b788528453 0xf961f283df0c95 0x1e9e1e483d106f5))) (q (q (w 0x1ebe44e847b1125 0x1ece40c82931035 0x1ecc14e82a91061 0xabc1528818853b) (w 0x1ede28088808f67 0x1ef6244832f081d 0x22623e0c5fd111d 0x93c35747c58bfa)) (q (w 0x3400782009353 0x17da3f2c7e50022 0x22427149cf88be 0x14f42f94a01811a) (w 0xd82539c4531457 0x115c2fb4a7587ce 0x29e62fe88aa94ef 0x29ee17e82fb0c95))))) (q (q (q (q (w 0x104211ac2350b8d 0x21d253ec0b708f2 0xa1253fc8a907ce 0xf8426e4a8181c2) (w 0x2a1607084309507 0x1ed43254a87887e 0x10f42f94a898fd6 0x1afc18983489517)) (q (w 0xe4336836106c6 0x101620280048693 0x208a546c6b51071 0x11e45014a8f8d6a) (w 0x28644094a9187fa 0x2a562448a829527 0x2a5e1ff84010c7d 0x12ec1538a271015))) (q (q (w 0x2a6650884bb1126 0x102e2f2840b0a29 0x122624684890cbd 0x2a6654782a91531) (w 0x2a6e44b85991135 0x2a6454ec2a11049 0x2a7e2d5852c9533 0x2a3654c8a8d1075)) (q (w 0x19ae08982170cd5 0x2a6628185710abd 0xd2550c03906c5 0x28aa551c011001a) (w 0xcb428c4aa5888e 0x1f544b487c8954f 0x2aae1dc84dc9553 0xc961ff8325081d)))) (q (q (q (w 0x1974244832f082d 0x103a556c6691186 0x22aa4d0c32d1342 0xcb42094aaf8a06) (w 0x6b41aa8aa29563 0x2676224899c9567 0x6b421b84d11545 0x3844ce4ab59566)) (q (w 0x2ae62ff8a8c956f 0x79a55dc2a1105d 0x1004321417182e2 0xa9c40b41e787fe) (w 0x2ae655c8aba957b 0x2aee44d85971131 0x131633986ed0989 0x190a322c5070c89))) (q (q (w 0x23d2192c65d064a 0x14e44aa46ed8a02 0x2b06196835e957f 0x20fa1aec34106b9) (w 0x17fc4224ac38a06 0x230a546ca8d1572 0x2aaa192c669064a 0x180c44c4aab897a)) (q (w 0x100405984109573 0x2b1e2258a84958b 0x79a564c0b904d9 0x2e4136841102ca) (w 0x198c461867d020e 0x2b1415087cb0f32 0x1a8436e8463125e 0xadc10b82b90e9e)))))) (q (q (q (q (q (w 0x189c167824f0d4e 0x1d2431484bd097e 0xbc454e848b146a 0x19f408340b9951a) (w 0x212c5638808951b 0x15662ac81da953b 0x138a565c4b9150d 0x167c4524acd87b6)) (q (w 0x2b4645f8610959f 0x137a541c48f1505 0x2052569c7530dea 0x1baa56ac8571596) (w 0x2b2c3ff46eb801e 0x20b2565c29d0556 0x1ac2565cacb124a 0x2b2c31446b1801e))) (q (q (w 0x2e417882a11042 0x125c32386e88173 0x1ba609680f8892f 0x2992547ca8f1049) (w 0xa845474a658916 0xabc40c40b98172 0x18a425c8ac6951f 0x2b2e400884305e2)) (q (w 0x2b2c56bc2951061 0x20641568a8f1032 0x2b2e2c08610951f 0x2e45474ad985a2) (w 0xbf417d88c28173 0x8d62ce8234951f 0x2b6e15085ff105d 0x12ec56ec2a11045)))) (q (q (q (w 0x209256dcadb1422 0x2b6e56d889d0552 0xbc0158a750f51 0x49405180d094eb) (w 0x2b860d4828295bf 0x1a02571c1af0a69 0xe41af46818cc6 0x2b9e07f846c95cb)) (q (w 0x15b61f1856d0b81 0x18ea23ec47d15cd 0x2b6e05c8adb0c16 0x17c30183cd0721) (w 0x2b7c068831908ea 0x2b7e21e88f1083a 0x2b9e18c83670671 0x1bba574c14f0c95))) (q (q (w 0x111c4644aeb8d2e 0x38422580f695db 0x1cbe22f872e95df 0x25ca578c53d12a9) (w 0x2341f24973859e 0x23c40508ade87cb 0x2b1c40d4adf91de 0x12e4151828d0ffe)) (q (w 0x2b6c15082f10c52 0x5b60b6855895b7 0x10820adc68102b5 0x10ec20e4559887e) (w 0x55c08e84de8d03 0x2bd61fe840e95e7 0x20e232dc65b0cc1 0x20ec50884bb0bfe))))) (q (q (q (q (w 0xe9c19c4af795b6 0x2bdc42243a78636 0x96415c4af795b6 0x182c31d80b895f3) (w 0x15f430840b995ee 0x2a0c32e4af785a2 0x2ba257dc6f31476 0x286454184e30922)) (q (w 0xb4c3094ae987ce 0x14dc2fc4afd8922 0x20045638ad695ff 0x2e450884b9055a) (w 0x232205ccadb1032 0x111454248c98882 0x93c1668ac895b7 0x2b2602886d6859b))) (q (q (w 0x1082580c5970c4d 0x25427e4b03894a 0x1c842e04b058122 0x25439584fe960f) (w 0x275a395cb050122 0x167431349d7865a 0x22c2e34b0585f6 0x23843334b09811a)) (q (w 0x133c2668aa28ccf 0x2c3636883e89617 0x2c3e15087b31059 0x18944f785991141) (w 0x28fe0be8a3e9623 0x1082558c0b71561 0x18cc2fb4b138932 0x194e3298670962b)))) (q (q (q (w 0x110c58a46718826 0x2c3c150882f162f 0x19fc3aa4b0f8172 0x1d2434b846a9633) (w 0x2c7623b8a349637 0x76a58fc5751055 0x2f2590c16503de 0x9b404b81130546)) (q (w 0x1bc33b86931642 0xadc15c81390cc6 0x1d3c3a486a10d4e 0x189c49a859712e6) (w 0xb3c1278629160a 0x19ba591c7990f96 0x2cc08383fd0c8a 0x1a4c590826d059a))) (q (q (w 0x198c03788c30cfa 0x1a9c15b82b90272 0x25cc3a787490d42 0x2c1431389350b2e) (w 0xb3c1278b230c52 0xbc43cc87610f96 0xb3658782a11056 0x11b2350c0a101a1)) (q (w 0x13043124b0f87fa 0x21c1b187da9647 0xf444744b25811a 0x14ba594c433164f) (w 0x180c4494b2b8b56 0x2cbe2608964965b 0x2cc600780110065 0x230a340c3370d01))))))) (q (q (q (q (q (q (w 0x170a599c3bf0276 0x86410889590e0a 0x197a108c5990aea 0x844599811f03ea) (w 0x1d44313860f0c22 0xf8c1ad851111c2 0x14042ba85c10b86 0x10720fac02f0b32)) (q (w 0x197c599435b8872 0xcac08f82110e0b 0x183c308862703f2 0x24a44798511120a) (w 0x15d43918721096a 0xcae01785990a02 0x1d4431383090c21 0x170c0fa890511c2))) (q (q (w 0x7d62cc85750656 0x1fdc195c43d085d 0x24e438487df0bde 0x7d45848723096a) (w 0x18941a085990972 0xc4c1a341f58b32 0x13641f44709877e 0x23843a8860f0736)) (q (w 0x1b4436087090a22 0x2c242e086690ce6 0x84409d85010aea 0xefc0fa802f0c4e) (w 0x1c121cdc5990c4a 0xa0c3e946c1805e 0xcc4200866f04fa 0x58c17686bb0c86)))) (q (q (q (w 0xd1a13ec39f0322 0x7e4360827d0d7a 0x1844189839f023e 0x144448289590c1e) (w 0x12d450a892911e6 0xefc1cd87230e42 0x14042ba802f03ea 0x166431382110c4a)) (q (w 0x184418485c283eb 0x1c1c50a89290e46 0x166431381f50a3e 0x1aba0fac5750a02) (w 0x2b2a108c50704a2 0x5e446a427d85b6 0x3c00686f685b7 0x199c28843098fd2))) (q (q (w 0xcc61cb83308627 0x1c821cdc14302b9 0x1aee50286679286 0x1af628185970a22) (w 0x84e109816903b1 0x14045148197123d 0x1d3c25a85108def 0x1c261fe8a7c8e0b)) (q (w 0x235617282e700c5 0x27b248fc0cd04e5 0x10e4210417f82fe 0x160416b86149273) (w 0x27b60a1815e8c2b 0x235a565c6570e91 0x137a59ac32f064e 0x4fc0af4b3792d6))))) (q (q (q (q (w 0x13da59cc0f901ea 0x278a59dc4fb0be2 0x17942094b3d8e4a 0x1414283863e967f) (w 0x14cc2d781b09683 0x1a0c0c041b18a5a 0x142c2074683952e 0x2afa285c9130d5e)) (q (w 0x142c3074b438b56 0x26d4308450b9252 0x166c25e8624968b 0x25062cd8940968f) (w 0x1ce2535c2fd14d5 0x26d43094b498cae 0x2d3618a83869697 0x19a25a7c39f0c1d))) (q (q (w 0xa343b54b518b42 0x2d4e29f85f88ed7 0xea5aac3bf0a3d 0x10fc211465b8cb6) (w 0x2d662458a3496af 0x2d6e11f83e70b8d 0x2d761fe84810821 0x1d9a5afc4810c25)) (q (w 0x103a3b5c76b0e9a 0x2cfc3204b61864e 0xedc1f54b63865a 0xed41f64b6589ca) (w 0x8fc16a8a4e876b 0x2da611581b296cf 0x2dae0708445128d 0x1d9a5b6c2210495)))) (q (q (q (w 0x7123b3c2a504ea 0x2dbe0d38a4d16da 0x1d9e01280270ecd 0x3d40a0845d02bd) (w 0x1daa5b8c28101e2 0x15145b64b739502 0x8c01381c50396 0xa843b18b7100b6)) (q (w 0x1dac02c80250046 0x1c005874d0dce 0x1d9c3c48b730012 0x8c15186e48047) (w 0x24003874d0dce 0xbdc32540078016 0x2e2d88a708013 0x189a011c9291411))) (q (q (w 0x7d400c40258b3e 0x1661788024804f 0x16e16c84870c25 0x2a1421b84490675) (w 0x134c21846e781c2 0x1d8e29d89568e9b 0x1d9e2c082d70c21 0xe455083b506bd)) (q (w 0x1e2625289388ed7 0xb6a504c5450bf5 0x1aca16dc32f064e 0x1cd436a46b3967a) (w 0x29c600385930b32 0x92a59ec1270215 0x2d242f74b71840a 0x2dce1d683389693)))))) (q (q (q (q (q (w 0x1622031c00700c5 0x1c51e4589800e 0x161e0038586947b 0x12ba523c007148d) (w 0x1c39a44af800e 0xde00380368e6b 0xd23cdc0070f35 0x1c03d4035800e)) (q (w 0xce003803280f7 0x1e203bc00700ed 0x1c55a4079800e 0x2a8e0038aa2956b) (w 0x2cc2559c0071565 0x1c5854b31800e 0x1e00388d49617 0x137a46ac23d0c95))) (q (q (w 0x1b925bac157091a 0x1f240078011001a 0x8400f85188dcb 0x2de624c893896ef) (w 0x158415d867f0e31 0x1c66281857303a6 0x3c00680110e59 0x4643254b7b8faa)) (q (w 0x2a0c26e84df07b6 0xf6e2bf89de8233 0x277e29d81a50a5d 0x137409b821b11a1) (w 0xcb458786291556 0x260435486f5065e 0x17bc39d874314b2 0x48c08548d18976)))) (q (q (q (w 0x48e23a8607027a 0x1072201c4030809 0xb840314405887a 0x2a0e13882e185be) (w 0xa125bec01501a5 0x15725bfc28716d2 0xb2c4234b818ad2 0x2e1606684209707)) (q (w 0x1caa5c3c5670bb9 0x122c4de4b898886 0x170433385109717 0x1ff25c6c3e7065a) (w 0x183a5c7c63303ea 0x15d44dd4b918902 0x2b2656483ea9727 0x144a5cac57f0c1d))) (q (q (w 0x239c28a4b978ade 0x53c26f48e78bde 0x9d40508a3c829f 0x2e6e2b489fa9733) (w 0x2e7617a82f716a1 0xa6450582b10e79 0x282e24d829e8e7b 0x2e7e15884450f91)) (q (w 0x1cae3958b891485 0x284c25c8b9f09ed 0x1fe40488a0b012a 0x282e39586350c66) (w 0xede1db83c30b81 0x1f72509c2cb0c21 0x2e3c3f68a210dfa 0x1ff45c486370fea))))) (q (q (q (q (w 0x1f9424083fd1416 0x1fe422184f7098e 0x1c403a80531482 0x1ff404a809100e6) (w 0x169c3134a0b9416 0x230a521c2f51443 0x1e4404282f505ee 0x2e3e176898c9713)) (q (w 0x13da46ac23711a9 0x117402980950dc2 0x1f52029c0911416 0x282c02982f312d2) (w 0x14c39e87f880a7 0x124c194840e80a7 0x124e24a86128653 0x1114029496985b2))) (q (q (w 0x126414f40539416 0x1f8214fc0530fc2 0x18dc3fc805313fa 0x18143f885970fea) (w 0x252427b472b8e56 0x1f8404a80910872 0x1cae395829f00a6 0x10e427b84b91421)) (q (w 0x1f6414f80950122 0x14e02987e10e56 0x17842ee85830c75 0xa7e02980950126) (w 0x26422c1c4bb12f5 0x180c3f2472b80a6 0x1c403980750b06 0x26463ea80530fd2)))) (q (q (q (w 0x15602a80570b22 0x177c3f685370c75 0x24c2c9859f0bba 0x1fd43138053012a) (w 0xbcc4c887f11602 0x15639580550faa 0x16643fa86311299 0x1cae0b7818a80af)) (q (w 0x1f56161817504e1 0x15bc28188d30a26 0x181c52c87e48fe3 0x1fa4039807100ea) (w 0x189c17887d900a6 0xa7c2b3837680e3 0x1fe404a80930bba 0x1d62248a4080e7))) (q (q (w 0x12fc14fc2f70c51 0x1f6625e8acc86ef 0x1f323f2c2b10ff1 0x1fd4039853b055e) (w 0x1fe403885930b3a 0x23c05480f080e7 0x7ec556408f8122 0x18a449a88f5097e)) (q (w 0x105c209848d0bca 0x2143ad808f16c6 0x1cec48989430f22 0xcb402987e90bde) (w 0x23c1768284811f 0x38421f87e100e6 0x1d43ee87e50f92 0x1fe439e87f900aa))))))))) (q (q (q (q (q (q (q (q (w 0x2dd454a865e80e7 0x23c0fd86231712 0x1f743f089ff0c82 0x2143ad8449087e) (w 0x1c42d385a50a02 0x1d0c37a873b1286 0x1fe403987ed0bde 0x15407080530fd2)) (q (w 0x1fe452087f90e7a 0x1d6197898080e7 0x21653b85fd0c79 0x9ec03982ad1551) (w 0x1f82047c7cd00aa 0x238421e87510df6 0x159c0ba85130bf2 0x1ff42a285dd13c2))) (q (q (w 0x166428080570fea 0x1cc04783570fda 0x24c02a80710b26 0x14e02987e9012a) (w 0x34202aca69081d 0x8642904057802a 0x1ce2d380718c4e 0x9ca047c5031735)) (q (w 0x24e05480918586 0x256196848b1725 0xd5e009816f1479 0xa0a246c5750ded) (w 0x250c02a46f7833e 0x14045c540559226 0x1d6e16786108e7b 0x25923c8c0cd04e9)))) (q (q (q (w 0x4c5bf47c9897a 0xa1a3e6ca3d1732 0x11ec26e47dd81c2 0x54434a47e18976) (w 0x1f964f382828d2b 0x25423f4c00f1545 0x69c45247ed80a6 0x52c14547f5905a)) (q (w 0x4400787348ff3 0x1b523fec053001a 0x14c007800d0022 0x5c611281708dab) (w 0xcc20b6c1f102d9 0xbc59941f1862a 0xcc62d789de862b 0x2e0246dc50911b5))) (q (q (w 0x1df4544494d8a06 0xb3612e82cc92a3 0x26f216dc01f05b5 0x2042db49918a02) (w 0x15cc0bf45b58b6a 0x16de2aa877e82ff 0x209a35ec5690d79 0x14c3f4477f8542)) (q (w 0x26f607384308fd3 0xf4a4efc22d0fd1 0xa8c40b43d38292 0x44006871a93c3) (w 0x3d238dc053001e 0x57c0b08129007a 0x27f60d1828282c3 0x27160ac8b371389))))) (q (q (q (q (w 0x23661ff817911b1 0x1404505c32d1725 0x21fc240888a9483 0xa8c4074a6594ca) (w 0x14042884a69907a 0x14c0068b309513 0x20c414b88009547 0x2ab6052810a9553)) (q (w 0x12da566c57510cd 0xa8440d44b780ba 0x218c24688469667 0x183a246c867103a) (w 0x140c3bd4b639596 0x86c1de85a88ef7 0x1a5c314862508d6 0x2e061e887ec8b53))) (q (q (w 0x11f416984db0241 0x7b41c381030162 0x1a3c35b81e70c86 0xf7c10783e51186) (w 0x170c193816503de 0x2e4c4e885130b82 0x12d43a9856f0a06 0x1d2434b87250e9e)) (q (w 0x1d4438b88ed11d6 0x14ba0f6c48b1386 0xcb43ae420f835e 0xf96221842e87bf) (w 0x26ea23ec34111b5 0x2bd226dc5030916 0x7d442045c38dba 0x26ee2f286fc91db)))) (q (q (q (w 0x2e2e1968b899726 0x9fe17c825504fd 0x732071c0e300ed 0x167c41f4b9b8466) (w 0x2e861a6842e973f 0x19025d1c12902b9 0x5145564ba58a02 0xff42cc88d0955b)) (q (w 0xa2a468ca5908f2 0x15044804ba781ca 0x2ea629f852e9203 0xc761e6831d071d) (w 0x3c00680110439 0x129c031438f80a6 0x3a25d5c0530946 0x2ebe2188bad8142))) (q (q (w 0xa1c29983d30a5d 0x4435843d380a6 0x122c4e146b180a6 0x13745798ac89763) (w 0x834105827895e7 0x83609982ea8417 0x14c1704bb38412 0x24fe31b893e85c3)) (q (w 0x1baa5dac56f1321 0x2e5a375c0530022 0x4ac48f4b978a06 0x128424e8062976f) (w 0x14c031449d80a6 0x106029804080c7 0x162201fc053007d 0x14c4d244a180a6)))))) (q (q (q (q (q (w 0x161e02985868b13 0x12ba4d2c053148d 0x14c00844af80a6 0x36029800c8023) (w 0x2ad2007c053001d 0x14c5594a4780a6 0x2ad60298b309567 0x1a585c0531615)) (q (w 0x14c541400780a6 0xa7613a829c80a7 0x13e2541c3810c95 0x79400745d58baa) (w 0x2cc60c2827083cb 0x235a5dcc1030c89 0x95c12c82d305a2 0xa0a46bc2bf0576))) (q (q (w 0xe6c27a4bbb835e 0xac4408439b89fe 0xac414c8802977b 0x152422985f8977f) (w 0x17dc22f854e9783 0x12042374bc38bea 0x2d462d18b50978b 0x1082495c92b1265)) (q (w 0x29725e3c4511756 0x1740c54bc99252 0x13da51eca3d01a6 0x2f2e02f812907ee) (w 0x7340e582030495 0xd7c1da8362979b 0x6bc5598436876b 0x2f3e095815c9567)))) (q (q (q (w 0x1982527c23f149d 0x16bc5514bd18d0a 0x16c45514bd38b5a 0x2a8c1434bd58b66) (w 0x2f66072843697af 0xdd25edc2210bbd 0xdd64f8843b0792 0x3a5eec3530a69)) (q (w 0x2f7e29a85ad0b5e 0xa225f0c353006d 0x10b41454be381ba 0x2f9e0d3890097cb) (w 0x13ae27584e90839 0xae221dc43b1741 0x6bc5d34b199632 0x15a435d4ba7801a))) (q (q (w 0x15ac5b346bb947e 0x2d5e0668b56947f 0x196e0ab81590cb5 0x1c5b3c18904f1) (w 0x33421083ab095e 0x2e125f4c43f16ae 0x96432b4beb887e 0x2fbe1d483f697db)) (q (w 0x2b1420b88d9081d 0x120444648d991ea 0x2e8c27b4ac5914e 0x11341f98b1317e3) (w 0xa644184bf38932 0x27bc4564bf59086 0x28e44544bf79162 0x2b3c4554bf99146))))) (q (q (q (q (w 0x22ac01288a4959f 0x2ff6370847497f7 0x2045ffc07f060d 0x10ba601c6071803) (w 0x352602c37106ce 0x301e07a80f70252 0xcaa4b7c24f12dd 0x4940854adf95be)) (q (w 0x302e0fa88669813 0x51c23a4c0d90c6 0x12e44c24c0f829a 0x304e08584751823) (w 0x26c4607805f0026 0x210a607c017067a 0x15a44584c158542 0x303a60bc75f115a))) (q (q (w 0x12d45cb4c0f8c0e 0x251601c89449833 0x4c19c805f1825 0x300c3c9807d002e) (w 0x11d460484209827 0x4c60187931822 0x303c03e8c1306e2 0x304e31e85f6981f)) (q (w 0x1e4a607c603181d 0x5340a384750c06 0x306c607800e9837 0x10a601c6071806) (w 0xbaa607c3670632 0xcfa60ec05f00c2 0x1cda60fc36f0752 0x1cde021833f002a)))) (q (q (q (w 0x1b842174bfd97fa 0x308e0fa88ae9843 0x1f44d882ed17f9 0x30963af861097fb) (w 0x275645689d51161 0xbb45fe83711841 0x28c6044bfd981e 0x26c452284749813)) (q (w 0x51c1834c2197fa 0x215a5fecbfd1842 0x2ff2610c2a5051a 0xea41fa4bfd8c0e) (w 0x30845fa4c2786de 0x177c2f8863a97eb 0x167c4534c27984e 0x10e46134c29915a))) (q (q (w 0x1084110822f0102 0x309e5fe807d1812 0x21a440e82a91065 0x1d445094c2b8172) (w 0xdc0528286985b 0x23c42a585350632 0x309c1b88c090606 0x1e4c23a8c090842)) (q (w 0x20403e822f0456 0x306a5fecbfd1806 0x30445fe4c0380fe 0xda5fecc03060e) (w 0x10bc55180e506a2 0x343cd4c038862 0x1082608c4d10022 0x2e7c41e4c1b9812))))))) (q (q (q (q (q (q (w 0x306e60d8474973f 0x2ff2601c4391805 0x167c3174bfd8bfe 0x2ff63038bfc984f) (w 0xa1a162c24f0589 0xa844224c2f9732 0x2ab423a4c31905e 0x218c2cc88669867)) (q (w 0x305660a882c986b 0x10ca2dcc5b90ff9 0x1ff6478843d0142 0x308e4598c231149) (w 0x27525fec60317f9 0x27564a189290c1e 0xcfc1b88c0f085d 0x1b845fe83ab067f))) (q (q (w 0x2e4c4574c3785da 0x305c4ea4c399166 0x1dba4eacc39131e 0x10642174997932e) (w 0x2ff41d58ae7186e 0x2f6e1178bda986f 0x2ff65fe8471186d 0x5240a380a700ed)) (q (w 0x30de11081c4828f 0x275261cc1491545 0x2a8440849d59182 0x150c19c4c3b90ea) (w 0x228c2cf88a8987b 0x16642cb88a0987f 0x27844224c3f987e 0x184c4e18a369883)))) (q (q (q (w 0x30b42f788689887 0x1e4a616c8e10e82 0x12640144c4580fe 0x31265568284988f) (w 0x17c1d383ab08ea 0x30aa625cc050672 0xbe45fd4c4d84e6 0x2efc627c86910ae)) (q (w 0x312c21f8c4d0a76 0x11d455684310836 0x10c02f83ab183a 0x2ff460283a70672) (w 0x313617888649897 0x2fee43482f117f5 0x21ac45380591159 0x314e178886a98a3))) (q (q (w 0x16dc3068a4b10c9 0x230428887a31886 0x11d402f8c489497 0x31561d383391893) (w 0x312262bc2f110c5 0x2fca624c33d1362 0x31c5c28123188a 0x31245f9c7b30842)) (q (w 0x14e42a384f717f6 0x311662a837106de 0x11d427b813d1835 0x1a6c5258c509893) (w 0x17bc39d89431252 0x11443a3853b17f6 0x11d41d480fb1892 0xc841d383390086))))) (q (q (q (q (w 0x7a41184a4b988e 0x4f4009800d036a 0x18423a812307ae 0x2fcc09ec33d1362) (w 0x13d45fd85cb0bae 0xdbc29c854709ee 0x3114525837106ce 0x6d65fe8c4b188e)) (q (w 0x7a642987a30edd 0x233a1ebc77b10c9 0x229c45688590b3e 0xdbc27a45cb90d6) (w 0x10b45ef45d786e2 0x2e9c3cd81ad1492 0xd23bdc4d109a6 0x10a45d3828b1492))) (q (q (w 0x1dec525c4d109a6 0x7a417c83d68ef7 0x21ac17c885883d3 0x1cec314894303d2) (w 0x1d5c42b43d78bde 0x1dec1eb8ba790d2 0xf5e19084b90aa2 0x10cc07289fd1569)) (q (w 0x10a426884d30676 0x7a4314477b850a 0x17bc39d89430b96 0xf5c29d877b189e) (w 0x229a1ebc4b90642 0x1894626859f0b6e 0x17bc39d89430c52 0x14e425c832117f6)))) (q (q (q (w 0x6d60da8bfd07ae 0x1cfc5518ae10f35 0xf5e26884d30866 0x6d20f4c94303d1) (w 0x302413b41b58bfe 0x10cc050879a8ef7 0x2fce179884697bf 0x9da0dac6030369)) (q (w 0x1840c58c45983a 0x312c0b78c449897 0x154c1b38535067a 0x134423a4c458a9a) (w 0x3012625cc09001e 0x1cd43cf8c4b09a6 0x312e1b389b10052 0x3114625801317bd))) (q (q (w 0x154c1b383710a9a 0x6b414e8c14988b 0xa7206ac73501aa 0x10cc0728c1517be) (w 0x17c1b880d50026 0x154c1b385350e56 0x311419e80610a9a 0x2524602855281ab)) (q (w 0x1e7a06ac0d50b26 0x2a8c2108bdf1336 0x134c26884b908e2 0xdc42a68c050866) (w 0x35606a855306ce 0x35214ec4c71891 0x15044ea40d5836a 0x153623b83ab0672)))))) (q (q (q (q (q (w 0x12e439acb1117f1 0xdc4607842f0f3f 0x9ca4cdc0430a82 0x10c420d8bf5183a) (w 0x266c62a8475155a 0x275619c805f074e 0x7a639d81e90c51 0x2e9c5df8b8517e9)) (q (w 0x2fe62a584b9149a 0x2fdc5d381e90bdd 0x275425c8bf91496 0x7a64cd83210a96) (w 0x5ca4eac1f510a9 0x32c031818303ba 0x2ad40ce83d7175a 0x134c2688bdf0142))) (q (q (w 0xcdc210842f11fe 0x266c0f4837106ce 0x676263842e8307 0x60a0eec18904e1) (w 0x2ff419080d50a9a 0x28d442040d5836a 0x3c013418390ce 0x9e006871b0daa)) (q (w 0x3520dac48b112d 0x28401940d58c06 0x153612a885683d3 0x1b564c9811d1301) (w 0x35238dcbd10301 0x28043f340d58bfe 0xae410a81da91ff 0x27bc43341db857a)))) (q (q (q (w 0x52c0a28474842b 0x2184245885c857b 0x294019499b90d6 0x2194166883e814b) (w 0x219c16688409497 0x1e3410a8864956b 0x218c3ad883c842b 0x31342cf8c568f1b)) (q (w 0x11445c24ba78c52 0x2f7e178885a97a3 0x2fde41482ad1021 0x2fe644b805910c1) (w 0x305616582d51065 0x184c16589bf1065 0x24ae49585ee988b 0x229a625c59913e5))) (q (q (w 0x122c44d41b5836a 0x6d44404c4f9162 0x209c150883c98ab 0x1236246883298b3) (w 0x315a619cc330861 0xf2460d4c5b9472 0x2fc260dc3f700fe 0x1e4c239807f078a)) (q (w 0x21942cc8a3e878b 0x207443188671066 0xb3456b88188f27 0x166446747938f26) (w 0x210441e8831147f 0x28fc42c4ad7859a 0x28fe43588a71162 0x1cae3958c1d04e1))))) (q (q (q (q (w 0x13da5f8c0610506 0x85209ec029027a 0x180c2da813d0972 0xcf45f88061049a) (w 0xdc46078c1f17fa 0x10c29e85490a86 0x150c1b88c1301aa 0x18a209ec0d50086)) (q (w 0x11d425c8a4b18b6 0x8563018285155a 0x8542dac7930b95 0xa45fe8603042b) (w 0x150c19e805f1362 0x354021853d0a92 0x2b5c2464029827a 0x25246244043947e))) (q (q (w 0xdbc3018c3f078a 0x113c5898c47170a 0x16d209ec0d50052 0xf1427b80ed050a) (w 0x2ff4301821508e6 0xa42278b13188e 0x3542a4813d06de 0x1e4570804281db)) (q (w 0x13dc26484cb004e 0x2ff407680c50252 0xa42278b13188e 0x4f406a854906de) (w 0xce41d4829c804f 0x113c6238027074e 0x17da013c0d50052 0x113c01380438c6e)))) (q (q (q (w 0x1dda013c0d50052 0x132c2dc80c59776 0x180c62484b90992 0x14dc1d383390752) (w 0x311c22780270a7a 0x9e06a802917fa 0x2164076c59912fd 0x17da09ec8a71162)) (q (w 0x307431e82730836 0xa7631e8924842b 0xcf601380d50052 0xcec21983d701d1) (w 0x31c61984d309a2 0x9ca1b7c91f0842 0xe9c60e836f0836 0x150c61e83ab00be))) (q (q (w 0x344070877686df 0x12e419d84330ffa 0x10f42108c3309a2 0xe9c02f83ab06de) (w 0x2ff419e8543187a 0x85219ec0d50052 0x85629e83390a6e 0x207441985970d75)) (q (w 0x180c05c8a4b156a 0xcf429b853f042a 0x17fc06a8029004e 0xa6039864a804f) (w 0x22ac06ac2af1051 0xcf64f485b6842b 0x9a1b7c48b1105 0x56440740278c0e)))))))) (q (q (q (q (q (q (q (w 0xf5e6278884878b 0x2152239c2f310a1 0x165c458448d85e6 0x132e17988528993) (w 0x16d6413859f1051 0x177a2dcc97b10a5 0x22d21e4c3c907aa 0xbcc42b47938532)) (q (w 0x140c2cb8b8c8ffb 0x18924a4c569116b 0x30b428849b1974e 0x314c62685030ade) (w 0x181c30183210dc2 0x2de439b46e18bfe 0x27a623a86071812 0x246a2eac5d509ed))) (q (q (w 0xc644f48a3f857a 0xdc437080270636 0xc6c37081230baa 0x1dea091c027002a) (w 0xa8c41f4371967a 0x16dc62045d59022 0x17bc39d89430baa 0x108421f827317f6)) (q (w 0xc8459e8c090e6e 0x17562ff8475147e 0x1740c583711855 0x175429d8a3f0216) (w 0x181c23a80150632 0x301418d80170c06 0x42e01386e10246 0x3a2091c5031159)))) (q (q (q (w 0xaf439b843f149a 0x152c2a98437085e 0x11d430380150632 0x1b840858c050636) (w 0x16e2085c02717fa 0x26c215ec6250b3e 0x42c30384b90a6e 0xdbc44c43718c06)) (q (w 0x222445a889e86df 0x212a21fc8ad10f6 0x422a9c84f0916 0x1cd22eac4d109a6) (w 0x3142a746e18a7e 0x14f43cf40c58dc2 0x3162ea84b9018a 0x10fe60b843f1161))) (q (q (w 0x180c0858bfd0189 0x3163038371004e 0x1cda1b8c3190655 0x181c1b88c05147e) (w 0xc6408580c508ea 0x11c4013c0270636 0x42e5088860818b 0x10ba18dc3c509bd)) (q (w 0x106406283ab15ce 0x2b9c1954371804e 0x21fc1f3886c878b 0x175616a88428833) (w 0x9c1d580c5067d 0x18425b402786e2 0xcfe2d38668818b 0x1baa1b8c4990839))))) (q (q (q (q (w 0xbfc00744b7801a 0x122c43846e18602 0x1cd643d86eb90da 0x11ca39bcc3f0c4d) (w 0x18a4312848d0b32 0xaa415988008ef7 0xb3c12782b68553 0x10dc1b584308f3f)) (q (w 0x1c8c50a88da86d7 0xca1dbc3b7077e 0x115445b40d981b2 0x27a61658a4e916b) (w 0x22a444c8a7f0b81 0x293e4f9885c947f 0x2ab6431859f10c9 0x2b5e15782b10ffd))) (q (q (w 0xd2e072834b006d 0x84a570c17d172d 0xe1c2ae85630ae6 0x13d212dc25b0006) (w 0x96a2b1c3f30882 0xd1a12dc6b70d1e 0x2a6218bc3bf062e 0x1abc12d804f03b2)) (q (w 0x1a3c35f89f3062e 0xb42cf83150cda 0x1c4c0c98197032a 0x13e012813b077e) (w 0x64e4a189290fe1 0x13c46d4195931e 0x17bc3a0870b0f2e 0x974460835908c6)))) (q (q (q (w 0x6543fd404f931e 0x13e2ff8a39009e 0x7e41cf811f0d81 0x234c46d8073004a) (w 0x1c2c5cb85b71386 0x1cec3a089431252 0x1d8441785ef032b 0x13c31285ff0f96)) (q (w 0x13e3d985510b3e 0x76212dc3bb1699 0x23ac2b085a30596 0x14434986cf04b6) (w 0x5dc1cf811f0cca 0x16dc4e188d303f2 0x250c4948713172e 0x7662b7877d0fd6))) (q (q (w 0x96e244815709c9 0x76418bc5ff114d 0x230423185ef0e76 0x18945ce862883b3) (w 0x5ec1cf811f0cba 0x2e5c2db89c311a6 0x1ed43f589431252 0x7644c783170efa)) (q (w 0x1442027c04f104e 0x2a020ecc32f0afe 0x25a4004431785da 0xc8451280268013) (w 0xdc62268370868f 0x85235fc48f1729 0xb74249404f809e 0xb41df84c4842b)))))) (q (q (q (q (q (w 0x188c09d85210a3e 0x14043a0870b00e6 0xbc01685228927 0x15fc5a78a88944b) (w 0x144254cc9291286 0x180c0274b138746 0x124416c8612809f 0x12fc461865f167b)) (q (w 0x2a640044b4f897a 0x1b441f54b799252 0x2e7657e8a7a972b 0x2d3a358c00d0d61) (w 0x2a64385876700e6 0x2e9e39d87411252 0x15fc0ec88bf0df5 0xc0417f84b6917f))) (q (q (w 0x2fc61f584dc896f 0x21a2004c2f50011 0x22942cf89f30c0e 0x13c5fdc6031156) (w 0x21ec5d28888809f 0x24cc42d4ba5914e 0x3016499886297fb 0x218a604c1390989)) (q (w 0x1db43d287d7174e 0x9f432e4c0f90c2 0x198c08a8a8c983f 0x188c2d382bf056e) (w 0x1a0c0b181650a42 0x105a331c5e90802 0x20fc47a832d04d6 0x270c30988751106)))) (q (q (q (w 0x9ae4a189131252 0x1964369803b0769 0xcb424a82ab0cbe 0x1fbc3c088751106) (w 0x1b5201dc56f0afe 0x24a4621465983ce 0x60412b82b6951b 0x23d434686851642)) (q (w 0x1974330849300e6 0x1e04450887510ca 0x1a6c2b7860d0fde 0x250c0ec87410e16) (w 0x21d20c0c4950e76 0x19043ed8873032a 0x1cec4a1818116ee 0x1f7c3b981948303))) (q (q (w 0x604249c8811106 0x23040dc873b151a 0x1964547460d84ba 0x8640b183bf0d82) (w 0x1f6c0ca88728cb3 0x1a162b78b770c82 0x22643bc87e70329 0x9f401d468d912e)) (q (w 0x122c43a883f0c82 0x183201dc26b0d0a 0x21d44ff864103f6 0x1cec4a184931182) (w 0x7e40c0426b89ae 0x9ac5cb88d31386 0x124c46081b909ae 0x97439d89291286))))) (q (q (q (q (w 0x22842c080288303 0x1bec49787ef0f72 0x12f425f8afd1762 0x244c0c08c0f0d1a) (w 0x7643a0870b1252 0x230439d89430926 0x250c49486c70076 0x16fc39d87410926)) (q (w 0x196201dc8c10372 0x27fc19689d10ae6 0x2e943cb88db004a 0x22b443d888910d6) (w 0x1e2c3e187fb114e 0x1d0401d89430e16 0x118c30385ef0e76 0x180c460804f0a8e))) (q (q (w 0x60624c835a8077 0x12f425f8afd0c95 0x2a6403981810d1a 0x1ee43c088a110ca) (w 0x1c2c39d89290fde 0xa9441f41818e82 0x219456c818084d7 0x250c3f8873b1252)) (q (w 0x1f5a0c0c73b1252 0x654012855f056a 0x24a446987130b3e 0x1cec4a1856f16ee) (w 0x604135856f0f1a 0x250c1a389290c0e 0x7720c0c8c10e76 0x6042f7419585be)))) (q (q (q (w 0x144a01dc03b0c06 0xbe4109857303de 0x1a1c4e981690336 0x4ec336868f0d6e) (w 0x8641df83150686 0x1c2c3cb88db004a 0x1cec3a089430e26 0x22b443d8c290bde)) (q (w 0xec3e187fb114e 0x13c2a381b908c6 0x189a01dc6031182 0x2bf45ce865d067e) (w 0x2362027c4bd097e 0x4ee19689431226 0x169c09d870700e1 0x9f410a865d0cd2))) (q (q (w 0x1b7446c40718a02 0x1c42c0874f096a 0x12fc45f848b0e7a 0x1c61968501097a) (w 0xf0c46b81390cc5 0x58c0b285210c46 0x233a09dc68307fe 0x4ec20741638b26)) (q (w 0x1b7450a86a711ea 0x13c3a78749096a 0x22fc245873d0b02 0x2fea027c32d0a02) (w 0x1794194403b8076 0x7e4308413b87b6 0x26c20c0c58113f6 0xee01d86030c0e))))))) (q (q (q (q (q (q (w 0x84e046808909c9 0x866430824f1075 0x34a01dc5ff0075 0x44184426b8026) (w 0xc261a0895a856b 0xc5654b8bed0c7d 0x11545c243298cba 0x22140fa8888867f)) (q (w 0x20144998816877f 0x13d41b4842e8927 0x4ac13943698882 0x312c43545218252) (w 0x11dc1b4460d9162 0x7d4433893306d3 0x17bc39d89290c1a 0xec31c8c230a96))) (q (q (w 0xda44e346598c0e 0x152c32c88a3114e 0xda601d86391846 0x2de231cc2a51001) (w 0x169c3f988b10302 0x140431286290b32 0x6064a189051252 0x22c21b4c4c706d1)) (q (w 0x25940c04659942e 0x226c2f7873b174e 0x7d43f987830f76 0x22040da89c68303) (w 0x18320dac8a3114e 0xefc0c0860d8c0e 0xec6118369036a 0xd1c45a88128303)))) (q (q (q (w 0x140439d89430562 0x21020dac5ef03ea 0x18340fa81b5054a 0x17042ce8b4e836b) (w 0x1d9c30784d9091e 0x1cec3a089290e4a 0x1ed43f585ef0aea 0xd1e44b88a70efa)) (q (w 0x12442ce82f712a1 0x18945a38629091e 0x1cec49487670c1e 0x225c1a385ef0aea) (w 0x6040da88a3114e 0xec611854b06d2 0x6063018c3e8077 0x18a0dac1f51135))) (q (q (w 0x82c24e434783ba 0xda6152883c8417 0x12764f9897f108d 0x71226cc50113f5) (w 0x21a2306c209040a 0x17a4208466393e6 0x23cc16d85108d0b 0x17fc01d42db8a02)) (q (w 0x1a3649988608077 0x1cd45fe478d89be 0x15bc509473590f6 0x1fc6621899b06de) (w 0xca245ac36f1159 0xae415b811302ca 0x105c2c085e907fe 0xcb447a873d081e))))) (q (q (q (q (w 0x7643a486a70dba 0x122c309874f096a 0x75c19243298a02 0x60e4b38182864b) (w 0x259a46bcacd0c1d 0x2b3246cc8a318aa 0x23ce30786130596 0x259e0a0814901ed)) (q (w 0x20f23c2c5090f09 0xe7c58949c78a02 0x8240938062873f 0x274e14c8852824f) (w 0x2a3644c81591021 0x2a3e42a82951055 0xb2c50982ef1631 0x167c44142ef84aa))) (q (q (w 0x2b362cf8874952f 0xc541ca86d107d9 0xa5441043159542 0xa5442943ed9096) (w 0x2b344f94b139052 0x2a5c4f94b1990b6 0x298c01d4b4790ba 0x218418a880c96f3)) (q (w 0x112c0b488250ef2 0x1e5c475855f0df6 0x1c443648751085e 0xd041a2834311ee) (w 0x1be438088e1005e 0x15bc2cf85b707be 0x31341944169865a 0x21943f78a371132)))) (q (q (q (w 0x25dc5128b1902d2 0x1fc43a784b5142a 0x2d1c46085450b7e 0x1f320b4c03b0a86) (w 0x314c0124315958e 0x2de40b48345915a 0x15bc19684da8b6f 0x22844408873114e)) (q (w 0xec2a185b7112e 0xbb414144db96f2 0x1c1c3cb80250322 0x249426d45b78326) (w 0x2a1c58944db8076 0x1d3c50a88db17ee 0x11dc19583411886 0x17c42a28169083a))) (q (q (w 0x173c013803b0c6e 0x203a0b4cc5109b6 0xcb444082ad116e 0xb2c150833d107a) (w 0x209c4508873114e 0x173c013816910c6 0x15142a184db0be2 0x65c13f41698076)) (q (w 0x2a40ba8916832f 0x136e196827304e2 0x5a22e7c45d0bed 0x5d44ec41698c06) (w 0x1bee4f488208be3 0x180c4568c531601 0x1cf444d48f79162 0x245e0fa83bf10ee)))))) (q (q (q (q (q (w 0x180c0fa80591151 0x21624bbc1691816 0x144c0ba8315032e 0x1c1c38789430d4a) (w 0x10bc06b834112ba 0x180c223836b182e 0x21ac01d854f105e 0x14040b488b10b32)) (q (w 0xf9421f419792ee 0x180c60b83df0682 0x16640cb854910f6 0xec4bb88b11112) (w 0x113c20e419782d2 0x9c14e83158932 0xa0a1b5c6030b1a 0x5a41b545138366))) (q (q (w 0x65e01d819706d7 0x10fa352c5991161 0x30c2387cc17122e 0x5a40cb8ab503ea) (w 0x5a4301870e832f 0x1c3e01d81970a92 0x1444442832d10ed 0x21ec35283de922f)) (q (w 0x30fc1ef49779112 0x25dc0fa888510ee 0xf943018341182e 0x65c2a481690e1e) (w 0x180c2c641978076 0x65a1b8c371004e 0x1bea0cbc03b06d6 0xa9c401436b94ae)))) (q (q (q (w 0x27a441343df851e 0x180c4508c3f0ad6 0x218c0b488a3114e 0x29ec31346fb832e) (w 0x170408f82d107ba 0x1c8419e8b930ada 0x15244398193065a 0x1ed43be88c10df6)) (q (w 0x30fc2b588810fd6 0x228c45386031142 0xec0cb886302d2 0xb342a48872823f) (w 0x299c3a784b513ae 0x180c45088a3059e 0x5a401d811f107a 0x65c453888110c6))) (q (q (w 0xf9c0c98b06823f 0x180c43988a1187e 0x15d401d86fb0a92 0x65c45381691146) (w 0xeb460d8c4885a3 0xc541b883a7004e 0x17021b8c499089e 0x21cc39283e70302)) (q (w 0xb343ad85490ea2 0xdc444b82d1107a 0x228c431803b0aea 0x5a40cb88a7023e) (w 0x65e2b48a04823f 0x47a168c653081d 0x3945bf411f8bfe 0xf762b4883e86e3))))) (q (q (q (q (w 0x1266280832d05a1 0x15b640482a3106d 0x216c5da860310c9 0x2842329c85d10d6) (w 0x1e5440387c700e2 0x1d3c36e892f0546 0x1c62b689e1188a 0x1c437dc2a31009)) (q (w 0x1c3e3018b4680e3 0xcec143822b17fd 0x545ec80e50e7e 0x25de139813101a6) (w 0x23962f488e504e5 0x2b343dc87ef0651 0x1b7449786030653 0x24cc4f9874f0b3e))) (q (q (w 0xbc438784770596 0x180c2e5470f888e 0x111c22589770e1e 0x28422e5c0c5041a) (w 0x1e743e781b9009e 0x2e441a88450eca 0x118c2e580710ada 0x194c225844708ee)) (q (w 0x47c2fc8477088e 0x25dc14b8850809f 0x834223844b101e 0x29a2038c5f9018a) (w 0x1c608f807112fa 0x8622b6cc090571 0x1b74353856d11ca 0xf0c3a787490b4e)))) (q (q (q (w 0x1a3416582f113e6 0x1f9c43f88610216 0x1c4027889f0f62 0x314106847708c6) (w 0x28c09280d2809f 0x9d460e812680e3 0xca2038c07104e6 0xb2c17889f3004a)) (q (w 0x216c5da88648147 0x2d1c245892f0146 0xd143f8874f0dba 0x47c2fc84470c06) (w 0x74c0eb86828147 0xdfc2b08517081e 0x11d42b7832d055a 0x23044508873101e))) (q (q (w 0x180c223844b00e2 0x12d436e87170bf2 0x3154602874f0ea2 0x1df43da88a71102) (w 0x47c12e80a310c6 0xa34428404f809e 0x20f4151880f158e 0xcf2027c04f0146)) (q (w 0x180c4d38899065a 0xb2c43f811f0bf2 0x13e027889f10c2 0x225a051c9bb0129) (w 0x212a062c89f036a 0x143c13640d3852e 0x6d609f815c824f 0x18dc08f84430be5)))))))))) (q (q (q (q (q (w 0xefc440420d809e 0x8340c089f28433 0xca622e85f88303 0x60610681811819) (w 0x23e4106c6a513e5 0x110c453886b023e 0x9e2027c04f0302 0x11742fd418182ea)) (q (w 0xd16196885a867b 0x10ba1dfc5691719 0xd2e22384310696 0x13a287c2a3100d) (w 0x25c0ed404f8bfe 0x194e245892a8b97 0x2d320a8c15109bd 0x127c20e4683872e))) (q (q (w 0x1c3e0d78a46893f 0x2f2a1a6c34d06e9 0x6c32d41318262 0x46650081188037) (w 0x2f121baca0115e5 0x22400d465b87fa 0x23962698c108037 0xdd21b8c01306e1)) (q (w 0xfcc3934375803a 0x17fc435472788b6 0x24be2ca88829257 0x21aa1dfc595077d) (w 0x56456945959816 0x269e5178a1892ef 0x21624ddc6031361 0x150c2fc49d593aa)))) (q (q (q (w 0x24da4f0c45f13b3 0xc342e34a0188be 0x1c8c37984e30c5a 0x230c12d88d4861b) (w 0x8dc18684bf097a 0x8de37987230b8e 0x18b212dc2a11041 0x2c04441430d987e)) (q (w 0x140426d4a2f910a 0xcc01a8286948f 0x295e3f68286806b 0x132a4cac0e11329) (w 0xc34239830d1472 0x214c2b48854861b 0xf761ee88408997 0x299e14682951031))) (q (q (w 0x2392534c2ff13f9 0x239626884d3001e 0xa12563c2ad1051 0x2d6c40e4ad38fda) (w 0x2b4c1434af390b6 0x21c44eb889895a7 0x34c4044b079136 0x236646c88a681a7)) (q (w 0xdec1bc83a907f1 0xaf4239862886f3 0x20c41518802857b 0xfe62b7883e86f7) (w 0x178c2ec82230491 0x20fe2a2897c8447 0x181c02784b91375 0x1bb637688a6809f))))) (q (q (q (q (w 0x20923c6c1590f19 0x1e3424949bb852a 0x295c54044938916 0x63c114478d81c2) (w 0xdc0198436831f 0x1ee43f7864a8453 0x2a5c440464b8f02 0x20f4476884494af)) (q (w 0x1ac414d86e491db 0x1fa45eb46e596f6 0x2c4e4ea8850952f 0x2c6640781f51025) (w 0x178a2cac59510c5 0x2c044564b47840a 0x14242af4b4d9162 0x2de658c881696b7))) (q (q (w 0x2e7631b85450679 0x14b2566cacd10e5 0x14b21e6c3cf079a 0x220a4efc53313be) (w 0x2a9c43a4ba58b2e 0x440078228974f 0xd961b284f68453 0x21d25d8c2f31699)) (q (w 0x21625dac8770b2e 0x2e5c5d34bb19762 0x2f161aa83e4974f 0x20aa5d2cba51109) (w 0x14b25e5c813054e 0x21625ebc3d107aa 0x26ac0074bd985e6 0x199e33389d69357)))) (q (q (w 0x57a5f6c58f0e95 0x28f439945218a42 0x2fee31985f2947b 0x2ff60d383d31499) (w 0x115c45b80270bf1 0x115c5c280cd0416 0x30606084228417 0x20d25ffc2a10ffd)) (q (w 0x69c5e64c0d9432 0x22ac2b788b2979b 0x7c435c8682981f 0x22c43c288a683e3) (w 0x683915a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,139101912670389),(4,63140865311457343957919810942190796804),(5,129208120107174),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,3579010648063273607177),(17,229260858990684),(18,7181492286),(19,129758010237125),(20,59485042092705778777039635222508912644),(24,13423149193),(25,106663500767378),(26,106664910143634),(27,109414427410578),(29,136355080093915),(31,11275534473),(32,13423018121),(33,136905372737752),(39,136904634491092),(40,15089778950057228369924),(41,112162736873636),(42,1878060424416108612),(43,878300893853974677),(44,7181492283),(45,208915598630941),(49,13691617436),(55,14942214005766452543494),(56,9298113878537345917080),(57,24025817135),(58,544986138151632973),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,16107577515),(66,9187559541825576018073),(71,66528037658660),(72,12147916861),(73,12147204117),(74,4612194979067860787273),(81,4612194978517769429065),(82,106663500800151),(92,123157383282747),(93,10182836931263069331474),(94,10182981046451145187346),(96,972894630654976147),(98,1135039062929571936),(104,810733705035423890),(105,116560447602772),(106,128654135730282),(108,873798943896707223),(113,106663500832919),(116,819742003801809042),(118,7584145463),(133,123157785346142),(140,3925101312243646365339898694696243487249055748),(143,1049465171914481850),(144,129660688624812113319378964),(145,138554169589859),(147,93091309811315878329204756),(152,594279229125663114352330514581),(157,13135613073079688339529),(158,1135039062929227900),(163,873803341943267476),(167,12986944728738600050713),(168,1585320401457348639),(173,1947304454500553425822304321011718),(174,88521290514584),(175,123156108132508),(176,67707815797175520949682326),(177,16039501879),(180,76171219015830337924849850),(182,1342132618984276011),(184,102266125508775),(191,195720250826797),(192,103366240927781),(193,14020606462196490149980),(197,94569275629730),(198,98967590576290),(199,8818354411384903893155),(201,229260322119787),(202,102816485318825),(203,1657386792662163497),(205,10846928735012546469922),(206,123709756735686),(216,72846340961471986796920994),(217,1035923583082487970),(218,88521156264087),(219,1035927981531652258),(236,1603350193397997645),(237,6369414459848786694579663816376346),(238,103366241132713),(242,1058459173606678686),(243,14499523693536048365572),(244,106663500767381),(246,20771479618803674140389415926234136580),(248,3320792278522405650501),(250,8389533799),(255,130870204740245898366631972),(256,981891382267494490),(261,1121516718034165913),(262,1135039055815041083),(263,1071984270166646959),(264,229253677752355),(265,193520556802065),(266,1711436583582212125),(268,1135039062929473620),(270,873800593164091450),(273,77380144848956864553386152),(276,999912378652147858),(282,1657386790648406057),(283,571693154003922323017104705328050627198980),(288,11216124826914795126824),(292,97318457409704),(293,131953275027628),(294,131953275011240),(301,116559507521589),(309,954852741670437013),(318,208915598319661),(319,1396148323769171990),(334,1135044011402985685),(335,770079),(340,98966248038441),(346,1008919577906888800),(350,128658296979550),(354,1414164371814653978),(358,131952670105653),(360,3615976216347537866802),(365,7220805245081456353340006162628614),(368,112162871140533),(375,563009331009085466),(385,12819316918),(386,136903493410975),(388,196825936879654),(390,1080992568865898590),(393,486442641329258546),(394,1121520016971964612),(395,12282175551),(397,106393958312964498731548764),(398,119860459299015),(402,2084274010887890686054354627650506918344636629082127253508),(404,136904768757913),(405,136904097571014),(408,132506654728361),(412,112163609419970),(413,1035941177416278210),(414,1153058409375604889),(415,990909029500231833),(418,900822185760301114),(419,918837690224681116),(420,446467414680003430744182654815005625679878),(421,1121518366496317602),(422,8523355142587386716296),(427,954862638013374616),(429,123709823819972),(430,1477290084553793604),(434,557140121178950016089791701152),(436,126455917781094),(437,579420017652666564848669851707),(439,8634085149369223168093),(440,126456119492755),(442,58488303684600688167531941980281339925),(443,794655),(444,594281344819634416248291901576),(445,100067638968374),(453,932357836096700611),(454,1058459725174702275),(455,927843789497942074),(461,77379554481080115716653208),(463,195719647174733),(467,13624737989),(474,831994842449487004186045874184),(475,4169450608248899756111),(476,663631),(479,34156102471269692228673609),(482,9187528009480620572869),(484,9445818463006825767088),(485,9445818463007429746864),(486,127558852665547),(489,1044962119962255526),(491,9298240000219713241181),(493,1603350193397932105),(494,1080992565509857332),(495,100065759109161),(498,136904298971334),(500,12396644407632502292552),(501,12396716465226540220488),(502,116560447733844),(506,1008921229322191048),(507,1080978823360118984),(508,1053941277240696884),(509,1080987069898653896),(513,14647124667723489001476),(514,136903963353284),(517,1603328202158407701),(524,8265096218101628436561),(541,122060086567113),(543,76171182126842490926989436),(569,126456051843135),(574,196825936912487),(580,118780540864369113610452996),(582,131953610063935),(585,63145469831953475859523553868011782229),(587,1947341606001797778061369811271684),(588,3800443657084633423922),(590,12483739758),(591,1139531116745236676),(592,139104396091548),(599,139103053717676),(600,12987016787981905764377),(602,3449189),(603,9150512907099087233144),(610,237713202851774099552966148102),(612,1135039055815106667),(613,1080992565644075062),(620,66527702081572),(621,6936790977129120153673),(629,1157548814259364036),(632,12101573072443377524806),(645,15385147558010427162674),(647,109961363914805),(649,8486358058452586397858),(656,123157450334366),(678,1116992771199557683),(681,8265096208206829166646),(684,120960574496916),(689,9445818456959444811977),(694,3501347680384613533538669038324288999387168774),(705,6510305335),(707,132507057873052),(708,8892375605650046607528),(710,138554573168874),(711,3121521),(714,1135039062929260602),(724,562165081495519316631958159016609311752198),(730,1053968767917088808),(731,824258246000599143),(732,128655075131486),(737,1896066026765459524),(741,52178243255081260601996605983754985491),(743,140754200305817),(746,1116991672023973949),(747,77379849651506592546889925),(757,237501088940082),(760,12147007509),(774,851275448671584392),(778,208915598639149),(779,9335137998564702781628),(781,1531274456545697812),(796,98966248038424),(799,14351864145614343290884),(800,1603340847549161545),(801,14499438098204019703812),(802,1769969080590188548),(803,14794631044877875544068),(804,100616455241791),(805,579387977797812130688010534940),(806,4612194985665668808784),(807,231454446207012),(808,2695289),(809,563016480385048635),(810,3547457),(811,227055728476210),(812,1135039055815041118),(813,12765709898993914953754),(814,14315015698961427202052),(815,14499483139698522718212),(816,14610163604140780027908),(817,136351925076078),(818,14942204997467551956996),(819,1661890392088027209),(820,14351918195407746891782),(821,18444864051511679574884911520489275398),(822,14610172612439680614406),(823,231453774987314),(824,3615944689499939160084),(825,15089787958356128956422),(826,3252501),(828,3186971),(829,3219739),(831,3547451),(832,120960574922953),(833,896344759624742164810521477194),(834,1531274456545517588),(835,3252519),(838,14020534404598760996956),(839,3219755),(842,1967586873171628421755029856239620),(843,3383643),(845,3416379),(847,3416373),(848,810733705035440277),(849,3383607),(850,1135039055815106663),(851,3383611),(852,3416411),(855,229254751731762),(856,927837192025522216),(857,11843318661459563061296),(858,6510305339),(859,3219787),(861,508967238213476393),(862,62129588174889),(863,208915598680141),(864,1927017100693637863179502787624964),(866,3449161),(867,3481929),(868,3514697),(869,3187019),(870,3285329),(874,544982289659494429),(877,544986138151632969),(878,3449173),(880,927846539149631651),(882,7600878309169303896216),(883,8486502186286388273305),(884,8154433744421065490568),(885,8265096218102433816648),(886,107603696140611235883851812),(890,3514721),(891,104465886945443),(893,102264782405685),(894,4612194975768520573001),(895,3615976216347537866788),(898,209464213651524),(900,12544222869319833788441),(901,3481959),(903,8523382150988729401494),(904,3383659),(905,3416427),(907,3481963),(908,32341496072070405642625050),(909,1541591888941272553707278082113540),(910,1607835650211070020),(911,563012083210747952),(914,3481969),(915,72846340934452039373889689),(917,76169890638560906959978663),(918,873798394140835894),(919,136904701452441),(920,136904701550793),(921,99517077930132),(922,114857251031325799397933128),(923,131957100691518),(926,4612172463818503004233),(927,12752183443),(930,118761551593629),(931,12215189656),(933,1657386792527724585),(934,120411020058774),(939,6308716599),(941,1711436585125765173),(942,495455339551440964),(943,131957099831405),(945,1085498367583641769),(947,25502392365),(949,6815701749346197538292087801585689),(951,195720318378052),(955,12483739742),(957,131956831862878),(959,126455112319029),(964,139103322153108),(966,113261979877529),(968,117110136406169),(969,12215189625),(971,196819762864166),(973,118760276246674),(975,11585118262331840045098),(977,1053942376752324662),(979,8560293671679284551816),(983,9150593986731625611357),(985,12080971897),(987,126458065084500),(990,1531277205324841037),(992,139102851514458),(994,139103254167648),(996,6913007695),(998,69521056871586679282237592),(1000,3984978655114875707442),(1002,12147204133),(1004,1585320400450560032),(1006,12282282137),(1008,1585335794821455952),(1010,12282282094),(1012,113261375971486),(1014,113262516822174),(1016,114857251076368393546711165),(1018,9150409311109021220904),(1020,1004407182790541471),(1022,136351656640575),(1055,136905372278937),(1114,9298212978621948969053),(1115,972894630655205529),(1116,99517145047188),(1117,972894630655205523),(1118,118760544854169),(1119,563003836001329229),(1120,15705358435),(1121,14462598659850004201478),(1122,1582191371073917402547305542893572),(1123,1008922878186094661),(1124,127008694321353),(1125,208915598770229),(1126,208915598811189),(1127,7382458423),(1128,36573806509520914040881158),(1129,208915598762044),(1130,2292105426830165765949484571869188),(1131,14020606462192798892090),(1132,114857251103393290651336806),(1133,196819762864198),(1134,13577312604388932198473),(1135,3615971712746970824724),(1136,3481957),(1137,122059079803039),(1138,122610245107886),(1139,66527030706212),(1140,1035941177416278213),(1141,1630371791967707210),(1142,1135039062929211444),(1143,136904097570966),(1144,136903963353236),(1145,1711499812279394396),(1146,1603335349118509092),(1147,1135039062191063164),(1148,1121528813937500376),(1149,1121528813870391512),(1150,136905372786913),(1151,193529079644177),(1152,127007083274406),(1153,127007888842902),(1154,23891599365),(1155,13208364209366475857993),(1156,1711436584387829820),(1157,3088753),(1158,3088743),(1159,544996034964373574),(1160,7584145470),(1161,3416405),(1162,3984960641266122113097),(1163,107603253337730456816025698),(1164,3615944689499939045396),(1165,120409812099222),(1166,6510305342),(1167,117110606307481),(1168,140754200109225),(1169,127005875314838),(1170,17181909205),(1171,16712007893),(1172,3416445),(1173,120409006506042),(1174,127008492773526),(1175,8634031051746929598548),(1176,990910679573176515),(1177,208915598639163),(1178,647230),(1179,136903694819497),(1180,123709823819924),(1181,990910679573176521),(1182,1040453574210429078),(1183,136905372737737),(1184,62128917176382),(1185,3416421),(1186,13171335596735547645977),(1187,123709756735638),(1188,508965588275208265),(1189,1612398075388420194),(1190,1630365194897940554),(1191,29319845709414273399390228),(1192,569483248557709473859642834972),(1193,1585320401323122720),(1194,130857454854345),(1195,1071984270166646953),(1196,196820165517350),(1197,196819494158374),(1198,196819964190790),(1199,196820165517382),(1200,3121493),(1201,122608365813927),(1202,6912983119),(1203,972882533544042632),(1204,208915598581789),(1205,2892117),(1206,23892639749),(1207,11585118262331840045082),(1208,777459896384585245913946480666),(1209,1711436585461309493),(1210,208915598811195),(1211,1715924790651093017),(1212,3615976216347537907748),(1213,770103),(1214,16712007833),(1215,901175),(1216,544986138151632964),(1217,128651249950725),(1218,1564766),(1219,132506722296015),(1220,1013428677307342998),(1221,3473529),(1222,1957950),(1223,3407993),(1224,4612172463818167459913),(1225,544982289659494420),(1226,100616656674969),(1227,66527702114372),(1228,77380144848956314797605033),(1229,9298167936026860560442),(1230,127007083143318),(1231,117111277412505),(1232,13135613054937746448420),(1233,1071984270166532259),(1234,139103322218668),(1235,14056927944257194131529),(1236,1878054926186668085),(1237,8892375605648972603550),(1238,8560329682332281020552),(1239,99517010829460),(1240,128658297012318),(1241,7382745147),(1242,3121273),(1243,68727597793372),(1244,196271215050844),(1245,123156577386551),(1246,122060287697055),(1247,208915598639157),(1248,1715922041267961876),(1249,208915598762076),(1250,29319919527918515347955737),(1251,126455917600820),(1252,1040435979809530006),(1253,1071983718397690025),(1254,1531274456948449353),(1255,140754200109209),(1256,195720251088973),(1257,128655075254378),(1258,1135039059707355190),(1259,1603343596932210761),(1260,136905372664009),(1261,139104932995304),(1262,139104932995303),(1263,1044962120969011358),(1264,136905372541081),(1265,13577312604388260913200),(1266,13577312605488510935113),(1267,1564782),(1268,4612194985665668538409),(1269,12147916837),(1270,123160268906652),(1271,7584178270),(1272,127008492921033),(1273,901179),(1274,7584178235),(1275,1044962120432017571),(1276,1071983718196240547),(1277,66527702040612),(1278,104465886994601),(1279,544989436686442532),(1280,136902687924377),(1281,1531274456545771593),(1282,1657386792662171689),(1283,1585320401457348633),(1284,1153058409979510953),(1285,4612194979067525242953),(1286,140754200436905),(1287,972878135564640392),(1288,770107),(1289,208915598770235),(1290,3449191),(1291,7584145502),(1292,12987016787982040137801),(1293,13208364209366475661353),(1294,16712007881),(1295,1121523314768552072),(1296,6912720943),(1297,1616842849465811012),(1298,196819494387719),(1299,17181909145),(1300,1603340847884443689),(1301,1153058409308422345),(1302,9298280541413795692760),(1303,1080992567657136190),(1304,4612122919274463854624),(1305,7969952806079697199240),(1306,1711436584052023349),(1307,1053944575775555645),(1308,7181492318),(1309,1891580569482674205),(1310,7822234731155253559442),(1311,911196413097301902847384584298),(1312,4612194981816304312393),(1313,843823),(1314,122608365813934),(1315,6936790979877899223113),(1316,1040435979809480854),(1317,8855491099960051826794),(1318,127006345191593),(1319,116560715694164),(1320,16711753897),(1321,208919893876849),(1322,14497136735),(1323,1053968770869878868),(1324,7382769755),(1325,58830785093723),(1326,1711436585126076507),(1327,130857454854215),(1328,14496415815),(1329,17181909217),(1330,1008926177526521949),(1331,12080971831),(1332,102816619552937),(1333,6510043167),(1334,8781690632659420176586),(1335,123709957939398),(1336,873787397950546031),(1337,1153058409308397769),(1338,1477290636524396551),(1339,140754200207513),(1340,139104864895082),(1341,1582216135013560243774555336785924),(1342,102762273745468080341295129),(1343,8855491107651666583633),(1344,12752183449),(1345,145655974592827369775372087065332959723524),(1346,122060287697049),(1347,122060086370457),(1348,195720318345284),(1349,140754200363221),(1350,1053965468308422689),(1351,131953610522736),(1352,1531277205727518793),(1353,871582328814331690534245572632),(1354,12986944728738130665545),(1355,113261980008606),(1356,229256563843149),(1357,1080990369439408224),(1358,9187478464378503086104),(1359,1085496718383702214),(1360,12101424440460393652249),(1361,113261375897751),(1362,140754200355017),(1363,1603340846676647972),(1364,100067638968372),(1365,193520556802127),(1366,1053968769125048378),(1367,136355146301539),(1368,12544168821175697711129),(1369,8523395661787611512982),(1370,1080966177231274096),(1371,127007083389081),(1372,123160000020576),(1373,1080992568462663776),(1374,1134990677303009321),(1375,132507124949193),(1376,1477227411921223688),(1377,128654940856372),(1378,9298194960917522522197),(1379,128654135607321),(1380,2271830445472209030954462866440196),(1381,209463542431794),(1382,1053968770064572488),(1383,1117021365884354671),(1384,196271215050812),(1385,113261979877526),(1386,9150544393257640968216),(1387,11275534457),(1388,208915598368813),(1389,123709957791897),(1390,119858042454069),(1391,75263823616291722006790296),(1392,1603350194001715241),(1393,1071983718196240559),(1394,12101392913613734617113),(1395,128106796474565),(1396,32154429971678521008880133346533593942607945318404),(1397,2892123),(1398,136904701624521),(1399,1121496923267866760),(1400,136905171460297),(1401,911184322067966076071631921210),(1402,1531274456948449348),(1403,1711436585461309485),(1404,11584834534455803854867),(1405,8519572712786697987837128723267588),(1406,1711436584387567645),(1407,136905372786904),(1408,7584178238),(1409,1139534415280119956),(1410,7583785007),(1411,107603253436822848663191637),(1412,202317723713553),(1413,1013432523383169186),(1414,14315105791298295660616),(1415,12765570287955625025562),(1416,128658296414302),(1417,1135039062929227830),(1418,139104932864216),(1419,16980582625),(1420,1080990364607684632),(1421,14056842373115293614154),(1422,1711489362824749109),(1423,1080956277935153192),(1424,1342130966160039973),(1425,7382720591),(1426,180333329285137),(1427,1035950523265114309),(1428,8486506695383976550550),(1429,1085496718383702182),(1430,136355213410394),(1431,6912958543),(1432,103366241099939),(1433,100066832859189),(1434,1724175665335251888982071854546948),(1435,1535780805556273184),(1436,8265114208313566986376),(1437,75264229467180991491211424),(1438,208915598680093),(1439,1531278304836354068),(1440,1751954682080706564),(1441,132506923622601),(1442,68727597793340),(1443,77380144848956864553525421),(1444,66527030820914),(1445,68727597662268),(1446,1135039063197188158),(1447,63140865341173042835425738520096980996),(1448,14352066847730554765318),(1449,136904701575337),(1450,13208364209366475989071),(1451,117111143178393),(1452,14020088499304699224117),(1453,13355938164705535516714),(1454,1531292598890307604),(1455,1711436583985127484),(1456,1531274456545771587),(1457,4612172461069388365874),(1458,7140240110045289810226628444880928),(1459,846776247359185044),(1460,1035932928931324066),(1461,123709756465305),(1462,131954214576300),(1463,72544072396893105446748296),(1464,131954080358574),(1465,130305551278274),(1466,1585320401457291293),(1467,23891640325),(1468,1135039062928982040),(1469,927841590474686518),(1470,954870333856481429),(1471,1035928530884771990),(1472,1004412131129745566),(1473,837769594638147638),(1474,990910679572979865),(1475,8892402627796626964589),(1476,4612194975768520499268),(1477,563012082002993225),(1478,34156213174252132622835785),(1479,1958079),(1480,1711436585126027349),(1481,563012082405703748),(1482,14315177848892333588552),(1483,195721459228708),(1484,954862637811957911),(1485,1044928033423687729),(1486,1121528813467279513),(1487,1053968768722395188),(1488,122060287893705),(1489,88521290481813),(1490,1080992567657357396),(1491,107603031922717144818294820),(1492,1121527164602491046),(1493,123709890928812),(1494,819742003801809045),(1495,8191327246312715518101),(1496,1135039063197663356),(1497,1135028614817333413),(1498,1080992566852051016),(1499,959366237238042777),(1500,118780614642323914401824772),(1501,127006345191599),(1502,128653061988458),(1503,12215058553),(1504,136903493492905),(1505,9445854494003337429145),(1506,1121523315909574863),(1507,1013427025690697876),(1508,1878069771338784859),(1509,1080956279747117109),(1510,72544109506560082629173384),(1511,103914654646424),(1512,1013430876733087897),(1513,1085498917339250839),(1514,1076489519061254295),(1515,127558852796623),(1516,138550679928895),(1517,9445818463005819003055),(1518,130857387450534),(1519,109963645616191),(1520,127006948999314),(1521,855784545655709849),(1522,1004412131062767782),(1523,127007083389097),(1524,1139527815861182617),(1525,120960574726297),(1526,1715933587683541033),(1527,1080978823360086213),(1528,7140240110045289805723028951760968),(1529,102266795712570),(1530,16644489396),(1531,128654135984234),(1532,1035951072080650336),(1533,1139547610493493464),(1534,127558852468905),(1535,92369177714712),(1536,13893099706),(1537,68010268667058955740266654),(1538,14020561426196525269084),(1539,65289816489409283917758600),(1540,237713202851774099552764821510),(1541,1080966173539754042),(1542,871570240589225271613673144372),(1543,1135043461243666541),(1545,1135044011402985688),(1546,102266662002749),(1547,138554573144173),(1548,231455587131428),(1550,138552223965370),(1551,960756323050346804231322861572),(1552,16644489269),(1553,1135043461647220856),(1554,1711499815500619836),(1555,58830785069118),(1556,1135035764393869423),(1559,7822243745501602414744),(1560,138550546071676),(1562,1080990366889271354),(1563,7047444459011712516232),(1564,113262516879511),(1565,812159395311039151047212302377),(1567,131957100691567),(1569,1711496513744511068),(1574,128655343566911),(1577,138550948364351),(1579,126456320278591),(1580,126455918166118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473765,get4 s2473765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa35ccb1f105d 0x10644424785960e 0x2c1e509885c8833 0x216a58fc2c70cbd) (w 0x15bc1774c1193ae 0x218444f884f1132 0x30ae19688789837 0x21924c9c32d1325)) (q (w 0x341144c119822 0x221420c864c8453 0xdac4444c2d9112 0x30ce29f85f486d7) (w 0x4d609a811102b5 0x22120adc2971029 0x12d44eb436b86d6 0x27a43a78829103e))) (q (q (w 0x30ac4434c3d9426 0xd8c00d84e49883 0x1b7c48986c70de2 0x115c5db80f88037) (w 0x100c24b40f9819e 0x99416e86af0cc2 0x140c4e188d3073e 0x2e5c0bc817f1252)) (q (w 0x67c0e5417f9286 0x24344ad4265830a 0xf341c842dd8bde 0x17c62f884128723) (w 0x2ff2330c60110cd 0xcdc213490d8a7e 0x33430f8007176f 0xdb40184c45923e)))) (q (q (q (w 0x227c23c888886db 0x2fea623ca65112a 0x115c0604c49889e 0x15143188a8a8183) (w 0x5425683389897 0x3a65d680e90842 0x52c627c8e90655 0x3a621e80e900fe)) (q (w 0x2ca621e8b2911dd 0x18b2315cc570c55 0x30fc3158a39189a 0x312c25c86010bfa) (w 0x344478462b8a7e 0xcac573805f095a 0x2ca407480e50c56 0xc1a068c5490a7e))) (q (q (w 0xdc04086f70c02 0x2912315c31911d2 0xd426a86f70102 0xeb419a80270c02) (w 0xd40038346806b 0x10bc31988f1019e 0x2ca407280e70c56 0x10f449285490a7e)) (q (w 0x12bc30f81dc806b 0x2ca407480d1006a 0xd629f89250a92 0xd4068c6190809) (w 0x2b9c0684035924a 0x11dc20240d180c2 0xf7414684ca81d3 0x20d41468848868f))))) (q (q (q (q (w 0xd1e1a389e487bb 0x2104265c28d10a9 0x20ec146884e8c33 0x12e42fe830c8c57) (w 0x34621e80d1085e 0xc3425c835d0655 0xd1c1f387230d8a 0x186461f83dd0c56)) (q (w 0x12bc20283210bfa 0xa22068c63301a2 0x135457783050386 0xf443a2849f13da) (w 0x384543899f1652 0x14fc01a8be901a2 0x18cc625843d0a92 0x30fc24e4035924a))) (q (q (w 0xc3601a892681a3 0x17e21a3c4bb1431 0x106c0a343dd8a8a 0x205c156882e893f) (w 0x18ae179884c8c33 0x21ea625c3f10445 0x2d742098c51865a 0x22542b7888e98ab)) (q (w 0x1e8e3d1885898af 0x21625f9c2f117e5 0x270c4414b839706 0x21fc463840e98b7) (w 0x317e24580d298bb 0x318640b829710b1 0x318e29b897d0e8d 0x319642c85831129)))) (q (q (q (w 0x189a633c6c51541 0x154c42c4c698c56 0x25f414b881698d7 0x14dc2fc843d18d6) (w 0x306a636c8fd13ba 0x7543d887e71812 0x23ac2b08c5f0786 0x140c2b787510e2e)) (q (w 0x180c1bf88b50fe2 0x11dc25c807108ea 0x311c303899b08c6 0x181c4cd8c6d0eae) (w 0x25f421e8c4718d6 0x23f429b85f913ba 0x1ccc0508a3c8787 0x15860a482828143))) (q (q (w 0x14dc05089ab035a 0xe44030872a8143 0xa1c0d68a3d002a 0x11d430183cd0142) (w 0x311c303807117fa 0x23f423b83c313ba 0x1c3c14340718a6e 0x17e4038842909a6)) (q (w 0xf0c4ee8c470a6e 0x10f429b897d11fa 0x18a2038c5370bf2 0x2a32050c6130616) (w 0x2bfa1c8c9c30c0a 0xf4c14143c3887a 0x22521e9c1ad079b 0x28441fe886b0c0e)))))) (q (q (q (q (q (w 0x137c37986dd081e 0x111c40b8c5102b2 0x62a214c89f12fa 0x18ac16f8a4d07a6) (w 0xbb4303827304ea 0x1cfc4d78a3c87a7 0x1ddc23aca4d0506 0x2a431482ed07a6)) (q (w 0x25f4207841707fa 0x201c4bb873487a7 0x8c139470f865a 0x2d7426f80a90de2) (w 0xcb4403886f02b2 0x111c1e9870f0c0e 0x27741e1842912fa 0x14dc47e807115fe))) (q (q (w 0x1d3c4be83908047 0x2bfc4ee84290dba 0xe4629b88fd00e2 0x137c1c8897d0925) (w 0x244c36e86f10e9e 0x2bfc4ee84290046 0x8e29b88fd00e2 0xff44e1896118b9)) (q (w 0x181c302888b1132 0xe4647e83c300e2 0x10a401184470216 0x14dc57f807111fa) (w 0x181442e402393ba 0x24a44998c5b0217 0x20240ac84df0de2 0x8c43f888912fa)))) (q (q (q (w 0xf0c29b807111fa 0x12ec62b402393ba 0x10a625d889487a7 0x140c05489eb0a2d) (w 0x21bc447861b065a 0x12d436e84bb10fa 0xf4c214860f0e9e 0x227c1c8887e87a7)) (q (w 0x181c223860507a6 0x277457f807111fa 0x31721c8c0230786 0x222c22383d387fa) (w 0x85c2b6449390fe 0x17a44f98935056e 0x1f9c3d8844718ba 0x124c23186dd05e2))) (q (q (w 0x1d2416586dd0d4e 0x227c34688610e9e 0xc440d38b9a8927 0x1d5415686551042) (w 0x24cc17882cb02b2 0x222442e80d31012 0x1ccc0d6852e81a7 0x186c4f980a90b26)) (q (w 0x145a2b6c9ad103e 0x27cc2f28593170e 0x73c1968175081e 0x8cc2b68c631092) (w 0xa5c272831107b2 0x1040698159055a 0x8c249897d088e 0xbc41c888fd15fe))))) (q (q (q (q (w 0x1d3c36e84b50596 0x1d5432a87530dea 0xf0c29b80711266 0x19ac15b456d93ba) (w 0x27cc2f484010572 0x201c196840f082e 0x1bd4109856d0f2a 0x1d243a986dd0d4e)) (q (w 0x24cc17882cb0e9e 0x111c02080d308c6 0x124c25e84bf12fa 0x1c457f83c30046) (w 0x27741c8853711fa 0x211c4d6881c8cd7 0xc441198297055a 0x24430987550caa))) (q (q (w 0xbb423a40918c46 0x2a4048849d0c4e 0x201442d81590c36 0x111c02080d30cd6) (w 0x2bfc011849312fa 0x310c3a786dd11fa 0x14dc03883910c06 0x1c62048c9dd0786)) (q (w 0xf8432f8387058e 0xafc35686f509ca 0x17a41ff81e703ae 0x2ff430c41e78d6e) (w 0x79c168825510b2 0x118c05780b5020e 0x314c3e1878b0ff6 0x19ec40b815910d6)))) (q (q (q (w 0x7dc0f98516815f 0xb2458f41e78482 0x6e40f3831103e7 0x1b8c47086550c32) (w 0x253c20b83e10dbe 0x2d444618699015e 0x1fec25e84bf0b46 0x314c43d87c30f16)) (q (w 0x2be40b815910d6 0x22b405789f310d5 0x16fc0488c510246 0x25f4223804101a6) (w 0x23f457f80230926 0x1c44ee83c30722 0x217a048c6030a6e 0x25f425d880b0ada))) (q (q (w 0xe4424980910852 0x2bfc4ee83c30046 0x8e03888fd0a6e 0x12ca048ca8d09bd) (w 0x82c5ab8b850756 0xe22057c45701f2 0x25c32d8b0f0776 0x26428540038006)) (q (w 0x34e5a086ae8133 0x19dc04c80bb04ce 0x46c1d0865d0c8e 0x2d7c307840f03fa) (w 0x266494891307fa 0x13d427e812d02b9 0x2afc06f8bd28237 0x311c5c44123933a))))))) (q (q (q (q (q (q (w 0x4b643e832d112a 0xb1c2bc86b30621 0x2c1446a86690cba 0x79e178894114d6) (w 0x2bbc54081410a41 0x8ce0668b3883ef 0x217a120c43d01f2 0x25144eb42678c0a)) (q (w 0xd1a163c32d07ce 0xcb420789130de2 0x277a1a3c47907fa 0xca1c3c42d0296) (w 0x10c406f80db1356 0x110449e403386a6 0xe46385830881b7 0x18f21d0c3ab11e1))) (q (q (w 0xeee2fb85f90a8a 0x1e6a1e1cc65113d 0xcf437243e1887a 0x160c15a433d952e) (w 0xcf654b8b7b067a 0xcf410081b1009d 0x3c0068a97006e 0x8720d8ca0d0022)) (q (w 0x13c303853102c6 0x18dc15a85830402 0x2dec01b87e90362 0x3c008800d152e) (w 0x151414a86b0806f 0xf8401b8a9716f6 0xde006800f0022 0xa2a0b1ca7112fd)))) (q (q (q (w 0x1cb453881b193ce 0x6455187e902c6 0x3c0068011006e 0xde25c82288033) (w 0x25ec31486490e59 0x3c0068aa30fd2 0x92a006c0370022 0xdb421a400f840e)) (q (w 0x7dc3ee80e10386 0x2972008c97d0896 0x275c42940378aea 0x70e4b589cc82c7) (w 0x81e23c82019432 0x104210ec7a706f1 0xcb4403422992d6 0xad649788848497))) (q (q (w 0x76a19ec44f0bed 0xf8634786430206 0x86e312821b0c51 0x384507814302c1) (w 0x195a0a1c03d150a 0x9fc28e81990806 0x2c0a0b0c2550d46 0x4620ccc0cd08a2)) (q (w 0xcc21741198436 0x33c0314033930e 0x9fe20e8421066e 0x321ffcb0b086d) (w 0x17ea228c5af0b5a 0x14ec59544758896 0x5c45954493834e 0x17741d286050aca))))) (q (q (q (q (w 0x5c62d580610b0a 0x1dc03d80790019 0x1e62cb88ae80ef 0x118203dc14d11c5) (w 0x118621b8431069e 0x12ce4268479109d 0x12f62d885b30019 0x21c2272c12d10dd)) (q (w 0x12ec43f44fd8976 0x145e25d87568a17 0x204228ecbd713bd 0x129c21045218b2e) (w 0x4fc27b44a7819e 0x10ba298c4cf0862 0xb022b6c433070e 0x77e03081df05c2))) (q (q (w 0x161619c88bb00ed 0x16be21784cd0ad9 0x16cc11845dd86a6 0x6ae00681ab03ca) (w 0x796301831d0ac9 0x2dfc03e81490a25 0x186e4b08b5c8a27 0x10643f046499722)) (q (w 0x229a335c87f10fa 0xf8446146598cb2 0xae415b813903de 0x7be58289351602) (w 0x21ca1f0c9cd10ed 0x2242100c8a30402 0x56459b468f825a 0x285c40983e10d33)))) (q (q (q (w 0x21ca1f0c68f0402 0x1a8e43b887b03ea 0x29445138c3307c2 0xf8630386010c7a) (w 0x22443008a5109c9 0xf8630383e10976 0x24a462a809316bd 0x139637986f10dba)) (q (w 0x12e41798a8513a9 0x229c2cc86250c4e 0x2d4c2df8633102e 0x285c50888668d5b) (w 0x1ace30088608d63 0x4ce06581330841 0xa2a371cb1b0c1d 0x173a372c141027e))) (q (q (w 0x258c008470f8c66 0x18f2008ca810fba 0x1c662fc85f70a86 0x1bca395c53b17f9) (w 0x14fc4be472d98ce 0x30e06180768e6b 0x1ba210ec21d085d 0x129430b40c98192)) (q (w 0x21d45ef8b008c2f 0x92c40446e990ee 0x23d413484128497 0x1e2e32b86f90db2) (w 0x20a23cdc1f5104d 0x193c39147a78ade 0x2bb41ea856c8c9f 0x15b6223853d069e)))))) (q (q (q (q (q (w 0x223a3f4c2f9184d 0x1fc642988990b06 0x217a053c0a700ed 0x93c40c48bb85e2) (w 0x1f42de48d5903a 0xff441b48e380fe 0x96c41b48eb9072 0x24be2c1886091e3)) (q (w 0x214a49ec2a1106d 0x24924a2c851004a 0xff440549618c62 0xff441049639012) (w 0xff4440496b9046 0x142c43e4977911a 0x1514153896a8a17 0x18c4513896313b6))) (q (q (w 0x223a4b1c5ff12c2 0x21fa4cec3fd004a 0x26be43e885d0d6a 0xa0c2fe82ed133a) (w 0xdc42218a3d02de 0x23ac30085f70f9a 0x15143188a2712c6 0x14dc2ff896112ee)) (q (w 0x15141f648eb93b6 0xfb647589db12c2 0xfb41fe82951099 0x15144b0896b11d6) (w 0x20c21f6c5ff13b6 0x2002475c81b0542 0x18c451382a1055a 0x195c30088d492c3)))) (q (q (q (w 0x1ffc05b84130db2 0xcb428089611032 0xfb42a28631144e 0xa9c40748d593b6) (w 0x151446a883d104e 0x18c451389db0a6e 0x258631885ce91ab 0x1d1a4b1c631144d)) (q (w 0x25ae4b189db0a8a 0x209436483d91541 0x11e43808bdb101a 0x136c37f85150c3a) (w 0x39c18385fd1182 0x28f40b782870506 0x1f341b8844302ea 0x18c44b1896b0bee))) (q (q (w 0xfb44ed85370a8a 0x101c46a832d0c02 0x208c156880a87db 0x289c2ff89db0a8a) (w 0x216a1f6c63107da 0x21bc27e86011422 0x276c2a185ff07da 0xab440344db92c2)) (q (w 0x150c1f6881f09b6 0xa221f6c9db0a8a 0x2ac43ff428981de 0x1876300885c89b7) (w 0x17dc21e8443135d 0xfb42ff86310c02 0x18c61c18a8287db 0x1b0c1f389410691))))) (q (q (q (q (w 0x6860d089008693 0x223444b8a7d1079 0xa9c41748d5901e 0xab440c4901908a) (w 0x2ffc40049418546 0x240440b49419282 0x299430d89be9203 0xfb4387889a8c37)) (q (w 0x82413782e892c3 0xd4c296426f825e 0x2074163885a85d3 0x2174402886110ce) (w 0x252442442c790ca 0x258e4258855109e 0x2184433894910b5 0x25264b1825510ba))) (q (q (w 0x17d24b1c4590081 0x8c29f896b8c7a 0x110c2ff804f133b 0x27ca4d7c04f16a6) (w 0x2aa24eac85d174a 0x24341bdc37b051a 0x25524d7c04f135e 0x18f423a456d8ada)) (q (w 0x11745a944758bfe 0x112c06f874c92ab 0x164c486849c8e9b 0x26ba4edc04f0c0e) (w 0x261c23a474d8e9a 0x26bc3a6800d12aa 0x2ea223ac04f0a7e 0x13c4ed8475034a)))) (q (q (q (w 0x11d622b8b52834b 0x6943a6c43d16a5 0x26be568851892ab 0xcaa4edc43d0775) (w 0x7c24eec4b90682 0x1c8c34185c107ce 0x1d743838a150e26 0xedc195834112be)) (q (w 0x22b420384630972 0x17fc45888a71852 0x7c458888b083e3 0x18f454541f18bfe) (w 0x170622785f8876f 0x17fc0628c1703e1 0x17fc1db81a483e3 0x236a2e0c1a50b82))) (q (q (w 0x228c341ca3913ba 0x30fc3518a3f13ca 0x1d4450a8725182e 0x101423b860f0e9e) (w 0xc540628c1703e2 0x17042a480270bfe 0x25540d285ff0b1a 0x152621e83dc83e3)) (q (w 0x6922e0c4570bf1 0x236e0f88545124e 0x1c6247cc54511f1 0xc341db495588a6) (w 0x277630181f092bf 0x29222b6c53d0ad9 0x1e324efcbe1085a 0x22f41aa8a85029a)))))))) (q (q (q (q (q (q (q (w 0x1cfc4ef49e78896 0x112c54288bd13ce 0x277c14a885493bf 0x279e2258b531056) (w 0x2e1412084f31465 0x32c0af44f38896 0xa1407b80f512ce 0x3dc1b6897c81ef)) (q (w 0xa1207bc0e1117a 0x12ec3bd80e1130a 0x226c4f385ff1122 0x273e45889cf0c66) (w 0x2b4c21a836d12cd 0x26245bf81a9148a 0x2a3c07087dd050a 0x117c4f3897d0e32))) (q (q (w 0x1c620d4c9cf0c16 0x2a045bf86e11312 0x279c1b6c45f01c2 0x10d60d489cf0c16) (w 0x1b864bf8605187d 0x10d44f388550352 0x13ac54241a99402 0x6a40708b28886b)) (q (w 0xd4018471993ce 0x6a44f6863d15de 0x29dc21a8a850bf2 0xd638c84570e8a) (w 0xc421ac4f3144d 0x2e141d5858489e7 0x115c00980150182 0xcd409980628183)))) (q (q (q (w 0x247c45c818900ee 0x4ce06684570f22 0x4ca2c2c0f900c5 0x108c0d484f30182) (w 0x132a060c457019a 0xd60608841006a 0x1232060c4b91509 0x2a12099c2ed1502)) (q (w 0x219c180878d099a 0x18f40608a811422 0x5843a440c18bee 0x19b20b0c93313e6) (w 0x219c4f981610b4e 0x130c21880d70c0a 0x1eec3c184b90982 0x215439b88a30fe6))) (q (q (w 0x22c424081330182 0xd4442804f1122 0x181443340c193ce 0x4cc39b80c11422) (w 0x7dc60340c193ce 0x35e070803106e2 0x258425d86010d61 0x13c44888a30182)) (q (w 0xd622589e7006a 0x1da060c4411311 0xde2099c73f0dee 0x284c4cd41618b62) (w 0xdc656288808353 0xde640684bb1015 0x123644f8159102d 0x201c40683791525))))) (q (q (q (q (w 0x132e01a881286f3 0x30d2358c3fd04cd 0x196238cc6251422 0x11e40a846598852) (w 0x202c5af881682a3 0xad41b5473f9012 0x203a15ac88110ba 0x4321b5c827055a)) (q (w 0x5408640138026 0x2fe05f8076802b 0x1da072c0e500ed 0x31c03b41098212) (w 0x31e28183be80ef 0x35a086c60b0351 0x135c1f040d793be 0xefe1a08a548353))) (q (q (w 0xfdc1e384cd085d 0x42608480a6878f 0xf861a784410b5d 0x2d720a1c4490285) (w 0x53a04cc9130132 0x2a64014414f897e 0x12ec49f88608053 0xfac366867c87ef)) (q (w 0x54426e81050766 0x25c089893f10c2 0x216c1fb846d08d6 0x2d74207832d065e) (w 0x1d4c36e86970dea 0xff42df874f0e92 0xe220a8c85d0902 0x11ac001810500da)))) (q (q (q (w 0xdd2001c3fd08da 0xc35486f1165e 0x185432e86790d96 0xc9c0a889c312d2) (w 0x16fc3b687d70f7a 0x103c5ae840706b2 0x21ac1fe886108f6 0x7f4564400387da)) (q (w 0x184c30783990766 0x1d3c51d846b09ba 0x244c36e86970de2 0x8c43180030db2) (w 0x11ec2df876d0fae 0xfb4435835910c2 0x103c1a284d707fa 0xf92001c3fd08f2))) (q (q (w 0x14f41a7821d09da 0x24dc01f8aa5143e 0x68c585406d888e 0x21aa0a8c7dd15b6) (w 0x5ec553421d8bfa 0x1c844f143458af2 0xcb42bc823d00aa 0x1d61cf8074847b)) (q (w 0x13c42f84bb0e31 0xdd61f6870f10c2 0x278441f863701ad 0xdd44358c0b0bee) (w 0xdd62258863108e 0x219a1ccc28d1065 0x24bc43180ed0086 0x13c42f844b06ea)))))) (q (q (q (q (q (w 0x302c58a886a81db 0xdd643184430086 0x1bcc36e80030e31 0x5644e284df1066) (w 0xdd443084790976 0x217c1fe80ed100a 0x219a001c85d009e 0x3b625d8863142e)) (q (w 0x218400186330679 0x218c605886b01da 0xcf62ff885e81db 0x218c605886b01da) (w 0x28544a5832a81db 0x183c312874f0972 0xdd62b7850108ee 0xd0421784b91471))) (q (q (w 0xdd420283210eba 0x180c4328aad0ade 0x3b41f6886b10c6 0x21821bac003087a) (w 0x3b43bb84bb0086 0xdd442f8003087a 0xe7e150883286eb 0x441d9c2ad1009)) (q (w 0xeec40e43eb873e 0xdd4021843d07d6 0x3b41f68003087a 0x3b6301885e8007) (w 0x67206bc44b01ad 0xa8c419419d869e 0x1af42fe886486eb 0xe7e1cf881c87d7)))) (q (q (q (w 0x21921fbc33d10d5 0x1af443240ed81da 0xfac43344ed8c06 0x110c5a9881d11fa) (w 0x13b442f43eb8006 0xcb41f5886b0902 0x207442d88fd10ce 0xc430844316a6)) (q (w 0x12040ce885e87d7 0x14f422c8bfb10d6 0x676001886107d6 0x135c23c833d1335) (w 0x257a0cec407033a 0xa54423433d8a7e 0x67442e8475103a 0xfae00189df0006))) (q (q (w 0x1014195832106b9 0x20140ac84e30972 0x1ca436286f507d6 0x21841f384770e46) (w 0x20721aec19d10ba 0x201419e83eb855a 0x67442e85bf0006 0x165c042886489c7)) (q (w 0x138c23a835d15e6 0x16fc001819d10ba 0x2172042c35910c2 0x216c001819d0e62) (w 0x11441074085810a 0x277c56f84d311ca 0x67442e8477087a 0x217c00180710a6e))))) (q (q (q (q (w 0x219c1f6886b08f6 0xe62107c861010a 0x214433800300e2 0x1b2042c20f108e) (w 0x14c2107c44f11f6 0x12e45d78bc517de 0x24e422788fb0eee 0x11dc5c2820f080a)) (q (w 0x67442e8085089e 0xd7642383990006 0x2142278b53073d 0xe66001819d10ba) (w 0xc1c1138bd50ac9 0xea414182870a62 0x1dc19c8b73035a 0x14f420283a71272))) (q (q (w 0xe3a113c44f0bf2 0x13342678bd515c6 0x89c18c832b0866 0x101419086bd10ca) (w 0x207447d886708ee 0xd741cc800316a6 0x2140ce885d089e 0x20145a983ea810b)) (q (w 0x7840b9419d8006 0xc545d58609030e 0x61e21e819c82e7 0x61e0c38457116d) (w 0x18c0af86331839 0x82407c8a3301ba 0x1e4448f803101ea 0x11d422b8a77019a)))) (q (q (q (w 0xe8419c40dd8e62 0x1cc45a9818b002e 0x10f413a82730412 0xeca0afc003030e) (w 0x106c5a9881d01ba 0x376001818702be 0x211a0afc6230691 0x37640280dd0536)) (q (w 0xc06e874d1039 0x61e39784f281bb 0x37600180dd08ea 0x3740018475073d) (w 0x62c37d88328317 0x113c47d40dd81ba 0xc01183748317 0xa0cec44b100a))) (q (q (w 0x2fea0cec19d15fe 0x160c07641e188ba 0x18cc4308bf31602 0x9ec0ce88670bea) (w 0x1b45c5885a81db 0x37442e80850006 0x3b4435819d10ce 0x1bf410e40ed92fa)) (q (w 0x103c36f88e11822 0xcb40ce8867010a 0xc076853d10b6 0xfda113c0dd10ba) (w 0x2142f283fd1726 0x216c196819d10ce 0x37442e80030a7a 0x2012076c0ed044e))))))) (q (q (q (q (q (q (w 0x1b7c3638aa113be 0xc19683e7081e 0x211c06e885d010a 0x89e0ce886701da) (w 0xd3c578803f02c1 0x216c29e89df088e 0x211c00181b9044e 0x140c43285e501da)) (q (w 0x20720b0c19d09ae 0x211c0018161121a 0x235c10e416181da 0x21420786dd0e9e) (w 0x140c43285e5033a 0x37442e885b065a 0x14f422c85f88693 0xc0b088610692))) (q (q (w 0x1ac404a892a82c3 0x58440e82c7044e 0x3b4001884713be 0x216c0ce886710c2) (w 0x211c48680dd10ba 0x219204ac00301da 0x21435e8b93043a 0x110c5a9881d02c2)) (q (w 0x21741968003012a 0x216c0ce886701ba 0x25631e8a2a810b 0x21206ec0b70c35) (w 0x252001c0030ada 0x130c14f4085888e 0x3b62d28906812b 0x2d520b0c4451179)))) (q (q (q (w 0x1a520cec9650b4a 0x87626e84df073a 0x89e21c8355085d 0xa7e4418b91111d) (w 0x29605281450029 0x4e05281450025 0x205a052c56f1021 0xab40524145855a)) (q (w 0x7da163c6190f4e 0x305c1a4ca270c6e 0x3e431b8b3886bb 0x3e6066845714ee) (w 0xfe44f0803106b9 0xa541508c0f0f46 0x1e9c1638c17055e 0x2784018834886bb))) (q (q (w 0xa8460787a3108a 0xd7441782af052a 0x21d2163c2c7182e 0x15bc44143498ade) (w 0x1fbc01488a086bb 0x22621bac56f0b02 0x1604325438f8ade 0x38449143998ade)) (q (w 0x10bc06f851c873f 0x2e400140df8866 0x8c30381a50743 0x120404c43a7809e) (w 0xece2b788a08133 0xf2e2ed83cb0b79 0xfae26984d10019 0x6c21fbc2b1181d))))) (q (q (q (q (w 0x13462c981b18a56 0x296462b81b11235 0x1d7c22880e70b26 0x39c26841b18c16) (w 0x133c21b875f08a2 0x114407381b1071e 0x133c00641b18ebe 0xa0429a44d1899a)) (q (w 0x6c60d8852e89a7 0x182c0d881a7058d 0x6c429d82c68363 0x1e8a0d8c75f0c16) (w 0x137630581b10532 0x1e8c61982950f4d 0x182c26e8c0f0362 0xe9c2c18c5689c7))) (q (q (w 0x18dc1c781b10f46 0x1374607875f09c6 0x303c29b89270c16 0x6c63af860b09ba) (w 0xeca26ec6070005 0x260c1ba43b38362 0x6c446083b3144a 0x138e31b8a0c86eb)) (q (w 0x1372276c0270629 0x152416344dd8172 0x6c43af860b009e 0x1d7c1ee82c68a3b) (w 0x13944a9452b8c16 0xff40ac80dd07f2 0xd74052838f14ca 0xd6421e844b0886)))) (q (q (q (w 0x376305851d18ae 0x17c1f883ab0735 0x37606e852a8a63 0xfda295cb271179) (w 0x2d5a1fbc60b01ba 0x2941fc8a850a56 0xd640d882b1054a 0xaf430580dd181e)) (q (w 0x12441c784c50872 0x25a4309835d090e 0x15fc1cc804505b2 0x3b4512873b1252) (w 0x6c446087410e16 0x274a15ec3b31486 0xe3c1fb80a516d6 0x18a426184bf18ae))) (q (q (w 0x17bc15e82f7004a 0x182c06e8c0f0766 0xaf626789bc81bb 0x3d21aec4cd0875) (w 0xdf418c80bf01b2 0x9941f9845b0e4e 0x1e8c1fc80d9807a 0x1d7c3058299054a)) (q (w 0xe6207ac0dd0692 0x15fc3e48377167a 0x17bc521873b1252 0x3d405242658766) (w 0xb1c132838f0562 0x16c1ba40a58c16 0xec0ce8c57012a 0x1d04494870b014a)))))) (q (q (q (q (q (w 0x230430585ef0e76 0xee2f683b30362 0x303c22389d90ebd 0x3741a4860b0076) (w 0x151422b80f680b7 0x115c53b85f90c6e 0x37627988ea814b 0x2964f080a5107e)) (q (w 0x3d631b844f0bf5 0x1444307832101d1 0xcaa074c9431252 0x1c1c34140f78972) (w 0x255a132c0e90363 0xa6c41842c78a7e 0x24ca195c3df1002 0x24a450943498902))) (q (q (w 0x22341a4888086eb 0x8be1178c388693 0x17e21bec6051699 0x299c475438f8886) (w 0xe661c7854f13be 0xaf456d84cd0f19 0x110c1468b130767 0xe3c1cc853f11da)) (q (w 0x2ee4288438f8e1e 0x167425a88c3098a 0x27cc3a781390b36 0x25d4177832d1422) (w 0x1e6441788210d72 0xa5440f87610f96 0x179c09a82b88733 0x1a9c32a85110622)))) (q (q (q (w 0x1d542cd859d096a 0xcb438f874f0e92 0x212c11f89750aea 0x2e0c3e987a110b2) (w 0x135c1cc88491036 0x18cc001803501d6 0x17dc4ef8bf30a7e 0x282a09ac97d0886)) (q (w 0xbc4313859906e2 0xe6622186ac86e3 0x7ba0a8c99502a1 0x1d243bd89af0d4e) (w 0xcb42ba85070a0a 0x1df43f5888d0692 0xdc431385990f6a 0x1a8c17883990596))) (q (q (w 0x864027803501d6 0x153c0a88b1304aa 0x110c2fb863312fa 0x2e4a09ac003026a) (w 0x1b8458941ef8902 0x17dc319854f02a2 0x95609a897d0886 0x2c0430282951051)) (q (w 0x18140b1434985e6 0x1d3c25a83491092 0x223a0b1c5750c1e 0x18ac58083498c0a) (w 0x58e30381630902 0x212c1798605145d 0x14fc09a803502c6 0x2ec412a89df12fa))))) (q (q (q (q (w 0x4d412a89df0c0a 0x4d622185f70c66 0x2d5c27484a30789 0x17dc4be8135170a) (w 0x2cea09ac443071e 0x110c25388ef036a 0xc0c0d5860882c7 0x78c4c282308357)) (q (w 0x1494294824d0356 0xcec0068ad30a7e 0x12e426684cf085a 0x24e4276807702c6) (w 0x18425183a9075a 0x18cc09a8ae70632 0x1dc0ef817282c7 0x2eac31983530a52))) (q (q (w 0x3c04185648357 0x6dc0e280d10b76 0xcec0ca8189002e 0x1f418281ab0a9e) (w 0x2eac0208baf00fe 0x110c25388ef0026 0x3e18a84a3063a 0x18340d1819f1805)) (q (w 0xbfc0b9408383ba 0x14a400681ab00ee 0x20c2a7822706a6 0x2eac009800f057a) (w 0x108c18a841d11de 0x4d4020816309d6 0x17e43198443094e 0xcd4072400f8886)))) (q (q (q (w 0x7140c4818500c6 0x4e0d189fd0442 0x6bc5dd822f0a69 0x2eb42fc80130a9e) (w 0x13a4275800d1272 0xf9421984cd099e 0x129c09a8041001e 0x3e22185f70886)) (q (w 0x14fc47682a316f1 0x7d43bf40139282 0x110c00985f88107 0x4d40078a630c66) (w 0x132c3848840801f 0x42e540139122 0x2d445914001817a 0x26b2068c0950cd2))) (q (q (w 0x122c47841638a82 0x64c39088dc82e7 0x22142ba860306de 0x1bac48681730046) (w 0x10f4532804f088e 0x29920b9c48b0886 0x1c426e81ab834a 0x110c21e8a65009e)) (q (w 0x10f43018a6480e3 0x233c2a941b58886 0x6de53286070006 0xc0d589e91049) (w 0x6dc0b98a650c0e 0x6d41b7856b0b2e 0x110c305807107ae 0x111c3c24071887a))))))))) (q (q (q (q (q (q (q (q (w 0x1c4307874f096a 0x21fa0b9c443087a 0x183c3a786dd07a6 0x6ac301888a8357) (w 0x10f4038844702e6 0x110c44d85750886 0x1eec3c1811882e7 0x7f40a784bb1432)) (q (w 0x1d3c1bc86130c1e 0x103c48986dd0de2 0x1cb4335411987fa 0x46440484191042) (w 0x184c04988348233 0x1b74494870916ba 0x201c50386f30de2 0xda049c4fd10da))) (q (q (w 0xf9c3f086f11252 0x110c03881730126 0x6ae21e84470896 0x4640d5832d1109) (w 0x110c03881730126 0x24e21e84470896 0x110c305843d0d1d 0x24e049844710de)) (q (w 0x182c3078603182d 0x20a453f8c3a8233 0x2c140e983248357 0x100405a855f1556) (w 0x165c20784170bca 0x1dc44368807029e 0x84c0d588dd0f52 0x6d6196876e8357)))) (q (q (q (w 0x221443b88a90a3a 0x21d42cb81ec836f 0x2e9461641df865a 0x6ac125814f03be) (w 0x182c02d8b7714ea 0x112c22381b70426 0x12d4001844302e6 0x1c943a786c50dba)) (q (w 0x1d4c37a87510e2e 0x24c21e86070232 0x1a94453411980e2 0x113c27685f882e7) (w 0x6ae2ff858d1826 0x2fb20dbc53d187d 0x20aa0efc03707ce 0x20ea0f1c4cb055a))) (q (q (w 0x78a0f6c8250542 0x84e61f853f0b2e 0x20a444781df1131 0x84c45488ad10ea) (w 0x30fc60b853f036e 0xcb4007888283bf 0x3f4237423190ea 0x230c36786450712)) (q (w 0x1ee404a864b0ce6 0x14142f287ef0f02 0x121c04a864a8497 0x144428c817b0496) (w 0x1a5c3a583e30462 0x1d443a484b50e4a 0x8c645488750e9e 0x1674118800f053d))))) (q (q (q (q (w 0x22b4414888f0b36 0x165c118cc171152 0x30fc0ef81b70a7e 0x1214068865c8497) (w 0x1eec3078767090e 0x482126c7f30f06 0x121c0a980fd0156 0x19b432e800505b2)) (q (w 0x3440bb817b0646 0x2e5c3b783db012a 0x9343a78753096a 0x20ac44885a30b42) (w 0x1e0c3f984cb10ee 0x140c60b824b0f76 0x77c0db853f0462 0x77c11884c9187e))) (q (q (w 0x1661f853f036e 0x11ec30784bb134d 0x82c3038a4a8157 0x3f645480a31106) (w 0x148450c814f02bd 0x1d4c49486f501fa 0x20a43f787b90c1e 0xdba07ec8a90b3a)) (q (w 0x135c07e8477080a 0x16340138c170a36 0x22b429f81b710ea 0x1b0a07ec005187e) (w 0xf941a0835f06ea 0xcb44148039098e 0x486303800310ea 0x2e9409081351021)))) (q (q (q (w 0x22b407e889909da 0x305c2c681b70a7e 0x2b0207ecc3f000a 0x131c1f28ba50682) (w 0x132c01c858d09da 0x14fc41581b710ee 0x1407e8597187e 0x11dc20283d68243)) (q (w 0x1b243a881210c1e 0x9c60b870111c2 0x165c00284c90b1a 0x10f40d5412181fa) (w 0x4843b7832d110a 0x305c0db859710ee 0x2aea002c00501fa 0x289c07ec6330d6a))) (q (q (w 0x17fc01a8597111e 0x1600286010006 0x48661f853f158d 0x250c48985f10a29) (w 0x84c090881082a7 0x165c4474005800a 0x277c3f841219122 0x5de35a800282bf)) (q (w 0x2a9455d83471769 0x17cc2ff81210886 0x6ae5d28c3f000a 0x12ec2dc890d158d) (w 0x14840d586331576 0x17fc0908597187e 0x7842cb815e8357 0x17fc0028c3f0356)))))) (q (q (q (q (q (w 0x6ae00285c102bf 0xb1c0d5859717ed 0x17fc0af8c490fe2 0x165c61f80050b26) (w 0x18f46198c3e82bf 0x165c563815f09ae 0x6de45a80a28357 0x77e11d857d13c5)) (q (w 0x14820d5c1ab0a41 0x110c5a941e1855a 0x22640f088290417 0x6ae2cb8c3f0356) (w 0x11745da81b71575 0x165c0af88ad08be 0x17e20afc4070356 0x57c2fc41b7800a))) (q (q (w 0x115c0db415f800a 0x57e0d5815f174a 0x3a0d5c2a30995 0x10f42f9863d041e) (w 0x57c01a8c3f000a 0x243408c41b78c16 0x46661f80050bf2 0x1c043648a5f06bd)) (q (w 0x164c41580390a22 0x140c3058c17000a 0x2ed419684cb1152 0x57c01a8c3f00da) (w 0x25220f0c1b7174a 0xff455d82d10352 0x2d4c090844300e2 0x2ed419681e111b6)))) (q (q (q (w 0x2e9401a8c3f00da 0x22a42818119036e 0x3f4001411982be 0x17fc09086010bea) (w 0x140af81191162 0x3f63028002800b 0x4861f884a30735 0x226a071c0e30211)) (q (w 0x2232084c8910976 0x42425d842903ea 0x25c3224109818a 0xe220afcb93082a) (w 0x1adc0af8397064e 0x86c2cd81371186 0x1d3c36e86250c52 0x6de23685750c1e))) (q (q (w 0x7d42ba8ac50c1d 0xa0c176837c83c3 0x834001836d06ae 0x836453813d0696) (w 0xe5432d897702bd 0x230c36883e9065e 0x28143a5859d0cd2 0x1d2436e87250d2e)) (q (w 0x15d40f0874f0ea2 0x1fac3da84c30982 0x2b14413888d0efa 0x135c1ac820d03ea) (w 0x57e25c8219009e 0x7662bf89b903b1 0x120afc15f03c5 0x284400186250c0a))))) (q (q (q (q (w 0x1cbc036415f82be 0x14312415f82be 0x18f422385f6841b 0xa8441c415f82be) (w 0x1722109c823041f 0x2a02118c5ef1216 0x1f4a11dc7dd16d2 0xaac3e38b6b0526)) (q (w 0x12043f1848b0fce 0x243414687d28497 0x93c136817d0f96 0x936203804f059e) (w 0x9565ce897513cd 0x24a412a82a10f95 0x13c12680b70f8e 0x1f9c3f1824b0fee))) (q (q (w 0x101c34f848b0902 0xea125c929146a 0x936494875b0c06 0x92c3ef8b1d1271) (w 0x9343f189090fce 0x8c2126c2cf1252 0x119c35742558aea 0x76a14fc5010527)) (q (w 0x1f8c23384030d22 0xec28686af0c06 0x24a43ad861311a6 0x5e43c787590d36) (w 0x934054804704da 0xee34f82cf049e 0xeea0bcc92912e5 0x3d43e3824d88ae)))) (q (q (q (w 0xa843e585450546 0x1f7c01d87f70c16 0x23343f9403b8496 0x132a01dc9290076) (w 0x3d649482a3119a 0x2b744458b9d0e7d 0x180c49482cf0c16 0x101c5ac82a316be)) (q (w 0x311a125c929059e 0x176412486370a92 0x1840b883a5043e 0x2a7c2b2860303ca) (w 0x182c29b85ab1656 0x7962a480f482e3 0x97456e829f18b1 0x5c44b781e5049e))) (q (q (w 0x1e7c0e880f500b6 0x232c2b3869b05e2 0x16c3018929137e 0x21f20f2c9291196) (w 0x220402785010526 0x16c125817103ca 0x1e7c4b781d101ea 0x232c17889bf0ace)) (q (w 0x3d634d8929049e 0x1ffa0b8c06b020d 0x974195881b0522 0x1efc3c388c483a3) (w 0x92e590879e83cb 0x1e7c4b7817102d9 0x2cc3578107026e 0x1d6c34d824f0812))))))) (q (q (q (q (q (q (w 0x24a410a82cf0c26 0x102405980d282db 0x197433b86930002 0x9f42aa86470cca) (w 0xaac1d1811d00b6 0x22bc3dd875b0c26 0x3d401d869b1252 0xb3c136801d02f2)) (q (w 0x5b2059c69f049e 0x1a4c00081db0902 0x191c332867d0cee 0x1a6c127827d0422) (w 0x1d6c1d1801d0076 0x24a41678613023a 0x155434f82cf04da 0x93c494875b00b6))) (q (q (w 0x1efc5a08c1e8003 0x1abc00082ab015a 0xe8c00e80f50076 0x24a4309811d0eb6) (w 0x1a7c12782cf04da 0x19dc13e86468003 0x184c3ad83a30076 0x2cb2056c929059e)) (q (w 0x1f2424b40d388ce 0x118c49c87ae82db 0x34c15c8a7b02da 0x20b413e8493114a) (w 0xa9c3df888710ae 0x2b405e82ab0522 0x16c00084090136 0x7407a803b0d36)))) (q (q (q (w 0x1d6c1d180b30152 0x24a4309811d08ee 0x1a7c12782cf04da 0x7607280a68003) (w 0x3c4079845b0061 0x1ac09b824a8137 0x234c0ed809f020e 0x191c33e869b049e)) (q (w 0xec00f86650d26 0x7ec16786130746 0x119c00089290eb6 0x59408b850d0d5e) (w 0x93c178879f12de 0xb3c30980010d36 0x24ea000c9290eb6 0x199201dc0631756))) (q (q (w 0x184c30782d90afe 0x121c242866480d7 0x2d9426f406b80d6 0x2b630187e2813f) (w 0x1f5a059c0e717a9 0x1c844948a130c0a 0x14dc3f985750b92 0x1fda05ec08b011a)) (q (w 0x1fec05e80d3855e 0x194459240bd8bfa 0x1f3a078c7db065a 0x11743e340f38542) (w 0x2f407ac2ad0bf2 0x1f5c30387e2817b 0x1c844948975006e 0x8c3f985750b92))))) (q (q (q (q (w 0x22c04680bd0fce 0x34c2fe80f30ff6 0x22c0468254806f 0x1433385c6817b) (w 0x8c3ed87df0fe6 0x22c046872f019a 0x19c02280650c96 0x1fdc02380690092)) (q (w 0x1f1a08bc037055e 0x9d408b811d855a 0xfb43f940f381e6 0x1c8c5cb85c70ff6) (w 0x23436186c51286 0x1cbc08e41178116 0x164c08b83610fb6 0x234299852f0682))) (q (q (w 0x5d401b864b010e 0x19c034804501e6 0x644023804900ca 0x5d404580870376) (w 0x12ec3f1408781e6 0x23fc5cb87fb0bfe 0x1a2434589430dea 0x192c07a87e7010e)) (q (w 0x1140798175006e 0x124032806700d2 0x193c2e24087808e 0x14dc3f980050ad2) (w 0x5d4045808d010e 0xdc325850301e6 0x124033804500ca 0xde069804700d2)))) (q (q (q (w 0xb0430381250029 0x6cc28981e9044a 0x9cc141828502de 0x5bc3ee401584e2) (w 0x6e416182710476 0x1f4c15687c7006e 0xc5c1884087852a 0x21c5af87550caa)) (q (w 0x3e43ef804f0fc6 0x1f1c3e989e10062 0xa843e782ad052a 0xdc0dc808b0112) (w 0x2261fe84e4810f 0x12401b81f512a1 0x19c0238069008a 0x21e04387f300ca))) (q (q (w 0x286c0c887e50fa5 0x1c8c50a850112b2 0xfb43f985991612 0xdc4a880870ff6) (w 0x11c03480450092 0x90201bc06500ce 0xdc06940878062 0x1e440c48bc6806f)) (q (w 0x3c43ef40d3819a 0x1fec2fe87ee81e3 0x1fcc11880bd0ad2 0x22c04680d9017b) (w 0x2f206cc0370f96 0x22c04680d90a8e 0x34c07880370f96 0x1f3a045c0370f96)))))) (q (q (q (q (q (w 0x1f1a045c08b054a 0x1f4a045c08b0562 0x2b2045c08b0532 0x1c2c3cb87ef123a) (w 0xbb404587e71316 0x69c4a881911502 0x1f4c15887c70fba 0x12401b87cb0532)) (q (w 0x19c0238069008a 0xa5c3e3408b80ca 0x1fdc48687350fa6 0x2b601b87cb0116) (w 0x23423c801b1399 0xcb40238049006e 0x1fcc0fa87fa8037 0x6c53187e6811b))) (q (q (w 0x1f6c3ef804f0fc6 0xdc3e58921124a 0x2f604587f7015a 0x254431986370119) (w 0x1a40228049015a 0x1fdc0328067008e 0x1f2a022c0bd0116 0x22c3fb803714a2)) (q (w 0x11c00d87da808f 0x1fdc3ef804f0fc6 0x1143f380ad0116 0x11e18689da8037) (w 0xdc3e580450036 0x1a8a00dc08b0fee 0xfb444940379782 0xa843cc40459122)))) (q (q (q (w 0xb401782dc8093 0x27cc3d240658f7e 0x7d42cc87c30c02 0x12ec30387ac80cf) (w 0x1a64f986250006 0x1eb403881690bf1 0x284435a89330972 0x1c1c49486050f4a)) (q (w 0x256c1f687c30a36 0x1ec4034859f0f72 0xbc03387bb0c6e 0x2b6a016c065005a) (w 0x24943e64067899a 0xa6c3ca4069944e 0x22e0168065144e 0x5d43d588f50f51))) (q (q (w 0x17dc0348925088e 0x146c3cc808b0f42 0x28943838943005a 0x1eaa034c0650f3a) (w 0x1ea4045c9251582 0xac01780691242 0x1c343648065005a 0xbc0454069944a)) (q (w 0x1ea4032802d0056 0x1b24032802d1242 0x1a40248a250e1a 0x2d4c3da402b8a02) (w 0xab43ca402d8056 0x1e642fc853d026a 0x1ed431b8443005a 0x16fc31e802d8056))))) (q (q (q (q (w 0x1ed45a98048805f 0x1eec011879d0056 0xbe01587b5005e 0x1eec01182a30f39) (w 0x122c01587b50146 0x1e543d487c30f56 0xbc21e844b088e 0x1eaa017c02d0f62)) (q (w 0xab41038799061a 0x1ec425d83ed0f76 0x1e82024c02f005a 0x1243ca89df0b06) (w 0xb43d8802b0f6a 0xb42b687a8805b 0x1eb2016c02b0f6a 0xb6017802d0bfe))) (q (q (w 0xb4619402f944e 0x1e62016c02b0f6a 0xbc3ca802d055a 0xd3c22480de805b) (w 0xac43ca402f8a82 0x248c01687bf01c2 0x134a015c02b0f6a 0xabc3cc4049931a)) (q (w 0xae01687bf0056 0x1efc01582990f41 0x1334113402b805a 0x1a5c4f781b6805b) (w 0x15d4371860f0e92 0x6c015848107fa 0x1a62a6886880cb 0x1bfa045c5310671)))) (q (q (q (w 0x225444483fd18a2 0x2eac226827e811b 0x22e045841c8147 0x183a056c53907c1) (w 0x7d441540bd821a 0x6c32e40d9904e 0x3c600d865e81bf 0x1ba028c01b00a1)) (q (w 0x19a2037c02b0036 0x19b2079c01b0056 0x230a07ac02b0036 0x18fa07cc02b0036) (w 0xac321410d8056 0x4760158644822f 0x2ba2092c01b0911 0x1b020b2c02b0036))) (q (q (w 0x6c57d41698036 0x6c01588d082db 0xac00d85a882df 0xac00d8b5082e3) (w 0x6c0158b4e82f3 0xac00d80088367 0x6c01584c48013 0x6c01582da836f)) (q (w 0x6c01582368377 0x7a600d871a83b7 0x5fe00d802b02fd 0x81e015801b1669) (w 0x79e00d802b03cd 0xa20f9c01b03e5 0x18c2014c01b0056 0x342108c01b0056)))))))) (q (q (q (q (q (q (w 0x872068c02b0036 0x26210ec02b0036 0x792015c02b0036 0x6c03540998036) (w 0x1ae08680de8037 0x4363b3896901bd 0x183a03cc0791155 0x1403c41e580b6)) (q (w 0x896300885e80f3 0x2d9a113c0770841 0x8c606684af0c3e 0x2f0a11bc4d5189d) (w 0x2f0422983ed188a 0xcdc1b985848497 0x278404342558b82 0x9f6227804284db))) (q (q (w 0xa14219814d1701 0xa1213fc431050e 0xa465d18141027e 0xa4e0ea81d30421) (w 0x240c29c85ad070d 0x66a14dcabf13e2 0x27920cdc0f50d0e 0x222c44880050ad6)) (q (w 0x2904446429f911e 0xb061ee8b531122 0x182c20384430259 0x2451042c18582) (w 0xb1e36e874f0366 0x37c167ca4301e5 0x1f641638417016a 0x564196814f140e)))) (q (q (q (w 0x26442c08501117e 0x189c2d380f2858f 0x674086800906ee 0x1bcc3788a151252) (w 0x264445f8581058e 0x18dc446888b0a02 0xb044488a0d0046 0x2615188390eea)) (q (w 0x260048a5110dd 0x294443780c70f81 0x22542f68045111a 0x15dc0f340c78012) (w 0x253c37880b500aa 0x56419683e70962 0x154223886e80ab 0x1143ba80c716a6))) (q (q (w 0x225430080030bda 0x2c5c44540b58012 0x260048895016a 0x7d405acb531119) (w 0x224422e8895018f 0x2c54004880b173a 0x79e004880b08ba 0x1b1427883bf142d)) (q (w 0x2e34225857703b6 0xf9c3ba85010b32 0x1cd444641db847a 0x114500886f03b6) (w 0x222c004880b0bda 0x101c09641db83ce 0x21ba096c1e703b6 0x24405812d1402))))) (q (q (q (q (w 0x244be880a825b 0x2609688910a8a 0x10f444a80c71121 0x21f4063c30d0a92) (w 0x1c42fd40098012 0x7d444885450c6e 0x31c0048c47112a 0x2444a8071016a)) (q (w 0x18044f980028013 0x17b400480450b32 0xa5c4264009911a 0x2429f897d1016) (w 0x26004853f17fa 0xab441140b58426 0x4b640580c78012 0x135c05a86010022))) (q (q (w 0x22442a180d68023 0x277c4be888d03ea 0x24c60940b58012 0x225405a812c83b7) (w 0x4626b84070022 0x213400482951045 0x311404340118022 0x202c41c845714ee)) (q (w 0x2441182ad0542 0x21e008887d09ae 0xa7c28180e90e41 0x15d42df84d7111e) (w 0xf0407b8164816b 0x27940ef82350682 0x1b0c378872106c2 0x3e207bc03907ce)))) (q (q (q (w 0x29ac4f281658b36 0xc841b186c50e46 0x123c0788b05083a 0x183c57b8afd08ee) (w 0x202c01c80f71252 0x208c3ba843d086a 0xc1f385750012 0x21c44a801110fa)) (q (w 0x181443780090062 0x29cc41c886f016a 0x7d4446863d0542 0x208c2df8087112a) (w 0x4443e84d70012 0x167c2db8c68810f 0x8c4468349016b 0x21c02288951122))) (q (q (w 0x24411820f0bda 0x31c136880a808b 0x4443e84d70012 0xc05c80871122) (w 0x11626b8009008a 0x2b8447087511195 0x223c44a80091046 0x1c82043c60118ae)) (q (w 0x22440028a050326 0x208c05a888d11fa 0x2254022888b0012 0x20e4447860118ae) (w 0x57c09a4087810e 0x222c00485cf0c6e 0x181404340b5808a 0x173c31980b4810f)))))) (q (q (q (q (q (w 0x2410980c71016 0x223205ac0451116 0x22540fa8213030e 0x22ec580888f0bfa) (w 0x2d409680870012 0x21e31b8a628013 0x2444880451116 0x242f788928013)) (q (w 0x72c10181cc808b 0xf40648232816b 0x3261a8838c818f 0x3de50289e5103d) (w 0xbbc3a784690cdd 0xdcc20f412d9426 0x77e22f85f8839b 0x227c62384291431))) (q (q (w 0x83e0c38c3083cf 0x84e42c828d1089 0x84c27985430279 0x1fb2107c20f0b82) (w 0x2a041e88287029a 0x2a1445e821381c2 0x4d2107c20f08ae 0x83c2e085451402)) (q (w 0x17042a28a770c7a 0x153c516420f841e 0xd6426b843d13ba 0x8cc00780c48467) (w 0x11c408f423386b2 0x17e40138607083a 0x8cc351858d08a6 0x3c1dd40278c06)))) (q (q (q (w 0x298208fcbc1087a 0x8ce351845302e6 0x171c07985771619 0x19645978095140a) (w 0x8fc0b98a150e46 0x8d64538a431162 0x5cc11a823312b9 0x20bc45380270012)) (q (w 0x3c5164027823e 0x9c1ac854f087a 0x83c0a24027823e 0x15b4007411f905e) (w 0x47c29f83b7028b 0x3cc5ca4027804e 0xeec08f420f8772 0x227a08fc43d09ae))) (q (q (w 0x9e013811f04fa 0x13c28088df0011 0x47e0138889114e 0x227a09ec3dd0279) (w 0x17e42a786370b06 0x9c02780090bee 0x20ba119c8590372 0x4d209ec233027a)) (q (w 0x3184422813d0046 0x311c0e181e68467 0x222423182330387 0x9c01188b110f6) (w 0x10fa0f3c845027a 0x79c44a8603026a 0x318401388450046 0x70c44441e7827a))))) (q (q (q (w 0x216414781e68387 0x79c5a9882e83cf 0x79e221813d827a 0x22c2119c0270349) (w 0x8cc1e141c38386 0x8c21f41e783ce 0x21141e1804f0c06 0x21640f3882f051e)) (q (w 0x4f609e8443004e 0x13c011860711ed 0x277c55e41e7804e 0x79c42281a5105e) (w 0x79e09e8027009e 0xf740df81730fc9 0x23462384430bf2 0x229c09e850102ea))) (w 0x23630c81e7004e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(1,16711630906),(2,136905305702511),(3,139101912670389),(4,16711893082),(5,129208120107174),(6,13825851550),(7,1121528263711826120),(8,1121516160492978261),(9,841874491201748636660444962901),(10,69520245237368733740474536),(12,136903023509662),(13,14943574136288721600516),(14,873798943896715412),(17,136905372786869),(18,7181492286),(19,138555176951932),(20,8458651207573607142604139640619012),(21,15385147557460670873604),(22,127008694247631),(23,127007083274393),(24,13423149193),(25,8892375605650046779545),(26,136905305038960),(27,76171514195260714064879688),(29,8302007727800288903324),(31,11275534473),(32,13423018121),(33,136905372737752),(34,25234718810),(35,136904231788713),(36,8523287579795674816574),(39,136904634491092),(40,1842014031989407748),(41,112162736873636),(42,279803768724205352551706730500),(43,878300893853974677),(44,7181492283),(45,15704498285),(49,13691617436),(50,4612194976868434878468),(51,123708951158937),(52,1116994974384062515),(53,22972025741072761161400324),(54,1121528264114380952),(55,222656339492894),(56,136903761305693),(57,24025817135),(58,13134626769917887266893),(59,959373385405841557),(60,131957099790447),(61,13289119903),(65,1035920281661481013),(66,9298280541413728583881),(67,16712081633),(68,106697001640823613947600981),(69,5192893613643958075432951910776984),(70,76171514150208221895393404),(71,66528037658660),(72,871580518082181119781569806428),(73,9187559532479257051261),(74,745503),(76,614054530138126393590352691218),(77,8301791525877895577748),(79,871611341558262914637089013792),(80,1711436584186511393),(81,1013427027637084332),(82,1121528812661841974),(83,873787398487720084),(85,4612194984565418975305),(86,132506655137993),(87,76171514123193772030501000),(89,1076489519061459095),(90,1044930232648515720),(92,123157383282747),(93,10182836931263069331474),(94,14020534418896506036332),(95,873797844385079445),(96,123708951306390),(97,873797844385112213),(98,1135039062929571936),(99,554663938721336888492933062809),(100,129206509404355),(104,213862192996398),(105,1013427026294808729),(106,128654135730282),(107,75263897367228772452204697),(108,1080990365681426472),(109,1040455223880523926),(110,75263491484806058702217270),(111,1747438439814627332),(113,873787398823321748),(114,106664910143639),(116,15385706070887359152226),(118,1612345298024783945),(120,1769956437951479812),(121,213860246470686),(122,217708537167902),(123,111228554858842235081687137),(124,215509513912350),(126,16712032314),(132,9298240003519054299231),(133,129206844031034),(134,14316384837782194454532),(139,1769950939722170372),(140,1121528264315084911),(141,77379554490087314971410584),(142,216060678782980),(143,76171514150166433943142420),(144,633898146196754209956684857496),(145,132506654941337),(146,14499577742232557813764),(147,93091309811315878329204756),(150,309517654434464394155909374002),(152,594279229125663114352330514581),(153,106665380077737),(154,1121528263711719577),(157,13135613073079688339529),(158,1135044008718286972),(161,1008916829731889305),(162,1121528264114577621),(163,873803341943267476),(167,1585320401322631193),(168,123707340431513),(169,15385399762888094793796),(173,136349643374647),(174,88521290514584),(175,76171514195250817655021736),(176,123708347179161),(177,8523301086196040802440),(178,1765473183785664542),(180,235231579674516340720154148868),(182,1039986903416344969218399502340),(183,544992186270965845),(184,8376912496917237589239450678476830),(187,136901680701531),(188,213862461562910),(191,126035128862781461175377924),(192,103366240927781),(193,14020606462196490149980),(195,9187518997331415728281),(197,1121528813870391509),(198,98967590576290),(199,8818354411384903893155),(201,229260322119787),(202,102816485318825),(203,1657386792662163497),(204,1139534415078531225),(205,23576045938032805247467550),(206,196819494387791),(208,127007083274403),(210,136903896236201),(212,616566682935558007948657262677),(213,136905304703029),(216,1873634348478849127),(217,940872212367848200133826412548),(218,1603340848153141321),(219,3542202753600092225566),(221,107598382906339412232339474),(225,623994323614131782596841660489),(230,70428046532839212619825289),(232,100066833662005),(236,563003835665784909),(237,76171514195257415865532541),(238,103366241132713),(239,136904768561305),(240,114857251058350690663276629),(241,136905305161840),(242,208922913775708),(243,1135044009993502844),(244,188182603630526434778720468996),(246,123157383282784),(247,4612194979067458134084),(248,1121528264315855017),(249,1769956439092584452),(250,8389533799),(251,9187487455641349595272),(255,130870204740245898366631972),(256,4868347817744526730097136465829973),(259,25692219515670119061798916),(261,136904701649065),(262,136905305702494),(263,4132435505867030642718),(264,264946674236686412472698241028),(265,122608902660249),(266,1711436583582212125),(268,1135039062929473620),(269,770095),(270,7139678080733871730044025103024132),(273,77380144848956864553386152),(274,139102851383354),(275,8117540287062723698850),(276,1589821251701587988),(279,131405465510039),(280,77682818958153849293316249),(283,5050889511435226848704674066374814),(285,1035928530884771993),(288,9187487472134024011912),(292,97318457409704),(293,76473745605119028430807193),(294,9298280532616427151513),(298,75263491489317905539367065),(301,116559507521589),(306,75263491146995400625152098),(307,129207246733370),(309,954852741670437013),(311,103916332425365),(318,136905372737749),(319,14497013910),(324,8006742712535601127577),(328,100616119713941),(329,264946674236744958718098243588),(333,132506655039689),(334,1135044011402985685),(340,98966248038441),(346,623994323983120707270722519124),(350,123709555138719),(354,1414164371814653978),(358,131952670105653),(359,213861924454430),(360,3615976216347537866802),(368,112162871140533),(372,130857454854339),(375,563009331009085466),(388,196825936879654),(390,139104932765865),(393,486442641329258546),(397,106393958312964498731548764),(404,136904768757913),(408,132506654728361),(413,1035941177416278210),(414,9187559539626552762537),(415,990909029500231833),(418,13134590733973237112873),(422,8523355142587386716296),(429,123709823819972),(430,123709354008777),(434,557140121178950016089791701152),(436,126455917781094),(437,126455112728678),(443,794655),(444,871582331471207830981475794968),(445,12215287960),(453,932357836096700611),(456,233659576410150),(461,77379554481080115716653208),(463,127005875314841),(464,1121519465001287848),(467,1121528813400580308),(473,123709555138713),(474,831994842449487004186045874184),(477,1135044010329178281),(483,8855450584058026361032),(484,9445818463006825767088),(485,633898146602663654818626011310),(486,127558852468902),(494,136905372663977),(501,14967070894),(502,16980582641),(506,1008921229322191048),(509,1080987069898653896),(511,8301926641564237709462),(514,136903963353284),(517,1603328202158407701),(552,132507192058014),(560,74961924220797439194628246),(569,126456051843135),(570,1121523315103834265),(574,196825936912487),(582,1135030261601239073),(585,1085496718316200105),(588,3800443657084633423922),(590,12483739758),(591,65592084914384825035800735),(592,139104396091548),(595,1013428677709832349),(599,139103053717676),(601,8265123229802445840438),(602,3449189),(603,9150512907099087233144),(606,131407411994782),(613,136905304703000),(616,15101321390),(617,8781690619464139595927),(620,66527702081572),(621,841850007206675450817648435240),(622,1121519467215880360),(625,136905372737705),(633,9187437925391297478809),(645,1008926177526276180),(647,109961363914805),(651,53332421337143),(676,136905372639401),(681,8265096208206829166646),(684,120960574496916),(688,100616455315607),(689,9445818456959444811977),(694,16711999689),(705,6510305335),(707,132507057873052),(708,8892375605650046607528),(711,3121521),(714,1135039062929260602),(730,1053968767917088808),(736,136904768659609),(737,1896066026765459524),(743,140754200305817),(746,1116991672023973949),(747,77379849651506592546889925),(750,1044962122244227267),(757,237501088940082),(778,208915598639149),(779,9335137998564702724284),(780,138549740634236),(782,139102448681018),(796,98966248038424),(800,1603340847549161545),(804,563009333156814868),(806,4612194985665668808784),(809,563016480385048635),(811,227055728476210),(816,139104327958586),(817,136351925076078),(823,231453774987314),(824,3615944689499939160084),(826,3252501),(829,3219739),(831,3547451),(832,120960574922953),(833,1612425570091360359),(834,1531274456545517588),(838,14020534404598760996956),(843,3383643),(844,1535780805556273177),(845,3416379),(848,810733705035440277),(849,1135039062929375304),(851,3383611),(852,3416411),(857,139103254085690),(858,6510305339),(861,508967238213476393),(862,62129588174889),(863,208915598680141),(867,3481929),(868,3514697),(874,544982289659494429),(877,544986138151632969),(878,3449173),(882,100616455331999),(883,8486502186286388273305),(884,1080992566852665416),(886,107603696140611235883851812),(890,3514721),(891,104465886945443),(894,4612194975768520573001),(898,209464213651524),(900,12544222869319833788441),(901,3481959),(904,3383659),(905,3416427),(908,131956831895646),(910,1607835650211070020),(911,563012083210747952),(914,3481969),(917,132506654793897),(919,136904701452441),(920,136904701550793),(921,99517077930132),(923,131957100691518),(926,4612172463818503004233),(931,12215189656),(939,6308716599),(945,1085498367583641769),(947,25502392365),(949,6815701749346197538292087801585689),(955,12483739742),(959,126455112319029),(964,139103322153108),(965,29621818896386251586707506),(968,117110136406169),(969,12215189625),(971,196819762864166),(973,1035920281661481000),(985,12080971897),(987,126458065084500),(994,139103254167648),(996,6913007695),(1000,3984978655114875707442),(1002,12147204133),(1006,12282282137),(1012,481941791286190135),(1014,113262516822174),(1018,9150409311109021220904),(1020,1004407182790541471),(1022,136351656640575),(1055,136905372278937),(1116,99517145047188),(1118,118760544854169),(1120,15705358435),(1123,1008922878186094661),(1124,127008694321353),(1125,208915598770229),(1126,208915598811189),(1127,7382458423),(1130,6896588785367528708635392838639698),(1132,114857251103393290651336806),(1136,3481957),(1137,131407344877727),(1139,66527030706212),(1140,1035941177416278213),(1142,1135039062929211444),(1145,1711499812279394396),(1148,1121528813467664553),(1150,136905372786913),(1152,1135006073419399292),(1153,127007888842902),(1154,23891599365),(1158,136904701305001),(1159,544996034964373574),(1160,7584145470),(1161,3416405),(1162,3984960641266122113097),(1163,107603253337730456816025698),(1164,3615944689499939045396),(1166,6510305342),(1167,117110606307481),(1169,127005875314838),(1170,17181909205),(1171,16712007893),(1172,3416445),(1174,127008492773526),(1176,990910679573176515),(1177,208915598639163),(1178,647230),(1179,136903694819497),(1182,116560312827945),(1183,136905372737737),(1184,12080971928),(1185,3416421),(1186,1053968768856211510),(1187,123709756735638),(1190,1630365194897940554),(1194,1135044010329153737),(1197,196819494158374),(1199,9187559540176308576425),(1201,1121520016837247113),(1203,972882533544042632),(1204,208915598581789),(1205,1135044011403051232),(1206,23892639749),(1208,777459896384585245913946480666),(1210,208915598811195),(1212,3615976216347537907748),(1213,770103),(1215,901175),(1216,544986138151632964),(1219,132506722296015),(1222,1957950),(1223,3407993),(1224,4612172463818167459913),(1225,544982289659535380),(1227,66527702114372),(1228,77380144848956314797605033),(1229,9298167936026860560442),(1230,9298280536465456144553),(1231,117111277412505),(1232,13135613054937746448420),(1233,1071984270166532259),(1234,139103322218668),(1236,1878054926186668085),(1237,8892375605648972603550),(1239,563009331613106212),(1240,128658297012318),(1241,7382745147),(1242,3121273),(1243,68727597793372),(1245,123156577386551),(1247,208915598639157),(1248,1715922041267961876),(1249,208915598762076),(1250,29319919527918515347955737),(1251,126455917600820),(1252,1040435979809530006),(1253,1071983718397690025),(1254,1531274456948449353),(1256,195720251088973),(1257,128655075254378),(1258,1080992567657971796),(1259,1603343596932210761),(1260,136905372664009),(1262,136905305579689),(1263,136904701304985),(1264,136905372541081),(1265,13577312604388260913200),(1271,7584178270),(1272,127008492921033),(1273,901179),(1274,7584178235),(1275,1044962120432017571),(1276,1071983718196240547),(1277,66527702040612),(1278,104465886994601),(1279,544989436686442532),(1281,1531274456545771593),(1283,1585320401457348633),(1284,1153058409979510953),(1286,140754200436905),(1288,770107),(1289,208915598770235),(1290,3449191),(1291,7584145502),(1292,12987016787982040137801),(1294,16712007881),(1297,1616842849465811012),(1299,17181909145),(1300,1603340847884443689),(1304,4612122919274463854624),(1306,1711436584052023349),(1307,1053944575775555645),(1308,7181492318),(1313,843823),(1314,122608365813934),(1315,6936790979877899223113),(1318,127006345191593),(1319,116560715694164),(1320,16711753897),(1321,208919893876849),(1323,1053968770869878868),(1324,7382769755),(1325,58830785093723),(1326,1711436585126076507),(1330,1008926177526521949),(1332,102816619552937),(1333,6510043167),(1334,8781690632659420176586),(1335,123709957939398),(1339,140754200207513),(1340,139104864895082),(1344,12752183449),(1346,122060287697049),(1347,122060086370457),(1348,195720318345284),(1349,140754200363221),(1352,1531277205727518793),(1354,12986944728738130665545),(1356,229256563843149),(1357,1080990369439408224),(1358,9187478464378503086104),(1360,12101424440460393652249),(1363,1603340846676647972),(1365,193520556802127),(1367,136355146301539),(1369,8523395661787611512982),(1370,1080966177231274096),(1371,127007083389081),(1372,123160000020576),(1373,1080992568462663776),(1375,132507124949193),(1377,128654940856372),(1381,209463542431794),(1382,1053968770064572488),(1383,1117021365884354671),(1384,196271215050812),(1386,9150544393257640968216),(1387,11275534457),(1388,208915598368813),(1389,123709957791897),(1393,1071983718196240559),(1394,12101392913613734617113),(1397,2892123),(1402,1531274456948449348),(1404,11584834534455803854867),(1406,1711436584387567645),(1408,7584178238),(1410,7583785007),(1411,14020480361403232649300),(1415,12765570287955625025562),(1417,1135039062929227830),(1420,1080990364607684632),(1424,1342130966160039973),(1431,6912958543),(1432,103366241099939),(1433,100066832859189),(1439,1531278304836354068),(1441,132506923622601),(1442,68727597793340),(1443,77380144848956864553525421),(1444,66527030820914),(1445,68727597662268),(1449,136904701575337),(1451,117111143178393),(1453,13355938164705535516714),(1455,1711436583985127484),(1456,1531274456545771587),(1457,4612172461069388365874),(1462,131954214576300),(1463,72544072396893105446748296),(1464,131954080358574),(1466,1585320401457291293),(1468,1135039062928982040),(1470,954870333856481429),(1472,1004412131129745566),(1473,1135009372893061174),(1474,990910679572979865),(1479,1958079),(1480,1711436585126027349),(1481,563012082405703748),(1484,954862637811957911),(1487,1053968768722395188),(1488,122060287893705),(1489,88521290481813),(1491,107603031922717144818294820),(1493,123709890928812),(1497,1135028614817333413),(1499,8117540287063462060180),(1502,128653061988458),(1503,12215058553),(1504,136903493492905),(1506,1121523315909574863),(1507,1013427025690697876),(1508,1878069771338784859),(1509,1080956279747117109),(1510,72544109506560082629173384),(1511,103914654646424),(1512,1013430876733087897),(1516,138550679928895),(1517,9445818463005819003055),(1518,130857387450534),(1519,109963645616191),(1521,855784545655709849),(1522,1004412131062767782),(1523,127007083389097),(1524,1139527815861182617),(1525,120960574726297),(1528,7140240110045289805723028951760968),(1529,12483739711),(1530,16644489396),(1531,128654135984234),(1532,1035951072080650336),(1536,13893099706),(1537,68010268667058955740266654),(1538,14020561426196525269084),(1542,871570240589225271613673144372),(1543,1135043461243666541),(1546,102266662002749),(1548,231455587131428),(1550,138552223965370),(1552,16644489269),(1553,1135043461647220856),(1554,1711499815500619836),(1557,1117002666804420677),(1559,7822243745501602414744),(1560,138550546071676),(1561,140754200354985),(1563,7047444459011712516232),(1566,4746579074049701650113707457028155),(1567,131957100691567),(1568,1117009269243183173),(1571,1135030266031145053),(1573,633898146602654643769402818728),(1574,128655343566911),(1576,1135017065582338117),(1578,102767992727026588422127636),(1582,102766959763461580337676370),(1589,9298167936026592124982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x311c25c848d09bd 0xd041ff8437113e 0x9ac0c881a312b6 0x9d46178b99025e) (w 0x1bc43838619011a 0x229c2808a4702a6 0x79c00483fd18a2 0x4f443d80271112)) (q (w 0x2344868618811b 0x984376408d827a 0x1b7c470890d023e 0x211448080b70826) (w 0x314443d8817011a 0x79c00483fd027a 0x20fc046c0271112 0x47c09a81c2823f))) (q (q (w 0x79c004887b004e 0x259c5c0411f811a 0x2a0445e8a85050e 0x47c018844b01c2) (w 0x3e2046c13d011a 0x30c208fc0950436 0x24dc013808d02be 0x111c4ec808d088e)) (q (w 0x144f94027811a 0x17f409ec003011b 0x9c0a9c3ed0c02 0xe040e9806a82e7) (w 0x15742af8257070a 0x9a0e1c7110cae 0x136c40f41e78c02 0xfb42fe808c8467)))) (q (q (q (w 0xff437e8870811b 0x2ae400442358902 0x226c41282350d7a 0x231c3058023133a) (w 0xb3c0864235880e 0x1b743a78b2f012a 0xff4203877918ba 0x24532850103b2)) (q (w 0x101c11a804f112e 0x434146883a821b 0x213c1dd80d683b3 0x101c305844b03b2) (w 0x764151880c83b3 0x2872086c10d1076 0x2120ecc10d0a86 0x3140ec810d0c16))) (q (q (w 0x16a086c1d90c16 0x1df403241d98c0a 0x23b40e8803503ea 0x2425d860b02be) (w 0x7920e8c407009e 0x8d649481f58c0a 0x8f6086848b03e9 0x134088820f09c1)) (q (w 0x19bc33d809d020a 0xef409b850101f2 0x86c235846d08e6 0x1a5c37a86250c52) (w 0x8f43a787490ea6 0xff41ac848b0006 0x101c02780090976 0x29442b681d10b7e))))) (q (q (q (q (w 0x2425d8a11021a 0x434203856d009e 0x305401188f2809b 0x101c309804f0c0e) (w 0x4462c18848813b 0x1bc43a780a109bd 0x4444e689130dba 0x3e2050c48b0976)) (q (w 0x44c10b81070cf6 0x100416582b9056e 0x29ac20784170bd2 0xc1968aab093a) (w 0x1d3c36e860717e6 0x1d4c37a87490d4e 0x1340508011013a 0x20d204ec10d0916))) (q (q (w 0xa54146881f133a 0x274027860b1092 0x43420380a10022 0x2734566404d809a) (w 0x12ec3848c0c813b 0x286004801306f2 0x1b74203890d009e 0x41e3a986f50e9e)) (q (w 0x277435181091431 0x1bd408389df006a 0x27740f041078ea6 0x13430589df006a) (w 0x44650b88d4806b 0x4de50c86f30dba 0x1f2410d814f01e5 0x244c36e86f102da)))) (q (q (q (w 0x1e0c45184cb0026 0x12ec1fe848b026e 0x434203804f0012 0x21cc50b8876826f) (w 0x13c00484bb026e 0x184c0fe8035121a 0x122c52881070c1e 0x134086860b080e)) (q (w 0x7943028182806b 0x289a083c10d0916 0x12ec088860b0c7a 0x13c004801307fa) (w 0x1d3c36e810d080e 0x2dc4034013820e 0x13740504111906a 0x1bd400989df010a))) (q (q (w 0x41c3a787530dba 0x434245860b006a 0x180c09e4013809a 0x43425d80110c0e) (w 0x76c301820c8023 0x134305890d0022 0x24c2a785f88023 0xd6027860b02be)) (q (w 0x55406f85811321 0x2a5407987830996 0xbec17e8a1709be 0x8043e486290112) (w 0x6a452880030d46 0x13c00484bb006a 0x101c24580130022 0xe9a008c10d0c16)))))) (q (q (q (q (q (w 0x2002009c011080e 0x270c0b840359502 0x281c37886ef1252 0xff400885bf006a) (w 0x122c00980090976 0xd628d804d021a 0x19ec08b804b0209 0x2d8c07c825304a2)) (q (w 0x11b42ad83850706 0x1a5c0b8805b08d6 0xd44df87490c0a 0x18a410d809505da) (w 0x442df851b14b2 0x12ec508800307fa 0x43424580130012 0x203c51c8810806b))) (q (q (w 0x1b7404e854303be 0x27143a786250c0a 0xc1fe8011137e 0x4c00484bb1422) (w 0x12e01a810d0916 0x281c41a89e11001 0x1d4c36e86f5139a 0x169408f404d8e9e)) (q (w 0x1d9c07884bb14b2 0x20f402689690d7e 0x44245804b0eca 0x43400980090976) (w 0x25c05d4011806a 0x10442368a0716ea 0x1d4c36e86970dea 0xd61fe874f0e92)))) (q (q (q (w 0xd2025c48b0469 0xc2c07a8b5f0cea 0x12c37884df1556 0x122c314821b012a) (w 0xc008825d0976 0x4c00484bb1422 0x16c07b4011821a 0x14fc00281e50b1e)) (q (w 0x24dc49f815e8027 0x20c0d5403588b2 0x101c008803511da 0x116449b856d0c16) (w 0x12e008893f0022 0x4d2026c0870021 0x20e008804d0096 0x18dc09a408586f6))) (q (q (w 0x28d407e40878b9e 0x16c36e874f0113 0x120405b864918aa 0x2458c88ed07fa) (w 0x101c30581a5121a 0x2160258083010a 0x2102049c6fd1795 0x24c24083fd0dfa)) (q (w 0x12041fe80850106 0x15d432440938012 0x2404988770222 0x30f2049c04b0106) (w 0x2ad4301805b0232 0x21404986070006 0x23f402740858096 0x24e0428011080e))))) (q (q (q (q (w 0x1b4c07882d301f9 0x2d7c1ce8581076a 0x1d3c55081e51722 0x103c36f86dd0d8e) (w 0x200440c832d0072 0x12c26b8765106a 0x18dc50685bf0106 0x12041fe80850022)) (q (w 0x79201cc0930012 0x22600484810112 0x8cc287817d1341 0x2243a784b50dba) (w 0x18dc50680830096 0x12041fe80850022 0xe601c80930012 0x23ca041c0611895))) (q (q (w 0x120402681e50c0a 0x182c50186a2810b 0x24e24089cc8113 0x24c40382ad103d) (w 0xff4240808916a6 0x1d3c36e804b009a 0x4409a8443010a 0x2e62042c04b009a)) (q (w 0x101c25a8ba702ea 0x22602d80390096 0x394139813104d5 0x309446782c31706) (w 0xd4c08c80890e9e 0xc2178bc50c06 0x13c3038947098e 0x110c09a80850012)))) (q (q (q (w 0x12c30584070022 0x96a008c04d0072 0x86431b84431412 0x3a01cc0110c16) (w 0x136021804b9782 0x1dfc042c039089e 0x28a434188288113 0x1d3c50a84b50072)) (q (w 0x134044805b1196 0x3f2044c039089e 0x2160448085059a 0xe6042827d0071) (w 0x265a042c1571461 0x11fc2354089865a 0xe40b940938702 0x17740728432813b))) (q (q (w 0x11041a7853913ee 0x212c23a80dc8143 0xcf440d40bb8022 0x212c05d8803055a) (w 0x2c4c2df84d70022 0x5ca05dc60b0b7e 0x29dc06ec84b0022 0x3de2e080dc81eb)) (q (w 0x213c05d830d10b1 0x2f045a98855013a 0x37422b8b330a8a 0x2e4c42c409d81ee) (w 0x108c23b82310642 0x21544288501170a 0x3dc22b854516a6 0x3d606e80cd01ea))))))) (q (q (q (q (q (q (w 0x13cc2a1824b1625 0x3dc06e80f5030e 0x3d404e883081eb 0x3d618680dc813b) (w 0x215207bcbc101b9 0x216406e85490176 0x2c4a05dc0f501ee 0x5cc22788f90c16)) (q (w 0x2ee06e80bb109e 0x5cc008800f1095 0x44425818b0ada 0x12ca06ec0bb02e6) (w 0x211c42480550bfe 0x200c3b4860100da 0x4442c884f013a 0x14fc2df895f1096))) (q (q (w 0x212a02ac0dd0176 0xfb442c80110a92 0x200a02ac05510aa 0x15440d809d055a) (w 0x2762688ada80ab 0x2444982a51071 0x1154063833e8177 0x14040ce8028818f)) (q (w 0x29ac249888d01bb 0x1c2c57e8ad9111e 0x1cec3a089290326 0x222c44987750bde) (w 0x202a07ac0bb0012 0x3d413340f78562 0x17bc39d8193111e 0x3d605d80091126)))) (q (q (q (w 0x3dc05d8a53123d 0x22442f7873b1252 0x3d6004889301ea 0x3d407ec2991099) (w 0x102a07ac0091126 0x103c20b80a90302 0xcb436b809e820b 0xb64187810500a2)) (q (w 0x15d42bf86130586 0x24a437a8615136e 0x1cec3a189431226 0x311c05d87750bde) (w 0x222c07a887d0c16 0x208a028c0091126 0x224c028809f855e 0x27c44940518012))) (q (q (w 0x3f402881510012 0x224c07b80091126 0x24c411340518012 0x27e426983fe813f) (w 0x14444a400b8016 0xfcc220811a80a3 0x3d60bc88ce8177 0x6b4399892d017d)) (q (w 0xd044ad888c81ef 0x1f7421b89230322 0x1c2c50884b901c2 0x208c40580450e82) (w 0xa6415782b1109a 0x14411280091126 0xe141c0806a8013 0x1460018868808b))))) (q (q (q (q (w 0x2092035c01103cd 0x226c41d88990d76 0x18f4619821881fb 0x258a082c0270022) (w 0x2d4c29f8bcd0652 0x4453481050432 0x2a044044105804e 0x18a426f82ed02b2)) (q (w 0x47a083c7530dea 0x185416c80f1165e 0x142c08386bf0c26 0x311c3b980091102) (w 0x414271887f0c0e 0x41439580270022 0x295c31241058c02 0x8c52d8880820f))) (q (q (w 0x56451882d5106e 0x4443f80d71012 0x4342b68106821b 0x4444189ef110a) (w 0x440048c470a16 0xab44044107804e 0x4460088135021b 0x10c088856d0431)) (q (w 0x208430381070886 0x41430080270022 0x76c01340438c0a 0x41e0c58144820b) (w 0xb7c00c82ff0029 0x153c15e80a306ba 0x113c30588ed0bf2 0x9f402181070072)))) (q (q (q (w 0x10c227804d0086 0x10c011829c802b 0x83200cc0150c16 0x181400280fd0976) (w 0x5400c8009121a 0x14dc49380428033 0x99444b40198032 0x136460805b1132)) (q (w 0x1d4c37a8a390635 0x244004847b1386 0x16c5e486f108f6 0x13425d80918012) (w 0x10c13d8605014a 0x13600a80190012 0x18f453b86050121 0x182c0268109018a))) (q (q (w 0x79c02180150032 0x296406240158c0e 0x181400286268033 0x23f400a805505e6) (w 0x10c2c1887e8087 0x181c004801500aa 0x152431e404d80d6 0x246026853f1516)) (q (w 0x134048818b001d 0x22026c6010ada 0x160c4dd40918c0e 0x10c026801500aa) (w 0x160c02a40438122 0x181c004887f002a 0xf7410c404d80d6 0x5cc22180a38c16)))))) (q (q (q (q (q (w 0x136021806b009a 0x23e40078359006d 0x13201bc30d087a 0x10c00c406b8a92) (w 0x7c40048605000a 0x10c01b806b0c0a 0x152002c04d061a 0x15200cc01512fe)) (q (w 0x642da8015052a 0x1600286050086 0xc3a384f30171 0xe44764015800a) (w 0x6639881730c16 0x109a01bc6030011 0x3345d9820904aa 0xab45bc8791123e))) (q (q (w 0x6439881e30f36 0x113c0b9860b000a 0x3e13e804b001e 0x182c01a80870219) (w 0x3c0b980111042 0x440078821127a 0x44051401982e6 0x64105844302e6)) (q (w 0x141d0400f801e 0x5201ac00f0033 0x23040744015801e 0x40415d403980b6) (w 0x14541d88b2101e6 0x101406f8321046e 0x6c23b84870d26 0x3c3468a430596)))) (q (q (q (w 0x250c48280090d36 0x3a42bf892915b2 0x6e00280030a02 0x39c00d847b1265) (w 0x1554301827f0012 0x1400180270072 0xc1788929087a 0x140bb401b800a)) (q (w 0x2094156880c8073 0x2fdc30180090072 0x2bc00a801b0362 0xfb4018800f006a) (w 0x3c01a80af06d6 0x43200ac3ed0062 0xa5441b805503ee 0x3c00a88210542))) (q (q (w 0xfb401380110062 0x35c2a785c0802b 0x6e00a800f1282 0xc41398bb30399) (w 0x1412080cd0f22 0xc62e08457001e 0x21fc018800f03d9 0x3c40680270022)) (q (w 0x44126887e8063 0xc4007880d004e 0xbc458087c48063 0xfb426580050006) (w 0x27ca018c00f0062 0x17fc00440359536 0x11e00780468087 0xfb400280350005))))) (q (q (q (q (w 0xd643f8011004e 0xd4486829700a9 0xd60078031008e 0xc401a82ad1049) (w 0x8c0364031801e 0x3c4b540358e5e 0x180c009404b8046 0x17dc4928071110a)) (q (w 0x4401881050c7a 0x12c29f800f004e 0xc04680350046 0xa4c2ae4013800a) (w 0x1ad400440238abe 0xe601c8008806b 0xc01886030069 0xd4018404b800a))) (q (q (w 0xe201ac0050006 0x255201cc031009e 0x4c007804f0bfe 0xa7415a4035806a) (w 0x12c009800f000a 0x540a980270022 0xe200ac013006a 0x4c00a8035808e)) (q (w 0x5600780190027 0x284425c828d1539 0x4c2a488370546 0x9c00880050006) (w 0x4c00780b907da 0x52008c0050006 0x9e01a8019921a 0x9c00c80130035)))) (q (q (q (w 0x111c49b80b88033 0x3c00280030032 0x277400440038026 0xc02a80110b06) (w 0x2eca001c0150062 0x247c3c88be905c2 0x112002cb570756 0x21a4455810301fe)) (q (w 0x215a007c0030f0e 0x460018bbf02b6 0x3012002c00517d5 0x4e44b88a708f6) (w 0x14200ac2d90109 0x6e50880198c0a 0x227400d84bb006d 0xc2a8401b8006))) (q (q (w 0xc6001854a804f 0x205201ac0031149 0xc42140398006 0x11e0018886808b) (w 0x22ca025c00310f1 0xc31d404d8006 0x15600188ae809f 0x22aa035c00310ad)) (q (w 0xc3c3406d8006 0x216001889c80e3 0x29e2043c0031059 0xc56a408d8006) (w 0x29600187f48147 0x3082057c0031845 0xc2ea40b98006 0x35e00187fc818b)))))))) (q (q (q (q (q (q (q (w 0x303a074c003096d 0xc61540fd8006 0x41e0018c40820b 0x2aba084c0030cc5) (w 0xc04c410d8006 0x44600184608133 0x2fd2034c00300d1 0xc56741178006)) (q (w 0x2d45b68a4c8007 0x200205ac1a702c6 0x46608b82b10fba 0x10dc1f5891d0011) (w 0x1ecc08b81a301c2 0x1c2c4e38522823f 0x47c1a085ef0e82 0x384491836905da))) (q (q (w 0x45c0c882b11002 0xac44008a810f66 0x46641d81170232 0xf601e85410169) (w 0x1d8a05ac2a50231 0x1ecc043411988a2 0x4c65de806c823f 0x1a0209ac9d300d9)) (q (w 0x13446014137895a 0x7e00f81e8827b 0x24a0a2c021040d 0x113401d409387fa) (w 0x53e1e383fa8077 0x22090c05f0241 0x131c00441538936 0x43e231810e8013)))) (q (q (q (w 0x13520aac4630725 0x124400a415788c6 0x1f741158a80802b 0x13445d0800c82b7) (w 0x14e41e6415f8882 0x1ac14a808682c7 0x2b2c5af416d8f26 0x15a402a417387fa)) (q (w 0x1ad4042417780da 0x10c0c0c05102fb 0x1420c1c0fd0c02 0x5f60be81878c02) (w 0x3da0c5ca070109 0x56c3ee80e1148a 0x8a450340f79502 0x3920c9c3fd08f2))) (q (q (w 0x39c11789ab17ba 0x248c29d81a71802 0x75c04c419d949a 0x5e431341a583aa) (w 0x24d407c417986ee 0x3e631385a306ee 0x137a0d4c699081d 0x1a0d5c46b15d6)) (q (w 0x45c06681b18242 0x10e425286350842 0x159c07e81770c2e 0x130407941cd8306) (w 0x155c0ea80df0c5e 0xae415b810101fe 0x155c46740ff8d56 0x40407a80de83a3))))) (q (q (q (q (w 0x74415f82b7022a 0x19fc2b9857100e2 0x10c17c83fd0bd6 0x11c035806d021a) (w 0x3f40348051039a 0x16c300804c81eb 0xf542ec40f581ea 0x129407e411587de)) (q (w 0x175c1e783ae839b 0x7360e6818283a3 0x26620edc353063d 0x1b1c5728087048e) (w 0x13bc1a0840f0dbe 0x2b6c15e84370072 0x284025804708ee 0x2a8404341df81ce))) (q (q (w 0x176c36383d90a76 0x103c12186df0bbe 0x77c01c800d08a2 0x284025810715b6) (w 0xff44d2863508ee 0x9a0efc04702a6 0x13bc5ed85e313fa 0x18d428f8341085e)) (q (w 0x78601a89a50486 0x2ec0f081071445 0xff431a8477001a 0x78656d804702a6) (w 0x17642ef8247004d 0xaf447184ef0882 0x269431a810d03c2 0x159c07e81df0006)))) (q (q (q (w 0x7360e680f50306 0x61e31782f1030d 0x3f20f0c09100a1 0x78e25c8003030e) (w 0x90c2ef8593030d 0x159c26880fd134a 0x73427384e90972 0x38405d41cd8306)) (q (w 0x11203fc07f0182 0xb440ba824f04e2 0x12c023832d12f2 0x1fc300805107fa) (w 0x11dc25280470c6a 0x1b428481e302a6 0x3d40e680fd006a 0x40c0d240bb8306))) (q (q (w 0x147c16282b70686 0x26a433787070d56 0xb0c1728045049e 0x180402882f10176) (w 0x61c261807f0096 0xd4001850903c6 0x1b40e683b101ea 0x11c1fe89a50c6a)) (q (w 0x60c07e8153094a 0xa9c13c804480ff 0x554033803916fa 0x21c04084d114da) (w 0x177c12382050406 0x12a4255807f0b5a 0x18d42528153134a 0x159c0e683ef01fa)))))) (q (q (q (q (q (w 0x92203fc0f50306 0x177c2ec82050a76 0x2ee04083ef0b5a 0x13ec27a8289179d) (w 0x3045f28ae28183 0x173403e8bdb035e 0x188407a82230492 0x159c0c1863500fe)) (q (w 0x4fc0a089c88183 0x52c4e4413f89f6 0x914006813f029a 0x188405d80f50182) (w 0x159c0c1863500fe 0x13ec0a687f88183 0x178c22885270dca 0x18d407a80c10bbe))) (q (q (w 0x3062b3807f0306 0x69c04d82a70071 0xa1c022851b014a 0x293411787628137) (w 0x5061508086827f 0x4bc022809b027e 0xfc403180070256 0x188405d80f50182)) (q (w 0x159c03f81830c6a 0x29429d81c68137 0x81402282a1010e 0x146c04d820905ca) (w 0x60c31a862101ea 0x22a04dc07f0ace 0x11440d78bdd02b6 0x10e414d82bd001a)))) (q (q (q (w 0x15cc33780fe8177 0x1b4038810d0ae2 0x3f2060c045049e 0x6c4350409b8136) (w 0x10e431a843302c2 0x2d1a07fc789025e 0x23a401d83f306ce 0x1e2420e812f01fe)) (q (w 0x4ae31a86210872 0xa2c27f80e1179d 0x188410f812f8882 0x18d41f98bdb00fa) (w 0x177c116812e827f 0x18841f98bdb027e 0x11203ec07d0c6a 0x9c04180070542))) (q (q (w 0x112097c635010e 0x1f7401c413f8546 0xa0a0a5c1a3027e 0x18d400383f117b6) (w 0x1f4097814b0346 0x159c03f86350c42 0x26c07a818301fa 0x4fc04e803880fb)) (q (w 0x4be0c180f500fa 0x9240e08561050d 0xb941f885df0bb2 0x342de812f000e) (w 0x188407a809b00fa 0x1fc07e81830c6a 0x3bc148407d8ace 0x3be13a84fb09ea))))) (q (q (q (q (w 0xfbc0e081bd022a 0xf240df80ee822b 0xa0c14281150796 0x177a077c3ef0102) (w 0x92401383c903a2 0xb9460080ef0106 0x18d43108601000e 0x13d2013c3ef0102)) (q (w 0xff425c80470872 0x14417880c10c5e 0x188416186010086 0x9c1f780030c6a) (w 0x1fc04d80fd00fa 0x5dc2b3818301ea 0x1f62ce8164804f 0x1da03fc3550a59))) (q (q (w 0x151c02040819662 0x262041c1c5038e 0xe0c00782c915f2 0x7542ae80710046) (w 0x14403680270abe 0x8e48e8042801f 0xc4c190835b020d 0x26e2aa80270a12)) (q (w 0x11dc2aa80271229 0x54c252804707fa 0x130c00740c18096 0x14417889b303ae) (w 0x1554013855d070a 0x1aac38a8b5b0c02 0x7ac2aa80270cde 0x54c252804707fa)))) (q (q (q (w 0x3e4d2859f0a12 0x110415e8a850235 0x14403489b30972 0x3041f9800f0c02) (w 0x12a007c6350b3e 0x195c37c81b5015a 0xff42aa8027021a 0xd40a984a5008e)) (q (w 0x3063008069001e 0x129427383ef03bd 0x77a077c9a50b16 0x17642d6824309a2) (w 0x162c25286350bc6 0x3040078035134a 0x304007803501de 0x3be38e81b48183))) (q (q (w 0x30429c804b020e 0x11c1fe800f006a 0x9c23b8153094a 0x9c077400f8aaa) (w 0x41c02580470aaa 0x245402540c18142 0x12e42b180ef808e 0x30401a80031366)) (q (w 0x15540078635004e 0x158a060c04707fa 0x18d404d87e90972 0x2fa40b6409b801e) (w 0x43c05340f58022 0x22e409980e5093e 0xe419a82ad010e 0x12bc2ac8421084a))))))) (q (q (q (q (q (q (w 0x824171800705ce 0xc1a07ec27504e6 0xa1c0e281490442 0x27c099819f022b) (w 0x1bda08dc41b066a 0xc1a08ac19f022a 0x1b2097c281186e 0x2940068a390192)) (q (w 0x39c097828313fa 0x28e404640c9810e 0x1dc0648923006a 0x10e404284bb022a) (w 0x1c137811b083a 0x33401c82ad010e 0xd2046c0f501fa 0x292064c9231472))) (q (q (w 0x2f744d840a59472 0x2941418c01045e 0x10e404284bb0192 0x6140368063013e) (w 0x9c42fe81dd0102 0xab404380cf011a 0x3d407e80cd0072 0x23617281dc8103)) (q (w 0x23425786010101 0xe402082ad010e 0x10c07a80fd019a 0x109419b80068103) (w 0x4dc03140c984e6 0x23425780c9019e 0x12bc5db408d8102 0x247c22a8209000e)))) (q (q (q (w 0xab401c8791019a 0x206040808d010e 0x2360208031039d 0x2f4431a84390241) (w 0x33c25040c9894a 0x32400382730c42 0x2b5a064c4a50c6a 0x9c406780630312)) (q (w 0x204003891f04e6 0xac40478812800f 0x9c42fe81750262 0x33e0648081123e) (w 0x5d404785fd0261 0x23e04080c91026 0x2340e581a316e1 0x3245b780410062))) (q (q (w 0x2b5c01d8041019e 0x17c03080f50102 0xac40474031800e 0xc60cc80810062) (w 0xee00384ad17d5 0x4cc0538147021d 0x22e4212833501ca 0xac4403405f80be)) (q (w 0xac448e880c80c3 0x106c215838a811b 0x3437b809f00ee 0x1de14289fd01ce) (w 0x232047c1850229 0x10c02f807705da 0x12b401880f50c02 0x20401d8ad7000e))))) (q (q (q (q (w 0xc604f8062800f 0xee03c86010211 0x17e028807913e5 0x27ca031c3a9029d) (w 0x26c203bc8611576 0x2fe444c40818976 0x219a040c6010102 0x59c00f409f85e2)) (q (w 0x3260038116814f 0x1082067cb0100d9 0xfcc1cd84ff0252 0x15406b80ce81eb) (w 0x3f61588638819f 0x2844028410f800e 0x18c27b84b9021e 0x2e8c30084a5083a))) (q (q (w 0x3243c48439057a 0x10c425c871880c7 0x63c4fc410f9206 0x10ba08ac34f0342) (w 0x45438c411b86ca 0x43c35080e500ba 0xccc006811b0972 0x1074300806306ba)) (q (w 0xaf45d18007094a 0x18e3c480c90872 0x32403184390765 0x129422680f480c7) (w 0x68c0e440f58c6a 0x6342e885d30f66 0x4f407f805d0c2e 0x5c18c805709fe)))) (q (q (q (w 0x18d40458ba30082 0x18c06482bd0f12 0x1c2528439083a 0xc6405d833a821f) (w 0x107431a88bd00ce 0x722033c439094a 0x21c05285d10ba6 0x12e41508617031a)) (q (w 0x11403680ff00ba 0xc6402b84ff09f2 0x2e8c020810f002e 0x17f400380670116) (w 0xaf43c480630c6a 0x129421c841d0192 0x4ac06584a080af 0x129405080f506ba))) (q (q (w 0x32403180570f12 0x1e00380b500af 0x10c00380570301 0xfc1a640078c02) (w 0x27e44e5815701ca 0x27c41a78ab701ce 0x1b5406f403f9206 0x168c02183fd01a2)) (q (w 0x245c4e889f30ae6 0xcb4281873b1286 0x21dc43388850bde 0x180400380550f06) (w 0x165c4eb8a4e80af 0x17bc39d89430dd2 0x1744fa805080bb 0x15e300800700ae)))))) (q (q (q (q (q (w 0x4d406a839f0261 0x15c626873700da 0x1f202bc5fd0c02 0x544404405d823a) (w 0xd5400540639042 0x2e17f80e90b62 0x2322033c2a30071 0x219c508807d8972)) (q (w 0x22e43389f3187e 0xbb454082b11009 0x165c4f9849d1602 0x284403e8736814b) (w 0x22c0528865189a 0x2ee26888c88117 0x15c300808b00bd 0xf404340578bfa))) (q (q (w 0xa8c05c82a10072 0xd3c57180ba807b 0x22c05980da8117 0x2cc2d984d08167) (w 0x24217408b8116 0x3f40a887b28167 0xe40a880868173 0x127205dc2a30542)) (q (w 0x1a6c161864112e2 0x2a439d82771286 0x18a42f7817508ca 0x140c4ff86db1326) (w 0x214c423884907fa 0x1c05682991096 0x2fcc02b81170086 0xa644a240c98c02)))) (q (q (q (w 0x17f4064860117e6 0x2b43e8804a8193 0x10c0368047004e 0x1c02b860100d2) (w 0xff404d40ad8192 0x180402880690086 0x11c02b80ad006a 0x324036806b000e)) (q (w 0xcb43b5409b8bfa 0x1cac07b8ad6815b 0x32604d80570c02 0x264a065c2a5106d) (w 0x20cc42d8805016e 0x189c2c98762816f 0xe7c1fe80b705e2 0x32405080cb0f66))) (q (q (w 0x15c00386010086 0x295c52740b78136 0x1b4403a80ac8193 0x3445ef88050336) (w 0x290c01289f302d6 0xff45a4859f0f2e 0x1c2c363873b1286 0x1d62f780950e82)) (q (w 0x29ba056c2b1101d 0x167c48780750682 0x2b6c09884d7015a 0x9ec4d884b90982) (w 0x1c06485bf1182 0x10c05b809b00ae 0x7fa03ac5fd0c02 0x7cc0e9817b0472))))) (q (q (q (q (w 0x1b243b586d301e2 0x11fc0da87010e06 0x12c08280390906 0x21c05080f70182) (w 0x16fc26b80450e56 0x11c038809b00ae 0x1440368027000e 0x2de300804300ea)) (q (w 0xa84043839f00cd 0x26e03a809b016e 0x96424181c30df1 0x1f4419689150a22) (w 0x158c02583fd0a12 0xc02189b30972 0x1804028809b006a 0x1c02380710c6a))) (q (q (w 0x1b402b800f004e 0x204a007c5fd00ea 0xd3c21784490562 0x140c39d8943122e) (w 0x27c2f786290972 0x44c34240579152 0x7cc09282b70576 0x5e407c855701be)) (q (w 0x1cec489869b13e6 0x15c2b885730bde 0x1e0c454809f10ce 0x8a02bc9d51136) (w 0x3c03b80a5189a 0x1c007860100ae 0x30fc4f986608047 0x1804052886480af)))) (q (q (q (w 0x8c61f89f300ae 0x15e06b86268047 0x8e2fe80230075 0x10da01dc9f30d65) (w 0x1f7407081910612 0x2341cf882480eb 0xa644274077855e 0xec25d862300ee)) (q (w 0x20402184bb001e 0x1aca01dc00f0086 0x187203bc00f1422 0x2fc2040c0071422) (w 0x1cec48984791522 0x24c03b87430dea 0x3442d086d10102 0x1cec35480230b7e))) (q (q (w 0x5c203bc21b0c4a 0x22641fe847902de 0x16fc00380771106 0x3c04a803b0046) (w 0x1e2f787390086 0x8e09181b50095 0x72007c00f02f9 0xd3c58789f701f6)) (q (w 0xdfc35481db0a72 0x2a43788321020e 0x64c0c581a90356 0x11c23c83fd02b2) (w 0x3c021401d810a 0x47a003c5fd000e 0x2b0c320400f8552 0xee003884500b6))))))))) (q (q (q (q (q (q (q (w 0xec24982b31031 0x20d42f7873b1286 0x10e05088371002 0x1de00382ab102d) (w 0xaac4088089100d 0x1de050807700b6 0x3e03b8493001d 0x5fc000810b1105)) (q (w 0xaac40440018e76 0x2322007c043001e 0xec5c888350012 0xee003884500b6) (w 0x1cec021c02b006d 0x3e007811680ef 0x3e007813f0071 0x1cec4a189290075))) (q (q (w 0xac39d403b8bde 0xee152803a8103 0x3c07580770bdd 0x1c42287650076) (w 0x10e07580428077 0xee06582a50075 0x4643b18b8f17c5 0xe7c0a04077834e)) (q (w 0xec022800f022e 0x12540fc8168801f 0x18443138625121e 0x16c5cf81e509b2) (w 0x2a6449489c70eca 0x1d0438580730e76 0x1c41e88450bde 0x2a240fd80a68077)))) (q (q (q (w 0x2042f7408991ce 0x23605c81168103 0xec39d804301f9 0x3c42287650bde) (w 0x17ba01dc2a5000e 0x22243b984d70002 0x601d8837000e 0x13410a84951381)) (q (w 0xee00385e904c6 0x5142c08ad10375 0x11c02689190076 0x94c12885e90a02) (w 0x1c12f826304c2 0x10344df403b806a 0x140402682690a2a 0x49c3084043800e))) (q (q (w 0x1140218671018a 0x195c34e87490df2 0x1c02680470a02 0x2454280668087) (w 0xec02183fd0882 0xd40238045022e 0x246201dc00f0002 0x11c2f4826104c6)) (q (w 0x2b6c03340438a02 0x45c3c583fd0012 0xec02581070086 0xd42808047008a) (w 0x2d4000c001001e 0x1b401380228013 0xa8c01c84b50036 0x11c24589bf0e9e))))) (q (q (q (q (w 0x4042804d008a 0x21a007c0070012 0x28a402b804b0286 0x3c01a80030e7a) (w 0xe425a801b004e 0x122c4df874f0546 0x2140268045008e 0x600380090002)) (q (w 0x45c07e839f0f65 0x1c15288ec8013 0x1442004c0010012 0x12d436e8269167e) (w 0x2334083874f135e 0x11c02280c5007a 0x13400080550aea 0x2405780070012))) (q (q (w 0x16a000c0070002 0x1c4174009806e 0x8e0038590801f 0x227a01dc00705d5) (w 0x1c453403d800e 0x15e00388b08087 0x132049c007102d 0x1c42c404d800e)) (q (w 0x13e003804e812b 0x266a04dc0071839 0x1c057409f800e 0x29e00388d8814b) (w 0x2e0a054c00718d5 0x1c5ec40af800e 0x2e60038b78816f 0x1652009c0070025)))) (q (q (q (w 0xc041424007800e 0x11ec43f40c181ce 0x2bf453580dc818b 0x84c4cf40c99252) (w 0x45c0008067150e 0x234000c0b5008a 0x19c05d804480cf 0x21fa000c1170002)) (q (w 0x11652e860f0902 0x19e2bd83e30c99 0x284a046c25d0001 0x2eac01840098012) (w 0xc60008189030a 0x218404f81b30439 0x6d442d409f817a 0x8245e340b590ba))) (q (q (w 0x40668791123e 0x2f604088088177 0x32e3c180811109 0x2c1a068c1a702c5) (w 0x12f401f40d58902 0xfe481808b01ce 0x6b43f680bf028d 0x36e0008a810fba)) (q (w 0x38a062c4810189 0x268c174800d0186 0x16ac29d8331130e 0x2d2061c0010b0e) (w 0x24a43088a370596 0x183a05ac05b1286 0x23c07240d581aa 0x248c1cf8bdd0082)))))) (q (q (q (q (q (w 0x2020c001034e 0x1644024005800a 0x1409882b1101e 0x2d44c74059806e) (w 0x23e02c8143006e 0x201440686531011 0x16602c808f0562 0xac440286b51019)) (q (w 0x27a047c059000a 0x15fc59780730192 0x4c06a868d0b02 0x24a438586f512da) (w 0x1cec3a087431286 0x16404780c50bde 0x1ec1c887408027 0x2a040c883070bde))) (q (q (w 0x24c021815b0fba 0x1b9a009c0130562 0x2a0400b8c01148a 0x4c56b823b02b6) (w 0x3e157800e8027 0x20c0cf81a30279 0xc4138803b048e 0x34c21c82bd094e)) (q (w 0xee00980178002 0x1104098847d0165 0x4e415c4059806e 0x25a40768089036e) (w 0x4ec50882f10596 0x20140318501065a 0x16403082b11486 0x244c494869b0e16)))) (q (q (q (w 0x17bc39d87411286 0x54405681b909ae 0xac405e4059811a 0x17bc39d894312da) (w 0x4c0a8803b00b2 0xac40a880928077 0x27201dc0130076 0xabc410405982b6)) (q (w 0xec02c8ad680c3 0x143c940138026 0x2a45a5403b8022 0x252031c299015e) (w 0xec031407b8532 0x34c000403b80f6 0x24a4015800880c7 0x211c3b4884b0e76))) (q (q (w 0x18c15882990bde 0xec3c9801100f6 0x2aca009c0130013 0xee17686290972) (w 0x2914070892d01b5 0x20e540815b1802 0x226009819d15ae 0x42022c9b50089)) (q (w 0xfd2017c793005e 0x30c011407f80fe 0x1fc2f085d9048e 0x26c13940238a76) (w 0xba44d180bf0046 0x444c680010a76 0x4c027802f0f26 0xca011c08917e6))))) (q (q (q (q (w 0x14ec22287770972 0x4c01187930022 0x1d405340138112 0x24a438584b90026) (w 0xbc439d87410c52 0x1400980070bde 0x1e004839f02a2 0x102004c2b10171)) (q (w 0x248c5f38c01045e 0x440098009149a 0xabc06c4007800e 0x2b5c00980f7001e) (w 0x1e00080070f26 0x45a287d513f5 0x260401080808013 0x8604880068027))) (q (q (w 0x212a011c605000d 0x4063802f8532 0xa40d98014809f 0x1afc076837700e6) (w 0x21fc3db88810ece 0x1d04385892910da 0x17bc39d894312da 0x79414c8552802b)) (q (w 0xa62f7873b1252 0xca039c3f109ed 0xff40094033888a 0x314075804f0027) (w 0x840a18001018e 0x3140098014809f 0x840758077000a 0x18140144015809e)))) (q (q (q (w 0x5600a8005000e 0x250c4b6802b005d 0xa607585ef0e76 0x212c4bd84b90065) (w 0xae000853b01a6 0xa401584810025 0x406980eb02a2 0x2da00ac021002a)) (q (w 0xf448e82ed1502 0x1ea014c0150042 0x5600a802902a2 0x3342ac847703e9) (w 0x17bc39d89290002 0x7640224029800e 0xae00380210052 0xce05d848100c1))) (q (q (w 0x3ac019801300c1 0xac00a80210176 0x2007c015001e 0x654000401380a6) (w 0x7e046801e802b 0x2019c4a70001 0x30401d40018f22 0x1c3ee8a8101c2)) (q (w 0xae02c802a8077 0x3c07585750195 0xba01ec0290042 0x84014802b0902) (w 0x10a010c03d136e 0x2a0417689110076 0x1ec010800f00ae 0x8c02d400f8042))))))) (q (q (q (q (q (q (w 0x2601188c10012 0x122010c00f15ad 0x304176800d06aa 0x1c4918a4d14d2) (w 0x3c5df40078012 0x24a003c021000e 0x1e00780070562 0x1c0384009809a)) (q (w 0x1c0018624801b 0x11c24c804a801f 0x1c0774021800e 0x1c00189f28047) (w 0x21435a8029806e 0x142015c00700a2 0x5c00840298052 0x26200bc02b00c6))) (q (q (w 0x169c26186dd16c2 0x424508874f0b4a 0xff45af825904ae 0xb2c28081730902) (w 0x24003804700a2 0x1c01a80170052 0xac02c816c802f 0xab401c4029802e)) (q (w 0x1c14509402b800e 0xab4043402f8012 0xa401c80170077 0xa60488017800e) (w 0x1814035800312fd 0x12ec302800e8007 0x1c00b80850052 0x1814012806c801f)))) (q (q (q (w 0x164001402581ae 0xe0038017001e 0x59c3a78969003d 0x25e42c0857f0dba) (w 0x41c011802115ea 0x12041fe85010096 0x7e0038009008e 0x110415e8a6902bd)) (q (w 0x6e400f80110043 0x2eac2688072803f 0x54534801302ba 0x10e40198031057a) (w 0x5c01a801f004a 0x1c014800f0006 0x1c00180390076 0x9ec0518a108007))) (q (q (w 0x5b4003805101d6 0x3e0488005800a 0x18143a78c1900d9 0x14000817503ea) (w 0x24042800f08f6 0xa000c0bb000e 0x400880058e56 0x1c00080390076)) (q (w 0x43401781e08003 0x48c0838037004e 0x3e00380010006 0x3c01c80050075) (w 0x160078011000e 0x20a007c10715e9 0x2e0038a810016 0x124c00d80870056))))) (q (q (q (q (w 0x460038003004e 0x12e4088858901c9 0xd3c01c89f7003a 0x140008ab70142) (w 0x1c00180d10a72 0x183c2e1874e8027 0x4c08380470902 0x1c00080050022)) (q (w 0x24cc00c40118012 0x41c57a86dd0e9e 0x1424080271686 0x1c0018001008e) (w 0x1b7400740138012 0x189c3a78593157e 0x120400180130c1e 0x35c0008047000a))) (q (q (w 0x600480070022 0xe000800700a9 0xc023810703dd 0x292002c0070012) (w 0x22007c0070002 0x2932008c0030aea 0x4e007800701d2 0x29340a484bd0081)) (q (w 0x560078be71246 0x404081805d0259 0x344f982ef1422 0x1ac03480090006) (w 0x14401b8011002a 0x5b200ac605000e 0x3c00a8037007e 0xe40058084802f)))) (q (q (q (w 0x1c940b682ad13c6 0x12c4ba823f0ea2 0x15d400a8087002e 0xc003800f00a2) (w 0x12ec032400b8012 0x24023808b010a 0x3c0038003001a 0x1d5c03e8084802f)) (q (w 0x14400b806b0a2e 0x1c007800b006e 0x2c8431182be802f 0x2c406f869300ce) (w 0x3cc0378099012e 0x130c1a28aa7082a 0x12d436e86a70982 0x14142838065160a))) (q (q (w 0x143a787490bce 0xdc1fe84811722 0x11c00b804b020e 0x21c2aa80510016) (w 0x240018575002a 0x163028007001a 0x2e002800700d9 0x1c000800500bd)) (q (w 0x12a00bc091002b 0x134c05583d513e2 0x4c0168355010a 0x1c0078923149a) (w 0x4e00180090022 0xb6438982111299 0x1c8417a82f705ae 0x8fc0cb8b010e3e)))))) (q (q (w 0x2c0018079010e 0x1c0008009001a 0x4c00a400d800a 0x212009c017001a) (w 0x18b402584bb0042 0x2e443a784b513ae 0x29341768013008e 0x5403c8017001a)) (q (w 0x3c001800b000e 0x400280110012 0x40028007019e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h32 h44 h50 h52 h58 h59 h61 h63 h64 h107 h114 h125 h191
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473765 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1086 70),(R u57 Z2074 57),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z313 71),Z4117,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,Z2335,Z3472⟩,⟨Z596,Z1572,(R u57 (R u50 Z2490 50) 57),Z3782⟩,⟨Z866,Z1860,(R u50 Z2771 50),Z3929⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4037,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1144 71),(R (R Z2166 u105 105) u122 122),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z396 65),Z4153,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 (R u28 Z1386 28) 32),Z2362,Z3566⟩,⟨Z656,Z1693,(R (R Z2616 u52 52) u59 59),Z3827⟩,⟨Z928,(R u6 Z1924 6),(R u63 Z2820 63),Z3949⟩⟩,⟨⟨⟨Z189,Z4059,Z189,Z189⟩,Z1186,(R u107 Z2254 107),Z3318⟩,⟨Z451,(R Z1475 u89 89),(R u63 Z2396 63),Z3651⟩,⟨(R u71 Z720 71),Z1746,Z2683,Z3862⟩,⟨Z984,(R u7 Z1977 7),(R (R Z2880 u52 52) u64 64),Z3974⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u28 Z1271 28),Z2275,Z3375⟩,⟨(R u107 Z510 107),Z1513,(R Z2459 u64 64),Z3713⟩,⟨(R Z790 u96 96),(R (R Z1824 u44 44) u52 52),(R Z2725 u61 61),Z3905⟩,⟨Z1037,Z2022,Z2910,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1100 70),Z2124,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4121,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1373 u92 92) u123 123),Z2340,Z3509⟩,⟨Z607,(R u32 Z1589 32),(R u57 Z2499 57),Z3787⟩,⟨Z882,(R Z1875 u5 5),Z2793,Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4043,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1152 71),(R u107 Z2203 107),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z421,Z4158,Z421,Z421⟩,(R u28 Z1390 28),Z2369,Z3591⟩,⟨(R u70 Z670 70),Z1704,Z2630,Z3831⟩,⟨Z935,(R u70 Z1944 70),Z2829,Z3955⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4065,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1210 u96 96),(R u107 Z2258 107),Z3326⟩,⟨Z459,(R u32 Z1484 32),Z2410,Z3658⟩,⟨(R u71 Z729 71),(R Z1772 u43 43),Z2693,Z3873⟩,⟨Z1000,(R u71 Z1993 71),(R (R Z2885 u52 52) u64 64),Z3980⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4087,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1283 28),Z2289,Z3382⟩,⟨Z521,(R Z1528 u96 96),Z2464,Z3746⟩,⟨(R u1 Z804 1),Z1831,(R u50 Z2754 50),Z3909⟩,⟨(R Z1055 u69 69),Z2033,(R u57 Z2928 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1118 7),(R (R Z2140 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4136,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u28 Z1378 28),Z2345,Z3521⟩,⟨(R u6 Z635 6),(R (R u32 Z1611 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3801⟩,⟨Z898,(R Z1901 u69 69),(R Z2804 u114 114),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4048,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1158,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3301⟩,⟨⟨Z428,Z4163,Z428,Z428⟩,(R u32 (R u28 Z1394 28) 32),Z2377,Z3613⟩,⟨(R u70 Z677 70),Z1715,(R Z2643 u113 113),Z3839⟩,⟨Z945,Z1958,Z2844,Z3963⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4071,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1225 57),Z2262,Z3335⟩,⟨Z468,Z1490,(R u107 Z2419 107),Z3689⟩,⟨(R u32 Z749 32),(R u107 Z1783 107),(R Z2697 u114 114),Z3877⟩,⟨Z1004,(R u71 Z2002 71),Z2897,Z3984⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4105,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u125 Z2305 125),Z3388⟩,⟨(R Z574 u92 92),(R u63 (R u32 Z1538 32) 63),Z2473,Z3759⟩,⟨(R u65 Z830 65),Z1839,(R u50 Z2759 50),Z3915⟩,⟨(R u6 Z1067 6),Z2051,Z3095,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1127 7),Z2154,(R u125 Z3187 125)⟩,⟨⟨(R u1 Z376 1),Z4142,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 (R u28 Z1382 28) 32),Z2356,Z3545⟩,⟨(R u6 Z647 6),(R u65 Z1670 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3809⟩,⟨Z913,(R u6 Z1915 6),(R u63 Z2811 63),Z3945⟩⟩,⟨⟨⟨Z161,Z4054,Z161,Z161⟩,(R u32 Z1174 32),(R u107 Z2250 107),(R (R Z3312 u96 96) u127 127)⟩,⟨Z440,(R Z1451 u61 61),Z2382,Z3632⟩,⟨(R u7 Z701 7),(R Z1742 u114 114),Z2679,Z3858⟩,⟨Z951,(R u7 Z1968 7),(R Z2856 u127 127),Z3969⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4075,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1235 57),Z2266,Z3352⟩,⟨Z503,(R u32 Z1497 32),Z2437,Z3707⟩,⟨(R u32 Z758 32),Z1799,Z2707,Z3899⟩,⟨(R Z1025 u5 5),Z2011,Z2906,Z3988⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4110,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1321 u92 92) u122 122),Z2330,Z3441⟩,⟨(R Z579 u92 92),(R u63 Z1547 63),Z2484,Z3775⟩,⟨(R u50 Z854 50),Z1849,(R u50 Z2766 50),Z3923⟩,⟨(R u6 Z1074 6),Z2061,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4017,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1095 70),(R u57 Z2081 57),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4118,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2336,Z3488⟩,⟨Z599,(R (R Z1582 u96 96) u127 127),(R u57 (R u50 Z2493 50) 57),Z3783⟩,⟨Z872,Z1866,Z2781,Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4039,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1146 71),(R (R Z2167 u105 105) u122 122),(R u63 Z3231 63)⟩,⟨⟨(R u65 Z399 65),Z4154,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 (R u28 Z1387 28) 32),Z2366,Z3572⟩,⟨(R u70 Z661 70),(R u50 Z1696 50),(R (R Z2618 u52 52) u59 59),Z3828⟩,⟨Z929,(R u6 Z1925 6),(R u63 Z2821 63),Z3950⟩⟩,⟨⟨⟨Z190,Z4060,Z190,Z190⟩,Z1193,(R u107 Z2255 107),Z3319⟩,⟨Z453,Z1481,(R u63 Z2398 63),Z3653⟩,⟨(R u71 Z721 71),Z1749,Z2690,Z3863⟩,⟨Z987,(R u7 Z1978 7),(R (R Z2881 u52 52) u64 64),Z3975⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4084,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u28 Z1272 28),Z2276,Z3376⟩,⟨(R u107 Z513 107),Z1514,(R (R Z2460 u44 44) u64 64),Z3715⟩,⟨(R u1 Z795 1),(R (R Z1825 u44 44) u52 52),(R Z2726 u61 61),Z3906⟩,⟨Z1041,Z2023,Z2911,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1102 70),Z2126,Z3158⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4132,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1374 u89 89) u123 123),Z2341,Z3514⟩,⟨(R Z627 u69 69),(R u32 Z1590 32),(R u50 Z2547 50),Z3789⟩,⟨(R Z894 u114 114),Z1879,Z2794,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1153 71),(R u107 Z2205 107),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z422,Z4159,Z422,Z422⟩,(R u28 Z1391 28),Z2371,Z3593⟩,⟨(R u70 Z673 70),(R u50 Z1705 50),Z2639,Z3833⟩,⟨Z937,(R u70 Z1949 70),Z2833,Z3957⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4066,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1213 u96 96),(R u107 Z2259 107),Z3328⟩,⟨Z460,(R u32 Z1485 32),Z2412,Z3661⟩,⟨(R u71 Z730 71),(R u107 Z1774 107),(R Z2694 u114 114),Z3874⟩,⟨(R Z1001 u92 92),(R u71 Z1994 71),Z2890,Z3981⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4088,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1286,(R Z2297 u61 61),Z3384⟩,⟨Z527,(R Z1531 u96 96),Z2467,Z3756⟩,⟨(R u1 Z806 1),Z1833,Z2755,Z3910⟩,⟨Z1057,Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),(R (R Z2141 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4137,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 Z1379 28),Z2346,Z3524⟩,⟨(R u6 Z638 6),(R u1 Z1644 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3803⟩,⟨Z902,(R Z1903 u69 69),Z2806,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3302⟩,⟨⟨Z431,Z4165,Z431,Z431⟩,(R u28 Z1395 28),Z2379,Z3617⟩,⟨(R u70 Z679 70),Z1721,(R (R Z2644 u113 113) u123 123),Z3840⟩,⟨Z947,(R u7 Z1962 7),Z2845,Z3964⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4072,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1226 57),Z2263,Z3337⟩,⟨Z469,Z1491,(R u107 Z2421 107),Z3690⟩,⟨(R u32 Z751 32),(R u107 Z1786 107),(R Z2699 u114 114),Z3878⟩,⟨Z1013,(R u71 Z2003 71),Z2901,Z3985⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4107,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u125 Z2316 125),Z3390⟩,⟨(R Z576 u92 92),(R u63 (R u32 Z1541 32) 63),Z2477,Z3760⟩,⟨(R (R Z840 u89 89) u113 113),Z1841,(R u50 Z2760 50),Z3917⟩,⟨(R u6 Z1069 6),Z2054,(R (R Z3099 u122 122) u123 123),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4033,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1130 7),Z2158,(R u125 Z3192 125)⟩,⟨⟨(R u1 Z377 1),Z4143,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u28 Z1383 28),Z2358,Z3555⟩,⟨(R u6 Z650 6),(R u65 Z1673 65),Z2594,Z3823⟩,⟨Z919,(R u6 Z1920 6),(R u63 Z2814 63),Z3946⟩⟩,⟨⟨⟨Z162,Z4055,Z162,Z162⟩,Z1176,(R u107 Z2251 107),(R (R Z3313 u96 96) u127 127)⟩,⟨Z442,(R Z1452 u61 61),(R u63 Z2385 63),Z3633⟩,⟨(R u7 Z706 7),(R Z1743 u114 114),Z2680,Z3859⟩,⟨(R Z974 u52 52),(R u7 Z1973 7),(R Z2857 u127 127),Z3971⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4078,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1237,Z2267,Z3353⟩,⟨(R u107 Z504 107),Z1499,Z2444,Z3708⟩,⟨Z761,Z1800,Z2712,Z3900⟩,⟨(R Z1027 u5 5),Z2016,Z2907,Z3991⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4111,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,Z2332,Z3443⟩,⟨Z580,(R u63 Z1549 63),Z2485,Z3776⟩,⟨(R u50 Z858 50),Z1850,Z2767,Z3924⟩,⟨(R u6 Z1076 6),Z2063,(R (R Z3103 u92 92) u123 123),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1097 70),(R u57 Z2083 57),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z315,Z4119,Z315,Z315⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2337,Z3491⟩,⟨(R Z601 u5 5),(R (R Z1583 u96 96) u127 127),(R u57 (R u50 Z2496 50) 57),Z3784⟩,⟨Z873,Z1869,Z2782,Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4040,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1148 71),(R (R Z2168 u105 105) u122 122),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z405 65),Z4155,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 (R u28 Z1388 28) 32),Z2367,Z3579⟩,⟨(R u70 Z664 70),Z1698,Z2626,Z3829⟩,⟨Z931,(R u70 Z1935 70),(R u63 Z2823 63),Z3951⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4061,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1196,(R u107 Z2256 107),Z3320⟩,⟨Z454,(R u32 Z1482 32),(R Z2404 u43 43),Z3654⟩,⟨(R u71 Z723 71),Z1752,Z2691,Z3866⟩,⟨(R Z998 u92 92),(R u71 Z1988 71),(R Z2882 u52 52),Z3976⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4085,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1274,Z2280,Z3378⟩,⟨(R u107 Z516 107),Z1525,(R (R Z2461 u44 44) u64 64),Z3733⟩,⟨(R u1 Z798 1),Z1826,(R Z2749 u113 113),Z3907⟩,⟨Z1043,Z2025,(R u57 Z2926 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1103 70),Z2135,Z3178⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4134,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 (R u28 Z1376 28) 32),Z2342,Z3517⟩,⟨(R Z628 u69 69),(R u32 Z1595 32),(R u50 Z2548 50),Z3791⟩,⟨(R Z896 u114 114),Z1890,(R Z2800 u114 114),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R u107 Z2214 107),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z424,Z4160,Z424,Z424⟩,(R u32 (R u28 Z1392 28) 32),Z2372,Z3595⟩,⟨(R u70 Z674 70),(R u50 Z1707 50),(R (R Z2641 u113 113) u123 123),Z3835⟩,⟨Z939,(R u70 Z1950 70),Z2838,Z3961⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4068,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1215 u96 96),Z2260,Z3331⟩,⟨Z463,Z1487,(R u107 Z2413 107),Z3663⟩,⟨(R u71 Z732 71),(R u107 Z1777 107),(R Z2695 u114 114),Z3875⟩,⟨(R Z1002 u92 92),(R u71 Z1997 71),Z2892,Z3982⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4102,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1294 u58 58),(R Z2299 u61 61),Z3385⟩,⟨Z554,Z1534,Z2469,Z3757⟩,⟨(R u1 Z811 1),Z1835,Z2756,Z3911⟩,⟨(R u6 Z1060 6),Z2035,Z3052,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4138,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 (R u28 Z1380 28) 32),Z2348,Z3525⟩,⟨(R u6 Z641 6),(R u1 Z1647 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3805⟩,⟨Z905,(R u6 Z1909 6),Z2807,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4051,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1170,(R (R u107 Z2221 107) u123 123),Z3304⟩,⟨Z434,Z1430,Z2380,Z3619⟩,⟨(R u7 Z688 7),Z1724,(R (R Z2646 u113 113) u123 123),Z3841⟩,⟨Z948,(R u7 Z1965 7),(R Z2853 u127 127),Z3967⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4073,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1229 57),Z2264,Z3339⟩,⟨Z472,(R u32 Z1494 32),(R Z2432 u127 127),Z3692⟩,⟨Z752,(R u107 Z1789 107),Z2700,Z3879⟩,⟨Z1019,(R u71 Z2004 71),Z2902,Z3986⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4108,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2324 u105 105),Z3415⟩,⟨(R Z577 u92 92),(R u63 (R u32 Z1543 32) 63),Z2482,Z3762⟩,⟨Z845,Z1847,(R u50 Z2764 50),Z3921⟩,⟨(R u6 Z1071 6),Z2059,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4034,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1139 71),(R (R Z2164 u105 105) u122 122),(R u125 Z3193 125)⟩,⟨⟨(R u1 Z385 1),Z4144,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u28 Z1384 28),Z2360,Z3563⟩,⟨(R u6 Z651 6),(R u65 Z1679 65),Z2607,Z3824⟩,⟨Z925,(R u6 Z1921 6),(R u63 Z2815 63),Z3947⟩⟩,⟨⟨⟨Z187,Z4057,Z187,Z187⟩,(R u32 Z1178 32),(R u107 Z2252 107),(R (R Z3314 u96 96) u127 127)⟩,⟨Z443,(R Z1453 u61 61),(R u63 Z2390 63),Z3644⟩,⟨(R u71 Z714 71),(R Z1744 u114 114),Z2681,Z3860⟩,⟨Z978,(R u7 Z1974 7),(R Z2858 u127 127),Z3972⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,Z2268,Z3372⟩,⟨Z506,Z1500,(R (R Z2456 u44 44) u64 64),Z3710⟩,⟨(R Z786 u96 96),(R (R Z1820 u44 44) u52 52),(R Z2721 u61 61),Z3902⟩,⟨Z1031,Z2017,Z2908,Z3992⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4114,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1333,Z2333,Z3446⟩,⟨Z587,(R u63 Z1550 63),Z2486,Z3778⟩,⟨(R u50 Z860 50),Z1851,Z2768,Z3927⟩,⟨(R u6 Z1077 6),(R u57 Z2070 57),(R u125 (R u121 Z3136 121) 125),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1099 70),Z2117,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4120,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2339,Z3501⟩,⟨(R Z602 u5 5),(R (R Z1584 u96 96) u127 127),(R u57 (R u50 Z2497 50) 57),Z3786⟩,⟨Z876,(R Z1874 u5 5),Z2783,Z3933⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4042,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1150 71),(R Z2169 u122 122),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4156,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u28 Z1389 28),Z2368,Z3589⟩,⟨(R u70 Z667 70),(R u50 Z1701 50),Z2627,Z3830⟩,⟨Z933,(R u70 Z1938 70),(R u63 Z2824 63),Z3952⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4063,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1202,(R u107 Z2257 107),Z3321⟩,⟨Z457,(R u32 Z1483 32),(R u107 Z2409 107),Z3656⟩,⟨(R u71 Z726 71),(R Z1768 u43 43),Z2692,Z3868⟩,⟨(R Z999 u92 92),(R u71 Z1991 71),(R (R Z2884 u52 52) u64 64),Z3979⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4086,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1275,Z2283,Z3380⟩,⟨(R u107 Z519 107),Z1526,Z2463,Z3735⟩,⟨(R u1 Z800 1),Z1828,Z2753,Z3908⟩,⟨(R Z1051 u69 69),Z2028,(R u57 Z2927 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1113 7),(R (R Z2138 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4135,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1377 28),Z2343,Z3519⟩,⟨(R Z630 u69 69),(R u32 (R u28 Z1599 28) 32),(R u50 Z2560 50),Z3792⟩,⟨(R Z897 u114 114),(R Z1900 u69 69),(R Z2801 u114 114),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z425,Z4162,Z425,Z425⟩,(R u32 (R u28 Z1393 28) 32),Z2374,Z3596⟩,⟨(R u70 Z676 70),(R u50 Z1710 50),(R (R Z2642 u113 113) u123 123),Z3837⟩,⟨Z942,Z1952,Z2839,Z3962⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4069,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1223 57),Z2261,Z3333⟩,⟨Z466,Z1488,(R u107 Z2415 107),Z3670⟩,⟨Z746,(R u107 Z1780 107),(R Z2696 u114 114),Z3876⟩,⟨(R Z1003 u92 92),(R u71 Z2000 71),Z2896,Z3983⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4104,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,(R Z2301 u61 61),Z3386⟩,⟨Z560,(R u32 Z1535 32),Z2472,Z3758⟩,⟨(R u65 Z821 65),Z1837,(R u50 Z2758 50),Z3912⟩,⟨(R u6 Z1063 6),Z2045,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4030,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1126 7),(R (R Z2143 u44 44) u58 58),(R u125 Z3186 125)⟩,⟨⟨(R u1 Z373 1),Z4141,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 (R u28 Z1381 28) 32),Z2351,Z3534⟩,⟨(R u6 Z642 6),(R u1 Z1655 1),(R (R u50 Z2566 50) u58 58),Z3806⟩,⟨Z907,(R u6 Z1912 6),(R u63 Z2808 63),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 Z1172 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3307⟩,⟨Z437,(R Z1450 u61 61),Z2381,Z3620⟩,⟨(R u7 Z700 7),Z1730,Z2678,Z3854⟩,⟨Z950,(R u7 Z1967 7),(R Z2854 u127 127),Z3968⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4074,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1234 57),Z2265,Z3341⟩,⟨Z474,(R u32 Z1496 32),Z2435,Z3696⟩,⟨(R u32 Z755 32),Z1795,Z2704,Z3881⟩,⟨Z1022,Z2005,Z2903,Z3987⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4109,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1320 u89 89) u122 122),Z2329,Z3417⟩,⟨(R Z578 u92 92),(R u63 (R u32 Z1544 32) 63),Z2483,Z3763⟩,⟨(R u50 Z849 50),Z1848,(R u50 Z2765 50),Z3922⟩,⟨(R u6 Z1073 6),Z2060,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4036,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1142 71),(R Z2165 u105 105),Z3200⟩,⟨⟨(R u1 Z386 1),Z4145,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u28 Z1385 28),Z2361,Z3564⟩,⟨(R u6 Z653 6),(R (R Z1687 u105 105) u113 113),(R (R Z2615 u52 52) u59 59),Z3826⟩,⟨Z926,(R u6 Z1923 6),(R u63 Z2817 63),Z3948⟩⟩,⟨⟨⟨Z188,Z4058,Z188,Z188⟩,(R u32 Z1181 32),(R u107 Z2253 107),Z3317⟩,⟨Z450,(R Z1454 u61 61),(R u63 Z2392 63),Z3645⟩,⟨(R u71 Z717 71),(R Z1745 u114 114),Z2682,Z3861⟩,⟨Z981,(R u7 Z1976 7),Z2859,Z3973⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u28 Z1270 28),Z2269,Z3373⟩,⟨(R u107 Z507 107),Z1512,(R (R Z2458 u44 44) u64 64),Z3712⟩,⟨(R Z789 u96 96),(R (R Z1823 u44 44) u52 52),(R Z2722 u61 61),Z3904⟩,⟨Z1035,Z2019,Z2909,Z3993⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4115,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1348 u59 59),Z2334,Z3456⟩,⟨Z590,Z1571,Z2487,Z3780⟩,⟨(R u50 Z863 50),Z1852,(R u50 Z2770 50),Z3928⟩,⟨Z1079,(R u57 Z2072 57),(R u125 (R u121 Z3137 121) 125),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
