import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2108728 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (lf 11879702699) (lf 136903762026697) (lf 3309863)) (node (lf 1187857) (lf 103366643761306) (lf 1153045214564909216) (lf 3408241)) (node (lf 10404369013426501156891) (lf 127007083520195) (lf 62129856929871) (lf 12080021511)) (node (lf 810742502000967812) (lf 13893198023) (lf 2097340) (lf 128653061865496))) (node (node (node (lf 565253) (lf 126458870415456) (lf 565253) (lf 565253)) (lf 1080961229026328720) (lf 53332555817045) (lf 3457353)) (node (lf 10403111059) (lf 4228309023) (lf 130857454854310) (lf 3277179)) (node (lf 10805813397) (lf 128107132035269) (lf 140203907735727) (lf 15435874311)) (node (lf 127005875314855) (lf 123709085556937) (lf 17249067257) (lf 139649252048936))) (node (node (lf 79790579942186610048679940) (lf 12282282134) (lf 69825498701903) (lf 3408215)) (node (lf 117110136348821) (lf 401441) (lf 1080992019110232232) (lf 12080021509)) (node (lf 14966841503) (lf 129206375243971) (lf 1657386792662171728) (lf 12215001142)) (node (lf 792726454291169416) (lf 1794243) (lf 3416479) (lf 117659958689846))) (node (node (lf 1679533) (lf 3557105689) (lf 140202699579551) (lf 3391845)) (node (lf 118209782210711) (lf 5704884293) (lf 7315742797) (lf 15436128358)) (node (lf 11208532131) (lf 13758980293) (lf 141303956185305) (lf 15704662122)) (node (lf 3288703013) (lf 1540282755446259734) (lf 3211535) (lf 136351925076026)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 123709622395033) (lf 3359031)) (node (lf 663569) (lf 4094074909) (lf 23891640388) (lf 3506545)) (node (lf 120409073885339) (lf 127007486173379) (lf 69826572574799) (lf 12482723847)) (node (lf 56628003282983) (lf 16040714439) (lf 8523735135) (lf 98967321215016))) (node (node (node (lf 1613957) (lf 139653010145376) (lf 1613957) (lf 1613957)) (lf 103915996881045) (lf 51133398294557) (lf 3342667)) (node (lf 46730922074131) (lf 105015911309487) (lf 136905372803303) (lf 3383707)) (node (lf 1302559) (lf 128107132035209) (lf 140203773485263) (lf 16107233392)) (node (lf 127005875364007) (lf 8265082710607389065360) (lf 141304358969569) (lf 116560312827956))) (node (node (lf 7379454313395251101828) (lf 3691421737) (lf 69825364418591) (lf 3440987)) (node (lf 47830433718291) (lf 5033730115) (lf 7449976939) (lf 12483338298)) (node (lf 6509830173) (lf 129207314768067) (lf 132507192107241) (lf 13422960712)) (node (lf 1044931881915957384) (lf 186923151433796) (lf 3547567) (lf 128655075131446))) (node (node (lf 647185) (lf 991273) (lf 9371954918370892693662) (lf 3359079)) (node (lf 1253401) (lf 117111747322053) (lf 13429734148749316948012) (lf 16107217008)) (node (lf 1351717) (lf 15906480325) (lf 16712007896) (lf 16644186232)) (node (lf 12684992683) (lf 14430036119) (lf 3522835) (lf 119860189937736)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 8265118743802991411352) (lf 3547567)) (node (lf 1712273) (lf 12685107373) (lf 1892455) (lf 3424633)) (node (lf 120409073868947) (lf 1646665) (lf 69826438291503) (lf 14227767303)) (node (lf 56628540203047) (lf 62128917192783) (lf 141304358887615) (lf 116559507521576))) (node (node (node (lf 319495) (lf 139653412798566) (lf 319495) (lf 319495)) (lf 103366241058964) (lf 1826911) (lf 3260753)) (node (lf 46732801155093) (lf 140200551866527) (lf 136904835915945) (lf 1089543)) (node (lf 10805829787) (lf 8560262138234951729288) (lf 9372026984762366017742) (lf 17046757502)) (node (lf 8486322024707295297670) (lf 8855446076609772716176) (lf 17248952545) (lf 126455917625396))) (node (node (lf 9887797121271134814212) (lf 450585) (lf 123710025195679) (lf 3375457)) (node (lf 47832446984211) (lf 13624729795) (lf 130307900137643) (lf 14228168788)) (node (lf 725166411895472272) (lf 5436448843) (lf 141303419314385) (lf 14362484822)) (node (lf 129205167038635) (lf 14564368581) (lf 3227913) (lf 109963645616186))) (node (node (lf 1695889) (lf 4228341803) (lf 1585320401457348640) (lf 3506535)) (node (lf 720660063086346376) (lf 1630279) (lf 15906726093) (lf 17046741118)) (node (lf 3020234789) (lf 7449747535) (lf 1040443) (lf 98966247473176)) (node (lf 12684992677) (lf 123709622509769) (lf 3391779) (lf 131954818023496)))) (node (node (node (node (lf 1089541) (lf 128657491050586) (lf 1089541) (lf 1089541)) (lf 7583703087) (lf 14967070923) (lf 3342663)) (node (lf 1234000593027235859) (lf 851282596235411612) (lf 131407277777095) (lf 3539321)) (node (lf 2214830101) (lf 1477224663142137864) (lf 132507192090799) (lf 14630469639)) (node (lf 100616656707747) (lf 62128917192777) (lf 140754603065534) (lf 126455112319016))) (node (node (node (lf 1368199) (lf 136355548954736) (lf 1368199) (lf 1368199)) (lf 1396149973036613654) (lf 53332690034719) (lf 3424597)) (node (lf 117110136283283) (lf 1144019321196232862) (lf 132506789159081) (lf 10200743941)) (node (lf 10671579287) (lf 12175256455500821782594) (lf 9372026984762097385646) (lf 11275477032)) (node (lf 92919941079177) (lf 1745043) (lf 3195139) (lf 139650057355316))) (node (node (lf 1286277) (lf 8120623129) (lf 140202699612375) (lf 3490145)) (node (lf 100615985504407) (lf 4899512387) (lf 129758144315562) (lf 14630821978)) (node (lf 1335331) (lf 6241755205) (lf 9445818464106941382832) (lf 15033573472)) (node (lf 129205167022243) (lf 1761367) (lf 3260685) (lf 123157785346106))) (node (node (lf 1433759) (lf 103916399583387) (lf 123710025179297) (lf 3506539)) (node (lf 972865490711117960) (lf 56630687883331) (lf 1080994218401956012) (lf 10200743943)) (node (lf 99517145063587) (lf 14027448523) (lf 1702429935492874298) (lf 116558433779736)) (node (lf 3288719399) (lf 119311441666201) (lf 3326245) (lf 119860995244116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136353669906516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 119311307448473) (lf 3195179)) (node (lf 139273) (lf 104466155389082) (lf 1153045214564843680) (lf 3441009)) (node (lf 102815008792731) (lf 118211393167559) (lf 69826572574823) (lf 12080701492)) (node (lf 810742502202318980) (lf 14966972619) (lf 17181802684) (lf 131951596797976))) (node (node (node (lf 1122437) (lf 128657893703776) (lf 1122437) (lf 1122437)) (lf 1482805) (lf 53332555817037) (lf 3490121)) (node (lf 1237139) (lf 8523341879) (lf 127558852591782) (lf 3309947)) (node (lf 12684894365) (lf 128107668906181) (lf 140203773485287) (lf 15436144742)) (node (lf 100617059360931) (lf 132505178579145) (lf 17249067249) (lf 100067638165556))) (node (node (lf 110512261243017) (lf 104465886920854) (lf 69825498701855) (lf 3424599)) (node (lf 7822122132367603810436) (lf 1441185969645944864) (lf 1117020816129196200) (lf 12080685108)) (node (lf 8191210140627843104918) (lf 129207314784459) (lf 1657386792662171696) (lf 12482723857)) (node (lf 1044931881915957412) (lf 1794195) (lf 3449251) (lf 119858981978166))) (node (node (lf 918828892453732484) (lf 8120606761) (lf 9371954918371161194702) (lf 3424613)) (node (lf 7895918115861830975622) (lf 97926090784102505085681668) (lf 7315742765) (lf 15704342533)) (node (lf 11476967587) (lf 15906480331) (lf 140754200363224) (lf 16107044881)) (node (lf 7315234853) (lf 14967054551) (lf 3244303) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 136904298930329) (lf 3391803)) (node (lf 1187977) (lf 103916399665325) (lf 23891640356) (lf 3252619)) (node (lf 102815008776339) (lf 7896134315035445444742) (lf 69826572574767) (lf 12483354682)) (node (lf 56628540153895) (lf 16040845519) (lf 8523735103) (lf 100066832859176))) (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 12617949348) (lf 53332555767885) (lf 3178833)) (node (lf 46731190509587) (lf 105015911309471) (lf 132506789404873) (lf 3441023)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 140203773485231) (lf 16643981319)) (node (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 141304358904033) (lf 117659824472116))) (node (node (lf 237585) (lf 3691421721) (lf 123710025195735) (lf 3277149)) (node (lf 47830836387863) (lf 13356277955) (lf 13355938164705535279146) (lf 13422362629)) (node (lf 6509830169) (lf 981897982156300482) (lf 141303419363561) (lf 14227767313)) (node (lf 1044931881915941000) (lf 186923151433748) (lf 3383707) (lf 131953610063926))) (node (node (lf 9961593105864873607174) (lf 991257) (lf 1843297) (lf 3408231)) (node (lf 18143619768341) (lf 954873085387358340) (lf 16175177963) (lf 16643981317)) (node (lf 2751766563) (lf 1062963875027697860) (lf 140754200363224) (lf 17046683665)) (node (lf 15906218155) (lf 999917878962077846) (lf 3227927) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 9150593986187843240088) (lf 3342661)) (node (lf 1204243) (lf 12685107357) (lf 196819964190790) (lf 3449251)) (node (lf 837756402579759250) (lf 1477224663142154308) (lf 132507192090855) (lf 14228185172)) (node (lf 88858040197222780681601030) (lf 53331750395977) (lf 141304358756543) (lf 117659019165736))) (node (node (node (lf 581639) (lf 131957099724906) (lf 581639) (lf 581639)) (lf 103366241058964) (lf 53332690034775) (lf 3342673)) (node (lf 46732801187861) (lf 140200551833775) (lf 128108608430249) (lf 1187845)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 9372026984762366017710) (lf 10200743953)) (node (lf 1384489) (lf 1761493) (lf 1157564758855909600) (lf 128654940913716))) (node (node (lf 1286289) (lf 991287) (lf 140202833862871) (lf 3408225)) (node (lf 47832447049751) (lf 1630403) (lf 131407411765419) (lf 14362001413)) (node (lf 1008894837821505680) (lf 5167996997) (lf 9445818464107210014896) (lf 14630469649)) (node (lf 102816082649251) (lf 14564368533) (lf 3178765) (lf 116560715481146))) (node (node (lf 1302663) (lf 11584834534455803985946) (lf 12986944728738600452128) (lf 3359083)) (node (lf 7969714099905612644488) (lf 47833655337027) (lf 15906726061) (lf 1187847)) (node (lf 3557105701) (lf 5302214727) (lf 876635) (lf 100065759117336)) (node (lf 15906218149) (lf 136904298930391) (lf 3195173) (lf 136352864600136)))) (node (node (node (node (lf 73733) (lf 131956025983066) (lf 73733) (lf 73733)) (lf 7583703085) (lf 14967070875) (lf 3375433)) (node (lf 10134659219) (lf 1564735) (lf 131407277777063) (lf 3187075)) (node (lf 6241361941) (lf 128106595147973) (lf 140203907735783) (lf 14630838362)) (node (lf 127004935774371) (lf 101553310987325458780586000) (lf 140754602934462) (lf 128654135607336))) (node (node (node (lf 1630343) (lf 139654083887216) (lf 1630343) (lf 1630343)) (lf 105015642742935) (lf 53332690001999) (lf 3473749)) (node (lf 99516339658901) (lf 1144019320927797406) (lf 136904835670185) (lf 10201636888)) (node (lf 12819095707) (lf 12175328513094859710530) (lf 1974385) (lf 12080021521)) (node (lf 128104447402149) (lf 1794263) (lf 3219847) (lf 102266795671606))) (node (node (lf 1417349) (lf 434217) (lf 140202699612367) (lf 3514795)) (node (lf 118208171548823) (lf 5704818755) (lf 130857655943338) (lf 15033171973)) (node (lf 2617548835) (lf 7315497029) (lf 9445818463007429755056) (lf 15435874321)) (node (lf 837765199746654370) (lf 188022797295686) (lf 3293453) (lf 126456320278586))) (node (node (lf 1695903) (lf 105015911211163) (lf 141302345490593) (lf 3342701)) (node (lf 1269787) (lf 56630687948871) (lf 1957999) (lf 10201653272)) (node (lf 99517413499043) (lf 14027448519) (lf 17248919741) (lf 117657945423896)) (node (lf 7449485359) (lf 136903762043033) (lf 3162407) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 136903762026649) (lf 3309867)) (node (lf 270353) (lf 1548349) (lf 1153045214162190496) (lf 3457393)) (node (lf 120407194837147) (lf 127007486189767) (lf 62129856897103) (lf 12214255623)) (node (lf 1368103) (lf 16040714443) (lf 1933500) (lf 136349643374616))) (node (node (node (lf 1220741) (lf 131956428636256) (lf 1220741) (lf 1220741)) (lf 3557072917) (lf 53332555816989) (lf 3162443)) (node (lf 1269907) (lf 8523341871) (lf 1071984270166769830) (lf 3416479)) (node (lf 12684861589) (lf 128106595131529) (lf 131407411994831) (lf 15704580202)) (node (lf 127005338427555) (lf 132506252353741) (lf 17249067233) (lf 102266661453876))) (node (node (lf 6198790635083801870468) (lf 104465886920854) (lf 69825364451415) (lf 3473751)) (node (lf 7822230220957683957892) (lf 1597507) (lf 1117024664621220008) (lf 12214902838)) (node (lf 1318945) (lf 129206509461699) (lf 1657386792661942320) (lf 12483436602)) (node (lf 8560081976655523119240) (lf 981902380739608722) (lf 3482023) (lf 123157516910646))) (node (node (lf 253969) (lf 8120606745) (lf 8265145767599913156766) (lf 3457381)) (node (lf 7896026202252887867526) (lf 112713432342723) (lf 7584194637) (lf 15704563818)) (node (lf 11476983971) (lf 14027432133) (lf 17181909224) (lf 16107315312)) (node (lf 11879686315) (lf 14564384919) (lf 3293455) (lf 116561655005256)))) (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 136903761928345) (lf 3350935)) (node (lf 1319057) (lf 103916399665309) (lf 23891312676) (lf 3375481)) (node (lf 120407194820755) (lf 8486466154191170060422) (lf 69826438324327) (lf 13422362631)) (node (lf 56628003266595) (lf 8781650092566125297862) (lf 1720444884026638398) (lf 102265856147496))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (lf 12617949332) (lf 53332555767837) (lf 3211601)) (node (lf 46732801122323) (lf 140200551866551) (lf 132506789404841) (lf 3473791)) (node (lf 4228112411) (lf 7969930299079227113608) (lf 140203773452495) (lf 16644104312)) (node (lf 8486285992611741450374) (lf 8855446076609906966672) (lf 17249018097) (lf 119858847760436))) (node (node (lf 368657) (lf 8120623157) (lf 123710025195727) (lf 3342685)) (node (lf 47832447000599) (lf 13624713411) (lf 131407546245323) (lf 13422862408)) (node (lf 123705863954585) (lf 1053955576194228418) (lf 141303419347177) (lf 14228267092)) (node (lf 1400875) (lf 186922681532436) (lf 3178761) (lf 136351656640566))) (node (node (lf 1302673) (lf 8120508441) (lf 53332690051153) (lf 3424615)) (node (lf 84122774184073) (lf 954875284410613892) (lf 132507057873101) (lf 16644087928)) (node (lf 3020202019) (lf 1695823) (lf 1040491) (lf 17046839422)) (node (lf 11879686309) (lf 136903762043093) (lf 3277083) (lf 126457259802696)))) (node (node (node (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 1794139) (lf 3162439)) (node (lf 1543675923) (lf 12685058221) (lf 196819964190758) (lf 3473785)) (node (lf 981871590655615122) (lf 1477220814650114056) (lf 140203907735787) (lf 14362001415)) (node (lf 88859811084653856798556166) (lf 62127843418185) (lf 140203773386943) (lf 119858042454056))) (node (node (node (lf 1122439) (lf 136355146301546) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 53332690034767) (lf 3375445)) (node (lf 99516071190675) (lf 140200551833759) (lf 136905372803273) (lf 1089553)) (node (lf 12819112095) (lf 8560262142083443753096) (lf 8855513644349823500462) (lf 10201735192)) (node (lf 2751782949) (lf 1794261) (lf 3162371) (lf 131953475846196))) (node (node (lf 1417361) (lf 3691323417) (lf 140202833862863) (lf 3440993)) (node (lf 84022336846697872777953286) (lf 1663171) (lf 130857723322570) (lf 14362386518)) (node (lf 1008894837821472912) (lf 5436448837) (lf 8892402629997261095088) (lf 14630920282)) (node (lf 129204361715875) (lf 14295802005) (lf 3195149) (lf 117660227125306))) (node (node (lf 1433735) (lf 105016045559979) (lf 1585320401457250336) (lf 3391851)) (node (lf 972861642219094152) (lf 47834058006599) (lf 16175177933) (lf 1105937)) (node (lf 3557138469) (lf 6375989323) (lf 876603) (lf 102264782405656)) (node (lf 15906349229) (lf 123709622509721) (lf 3227941) (lf 139651399532616)))) (node (node (node (node (lf 172037) (lf 136354072559706) (lf 172037) (lf 172037)) (lf 7583703081) (lf 14698504347) (lf 3408201)) (node (lf 10403094675) (lf 4228341791) (lf 128108608413863) (lf 3195259)) (node (lf 10537361557) (lf 119311039013063) (lf 132507192058031) (lf 15033171975)) (node (lf 100617059377319) (lf 114912858317001) (lf 1153061708313116862) (lf 131952670539816))) (node (node (node (lf 1122313) (lf 139654620758136) (lf 1122313) (lf 1122313)) (lf 12752183462) (lf 69825498701911) (lf 3490133)) (node (lf 117108525703317) (lf 516145) (lf 1117024664621465800) (lf 11274616837)) (node (lf 12819095703) (lf 120410416455883) (lf 62129856946257) (lf 12080783412)) (node (lf 128104984289445) (lf 1761475) (lf 3227907) (lf 109963377180726))) (node (node (lf 1417373) (lf 434201) (lf 140202699612319) (lf 3539297)) (node (lf 118209782161559) (lf 5167980613) (lf 1941613) (lf 15033475168)) (node (lf 2886000675) (lf 7315628109) (lf 2039929) (lf 15436226662)) (node (lf 1053937981860438178) (lf 188022797295638) (lf 3326221) (lf 128655343566906))) (node (node (lf 1695919) (lf 104466222637226) (lf 1153045214564909264) (lf 3285391)) (node (lf 17044376608787) (lf 98530627489893313900199942) (lf 62129856929895) (lf 11274616839)) (node (lf 99517413531813) (lf 14966989007) (lf 2097388) (lf 119856968712216)) (node (lf 3154468903) (lf 136904298930389) (lf 3211559) (lf 126458065109076))))) (node (node (node (node (node (lf 1335429) (lf 119861129461846) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 136904298930377) (lf 3391797)) (node (lf 401425) (lf 4094124085) (lf 7315431461) (lf 3482023)) (node (lf 102814874558611) (lf 127008023060679) (lf 62129856897071) (lf 12214919222)) (node (lf 56627600613411) (lf 14966972615) (lf 2089087) (lf 139648178307096))) (node (node (node (lf 1351813) (lf 136354475212896) (lf 1351813) (lf 1351813)) (lf 1387141674136010772) (lf 51133398294605) (lf 3195211)) (node (lf 1220629) (lf 8523341855) (lf 130857387475110) (lf 3359103)) (node (lf 846764701413228692) (lf 128107668971721) (lf 131407411994799) (lf 16107044871)) (node (lf 127005875298467) (lf 132506252353737) (lf 141304358969585) (lf 109963242962996))) (node (node (lf 7379382255801213173892) (lf 450613) (lf 69825364418639) (lf 3490135)) (node (lf 1237015) (lf 4765294659) (lf 1925227) (lf 12482723845)) (node (lf 6509830175) (lf 129207314800843) (lf 1657386792527724592) (lf 13422362641)) (node (lf 1044928033423917192) (lf 1744981) (lf 3514795) (lf 126456051843126))) (node (node (lf 385041) (lf 335897) (lf 9371954918371161194654) (lf 3506533)) (node (lf 7896026205551422750854) (lf 117111478853827) (lf 7584194605) (lf 16107044869)) (node (lf 93469629776035) (lf 15906513101) (lf 17181909208) (lf 16643981329)) (node (lf 11611234469) (lf 14967038103) (lf 3391763) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 131955757547606) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 9150593986187843240136) (lf 3522881)) (node (lf 1450129) (lf 12685107381) (lf 195720318058532) (lf 3408249)) (node (lf 120409073901723) (lf 8486466157489704943750) (lf 69826438291535) (lf 13422878792)) (node (lf 56628540137507) (lf 1712209) (lf 141304358887647) (lf 109962437656616))) (node (node (node (lf 188423) (lf 136354877866086) (lf 188423) (lf 188423)) (lf 12148048020) (lf 12839366271999406604316) (lf 3244369)) (node (lf 46731190542357) (lf 140200551866543) (lf 136904835915977) (lf 1105925)) (node (lf 86441664369572614550798358) (lf 8560226109437932765320) (lf 140203773452463) (lf 17046683655)) (node (lf 8486322024707362447494) (lf 8855446076609906933904) (lf 17249018081) (lf 123157382692916))) (node (node (lf 630801) (lf 450601) (lf 140202833862875) (lf 3318163)) (node (lf 47830836371475) (lf 1614019) (lf 131407546245291) (lf 14227767301)) (node (lf 123705863938201) (lf 1679437) (lf 132507057856721) (lf 14362001425)) (node (lf 10994520702001000833058) (lf 1531274456545656852) (lf 3211529) (lf 139650191573046))) (node (node (lf 1433745) (lf 1531963) (lf 1585320401457348688) (lf 3457383)) (node (lf 119307280507029) (lf 954875284611965060) (lf 132507057873069) (lf 17046683653)) (node (lf 3557072931) (lf 5436465223) (lf 1040475) (lf 92369177608216)) (node (lf 12685025453) (lf 119311441764505) (lf 3359007) (lf 128656283091016)))) (node (node (node (node (lf 873787397950718084) (lf 126458467762266) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 12765570287955624935450) (lf 3227975)) (node (lf 1812127763) (lf 12685058205) (lf 196819494158374) (lf 3506553)) (node (lf 1286173) (lf 1477224663142154248) (lf 132507192090831) (lf 14362402902)) (node (lf 96218610196643) (lf 62128917192781) (lf 140754603065566) (lf 123156577386536))) (node (node (node (lf 1237127) (lf 139653681234026) (lf 1237127) (lf 1237127)) (lf 3691307031) (lf 69825498701915) (lf 3391829)) (node (lf 99516339626131) (lf 860289795624386718) (lf 136905372803241) (lf 1187973)) (node (lf 14966595743) (lf 1663051) (lf 9372026984762365821102) (lf 11274616849)) (node (lf 2751782921) (lf 1745091) (lf 3187075) (lf 136351522422836))) (node (node (lf 1679505) (lf 8120623145) (lf 140202833862815) (lf 3473761)) (node (lf 100615582834835) (lf 1613893) (lf 130857723322538) (lf 14630469637)) (node (lf 1008894837687255184) (lf 6241787981) (lf 9445818464107209818288) (lf 15033171985)) (node (lf 129205167055019) (lf 118761551593620) (lf 3244301) (lf 119859250413626))) (node (node (lf 1695879) (lf 105016045559963) (lf 1585320401323032608) (lf 3441003)) (node (lf 972865490711134344) (lf 56630687899719) (lf 16175177901) (lf 1187975)) (node (lf 88253503491431971867082756) (lf 7449862223) (lf 745531) (lf 109961363914776)) (node (lf 1433647) (lf 136903762043081) (lf 3309861) (lf 117661971955796)))) (node (node (node (node (lf 303109) (lf 139652607492186) (lf 303109) (lf 303109)) (lf 132503030849705) (lf 122060489179290) (lf 3424585)) (node (lf 1220755) (lf 8523341883) (lf 130857454854342) (lf 3219847)) (node (lf 12684861595) (lf 119310502125705) (lf 140203907735759) (lf 15033491552)) (node (lf 127005338443943) (lf 123709085573321) (lf 140203706269886) (lf 136350717116456))) (node (node (lf 40134926082057) (lf 12752183446) (lf 53332690001951) (lf 3359063)) (node (lf 117110136316053) (lf 4228259873) (lf 1117024664621465768) (lf 11275378728)) (node (lf 14966579351) (lf 129206509478091) (lf 62129722499121) (lf 12214255633)) (node (lf 128104447385737) (lf 1761427) (lf 3252619) (lf 116560447045686))) (node (node (lf 1679517) (lf 991285) (lf 140202699579599) (lf 3375461)) (node (lf 118209782145171) (lf 5704851525) (lf 7584194667) (lf 15435874309)) (node (lf 1306066984232058915) (lf 14027432139) (lf 3080313) (lf 15704342545)) (node (lf 1053944579064430763) (lf 188022327394326) (lf 3162383) (lf 131953878499386))) (node (node (lf 927837191354318982) (lf 104466222637210) (lf 1013431976446263456) (lf 3375473)) (node (lf 32437539397651) (lf 98531217785703672605851654) (lf 69826572574827) (lf 11275395112)) (node (lf 774711505958748292) (lf 16040730831) (lf 17181802684) (lf 126454038577176)) (node (lf 7449468967) (lf 123709622493337) (lf 3227943) (lf 128657088397396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe129825f0f45 0x9a43c548418456 0x211605f822e9087 0x5a423c19b0945) (w 0x1f62424c3bd077e 0x1784035484b8aee 0x16e434f85e0909b 0x644427c00300d6)) (q (w 0x157c4134851831e 0x13cc278806290a7 0x215e334849290ab 0x18aa42cc2f107b5) (w 0x18961cd86250d36 0x216e2e5868d0abd 0x209a42ec5a10b31 0x165a42fc5a104a6))) (q (q (w 0x5a424548618b42 0x1a6c2e9486389ba 0xc432c0510b6a 0x21a612f87ae90cf) (w 0x16d4001486b851e 0x21be27e849490db 0x21c602885bb0ba9 0x14a403f45e18bc2)) (q (w 0xd0c03148738a56 0x1b742b788150522 0x97c41348758eb2 0x20a42be88778b42) (w 0x166a43cc8150ade 0x21e43d7487b8b42 0x42442a4879851e 0x20a426c856f102a)))) (q (q (q (w 0x84c03f8529070a 0x4ec3ac871f0dba 0x15bc157882890fb 0xd241a2881500fe) (w 0x160243fc7590e3e 0x15bc41488818b42 0x83c0b34883902a 0xd1c031807f03e6)) (q (w 0x21fc00b88830212 0x21f426b84db06c6 0x1c7c3ac827d0276 0x94c3e2487f8dba) (w 0x9f4443c2ad110b 0x209c40a856f1052 0x215426b487f90fe 0x21fc084827d10fa))) (q (q (w 0x15fa43ec7590dba 0xab442a87c510be 0x205413e856f1052 0x1b7443e8111020e) (w 0x215443c457f8eb2 0x15fc08f87590dba 0x7d41b1806290f3 0x136243ec4d709b6)) (q (w 0x21cc414887510aa 0x47c43c810f10fa 0x1d6438f86dd0afe 0x215414982808aff) (w 0xa4c43a487989b2 0x1d6436e88790502 0xa4c42a48758afe 0x15fc158828290f3))))) (q (q (q (q (w 0x21e243fc8751052 0x21fc43984d70dba 0x1c7c3ac88751052 0x5a2bfc57f0502) (w 0x205443ac3c30782 0x76438f86dd0ade 0x5d4432487f8afe 0x172c42b48658006)) (q (w 0x22262e5863490af 0x222e123823f0f89 0x222a446c0ad0795 0x21dc2cd888b827e) (w 0x1d6438f84d510e6 0x1b7414788790f5e 0x20a42bf82750eb2 0x116c03f487390fe))) (q (q (w 0x221c413487788ba 0x1612443c5a10b3e 0x223e2bf8873099e 0x33c2a0850700d5) (w 0x18b400182ff0736 0x16ec2da85df0c2a 0x1442e985d50b6e 0x8c43d7816f02ea)) (q (w 0x122c16f82e102d2 0x1a0c1ed83dd0912 0x17042e1863f0cc2 0x1a3434786910b96) (w 0x209c1b687fb0abe 0x1fc21882c5076e 0x4742cf80171106 0x1b6c13d80a50206)))) (q (q (q (w 0x21cc0eb87570e3a 0x15bc41488491012 0x1d6442a811709ba 0x223c26a84eb104a) (w 0x15fc0ec8875102a 0x18fa17fc6dd0e3e 0x10342b345b59112 0x185616f83c88bab)) (q (w 0x1992316c85f0b01 0x18b441448498b8a 0x9fc15687c50ade 0x20542b7882905fe) (w 0x1c7c36e887310ea 0x161217fc57f03b2 0x18b62bf82ff09a2 0x9d4269888b0b3d))) (q (q (w 0xcfc03f828f0f5e 0x1b74316829300c6 0x15fc0eb82ff03a2 0x21fc41487590e3e) (w 0x134e05383ca85ff 0x19ba2bfc4bb0ac9 0x344428462d8d0e 0x1a94347485f81a6)) (q (w 0x168c2cb48738cc2 0x1892441c51f10ff 0x15041a8833905be 0x198434184cb0912) (w 0x172c2e085c30ce6 0x137c346868f0d22 0x189626f84ca86a3 0x222615882af00fd)))))) (q (q (q (q (q (w 0x9fc106810f00fd 0x20543ac871f04fa 0x222e17f88230ae6 0x172c26f86730995) (w 0x21ac44546738d1a 0x20a42cd85a1104e 0x222e17f88230ada 0xd42447c3630af9)) (q (w 0xbe4435827d039a 0x1a342e586690926 0x20242d0882710a6 0x208441283bb0b36) (w 0xed4296851f0ff6 0x20543ab888b06da 0x208c2b688290ae6 0x16021a8c4fb05fe))) (q (q (w 0xe1420f885384ee 0x1c7c1a885911112 0x20a42b988150eb2 0xd4617f88230ada) (w 0x8f4435c2470f89 0x160414787af0422 0xd4443b858f0b2a 0x1c7c3ac8573102a)) (q (w 0xbfc411856d1052 0x222627e882086a3 0x1b7443a81d30505 0x15cc40a8877055e) (w 0x15b4414871f0eb2 0x205420d82ff1046 0x21d617f88230ae6 0x21d41a888870b2d)))) (q (q (q (w 0xbfc411856d1052 0xd462d3859685ff 0x136a43ac21300fd 0x12c425148778a26) (w 0x76426d48878336 0x14bc1c4807e9117 0x21d61c488749123 0x16a4449c40b0acd)) (q (w 0x225e16f848c912b 0x156244cc6a90cd1 0x1a2c30b489b8a36 0x190c34986aa8c2f) (w 0xf6c1bb8492913b 0x171c311437785f6 0x2286330848c913f 0x2282451c68b0bfd))) (q (q (w 0x229634788a18b82 0x229e34886930d05 0x18da454c6a90d4d 0x22b630e88ab8d4a) (w 0x1994457c6870c75 0x159a459c3cd1163 0x171c31e48b58b5e 0x8400e83cc8b8f)) (q (w 0x18f61f68566803b 0x15a245bc28f04fd 0x170c34848b98976 0x13de27b80629177) (w 0x181a45ec6a50cc1 0xbc424946078d4a 0x23062548562917f 0x11dc461c5c30ca9))))) (q (q (q (q (w 0x83c03f48c58c72 0x23262968596918f 0xab413f48cb88be 0x233e0d084a0919b) (w 0x125a468c5030929 0x140c24948d385ee 0x13da46bc2f711ab 0x7c24644f789ea)) (q (w 0x22cc44b48d98042 0x2376088828291b7 0x194a46fc3990631 0xf3a470c6370d4a) (w 0x199446c48c5918a 0xe6423a48e38b8a 0x8400d88de91cb 0x239e17b849291bf))) (q (q (w 0x11ba474c8990cbd 0x23ae1cc86391186 0x18ea476c6a90c7d 0x190a471c01d11c6) (w 0x14541a846438d26 0x23be474849686a3 0x1b3a478c3fb0ad1 0x61412046cf91c6)) (q (w 0x123247ac49711e7 0x23de31d85c50cca 0x11c247cc8ab0d1d 0x69c12048fb8866) (w 0x23fe343862091fb 0xf3245dc8bb0abd 0x157a310c621115e 0x18dc457c5c10d1e)))) (q (q (q (w 0x902481c3cd1203 0x21cc2af49058332 0x241e25584a090e7 0x2012484c305093d) (w 0x1562485c81307da 0x694250490d8a3a 0x6840e4451d8a3a 0x24460b0822e921f)) (q (w 0x244e166836105d9 0x122448ac8b10791 0x156c3b2491785be 0x246617b83da8ab7) (w 0x1222436c5b710d9 0xb7c244491b9166 0x247e05883ca923b 0x24860e481a10e81))) (q (q (w 0x225a491c56d0ed9 0x174c028492582e6 0x24a62ba8744924f 0x2472495c4210791) (w 0x168c44d492d89be 0x72a44dc091011e 0x24be047808b0972 0x23c04584b70395)) (q (w 0x1cf442287349263 0x1d02499c25f04d6 0x216c334493584a6 0x24c4499876890b7) (w 0x24bc3a482df0e9a 0x24be33081690912 0x15f2498c0b10799 0x24be497893389ba))))))) (q (q (q (q (q (q (w 0x24bc2b685a30ed9 0x12ec0e5492f8ec2 0x19fa49bc08f0116 0xe6449cc54110ae) (w 0xff43a8875905ee 0x1d2416f874d07da 0x6140e04937926e 0x172c33484951277)) (q (w 0x24dc3b4855f0d1a 0x5a4047808b0912 0x1d9426f84fd0cc2 0x248a497c761125e) (w 0x24f63b089379136 0x24f249fc0cd07bd 0x24f6497875d095a 0x2506047808b0395))) (q (q (w 0x96439a494382d2 0x24743a683ff128b 0x19844a184b30e92 0x8e24a1c4870eba) (w 0x72c24d859f0536 0x1db4047808b0382 0x1d641ee8431087a 0x178403542398ea2)) (q (w 0x12cc05f840e8bc3 0x9340e580f10e7a 0x8e406380cd0e6a 0x5a4047808d0116) (w 0x172c31f86090aba 0x8e63a8855f0d1a 0x3f421f82a1025d 0xc035814901a2)))) (q (q (q (w 0x174c2dc85e300a2 0x17fc2db85bb0b7e 0x14040ca85fb0bfa 0x151c2a081e103f6) (w 0x1d2416e82d90732 0x6140ad81c50966 0x22c04087510472 0x5a437986b3011e)) (q (w 0x17bc243875d0366 0x170c341868d0b96 0x250c3ac855f0d22 0x1d341f7894481fb) (w 0x72c2598749123a 0x19840b4808f0116 0x16e2097c4870eba 0x4bc07e41958d3e))) (q (q (w 0x1d040d081c081fb 0x22c49e876501fa 0x1d740b48761011e 0x137c3b240fd925e) (w 0x1222097c4ad0912 0x24dc3b241fb89be 0x1d84330812f03f6 0x3f6497875d01fa)) (q (w 0x3f43b484b10395 0x23c045892f0eba 0x16842be40fd82d2 0x8ac1478928825f) (w 0x1cf40b487610473 0x3f607e873902e6 0x156a150c4a91135 0x24404784dd09be))))) (q (q (q (q (w 0x121e2d6856485b3 0xb8424444ad8952 0x15f2270c4e10a03 0x12543ae455b8b62) (w 0x16e645780fc8b6f 0x15022ddc3990a8d 0x1d722dfc7590732 0x12dc258876510de)) (q (w 0x22c0e081cb030a 0xa3c11845c3811e 0x5cc11c873c8ba7 0x16e43b485c30e72) (w 0x5a407e85c10cd6 0x197c24540fd8ec2 0x183a11cc6a70b96 0xb7c45945c38b92))) (q (q (w 0x168c2be45c9923a 0x17ee49187608bdf 0x18ec2e286650915 0x69c25145c58796) (w 0x17fe0d384a68bfb 0x2482304c8730915 0x183e047808b04b2 0xb62330c873112d)) (q (w 0x13ec2cb42d98b5a 0xf6c24984310ccb 0xbdc2d3863f0cd2 0x122c26e85ee8d4f) (w 0x1d7435385cb0cbe 0x3f42d385650952 0x44a457c7611246 0x22c48749218786)))) (q (q (q (w 0x13e42be4929811e 0x24de219846e925f 0x154497493d8732 0x1d72497c56100ae) (w 0x12d425487490d4e 0x1a9e32f85cb125e 0x1d9425a88af0e91 0x1d84353848b09be)) (q (w 0x113c24146a781fa 0x1d843538922915f 0x248e10e85428d4f 0xb6626f82d90ec9) (w 0x100419782cf05d9 0x124c17882f70e92 0x226c2ac875d09f6 0x22c02b86b70b4e))) (q (q (w 0x19a42fd8091011e 0xb64245865f0b96 0xb663b080fd0d4e 0x23c28a84eb0aad) (w 0x18fc1ee45fb8122 0x27c06246a78b96 0x38a44dc0530d6e 0x24be03686f70146)) (q (w 0x4524a1c0cd07b9 0x212448e40a5814a 0x251e26f89458d2a 0x1a324a4c26b0e69) (w 0x16842b3494b91da 0x194c0a58470929b 0x2c41e586370b82 0x172c3288470929f)))))) (q (q (q (q (q (w 0x3340a583dd0c7e 0x18fe178832c8b97 0x1a424a8c1730919 0x3dc39a46919186) (w 0x230e046808b04d6 0xcba4a9c0a701e1 0x15c35b830f05da 0x24404580710dee)) (q (w 0xf6c2da83c892ab 0x255e17b82df0b6b 0x3da4acc2670e71 0x1a4c336495b81ba) (w 0x11ba4aec6ab0cdb 0x62c24a495f8732 0x258e1fb856892c3 0x1222348c6910abd))) (q (q (w 0x18dc30a496589ba 0x18de32985c18b82 0x12a42ac496792be 0x25a6048808f0b5a) (w 0xcb24b5c3fb0acd 0x5cc245496d85ae 0x3f607e860892df 0x256a4b8c4fd0925)) (q (w 0x3e24adc08d0116 0x1aa433f4973817e 0x25d647686508d53 0xf824bbc0c707b9) (w 0x10144b94979818e 0x122a4bdc08d0116 0x16e62dc897d89be 0x19624bfc32d0e91)))) (q (q (q (w 0x94439a46598cb6 0x260e12987689303 0x183e136860f0e71 0x26161cc814b08ed) (w 0x1914343866f0925 0x261e17b866f87b6 0x1d822f1c5e300d5 0x170434745b98b72)) (q (w 0x541e245c18abe 0x23e41e449898022 0x1a1c34248f98abe 0x263628187649317) (w 0xada4c7c0f30e69 0x13ac3b04991851e 0x23c27d850d0aae 0xb9c18745578122))) (q (q (w 0x1bdc0388333066a 0x19124c9c0910116 0x146c2cb49958c5a 0xb7c18949978b46) (w 0xb7c1e749998732 0x267629185969337 0x267e39a80dd0e81 0x8b230fc6930c3d)) (q (w 0x1a4c33149a1851e 0x22c645884888cc7 0x25fa31cc6930c71 0x24404582f105ee) (w 0x25fe10e85468d27 0x122a4c9c4b51325 0x22b41e449a389ce 0xe6417b82df0626))))) (q (q (q (q (w 0x26961568244915b 0x122247bc8f70791 0x1fa24d3c49311d2 0xd324d4c81d0802) (w 0xbdc4d342cd859a 0x177e34d85de934f 0xd3234dc5750fb5 0x1fa4d5c41f05aa)) (q (w 0x15d440649ad8e5a 0xad4230859a935f 0x169c2a485649363 0x165c1f185669367) (w 0x26ce2d385ef1366 0x169c4dac4b70ac9 0x1f4c2bb87f8936f 0x148415785989373))) (q (q (w 0x231e01c88c69377 0x188c32d86710925 0x99c12787728c47 0x26fe2ba87d0937b) (w 0x27063d985750f49 0x1e324e1c5771031 0xd9c1d449c5849e 0x8ac09280c28753)) (q (w 0x50415c49c7845e 0x17c03082989393 0xa0415580a49397 0x17427c40a584fa) (w 0x69c12249cd80be 0x27460d0823c939f 0xa0c13e811f10f9 0x1a9e353868c93a7)))) (q (q (q (w 0x1fe24eac43d07b9 0x1aa433449d78ade 0x1aa642d84968cd3 0x85c49d49d985ee) (w 0x1fe42b987fe842f 0x12ec1fb856a93b7 0x277e353855e93bb 0x250a4f0c40d0ad1)) (q (w 0x103407b489d913a 0x59413e49e38086 0x279e02180f093cb 0x3124f4c1630301) (w 0x15aa4f5c09d023a 0xa2b5c4bb081a 0x23fc18b4195832a 0x13ec218898693db))) (q (q (w 0x1a1c32b49ef8b36 0x193c2ed46858d0a 0x51423b45db80a2 0x27c6218859a8d0f) (w 0x1aa4f9c1eb03b9 0x74413e45df8bbe 0x13b4277806293eb 0x27de2b687fe89df)) (q (w 0x3e233ac6a50ce9 0xfc419549f98086 0x10c19943f1860e 0xd1c29284d493f7) (w 0x27fe1a384d493fb 0x7720f2c1e50441 0x159a500c17902fa 0xa44894a0387e6)))))))) (q (q (q (q (q (q (q (w 0xb361b082cc9227 0x5fa4f5c02513d5 0x9c0c0417f804e 0xbbe01482ee8303) (w 0x6b2176c02905d9 0xe40d841ad8072 0x54e04681528363 0x8820c1c0270305)) (q (w 0xdc0734221811e 0x6ae01c81aa81cf 0x3920d7c039035d 0xdc07140e5806e) (w 0x21d601d887481c7 0x55a023c035008d 0xd40224157811a 0x5560468154808b))) (q (q (w 0x3120a8c08d02a1 0x9406140c5804a 0xeae04883aa8187 0xec21d6c0910759) (w 0xd402443b18122 0xbae01482ea8093 0xc2a186c03b0619 0xec187430b8076)) (q (w 0xebe04883ae861f 0x17ea494c4b11251 0xfec4ad45fb8b46 0xea604883a892b7) (w 0x27a20f2c08f03c9 0x6c02049e983ce 0xe6e044839a8083 0xbf2171c02105c5)))) (q (q (q (w 0xc40c942fd8066 0x35601780d48327 0x22420bbc01f02ed 0x13f447348918076) (w 0x264e2008992940b 0x217a428c03110a1 0x16f4001485f805e 0x16f62ec80508007)) (q (w 0x1422ebc5d700a1 0x179403540518bba 0x17662f4809880d7 0x57a04cc5e70131) (w 0x1a8c2bc415f8be2 0x179634e85788bbb 0x191a2bcc6a10af1 0x18442ec45e78cb6))) (q (q (w 0x17a6352860a8bb3 0x57a04cc6a50131 0x1a7c2f9415f8d4a 0x17ce34f86028be3) (w 0x1792301c69f0c4d 0x1a2c2e845e58d3e 0x17ae34585ea8ba3 0xa2fac68b0be9)) (q (w 0x19f431840038d16 0x16f633e85bc8c17 0x17e2035c64f00d5 0x183402845f98c1a) (w 0xde01b801680a3 0x5a03bc077002d 0xac00b460d8d5e 0xd601a80168057))))) (q (q (q (q (w 0x5a01cc039002d 0x1cc00b403b8076 0x1d603a801680e7 0x5a308c6f5002d) (w 0x1c6c00b46278dee 0x191e38580168c63 0x5a327c6ff002d 0x1bec00b465b8e46)) (q (w 0x1a2e38180168cfb 0x5a34ec70f002d 0x1cc400b469f8e4a 0x1a8e39680168d43) (w 0x5a352c71f002d 0x1c4c00b46af8e0e 0x1bde38b80168deb 0x1fa00bc729002d))) (q (q (w 0x3403f400b8016 0x3e007807e801b 0x106041802d0081 0x112023c023008d) (w 0x8c02440458046 0x1fe10081e48093 0x18320f2c02713d1 0x1ac401540198032)) (q (w 0xd601180348057 0x189a100c6b50c21 0x1b64318460d8d6e 0x189e36486468c23) (w 0x196a318c6bf0c9d 0x1aec33e46478dc2 0x196e361868a8c9f 0x1a7a33ec6cd0d39)))) (q (q (q (w 0x1bc4350468b8dca 0x1a7e37686a28d3b 0x1aba350c6dd0d49 0x1b4437a46a38d8a) (w 0x1abe36a86f68d4b 0x151a00bc6e9002d 0x136a239c4730d0a 0x15a2358c4d503d6)) (q (w 0x1ade20086b5895e 0x8b4364c1f102fd 0x1b6605c86d1845e 0x1b8601d8039094d) (w 0x1b62372c05f0225 0x9443b746d98022 0x12237ac9bd0f16 0x222441140498116))) (q (q (w 0x1bee09f80e28def 0x1bfe2a5854d09a9 0x1c0e03b807308d1 0x118e233807b08c5) (w 0x119e0138025045d 0x14e4383c07908d1 0xfc18b470b8716 0xdf41d7470f8732)) (q (w 0x136c35881da8e27 0x135a38bc07d0706 0x129a277c1d909de 0x8440b3471b834a) (w 0x95c3b7471f841a 0x9b43b9425984b2 0x178212cc2590f16 0x274a136c3970722)))))) (q (q (q (q (q (w 0xe1c199472383b2 0x10cc40f437d86fa 0x201a392c8291026 0x2022394c437087a) (w 0x1c943948815088a 0x15c42b787d68e4b 0x1e24126878a8e53 0x95c13187a28e5b)) (q (w 0x97c3c4472d8e5a 0xf2a444c2690e63 0x10cc3d549bd8842 0xb841e449d38f5a) (w 0x15dc40f49e98856 0x1842504c571140f 0x1d54007800b001a 0x22404284748eab))) (q (q (w 0x283625785629417 0x159a507c399062d 0x8742dd4a11880a 0x28561c4830a9427) (w 0xf2250bc97512bd 0xe643f74a1991c2 0x37411f4a1b9066 0xe4e1c9846e943b)) (q (w 0x287e3ad87210bc1 0x19ea510c3ed0ac5 0xe4a274c4e900a2 0x10ac43843938856) (w 0x5cc247467b885a 0x13941cb85409447 0xfe01f8318944b 0x289e007800b0071)))) (q (q (q (w 0x15c4514c25b0f41 0x28b62068a0c9457 0x1d42247c2df091d 0x256e3a0873512b6) (w 0x76a517c2610f0d 0xb7c18a4a3182ca 0x1ed428187b09467 0x28de17085e0946b)) (q (w 0x28ac51cc5710f71 0x25e04b83dc9457 0x1a7a04ac09507b9 0x343184a3b801a) (w 0x3c006865a947b 0xc5a51fc73d0016 0xc5c3a34a418082 0xb4507870c9487))) (q (q (w 0x68c11e4a0f8066 0x291e0d484a6948b 0x10b4524c0b30795 0x293627385429497) (w 0x293e06e83fb01ed 0x54a35ac40d0d69 0x294607a80f70242 0xf8432288ff141d)) (q (w 0x2956476861a94a7 0x1d3a136c08904d9 0xbcc1ed4a578766 0xe5c1ad854085e7) (w 0x11bc095847686b7 0x296652a83128257 0xc4a52dc5d10bad 0x61c24a4a5d85ee))))) (q (q (q (q (w 0x109e21383c8830f 0x297e17084e51445 0x29861cd80510c65 0x298e019802f07bd) (w 0x299604680910909 0x299e04680910905 0x29a604480870a89 0xe6a535c98b0a81)) (q (w 0x5cc4be462b8c56 0x20c18c874692fb 0xa41eb4a6d8112 0x3c01b4a6f804a) (w 0x6840e34a71801a 0x21960b7886494e7 0x1d64006800b0d41 0x29d617f87d88d43))) (q (q (w 0x9f2425c2ff1095 0xaac0714a77855a 0x29e6120823d0136 0x11f4242813702a1) (w 0x29f645e868094f7 0x13fc2448a7f9246 0xa0410589f29503 0x5740e749f384fe)) (q (w 0x7a4141415d83fa 0xe9c24241fd84fe 0x2a16165830e9507 0x20da543c421123d) (w 0xa5c0314a898ae6 0xbec4274a8b852a 0x265424b484f85f2 0x2fc1164a8d87be)))) (q (q (q (w 0x2a460ba848a951f 0x166a549c13702a5 0x55c0a88479026a 0x1b1612386c488f3) (w 0x2a5617082db10cd 0x166254bc4af0615 0x23842384a998a46 0x285e50b89189537)) (q (w 0x3e407a813302a5 0x2a7e130865a953b 0x11fa550c0b10b91 0x882551c4830ac2) (w 0x9c0e381cb0406 0x3c2101c05b0046 0x11544414aa5828a 0x2aa60eb84d6954f))) (q (q (w 0x2aae0ff81e30bc1 0xd5e1aa83570791 0x1632556c5a50b2d 0x196a557c509088e) (w 0x34c1ee4ab184be 0x2ad617d84929567 0xf7a164c2c90671 0x12c42b44ab79296)) (q (w 0x4ce09980e69573 0x2aee22382f507b5 0x2af60eb82af0505 0x10255fc20909ad) (w 0x67c2524ac194b6 0x2b16157827c9587 0x2b1e10e83990a89 0x1b1636284670d85))))))) (q (q (q (q (q (q (w 0x2472361c22f0d85 0xd2a564c57d09ba 0x83c0d64acb8832 0x2b3e156859e959b) (w 0x152e2cf854b0b35 0x167a568c2050441 0x1b0a569c52908b6 0x1b0e012802704be)) (q (w 0x9c539c4b114e5 0xf3256ac6c50046 0x119c32d8225844a 0x12ec36682df112e) (w 0x1400388ab117a 0x27c41ee46cd8012 0x2b5e12e864e93e3 0x24233865b01ba))) (q (q (w 0x1b1411f8007000a 0x27c42d3820295b3 0x8fc0638ad90daa 0x101c19849f18d8a) (w 0x1b7417882f70cfa 0x1c00289d507be 0xa601480230012 0x1b761a3851709a9)) (q (w 0x1bb436684870405 0x96c31842038d86 0x24233865b0406 0x54a101c007000a) (w 0x3d409a86cd8816 0x2a3256cc23b01e2 0x3740c286d505ee 0x1b1411f823d018e)))) (q (q (q (w 0x71c25b8ad095b7 0x16c01180270382 0x3c436680f4804f 0x8c15a80270476) (w 0x16e3628059004a 0x27c456d84bb0cf9 0x1aec56a864700b6 0x196c12d825d0d7e)) (q (w 0x2436186ed08ce 0x80c3208007000a 0x234425b86e880b7 0x1afc56a86470052) (w 0x3740c286d504b6 0x1b1411f823d018e 0x1400484670cb6 0x2b640134029800e))) (q (q (w 0x94011825b0d7e 0x119c32d86c500b2 0xa400380050012 0x19ac32086c30dda) (w 0x2b5c02d86f10406 0x1c00284670cb6 0x101453740238012 0x14233865b15ae)) (q (w 0x2ac2012c009000e 0x1a94012869f08ce 0x2400380050046 0x1e21983dc800b) (w 0x159a004c5a30b35 0x961fe80238b52 0x1222013c1470bc1 0x11141ee40299266))))) (q (q (q (q (w 0x16e1c7832e80b3 0x80e0d68211157d 0xf6a233c2110b31 0x1afe17b86bb8866) (w 0x1b0e16f88b31249 0x1662362c8bd1239 0xdc41cd46cd8b46 0x1b562938aa886e3)) (q (w 0x2832361c0b10d85 0x5ac43346e9880e 0xb6c432416b82e2 0x16942be46ed85c2) (w 0x219621e846e8de3 0x112622482a70b19 0x189a433c56d0d15 0x8b408e88b70ae2))) (q (q (w 0x1cc03a869d0576 0x9043068855052e 0x220400280370072 0x143068855052e) (w 0x8b405d864e9167 0xa5c459869f04d6 0x22ce002860d10aa 0x76a4f8c523094d)) (q (w 0x47c0894a6f83ce 0x2afe0f782209553 0x2812535ca6b0d29 0x234457485b90b6) (w 0x1443c48af8122 0x2156002885490f3 0x18a43ec00510f9 0x1427b4063800a)))) (q (q (q (w 0x271e00289c689ef 0xea370c0050dc1 0x1401c403b800a 0x1de00280768073) (w 0x1ca01bc005006d 0x143814073800a 0x1d600280748e07 0x13ba391c0050e45)) (q (w 0x1451344ef800a 0x29c60028a70944f 0x1782002c0051515 0x169445745e18436) (w 0x1d3401285be915f 0x22f4341848905be 0x16fe24a866b0cda 0x2a2e117809f138d))) (q (q (w 0x16fe26e84fb0b7d 0xf4c20c83e30789 0x8bc26d82d5013e 0xa3c4c8819903b6) (w 0xf16037806d00aa 0x15402982ad0531 0x59456584da95ab 0xf1456a81b1002a)) (q (w 0x1bc03888610b32 0x13e42c081bb0962 0x158425b805500ae 0x1d2425b87650b7e) (w 0x614258875d0976 0xf1627e87b28363 0x8f4120813d01c5 0x52421684708b7f)))))) (q (q (q (q (q (w 0xe5c21588649597 0x3c005864e95af 0x1bea56cc735001a 0x23841e54adb8146) (w 0x2b760598acb11c3 0x127c18081a70075 0x3c3514adf8942 0x2b863a0800d0016)) (q (w 0x1602571c19f0941 0x13da572c855052e 0x2b9e2c0857d0526 0x2ba61e183c10d45) (w 0x18a575c1f500c5 0x8ac145c28b051a 0x8ac0928aea851b 0x76426c4aeb845e))) (q (q (w 0x2bbe00980c295db 0x2bc61208acd047d 0x64a579c28f04f9 0xbec152806b0c02) (w 0x23540d9858d0892 0x12fc218850311a2 0x2042d8847f0eca 0x12443798091011a)) (q (w 0x1a3445486950c5a 0xb5c199848d02b6 0xbdc34982a30e92 0x234446a858d05e2) (w 0x11fc3b284310a06 0x244046808b0b62 0x1a54316868f117a 0xcd257ac68d1152)))) (q (q (q (w 0x2bd2542c333150a 0x1d5257ac55f0aba 0x1c41da8af78ade 0xbb257cc06f00da) (w 0x15c1ed8693059e 0x157c34688ed15f2 0x2bd657a8a648d27 0x2bd43ac843d0d25)) (q (w 0x72413187388d27 0x2fc30681a7147e 0x3dc07c809b01ce 0x1b4038860f0e6a) (w 0x23c046808b00de 0x10f423f87588c1f 0x2bd6048808d0862 0xcd4165860f05d9))) (q (q (w 0x24404580570666 0x183e349875d07b2 0x69c57dc3b90c19 0x2bea57ec4fb094e) (w 0x2bf42c6829b139e 0x5aa57dc2e70636 0x46c244848d09ca 0xbb41e483cd058a)) (q (w 0xcb416b8afb0e9a 0x334064874110b2 0x22c04086b300ae 0x1ce457a86f30122) (w 0x1d7425587650966 0x254451f40c9818e 0x1c41e6874d017e 0xb16053806f00da))))) (q (q (q (q (w 0xb1416b88590659 0x22c064873501e6 0x1ce457a8091011a 0x22f4063875d0966) (w 0x23b4454868f1156 0x1a4c307855f0d1a 0x157c34688ed07ba 0x2bd44ef40c995ea)) (q (w 0x3dc04d80e6858b 0x2c44c7460f81f2 0x23404583cd014e 0x1d140b485d28d27) (w 0x29c39e8571112e 0x31c16f83cd0d26 0x1a4c57c874c8d27 0x157c34788bd1156))) (q (q (w 0x32616280c90e92 0x3da162c8ed1575 0x183a349c08d0116 0x2166046808b00da) (w 0x114e3a8845314cd 0xf6c24488bd0c81 0x1d343a482f705be 0x114e1fe840708a6)) (q (w 0xb7c2a08a7d0911 0x16843b649518732 0x23c2758554931f 0x24041e54a678122) (w 0x2aee1328a3e9203 0x157a2adc4eb0ab5 0x16942c048a5914a 0xfd61fa894895eb)))) (q (q (q (w 0x2bee117809b138d 0x182257ec24d147d 0xb042dd4aff89be 0x230c135899e8583) (w 0x112c57b48c384a6 0x1c423f80c90ea2 0x244046806f00da 0x15bc1dd8754933f)) (q (w 0x2c061fa899e95ef 0x684581c2690e71 0xf6c3ae82f1094e 0x1d942c684fb0a06) (w 0x17ac04a80d4960b 0xf7416f85e3079a 0xffc3a4874d058a 0xa9c4a480e90812))) (q (q (w 0x2c043a88b05054a 0x22ac3798081046a 0x1a3447688a90d1e 0x1db449a899f0abe) (w 0xa3c15c823e812b 0x31c3a080b10e7a 0x171c1ee8943079a 0x1b432f866711da)) (q (w 0x160416f848900de 0x24404684830862 0x101c3a4857d09ba 0xfcc3a8840b0e6a) (w 0x35653283fd0e9a 0x1b40388aa1147d 0x1d343a484dd00de 0x29c4c486d08bd7))))))))) (q (q (q (q (q (q (q (q (w 0x26442e38929079a 0x13e42448a990cce 0x1b402a805705be 0xa843a684dd00de) (w 0x1d72150c7490bd6 0x22bc2c082a108a6 0x101c205873501aa 0x10c453283f307fa)) (q (w 0x1374048808d0906 0x1b143a440d58afa 0x13744a242a18d1e 0xffc3a4874d0abe) (w 0x1da413587350812 0x356532857d01aa 0xa863b482a10abd 0x122c0b4822b1575))) (q (q (w 0x1cd42af868f117a 0x13742bd82a10812 0x11fc036806f00e2 0x16942d880950862) (w 0x16bc3b4808d0122 0x97c51f42a181aa 0x15c43a2828f08a7 0x1c43b682a10b0a)) (q (w 0x1da42d2806d00de 0x1d32150c0d50b5e 0x11143aa82a1076a 0x1db4037806d00e2) (w 0x1da42d285b1012a 0x1d42150c0d50b5e 0x10c423f82a107ea 0x16940468091012a)))) (q (q (q (w 0x3542d885af0ed2 0xaec0b28282812b 0xa8610c85e081ab 0x3e407b809b0189) (w 0x26e046808b00a6 0x129c24f81a10989 0xd2c445860c87eb 0x15c1da83b9076e)) (q (w 0x7fc42645e180e2 0x17ae20088b883ff 0x2162362c65108e9 0xecc1288735080a) (w 0x12c424f473d8e82 0xf6c27d875d05e2 0x22a4476858d1232 0x22be04a8759087a))) (q (q (w 0x104273867b0b9d 0xf2423a83190582 0x18d4328867f0c36 0x1d241cc82df115e) (w 0x1acc0748859081a 0x6cc3a082a30102 0x2543ac8751087a 0x1d044c0873d0e9a)) (q (w 0x194612887408583 0x8a41478a310381 0x137c3b084d70b0a 0x14e4281895109ba) (w 0x22e425887490eba 0xfec07c809b0ad2 0x1d3416086510e6a 0x1bc02a80710e7a))))) (q (q (q (q (w 0x161c047808d0116 0x260c29d80950eb2 0x13ac2be409b8e82 0x15b43b085ad0583) (w 0x1d044c1809b0eca 0xf0c1e0860c8137 0x1d942d685568c1b 0x139c49345578a06)) (q (w 0x26c12787388ca3 0xeec3a8409b8e82 0x16342b7843d0eaa 0x1bc03680710e7b) (w 0x256a42cc0950eb2 0x8fc063826713aa 0x21643558643046a 0x9bc15c80950eb2))) (q (q (w 0x26c036806f0b0e 0x13744918764915f 0x24d62c085850b5a 0x24d4147825b147d) (w 0x1b403888af0e8a 0x1da4356898b00de 0x5fa356c85904d2 0x27543a8485982c2)) (q (w 0x90405280c70776 0x8ac0bf816103b2 0x2543ac805500a6 0x1a34454873c80a7) (w 0x1ce449487690abe 0x1bc03680710d5a 0x29604d80950eb2 0x1bc036807115ed)))) (q (q (q (w 0x10dc21084708d5b 0xeec1d987550e9a 0x1d64037806d00e2 0x31c120473d812a) (w 0x1d6404d89d5115f 0x12540c28751012a 0x163435586430cda 0x1d743568751087a)) (q (w 0x29604a8759014a 0x69c49ac18302cd 0x222c27585391252 0xa0c579841d09b2) (w 0x1d543b0860d03b2 0x154038856f0ada 0x25162c3806f00da 0x2512356c6ad0ea1))) (q (q (w 0xa7c3a2809b0536 0x273c2db4945814a 0x1d54122860d030a 0x10f44ef856f018e) (w 0x1d64037806d00e2 0x1a5431686ad012a 0xa6c4a287690abe 0x3f2052c09b014a)) (q (w 0x23c2aa8a6709ba 0x103a07ec7690122 0x13ec07e84ab15f2 0x32404a83d9014a) (w 0xbc41fa40c98ed2 0x2c0a07ec31107b6 0xf6c178849f0966 0x13ec2af868d11da)))))) (q (q (q (q (q (w 0x2543ac843d014a 0x10f406480fd0e92 0x13ec2af868d11da 0x1d643b4809b014a) (w 0x52c39e40c9812a 0xfd60b988a481fb 0xf34046808b12a5 0xb7c2af868f1156)) (q (w 0x32435645b78e9a 0xfbc2db87488193 0x26c06e876907f2 0x1cd21f7c7691186) (w 0x1a5c32c83ef01fa 0x2543ac87690abe 0xfbe17088f881fb 0xbdc3a484b91605))) (q (q (w 0x299c34688ed07b6 0x1d9427d850d0ec2 0x1d742af80a50a06 0x1d4421e87690192) (w 0x32604a875901fa 0x3f63ae89931319 0x16de06485570149 0x25ec51585e10e89)) (q (w 0xf7445086408bc3 0x226c0b980f1018e 0x1bc0368071147e 0x1d3416f808d0116) (w 0x2b5c27380268d5b 0x19542dd84751596 0x1acc32286431316 0x142421e86f30102)))) (q (q (q (w 0x1d3439c821d0a16 0x24a427f87610bc2 0x25a43b283990b0e 0x32404d85b70eba) (w 0x2543ac80a509f6 0xae41478052804f 0x9c1ee80c7047e 0x1b435a87490d5a)) (q (w 0x178439c843d00de 0x25a43b284ff0ec2 0x3242db875d1252 0x1d6404d80a509f6) (w 0x1d52013c587012a 0x195423884210c1a 0xbc40d383db0c86 0x1c4257849f0942))) (q (q (w 0x1d6421e806f00da 0x38c5784053812a 0x12d44aa8013002a 0x1b43ae85030eca) (w 0x29406484fb00a6 0x1cd40a583d90136 0x1d3404a8759004e 0x24a42ab875c80a7)) (q (w 0x29406480530aaf 0xee456f40538136 0x26c02980fd095e 0xf6406480a509f6) (w 0x9c4ac873480a7 0x614477848a804f 0x15540e4816909ba 0xbdc3b284b71282))))) (q (q (q (q (w 0x22c494875d0a06 0x13ec04d8091011e 0x14c3a480c9014a 0x99c4ad4027804e) (w 0x26c11a80c9004e 0x29406485570e72 0x25742c640278136 0x26e0b4860880a7)) (q (w 0x146c48340a589be 0x3f626f85428193 0x1d842dc896d03f5 0x24404584a70a46) (w 0x9c3b680c90eca 0x15560ad848a8193 0x24ba2abc5a10ac9 0x1d040d8824107ca))) (q (q (w 0x159c13382510e72 0x15f42d080e90aca 0xf96013876d0b42 0x15942b381b10381) (w 0x1da22dbc08f0116 0x2b221f2c26b07ca 0x26c42245e190e6 0x15f426e83e50e6a)) (q (w 0x1c422985e10e9a 0x17863b4806f00da 0x1ab620180bf13f1 0x1bce11781790c19) (w 0x183445589bd0ea9 0x7042af81990d1e 0x1b403880a70452 0x1d64047808b00de)))) (q (q (q (w 0x252c003408f812a 0x1d4430687550abe 0x8bc06380dd02f2 0x94c3a0808f13ce) (w 0x9a439c86ad0e9a 0x1bc03680710b02 0x1d641f28735011a 0x66411e408f812a)) (q (w 0x17762ed85dc8d5b 0x114a39ec8ab0791 0x1c4037806d011e 0x23e3b485e10e92) (w 0xcb22f0c1d909ad 0xa3c2c24745917e 0x1d860b1817e8ebb 0x22f42c288630455))) (q (q (w 0x1da4431c55f0d1e 0xcbc06484be9143 0x1bcc207816105da 0xbc41da860d0782) (w 0x1d4400383df0eaa 0x3c407c80c701ba 0x1b403880570452 0x244046808b00de)) (q (w 0x22f42d180950eb2 0x157c34688ed0d1e 0xf9439a8769011e 0x9c3b689830e82) (w 0x18fc1ef40c99142 0x24404580c701de 0x164451884d68123 0x1a4c11f82410b72))))))) (q (q (q (q (q (q (w 0x1d541dd87510122 0xb5c16f84210e92 0x2fc3a683cd0796 0xa3c064822f014e) (w 0x15403888a10af6 0x2543ac806f00da 0x168c3b283e50e6a 0x23b434788ab117a)) (q (w 0x1da4047855f0d1a 0x9c3b689830e82 0x2461e9889a811f 0x1bc036808f08a5) (w 0x263a037c76900e2 0x13742be806f004e 0x1ce44c5897e80e3 0x8a41e685b70c76))) (q (q (w 0x15f42c08071014e 0xe644bd874d05be 0x1db42b3840d0e92 0x1bc1f28735004e) (w 0x296a047c0950eb2 0x10ac21680410436 0xf2418c897f0b76 0x22f42e3889f0d02)) (q (w 0x8bc0b4848f0cce 0x1d2416f8399011e 0x25ec2b3874d081a 0x2543ac80810d66) (w 0x1bc03883e50e6a 0x39c56a823c80e3 0x3c41fd81b10146 0x22c03685670aca)))) (q (q (q (w 0x16041f28735011a 0x9c3b6806f0afa 0x39c56a8a988103 0xfec20680a30982) (w 0x1b42b3856501e2 0xf9439a808d0116 0x15f402b84f90b02 0x154013876d00de)) (q (w 0x1563b280710102 0x1c402a80910acd 0x159a02ac06f0eca 0x26cc3a885fb05b2) (w 0x1bc013876d00aa 0x9c3b6806f0b42 0x2bec0088af0804f 0x3741204055938e))) (q (q (w 0x1b6156823c80af 0x1be17b86230625 0x231a038c00d144d 0x6844174081804e) (w 0x34370408b8f3e 0x236013800b001e 0x3c323408f9212 0x246013800d0016)) (q (w 0x28c204ac16314dd 0xe2c38b40c98412 0xb6636f8a1e8363 0x213a1e9c4fd130d) (w 0x7c37643e58066 0x5ae00f816a8b6f 0x14c6298807d0a65 0x14ce013811d00c5))))) (q (q (q (q (w 0x2a02271c4e31521 0x9c03845b989be 0x21d22fdc21100e3 0x8140e4460d827a) (w 0xccc1b282ec8c47 0x84c29a463f8662 0xe6452c89188d27 0x1662359c2f705be)) (q (w 0x14a42cb46ed8a56 0x1bb238bc45f0de7 0x10c07a46ed8566 0x5560a981550242) (w 0xeb239ac19d0479 0x1ec21afc37906be 0x29c21e2c7b5078a 0x1e2a39cc0270016))) (q (q (w 0x1e323a0c24704b6 0xb7c4d3474982e6 0x1d461a4830a8e9b 0x71a3acc5710f49) (w 0x137448b47658336 0x1db651587a48ed3 0x165a427c56d0f65 0x10c209489b8a3e)) (q (w 0xe5416e83128827 0x62c0c7817685bb 0xad41598a3e8317 0x22862ba87b2872b) (w 0x1eb245fc5730f65 0x42414048c38ade 0x23be2b687b8918f 0x1762483c52f0b3d)))) (q (q (q (w 0x21c40ca80ab01fe 0x541a281dc8157 0xe04168834a81ff 0x28144ca83e0832b) (w 0x10f448c42d185ee 0x16021a2c6710bce 0x2b942be43e1851e 0x15dc40d45d9804e)) (q (w 0x82c0ed49098fbe 0x24be12987c29253 0x34005800f0c4d 0x9443ba4941804e) (w 0x252610d8a4c928b 0x136426a820d03b5 0x2c00788b29297 0xa8c2c64953804e))) (q (q (w 0x140c02988d092ab 0x16344ae849480a7 0x256e52c83de92b3 0x904251860d0941) (w 0x3c51e460d804e 0xd0c20f495d804e 0xa4c148827700c6 0x215426b4969804e)) (q (w 0x1034022496d804e 0x9c257832f0656 0xa2e013828a808b 0x25ee2cc85fb0489) (w 0x9c22d845d1359 0x9c0078a3a9303 0x261e0918a8e9307 0xee41178179006d)))))) (q (q (q (q (q (w 0xec252498d876e 0x1c4005800f001a 0xc14252498f804e 0x21e601388789323) (w 0x21f242ac02710a9 0x9c031487d804e 0x21d6013887480c7 0x2242023c027008d)) (q (w 0x9c27b4891804e 0x3e013800e89ef 0x32005c0270015 0x9c391400d804e) (w 0x13be01384ee8e47 0x124c9c02714e1 0x9c5734005804e 0xa36013828c933f))) (q (q (w 0x1eca013c02715d5 0x94c3d148ef91de 0x26ce1348792935b 0x26344d949bd8332) (w 0x26f412085bf017e 0xecc1dc83b70d5e 0x26ce12f87aa931b 0x1f024c6c3b3131a)) (q (w 0xecc4c689bd84a6 0x167c1c384a6931b 0x16c44cf49df8a5a 0x289e2b78812943f) (w 0x28c6149829100c5 0x28ee140813b0229 0x3251ec52f0b31 0x285425141d583aa)))) (q (q (q (w 0x13d40024a158942 0x29362c0857d09eb 0x203252cc1790455 0xacc4834a5b89be) (w 0x8ac0f481de94cb 0x286449b4a6782ce 0xe2537c42105be 0x1f5a538c5bf0332)) (q (w 0x1e02540c5750ae6 0x94c3b94aa184d6 0x10042b44abb84d6 0x27d614889f49593) (w 0x15942b3840d0981 0xf041e1864695ab 0x136c35880c88c8f 0x2b960d0824095bf))) (q (q (w 0x1d7411680bb09ed 0x2adc2af4ae7851e 0x14b42978738956f 0x2bde159823c95d7) (w 0xdec1854af98352 0x2c0602e817e86f7 0x882581c9c70186 0x2c160e481c703da)) (q (w 0x3c005800d0d5d 0x17d62fa85d68d5f 0x2c1e29385250e71 0xe2c0a082130019) (w 0x2c007869c9613 0x2c3630b85d69617 0x12cc4c8c52d1321 0x90e0ce8242961f))))) (q (q (q (q (w 0x2c4615982b5001d 0x29fa366c5210d99 0x1c2589c97d09be 0x168c5264b1588be) (w 0x2c562308b14962f 0x2b0258cc913065d 0x167a58dc1490296 0x5e43b24b1d8a46)) (q (w 0x2c2e0068b0a8ecb 0x2c7e09e81390505 0x18a463c28b118d 0x9dc2c24b218526) (w 0xd9418d838c9647 0x2c961da82ed05d6 0x59a4d6c9ad0f6d 0x2c8c20f4b27893a))) (q (q (w 0x2ca651885849647 0x116c595cb23067a 0x203c0fd880c965b 0x2cc64fb8804965f) (w 0x1134599c5b30af9 0x1ed259acb2d1656 0x10f44134b3784be 0x14c41c64b399022)) (q (w 0x96c3dc4b3b95da 0x256259fc7a1167b 0x256641688330a1a 0x14c3cc85b91055) (w 0x59c0c28b3f12b2 0x1d742c2818304ea 0x12bc25d8b3b0862 0x1841b28aed0636)))) (q (q (q (w 0xb5c176891305d6 0x2cd459680150536 0x20dc1e988308b73 0x1fc24acc7f51076) (w 0x204a596c82d05ee 0x10f4412495992b2 0x202a59ac83b101e 0x16e259dc821087a)) (q (w 0xfd43d045b9876a 0x147c59243f5907a 0xfd43dc4b2588b6 0x1ecc12e878087eb) (w 0x15b441a4b418ada 0x1d745a083f49687 0x6bc11d8a9301ee 0x1f42c2827502ce))) (q (q (w 0x6bc3ae8182835f 0x12e45928b2b089a 0x2bb419183250956 0x244c175805f00c2) (w 0x16e400a82d705da 0x6bc25a82ea835f 0x6be1da85b9002a 0xae411dc45b083d)) (q (w 0x54176805f0226 0x1f403d89130022 0x246440641af835e 0x2c9612e877e8b73) (w 0x3d407b81210189 0x1ecc50287a69657 0x1fd25a0c7b10f56 0x234e409883111a6)))))))) (q (q (q (q (q (q (q (w 0x44a0d7c3b5035d 0xacc0064b45823a 0x82c0b34b47856a 0x107a5a4c00d0102) (w 0x2d245a5c1410276 0x2d3600a82ea9693 0x2d3e20f85930af9 0x272a5a8c0110226)) (q (w 0x15f42d884bf02f2 0x1c6c23488b50b0a 0x84c20f8b510776 0x2d24008800d0226) (w 0xbb44898b4b00be 0x2d3418d8323002a 0x82c26b4b49835e 0x9943ba4b4d8426))) (q (q (w 0x9a43d04b518fc2 0x2d562b6883296a7 0x1e125abc2530f9d 0x2aec3e68b5984a2) (w 0xeec07380f516b7 0xaa4008875d018a 0x24d25aec141001a 0x74c5ae84bb0eba)) (q (w 0x2c8c0a0800d0102 0x17c0308323064a 0x54176891305d6 0x320d7cb49035e) (w 0x59a5a4c2af0562 0xed40d74b5d83a6 0xb4606682d0835f 0xb2e18d82cb05d5)))) (q (q (q (w 0xbbe190836505dd 0xc6e1e083c300e9 0x702190c09d1689 0x7ec41d4b4582d2) (w 0x15d441b4b5f906e 0x15b43ee4b618fc6 0x2d865b0857116c7 0x2d7e41e887316bd)) (q (w 0xbb25b2c1af0635 0x1b96007800b0dca 0x2d9e1e083c300ed 0x2d2c5b386e5169d) (w 0x6bc5b28b611226 0x97c12387cc8dcb 0x3c0058866969f 0x2dae005801696d3))) (q (q (w 0x2db61dd83c30e05 0x16e63f785b91055 0x16c45b6c3c116d9 0x2c8c2be8593035e) (w 0x2d7a5b7c6e51226 0x2d2c2d9844d16d2 0x2dbc591857d0b26 0x244c5b281af05ae)) (q (w 0x16bc5b64b5f8dca 0x2c8c2be859316be 0x1b960d789130dca 0x1b92591c7490f49) (w 0x1f415b46e5876a 0x1de4168880096bf 0x1fdc3df87e50ffa 0x15c43ea42d18ffe))))) (q (q (q (q (w 0x2da62b8883c96cb 0x14dc0464b6d8fc2 0x20c442d881296df 0x2dc641b87f51076) (w 0x135234ec8670d39 0x1844a548678426 0x2d9c489800f05da 0xed44898b4b10ce)) (q (w 0x2c2a0d7c1af0dca 0xf0c03948678ae2 0x12d4257853896e7 0x9d613a858496eb) (w 0x6bc372891309b2 0xf2440141af876a 0x21242e386950abe 0x2d043da46e58cce))) (q (q (w 0x2dde2b888049683 0x20143dc894f0f0d 0x28ac3f14b799052 0x1eec124878c96f7) (w 0x13641a3853896fb 0x2d340e88b7f89ae 0x2e0e12787cc9703 0x116c0074b858f3e)) (q (w 0x7ec41c4b87855e 0x2e2637288f9106a 0x2e2440081fb0ffd 0x11341c646e58dca) (w 0x20b428688329713 0x140c27f882a9717 0x4cc07a4b8b9716 0x1e8a099c0f90db2)))) (q (q (q (w 0x9125c6c253169e 0x264e005899300e2 0x1f825c7c1a90489 0x68c39c4b918ae2) (w 0x2e4e11f823d006e 0x1f6a5cac5ef16c1 0x2e5e3e887d51232 0x2b825ccc3210461)) (q (w 0x5940394b9b849e 0x43609c810d048a 0x1bfa5cec1d509ad 0x2e7e1da82c11226) (w 0x2e52139c5e904e5 0xe1416645e9973e 0x26b65a789ac859b 0x129a5cac17d0455))) (q (q (w 0x264a5d0c52f033e 0x4c40894ba38e6a 0x2325d2c41f08fe 0x163c4f884d70412) (w 0x2c744fe8a9908ba 0x2ea603c8538974f 0x1f7a5d5c5710fb5 0x83426c4bad8ae2)) (q (w 0xe2c20f4baf89aa 0x2e925d8c11303aa 0x15d441a4ba588a2 0x2ed62ba87809767) (w 0x1eda5dbc44f16c1 0x1c6c3704bb9969e 0x8fc55d4bbb811a 0x2cbc1ee80c701e6)))))) (q (q (q (q (q (w 0x1a3c34688bd11da 0x2ecc3f04bbd8abe 0x30c5c9860e977f 0x116c0a98bbf177a) (w 0xeec2f481af05ae 0x10c417583250646 0xbb402f8113083e 0x2d841da89130786)) (q (w 0x17c089841f176e 0xed448983c305da 0x13645d8894a8227 0x244c1e1811309aa) (w 0xed4176806100be 0x5a44528bbe8227 0x167c29a849b02ce 0x1ec0d782d708ba))) (q (q (w 0x2d8403c806103be 0xbb408980730bd2 0x23e20efc3c3076a 0x5da5dbc9030236) (w 0x2afc0e045f58bea 0x6bc5d384bf177b 0xc942c282cb0bd2 0xf0c039816505d6)) (q (w 0x244c0ef84d9012a 0x77e0898079076a 0x16ca5a8cb510f49 0xc8c0898ba503be) (w 0xbac177891300be 0xed41e1857d05da 0x282c3ab41138bd2 0x17a6058890283bf)))) (q (q (q (w 0x1f925d2c71f0635 0x2f063fe87f71232 0x1f1a5e1c1a30489 0x1f1a52ec7bd14ba) (w 0x29725e2c7bd1232 0x1ef43e287c10732 0x167c166841e94bb 0x2f1e2ba8822859b)) (q (w 0x2f0c01c4bc98fb2 0x1dfa5e1c24500e2 0x1ee25e5c80b1286 0x10f43ea4bcd84be) (w 0x4c42414bcf8fb2 0x107a098c451083e 0x2ce441e4bd18272 0x2f4609f8bd097a7))) (q (q (w 0x2f0a5eac0a1006d 0x5cc47b4bc38786 0x1e6412d87b091ef 0x2f66097811297af) (w 0x2f6e3d0824f0f9d 0xf0c5ba807b1761 0x2ebc26a894b09b2 0x6a60d4823c96eb)) (q (w 0x2d82383c07d0e0d 0xa545ec82eb16ea 0x161414b800506c2 0xbb2089c3b50226) (w 0x161408989cb076a 0x13545d785388227 0x325bacaed00ee 0x2e945b74bb188ba))))) (q (q (q (q (w 0x2d740064bd99776 0xb3411d8bb096bb 0x107a5d8c27903a6 0xb325eec10f08a2) (w 0x44a166c10f08ba 0x65c5ae4bdf8eba 0x7641414197801a 0x2f8e5e287c097c3)) (q (w 0x59c20d849b0b3d 0x2d725d8cbb10506 0xb345d889e513be 0x277e13c841e859b) (w 0x2d7624d838b02ce 0x107c1c68279164d 0x1cc5b74b2796ba 0x2c4a5aec07500ee))) (q (q (w 0x5c318868b09f6 0x2e9c166865b0dc2 0x244c1e18113035e 0x12cc0c184ab0596) (w 0xbb40308bdf05d6 0x113459342cd876a 0x2f741e18b5d17b2 0x8f41268ae8964f)) (q (w 0x2bb434f865b0072 0x16141668b33164e 0x6bc25584b30306 0xbac1e1811317be) (w 0x184165891305de 0x1a7a166c3b505da 0x6644d64ab19562 0x1b44d64b27897e)))) (q (q (q (w 0xb340898ab1164e 0x852593cbdf0786 0x340f281bd0376 0x14c45ee8b89032e) (w 0x6bc5588b271666 0x244c17783c317be 0x12fc08983b50596 0x163c4ef4197859a)) (q (w 0x65c26a84d916ea 0xb341da89130786 0x65e08985850afa 0x12e44448b4307e9) (w 0xbac0cb85ef173e 0x65e1da8bdf05ae 0x65a0ddc4af05d5 0x9243e741bd825e))) (q (q (w 0x1f22165c7a10f72 0x15b43d9879b0492 0x38c165c23f0596 0xb36062815301f2) (w 0x16bc1668bd10595 0xeec0d781bd0afa 0xc8c02f89130786 0x65c17584bb064a)) (q (w 0x6f61da82ed17be 0x18c4122824915c1 0xe401b807700e6 0x6f45768baf0cb6) (w 0x65c17589130976 0x2f7c0d783b50786 0xe2c25341138226 0x9343e44197870e))))))) (q (q (q (q (q (q (w 0xa0a0d7c8350f66 0xa8c3e441bd821e 0xb365e6883c8597 0x1e02177c27909b1) (w 0x26ea191c7c90496 0xd1447343258b4e 0x277e129884287eb 0x1e02558caa91731)) (q (w 0x1e6c3d987ff0d86 0x92c3c146c38fde 0xf040894b278f96 0x1ffc58987a88227) (w 0xfd433e4b6f8f22 0x24435086af1716 0xc341c68b0b001a 0xe643f2430d8a62))) (q (q (w 0x1d429a4b758ff6 0x2e6612e87849713 0x9fc140820b03b9 0x2e9e0058982973f) (w 0xc9e24183270901 0x2ec615582a90019 0x257244dc45b1135 0x95e570898304ae)) (q (w 0x260e20f84d10501 0x1efa5e8c1650405 0x2902126c7a9049a 0x68c5bf4a418ba2) (w 0x8ca101c20317a2 0x35c01b42338176 0x1ec22889aa81af 0x8ce119825896ff)))) (q (q (q (w 0x1f7212cc5710fa5 0x1dba286c7db0a1a 0x1eca5e8c26904d6 0x2f7e2b68bd984be) (w 0x11da1bac3750591 0x2f9e33d8be58292 0x2fa62b682690f35 0x44a3b0c1e70ec1)) (q (w 0xdaa4b2c2d712ca 0xc424b4beb8686 0x13b45f544978066 0x2fbe0e8806297db) (w 0x12525f8c35d0911 0x2fb25f9c1890a22 0x29d2276c4ed0226 0x15c43c64a758ae2))) (q (q (w 0x9f40848bee97db 0x142c24bef84fe 0x2fbc4fa8b2097eb 0xd0c1d1836a93eb) (w 0xdbc2494b2189d6 0x2fe62758bf497ef 0x25725fdc25f0f51 0x2fe4398495d8016)) (q (w 0x13ac0898b2104d2 0x2e9a398cbe90986 0x2ad25fcc2ab0552 0x96c3cf450f8a1e) (w 0x44c5908bf50f6e 0x1cc45a187310986 0x130c2758b428987 0x231c03144c38e62))))) (q (q (q (q (w 0x231e1a184d88e63 0x48c2414ab58e62 0xe961d284ec9643 0xc5a276c25f0f4d) (w 0x224041874f05ee 0x2240428476862f 0x13a60f184e897fb 0x10f43f5435d86ba)) (q (w 0x2edc2744bff8fce 0xb7c330891d13d2 0x162453a88e70fee 0x23642ad8bff062e) (w 0x22f426384b90a76 0x18b447f868f1156 0x2cea2c4c55f0d2a 0xed41dd85890ab6))) (q (q (w 0x156c59c45898986 0x19f22adc5890776 0x28c42c145899232 0xe9627585b1074a) (w 0x247444b842d09d1 0x1d7427644e98c2a 0x27a427484eb0b07 0x29d446c84c70a76)) (q (w 0xeec5e044e9874a 0x23b432c81df09d2 0x1a3434b88bd1156 0xe961d2855f0d1e) (w 0x23e445e835d1239 0xb7c330868f176e 0x1d0c3e887d30abe 0x14ec1d285710d8e)))) (q (q (q (w 0xd761da84c70972 0x130a1d2c25f0f61 0x2ca21aec55b06ba 0x15442be44c389d6) (w 0x13ac08984c317d6 0x17642a88bea89d3 0x1546275811317ea 0xd761ae84e91721)) (q (w 0x267c2a6875d17bd 0xd745a1835d16c2 0x13a600880c286bb 0x107a2adc00f0d41) (w 0x82c13f46a19242 0x153c59084f69243 0x22ee45d883c8a9f 0x2c863ae854d133d))) (q (q (w 0x161259cc5b10b01 0x2f322a6c5810a9a 0x15341ae883d051e 0x2f042a88b609783) (w 0xd761ae883d179a 0x15460bf81631569 0x8b255ac5710ee9 0x1dc2090c1210246)) (q (w 0x7640b34bc184be 0xf041e18a7097ff 0x144326842e94e3 0x300605d88548c9b) (w 0xa3c3ae8c03845a 0x300e6018584980b 0x15ec603c3a117d5 0x27e2604c5d9000a)))))) (q (q (q (q (q (w 0x27e620480bb029e 0x44c604cc090b09 0x11444a94c0b90aa 0x260c10581d9089a) (w 0x17408489f50e62 0x303602f8bf5052e 0x26c607c2970455 0x302c02f8bf509ba)) (q (w 0x2d82608c35d097a 0x30444318c13851e 0x1764609858090c7 0x218e1ae88630b66) (w 0x17642d989f91815 0x302c6068b909823 0xd7425e85d90b66 0x218e4318b4310c6))) (q (q (w 0x1612605c3bb14e1 0xaa45f74c0d90aa 0x2fbe07b860f0e72 0x1d1628189650e89) (w 0x112c226845117dd 0x102402181091306 0x1d124b2c14f00be 0x262c3168541071e)) (q (w 0x140c3478695117a 0x102425f80430abe 0x1d165d5835d097a 0x30342c284dd12ca) (w 0xd7425e84bf166e 0x16cc2c0496590c6 0x25961ae896517df 0x304e431835d166d)))) (q (q (q (w 0x1a54316893b11a1 0x7be2af81ef03e2 0xa640a7812501f1 0x301c5188bab03de) (w 0x12fc02188630226 0x12f42048c1312ca 0x21e43a241ef86ba 0x304c4b281ef09ba)) (q (w 0x23420f7c35d1666 0x262c3168543042e 0x157c28180430d2a 0xd7425e84bf0136) (w 0x7bc26e88791756 0xa0204dc9651826 0x11342288ba703ae 0x21545c881091306))) (q (q (w 0xd7404d8bef0b0a 0x301c5188b9083df 0x21e45c842178226 0x21e42be4217842e) (w 0x7bc10b85b31722 0x26e1ae84bd0136 0x26c5a1886317be 0x4b4355858c8137)) (q (w 0x17b44ea81010c86 0x16dc2de80d10132 0x15c445e848b02ea 0x15c45a8409985c2) (w 0x2ad412e87588203 0x16145188100825b 0x4046038b328203 0x12f4431809b0226))))) (q (q (q (q (w 0x9943bf410186ba 0x9942b6878083df 0x218c0808217909e 0xdbc53041018136) (w 0x17b6135877086df 0xdba132c2650f05 0x150446a817506aa 0x2364245848914d2)) (q (w 0x1a5445e898b0c5a 0x157c1aac5030d1e 0x17b4188846b04ca 0x40426e8855022e) (w 0xd7425e88630136 0x2eb443c8bee84cb 0x996132835d0202 0xbf40c980ad0131))) (q (q (w 0x1804001844305c6 0xb1c13686130c32 0xe4402885db0bae 0x23440b7817503f2) (w 0x15041ad849711aa 0x122c2448a690a86 0x22f44c5862d11b2 0x140c347869506aa)) (q (w 0x45c2f682650abe 0x13740d9841510aa 0xc44431809b0202 0x85c1ae84bf097a) (w 0x1ec204cc8630136 0x264431809b03de 0x1edc04d8b988133 0x122204cc09910c6)))) (q (q (q (w 0x160204dc48b0b6e 0x9ac3c3410190f2 0x26441e84bf1822 0x20f45e6835d097a) (w 0x29411541ef8132 0x85e41b883b014b 0x2f3441e8b61051e 0x2641ae883d03de)) (q (w 0x7be05685b68133 0x141c29e812b1099 0x6360c684948257 0x141c24a81f90a85) (w 0x165a0fcc62d1316 0x1624048426588b2 0x10c45c3800b0d5e 0xac413285971136))) (q (q (w 0xd6e2d1809886ab 0x2621aec5150b2d 0x1c8c03a436f8bde 0x13ac1b74515855e) (w 0x1626159859886df 0x15262cb85490bdd 0x1ff43fb88e70fc9 0x2641ad85488bdb)) (q (w 0x1abc473867c8c33 0x244006800b001e 0x2e5a3a2c4fb0a42 0x13d42a648638aea) (w 0x218c2dc44f58bde 0xeec30c84310a9b 0x157c34688ed06de 0x16e612d879a86df)))))))))) (q (w 0x2f622f7c4b91111 0x13d444446198aea 0xdbe04c836f0972 0x165a27ac66511cd) (w 0x152c158889b0e8a 0xdbc2af86950c5a 0x199604c835b0776 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(2,13691756725),(3,1540284404982276118),(4,140203907596478),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(14,22817710085),(17,140204444491992),(18,140204444491989),(19,130305819582628),(20,23892852804),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,12101424440460393652249),(32,145138219417609),(34,75264155603631956639121576),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(41,4685981958111276548134),(42,69521056871586679282237592),(43,118209782268057),(44,1540300897656692758),(45,8560194582591139020881),(49,13691617436),(53,14942214005766452543494),(54,140200283398310),(55,4058747614811845632068),(56,113261375971486),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,16107577515),(64,113262516822174),(69,9150409311109021220904),(70,1071983718733037726),(71,8781695141206379839646),(72,1035941175671111782),(74,102266259726501),(75,1540282755445907475),(76,1144050660432199899),(77,881445952104505549421138804742),(82,846776243869065323),(85,4828646273487268707177574572442548048733716484),(97,954848893111279762),(98,954862087519248530),(100,102266125508775),(106,628930063954438724548272832666),(107,873798943896707223),(113,963857191877664914),(114,963870386017198226),(115,963870386419851410),(126,1657386792662163504),(127,7637866384454172639403),(128,140753395081403),(134,66195846816386092612444315),(137,129758010237125),(144,12148023453),(149,533621239656033187857368314968307694436358),(150,102266662223999),(151,17114800364),(152,9445746396065932329119),(153,4381530377107590278895998732501128),(168,88521290514584),(169,123156108132508),(170,67707815797175520949682326),(171,123156108116120),(174,1342104577746755623),(175,1878024136908111907),(181,188186834760201105790816354310),(187,10773132750418941878306),(191,94569275629730),(192,98967590576290),(193,98967590600869),(195,1612349146650714147),(197,88255385108873683681992741),(198,1612349146650763299),(201,10846928735012546469922),(202,119860459299015),(203,127008559980710),(212,127006345191599),(213,819750800968704162),(214,1035923583082487970),(215,1117021362663620714),(216,1058468521871622306),(221,9187528014428355731650),(222,986392784549527711),(234,1058459173606678686),(239,193529079644177),(242,12080996517),(247,210470662604424519480112185350),(252,1914091971288031279),(253,195720653922372),(254,104466155413658),(255,118478825850720236066701318),(256,106663500726289),(257,5152326321881675633140641303953575),(267,76775645036630012224061561),(272,131953275027628),(274,1531270607113986085),(281,56826228951974304025911417),(284,25703579684),(285,1148538315395907738),(289,855784546259771542),(294,954863188641259604),(299,74961001694416178135679122),(300,116560715833428),(306,1153061708313092311),(310,2292152470062705267505270049783812),(313,15384863813639971618842),(314,129755191402667),(325,112162871140533),(326,112162736873636),(336,2292105426830165765949484571869188),(352,17181843691),(354,1860056470931497033),(356,12175256455500821782597),(357,1053942376886517823),(358,139654621200510),(360,39881586526911834102938031823738617940),(364,569483248557709473859642834972),(366,1477242805352472646),(369,11953868503918762827842),(373,116561655931074),(374,116561924366530),(375,8707921659766699942043),(377,1540282755446284355),(382,12027664488512367419458),(383,15033917536),(389,963883583378350274),(390,190087290065669511478863138154506783213069797275451538),(391,1035945575865442498),(395,1477298332434505745),(397,14698274978),(400,102265185853589),(401,1053942378564239413),(402,1148554810351902895),(403,9445782428162425692320),(418,13245334258707493216329),(424,1148554810352296158),(426,3813775920466494613876847836645482537864773794),(427,186922681638989),(429,9482743479101086810331),(430,1153061708514549982),(431,131956429430987),(439,74962293196215708548546681),(440,12396711969873451384904),(442,12175278980096028401733),(443,1612476689999913039),(445,963885232645791938),(446,8560293671679284551816),(457,12986944728738130665545),(458,9408767324130752495668),(461,12396644407632502292552),(466,126455917781094),(468,1067476271016558792),(469,1080978823360118984),(470,1080987069898670284),(471,1080987069898670280),(472,1080987069898653896),(482,8855491124149307170868),(489,4169446102449645084745),(496,17181401269),(498,2089303612203088261587729672962052),(503,66526628192333),(504,70126220946838673564442820),(506,4685968447312595968073),(521,614085967338297850455674658953),(531,1531273906789916740),(548,1720444884026581023),(553,927840490963058809),(561,1144037465621479638),(563,1153061705091506343),(569,279807093454717276362448961568),(572,9445881502952087322776),(579,16712081640),(583,1603340846676647972),(587,24025817095),(598,16712081639),(609,132506923401403),(617,186926976696405),(624,195720251088973),(625,195720250826797),(628,954852741670437013),(630,109963243364424),(631,8892402629444485013660),(634,108208306737015008109715529),(635,16175177884),(640,195720318197837),(646,8634112156673470488634),(647,1612358492499927119),(650,77077802709064273244840082),(654,1085495069048692899),(664,1144046262788374758),(665,112161730027669),(676,1153061708514533598),(677,1148550411768807614),(678,103371791689222865970217054),(679,77380144853461015077830845),(680,584378731015118026148848926885),(682,195720317820963),(683,17114800360),(685,1008919577906888800),(693,1153058407294771353),(700,1801509127295025210),(703,140754200109225),(705,1062959475772563528),(708,1153061708312797359),(730,3468402264857574424644),(731,210470662604424519479910858758),(732,128654135607349),(733,13577312604388260913200),(734,14794631044877875544068),(735,963870936712544402),(736,66526628192329),(737,3547457),(738,486439342995439636),(739,3514709),(740,59379332751380),(741,3579091739247999639577),(744,3252489),(745,102816485245076),(746,140754200109209),(747,14610163604140780027908),(748,17181794485),(749,14942204997467551956996),(750,2555846080552074081696962081587204),(751,14351918195407746891782),(752,1071986469458370723),(753,14610172612439680614406),(754,1769983929903431738),(755,3514711),(756,544982288719847449),(757,136903493492905),(758,108207347321670099442450516),(759,1085495616791281785),(760,3219749),(761,3219755),(762,1541591888941272553707278082113540),(764,3350821),(765,131405465313438),(766,1044962120432017571),(767,1071983718196240547),(769,3219787),(771,3416373),(772,8121057316),(773,3285329),(774,1044962119962255526),(775,65289890285396626838331528),(776,981891382267494490),(778,186923151433801),(779,3252551),(780,128654941036603),(783,3449161),(784,180875367579668),(785,8560149533948669902984),(786,13355951676603929018410),(787,873800593164091450),(789,14315105791298295660616),(790,3481959),(792,873790697559441448),(795,194069977014345),(796,3449173),(798,140754200223957),(799,70125667485961969869537416),(801,3449175),(803,126458535362662),(806,237712598388855283939478208516),(807,873787398353469464),(808,117269973957713831009583108),(812,3514721),(813,873797294629208116),(816,66526158331940),(817,3449189),(818,614091105863399086081177092217),(820,3023207),(822,3449191),(823,495452590168531014),(825,13909353998815215566890),(826,3416427),(829,118780540864369113610452996),(830,900826588974825544),(834,3023201),(835,1585355586030764112),(837,1053948976305422442),(840,2891897),(841,8855513644349823500479),(845,126456320319590),(846,1144042961233002642),(847,1116999371088609400),(848,8191340768108593004700),(849,873798394140835894),(850,954869784503271508),(851,207264250781718),(852,66527366266918),(854,104465886945443),(855,963883581633183830),(856,130857655943341),(857,34155954870293305093693513),(858,136904701452441),(859,136904701550793),(861,1540284404982276166),(863,12618036870511374032969),(865,70729982767761952366329962),(866,1855536379099480096),(868,103915124465826),(870,140203907334319),(871,1736709),(872,99517077930132),(874,1062978720179380399),(876,117110136438931),(878,1085497268340744399),(880,1071983717927633042),(882,9150666053127594803268),(884,1153058409308496073),(886,1153061708111470767),(888,17114693857),(889,1153061708111790287),(890,12215189656),(891,8634112177563251892320),(893,1004420374849577106),(895,1157557611157856458),(897,76775054691294352141205650),(899,1144037465621446831),(901,76775645059171102991573206),(903,99136086609449551411879961),(905,1080987070838218952),(907,1153061708111732943),(909,1071983718196175011),(911,131403384914083),(913,1071985916682657955),(914,1144037465285902431),(916,14631256191),(918,100067639099513),(920,8080592741425252499626),(922,104465886994601),(924,113261375897751),(926,229254349103172),(928,12215189557),(930,7261734060373932767107531320918174),(932,837761893560393765),(934,4058770141606545367113),(936,71032472540147332377280711),(938,981897980142665818),(940,102266662019124),(942,15839223989),(944,11476992165),(946,8560329681232299581576),(948,130298302603337),(950,1144016572014460980),(1055,12215287929),(1056,103366308167801),(1057,100066833408054),(1058,117110136406169),(1059,1044962120431902883),(1060,3481957),(1061,15033172059),(1062,14462598659850004201478),(1063,128654941085748),(1064,2089281327771555914135819929124868),(1065,140750307680411),(1066,15906726044),(1067,227056533954630),(1068,94569275646117),(1069,4464621031426389368905),(1070,140204444598462),(1071,2089303614319446410256819423412228),(1072,140204444598494),(1074,12987079838376689066064),(1075,1144027566728003643),(1076,123157382897760),(1077,123157516910645),(1078,14351864145614343290884),(1079,1612350796187099174),(1080,14499483139698522718212),(1081,2924665),(1082,131404995747998),(1083,1085496718316355754),(1085,140204444467390),(1086,1071985916615409820),(1087,140203907727582),(1088,17114800316),(1089,140203907596495),(1090,123157517115488),(1091,1121523314097201315),(1092,12080971897),(1093,1071985917487964323),(1094,1531274456545533971),(1095,17181548747),(1096,1148549312122773662),(1097,140754200305817),(1098,140204444491929),(1099,195718774595620),(1100,3383655),(1101,1153061708514418895),(1102,1724930340168327193),(1103,3514697),(1104,128654940528692),(1105,3252519),(1106,8120729636),(1107,3088753),(1108,3383679),(1109,3416405),(1110,34155954870292205582065737),(1111,12282282007),(1112,22885007428),(1113,8744815143515535458450),(1114,16711950552),(1115,104466155479194),(1116,136903694819497),(1117,231464245330046),(1118,3416421),(1119,128654940790836),(1120,1153058409979633880),(1121,119858848063540),(1122,29319845709414273399390228),(1123,1062978719374221482),(1124,1153061707843354831),(1125,1153061707843297487),(1126,1148521271623344282),(1127,1071984270166646953),(1128,1612358493171146790),(1129,108208232837444331050614822),(1130,1612358493171146822),(1131,13208440776058034905161),(1132,2916357),(1133,382846105064603668),(1134,986392784549527699),(1135,1477242806694649861),(1136,194069977014292),(1137,696325),(1138,12987016787982039982112),(1139,1612349146651091017),(1140,2941285),(1141,12581188418360430002249),(1142,3383639),(1143,139653681676340),(1144,136904768675993),(1145,12282150951),(1146,1612389281979752518),(1147,414377899526103081),(1148,66526628192324),(1149,12986944727639021772832),(1150,127005875265686),(1151,3481929),(1152,66526628192276),(1153,66526158290964),(1154,100616656674966),(1155,1148544913472209071),(1156,131956026589296),(1157,9372067505057135509588),(1158,77380144830941916288123055),(1159,8560329682332281020552),(1160,99517010829460),(1161,14228742341),(1162,196269000269892),(1163,59379802611785),(1164,1540287703718486089),(1165,59379332710420),(1166,195720318197833),(1167,1531274456545533977),(1168,846779546028302490),(1169,1657386792662171689),(1170,1603328201487458345),(1171,14315015698961427202052),(1172,860289794953273506),(1173,1531277205727518788),(1174,1603343596932210761),(1175,119858982232154),(1176,1531270607113986073),(1177,2097261),(1178,6641602579141110317219),(1179,12986944727639021772880),(1180,4169459615997910188102),(1182,106389641527147773230243913),(1183,1540278906014588953),(1184,927843789497942074),(1185,1540282755446136857),(1186,102264782405687),(1187,1697919189106991177),(1188,202317723713581),(1189,8707921659766498492578),(1190,17114800344),(1191,3579091739247865405465),(1192,4169459615997507575881),(1193,71637525709722462809505950),(1194,1720444884026638391),(1195,3800452668132514504777),(1196,628946084140262229470769823838),(1197,3210093796932524212246),(1198,927837192025522216),(1199,12987016787982040137801),(1200,1612349146650828841),(1201,136904768676041),(1203,4169401061505434820681),(1204,8670969634170108092603),(1205,140754200223897),(1206,130857655681180),(1207,195720317935657),(1208,1612350796187099206),(1209,7969952806079697199240),(1210,2892119),(1211,188026622558295),(1212,1540314091997552710),(1213,77380661222659848177696918),(1214,1603343596931948585),(1215,1657386792527724585),(1216,9408956492909703970936),(1218,12987016787981905764377),(1219,959366237238042777),(1220,119861130461347),(1221,3481969),(1222,14295179350),(1223,8781695141206715383966),(1224,9408884439712907468966),(1225,927845989125308574),(1226,2941271),(1227,140203907670238),(1228,12101573072443377524806),(1229,1531274456545697812),(1230,1153061708111864030),(1231,17181843643),(1232,12550840468),(1233,195720653414436),(1234,1148520721598955670),(1235,4058770141606545268804),(1236,8043757814362546061384),(1237,8634076146023695745178),(1238,16644489396),(1239,128657222451259),(1240,1153061706769293471),(1241,117659824758870),(1242,140754200436905),(1243,140204444623017),(1244,119860996030548),(1245,1153061708514156719),(1246,117659958976598),(1247,109963645902920),(1248,128655344173108),(1249,128657491050555),(1250,102265856147511),(1251,954862637811957906),(1252,1144036913717919918),(1253,112712626946228),(1254,131957302050973),(1255,1040435979809480854),(1256,127006345191593),(1257,8043744285420178628660),(1258,1540300898059345942),(1259,119860995547220),(1260,544992185599729702),(1261,128657491918932),(1262,1153058408234557609),(1263,12215189625),(1264,136904768561305),(1265,9187383865151929393302),(1266,855787295844130979),(1267,7416352313939464470676),(1268,186923486978125),(1269,116560313409685),(1270,1914073826997092360),(1271,77380661371278630511632457),(1272,1148547113099509926),(1273,8744810636617775857818),(1274,1058466322647072955),(1275,128657088569428),(1276,8301940156211544694937),(1277,70125667467947571359850649),(1278,1062978720179642575),(1279,1071986469458632911),(1280,8633891473697612832933),(1281,140754200305879),(1282,13208377722364716834889),(1283,139652607492155),(1284,17047437371),(1285,193520556818449),(1286,1153058409308422345),(1287,1477290636524396551),(1288,140754200207513),(1289,13577312604388260913193),(1290,8560329699376322068646),(1291,34155954870293305429254217),(1292,194069977014340),(1293,8855491107651666583633),(1294,118210252169369),(1295,16175079611),(1296,1153058409375523029),(1297,1603340845535633449),(1298,1657386792662081613),(1299,139652338770006),(1300,139649252048949),(1301,139650057699387),(1302,1153058409308299417),(1303,1143997876691968041),(1304,13691756731),(1305,1477227411921223688),(1306,8855473082259450224692),(1307,14124629654013445671652665942165471236),(1308,139650056806452),(1309,65893504672012992762839186),(1310,1153061707843092655),(1311,927840490963058740),(1312,119997989021192406117449752),(1313,12101964876264102830088),(1314,104465886994595),(1315,1071983718196240559),(1316,1531274456545533981),(1317,1531277205324603421),(1318,17181843637),(1319,9187446923243293974664),(1320,8265114209413078630536),(1321,495210171447647959731914588167),(1322,2810185),(1323,14294892561),(1324,103366241099939),(1325,1053959968133062742),(1326,6653199870123561179683922106679350),(1327,13134590733973505613865),(1329,22951944199),(1330,1148544913472151727),(1331,70729023451498427880603811),(1332,202317723713553),(1333,1697919189308506192),(1334,180333329285137),(1335,3579078225700204445769),(1336,986405978420617368),(1337,9187518980837935972488),(1338,15033426016),(1339,1148521271623344298),(1340,7896048737294461632661),(1341,9445746394416664510616),(1342,3023205),(1343,1607847196761096233),(1344,14631256171),(1345,9445818456959042003104),(1346,574473699433001613256558190728),(1347,12544222869319833788441),(1348,139653681234011),(1349,116560380592280),(1350,463918595072901142),(1351,117110606307481),(1352,195720317935661),(1353,123160268906652),(1354,1724175665335251888982071854546948),(1355,75264229494198190269325506),(1356,1153061708111863998),(1357,1535780805556273184),(1358,8265114208313566986376),(1359,7158147437602472796185),(1360,128653061988458),(1361,9187528011130492027040),(1362,689133216292995105),(1363,140203907621071),(1364,851282594758877330),(1365,151103483226555375015700246368043690672132),(1366,140203706294494),(1367,14093884491595019575358),(1368,6863004037123065208978),(1369,1540282755446136863),(1371,66526292525078),(1372,136904701575337),(1373,12215058553),(1374,1148547110146531482),(1375,131954080358574),(1376,188180185631259202587132502020),(1377,8781695141206178521257),(1378,1148521271623278762),(1379,13577312605487772540969),(1380,136904768659657),(1381,1585320401457291293),(1382,1035932928931324066),(1383,1148548761762881719),(1384,131954214576300),(1385,1148547112294277310),(1386,9445854494003337429145),(1387,106390158108042179646234701),(1388,927837191354384408),(1389,122609909039255),(1390,3579091739247865405469),(1391,1071985917487956135),(1392,927841590474686518),(1393,1071984270166581417),(1394,127005875314838),(1395,132503701987481),(1396,120408738381878),(1397,1148549312122437783),(1398,1062978718233223331),(1399,954870333856481429),(1400,1035928530884771990),(1401,104466155479210),(1402,17114603708),(1403,140200014897318),(1404,140203236188335),(1405,954862637811957911),(1406,7600869301969377763383),(1407,66528037658660),(1408,92370051023005),(1409,64079746917623837158973586),(1410,8855482086162989105288),(1411,1076489519061254295),(1412,131406606360739),(1413,1144027566728003710),(1414,12064512921968861904900),(1415,9408879922918737649830),(1416,1148531167764930743),(1417,508967238213476393),(1418,1148540514955804839),(1419,17114734773),(1420,70125519893996081396629640),(1421,240183338835430091899300552708),(1422,1148547113099706558),(1423,102815747006615),(1424,132506789044405),(1425,837768498012176421),(1426,126454038577205),(1427,1080963976328511541),(1428,15839363259),(1429,65289816489409283917758600),(1430,8855473093253559672903),(1431,13135162773048992120900),(1432,139653681938516),(1434,9372026976514685665375),(1435,131953475919984),(1436,16175079612),(1437,8486511197879192567903),(1438,139650057355305),(1439,139650057699454),(1440,886437612311621326649788104756),(1442,792726454290939941),(1443,1148531167496429731),(1444,1148531167496462499),(1445,120410080796831),(1446,129758144225455),(1447,16644489269),(1449,139649252049017),(1450,131957099847792),(1451,139650191573113),(1452,136349643374647),(1453,16644489368),(1454,76775645036653652596768914),(1455,932350138709885086),(1456,17047568570),(1457,128655343738938),(1458,117660227461206),(1459,14698537122),(1460,139654620708923),(1461,72543150109230114912059504),(1462,139654621249656),(1463,70729982677683359057821780),(1464,628946084140262229470769823865),(1465,120409543688351),(1466,8265096218101628436561),(1467,139652204494907),(1468,628941247625101817639655424092),(1469,1144016572014461054),(1470,837769597523804213),(1471,8634089656822443270298),(1472,5152326321881675633140641840980141),(1473,136351656640553),(1474,136351657033848),(1476,594283460808816673717851799698),(1477,1080992568865448047),(1478,136351657132153),(1479,1040435979809579158),(1480,136351925133432),(1481,7600932361161931997330),(1482,103366241132713),(1483,103371644043204984734203962),(1484,136349643374645),(1485,927841590474686505),(1486,8781713157804248031390),(1487,8633923006041897058458),(1488,1148544911861473449),(1489,927845989125267614),(1490,131406337794212),(1491,1117005968963780728),(1492,9372026984762097385631),(1493,126456320483430),(1494,131953878622320),(1495,129758144315567),(1496,927846539149631651),(1497,136355146301499),(1498,128653061480472),(1499,66526158290973),(1500,136351657132152),(1501,71939609590682877617750162),(1502,72542522829856867729309832),(1503,136355146842232),(1504,98966248038424),(1505,66196289556262109247160470),(1506,103371643980144688172294198),(1507,128657893621819),(1508,128657894359136),(1509,103371644043178590817992759),(1510,139650057355385),(1511,8265105217605241397306),(1512,11275534457),(1513,9372063005311704694879),(1514,106663500800151),(1515,126455918166118),(1516,128654941036650),(1517,139650191917182),(1518,1013430326239125663),(1519,128654941085817),(1520,1058450378587398298),(1521,103371644043204984465768502),(1522,1585320401323032605),(1523,7971858513342350816784248240996356),(1524,128654135779449),(1525,8707921669113823994052),(1526,102265856712744),(1528,195719311499332),(1529,1612358492499599401),(1530,15839363253),(1531,1612349146651041871),(1532,9150512907099087233144),(1533,116560313131092),(1534,193520556802065),(1535,1058448727910678691),(1536,1067482316451029141),(1537,129205234213017),(1538,129205167104153),(1540,71335294340408090969014453),(1541,120408805548184),(1542,15772123292),(1543,12148048029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108728,get4 s2108728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac444d800b04ad 0x2642a582af055a 0xdbc1ad86650972 0x1664006835484af) (w 0xeec1b787451376 0x1a54316845d08b6 0x95c2af868d11da 0x2c842f7809906b6)) (q (w 0xc5c3a3425786de 0x15d43ea43178eb6 0xd6e2ba894086ab 0xacc1b7c89b174d) (w 0x168c1ae454b856a 0x1f841608bb286bb 0x17be12b80990b46 0x166c15782b106dd))) (q (q (w 0xabc366436f8b46 0x17bc1b789810ccb 0x1a8212bc09904ae 0x14d42cf436f80be) (w 0x4d409e80f68bdf 0x218e06c823e8e8b 0xbe442f48799326 0x25961a386b09277)) (q (w 0x1f724c1c52913fd 0x1f7c3e887d510b6 0x1e429a485b8fb6 0xe1429a49ff80f6) (w 0x29865588ba5083e 0xe5255ac25f0f49 0x1ce41204b2184be 0x7540f481da9667)))) (q (q (q (w 0x7a62c284d71306 0x196c24581991689 0xf04538804304be 0x1a3c45e83c30776) (w 0x13742798ad10abe 0x7a615982b503d2 0x2e321acc35917e1 0xd0c26a41e983d2)) (q (w 0x5e4607465b97ea 0x7a432d88551166 0x12f41e083c30b3e 0x1eea0f4c09904ae) (w 0x1ab401b498384a6 0x2d0e2be8591047e 0x47c5d185910b01 0x2154266841f020a))) (q (q (w 0x2e345a1c5291686 0x2640f483c30782 0x2d461a186a0968b 0x254c2c28bf5052e) (w 0x3240e04953801a 0xd0c5f584d90652 0x44c5fa8295157e 0x5e460788550456)) (q (w 0xf0c5a2895300e6 0x14a412b84bd0782 0x7a604c81e90a56 0x12fa14ac4cd0de1) (w 0x1ed20f4c25703d2 0x2ad207ec3c501fa 0xad42cf46198c32 0x2d16159859e92a7))))) (q (q (q (q (w 0x1f225afc07b16bd 0x94c3e44b878aea 0x203a5d1c575171b 0x260a5f7c80b09fa) (w 0x2bfc3ef49839746 0x5e40cc8a669747 0xdc01c824094cf 0x260c5a28a6717e3)) (q (w 0x299e1e183c10c32 0xf0c1e08b671711 0x301e1c2841e9713 0x18645c4817914c1) (w 0x2641e18a6713fe 0x7a612b84bf03d2 0x166c5548c070d25 0x2ab44ff83c30b02))) (q (q (w 0x28143ea4a618b4a 0x1f6c3ef87d10fba 0x208c0a5878094cf 0x1e9412e87749713) (w 0x30462ba879a980f 0x2e9a609c9230f19 0x7024a9c953168a 0x88426d8adf012a)) (q (w 0x305603e834712ca 0x10c60a8953169d 0x254e3db825d0f0a 0x196c0bc8c0f10a9) (w 0xf041e1869f12a6 0x12f425f81e90132 0x17e40bb495384ae 0xf2c05981ee82ef)))) (q (q (q (w 0x17e62ba87e083df 0x7a43f089531765 0x1fe03f81c092a7 0x30563db8b43169d) (w 0x136419481650381 0x2fd455f834317d6 0x303c42a822b0226 0xf0c34f8c1502f2)) (q (w 0x12fc04c852b0782 0x7a44a98257097a 0x1932089c1e9177e 0x220c5d341c18236) (w 0xf240e083cc83d3 0x58401c41c19156 0x29c0b488da8653 0x12f616f822d0456))) (q (q (w 0x4ca25fc5710fa1 0x20c2099c0bf080a 0x29c11748db9756 0x2d3415c495382d2) (w 0x80c120823d027a 0x248c33489608407 0xad42fd8b328cd3 0x139c27281c092c3)) (q (w 0xb7c47389a70cd6 0x201416f87f48383 0x2cce2b8883a934f 0x303e5c584fd106d) (w 0x166c2cb8b5f0d25 0x2ea603d8ba8982b 0x1fc260bcbad1075 0x293260cc80105be)))))) (q (q (q (q (q (w 0x2ec2df4c1b8b5a 0x15ec013822d02c2 0x80c45984f110aa 0x176460d83c30782) (w 0x30762b88bda8407 0x307e3cb824f0f89 0x30743c6824f0f75 0x80e08983bb0406)) (q (w 0x30860898c1b182d 0x308e40689d51045 0x1a82101c20316c1 0x2fac5fa4c259696) (w 0x8fc1a18c2497d7 0x12f40638005052e 0xb7c17b839912b6 0x204c3fa88051052))) (q (q (w 0x1aca613c5d90b5e 0x1f4c3e887d9087a 0x12ec61385710faa 0xeec08985d90b5e) (w 0x20a2613cc210406 0x30a63fa880512a2 0x2d82538c89314e1 0xfd43ec4c27984e)) (q (w 0x140c2b887d50fa2 0x226411b88d287eb 0xe644cc895b0c36 0x20a43e782df05ee) (w 0xfd440987f5100a 0xd9c098836e846f 0x16042be800506c6 0x15c441841318b5e)))) (q (q (q (w 0xfd661388da86df 0x12ec1dd823711b5 0x4c41fa8c210406 0x143433742038226) (w 0x1f6416082f7087a 0x2dec51587d50fa2 0x44c26085ad0406 0x2ce42a7857c87eb)) (q (w 0x44c26085ad07ea 0xfd425a8c1687eb 0x80c5eb83bb0226 0x16bc1dd8a7087eb) (w 0xfd425b8c16896b 0x96c3c643f58226 0x1db63b68a2b14e3 0xd142f64b398406))) (q (q (w 0x17b63f287f70ff6 0x1d5c3f581c11011 0x1bc5b24c218db6 0x308425f82df0732) (w 0x234a037c5030bda 0x186c063889911e6 0xb7c1cc899912b6 0x1fd4402882905ee)) (q (w 0x236c20a806f1026 0x44c59c84bb07ea 0x1e9c12e877687eb 0x12d41dd83f4897f) (w 0x305a1fac1131672 0x12dc46d84b5846e 0xfd40898b390976 0x1ee451787a087eb))))) (q (q (q (q (w 0xfd61dd83f491e7 0x120c1a383270755 0x13e408f8123083e 0x153c0fa89cb0532) (w 0xfd42d785810afa 0x2bc2101c1130406 0xde424140df81be 0x47c09189ab083e)) (q (w 0x15f44e68c24864f 0x1a4c1c285a10b36 0x218460d85d906f3 0x80c08985a10b36) (w 0x159c078841087eb 0x80c2d085488a9f 0x97456c45498226 0xad41098529072a))) (q (q (w 0x248c3c443958b36 0x28be26f87b28d27 0x1eac3c98b131019 0xe541bc859a9673) (w 0xfd42a484c10baa 0x44c10188610b42 0x1e7412d87b486f3 0x44c4a68202872b)) (q (w 0x15f4266841e96cb 0x1bd2610c5a110c2 0x13041bc8b65081a 0x20aa1bcc1130a92) (w 0x2d963ed85498aea 0x272c0fa8b4309f1 0x15f42c083c30782 0x44c25b85a110c2)))) (q (q (q (w 0x309612387be9687 0x3082613c2470f8d 0x2d0c60a82b70276 0x166c1098379096e) (w 0x44c10188610b42 0x9743bd411387ea 0xde61da81128407 0x30a1fac4d30459)) (q (w 0x271a04ec09d023a 0xf0c1e085bf0652 0x2ebc04a84d8823b 0x1dee26e854089a7) (w 0x271e4a085750d15 0x2c4415a8b470016 0x1de612e87789687 0x1eea5d7c3790aad))) (q (q (w 0x2d8260ac77504a2 0xde42434c21975e 0x30b626f89509857 0x20c441488ad0fe9) (w 0x9743dc4c2f9026 0xc9c14c4c318f0e 0x16042be81f51396 0x30bc41d43278262)) (q (w 0x1bc4054c2f900a 0x24ee49d84949867 0x13e261ac77f0ee6 0x2f2c3e34c3786c6) (w 0x16e178805a9797 0x186c063889911e9 0x12d416f899912b6 0x204c41882f7100a))))))) (q (q (q (q (q (q (w 0x30c44f087f50732 0x20a4615883b06f2 0x9443e744b5975e 0x1e1c25a811d11eb) (w 0x12d61bc89e1175e 0x12244698aab11cd 0x186c45e8899112e 0x266421d843f0c3a)) (q (w 0x10ac17b86b305be 0x12d461787f5085a 0x1cbc3b588291076 0x204c40288310dde) (w 0x1e9225acbaf1856 0x4b425a4aab84ba 0x2552096c37913c2 0x1eec281843d113a))) (q (q (w 0x1f6c3ec87d50eea 0x30ac5d6811d0ae2 0xde44f0812d096a 0x305c0378baa825b) (w 0x2ebc25a812d082a 0xd1c1d5412d9856 0x158c20f8483080e 0x272c42a811f0246)) (q (w 0x16bc09885810afa 0x47c1dd812c823f 0x47e1bc8c2b1842 0x22096c5750ffd) (w 0x2eca098c5a30a96 0x228412f84b5823e 0x227615a89408a97 0x152c5d5cab50fc1)))) (q (q (q (w 0x97c51c454b823e 0x47c2a5835d16d2 0xa94288858c8a97 0x47c2a58baa8a23) (w 0x1cac26f809a8a97 0x21325d7c8390ece 0x141c0c64bb38a0a 0x305e0a38470831b)) (q (w 0xacc5824c21887e 0x1a7a615c6ad0332 0x30e61e18c2f8782 0x2d3c3cf80431856) (w 0x9743c287b704b6 0x47c1bc87b716d2 0xd7441e454b8a96 0x30ee2ba8571106a))) (q (q (w 0x249c426818d10d9 0xf9c56d418d90e2 0xb261a982c887cf 0xdd207fc07d01fd) (w 0x113c556435386a6 0x26361ec898c86eb 0x145256dc491181d 0x108449b45158a56)) (q (w 0x2f0e1e08bc2926f 0x2582119c2330e59 0x10b456e472d8426 0x6e00d8b1a92c3) (w 0x652086c13b0219 0x82c26d8b4d06c6 0x65604084a7011a 0x113c22a85990282))))) (q (q (q (q (w 0x2b7629185a90b2e 0x65258dc5b11499 0x2a64465859708c2 0x2b6a0cac52304ca) (w 0x21400d42658a76 0x37e00880de8037 0x21e208ec3bb0239 0xd7425a48798e6a)) (q (w 0x12d608f87e116d2 0x22f44558225112d 0x20e416f89990c3a 0xbdc4138803096a) (w 0x1f84111854b0fe6 0x89608f882f1022 0x292225ac4e71521 0x27a425a88710cf6))) (q (q (w 0x10241d389fa8a97 0x10240a6848093f7 0x7045d387f31732 0x169427d852b0a52) (w 0x20d45c8883d06ea 0x105461d88390bf2 0x200c41787670dd6 0x47c3f0846b1022)) (q (w 0x223404d4225844a 0x17e62d689b48903 0x1dba4dac25b0f21 0x2b6e12e8a9184b6) (w 0x2d36160825b1821 0x2d325c8c4110acd 0x28aa5a6c5f90b4e 0x2d365a682230bf2)))) (q (q (q (w 0x1b3415985f916f9 0x2df622d845d1282 0x1f8c2d682c116c5 0x2e6645e802896c7) (w 0x8945a68b7d16c5 0x2d8e2bf8b90969b 0x24e25bec56b1369 0x1a9249cc4fd09be)) (q (w 0x1bb40058b91801a 0x24e43ff83c1184a 0x2df45ba87e505ee 0x168422e845b0fee) (w 0x2df64008b770ef2 0x2b6a1cac2230729 0x1f2a56dc5a116c6 0x15d43f74c0f848e))) (q (q (w 0x1ef2612c6b31823 0x15ac43582470d66 0x1d062d08c0f0e82 0xb7c48c8b990c81) (w 0x3433e486b8fe2 0x304233ec00b001e 0x156a5ccc67d0dda 0x13ec2cc82b30d66)) (q (w 0x21ac5cc82f70cde 0x1d063a085a10baa 0x1f9c5ccc4fd1859 0x1f0437685d5101a) (w 0x16843578809048e 0x117456d8741101e 0x2d345be843108b6 0x15c46184741844a)))))) (q (q (q (q (q (w 0x4dc4f14adb8446 0x12ec1be8469027e 0x1fd2607c40d0086 0x15c4414883b0d66) (w 0x203c61988129823 0x28ac56d8c0f1822 0x10c411184150e82 0x1d061128b4d16fa)) (q (w 0x2d8c5bec2670f19 0x1db2608c7750b42 0x88c6088c151816 0x17962f2884c9817) (w 0x1bb45cb899514cd 0x250412387bb0baa 0x10c422d845d0b42 0x1bc607876c932b))) (q (q (w 0x26543f187df082a 0x88c5a687411816 0x14842cc406f844a 0x3c5c847418b4e) (w 0x14ac096476d8016 0x299e359867c932b 0x15d441586ed184d 0x116c3ed85a10122)) (q (w 0x1bc3ed836f08ba 0xea42a9406f844a 0x9743c343a98ab2 0x2a0e2038a828ab3) (w 0x16bc2be84eb16c1 0x2e4625d8562969b 0x101c2b8825b0f42 0x102c56d4c0b8b5e)))) (q (q (q (w 0x2d3460583ab090a 0x88c4e582990246 0x16bc2be858103ea 0x894037844f089a) (w 0x143c2248a368757 0x19b44548489096a 0x1504341867f0cc6 0x12143ef838f0a06)) (q (w 0x1b1c38484071506 0x13742d787e30e86 0x13ac286874c890b 0x1f7a286c4dd0fa6) (w 0x1914316850d11ae 0x48c24287d11232 0x16040fa8299022e 0x1f4c11185af0afa))) (q (q (w 0x1f544a081f70fc6 0x113422884310756 0x236c112806f089e 0x1be112806f089e) (w 0x1e7c091c2b30e69 0x2da44c0825b169e 0x89603787e1044a 0x1f945ba82f71271)) (q (w 0x12ec3c843ab8fee 0x12163df85650cd2 0x121415984670479 0x1ffc27e84df0756) (w 0x306c2d088010bb2 0x47c22d845d0eda 0xeae11287a916ee 0x169c60d82c11141))))) (q (q (q (q (w 0x119c60d8a3888cf 0x15ac35987a688cf 0x93c3c482510ee2 0x21ba242c7b50f46) (w 0x3094435450d90be 0x1dba46bc5650976 0x2b545c38251049e 0x121624285d911ae)) (q (w 0x12143d785d9178d 0x19a42bf8792890b 0x13f45cc84df0fce 0x203c3e085d9101a) (w 0x121624287ab1012 0x121451f86ed1141 0x10c422d845d0b42 0x21e41598a669143))) (q (q (w 0x16842bf8b6310d6 0x235e56a811c90f3 0x1b6c3ab86f70381 0x15fc43c87eb10d6) (w 0x105445085d911ae 0x116c22e85a1090a 0x48c46b46db8862 0x1b6c2d087ab0d5e)) (q (w 0x116c22e85a1090a 0x1216233811f0862 0x15c436dc8f50f0d 0x12145998237181e) (w 0x89408f83ab08ce 0x1bde12787c8846f 0x8941d584851839 0x1d643dc4237846e)))) (q (q (q (w 0x4fc5b3873890f3 0x1c1c4e486ad047e 0x2d82450c485023e 0x244437d80bb12da) (w 0x8fc0d6801102ca 0x1c2c4508a2b047a 0x121438389c908ce 0x8941d58237023e)) (q (w 0xeae2d0857e846f 0x1f543e986b30fa2 0x19a2233c7d90fbe 0x17643ee84fd09be) (w 0x10c4233878d0b42 0x306c3ef87bb023e 0xf6c17d893a88cf 0x1aac321866d13aa))) (q (q (w 0x1f8c28182a30b1a 0x1eec60d87df08ce 0x1d0c363811f0862 0x2172233c7d50fb2) (w 0x2504159823d0422 0x84608f845b08ba 0x2754322862d11a1 0x8f411f8185018e)) (q (w 0x84438387e31392 0x1f642338c1b0fbe 0x89411b87d50f4a 0x17642a44211823e) (w 0x1b4211bc7b10b42 0x1f6a233c3cb014e 0x8443ed836f046e 0x5e461c4211844a)))))))) (q (q (q (q (q (q (q (w 0xad43564237845e 0x2d1c5c9436f9872 0x107c1e183470d3e 0xf0411b836f0642) (w 0x8fc06c811c8643 0x2d44002436f856a 0x291418d4485852e 0x231a2a4c5931302)) (q (w 0x8b43b080050af6 0x47234fc5d9045e 0xdbc24285851802 0x1e455f436f8d3e) (w 0x161411484850396 0x10c05d88550397 0x20e435987f3046e 0x20bc08982510f0a))) (q (q (w 0x5e418d42299006 0x2e746174485845e 0x121405a80bb10aa 0x116c22e89810b1e) (w 0x1e145c1879f0452 0x20d42ec87cd04a2 0x1f8458b88270aea 0x84440882250f6e)) (q (w 0xc86190836e8453 0x152410882250f6e 0x15d441a85d90452 0x84411287b70fc2) (w 0xb7c31089988453 0x72c02187f305ee 0x9443c280bb10aa 0x20e44178237014e)))) (q (q (q (w 0x44c1908b850f9a 0x15d441a82290862 0x1f8458b88271022 0x84411287b71006) (w 0x44e10887e116d2 0x72e08f844f1471 0x16bc108c5d916c1 0x72c112c11f089e)) (q (w 0x72c11287a48397 0x8962d6899e8397 0x249a114c55d0226 0x144422485df1292) (w 0x195434186ab15ae 0xb8a11bc66f05f6 0x239c2498a2505f2 0x14541a484da85c7))) (q (q (w 0x22e2190c52b03ae 0x44455e436f881a 0x57443743218642 0xd4c31a84cb1132) (w 0x2cc4b08a4b1236 0x213413685f30c06 0x26a1a9c39109fa 0x574000849511d2)) (q (w 0x18a419c84cb039e 0x176c02882f90c0a 0x15fc5b744858cde 0x1ffc50284fd0fca) (w 0x2dd228ac66d0fee 0x2dbc34185410afe 0x20043ff84fd0a2a 0x1e0a28ac5a10ffa))))) (q (q (q (q (w 0xb7c12e87f10ad6 0x198c4b7879d0912 0x9742ea876e8a93 0x1ef22c7c96f0afe) (w 0x21bc0c2824700da 0x122416f858f0fde 0x15ac3bf458f8b42 0x24b43cc87ed04ba)) (q (w 0x15242c7882b12fa 0x15262d086630cda 0x10c43a684fb10c1 0x168443587f10b1f) (w 0x17cc2bf83948be7 0xd4a2f9c5a1105a 0x150c2a0821b0432 0x1e0437c860389fa))) (q (q (w 0x188600e891f0e66 0x1e0427e83530a81 0x236425a825d0e66 0x226442481f9092e) (w 0x308431086350c76 0x1d1c30187ee83f3 0x7e42b586cb0e1a 0x2a322b5c8ad1842)) (q (w 0x180e019802f0062 0x86c1c8846d0909 0x1fbc27e85430a82 0x10b421586030e8e) (w 0x163e2c786b2890b 0x121427e82190a85 0x15ac2bf86cb0fde 0x13f43cd44858b42)))) (q (q (q (w 0x7e22b5c97f0a82 0x404d41f98baa 0x19ac45e8219039e 0xce4265815d092a) (w 0x1442ed86290c0a 0x19bc35e821b05f2 0x16e427e8b130a86 0x224301846d085a)) (q (w 0x26e2b58391072e 0x1e3c3f784fd1625 0x163c242809b03f2 0x91c52e409b8b42) (w 0x199c2cc889f055a 0x30b416f892d09f6 0x5762d083ab0fda 0x5740fcc25b0f31))) (q (q (w 0x1a0c2f9809b1056 0x9bc2a486550cee 0x15fc59c409b8a2a 0x20345cc8bef0fce) (w 0x168404d880b101e 0x8a420a82ff0a2a 0x16842be810109ba 0x1e9a04dc55d0226)) (q (w 0x1ec41e2874d0afe 0x122c0da849482bb 0x1a4c34186630cda 0x1ea43da815d0f12) (w 0x26c1e287b10f56 0x15f408084dd0452 0x26e2ae81130b42 0x12ec2b4840d0ef1)))))) (q (q (q (q (q (w 0x6d653f896e82bb 0x140c2f6815d1369 0x26c3fe88051002 0x27843c1415d8452) (w 0x1fc419cc25d0976 0xce21cbc6431232 0x78c56043398452 0x122444b8931062a)) (q (w 0x191445e88ab11fe 0xf6c16f83930c82 0x195419c8b2d0fe2 0x1d8c37381b3072e) (w 0x209459a8961105a 0xe54114809b02ba 0x97461a43398452 0x1a1453443938cda))) (q (q (w 0x61412083931416 0x19b41bb8493092a 0x275428180c70c86 0x23641b78559087a) (w 0x152a1c9c6630c86 0x1ae21cac8bd1156 0x25840ef823704ba 0xdbc2ac843d0a06)) (q (w 0x180c04d83930caa 0x26621c9c15d0672 0x9043de439785ee 0x31c17c818510be) (w 0x1fd44ea88d511a2 0x236418b8377072e 0x198c30f86430cda 0x234c0ff88e6890b)))) (q (q (q (w 0x22f445588990a96 0x10ec21f861d0c36 0x1dac3fa86b3072e 0x8da0ffc6030dde) (w 0x258435981df0d96 0x19540ff843d0a06 0x180c04d8393090a 0x21c20ffc15d0672)) (q (w 0x9043c5439397ca 0x2754063824704b6 0x19b446881850c86 0x19540ef8236890b) (w 0x10f42818961090a 0x180c0ff88e31452 0xbfc19c815d0136 0x2c920ffc55d0226))) (q (q (w 0x225a242c7ed06de 0x1042e6886d02de 0xf3418c82f3015a 0x18e430f86431262) (w 0x1512056c2df0cc6 0x16ea0b7c58d057e 0x142416c821b09ce 0x11d40a3816f0a16)) (q (w 0x195434186ab15ae 0x6cc2428399015a 0x10f44b087210dbe 0x11d2056c8211062) (w 0x2b40fc42bf828e 0x57404d833903fe 0x7e62b6880c815b 0x1f9c25d89e10405))))) (q (q (q (q (w 0x7fc12d879283ff 0x97402041ff815a 0xc641e4867b0b9e 0xb7c1cc86390c3e) (w 0x19540b784748407 0xa820b7c6ab0d06 0x110c220884d17ce 0x1a0c2a2821902de)) (q (w 0x249410142f38caa 0x139427382f30cc6 0x140c0ff839912a2 0x202c4048813101e) (w 0x2b4369874f0e2a 0x2b60ae82290136 0x175c42680cf0005 0x292c4ea8bf3030e))) (q (q (w 0x19b425a8a5f0a96 0xbec33186390c86 0xe21e866f05f2 0x61442f82410f45) (w 0x19b44ea88d1018e 0xbec360873b0c86 0x2b2c11b415d85f2 0x10f4337815d0caa)) (q (w 0x1ebc3da87b9146a 0x1b043d887ab0f52 0x26c056873b0e02 0xac42cd409b8452) (w 0xbe424940ad88ba 0x61e17b870e82bb 0x7fe1cc82a10a89 0x178a101c1fd03b9)))) (q (q (q (w 0x2b82114c8ff1482 0xce60388739134a 0x2e7a242c3a3065d 0xa2e14580630212) (w 0x14561e183c117e1 0xf0418d8b730575 0x8b4602809d116e 0x26c28ac515051e)) (q (w 0x15422a4c55d0226 0x42442a822b1702 0xa3c5798a590502 0x26c2a4854b83b2) (w 0x17622a4c55d0226 0x306c04d85490b42 0xdbc18645498136 0x43c1e0831b0836))) (q (q (w 0x2741b3855d0226 0xa2c5cf875d06c6 0xa3c115822d02fa 0x1632145c55d0226) (w 0x7cc3ae430d9716 0x1524145822b02fe 0x1574089809b051e 0x10f4186428b8786)) (q (w 0xc342498b3a8aa3 0x25c441b45599716 0x1aac2ac88311076 0xf7c32286430c5a) (w 0x31c1b3838d05e2 0xd8c14d8bb10836 0x2bcc14082410eba 0x5ec0b181610e62))))))) (q (q (q (q (q (q (w 0xa3c2a485310456 0xa2c04d855d0226 0xa6c11c855082f7 0x8ac0b4816315e6) (w 0x307c2a4875d09ba 0x44c1478a5902f6 0x8e6145809b0aba 0x1f3c3d082650cd1)) (q (w 0x8e426e88311076 0xa3c52c817b0eba 0x15242ae81130136 0xa3c440417b8516) (w 0x44c04d817b0473 0x5ee04d8c1b0aba 0x44c28a8c1b0a95 0x204c0fc809b0aba))) (q (q (w 0x44c04d823902f6 0x28043b0409b8aba 0x406080857c82f7 0x60a11cc0dd1209) (w 0x7c40c1426583e6 0x26e1dd809a8517 0xb2e186856d0595 0xc363e484df0f95)) (q (w 0x14562c2836b1461 0x1f243e58b130f15 0x93c3cd45318f46 0x1cd2298c5310ada) (w 0x99c3ba45498552 0x1c4582454b8f1a 0x1566040823e8aa3 0x15ae3e88ac70f19)))) (q (q (q (w 0x1ee22acc5590481 0x208a2c7c7cf048e 0x173641287eb125a 0x23c22f6c3f71171) (w 0xd941d645f38982 0x1e1a199c3330662 0x2484140436584ce 0x87c0ce81c8875b)) (q (w 0x1886614883a833b 0x18c63188a9f0c9d 0x11f45ee840b02a1 0x28c41b3888f0906) (w 0x16bc2c0857d0526 0x1a72241c09b02a3 0xf0c1f38bc31762 0x16bc08043e78782))) (q (q (w 0xf9a327c09b0c6b 0x224c04d8451089a 0x193c241809b0b5e 0x1ef4125877687cf) (w 0x2d041918b27125a 0xc8e16886630cda 0x224c19186ab0595 0x26c2d78581051e)) (q (w 0x10c4327895907ce 0x1bc0e542cb8906 0x26c2ae82cb00df 0x74c1e080748397) (w 0xc8e14182cb8786 0xf9e13e87610455 0x1bc0e58a1f0135 0x224a0e5c09b0aba))))) (q (q (q (q (w 0xe8453d44838b5e 0x16bc2c082931462 0x26c0e58483080e 0x193e14783e68397) (w 0x26c2ae81cb00dd 0x47e0a8811e80df 0x1be04d806f0896 0x15240e5c7390ab1)) (q (w 0x26c227811e8897 0xe4251406f80de 0xe24251411f8616 0xe0424f43898942) (w 0x221c08f4669870a 0x127a08fc4b10616 0x47a33bc4a30bf6 0x1fba08fc3c30782))) (q (q (w 0x25443de46859332 0x1ba349c7bf0f8a 0xbbc20f411f823e 0x27d427883430b0a) (w 0x15a418f81c885df 0x128429b8207063f 0xf045ae88870336 0x47c25883c305de)) (q (w 0x15b4479411f80de 0x5940de42078d86 0x99234ec4a71776 0x2e9420e851515e6) (w 0x1a7429b83230596 0xf0418582eb16ba 0xbbc1e1811f075e 0x6f44c7426580de)))) (q (q (q (w 0x69625081a502ca 0x9f41488af30305 0x69429b82cb174a 0x99425783c116ba) (w 0x47c03783c305de 0x15840798206823f 0xf043918076837b 0x1e82132c3c30a4a)) (q (w 0x20ec3dc88371626 0x54c2bd854e85df 0xa3c149851513d6 0x279420f837f01ce) (w 0xe24334849f0bfa 0x221c02482eb00f6 0x1bc1e1811f00ee 0x153e0d3823c883b))) (q (q (w 0x3ce2b080f30de9 0x3141c683670afa 0x28c4149833d02a6 0x221c02484a713ca) (w 0x1dc2a780e7083a 0x47c03d83c300de 0xa4413c89348bfb 0x9e40de858084f3)) (q (w 0x107c08489eb02a6 0x1242fe849b070a 0x153c073841d110e 0xf0c037826500ee) (w 0x221c327811f00f6 0xf0c08f807700de 0x27942bd856481cf 0x3e410341bd8712)))))) (q (q (q (q (q (w 0x12413c85810ac2 0x27ac0de84b1093a 0x6f603d89cd02a6 0x6f41478a5907cd) (w 0xdec1c08515083e 0xf0c03b82eb01ce 0xf04037811f04ca 0x6f612387b281cf)) (q (w 0xda43ae853105dd 0x153c443804505da 0xc141e183c100ee 0x23c1bf852509f6) (w 0x1f403d80e7095e 0x1f22022c11f00de 0x47e2b680e7837a 0x20ca022c3bb0089))) (q (q (w 0x128a103c8230d0a 0x50a132c0390076 0x112072c0e502ae 0x90415d4045844a) (w 0xc6c01b803900e6 0x215201bc3c30782 0x7642c282810212 0x47c2c7403992d2)) (q (w 0x2ec40b28281051e 0x47e02280370072 0x47a0a1c2130a6d 0x50c2508081021e) (w 0x11403780370072 0x107c079888e823f 0xa4c1478a31018a 0x4f409a81650502)))) (q (q (q (w 0xc2c5dd84a7021e 0x47c25884af0092 0x2ec41dd80390286 0x1bc1e18037002a) (w 0x21d42504037808a 0x992062c6770102 0xda079c3c10786 0xe042ff411f96ce)) (q (w 0x12f43f74143870a 0x55e3108b310ada 0x9e61038a551845 0x9e427f84bd0fe1) (w 0x9e42e487f484f3 0x13ec1c682f11662 0x3e41b380a702ae 0x16fc27c8183018e))) (q (q (w 0x158426e81f30482 0x54c0b385810b0a 0x107c084827b04ee 0x12c425780490286) (w 0x1ec15d81a70712 0xeec008803700fa 0x11408f806f0072 0xd1c292888a806f)) (q (w 0xde11280368073 0x1ea43d9892d0f4d 0x54401b40458f6a 0x106c0d380d4806f) (w 0x65c03e807b16ce 0xa0a06ac03700de 0xc2c38d411f8406 0xa0c0628213095e))))) (q (q (q (q (w 0x1ffa0abc00d03a6 0x18d43814183840e 0xdc1e083bb16ba 0x1a720e9c06f0786) (w 0x2f8429b81a5152e 0x106c0ab80790282 0xf0c0e980150776 0xde01b806f01aa)) (q (w 0xda06ac3db0f81 0x1e408f4037844a 0x74e2d7856282af 0x113c0a84203880e) (w 0xc2424f4151806e 0x241c00742078a5a 0x1bc1328207018a 0x14b44304225806e))) (q (q (w 0x9e6037803704ef 0x241a112c225001a 0x9dc0054291855e 0xbb603780370522) (w 0x13ec2918c2d0d15 0x2343b6867d002e 0xa4413c800f0ab6 0x544176806f006e)) (q (w 0x54a13cc06f095e 0x9dc00641218242 0xa44176822504f2 0x127a112c03700de) (w 0x9de29780750602 0x28f213cc00f04c9 0x1bc2d08279055e 0x9e601b822508b6)))) (q (q (q (w 0x345a4852f0349 0xabc2d08a3c834b 0x9e4176c00b0523 0x89422d806f034a) (w 0x29f44bf4279806e 0x1a2c177c4df125a 0x5c01d839913e2 0x1c43b6867d12ba)) (q (w 0x544148800f0ab6 0x9e425784b108b6 0x54601b822500de 0x34185852f0e35) (w 0xbb40a84291802a 0x116c13c84af0522 0xdc037822508b2 0x226c28d898e82a3))) (q (q (w 0x54425485a7064a 0x2b20a8c03700de 0x54601b81510b42 0xc9a112cb030da1) (w 0x18344e842798b5e 0x149c57142ed8342 0xc9e22d88c8864b 0x15921bdc4011721)) (q (w 0x25d423a43e78982 0xadc0408622883b 0x2e6c4ae449b96be 0x2c0078034893b) (w 0x116c22e800e893f 0x13fe2d08a1089f3 0x28f228ac1a11609 0xacc5c7451b8566))))))))) (q (q (q (q (q (q (q (q (w 0x39608780e48a63 0x157a29bc4b10aad 0x2b8a2a7c4df14d6 0x2c4c3db458f8a5e) (w 0x7d461b45bf8f3e 0x18860a382a08bfb 0x62a311c2af0b35 0x13f4437854303c2)) (q (w 0x70e25981c28317 0x2b8a0f0c2b3047d 0x344e3464f8966 0xb261b982c88cd3) (w 0x7f6158810f03f9 0x90a165c2cb1589 0x10c54243738566 0x676021819c8cef))) (q (q (w 0x71212bc4ab04ad 0xac42cf41c58086 0x1a160d089908957 0xc8a2e6c5cd0ff5) (w 0x1222191c2af0836 0xc6a164c4cb0592 0x116c22c845d0522 0x106e48e87f08637)) (q (w 0x157c34688ed0a99 0x10c4191831b0226 0x1e5a265c3b508b2 0x153641187af12fa) (w 0x132c34ec4b31111 0x23b41ed87f68d3f 0x7bc57f46b98d1a 0x7be38e88230f5e)))) (q (q (q (w 0x1c543d585b715fd 0xf2c1ed81190b6f 0x4641ed880c8233 0xbc435c81ef08e2) (w 0x24c46e8209094a 0x1b9434f81a504ee 0x14bc265845d08b6 0x23b434788ab055e)) (q (w 0x1a5c32c81df0d1a 0xed421884590abe 0xf6c17884a48233 0x20242a684b3033e) (w 0x1a34476868f117a 0x15361ed85b683df 0xbc42a683db165d 0x24c46e8209094a))) (q (q (w 0x116c34e81a504ee 0x22f4157852f08ba 0x157c34688ed0d1e 0x10c422c8bfb085a) (w 0x12cc5614093876a 0x7bc0498bd8834b 0x77c29784cb0232 0x11642af86970cb2)) (q (w 0x1e7a049cb370862 0x1edc12d852f0c9e 0x1d22049c4cb0126 0xd5208ccaff0aea) (w 0x67c25282f107b6 0x1a3447681190966 0x14bc4e08bd90abe 0x15d43ef41198862))))) (q (q (q (q (w 0x46413bc83303df 0x2efc04984cb08b2 0x27a42ee40938126 0x33c4364119896a) (w 0x86c1508555124e 0x215c56582fb07ba 0x3f424a8a2502ba 0xf1451787b10f56)) (q (w 0x1ecc38086c10f5e 0x1a3c45e825f0f52 0x23b434a862d1316 0x1a5c32c81df0d1a) (w 0x1f4a07ecb370abe 0x10c407e412d825a 0x57622c8093076a 0x18a430281cf0591))) (q (q (w 0x138400080510bb6 0x22f433a8baf09c6 0x20bc27e87670dd6 0x1f32000c83909be) (w 0x31c0c2885f048a 0x190433583dd10de 0xbe417d87670dd6 0x40e7c4fd0cde)) (q (w 0x25840fb84150cde 0x200c21884591022 0x20e441784fd076a 0x1edc08982af04de) (w 0x24c0ae8835104e 0x1efa049c3b508b2 0x5760638253171e 0x94c0ae82b30f7d)))) (q (q (q (w 0x11643fb855f0d4e 0x1f620aec3b50862 0x33c13642c98aea 0x1e340b5897f02e2) (w 0x13843e882db034a 0x2e8c26f892d03f6 0xb24565857503ee 0x1a544c588bd0a5e)) (q (w 0x22ac00e86970cb2 0xf6c1788a630d1e 0x157c34688ed07ba 0x16ec3108474819f) (w 0x33a0b5c39905ea 0x10c434b865903be 0xd54191815d0abe 0xc8c0f7832308b2))) (q (q (w 0x31c2988b8c819f 0x23b4067880d07ba 0x1164218855f0d1a 0x33c1918bbe819f) (w 0x184c10d8176819f 0xb8c49185430aaa 0x2bfc0fd84fd10de 0x1ffc40087fd09be)) (q (w 0x262c34788bd0ff6 0x5762af86950c5a 0x14320b8c28f0455 0x5c4049417786ee) (w 0x1f6c0bb87ba834b 0x6940f081778aea 0x2bfc0fd816905b6 0x77c34a862d117a)))))) (q (q (q (q (q (w 0x22ac00e86970cb2 0x5741ee80c70d1e 0x23b421880930446 0x33c1da855f0d1a) (w 0x5c60b48170834b 0x7bc3ae84dd0c12 0x18220d2c093034a 0x6341f284e702da)) (q (w 0x5b617c80d301a2 0x27a40b681e10f91 0x208c4158acb06ee 0x298c06381a51066) (w 0x57400e83db07ba 0x22ac049822303ee 0x23b434a862d0d1e 0x1a5c32c81df0d1a))) (q (q (w 0xed421880cf0abe 0xbf410d8b0c834b 0x137c16d83910a86 0x2b2c4b8854f144a) (w 0x203c5f78b2f1732 0x1b4c3fb8809101a 0x19640ef81a51016 0x1a5c45e898b0c5a)) (q (w 0x10c42af868f0d2a 0x69622c80cf076a 0x23b41ee80c703c1 0x122a0f0c55f0d1a) (w 0x73c45e84df02e2 0x20e441a8113055e 0x20bc1da84591022 0x33c0d280930862)))) (q (q (q (w 0x33e258858e8127 0xed404981510259 0x1e341cc82ee82e3 0x33c4df85750fb2) (w 0x7be53e85ba834b 0xed403784af0aad 0x5440b881a50126 0x5c604983b500de)) (q (w 0x33c3cd8af90ded 0x24c0b883b500de 0x24c1da815104ee 0x7cc2c985528127) (w 0x14840f28181042a 0x147410f819f0386 0x1ecc131879a819f 0x33c5d58575106a))) (q (q (w 0x24c18d82570cca 0x24a067c093162e 0x162441f41718cca 0x24c29085a3162e) (w 0x11641da81710226 0xc7448640cf819e 0x81446084a50752 0x1d042d384a9041e)) (q (w 0x24c29080cf00de 0x1efa049c45b076a 0x216411940cf84a6 0x25b426b805d0af6) (w 0x27c45238ba10412 0x14ac21883db05e2 0x5c6049868d11da 0x5c412981a90f81))))) (q (q (q (q (w 0x5c604984591532 0x27c4178825301a9 0x10c40b882b3041e 0x1a34476809308b2) (w 0x5c612987ca81ab 0x1e7a06ac0d50abd 0xbc45d08181849e 0x23b440887cd07b6)) (q (w 0x12cc4cc87f2833f 0x1e7c5d082f1064a 0x1f340cf861b049e 0xed440184590862) (w 0x20e4049882715f2 0x168c16040d581aa 0x35604980d5033f 0xf0c1e081a31165))) (q (q (w 0xacc295865b047a 0x69612987c68347 0x2ba40ea841909b5 0x14ac22e845b04a6) (w 0x116404983210226 0x90c44441a9876a 0x1a3447683dd018e 0x44c4d982b30abe)) (q (w 0xed4218832108b2 0x35404981a90346 0x68e063823e81ab 0x27c426d84af0ea1) (w 0x1164107820b018a 0x1bc295845d08b6 0x12c419240c5876a 0x3142d08a988353)))) (q (q (q (w 0x24c06a83b500de 0x3161298ae08127 0x3564c0845d08b6 0x35411a833906b5) (w 0x1c401d89f10d16 0x117422d800b001a 0x125206ac09309f2 0x22ac4f4816d0a0e)) (q (w 0x157c34a862d0d1e 0xbec17c80d310a2 0x19640158acb01a2 0x23b41ee83db0d2e) (w 0x116435784310d1a 0x1db42af82010032 0x116c005800d076a 0x2bf200cc4f908ba))) (q (q (w 0x2b8400c8017162e 0x117400684f90016 0x164c122401988b6 0x1a2c12f8a3f0bb2) (w 0x2c39c80710aea 0xce44a0800d09f2 0x116c22e8019046a 0x35422d845d0122)) (q (w 0x116c22e855b1302 0x27c44e340198126 0xec00c806f02a2 0x13e4038800b001a) (w 0xed422d845d0126 0xa4432789de8033 0x14bc159807900ea 0xae1e1807d07b2))))))) (q (q (q (q (q (q (w 0x1d4148864f0301 0x14bc15987cd00f2 0xac1e1807d07b2 0xae00c89070782) (w 0x1672049c25f02b9 0x200a068c5210b46 0xabc06883210126 0x24e01583b50032)) (q (w 0x1f4c06789951689 0x24c1da88030032 0x3461af8b188127 0x167a069c52110fd) (w 0x57615780d58032 0x834579806d107d 0x1e403e815d0bf6 0x292c000415d855e))) (q (q (w 0xa3c16540019156 0x19bc00081ce82db 0x20bc41c84fd04de 0x292c2e386788003) (w 0x150c10d82a106a6 0xe543408a250a82 0x421f843b109a 0x1cac375826f09be)) (q (w 0x20bc41c84fd0ece 0x20d40b687b70003 0xc84157815d104e 0x24c01581f7082a) (w 0x15d41ca87a482db 0x7dc07e843f109a 0x298c34788ab003a 0x18b434688ed06ee)))) (q (q (q (w 0x1a544c584fd14d2 0x5da07ec3d90abe 0x1a3447683dd03c2 0xbe434788ab003a) (w 0x13f4534862d12e2 0x5de2af86951316 0x1554134818b0325 0x18042ba8ba309be)) (q (w 0x5dc21f806b0bee 0x29a45e480fd0446 0x22f40fb84fd10de 0xddc531868f1316) (w 0x18b434688ed16ca 0x5b4089855f0d2a 0x24c1da83d90056 0x2d142fd8af680d7))) (q (q (w 0x1f400c806b171a 0xf640b6811300f2 0x5b413b802b076a 0x1e2c021849a80d7) (w 0x1ef42cf82691576 0x23fc03c8253072e 0x22140d2855f0d2a 0x44c035852b168a)) (q (w 0x24c0b6801906f2 0x24e1da83d90056 0x5c207ec2530e7d 0x1ac2958b450126) (w 0xed40b681130032 0x64069802b07b2 0x1ae21f8ab28057 0xac049c9af0fa9))))) (q (q (q (q (w 0x24b43e8415d82ba 0x5c61da80ce82db 0xcaa0aec3bb02b9 0x244c1af80d10826) (w 0x2d1401589bc82ef 0xeec00c815d0a56 0xac1dd881082bb 0x14bc430402b82ba)) (q (w 0x641da802b00de 0x1a2c61680168057 0x156c007800d0cfa 0x2dd42a7415d8eda) (w 0x1fca0c0c8030ffe 0xc3434941a585be 0x60441f81a48387 0x73e3728c190dca))) (q (q (w 0x2e9c0f0c2530671 0x20fc41c42058a5a 0x7fc17a8b2e8413 0x29a446f82df1332) (w 0x82c31287ee8417 0x82c21681ce8417 0x262c47f85cd141e 0x1a3c34a88bd0cea)) (q (w 0x73e0c081290abe 0x209c41a8c2d0fe5 0x8240c081cf0417 0xcdc1a681cd069e) (w 0x43c20f88b70506 0x265c1da802b02ba 0x14b41e083c309f6 0x157a0c0c0190b3e)))) (q (q (q (w 0x8240d785bf0ce6 0x6ba0e7c4b3035f 0xa4c07281cf038a 0xcdc0e6816302ca) (w 0x22dc141827f0442 0x43c0ab81fd083e 0x13ec4cb802b040a 0x6041e180190b3e)) (q (w 0x55e126880281cb 0x1a3c45e84c90835 0x60641c88330abe 0x1a5447f8aff0305) (w 0x59c0b48bb90abe 0xbc41c0841f04f6 0x234370819b094e 0x55c0c083c10786))) (q (q (w 0xed407282b10056 0x59e00c8997098a 0x200c3ff80a51001 0x183c04e40a5851e) (w 0x54c11581bf045a 0x5ec11541818212 0x59c14781810502 0x644cb802b098a)) (q (w 0xed420780e50562 0xe24194884082cf 0xac44c783c3040e 0xa3c0b3802b01ca) (w 0x12f43f94167935a 0x26b4052828f02ce 0x59e1da8019132e 0x240c0b480a70ba5)))))) (q (q (q (q (q (w 0x20e43f882df0cc2 0x59c41f820a82f7 0x265c10483b502ae 0x94c0e141578032) (w 0xed400c899702ce 0x55c05281670416 0x5ec1da8019132e 0x265c1da8157014a)) (q (w 0x2c0ae40a58032 0xed405284fb0a5a 0xac400c89970056 0x12cc04740a581ca) (w 0x5a4420408f8056 0x55e5c6828f15fe 0xac4052808f13bd 0x2940478b8501ca))) (q (q (w 0xac10280e50562 0x1b2047c0e50562 0x43c141811f02ca 0x2b3c156852d0672) (w 0x64015808f046a 0x2960b687dc811f 0x396005800f0cd1 0xcc0178ab70e29)) (q (w 0x59e2ba87ba823f 0x23c4c1417b84a6 0x60e21d83da8303 0x6060478181177d) (w 0x8ac57d80ed1779 0x3b657281a1045e 0x2d9a0d7c1a1161d 0xed407681bf82f2)))) (q (q (q (w 0xf7c38a41c3932e 0x3b20e2c033005e 0x1ea43c88aff02d2 0x8fc06c876e81db) (w 0x167c296899313a2 0x157c4a387a6839f 0x6be4448a3f035e 0x70e57281c30e71)) (q (w 0x1e3c19e839d06d5 0x24b4002857b05ae 0x5a445e822b03f6 0x157c1938aff0d1e) (w 0x3b40d781c312ba 0x1e6a076c3b5132e 0xad407687b30386 0x9ac12f8269039e))) (q (q (w 0x2efc0c0802b0032 0x2c445b540ed811e 0x9da0c0c2b5168e 0x644cb808f01da) (w 0x15041ab82a0811f 0x3b6534801d0a86 0x62a0abc157107d 0x17c426f8aff072a)) (q (w 0x740358191109a 0xddc437868f1156 0x29a434688ed0c5a 0x157c34a898b09fa) (w 0x47c164869b02ce 0xed40ab8355019e 0xbec0c1401d811e 0x7600e8b8c82af))))) (q (q (q (q (w 0x168c056888315c1 0xac00c82530f96 0x765c6817b003a 0x59e29a84ab174d) (w 0x1e7c14781bf0455 0x59c5a7824f0f6e 0x1f3401580190a76 0x23c1da801d0226)) (q (w 0x168c05681e882cf 0x7408981671072 0x23c0158019076a 0x59e0f381dc803b) (w 0x2bcc11e822b02ca 0x614036417b851e 0x1a54316818390de 0xab40bd83a50abe))) (q (q (w 0x62e047801d0056 0x292c37188bd0231 0x1ecc2af868f1156 0x161c20a818b0ffe) (w 0x1a544c58a6904de 0x5ec17f84fb0abe 0xac1568019159e 0x167a08cc3b5003a)) (q (w 0x62e29d85351686 0x4b61da81190259 0xcac14b80ef0185 0xe3c115822f0482) (w 0x7ec2a7816905ae 0x14ec1da8ba30786 0x6142ba885b0c32 0x13f44b8886f05e2)))) (q (q (q (w 0x22f400c83790a76 0x157c34786950c5a 0x10c6158b6681df 0x9a4550879b035f) (w 0x10c58241bf8a76 0xe5c0df87ee8387 0x3bc2af869511fe 0xac0c58bc9025a)) (q (w 0x23c08c837916ca 0x464049801d0032 0xab400485348127 0x6042f740ef959e) (w 0x2415a835a8233 0x6401580ef0232 0xab40bd8b3681df 0x23c07788830056))) (q (q (w 0x9dc049801d0032 0x24c00c80ef1106 0x1a2a077c08f003a 0xad45a38b110016) (w 0x3bc41980091106 0x7401580190126 0x1a0c33681828127 0x426f82190a86)) (q (w 0x20bc41a8811104e 0x200c20a8839055a 0xab40bd87b709f6 0x44c00c8acf0262) (w 0xed4015801d011e 0xe45b340018126 0x2c7429182b1011a 0x43c5f08b72803b)))))))) (q (q (q (q (q (q (w 0x2d9a047c3c10073 0x314049c3471116 0x6425580010056 0x43c5f08646818b) (w 0x6442f240ef8122 0x55c0358201092a 0x2b84005800f001a 0x3bc047806b8ab6)) (q (w 0x9bc2638587082a 0x3be00c802b003a 0x3bc158806b0121 0x1a54346862d11da) (w 0x161c20a855f023e 0xac00e826f098e 0x31429484fb0032 0x43c20f401d8002))) (q (q (w 0x2b4c4fa83390686 0x1aba035c235055a 0x24a047cad3011e 0xac404740938a52) (w 0x1ac049801d0d5e 0x76000802b0032 0x2e9c1e082b10071 0x4015801d0126)) (q (w 0x210c0cd8b72803b 0x7415b83c113e2 0x277a01cc0010056 0x94c01c830b0966) (w 0x2ba201cc0d50782 0xe425089df0336 0x5dc4ef403984a6 0x1f1c3e583970f7a)))) (q (q (q (w 0x1a5447f82530f8a 0x2d2c1ae83b50abe 0xde4000802b056e 0xe4187801d0032) (w 0xe606a83c102e2 0x9a40c9815915d1 0x1cfc08f85e31146 0x70c55d406b8252)) (q (w 0x61403581890f16 0x55c47384950f7a 0x94c3e287c715c2 0x1a54316837909f6) (w 0x742af868d11da 0xd7401c85230056 0x23201cc0010032 0x1ae58e8523056a))) (q (q (w 0x23626d86b11251 0x127c06883970cf9 0x23fc046855b0eda 0xc3c048855f0d2a) (w 0xf040c08b47056a 0xde41ae83b50b3e 0x23600c802b00d6 0x23e24a81850479)) (q (w 0x414086885509b1 0x1ab45eb4093883e 0xd0c2668b7317ea 0x1ac04883c10126) (w 0x13ec04780190056 0x1a54316801d011a 0x24e00080390abe 0x2c82047c4fb011d))))) (q (q (q (q (w 0x23404985910bb2 0xe6000801d0072 0x23c2cf408d937a 0x1a5431686af056a) (w 0x234035880b0abe 0xe400080190056 0x23b445783de8073 0x17fc178855f0d1a)) (q (w 0x259426d89290192 0x741a3859f16be 0x401c85290032 0x254558823a811b) (w 0x14a403d84db0786 0x2344d9408f868e 0x400e8039011e 0x6bc3b8408d8056))) (q (q (w 0xe5c3d3826b1112 0x23fc1bc8b5f04be 0x23c2af83a50d2a 0x2cdc1ae85290b3e) (w 0xac047835d10d2 0x2345fd89b30032 0x7401c808f076a 0x279a01cc02b0002)) (q (w 0x324250408d814e 0xd1c43b89650dfe 0x49c05d8b588127 0x2ee4002865b10aa) (w 0x4d42918b4b0686 0x1f3458e8ba70276 0xe4089802b00d6 0x400e8019076a)))) (q (q (q (w 0xa1c07d827280d7 0x26643db823b0c3a 0x1f841da8803011e 0xd1c26d81cd0536) (w 0x129c17883050fe6 0x24c26d88390192 0x165c035834712ca 0x209c0898b1d0a46)) (q (w 0xed4000801d0072 0x61dd802b0032 0x19142bf898b1825 0x1dd426f80cd07be) (w 0x1f543ee87df0f76 0xe61288bb4803b 0x1dcc2bf82670f15 0x16042fe8b4a80d7))) (q (q (w 0xe4035408f8afa 0x28b427d8997003a 0xad446483c10616 0x218429188910776) (w 0x642d0859b00de 0xed4000815105e2 0x57425784a2803b 0x265c015800b00e2)) (q (w 0x148c27d85a11192 0x4037801910c2 0x23a00ec01d076a 0x148c2d0859b132e) (w 0x4037801910c2 0x1592000c01d076a 0x14842c440198962 0xae2d28000803b)))))) (q (q (q (q (w 0xac000844f0c45 0x34c2978a608073 0x1ae000844f06ea 0x1aa047c52f0b2d) (w 0x84c2cd40398072 0x1ae000844f06ea 0xc9c01c80ad03c1 0x2d2c4478b7e8127)) (q (w 0x4227859b0276 0x107c44789aa812b 0x24c00585811552 0x401c844f064e) (w 0x214c11d4093812a 0x113c2cd8375070a 0xe40f080ad8002 0x2a9c07240c5812a))) (q (q (w 0x113c04980c514c2 0xac04a80390002 0x2c006868a8127 0xab42cd40c5801e) (w 0x2e9c015809481a3 0x298201cc0930072 0xc9c000844f015a 0x25601c802b0a76)) (q (w 0x25441c889b0071 0x2d1201cc0930056 0xa545a540938a56 0x114c04ac00106ea) (w 0x113c2ec806b0b36 0x1bcc01c802b0002 0xe4000844f0056 0x14ac04a8ba680d7)))) (q (q (w 0x113c01c85970b36 0xae035802b0002 0xe4015852906e9 0x2b7413c402b8002) (w 0x113c1da806f02a2 0x20ea000c0010056 0x7cc031402b96aa 0xe6116828d0182)) (w 0x20a44098937103d 0x101c1fb806f100a 0x35c8b90bd6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089179),(1,38457178083415398552338548598671439295824240099332),(2,13691756725),(3,1540284404982276118),(4,140203907596478),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,140754200354985),(13,3579010648063273607177),(14,1153061708514123951),(17,140204444491992),(18,140204444491989),(19,130305819582628),(20,23892852804),(21,139654084771952),(26,106663500726409),(27,1144051209248342203),(28,8744716069821761413301),(29,109414427410578),(31,12101424440460393652249),(32,145138219417609),(34,107603253436816251594113076),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(41,4685981958111276548134),(42,69521056871586679282237592),(43,118209782268057),(44,1540300897656692758),(45,8560194581487600410695),(49,13691617436),(53,871586563633967729615490236496),(54,140200283398310),(55,136904634491092),(56,113261375971486),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,8855207363836739092616),(64,113262516822174),(69,9150409311109021220904),(70,7416352313939464470549),(71,1153061707843354799),(72,1035941175671111782),(73,1148547112495407279),(75,1540282755445907475),(76,1144050660432199899),(77,1121522766086627540),(78,116558635663509),(82,107603031922750680258486330),(85,4828646273487268707177574572442548048733716484),(97,954848893111279762),(98,1053955574180593770),(100,102266125508775),(103,116560447348820),(104,1153061707239088311),(107,873798943896707223),(111,1035946124077498515),(113,963857191877664914),(115,128655075737706),(118,61151384105179070044934180040396210182),(121,127558852763810),(126,12214804497),(127,932356736383549611),(128,17181794491),(142,986404878909087896),(144,123157450334366),(145,140200014897321),(149,533621239656033187857368314968307694436358),(151,17114800364),(153,616558824954601489610138919048),(161,1040445327000658083),(168,136903896236219),(169,123156108132508),(170,67707815797175520949682326),(171,1540287703919812687),(175,1878024136908111907),(179,1053937981793280162),(181,275402446795499805918752226239762535644730729150070788),(182,107601777481063140648722490),(183,126941897041498023112982608),(191,94569275629730),(195,812122821726079749789688602649),(198,32702359267591966461027046038783956510260336836612),(201,10846928735012546469922),(202,1153061708111864023),(203,127008559980710),(206,72846340826355751168843929),(207,17114734827),(209,12752183319),(210,1117002666804420677),(212,1121525515335098537),(213,819750800968704162),(214,1035923583082487970),(216,1058468521871622306),(218,508967238280585257),(221,9187528014428355731650),(222,128654940913719),(224,18777576760563004021777789822957649924),(226,22952984583),(229,113261980008606),(233,136904768757976),(234,1058459173606678686),(239,193529079644177),(242,12080996517),(247,13171484234766650777648),(252,128657222787158),(255,4103490942438335451143823484400086621796483076),(257,136904768757961),(264,140754535530677),(267,76775645036630012224061561),(274,7822234731155253559442),(276,578493317627761946534930953163900851453958),(283,38365834231082217119950820412320787017032888532996),(284,968374536541331609),(289,855784546259771542),(300,116560715833428),(306,1044962120163410066),(314,129755191402667),(325,103915929796773),(336,2292105426830165765949484571869188),(351,1585320401457250335),(352,17181843691),(354,1860056470931497033),(358,139654621200510),(360,39881586526911834102938031823738617940),(364,569483248557709473859642834972),(366,1477242805352472646),(373,116561655931074),(374,127558852468905),(377,4683329373911403442166338866921573934539259908),(382,12027664488512367419458),(383,15033917536),(389,963883583378350274),(391,1035945575865442498),(395,1477307135977652241),(399,75264192465593805678387366),(404,106663836426386),(409,594281344819634416248291901576),(418,13245334258707493216329),(424,1148554810352296158),(427,186922681638989),(428,23891517517),(434,139648178307113),(439,136902687924377),(440,12396711969873451384904),(441,1148518522038853782),(443,1612476689999913039),(445,1153058408100339881),(446,8560293671679284551816),(457,7971858513342609071218873367396356),(461,12396644407632502292552),(466,126455917781094),(469,140204444295337),(470,103366643802266),(471,1080987069898670280),(472,1080987069898653896),(489,4169446102449645084745),(496,17181401269),(499,9445854494003337691304),(503,66526628192333),(504,70126220946838673564442820),(506,1531327239546437717),(526,1544788004810915872),(531,1531273906789916740),(548,1720444884026581023),(549,927844339857825950),(561,1144037465621479638),(563,12544601214024898281557),(569,279807093454717276362448961568),(572,9445881502952087322776),(576,7221379650771100442851810400665606),(577,16711950489),(578,72846340844380046826700936),(579,16712081640),(583,1603340846676647972),(587,24025817095),(590,927841590474768542),(598,16712081639),(602,195720653479981),(607,109963243618376),(609,132506923401403),(617,1062978718233215141),(628,954852741670437013),(630,109963243364424),(631,8892402629444485013660),(634,108208306737015008109715529),(635,16175177884),(639,140204444393625),(640,195720318197837),(647,1612358492499927119),(648,1720444883556876335),(650,72544109506560082629173384),(653,1153061707843035311),(665,112161730027669),(667,140204444541097),(676,102816619552937),(677,102265856917562),(680,72544109393965143806951560),(683,17114800360),(684,113261979877526),(685,1008919577906888800),(693,911184322067966076071631921210),(700,1801509127295025210),(703,140754200109225),(705,1062959475772563528),(730,3468402264857574424644),(732,128654135607349),(733,13577312604388260913200),(734,14794631044877875544068),(736,66526628192329),(737,3547457),(738,486439342995439636),(740,59379332751380),(741,3579091739247999639577),(744,3252489),(745,102816485245076),(746,140754200109209),(747,14610163604140780027908),(748,17181794485),(751,14351918195407746891782),(752,1071986469458370723),(753,14610172612439680614406),(755,3514711),(756,544982288719847449),(757,136903493492905),(758,136903627710633),(761,75264487744112171928584345),(762,1541591888941272553707278082113540),(764,16712081577),(767,1071983718196240547),(769,6912925703),(771,3416373),(772,8121057316),(773,3285329),(774,1044962119962255526),(776,981891382267494490),(778,186923151433801),(779,3252551),(783,3449161),(787,873800593164091450),(789,14315105791298295660616),(790,3481959),(792,7158147440902082330770),(794,136904970084539),(795,194069977014345),(796,3449173),(798,140754200223957),(799,70125667485961969869537416),(801,3449175),(806,237712598388855283939478208516),(808,117269973957713831009583108),(812,3514721),(813,1071986469458632885),(816,66526158331940),(817,3449189),(822,3449191),(823,495452590168531014),(827,4706088545755149215797724698714265),(829,118780540864369113610452996),(830,927851486079336520),(834,77077581330128137985908905),(835,1585355586030764112),(840,2891897),(848,8191340768108593004700),(849,873798394140835894),(850,954869784503271508),(852,66527366266918),(855,963883581633183830),(857,34155954870293305093693513),(858,136904701452441),(859,136904701550793),(861,1540284404982276166),(863,12618036870511374032969),(866,1855536379099480096),(868,103915124465826),(870,140203907334319),(871,1736709),(872,99517077930132),(874,1062978720179380399),(876,117110136438931),(877,139650191786110),(878,1085497268340744399),(884,1153058409308496073),(886,1153061708111470767),(888,17114693857),(889,1153061708111790287),(905,1080987070838218952),(907,1153061708111732943),(911,131403384914083),(913,1071985916682657955),(914,1144037465285902431),(916,14631256191),(918,1148549310444986551),(922,104465886994601),(924,113261375897751),(926,229254349103172),(930,972882533544042632),(934,4058770141606545367113),(938,981897980142665818),(940,102266662019124),(942,15839223989),(944,11476992165),(946,8560329681232299581576),(948,130298302603337),(957,1657454962584436816),(1058,117110136406169),(1059,1044962120431902883),(1060,3481957),(1061,15033172059),(1062,14462598659850004201478),(1063,128654941085748),(1066,15906726044),(1068,94569275646117),(1070,140204444598462),(1072,140204444598494),(1073,104465886863513),(1074,12987079838376689066064),(1075,1144027566728003643),(1080,14499483139698522718212),(1081,2924665),(1084,139650460450868),(1085,140204444467390),(1086,1071985916615409820),(1089,140203907596495),(1092,12080971897),(1093,1071985917487964323),(1094,1531274456545533971),(1097,140754200305817),(1098,140204444491929),(1099,195718774595620),(1102,77076621919280773914279994),(1103,3514697),(1105,3252519),(1106,8120729636),(1107,3088753),(1108,3383679),(1109,3416405),(1110,34155954870292205582065737),(1111,12282282007),(1112,22885007428),(1113,8744815143515535458450),(1114,16711950552),(1115,104466155479194),(1116,136903694819497),(1117,231464245330046),(1118,3416421),(1119,128654940790836),(1121,119858848063540),(1122,29319845709414273399390228),(1124,1153061707843354831),(1125,1153061707843297487),(1126,1148521271623344282),(1127,1071984270166646953),(1128,1612358493171146790),(1130,1612358493171146822),(1132,2916357),(1136,194069977014292),(1138,12987016787982039982112),(1139,1612349146651091017),(1141,12581188418360430002249),(1142,3383639),(1143,139653681676340),(1144,136904768675993),(1147,414377899526103081),(1148,66526628192324),(1149,12986944727639021772832),(1150,127005875265686),(1151,3481929),(1152,66526628192276),(1156,131956026589296),(1157,9372067505057135509588),(1159,8560329682332281020552),(1161,14228742341),(1162,196269000269892),(1163,59379802611785),(1164,1540287703718486089),(1166,195720318197833),(1173,1531277205727518788),(1174,1603343596932210761),(1175,119858982232154),(1177,2097261),(1178,6641602579141110317219),(1179,12986944727088997507152),(1182,106389641527147773230243913),(1183,1540278906014588953),(1185,1540282755446136857),(1186,102264782405687),(1189,8707921659766498492578),(1190,17114800344),(1191,3579091739247865405465),(1192,4169459615997507575881),(1193,12147007509),(1194,1720444884026638391),(1195,3800452668132514504777),(1197,3210093796932524212246),(1198,927837192025522216),(1199,12987016787982040137801),(1200,436900846606131229),(1201,136904768676041),(1203,4169401061505434820681),(1205,140754200223897),(1206,130857655681180),(1209,7969952806079697199240),(1210,2892119),(1211,188026622558295),(1212,1540314091997552710),(1213,77380661222659848177696918),(1214,1603343596931948585),(1215,1657386792527724585),(1218,12987016787981905764377),(1219,959366237238042777),(1220,119861130461347),(1221,3481969),(1222,14430150777),(1228,12101573072443377524806),(1229,1531274456545697812),(1230,1153061708111864030),(1231,17181843643),(1232,12550840468),(1233,195720653414436),(1235,1144030867007455301),(1236,8043757814362546061384),(1238,16644489396),(1240,1153061706769293471),(1241,117659824758870),(1243,140204444623017),(1244,119860996030548),(1245,1153061708514156719),(1249,128657491050555),(1250,102265856147511),(1252,1144036913717919918),(1253,112712626946228),(1254,131957302050973),(1255,1040435979809480854),(1256,127006345191593),(1257,8043744285420178628660),(1259,119860995547220),(1260,544992185599729702),(1261,128657491918932),(1262,1153058408234557609),(1263,12215189625),(1265,9187383865151929393302),(1267,7416352313939464470676),(1268,186923486978125),(1270,1914073826997092360),(1271,77380661371278630511632457),(1272,1148547113099509926),(1273,8744810636617775857818),(1275,128657088569428),(1276,8301940156211544694937),(1277,72846340934452039373889689),(1278,1062978720179642575),(1279,1080995317913796767),(1281,140754200305879),(1283,139652607492155),(1284,17047437371),(1286,1153058409308422345),(1288,140754200207513),(1289,13577312604388260913193),(1290,8560329699376322068646),(1291,34155954870293305429254217),(1292,194069977014340),(1293,8855491107651666583633),(1294,118210252169369),(1295,16175079611),(1296,1153058409375523029),(1297,1603340845535633449),(1299,139652338770006),(1302,1153058409308299417),(1304,13691756731),(1305,1477227411921223688),(1306,8855473082259450224692),(1309,65893504672012992762839186),(1310,1153061707843092655),(1311,927840490963058740),(1313,12101964876264102830088),(1316,1531274456545533981),(1318,17181843637),(1319,9187446923243293974664),(1320,8265114209413078630536),(1321,495210171447647959731914588167),(1323,14294892561),(1324,103366241099939),(1325,1053959968133062742),(1329,22951944199),(1330,1148544913472151727),(1332,202317723713553),(1334,180333329285137),(1335,3579078225700204445769),(1336,102265856147509),(1337,9187518980837935972488),(1338,15033426016),(1339,1148521271623344298),(1340,7896048737294461632661),(1342,3023205),(1344,14631256171),(1347,12544222869319833788441),(1348,139653681234011),(1349,116560380592280),(1350,463918595072901142),(1351,117110606307481),(1352,92369177714712),(1353,123160268906652),(1354,1724175665335251888982071854546948),(1356,1153061708111863998),(1357,1535780805556273184),(1358,8265114208313566986376),(1360,128653061988458),(1361,9187528011130492027040),(1362,689133216292995105),(1363,140203907621071),(1365,102266661453849),(1366,140203706294494),(1367,14093884491595019575358),(1370,102266661969978),(1371,66526292525078),(1372,136904701575337),(1379,13577312605487772540969),(1380,136904768659657),(1382,1035932928931324066),(1383,1148548761762881719),(1384,131954214576300),(1386,9445854494003337429145),(1388,927837191354384408),(1390,1148554809949610209),(1391,1071985917487956135),(1392,927841590474686518),(1394,127005875314838),(1395,132503701987481),(1397,1148549312122437783),(1398,1062978718233223331),(1399,954870333856481429),(1400,1035928530884771990),(1401,104466155479210),(1402,17114603708),(1405,954862637811957911),(1407,66528037658660),(1408,92370051023005),(1411,1076489519061254295),(1412,131406606360739),(1413,1144027566728003710),(1416,1148531167764930743),(1418,1148540514955804839),(1419,17114734773),(1421,16175079605),(1423,102815747006615),(1425,837768498012176421),(1428,15839363259),(1429,65289816489409283917758600),(1435,131953475919984),(1438,139650057355305),(1439,139650057699454),(1444,1148531167496462499),(1447,16644489269),(1449,139649252049017),(1450,131957099847792),(1451,139650191573113),(1453,16644489368),(1455,113812272791734),(1456,17047568570),(1462,139654621249656),(1464,628946084140262229470769823865),(1468,628941247625101817639655424092),(1469,1144016572014461054),(1470,102265856147481),(1476,1053965468308422689),(1477,1080992568865448047),(1478,128655075254378),(1482,103366241132713),(1483,103371644043204984734203962),(1484,4169446102449846394953),(1487,8633923006041897058458),(1491,1117005968963780728),(1492,1144046262788341919),(1494,131953878622320),(1496,927846539149631651),(1497,970579147049783329211019296774),(1499,66526158290973),(1504,98966248038424),(1506,103371643980144688172294198),(1509,103371644043195086847918174),(1510,139650057355385),(1511,8265105217605241397306),(1512,11275534457),(1513,9372063005311704694879),(1514,106663500800151),(1516,128654941036650),(1517,139650191917182),(1519,128654941085817),(1520,1058450378587398298),(1521,103371644043204984465768502),(1524,128654135779449),(1525,8707921669113823920309),(1526,102265856712744),(1530,15839363253),(1531,1612349146651041871),(1532,9150512907099087233144),(1533,116560313131092),(1534,193520556802065),(1535,1058448727910678691),(1537,129205234213017),(1538,129205167104153),(1539,102266662223930),(1540,71335294340408090969014453),(1542,15772123292),(1546,102266796441658),(1547,1585320401457348639),(1560,139650057568382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f204acab900dd 0xf2440240ad8b5e 0xbac5f540d38c76 0x26c4fe83af0782) (w 0x1a1c527409b88d6 0x204c45587cf0ca6 0x108453783c9049e 0x20ec1cc809b103e)) (q (w 0x1e8440289a70fea 0x6c23b409b8092 0x22ac47f86530632 0x1c9450b401b8c76) (w 0x3e206ac46b1026 0x3960608405130e 0x1aec23782d700b5 0x22ac47686590792))) (q (q (w 0x16e347868d0d2e 0x3be0bc8199038d 0x16e210843300b5 0x404c40f98abe) (w 0x119400084688133 0x4161e6880481f7 0xf32086c13f01f5 0x22ac247811392a6)) (q (w 0x20ea08cc2df117a 0x159c2d0811f8ade 0x4a625882ec824f 0x4b600282e907ad) (w 0x8aa098ca8f017e 0x206a09fc3bd0652 0x212c40a415d8ade 0x5de16382fc82e3)))) (q (q (q (w 0x5ee30d88ed0d7d 0xc444d385af0051 0x24ac40f40298cc6 0x201431c849100de) (w 0x173c12580408303 0x1dac37783c90cf6 0x1e8453987cf0c72 0xf40b4817302ea)) (q (w 0x60418c8831112e 0x198c402861f0732 0xf40148828807b 0xa618889a71076) (w 0xf64028663112d 0xf40b985f90f41 0x139432840298052 0xa601488ba807b))) (q (q (w 0x1f8a0bacb9500c5 0x60e3948181940e 0x6262b6856f1031 0x172a0c5c5710f75) (w 0x29d441441918842 0x6fe2b887d6835f 0x28520e1c56f0ef9 0xf041e182650336)) (q (w 0x3cc0d38a148337 0x5ec0c340f38782 0x1d4c000876a830f 0x1c9420e86be839b) (w 0x73e40f88291026 0xe6416f8a1908ed 0x287409a812083c3 0x79403f4135949e))))) (q (q (q (q (w 0xbdc1a288d480ff 0x1740e8896c83cb 0x7a619d841680bb 0x7d657a81f50de1) (w 0x7ee3aa856f1615 0x255a0fec5730189 0x189a100c4210866 0x93c4ae420590ce)) (q (w 0x17e40e5849c840f 0x25341dd81fa8413 0x195431c8a8683f7 0x82401a85508417) (w 0x856006800f0016 0x2b6410a825512b9 0x72c57081fb07f6 0xfec12a8ad8842b))) (q (q (w 0x87e0fd81cb15c2 0xf2427384e50035 0xb7c119c9170443 0x1bc3aa8421043e) (w 0x19f41cc83b30d4a 0x3c104801707ee 0xfcc2ad800d0016 0x894318421f83f6)) (q (w 0xfec10a821f0962 0x2c00783b303f6 0xdc10241fb801a 0xf1c53786110002) (w 0x5c1cc81fb0d5e 0x34005800f0412 0x15bc1da8610806f 0x3c00580370d4a)))) (q (q (q (w 0x7f43aa4037801a 0xec038800113e2 0xee007800d0016 0xde01d80371615) (w 0x21842be84fb0ef5 0x1afc322898b0b42 0x3ec35780010eaa 0x2441cc81fb08d6)) (q (w 0x3c1048017006e 0x2c2a01dc00d0016 0xdc048803b03ca 0x2c0078209002e) (w 0xde0fd86af001a 0x1ba01dc2410d45 0x15bc30881fd876a 0x1244007800d0016))) (q (q (w 0x12bc13242059616 0x8541028090842b 0x3400780370cfa 0x8564a682058016) (w 0x1ce403885cb0075 0x2b640fd86af0866 0x10043528421081a 0x3c00580370cfa)) (q (w 0x8140008755001a 0x8c2ad4037842a 0x14f44734023806e 0x191445e862d0912) (w 0xb7c49f895b0c82 0x5c00c809105ee 0x34005800f0412 0x1ce42ac8ae1019a)))))) (q (q (q (q (q (w 0x2b8410381fb0d5e 0x1a942d487390ab2 0x34007800b07fa 0x101c33e840b15b2) (w 0x5e01b855b0046 0x2b64508840b1655 0x3c01a87390496 0xdc2ad800d0016)) (q (w 0x16bc0e58ae10446 0x2b2011c0370ab6 0x28fc2b680c51166 0x156c00b8b0b0046) (w 0x34005800f006e 0x5c1298ba6802f 0x8c0e586a28047 0x2e006800b001e))) (q (q (w 0x363be85770ee9 0x3e50a82d30945 0x2bca011c42112cd 0x45403c813b03ba) (w 0x2e406084f113e6 0x29645ca822d0072 0x28ec5794035851e 0x1b643b080c1006f)) (q (w 0xe6147822b045a 0x2bcc14082ab0229 0x300c0ee403b851e 0x79c0b187610a92) (w 0x2a3c0a880b50076 0xa3c11680bb0456 0x1c61cc8a6e8077 0xda048c8550eb9)))) (q (q (q (w 0x1cc00b4037851e 0x9fa062c07700ea 0x72e08a83ad0576 0x72c03c809103b9) (w 0x58c0f385a10076 0x54405a80370456 0xa3c11680bb151e 0xe201bc28f0b02)) (q (w 0xd63ae83b5006a 0x1f0a01cc2510385 0x1e1a01cc0390ade 0x1f3c402881f0322) (w 0xe639281710072 0xef401c8a27100d 0x14c0ae403982a2 0x1ac21088e08077))) (q (q (w 0xec4028829103e 0x15bc40b403b8e4a 0xe3c1d8803b1062 0x118c1c681850342) (w 0x112c1de82d314f2 0xa6c06280390556 0x133c0ec84d10ec2 0x17c4e6828104fe)) (q (w 0x8b405380c3013a 0x1d7401a81510456 0x16842d78037051e 0x8b201ac3e10b5a) (w 0x9443e140398172 0x2e7c0f5875c8077 0x782029c28f0502 0x244029406b8296))))) (q (q (q (q (w 0xdc4d0809d016e 0xd401c80350022 0xe2c2cd4035851e 0x1e5201bcb5f0b32) (w 0xad4005403984b6 0x2462bb87e880a7 0x2e600584550de5 0x30e230845f0015)) (q (w 0xacc15a86850015 0x204c0008806818b 0x2a0c8c5710aee 0x1ce039807700ea) (w 0x1d640c8aff1035 0x1de1e183c100e5 0x5fa0e1c5770fa5 0x6ac0cb41cb83e6))) (q (q (w 0x76414041978016 0x20a44c2883a8357 0x206c2b9883283bb 0x28f4230800a83c3) (w 0x2a0f3c8cb0b36 0x232c0f382b1055e 0x22f4455848083cf 0x52c54d83ce83d7)) (q (w 0x259c3c141fb8162 0x1eb20fdc2df03f6 0x12fc0fd87b50046 0x9f409d82ba8047) (w 0x6c1e441fb8502 0xb7c11089508037 0x1df2102c5030732 0xd4461420784ba)))) (q (q (q (w 0x1da43d3420982a2 0x1ee42d089dd0afa 0x15dc3e842098412 0x11e45514215806a) (w 0x1cb4294837f139a 0x2b42058aad0b36 0x115c0918016843f 0x5e25b821f08aa)) (q (w 0x158400b80350421 0x48e10a87e8802f 0x197c476894317c5 0x10c416882df0912) (w 0x3423c83671546 0x160426e89cd000a 0xd40918b610de2 0xff4037840b0ac2))) (q (q (w 0x158400b85d907b2 0x1292006c4b1096e 0xae45688213063e 0x68457d813d02fa) (w 0x1ad425d8ae513a2 0xd436d8017895a 0x1ad461881238d6a 0xf1c5bc4211878e)) (q (w 0x84e40f88290842 0x55403d830f0665 0x12ec59589e30026 0x84a0aac40d0086) (w 0x1bc25d820306de 0x2822108c3c70422 0x48c1e3821380de 0x48e1e380350fc6))))))) (q (q (q (q (q (q (w 0x48e09185eb1009 0x84210ac4010425 0x12ec09182030e4a 0x1ad461842038bda) (w 0xf1c091820300de 0x48c56488048247 0xb7443841238976 0x22f447f884d096a)) (q (w 0x190432285070a0a 0x1afc0a381490cde 0xed440f8725039e 0xe643b5872f0dde) (w 0x20c417b883b1052 0x52640981230fea 0x3540e7c421103d 0x20c40a4880500de))) (q (q (w 0x20ec41481230fea 0x194c4d3873c81ab 0xc441e38787130a 0x20dc26e809a8293) (w 0x21244c5892d12fe 0x12c43d089a701a6 0xc441cc814911e2 0x26e3dc83c70a76)) (q (w 0x1fd4069c4af12c5 0x1f415c409b8136 0x47436d414980f6 0x108440f83c70f72) (w 0xefc1de80728407 0x136c1b1834a8423 0x87e1de83bb09ae 0x88626b838509b1)))) (q (q (q (w 0x1502112c0290fe9 0x2a11ac50517ee 0x2a11dc5170a32 0xb544a5424588ae) (w 0x12c44784015802a 0x91622a82448497 0x8b205bc0b700e5 0x43dc424d8176)) (q (w 0x95e3d589d3087a 0x1c5c37689b10015 0x2a044e187dc84c7 0x16640a0859684cb) (w 0x624544881e84db 0x1b34122800884df 0x9de000826484e7 0x2a9c139801d00a5))) (q (q (w 0x9de13b8b6084f3 0x7f2124c2490f59 0x99213dc4870952 0x15dc40b42878582) (w 0x9ec2d68286851b 0x1eea13dc5ad133e 0x14c13942878aee 0xe1c2ff4273954e)) (q (w 0x50407d80370362 0xde54c8523133a 0x11dc2d089dd1435 0x22ac21b8653106e) (w 0x1ecc2108a87129e 0x2e2441187811032 0x1084104414184f6 0x73c40241b18f5a))))) (q (q (q (q (w 0x8261dd8170839f 0x2092148c3bb04c9 0xa4214ac82309be 0x79e2d0819503ce) (w 0xa46294852b0015 0x75610881d5043d 0x87e43d83e31299 0x1f643e88421122d)) (q (w 0x9743d642b78fae 0xadc2bb877d0577 0x16842be84dd1372 0x276a15bc3b30776) (w 0xf9a160c3b30776 0x79e13d81e70b42 0x6c40a08573040d 0x1c5c16082ff03ce))) (q (q (w 0x87c2d082b71692 0x280c1d983bb0422 0x99c3c441418b42 0x2a443b841b184ba) (w 0x16bc50141b18362 0x79c0a081ae83cf 0x108421b8022835f 0x73c10581dc8047)) (q (w 0x82e402881f0f0e 0x82c4eb8023040d 0xecc1dd81af097e 0x6be13d81e70282) (w 0x1ebc3d480230f71 0xecc1dd81af0f5a 0x8e13d81e70282 0x82401183fb1169)))) (q (q (q (w 0x6be12387ac8283 0x4520f3c573006a 0x29dc14182930142 0x27fc29a897b041a) (w 0xab406885990716 0x3460f382648143 0x1f2413280350379 0x168413d80a10ae6)) (q (w 0x1f0a0dec26504de 0x1684050881901a2 0x6f413d826504de 0x6f61f9880681a3) (w 0x25f20f3c2470f85 0x1fa410e84df03de 0x1e5401a87ad145a 0x7bc133877c83df))) (q (q (w 0x2a0f7c7950b42 0x232404782098562 0x79c3d6408f8b36 0x99413782ad006a) (w 0x82c2b980e68417 0x9941378035055a 0x1ecc00c85b881cf 0x16840688573006a)) (q (w 0x79a105c26504de 0x20643d681ef13a2 0x28f412282ff0416 0x3440f0808f01ce) (w 0x9bc13d80350b42 0xed40a8408f84ca 0x23c0008b6101a3 0x1c4c03d86a0811f)))))) (q (q (q (q (q (w 0x284c3fa40e7875e 0x2ae20f7c8290f42 0x2fc54e420b880a 0x37447e8210841b) (w 0x99623d8a92843f 0x47a090c5af0241 0x126409087450b3e 0x3dc05d826507d6)) (q (w 0x206c1df8b2b01ea 0x1242b385690776 0x1ad41d983fb0496 0x2bac583802a823f) (w 0x1ed421088f68057 0x1e741dd881b0282 0x1fc41d9880105be 0x49443e81e08243))) (q (q (w 0x594090813f045e 0xfa401584a702c2 0xefc35a811f01b6 0xae12582110776) (w 0x20ec5d680d102b9 0x3ec1c1888a81a3 0xdc13682af032e 0x148c54c8add133a)) (q (w 0x24240478a99055a 0x168400c80010056 0x2f40a9402b81a2 0x8fc07b80f50e8a) (w 0x15bc1da881a817b 0x36e14b822c81a3 0x20ec01581fd02b9 0x20ea08fc5d50b42)))) (q (q (q (w 0x34650885a101a2 0x48602483b30265 0x12406f81351655 0x49c40d40df81ba) (w 0x49601580d100de 0x102c40782011049 0x1bc40d812507f6 0x47c3f880d11002)) (q (w 0x782015c02b105a 0x29c55240d18002 0x16642958244823f 0x2e2092c5a90b36) (w 0x16a409282b1055e 0x1bb415a80b8824f 0x246406687768173 0x3365e58bc507ba))) (q (q (w 0x24a015c02b0f05 0x24e03e807901f6 0xfaa099c421182d 0x20209ac30307f2) (w 0x440714081856a 0x46008811481c7 0x1ca009c0130229 0xee403940a38146)) (q (w 0x27e04f8072822b 0x1ca088c11100e5 0x42c03940b5816a 0x1ce08380728217) (w 0x1352083c3b70229 0xed408e41158a46 0x5061dd819a827f 0x332079c3bb01e5))))) (q (q (q (q (w 0x17ac00b40cd87b2 0x28600080a0802f 0x35206fc21f01bd 0x125c0c640d584f6) (w 0x6360d3810682bb 0x2e437682450b35 0xecc3ea41978b4a 0x1ca43f1419b887a)) (q (w 0x17c1a180e683c3 0x102073cbf517d6 0x39c3d281730bd2 0x122426e83c105d6) (w 0x1a5447f8319112e 0xb7c1e3853b0abe 0x11ac43885cf014a 0x1b1c32683990fae))) (q (q (w 0x502100c7d10e86 0x1bc59182658962 0x1f4416f848d078e 0xa0e48e87d084db) (w 0x16bc3268bb70fc1 0xf0417580e708d6 0xa0c26e84e509ce 0x14ec36387430bb2)) (q (w 0x2943e882df078e 0x139c10040a58fae 0xb7c5db848909ca 0x9b43f042018fa2) (w 0x2963eb80a50402 0x86c39e86810b75 0x1ca2100c2df09ce 0x9ac3ba426d876a)))) (q (q (q (w 0x97c5fa87a48507 0xa5e2b880ad0fc2 0xdc2158c35907dd 0x192c2a385430c16) (w 0x193421784e70436 0x45c42a8c088437 0x1f8c394856f0436 0x176458d85a50fbe)) (q (w 0x1f44363874308d6 0x262c16b82df156a 0x1f8a10dc55f0d2a 0x78c326856f0de2) (w 0x2edc246848909ba 0x157c34788bd0436 0x86e363874308d6 0x86e10d887306b1))) (q (q (w 0x1eec2ec82470f49 0x93414142b7832e 0x215412f87a5000a 0x1764603428389e2) (w 0xa0c3f085af0906 0x88c4e582968507 0xdac1d087d0852f 0x86c47c82d705be)) (q (w 0x1e945fa83430fa6 0x1f841368585052e 0x86e3948283015a 0x86c3f185a5056d) (w 0xb7c48a421b84ee 0x166a0b6c7d102da 0x146c12288c9113a 0x1f8c0fe872884db)))))))) (q (q (q (q (q (q (q (w 0x1f5403887d28507 0xdbc4b58a110fa2 0x1f5c3ef82830b42 0x1c610d87d903fa) (w 0x17ca14bc4050ad1 0x22b2038c27b00e2 0x1c43ea42b78842 0x1f6c44a87d9056e)) (q (w 0x1f4403787d70fa6 0x1f62038c27b0fbe 0x22ac32980ad130a 0xb7c48b83c909ba) (w 0x1f62056c7750fa6 0x2b421082c18436 0x1f4413d87df00e2 0x1c603787d70fa6))) (q (q (w 0x16842bf8ad50a95 0x1bc0f0807104f6 0x2b61da87d680e3 0x10042b385a10505) (w 0x61c3ba41e180e2 0x158c51084050faa 0x7843e884c10b42 0x1f5c03887db0fbe)) (q (w 0x9ec3c682830002 0x176455541878582 0x1f5421983d30fba 0x28442b3877507da) (w 0x943ec80010fae 0x26dc3ef85eb0fa2 0x1c414181870b42 0x25d435f40258fb6)))) (q (q (q (w 0x2e605c812480e3 0x2aaa06fc3fb01bd 0xf1c3ba8c15023a 0x49601286b5023b) (w 0x51c0c3c5df0079 0x5bc23a816b0a16 0xe6421e82c507b6 0x142c0c3416b91da)) (q (w 0xe6415081ff0a8e 0x78622182be830f 0x1a040b583bb0fa9 0x199c45e86630cb2) (w 0x4943e880a50cbe 0x9ec00087df0fc6 0x1084215842d0fae 0x1b1c3a187090582))) (q (q (w 0x52c16286c4814b 0x82c1d987750faa 0x1f642208399004a 0x87c16287d4824b) (w 0x1dd445489550f76 0x942b582670cfe 0x1e3428484410622 0x1e92092c7d9024a)) (q (w 0x11d40a2897304b6 0x10143c680490336 0x2943e980250416 0x11d20b5c3110fb2) (w 0x5ac3ba814b0336 0x1f641cc86890cb2 0x1f720b5c0a50fa6 0x1eec28a856d0352))))) (q (q (q (q (w 0x11c5be84b104a2 0xc4429d80250eea 0x51c14282c28337 0x170c0c38585054e) (w 0x1b1c3a187090cba 0x25fc26e821d024a 0x82c0b583990f1a 0x9405287d30336)) (q (w 0x1c240c3419b8fb2 0x66c0f086c70e86 0x1f4c1cc812502d6 0x92092c7d9014a) (w 0x1f4c09287d10d6e 0x10045064125814a 0x25fc00c878c82d7 0x52c23a86571316))) (q (q (w 0x10143ba8399004a 0x10cc0b587d1129a 0x15f426e83b30faa 0x9400087d70b42) (w 0x5ae3ec80a50fa6 0x2943e984250159 0x941058944830f 0x49421180ac8337)) (q (w 0x1f4c0b587e3030e 0x1f7a052c7d9014a 0x29610d80a504f6 0x8f4120813d01c5) (w 0xecc083818d015b 0x69c05640e3804a 0x101405f83d6824b 0x16bc0a940e381c6)))) (q (q (q (w 0x3d4072897301b2 0x101450880bf0092 0x49209ec6b70416 0x7c455c817f0766) (w 0x243a0a9c22f045a 0x1b2425889d115a2 0x7c40a983ed024a 0x11c256822d045e)) (q (w 0xf5401286b7027a 0x9543dd40e381c6 0x1e3209ec77501c6 0x38c3dd813d0336) (w 0x82c35a8120827b 0x38e01280e3027a 0x941058a710f49 0x38c555412181c6))) (q (q (w 0x2192071c1210eea 0xe642d087e30c6e 0x15a43e8840b0fb2 0x23c42b286b50faa) (w 0x38c3e980a5004a 0x4864a2827b0fbe 0x9409084b11389 0x1dd410f87d48243)) (q (w 0x23fc329803f10ca 0xe641e4863b1156 0x1f4c052802505be 0x1f7c09087bb01c6) (w 0x65401b403f84f6 0xdc0b687dc806f 0x1f4c05280250b42 0x4f613d87df01c6)))))) (q (q (q (q (q (w 0x9409e85a904d9 0x1e3209ec1210f76 0x4f43f187d9007e 0x4843dd81290fa2) (w 0x119a01fc21b004a 0x34c092863905da 0x253c23887a50caa 0x1f4c05280e90296)) (q (w 0x12bc09087bb01c6 0x16843928025007e 0x12bc2b4856507ee 0x9401f86b50eea) (w 0x1ba2052c7d9082a 0x4743eb41218b5e 0x38c3e98121014a 0x96012803f0d6a))) (q (q (w 0x4aa01fc60d0479 0x296282853d0726 0x4e5ea81390025 0x4e00981390021) (w 0x165a071c8470421 0x4762d589bb048a 0x273a090c2090b35 0x50c5d8800b163e)) (q (w 0x1b540838aed03b2 0x4f62b880248257 0x23a0a9c9ef10b9 0x9443be4127824e) (w 0x9420580010aee 0x14f4244416b824e 0xb7c17b88e70626 0x18b40b587bf0f7a)))) (q (q (q (w 0x190432288bd11fe 0x2420b5c3fd080e 0x334218866b09ea 0x102c203890902d6) (w 0x49c01280010b52 0x1fe427d81c08123 0x15dc2cb87530fd2 0x10c404888bd11b2)) (q (w 0x16a4235816b019a 0xff409380251212 0xa34000840b080e 0x9ec09380250002) (w 0x24405c808e8123 0x941f981910b52 0x2b740474091824e 0x2c0457740918122))) (q (q (w 0x27e3688a8b013e 0x2462d480910acd 0x16642cb82af0489 0x3362838bb28173) (w 0x482093c2390421 0x3ac2384121848a 0x243a075c433000e 0x7743fa416b8966)) (q (w 0x2c241c184da82db 0x2bc40ec8bb1026a 0x83209ac0dd143a 0x1232072c40501ca) (w 0x44e45e88ab0226 0x27420c3c0350279 0xaa400540c5818a 0x14e20c8c27d0556))))) (q (q (q (q (w 0x18d410d41958e3e 0x66e04780911412 0x27a0f0ca090049 0x176459e409f824a) (w 0x49604787a10b5e 0x7fe41488e51075 0x29441888f70135 0x194c56381ef09ca)) (q (w 0x1cbc31d88ab1316 0x269c3d0876b0dde 0x20a43fa8201078e 0xf2413d883b024a) (w 0x73a04dc3c7134e 0x494414809b0776 0xecc402409b878e 0x222c0a4409b8136))) (q (q (w 0x2c1c2ff830b0286 0x63405e823d01b2 0x101404d8107076e 0x1304092808f0092) (w 0x1ee2052c27b052e 0x96c26e84fb0cb6 0x18ec4c581ef158e 0x269c53783c9103e)) (q (w 0x204c41d8399100a 0x49441487f50136 0x29413d808f0f42 0x2f60738b7a8137) (w 0x1a0401481190f71 0xa6402897f0d06 0x13741e082eb0179 0x26c0e781510052)))) (q (q (q (w 0x20ec1cc808f0f42 0x20a43fa80a504f6 0x1e841b28bdb024a 0xd410980248053) (w 0x26c09883648137 0x9410a87a10052 0x1b6a04dc029006a 0x29604d80290d6a)) (q (w 0x1ad405286b7013d 0x26c06980290136 0x652014cb3f0052 0x41c0ec887d0442) (w 0x26e2c2828b0526 0x20f412f83e10f71 0x176413b40a58b66 0x29616680a50b66))) (q (q (w 0x151a05ec4390265 0x11ba069c55f114e 0x287208cc391086a 0x29b2092c057159a) (w 0x772098c69511fe 0x8a099c1cf04f6 0x4cc41440238446 0x12b4101816c8267)) (q (w 0x20a43c3813300de 0x1ba099c7f5100a 0xaa0a1c02904ca 0x207c0e7893d04f6) (w 0x3a41fd88130286 0xae3fa88290266 0x207a011c0230821 0x12c41cc89370282))))))) (q (q (q (q (q (q (w 0xa413d80d51076 0x204c3fa88051052 0x8c1fd82250caa 0x73c4d383c88047) (w 0x18e440288290286 0x48c011802b0caa 0xae1da80238052 0x1c9435f897503fd)) (q (w 0x9ec01580d5903e 0x1fd41e3890b07da 0x1e1c0a588310802 0xae4148023080a) (w 0x1b6a06ac0d51051 0x12b404781a90a2a 0x8c2008405008e 0x8e014802b0962))) (q (q (w 0x1fd44d383990465 0x201404a81cf0246 0x8c41480290366 0xecc015c27b1076) (w 0x141c2828228808f 0x19bc0a3814b0c8a 0x207c39280d50d7e 0x20a41cc872f0ed6)) (q (w 0xed440982f71076 0xa40d981230fea 0x11c418802b04f6 0x8e01480231572) (w 0xae01183b50335 0x8c04786350301 0x1592015c02b00de 0x12c401180478b5e)))) (q (q (q (w 0x15c4011c0290056 0xae2d785d88053 0x87c3a58a6f0e9d 0x1d4c133873301ca) (w 0x93204ac7570112 0x6ec07388550af6 0xf0409f83b50bb2 0xd4127873f012a)) (q (w 0x1d1c024825b0e76 0x3560d984a9095e 0x16bc01588930361 0x6cc134876701aa) (w 0x35613487668057 0x1d1c02480f30129 0x1cec399873f081a 0x99c12780470ad2))) (q (q (w 0x6cc134876704b6 0x23c3b3402b8056 0x1daa015c02b04d2 0x15bc3a940958ade) (w 0x1dac072c02b03fa 0x15c43a140e78122 0x108423b40e9806a 0x159a079c0850112)) (q (w 0x3cc3a581238802 0x1d8c53486890cb2 0x734073875704f6 0x3ce072876b0b42) (w 0x3943b585a10245 0x108449984728247 0x218421881230e96 0x21404480f309f6))))) (q (q (q (q (w 0x1d5c13d8763010e 0x1dac2d081cd01ce 0x5ec18b40f381ca 0xac16c83b30e9e) (w 0x134034804b009e 0x3cc3a3806500ce 0x48c07281cc8247 0x48c07387568247)) (q (w 0x48e01a872881cf 0x99c3a7896b0e65 0x2442d08757056e 0x1bc3a980e50ed6) (w 0x3cc3a380e70e96 0xac16c827b0ec6 0x134034804b009e 0xae06a806500ce))) (q (q (w 0x11d206aca570e95 0x39e21e80e58d22 0xb9419682f1156d 0x18c06380d70742) (w 0x102402189f901ea 0x4c2079c17d02f2 0x1d2c3a3855f05be 0x3d4079822e81eb)) (q (w 0xac39b81270e9e 0x1dac0cb875e81e7 0x21140bc81068263 0xb3c16983308267) (w 0x3be02180ef016a 0x1d4c26f856f0261 0x12cc3b1809901a6 0x3d420480ef0972)))) (q (q (q (w 0x21c044813301e6 0x21e01587370aba 0x233c17884b31485 0x140c3ad81a1094e) (w 0xac39b80830112 0x97c39d408389f6 0x9ac3994087810e 0x29a2043c0fd010e)) (q (w 0x187c4c580838106 0x26623a86550cae 0x1cfc4c588ff0105 0x352041c69504a6) (w 0x20c0e684210866 0x1a5c32c847517fa 0x21c3ab80850112 0x10f404c40838abe))) (q (q (w 0x9ac09387328133 0xac39b82530e7e 0x34c073874e81a7 0x21c3ab80850112) (w 0x22421980e481a7 0x7340438757010a 0x2c54441408781a6 0x287402b82b30102)) (q (w 0x9ac39980870e9e 0x34c3b580830ec6 0x732040c2530e7e 0x77a041c433087a) (w 0x18a043c7570866 0x15dc3a1407380e6 0x26ec28f812081a7 0x1daa06ac5ab023a)))))) (q (q (q (q (q (w 0x2043b384b10aae 0x1d3a072c02b0e6e 0x1ccc39f83fb0132 0x214044825d048e) (w 0x2ae43ab876301ca 0xac39b84b1008e 0x216040876704f6 0x1d9c04280e90e75)) (q (w 0x6a042c0e50102 0x13c01580890842 0x1d5a00dc2df009a 0x1bc3a9801b1406) (w 0x277431e87470e96 0x1d9c042802b0e6e 0x16bc3b340998102 0x1cda04cc0990102))) (q (q (w 0x2043b3802b0bda 0x39400d874681cb 0x1d9c3a5806f0ea6 0x2643ab80850102) (w 0x24404a401b8766 0x1d9c042806f0ea6 0x238449b40958102 0x22404a87570842)) (q (w 0x1d4c00d874b0e9e 0x2043b3808500de 0x190c4bb81548133 0x24dc15b86550e8e) (w 0x1ccc04a87570106 0x22411180990162 0x6c3a7802b0e6e 0x1a4025804f05b2)))) (q (q (q (w 0x1d8c0328067009a 0x1bc3a9874b04f6 0x20e0408767010a 0x20c39d803501a5) (w 0x1d9c042806f0ea6 0x1c4043406f8102 0x16843ab837b0e8e 0x1cdc2b7876b0122)) (q (w 0xb6404087670056 0x1a4025804f010a 0x1d3c0328067009a 0x1ba00dc06f0036) (w 0x6e00d8753076a 0x2072015c0610191 0x7ea025c81b04f6 0x13603c807b0322))) (q (q (w 0x42c081834100c5 0x1eba027c1d903a2 0x96c37e406584ae 0xc401986a880cf) (w 0x24438e40698e56 0x1be22284330046 0x1cbc01a85710e11 0x1c32038c7010b42)) (q (w 0xecc38885ed1332 0x227c38e825b0dfa 0x1c9c46886710b5e 0x1684397807104f6) (w 0x180c38a80310066 0x1c62af872a8063 0x30a018c03100d1 0x18f402a401d803a))))) (q (q (q (q (w 0x95437c405592d6 0x180c38a806912d6 0x225c38640818062 0x18f41fb81690e22) (w 0x204382856700aa 0x180c38a84910dfa 0x125c33588bd0062 0x1c4202ac0690e02)) (q (w 0x1c34040c63d1466 0xb4019805513ba 0x180c38a80690062 0x15624b8671113e) (w 0xc401680330101 0x1c34301871500d2 0xc4301871513ba 0x125c338889f00d2))) (q (q (w 0x19a018c05500ce 0x15bc39740559572 0xeec38c40678b42 0x1a64b5806780ce) (w 0xc439080670031 0x19c13386fc80cf 0x298a033c0690df2 0xb7c18a861b11da)) (q (w 0x1c54388802d0066 0x9ec393406980ce 0x1c740378a528103 0xcc00080910e32) (w 0xc440338715005e 0x15bc38c402f8102 0xbc3978069076a 0x1be42068054805f)))) (q (q (q (w 0x1c34018872104ba 0xd400b4055805e 0x1be413386fd018a 0x12bc02a87010d6a) (w 0xc4390802f0e1a 0x94435a86f880ab 0xc439080550e0a 0x38a017c02f0e1a)) (q (w 0x1caa02ac4b3060e 0x28ca033c02f04d2 0x1c2016c02d0066 0xb43864033805e) (w 0x23fc47681c500aa 0xc439086950d1a 0xcc03386fd0e22 0xbc135872a805b))) (q (q (w 0x1bf409987008063 0xc437c826904be 0xb6016802f0e56 0x8a017c5d90311) (w 0x6c4384031827a 0x15600d85d68067 0x16f2028c01b00a1 0xb42ef40678036)) (q (w 0x6c2f140698036 0x6c426406f805a 0x6c33d4071805a 0xb400d80aa8103) (w 0x21600d864c8107 0xa82043c01b0381 0xa044c02d0036 0x8da001c02d0036))))))))) (q (q (q (q (q (q (q (q (w 0xbca04ac02d0036 0x57204cc01b005a 0xb407640ab8036 0x31600d85f48163) (w 0x326016801b1529 0x34e016801b03d5 0x33201ec01b0079 0x21a00dc02d0036)) (q (w 0x78c062402d8dae 0x21e16f88970912 0x2072062c56f0045 0x20445e984330002) (w 0x1a431540cd904e 0x396159805281c7 0x41c1d981a7001d 0x39e0bc822e801f))) (q (q (w 0xae2074c1cb0461 0x14a407240ed9752 0x228c0c940ed81da 0x17640d7406f80de) (w 0x782077c81d011e 0x3ce04780910202 0x54c21880ed0b2d 0x1df42ea87e90d66)) (q (w 0x17643d6827b04ba 0x98c40386ed102a 0x1ca40118037102e 0x23c07980ef0f86) (w 0x246207ac04b103a 0x3b42cd40fd883a 0x3f2076c6ed0b2e 0xe41bd87e90732)))) (q (q (q (w 0x1df40a580ed0862 0x205c07a87f91422 0x8c1318037100e 0x17643d6827b0e52) (w 0x1f0c0258815011e 0x40440e80f301de 0x3b201cc81d011e 0x5a44d140ed86a2)) (q (w 0x2bc065822f0156 0xddc16d80a70152 0xf241e583dd13d2 0x190c31c86630dae) (w 0x254c4cd40a98cda 0x201c2f687e9112e 0x1eb433186390152 0x2a62ae804b04ba))) (q (q (w 0x12c2f6895f0fd1 0x205c05486550aba 0x15fc2d080288153 0x2a440388ad0fd2) (w 0xd4012855d0096 0x2a640b825d0f5a 0x22b439283ab0fd1 0x11ac2ae804b07b2)) (q (w 0x1f0a065c0a9102e 0x3b40438495031e 0x206427286630cda 0x2e644a88655015e) (w 0x1b5c0a58985118a 0x13ec1cc82df102e 0x12c0d985a110c2 0x2a421880350aba))))) (q (q (q (q (w 0x32c40385ed0fd2 0x94014825d0f5a 0x2a612e87ad006a 0x1ac3f480170075) (w 0x12c05480190b42 0x9743d680350aba 0x159c00681bc802f 0x20542d780470afe)) (q (w 0x3612e87ad002e 0x5e00684830ef9 0x25ac40b88ad100d 0x12c00b88150032) (w 0x1df41b787e90aba 0x1c944754019801a 0x81440b824b0792 0xb7c00c85a10046))) (q (q (w 0x1574025836f0fd2 0x2054006877d0366 0x1764047400d802e 0xd42d08030802f) (w 0x26a445c4019802e 0x205a018c55d0fd2 0x1f0c01881e50252 0x11e00687f904a2)) (q (w 0x82c01881e5102d 0x201c01180470efa 0x16bc1d985a1102a 0x9ec00687f91036) (w 0x1df400c82ba808f 0x343fc80471422 0x660cd8814801b 0x6600c81e50061)))) (q (q (q (w 0x206c00c85a10045 0x661d9880704f6 0x6440b81290075 0x6400b82ba8033) (w 0x5c27f877c802f 0x7941d988068033 0x205c01880190046 0xa5c25b881b0416)) (q (w 0x205200cc0170efa 0x1df450880190b5e 0x157401c4017802e 0x201c281802c8033) (w 0xc612e8086805b 0xc64468815b0082 0x187c33685d1112e 0x139c04c80550cc6))) (q (q (w 0x1684011850312a2 0xe64216842b0032 0x1fa416f819b102a 0x340d986d70976) (w 0x12c40b80170ff2 0x56c01840398aba 0x198c336889711a2 0x23c4273877d0132)) (q (w 0x794281880712a2 0xe6400c85a10046 0xe440b81b30dae 0x1fe4006842b085a) (w 0x362ae804b002e 0x97400cc1230f59 0x8c3f4836f0efa 0x205400687e90756)))))) (q (q (q (q (q (w 0x8c01687e8801b 0x2440e9840707e6 0x205c01c800d08d6 0x157402580170ff2) (w 0x6200bc129001b 0x8c00b802d83ce 0x1eb2006c00d0a6e 0xf1c006825d013e)) (q (w 0x25200bc6b50efa 0x6428189610006 0x12c00687950dae 0x8c00b88170aba) (w 0xe2358725100e 0xb5406b8275047d 0x288a00bc4d709aa 0x5ba00cc97f14fa))) (q (q (w 0x5c27d848d0cc6 0x1df44c4801909ba 0x1eb40df817304c2 0xe642b68819030e) (w 0xc3f482df0096 0x343ca855d0e4a 0xe1e3846b0046 0xc4413080df0ef9)) (q (w 0xf1c235800d0f2a 0x15b409a8818802f 0x8c006821f037e 0x1eb400b87e9040e) (w 0xe01181870006 0x1e5439480350491 0x8c00680030f86 0x69c0ec89348007)))) (q (q (q (w 0xd4095810709e6 0x1ca4047800d005a 0xd413d809a802f 0x205c28181b509ba) (w 0x12c01a87ad002e 0xc3fc808f0e52 0x8c00687950aba 0x23c31a87288007)) (q (w 0xe00188150046 0x96c3d64017825e 0x1e5400b84f1000a 0xc2d08581001a) (w 0x4dc07b4003811e 0x361be810d01f6 0x5e0e381ed0391 0x5c200cc0d70481))) (q (q (w 0xab4391402d8002 0xd60b081ac8063 0xe61cd80510c65 0x109a01dc19917fd) (w 0x1684062404185c2 0x53406c80f6808f 0x1560f485788097 0x26004888301c9)) (q (w 0x1ae001825f1039 0x168c0358a4d0f59 0x166c2978244810f 0x16940cb80b90142) (w 0x256099877c8123 0x2074134826b0f2a 0x3fc03940998006 0x744027800b067e))))) (q (q (q (q (w 0x94c40e404f83ae 0x287c0c140738006 0x1ac3d6409b8b0e 0x1e5439a892e813f) (w 0x914001881d04d2 0x5a460180748143 0x1eb43be828f0456 0xc40e825f04d6)) (q (w 0x206a054c53b00eb 0x9144e480a9143e 0x2be15481be8153 0x24ba05ccb1b0f59) (w 0xc40e80a90566 0x1ce03987c28197 0x2a4065881f015e 0x1f0c4e887948153))) (q (q (w 0xc40e825304d2 0x161c03a8182815f 0x28605480a08197 0x9e2054c0cb103e) (w 0x26c05440cb8b56 0xa6204dc0a1103e 0x9a43ca40a1939a 0x37e12f87ac8153)) (q (w 0x207406f80990ff1 0x1ac05c40998006 0x1bc40c140b99036 0x1d605c853b00ea) (w 0x10242bd836708f9 0x5a43f4822b004e 0x22f404d848b123a 0x9ac3be807509ba)))) (q (q (q (w 0x1ac3d6855f0d1e 0x9e001881d0132 0x129a03ac139047d 0x262204ccb110612) (w 0x26400c8179108a 0x1e543be80dd0a5a 0x2bc532824100a6 0x1ac3d6826904d6)) (q (w 0x2a2035c003103a 0xc40e806b0342 0xc134881c80d7 0x2642ff80188137) (w 0x1df40728595070e 0x1e540d0826b015e 0x1ac001881d0136 0x1e5404a87ac8033))) (q (q (w 0x2074134825f04d6 0x764110406b8006 0x2334009823e812b 0x5d2009c2ad049a) (w 0x1df204cc005049a 0x24043fc409b84d6 0x2be001881d00d6 0x151427380810035)) (q (w 0x11b421f80890a8e 0x2b7a040c42d0856 0xab402982770a52 0x14e1208373047e) (w 0x2e6063808107b9 0xddc05a82d500a6 0x2bc36b88071312 0x1a54316898b014e))))))) (q (q (q (q (q (q (w 0x206c2af868d11da 0x205c03587f9010e 0x207401388150032 0x25b2029c1270006) (w 0x3940b282770a52 0x287402b8125055a 0xddc05c8af081bb 0x1b5c06e88071312)) (q (w 0x23b434a862d1316 0x205c3fc855f0d1a 0x207401388150032 0x1ac043881b0006) (w 0x29c05780bb00a6 0x14e001881d0136 0xa3c00284f104ed 0x2074029892e810f))) (q (q (w 0x13ac3ae40538006 0x9bc01785b30137 0x9c029881f0306 0x26840c1402f8006) (w 0x5406b4053805e 0x11da00ac14513ce 0xb0c29f84750102 0x49c4038157002a)) (q (w 0x39c36b826b0efa 0x21c142860902fa 0x1a544c586610fd2 0x1a5c32c868d11da) (w 0x168c40d86990b86 0x8b414782770bb2 0xbc2af822f02d2 0x6440b806b0ff2)))) (q (q (q (w 0x9c40a805300e6 0x6a00ac003103a 0x61424a815f0106 0xa7411f823d018e) (w 0x268c00a829b04e2 0x22f431685a31036 0x1a5434c82db0bb2 0xb843eb82770d1e)) (q (w 0x8b4147855f114a 0x64117881702d2 0x1ac3fc86d700e6 0x14c0178003103a) (w 0x27c001881d0152 0x56011883c8007 0xdaa00cc0250fc1 0x314001401b85ae))) (q (q (w 0x54402380028047 0x8e1da8022804f 0x9c01185a10201 0x59a011c08f0202) (w 0x15dc012402782c6 0xa400080030046 0x36a011c023004a 0x400140258176)) (q (w 0x135c02784d48053 0x11e1d0832e805f 0x19da027c02316b5 0x8c26240538972) (w 0x1ce011882e80d7 0x1eda040c0230f09 0x8c40140838046 0x23e0118810810f))))) (q (q (q (q (w 0x20e204fc0230fe5 0x8c3e640a98046 0x2e60118834815f 0x1baa05dc0230b65) (w 0x8c41340c58046 0x376011879e81b7 0x2db2045c0230115 0x8c5a740df8046)) (q (w 0x3b60118bf881cf 0x292077c0230349 0x8c06640a58046 0x8e01189ac819b) (w 0x2e2079c5710031 0x2b444e840f58ada 0x5e0d0816b002e 0x1b7400582ab047d))) (q (q (w 0x23b41ee80c709d6 0x157c2b7868d0006 0x222425c819d0eb2 0x1eac20480650046) (w 0xa07bc84f07f2 0x3dc3dc800101f2 0x100c3d787ab0f52 0x10c25c840907f2)) (q (w 0x3400440f79112 0x6740218273024e 0xf0431f400d8972 0x15bc1ed800305e2) (w 0xe8c59440f9878e 0x29442f080d681f7 0xcd403d851705ce 0x3e43d480fb00a6)))) (q (q (q (w 0x23b42b687b309d6 0x1eac43c855f0d1a 0x12e43d7812704ae 0x3dc0068bcd0086) (w 0x11f2006c0231112 0x27ec2d88a3f070e 0x3dc006804b074e 0x222425c819d0086)) (q (w 0x47c47d400d8046 0x100c3d484210796 0x31c11f82b514a2 0x22ac4768659000e) (w 0x157c347868d0d2e 0x9ac3b880430f5e 0x400180231112 0x18b451a849480a7))) (q (q (w 0x157c0298695179a 0x6141358771001a 0x222401181a1074a 0x344ec87a6801b) (w 0x8c0c281a1074a 0x49c3b8400d9112 0x14e011888904d6 0x1a3447688af07b9)) (q (w 0x1eac00680650abe 0xa006c0530046 0x12cc00b4053883e 0x97c00640178086) (w 0x42b9800280cb 0x3de44480dc80f7 0x5207ccaa10171 0x2e3405c40fb979a)))))) (q (q (q (q (q (w 0x3fe1d2807281fb 0x322048c0d50121 0x400940218042 0x4e5b880148003) (w 0xa064c3b50005 0x1dc00140d58776 0x40e1a1800280ef 0xa085c3490005)) (q (w 0x1144001410d889a 0x43e0878002823b 0xa084c1090005 0x10541a540038222) (w 0x47e20a89888223 0x242008c4150021 0x17840174091855a 0x1fc5188190805f))) (q (q (w 0x10c19683a1073e 0x53c23f41218812 0x15c1078a1c8247 0xfe0d3803e80af) (w 0x277c057824f01b9 0x4a645f8028824b 0x262d1801d0011 0x20c01181970019)) (q (w 0xcfc5fa400d8252 0x8f2094c115003b 0x4a407281110056 0x135c08a802905aa) (w 0x137c054402b8a46 0xab413b41118172 0x39400e84d4822b 0x8fa00ec0c30b3e)))) (q (q (q (w 0x74148859101c2 0x2b3c13b401d84c6 0x9ac26f878281c3 0x74070412981f2) (w 0x15f2061c0c309ba 0x38626e8a1d0b22 0x30c07081290221 0x2400684dd003a)) (q (w 0x1f429581d48187 0x1cd45e8407d80f2 0x1f408880570566 0x8fa004c0090186) (w 0x23b400380c7022a 0x4442af80290d1a 0x296c26e86f1052a 0xd2003c00901a2))) (q (q (w 0x8bc12080f10372 0xf2c1ee80a7018e 0x1a3c34688ab11da 0xbe416d85b4806b) (w 0x1ee03d80b880af 0x52061c28f151d 0x3d400a40d18ada 0x22dc04e822c81c3)) (q (w 0x9c02640f1851e 0xeb4013404d80f2 0x1ec06840278502 0x15cc05c40798172) (w 0x21608d80848173 0x1352068ca3104fd 0x15dc00c411189f6 0xf2c063808c822b))))) (q (q (q (q (w 0x18a046c42107ba 0x135208dc4d50206 0x13bc001410b8216 0x192a001c1090216) (w 0x94c0c5410b80ce 0x13c09981248253 0x4ae2b780c8824b 0x1bc454e412f802a)) (q (w 0x27b2098c3d106d2 0x36c0db86450732 0xf5c1ff8a8d07be 0x23c03982f70262) (w 0x5fc1d98005007e 0x2fc547802503e2 0x1240358081108a 0x27c09281b304ce))) (q (q (w 0x2b2012cb170152 0xecc08381330332 0x94024c0dd007f 0x492012c125025e) (w 0x100c09640ad807e 0x99c04080bf151e 0x9601280ad01ba 0x49404082670091)) (q (w 0x2b442c82408093 0x1244228a8f03e2 0x960928025018e 0x304031817d17a1) (w 0x14547822d0456 0x2bfc3c14005804a 0x30340b480f904d6 0x17c0128a8f0456)))) (q (q (q (w 0x2f42024cb1b000a 0x9409280ad807e 0x3c2b780128183 0xba426986f100d6) (w 0xf5c064836106d2 0x2fc1ff8133131a 0x12414780c1108a 0x1401281251636)) (q (w 0x88c0038608801f 0x1c42a8220800f 0x8f42b780a501ca 0x3c0b4805f0192) (w 0x18442c8761004a 0x160928005108a 0x2c5c5a9826917d9 0xfc01280c3000a))) (q (q (w 0x13dc05d4005824a 0x1e147875d0b02 0x49401280050159 0x3e2b78014800b) (w 0x8a009c07d0039 0x15dc10d401d800a 0xfe12f88ee804b 0x126002812b01f5)) (q (w 0x282035c26b1781 0x2440fa86f1032e 0x7402480cb15ea 0x760028065000a) (w 0xe001810f0475 0x1b203ec34109a9 0x34011825b0116 0x7403d804880db)))))))) (q (q (q (q (q (q (w 0x2f8403a82908117 0x22c01182ad0062 0x160028049020e 0xa4002801d0229) (w 0x17243ff40058092 0x174c053856d0fde 0x122424589a702d2 0x161426e868f117a)) (q (w 0x76002855f051e 0xc6274809d13e5 0x1a3c45e825f0089 0x38400e80e10abe) (w 0x35200ec277000a 0x222c03b40458ade 0x1e0c60287b48093 0x2eb400e826b04be))) (q (q (w 0x1dc08481aa80eb 0x1240818a3100c6 0x46a045c05d0093 0x15bc045409190aa) (w 0x2862b8821a813b 0x27600e84fb013a 0x14c08184cd1651 0x149c292800b021e)) (q (w 0x1ff421880ad8116 0x239c12c858d0ade 0x1a54346862d1152 0x143f287f70abe) (w 0x7c08540bf808a 0x19845db842f09ce 0xac416f8615123a 0x139c01c8544803f)))) (q (q (q (w 0x160a01cc0b10112 0x112401c811710aa 0x7c36587e7155e 0x15c42b782b10436) (w 0x22f4455898b1152 0x157c34786950d1a 0x27405f804508d6 0x162044c01d00ea)) (q (w 0x1f4c3df808b0346 0x47400540598fee 0x22e05685270a4a 0x239c2b780590ffa) (w 0x143f287f704b2 0x1a401e80b080b3 0x27616f82c5176e 0x22ac235856f003d))) (q (q (w 0x3c2058c68f117a 0x2c4276828f1806 0x2743e840b1800a 0x16405887d50d8e) (w 0x262c31688ed0b16 0x1a3c34a868d1156 0xa7c153829b0abe 0x7402282a3054a)) (q (w 0x3ea02cc08900ea 0x269c08280a71342 0x142af868f1156 0x22f400f407580b2) (w 0x15dc2af868f1156 0x14402883b0fea 0x11ac02c80750fc6 0xa4c08483ac803f))))) (q (q (q (q (w 0x43402e80910016 0x166056808b023a 0x74050805d8ade 0xf3200ec01f002a) (w 0x139445583c9010a 0x239c3a6866b09ce 0x7403985030ade 0x2a400a80c508d6)) (q (w 0x21c04f808f01de 0x5200ec005003e 0x7600e801f008a 0x14cc18082e5008d) (w 0x1d9401381f3016a 0x12cc11680430456 0x5e42b78076803f 0x1400f80310ba6))) (q (q (w 0x745f489cd051e 0x1d74070828f042e 0xd5c10c80e2803f 0x15042a18449155e) (w 0x1a34455898b1152 0x27dc2af868f0d2a 0x150a018cb8b08d6 0x157c34a898b057a)) (q (w 0x7e45c584dd0062 0x74002831116aa 0x1d741478217003e 0xfc070401f81c2) (w 0x12cc0bf401f803e 0xda406a83f10022 0x7cc02680630742 0x1d744e6828f004e)))) (q (q (q (w 0x18ba008c28f0456 0xb840bb839b0c2e 0x12242a088d5046a 0x1a5445e898b0c5a) (w 0x1ffc415855f0d1e 0xc4423580050ada 0x2e2c5aa80f507b2 0x4600e801f0022)) (q (w 0x4600884dd0eb9 0x460088bdf01e9 0x94c3c381270f9d 0x5400f8b5304d6) (w 0x122008c2770022 0xa0200fc75d09e6 0x7c60684cf0212 0x442b7828f0eba))) (q (q (w 0x3fa013cb37003f 0x7c281856f00b2 0x2fea018c0270022 0x48201fc005003e) (w 0xe40c28bb705ae 0x124c28788d105e2 0x1ac07f80231112 0x15bc22480590562)) (q (w 0xc4423580050d9e 0x22a445588bd003a 0x1a344c5862d1366 0x442af868f0d2a) (w 0x7c01f8031004e 0x140c02e8072804f 0xc600880270152 0x1a4019803d0a01)))))) (q (q (q (q (q (w 0xec03b403380e2 0xa24059822702d2 0x252019c4b50066 0xe7c091807710aa) (w 0x7dc288800b0862 0x181c01940398812 0xce224856f117a 0x2344037815900ed)) (q (w 0x91c22480330cd6 0x10c025803904b6 0x442b780e70812 0x179c4bc4033803a) (w 0x3b400586710486 0xdb4223850f05f6 0x1024021804b0066 0x39c12d808101ba))) (q (q (w 0x15bc02c807304ba 0x2a40628011003a 0x2e0418005010e 0x1362019c05d0021) (w 0xb5c489848909ba 0x374021812100fe 0x1412e825b0102 0x61412380af0106)) (q (w 0x1cc24988d105e2 0x1aac331866d0066 0xc400f80830016 0x7401380a9011e) (w 0x1845fa400b8022 0x28200fc8550122 0xcfc187400b8016 0xb5c1b5832d0682)))) (q (q (q (w 0x2641d084f10226 0x1f3c20480170086 0x2d4c13582530f0e 0x20142af868f01f6) (w 0x74002800b002a 0x46022800b8022 0x94c00580450f9d 0x2d4c0938786802f)) (q (w 0x2c1358017008a 0x2c00880148017 0x460508a1f0017 0x3ea00bc4291491) (w 0x2e008800b1636 0x2c4e68065000e 0x1c3ae8064800f 0x292003c2770016))) (q (q (w 0x1e003800b01ea 0x2c05d85d900c9 0x2ec0804011800e 0x4406f80070016) (w 0x1c57380f8800f 0x15b45ec82770ada 0x9ac57387868023 0x2c13b8065000e)) (q (w 0x10c24240118022 0xb5c4d382f10972 0x354409811307b6 0x2d4c13587870132) (w 0x1a3c0028805000e 0x38200ec68d11da 0x26c09440118022 0x2c03280070022))))) (q (q (q (w 0x6ac03b402796ae 0x2bb403b40319462 0xc01880338206 0x17c00f400389d6) (w 0x13ac289801f97ea 0x8ec09d88628063 0x40c275801f00a6 0x10c4088858c803f)) (q (w 0x1a34081801f1152 0x1e343ba855f0132 0x9ac2b8800309d6 0x1c008802704d2) (w 0x6a01cc00b00ca 0x2f3c5cb81130746 0x1dd404c80d50206 0x23b4134826b0f1a))) (w 0xc42af868f0d1a 0xc14f87d309d6 0x2c002803900ca 0x1c0070022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9408686257138436579481),(1,139646500544602),(2,213),(3,2081008),(4,1148536114761277492),(5,2080993),(6,17114234932),(7,17046634587),(8,2081002),(9,9408902456310976929973),(10,17046683768),(11,1531273906789720093),(12,12483231802),(14,113950630259889054075830362),(15,596758131518733359233505632346),(16,3136257265096450080786),(17,1491124),(18,15101018203),(19,17047142521),(20,2089050),(21,77077728922108319304704181),(22,17114595424),(23,1071986469458370715),(25,1062978718434549850),(26,513184028333783163590768688144332356247637),(27,9445881512852390150330),(32,186923084324941),(39,1491096),(40,1842014031989407748),(42,4460620045335153879350118312555610642210832410),(43,3800452668132514504771),(45,933476914734918036279056326741),(50,15033860217),(51,1805985234970443780),(54,1148520721397252198),(57,15436021862),(60,1917048),(61,17114677368),(62,1071986469458518211),(64,10201530392),(67,14228062292),(70,465562774214847479372437013685603360497749),(71,14362280022),(73,9408897946663968497839),(75,1540282755445907475),(76,112162334122137),(79,13422755912),(81,13020446871),(84,16107110512),(85,487303126865505672410533518177031822655492),(87,12214796342),(91,873797844385112213),(92,15704457307),(94,1585320401255964703),(98,983045),(102,123159664590943),(103,116560447348820),(104,112162938249370),(105,15385070996816761626652),(107,873798943896707223),(109,15033368672),(116,8744603467185351049364),(117,871613154393567495822409670677),(120,954867587158024344),(121,12483289208),(123,12080971816),(126,15704965226),(128,17181794491),(138,12483231835),(140,12987016787981905911887),(143,117661972586587),(147,118209782292633),(207,17114734827),(225,116560715538516),(305,1153061708111732919),(315,1917114),(323,102266795941942),(328,140203773485214),(496,17181401269),(506,1531327239546437717),(602,195720653479981),(609,132506923401403),(736,66526628192329),(738,486439342995439636),(741,3579091739247999639577),(748,17181794485),(796,3449173),(801,3449175),(812,3514721),(1060,3481957),(1061,15033172059),(1066,15906726044),(1094,1531274456545533971),(1109,3416405),(1112,22885007428),(1118,3416421),(1142,3383639),(1149,12986944727639021772832),(1164,1540287703718486089),(1200,436900846606131229),(1394,127005875314838),(1449,139649252049017),(1538,129205167104153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108728 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1e1c218801f0131 0x157c5a9826b003a 0xc0038011004e 0x1a001c00b00ca) (w 0x13ac01980110986 0x5407980070022 0x462b780038006 0x560018027001d)) (q (w 0x12e4093805b1025 0x17042af87f50086 0x10845a9826b0f0e 0x1400888051052) (w 0x5400180070016 0x342001c003001e 0x16941f04007805e 0x16942ec800304ee))) (q (q (w 0x15cc07e400b8006 0x3c2007c0030052 0x1414782ad0002 0x3c13b80018006) (w 0x4600280ce801f 0xa400ac4211095 0x6e00880030016 0x76005802d0005)) (q (w 0x157c34788ab07e9 0x46008801b051e 0xc0148253050d 0x40e140118022) (w 0x1400180290022 0x2dc57280e88037 0x76c26d82d50146 0x47c2bd84f310aa)))) (q (q (q (w 0xa400285230056 0x7e00180930002 0xc01480150035 0x7c01b40158016) (w 0x1dd200fc0010006 0x23ec0758145006a 0x1a3447687d50866 0x22ac1e586970cb2)) (q (w 0x24c00f85770d1e 0x44005855f0002 0xc0148015001e 0x8b200ec01d0036) (w 0x7413180130af6 0x1a3c45583cb014e 0x3c00a801b0abe 0x1712008c0110006))) (q (q (w 0x45200ac0a702d2 0x172c040800f180a 0x21c21080af019a 0x36c0018029000a) (w 0x6e008808f0016 0x7631c86430119 0x4400d80010229 0x13a000c0030052)) (q (w 0x4408a800f180a 0x8aa007c0030052 0x4c2bd822d002a 0x3c004807b04c6) (w 0x88c00580db0842 0xa40028011010e 0x32000c0010006 0x26000800304be))))) (q (q (q (w 0x2e01285a50201 0x2c001800900f5 0x2e2005c0030052 0x452007c029033e) (w 0x24000849100da 0x102008c0030052 0x4e27282e11162 0x35c148807d000d)) (q (w 0x64156823f01b2 0x137403c81590aee 0x22341e480d30042 0x22f445584b5002e) (w 0x2a401180870842 0x14014800b01b6 0x4006825d0102 0x152003c0090006))) (q (q (w 0x2ac31480970aee 0x212425a805100ce 0x74263863b0c92 0x27c0a28079011a) (w 0x246402b896108e2 0x4c062808f019a 0x108408c80bd00e6 0x194c335812701b6)) (q (w 0x3dc04080070c82 0x2a4011825b04ba 0x21c000800d0b0e 0xc014800b000a) (w 0xc00780090022 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h28 h32 h44 h50 h52 h58 h59 h61 h64 h105 h110 h114 h122 h123 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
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
  have good : Claims4 f s2108728 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1139 71),Z2263,Z3505⟩,⟨Z315,(R (R Z1479 u89 89) u125 125),(R Z2484 u110 110),Z3827⟩,⟨(R Z604 u5 5),Z1775,Z2809,Z3947⟩,⟨(R Z896 u114 114),(R u71 Z1997 71),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),Z4027⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4141,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1213 u96 96),Z2330,Z3656⟩,⟨(R u65 Z405 65),(R u32 Z1540 32),(R (R Z2642 u113 113) u123 123),Z3870⟩,⟨(R u70 Z670 70),Z1837,Z2841,Z3967⟩,⟨Z933,Z2048,(R u126 Z3291 126),Z4047⟩⟩,⟨⟨Z162,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2390,Z3718⟩,⟨Z466,(R u32 (R u28 Z1604 28) 32),(R Z2696 u114 114),Z3907⟩,⟨(R u71 Z732 71),Z1884,(R (R Z2880 u52 52) u64 64),Z3986⟩,⟨(R Z998 u92 92),(R u121 (R u105 Z2107 105) 121),Z3331,Z4067⟩⟩,⟨⟨(R u70 Z279 70),(R u28 Z1389 28),Z2427,Z3776⟩,⟨Z519,(R u50 Z1710 50),(R u50 Z2759 50),Z3928⟩,⟨(R u65 Z821 65),(R u70 Z1938 70),Z3095,Z4006⟩,⟨(R u6 Z1069 6),(R (R Z2195 u44 44) u59 59),Z3384,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),Z2267,Z3572⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1493 32),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3831⟩,⟨Z616,Z1784,Z2814,Z3951⟩,⟨Z905,(R u71 Z2003 71),(R u61 Z3225 61),Z4032⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4146,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1312,Z2336,Z3670⟩,⟨Z425,Z1571,Z2678,Z3881⟩,⟨Z686,Z1844,Z2846,Z3972⟩,⟨Z942,Z2059,Z3296,Z4052⟩⟩,⟨⟨Z190,(R u28 Z1377 28),Z2401,Z3737⟩,⟨Z478,(R u1 Z1647 1),(R u61 Z2702 61),Z3912⟩,⟨(R u32 Z755 32),Z1895,Z2886,Z3992⟩,⟨(R Z1002 u92 92),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3339,Z4072⟩⟩,⟨⟨(R u7 Z287 7),(R u32 (R u28 Z1393 28) 32),Z2433,Z3784⟩,⟨Z527,Z1730,(R Z2777 u62 62),Z3932⟩,⟨Z845,(R u70 Z1950 70),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4010⟩,⟨(R u70 Z1091 70),(R u105 Z2211 105),Z3410,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2271,Z3620⟩,⟨(R u71 (R u70 Z345 70) 71),(R u126 Z1516 126),Z2594,Z3860⟩,⟨Z625,Z1799,Z2824,Z3957⟩,⟨Z916,Z2019,Z3246,Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4157,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2382,Z3692⟩,⟨Z437,Z1576,Z2682,Z3897⟩,⟨(R u71 Z714 71),Z1849,Z2853,Z3978⟩,⟨Z950,Z2063,(R u126 Z3304 126),Z4057⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 (R u28 Z1381 28) 32),Z2412,Z3758⟩,⟨Z490,(R u65 Z1679 65),Z2736,Z3918⟩,⟨(R Z786 u96 96),(R u6 Z1909 6),Z2902,Z3996⟩,⟨Z1039,(R u105 Z2145 105),Z3353,Z4078⟩⟩,⟨⟨(R u71 Z303 71),(R u61 Z1443 61),(R (R Z2458 u44 44) u64 64),Z3791⟩,⟨(R Z574 u92 92),Z1746,(R u126 Z2787 126),Z3938⟩,⟨(R u50 Z858 50),(R u7 Z1968 7),(R u61 (R u57 Z3118 57) 61),Z4016⟩,⟨(R u70 Z1100 70),Z2254,Z3479,Z4109⟩⟩⟩,⟨⟨⟨⟨Z35,Z4135,Z35,Z35⟩,(R u32 Z1172 32),(R u105 Z2313 105),Z3651⟩,⟨(R (R Z391 u25 25) u41 41),(R Z1528 u96 96),Z2626,Z3864⟩,⟨(R u6 Z644 6),(R (R Z1825 u44 44) u52 52),Z2836,Z3961⟩,⟨Z926,Z2028,(R (R Z3259 u123 123) u125 125),Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4162,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1348 u25 25) u59 59),Z2386,Z3710⟩,⟨Z457,(R Z1584 u96 96),Z2692,Z3903⟩,⟨(R u71 Z723 71),(R Z1874 u5 5),Z2857,Z3982⟩,⟨Z980,(R u121 (R u105 Z2100 105) 121),Z3319,Z4062⟩⟩,⟨⟨(R u70 Z274 70),(R u28 Z1385 28),Z2420,Z3762⟩,⟨Z506,(R u50 Z1696 50),(R (R Z2751 u113 113) u125 125),Z3922⟩,⟨Z792,(R u6 Z1923 6),Z2910,Z4000⟩,⟨Z1048,Z2170,Z3376,Z4082⟩⟩,⟨⟨(R u71 Z311 71),Z1462,Z2468,Z3808⟩,⟨(R Z579 u92 92),Z1760,(R Z2802 u114 114),Z3943⟩,⟨Z873,(R u71 Z1988 71),(R (R u61 Z3129 61) u62 62),Z4021⟩,⟨(R u7 Z1116 7),Z2258,Z3496,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4120,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),Z2264,Z3519⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1480 u89 89) u125 125),(R Z2485 u110 110),Z3828⟩,⟨Z609,Z1777,Z2811,Z3948⟩,⟨(R Z897 u114 114),(R u71 Z1999 71),(R u126 (R (R Z3208 u110 110) u125 125) 126),Z4028⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4142,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1269,Z2331,Z3658⟩,⟨(R u105 (R u65 Z409 65) 105),(R u32 Z1541 32),(R (R Z2644 u113 113) u123 123),Z3871⟩,⟨(R u70 Z673 70),Z1839,Z2843,Z3968⟩,⟨Z935,Z2049,(R u126 Z3292 126),Z4048⟩⟩,⟨⟨Z187,(R (R Z1373 u92 92) u123 123),Z2392,Z3719⟩,⟨Z469,(R (R u32 Z1611 32) u64 64),(R Z2697 u114 114),Z3908⟩,⟨Z735,Z1886,(R (R Z2881 u52 52) u64 64),Z3987⟩,⟨(R Z999 u92 92),(R u121 (R u105 Z2109 105) 121),Z3333,Z4068⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u28 Z1390 28),Z2429,Z3778⟩,⟨Z522,Z1715,(R u50 Z2760 50),Z3929⟩,⟨(R u65 Z824 65),(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123),Z4007⟩,⟨(R u6 Z1076 6),(R u105 Z2197 105),Z3385,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),Z2268,Z3591⟩,⟨(R u71 (R u70 Z342 70) 71),Z1512,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3854⟩,⟨Z618,Z1794,Z2815,Z3952⟩,⟨Z907,(R u71 Z2004 71),(R u61 Z3226 61),Z4033⟩⟩,⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2340,Z3689⟩,⟨Z428,Z1572,Z2679,Z3883⟩,⟨(R u7 Z695 7),Z1846,Z2847,Z3973⟩,⟨Z945,Z2060,Z3298,Z4053⟩⟩,⟨⟨(R u6 Z255 6),(R u28 Z1378 28),Z2409,Z3746⟩,⟨Z481,(R u65 Z1670 65),(R Z2723 u49 49),Z3915⟩,⟨(R u32 Z758 32),(R Z1900 u69 69),Z2890,Z3993⟩,⟨(R Z1003 u92 92),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3341,Z4073⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u32 (R u28 Z1394 28) 32),Z2435,Z3786⟩,⟨Z528,(R Z1743 u114 114),(R u126 Z2781 126),Z3933⟩,⟨(R u50 Z849 50),(R Z1952 u110 110),(R (R Z3103 u92 92) u123 123),Z4013⟩,⟨(R u70 Z1093 70),(R Z2221 u123 123),Z3425,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2272,Z3641⟩,⟨Z368,(R u126 Z1517 126),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3861⟩,⟨(R Z627 u69 69),(R (R Z1820 u44 44) u52 52),Z2833,Z3958⟩,⟨Z919,Z2022,Z3247,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1321 u92 92) u122 122),Z2383,Z3696⟩,⟨Z440,Z1578,Z2683,Z3900⟩,⟨(R u71 Z717 71),Z1850,Z2854,Z3979⟩,⟨Z951,(R u121 (R u105 Z2093 105) 121),(R Z3315 u96 96),Z4058⟩⟩,⟨⟨(R u70 Z271 70),(R u32 (R u28 Z1382 28) 32),Z2414,Z3759⟩,⟨Z493,(R u105 (R u65 Z1681 65) 105),Z2742,Z3919⟩,⟨(R Z789 u96 96),(R u6 Z1912 6),Z2907,Z3997⟩,⟨Z1041,(R u105 Z2147 105),Z3372,Z4079⟩⟩,⟨⟨(R u71 Z308 71),(R Z1449 u25 25),(R Z2459 u64 64),Z3801⟩,⟨Z575,Z1748,(R u126 Z2788 126),Z3940⟩,⟨(R u50 Z860 50),(R u7 Z1971 7),(R u61 (R u57 Z3122 57) 61),Z4017⟩,⟨(R u70 Z1102 70),Z2255,Z3489,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4136,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1178 32),(R u105 Z2315 105),Z3652⟩,⟨(R u65 Z396 65),Z1534,Z2627,Z3866⟩,⟨(R u6 Z651 6),Z1828,Z2837,Z3962⟩,⟨Z928,Z2033,(R (R Z3260 u123 123) u125 125),Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4164,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1365,Z2387,Z3712⟩,⟨Z459,(R Z1585 u96 96),Z2693,Z3904⟩,⟨(R u71 Z726 71),(R Z1875 u5 5),Z2859,Z3983⟩,⟨Z981,(R u121 (R u105 Z2102 105) 121),Z3320,Z4063⟩⟩,⟨⟨(R u70 Z275 70),(R u32 (R u28 Z1386 28) 32),Z2422,Z3763⟩,⟨Z507,(R u50 Z1701 50),(R (R Z2752 u113 113) u125 125),Z3923⟩,⟨(R u1 Z795 1),(R u6 Z1924 6),Z2911,Z4003⟩,⟨(R Z1051 u69 69),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3378,Z4084⟩⟩,⟨⟨(R u71 Z312 71),Z1468,Z2471,Z3817⟩,⟨Z580,Z1763,Z2806,Z3944⟩,⟨Z876,(R u71 Z1991 71),(R u126 Z3199 126),Z4022⟩,⟨(R u7 Z1120 7),Z2259,Z3498,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1144 71),Z2265,Z3524⟩,⟨(R u7 (R u6 Z317 6) 7),Z1481,(R Z2487 u110 110),Z3829⟩,⟨Z610,Z1778,Z2812,Z3949⟩,⟨Z898,(R u71 Z2000 71),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),Z4029⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4143,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u28 Z1283 28),Z2333,Z3661⟩,⟨(R u105 (R u65 Z412 65) 105),(R u32 Z1543 32),(R Z2645 u123 123),Z3875⟩,⟨(R u70 Z676 70),Z1841,Z2844,Z3970⟩,⟨Z937,Z2051,(R u126 Z3293 126),Z4049⟩⟩,⟨⟨Z188,(R (R Z1374 u89 89) u123 123),Z2394,Z3721⟩,⟨Z472,Z1640,(R Z2699 u114 114),Z3910⟩,⟨Z739,Z1890,(R (R Z2884 u52 52) u64 64),Z3988⟩,⟨Z1000,(R u105 Z2112 105),Z3335,Z4069⟩⟩,⟨⟨(R u7 Z285 7),(R u28 Z1391 28),Z2430,Z3780⟩,⟨Z524,Z1720,(R u50 Z2765 50),Z3930⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4008⟩,⟨(R u70 Z1086 70),(R u105 Z2200 105),Z3388,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2269,Z3613⟩,⟨(R u71 (R u70 Z343 70) 71),Z1513,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3858⟩,⟨Z619,Z1796,Z2817,Z3955⟩,⟨Z911,Z2005,(R (R Z3236 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4154,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2342,Z3690⟩,⟨Z431,Z1573,Z2680,Z3884⟩,⟨(R u7 Z700 7),Z1847,Z2849,Z3974⟩,⟨Z947,Z2061,(R u126 Z3301 126),Z4054⟩⟩,⟨⟨(R u6 Z256 6),(R u28 Z1379 28),Z2410,Z3749⟩,⟨Z484,(R u65 Z1673 65),Z2729,Z3916⟩,⟨Z772,(R Z1901 u69 69),Z2896,Z3994⟩,⟨Z1004,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3351,Z4074⟩⟩,⟨⟨(R u71 Z301 71),(R u28 Z1395 28),Z2437,Z3787⟩,⟨Z555,(R Z1744 u114 114),Z2782,Z3934⟩,⟨(R u50 Z852 50),Z1958,(R u61 (R u57 Z3116 57) 61),Z4014⟩,⟨(R u70 Z1095 70),Z2252,Z3446,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4132,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2276,Z3642⟩,⟨(R u1 Z370 1),(R u126 Z1525 126),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3862⟩,⟨(R Z628 u69 69),(R (R Z1823 u44 44) u52 52),Z2834,Z3959⟩,⟨Z921,Z2023,Z3257,Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4159,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1322,Z2384,Z3707⟩,⟨Z450,Z1579,Z2690,Z3901⟩,⟨(R u71 Z720 71),Z1851,Z2855,Z3980⟩,⟨(R u28 Z953 28),(R u121 (R u105 Z2096 105) 121),Z3317,Z4059⟩⟩,⟨⟨(R u70 Z272 70),(R u28 Z1383 28),Z2416,Z3760⟩,⟨Z495,(R u105 (R u65 Z1684 65) 105),(R (R Z2747 u113 113) u125 125),Z3920⟩,⟨(R Z790 u96 96),(R u6 Z1918 6),Z2908,Z3998⟩,⟨Z1043,(R u105 Z2152 105),Z3373,Z4080⟩⟩,⟨⟨(R u71 Z309 71),Z1456,(R (R Z2460 u44 44) u64 64),Z3803⟩,⟨(R Z577 u92 92),Z1751,(R u126 Z2793 126),Z3941⟩,⟨(R u50 Z863 50),(R u7 Z1973 7),(R u61 (R u57 Z3123 57) 61),Z4018⟩,⟨(R u70 Z1103 70),Z2256,Z3491,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4137,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 Z1181 32),(R u105 Z2320 105),Z3653⟩,⟨(R u65 Z399 65),(R u32 Z1537 32),Z2630,Z3867⟩,⟨(R u70 Z664 70),Z1830,Z2839,Z3963⟩,⟨Z929,Z2038,(R Z3261 u125 125),Z4044⟩⟩,⟨⟨⟨Z141,Z4166,Z141,Z141⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2388,Z3713⟩,⟨Z460,(R u32 (R u28 Z1592 28) 32),(R Z2694 u114 114),Z3905⟩,⟨(R u71 Z729 71),Z1880,Z2862,Z3984⟩,⟨Z990,(R u121 (R u105 Z2104 105) 121),Z3321,Z4065⟩⟩,⟨⟨(R u70 Z277 70),(R u32 (R u28 Z1387 28) 32),Z2424,Z3764⟩,⟨Z510,(R u50 Z1705 50),Z2753,Z3924⟩,⟨(R u1 Z804 1),(R u6 Z1925 6),Z3052,Z4004⟩,⟨(R Z1053 u69 69),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3380,Z4085⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1476 u89 89) u125 125),(R Z2482 u110 110),Z3823⟩,⟨Z581,Z1768,Z2807,Z3945⟩,⟨Z882,(R u71 Z1993 71),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z4023⟩,⟨(R u7 Z1122 7),Z2261,Z3500,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),Z2266,Z3564⟩,⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1482 32),(R u50 Z2560 50),Z3830⟩,⟨Z612,Z1780,Z2813,Z3950⟩,⟨Z902,(R u71 Z2002 71),Z3211,Z4031⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4144,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1294 u25 25) u58 58),Z2334,Z3663⟩,⟨Z421,(R u32 Z1544 32),(R (R Z2646 u113 113) u123 123),Z3880⟩,⟨(R Z682 u110 110),Z1842,Z2845,Z3971⟩,⟨Z939,Z2054,Z3295,Z4051⟩⟩,⟨⟨Z189,(R u32 (R u28 Z1376 28) 32),Z2399,Z3722⟩,⟨Z474,(R u1 Z1644 1),Z2700,Z3911⟩,⟨(R u32 Z749 32),Z1892,(R (R Z2885 u52 52) u64 64),Z3991⟩,⟨(R Z1001 u92 92),Z2117,Z3337,Z4071⟩⟩,⟨⟨(R u7 Z286 7),(R u32 (R u28 Z1392 28) 32),Z2431,Z3782⟩,⟨Z526,Z1721,(R u50 Z2766 50),Z3931⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1947 70),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4009⟩,⟨(R u70 Z1089 70),(R u105 Z2209 105),Z3403,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2270,Z3619⟩,⟨(R u71 (R u70 Z344 70) 71),(R u126 Z1514 126),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3859⟩,⟨Z622,Z1798,Z2823,Z3956⟩,⟨Z913,Z2011,Z3245,Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4155,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2353 u62 62),Z3691⟩,⟨Z434,Z1575,Z2681,Z3896⟩,⟨Z709,Z1848,Z2850,Z3977⟩,⟨Z949,Z2062,(R u126 Z3302 126),Z4055⟩⟩,⟨⟨(R u6 Z257 6),(R u32 (R u28 Z1380 28) 32),Z2411,Z3756⟩,⟨Z487,(R u105 (R u65 Z1675 65) 105),Z2730,Z3917⟩,⟨Z778,Z1905,Z2897,Z3995⟩,⟨(R Z1025 u5 5),(R (R Z2143 u44 44) u58 58),Z3352,Z4076⟩⟩,⟨⟨(R u71 Z302 71),Z1428,(R (R Z2456 u44 44) u64 64),Z3789⟩,⟨Z557,(R Z1745 u114 114),Z2783,Z3937⟩,⟨(R u50 Z854 50),(R u7 Z1965 7),(R u61 (R u57 Z3117 57) 61),Z4015⟩,⟨(R u70 Z1097 70),Z2253,Z3460,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4134,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,(R Z2298 u41 41),Z3645⟩,⟨(R u1 Z379 1),(R u126 Z1526 126),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3863⟩,⟨Z633,(R (R Z1824 u44 44) u52 52),Z2835,Z3960⟩,⟨Z925,Z2025,(R (R Z3258 u123 123) u125 125),Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4161,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1330 28),Z2385,Z3708⟩,⟨Z453,(R Z1581 u96 96),Z2691,Z3902⟩,⟨(R u71 Z721 71),Z1852,Z2856,Z3981⟩,⟨(R u28 Z959 28),(R u121 (R u105 Z2098 105) 121),Z3318,Z4060⟩⟩,⟨⟨(R u70 Z273 70),(R u28 Z1384 28),Z2418,Z3761⟩,⟨Z503,Z1693,(R (R Z2748 u113 113) u125 125),Z3921⟩,⟨(R Z791 u96 96),(R u6 Z1920 6),Z2909,Z3999⟩,⟨Z1045,(R (R Z2169 u110 110) u122 122),Z3375,Z4081⟩⟩,⟨⟨(R u71 Z310 71),Z1457,(R (R Z2461 u44 44) u64 64),Z3805⟩,⟨(R Z578 u92 92),Z1754,(R u126 Z2794 126),Z3942⟩,⟨Z866,(R u7 Z1978 7),(R u61 (R u57 Z3124 57) 61),Z4020⟩,⟨Z1110,Z2257,Z3495,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4139,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1196,(R (R Z2326 u110 110) u125 125),Z3654⟩,⟨(R u105 (R u65 Z403 65) 105),(R u32 Z1538 32),(R (R Z2641 u113 113) u123 123),Z3868⟩,⟨(R u70 Z667 70),Z1834,Z2840,Z3964⟩,⟨Z931,Z2042,(R (R Z3263 u123 123) u125 125),Z4045⟩⟩,⟨⟨Z161,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2389,Z3716⟩,⟨Z463,(R u32 Z1595 32),(R Z2695 u114 114),Z3906⟩,⟨(R u71 Z730 71),Z1881,Z2875,Z3985⟩,⟨Z993,(R u121 (R u105 Z2106 105) 121),Z3322,Z4066⟩⟩,⟨⟨(R u70 Z278 70),(R u32 (R u28 Z1388 28) 32),Z2425,Z3775⟩,⟨Z516,(R u50 Z1707 50),(R u50 Z2754 50),Z3927⟩,⟨(R (R Z814 u25 25) u49 49),(R u70 Z1935 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4005⟩,⟨(R Z1054 u69 69),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3382,Z4086⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1477 u89 89) u125 125),(R Z2483 u110 110),Z3826⟩,⟨Z586,Z1769,Z2808,Z3946⟩,⟨(R Z894 u114 114),(R u71 Z1994 71),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4026⟩,⟨(R u7 Z1129 7),Z2262,Z3501,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
