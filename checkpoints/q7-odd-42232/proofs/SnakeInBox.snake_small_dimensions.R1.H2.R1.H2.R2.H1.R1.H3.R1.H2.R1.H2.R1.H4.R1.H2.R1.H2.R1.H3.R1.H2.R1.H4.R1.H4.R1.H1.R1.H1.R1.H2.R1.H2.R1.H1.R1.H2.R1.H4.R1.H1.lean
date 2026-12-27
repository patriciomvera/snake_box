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
private def s2108728 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362001415) (lf 286739) (lf 286739)) (lf 1044931881915941000) (lf 6375989319) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 116559507521576) (lf 1695919) (lf 1695919)) (lf 3557072917) (lf 136903762043081) (lf 141304358969585)) (node (node (lf 84122774184073) (lf 136353804124246) (lf 84122774184073) (lf 84122774184073)) (lf 12685107357) (lf 140202699579551) (lf 3375433)) (node (lf 1008894837821472912) (lf 127008023060679) (lf 1925227) (lf 3539321))) (node (node (node (lf 565253) (lf 10200743953) (lf 565253) (lf 565253)) (lf 7315234853) (lf 53331750395977) (lf 141303419347153)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (lf 104465887019158) (lf 9150593986187843141784) (lf 3482023)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866527) (lf 1153045214564909264) (lf 3490133)) (node (lf 2751766563) (lf 119311039013063) (lf 1071985919098699946) (lf 1187973))) (node (node (node (lf 79790579942186610048679940) (lf 14630469649) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 186923151433748) (lf 17181909208)) (node (node (lf 117108525670547) (lf 109963645616186) (lf 117108525670547) (lf 117108525670547)) (lf 991285) (lf 53332555767837) (lf 3260687)) (node (lf 10805813403) (lf 13624713411) (lf 1892455) (lf 3490145)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 16175177901) (lf 14362386518))) (node (node (node (lf 1417373) (lf 100065759117336) (lf 1417373) (lf 1417373)) (lf 97318524526761) (lf 122610110881991) (lf 2089087)) (node (node (lf 47832447049751) (lf 131954818023496) (lf 47832447049751) (lf 47832447049751)) (lf 103916399583387) (lf 105785658223678075989245982) (lf 3227943)) (node (lf 14966595743) (lf 117111747322053) (lf 1071983720075411622) (lf 3506539)) (node (lf 127005875364007) (lf 6241787981) (lf 132507192090831) (lf 1105937)))) (node (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 14966989007) (lf 1974385)) (node (node (lf 270353) (lf 126455112319016) (lf 270353) (lf 270353)) (lf 103366241173668) (lf 136904298930389) (lf 17249018081)) (node (node (lf 119307280490633) (lf 128657491050586) (lf 119307280490633) (lf 119307280490633)) (lf 1564735) (lf 1843297) (lf 3490121)) (node (lf 2886000675) (lf 127008023109831) (lf 131407546245291) (lf 3277179))) (node (node (node (lf 1613957) (lf 12080021521) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 114912858317001) (lf 9445818464107210014896)) (node (node (lf 801725406134829203) (lf 139650057355316) (lf 801725406134829203) (lf 801725406134829203)) (lf 450613) (lf 122610245001371) (lf 3178761)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 1144019321196298414) (lf 1153045214162190496) (lf 3473751)) (node (lf 3557105701) (lf 128107132035269) (lf 62129722712109) (lf 11275378728))) (node (node (node (lf 7379382255801213173892) (lf 15435874321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040468655) (lf 14497259716) (lf 1040475)) (node (node (lf 117110136316053) (lf 123157785346106) (lf 117110136316053) (lf 117110136316053)) (lf 335897) (lf 53332690034767) (lf 3162391)) (node (lf 12684894365) (lf 15235375299) (lf 131407277777123) (lf 3391845)) (node (lf 56628540203047) (lf 120410282221763) (lf 69826572574827) (lf 15033475168))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 1080961228892078224) (lf 122060287959238) (lf 141304358887647)) (node (node (lf 100615985504407) (lf 119860995244116) (lf 100615985504407) (lf 100615985504407)) (lf 102816351084699) (lf 123710025195679) (lf 3309867)) (node (lf 12819095703) (lf 954875284611965060) (lf 136904835915977) (lf 3408241)) (node (lf 1384489) (lf 14027432139) (lf 132507192058031) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 15704342535) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 16040714443) (lf 1657386792662171728)) (node (node (lf 1319057) (lf 139649252048936) (lf 1319057) (lf 1319057)) (lf 103366241058964) (lf 136903762026649) (lf 3162371)) (node (node (lf 972861642219094152) (lf 126458870415456) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228309023) (lf 12986944728738600452128) (lf 3178833)) (node (lf 15235063971) (lf 8486466157489704943750) (lf 131407411962059) (lf 3383707))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 12684992677) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 46732801122323) (lf 117659958689846) (lf 46732801122323) (lf 46732801122323)) (lf 450601) (lf 14698496154) (lf 3195149)) (node (lf 837756402579759250) (lf 516145) (lf 15772442819) (lf 3277149)) (node (lf 99517145063587) (lf 128107668971721) (lf 7584194605) (lf 12214902838))) (node (node (node (lf 630801) (lf 16107044881) (lf 630801) (lf 630801)) (lf 12819226791) (lf 14295793812) (lf 745531)) (node (node (lf 7822230220957683957892) (lf 136351925076026) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11511308763640348606488) (lf 69825498701911) (lf 3359007)) (node (lf 6375612447) (lf 5704818755) (lf 131407277777063) (lf 3359079)) (node (lf 100616656707747) (lf 129206509461699) (lf 62129856897071) (lf 15704563818))) (node (node (node (lf 1302673) (lf 128653061865496) (lf 1302673) (lf 1302673)) (lf 12148170899) (lf 122060220711062) (lf 140754603065566)) (node (node (lf 118209782210711) (lf 131955623329876) (lf 118209782210711) (lf 118209782210711)) (lf 846779546229620890) (lf 140202833862863) (lf 3391803)) (node (lf 6509830175) (lf 56630687899719) (lf 136905372803241) (lf 3506545)) (node (lf 128104984289445) (lf 15906513101) (lf 131407411994831) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 16643981319) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 105015642841255) (lf 136903761928345) (lf 3227907)) (node (node (lf 17044376608787) (lf 139653010145376) (lf 17044376608787) (lf 17044376608787)) (lf 105015911309487) (lf 123710025179297) (lf 3375445)) (node (lf 12013887651) (lf 1477224663142154248) (lf 1071986469458690250) (lf 1105925))) (node (node (node (lf 1368199) (lf 14227767313) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 8855446076609906966672) (lf 3080313)) (node (node (lf 86321931657363) (lf 128655075131446) (lf 86321931657363) (lf 86321931657363)) (lf 8120623145) (lf 53332555816989) (lf 3326221)) (node (lf 1286173) (lf 1597507) (lf 23891640388) (lf 3375457)) (node (lf 810742502000967812) (lf 8560262138234951729288) (lf 132507057873069) (lf 13422862408))) (node (node (node (lf 1417361) (lf 17046683665) (lf 1417361) (lf 1417361)) (lf 1450033) (lf 1540282755446259734) (lf 17181802684)) (node (node (lf 47830836387863) (lf 119860189937736) (lf 47830836387863) (lf 47830836387863)) (lf 105016045559979) (lf 69825364451415) (lf 3309861)) (node (lf 86441664369572614550798358) (lf 97926090784102505085681668) (lf 1071984270166999238) (lf 3506535)) (node (lf 127005875314855) (lf 1053955576194228418) (lf 69826438291535) (lf 16644087928))) (node (node (node (lf 1433735) (lf 98967321215016) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 119311441764505) (lf 140203706269886)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 103916399665325) (lf 122610245099679) (lf 3342661)) (node (lf 123705863954585) (lf 118210990497987) (lf 1117024664621465768) (lf 3424633)) (node (lf 1044931881915957412) (lf 5436465223) (lf 140203773452495) (lf 13422362631))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362402902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 927837191354318982) (lf 117659019165736) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674136010772) (lf 119311441666201) (lf 141304358969569)) (node (node (lf 119307280507029) (lf 139652339056726) (lf 119307280507029) (lf 119307280507029)) (lf 12685058221) (lf 8265145767599913156766) (lf 3408201)) (node (lf 1008894837687255184) (lf 118211393151171) (lf 13355938164705535279146) (lf 3187075))) (node (node (node (lf 1122437) (lf 10201735192) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 62128917192781) (lf 141303419347121)) (node (node (lf 12013707411) (lf 128654940913716) (lf 12013707411) (lf 12013707411)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3514795)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 140200551833775) (lf 1013431976446263456) (lf 3359063)) (node (lf 3020202019) (lf 114912455614601) (lf 1941613) (lf 10200743941))) (node (node (node (lf 79791760605864921497911300) (lf 14630920282) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 186922681532436) (lf 16712007896)) (node (node (lf 117110136283283) (lf 116560715481146) (lf 117110136283283) (lf 117110136283283)) (lf 3557105689) (lf 12839366271999406604316) (lf 3293455)) (node (lf 10537361557) (lf 15235326147) (lf 196819964190790) (lf 3514795)) (node (lf 56628540153895) (lf 12175328513094859710530) (lf 1080994218401956012) (lf 14630469637))) (node (node (node (lf 1679517) (lf 102264782405656) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 122610110881943) (lf 8523735135)) (node (node (lf 84022336846697872777953286) (lf 136352864600136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911276715) (lf 123710025195735) (lf 3309863)) (node (lf 10671579287) (lf 918844288368394372) (lf 136905372803303) (lf 3342701)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 132507192090799) (lf 1187975)))) (node (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 16040730831) (lf 62129856946257)) (node (node (lf 401425) (lf 128654135607336) (lf 401425) (lf 401425)) (lf 103366241173652) (lf 123709622493337) (lf 17248952545)) (node (node (lf 720660063086346376) (lf 131956025983066) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228341815) (lf 53332690051153) (lf 3162443)) (node (lf 1306066984232058915) (lf 7896134315035445444742) (lf 130307900334283) (lf 3309947))) (node (node (node (lf 1105927) (lf 12080783412) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 123709085573321) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 102266795671606) (lf 1220629) (lf 1220629)) (lf 3691421737) (lf 14899962058) (lf 3211529)) (node (node (lf 120407194820755) (lf 139654083887216) (lf 120407194820755) (lf 120407194820755)) (lf 1144019321196298398) (lf 15772475619) (lf 3490135)) (node (lf 3557138469) (lf 128107668906181) (lf 7315742797) (lf 12080021509))) (node (node (node (lf 7379454313395251101828) (lf 15436226662) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 118761551593620) (lf 1040443)) (node (node (lf 117110136348821) (lf 126456320278586) (lf 117110136348821) (lf 117110136348821)) (lf 991273) (lf 69825498701915) (lf 3227927)) (node (lf 12684861589) (lf 1017924579749298371) (lf 128108608643271) (lf 3424613)) (node (lf 88858040197222780681601030) (lf 129206375243971) (lf 62129856929871) (lf 15435874309))) (node (node (node (lf 385041) (lf 119856968712216) (lf 385041) (lf 385041)) (lf 12282405043) (lf 122060287959190) (lf 141304358887615)) (node (node (lf 118208171548823) (lf 123159530176596) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844221098) (lf 123710025162959) (lf 3391797)) (node (lf 14966579351) (lf 1630279) (lf 136904835915945) (lf 3441009)) (node (lf 2751782949) (lf 13758980293) (lf 140203907735759) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 15704580202) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 14966972615) (lf 1657386792662171696)) (node (node (lf 1450129) (lf 100067638165556) (lf 1450129) (lf 1450129)) (lf 1499191) (lf 136904298930377) (lf 3187075)) (node (node (lf 972865490711134344) (lf 128657893703776) (lf 972865490711134344) (lf 972865490711134344)) (lf 8523341879) (lf 1585320401457250336) (lf 3244369)) (node (lf 11476983971) (lf 1646665) (lf 131407411962027) (lf 3441023))) (node (node (node (lf 581639) (lf 12483436602) (lf 581639) (lf 581639)) (lf 15906218149) (lf 132506252353737) (lf 1859763)) (node (node (lf 46731190542357) (lf 119858981978166) (lf 46731190542357) (lf 46731190542357)) (lf 450585) (lf 122060489179290) (lf 3244301)) (node (lf 981871590655615122) (lf 4228259873) (lf 15772442787) (lf 3342685)) (node (lf 99517413499043) (lf 8560262142083443769540) (lf 13429734148749316948012) (lf 12482723845))) (node (node (node (lf 630813) (lf 16107315312) (lf 630813) (lf 630813)) (lf 16040452263) (lf 118761551593620) (lf 1702429935492874298)) (node (node (lf 7822230220957885309060) (lf 139650460008506) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1531963) (lf 53332690001951) (lf 3391779)) (node (lf 4228112411) (lf 5167980613) (lf 128108608413863) (lf 3408231)) (node (lf 127004935774371) (lf 129207314800843) (lf 69826572574799) (lf 16107044869))) (node (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (lf 12550856883) (lf 123709622509781) (lf 140754603065534)) (node (node (lf 6715326495144419672198) (lf 136353669906516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855786745484361882) (lf 140202833862815) (lf 3350935)) (node (lf 53328528777241) (lf 56630687883331) (lf 132506789159081) (lf 3252619)) (node (lf 128104447385737) (lf 15906480325) (lf 131407411994799) (lf 12214919222)))) (node (node (node (node (lf 73733) (lf 16644104312) (lf 73733) (lf 73733)) (lf 1053937981860438178) (lf 1712209) (lf 141303419363561)) (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 100617327796375) (lf 9150593986187843240136) (lf 3252619)) (node (node (lf 32437539397651) (lf 128658296356966) (lf 32437539397651) (lf 32437539397651)) (lf 105015911309471) (lf 141302345490641) (lf 3391829)) (node (lf 15235113123) (lf 1477224663142137864) (lf 1071986469458690218) (lf 1089543))) (node (node (node (lf 1630343) (lf 14228267092) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 8855446076609906933904) (lf 141303956185305)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (lf 8120623129) (lf 51133398294605) (lf 3162383)) (node (lf 2214830101) (lf 4765294659) (lf 23891640356) (lf 3408225)) (node (lf 810742502202318980) (lf 8560262142083443769480) (lf 15906726093) (lf 14227767301))) (node (node (node (lf 1679505) (lf 17046839422) (lf 1679505) (lf 1679505)) (lf 7583703087) (lf 188022797295638) (lf 2097340)) (node (node (lf 47832447000599) (lf 123158724870216) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559963) (lf 69825364418639) (lf 3326245)) (node (lf 10805829787) (lf 112713432342723) (lf 1071984270166999206) (lf 3359083)) (node (lf 100617059360931) (lf 1679437) (lf 69826438291503) (lf 17046683653))) (node (node (node (lf 1695879) (lf 100066832859176) (lf 1695879) (lf 1695879)) (lf 12550824083) (lf 123709622509769) (lf 17249067257)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 103916399665309) (lf 140202699612367) (lf 3211591)) (node (lf 123705863938201) (lf 127007083520195) (lf 1080992019110232232) (lf 3449251)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 140203773452463) (lf 13422878792))))) (node (node (node (node (node (lf 1204357) (lf 14630469639) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 1187857) (lf 119858042454056) (lf 1187857) (lf 1187857)) (lf 103915996995733) (lf 136903762043033) (lf 141304358904033)) (node (node (lf 119307280507017) (lf 123159932829786) (lf 119307280507017) (lf 119307280507017)) (lf 12685058205) (lf 9371954918371161129118) (lf 3424585)) (node (lf 1335331) (lf 127007486173379) (lf 131407546245347) (lf 3195259))) (node (node (node (lf 1220741) (lf 11274616849) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 62128917192777) (lf 141303419314385)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 1794139) (lf 3547567)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833759) (lf 1153045214564909216) (lf 3408215)) (node (lf 3557072931) (lf 128107668906183) (lf 7584194667) (lf 10201636888))) (node (node (node (lf 110512261243017) (lf 15033171985) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 1531274456545656852) (lf 140754200363224)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 8120606761) (lf 1826911) (lf 3391763)) (node (lf 12684861595) (lf 13624729795) (lf 196819964190758) (lf 3539297)) (node (lf 56628003266595) (lf 120410416455883) (lf 1957999) (lf 14630821978))) (node (node (node (lf 1679533) (lf 109961363914776) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 119311441649815) (lf 8523735103)) (node (node (lf 100615582834835) (lf 139651399532616) (lf 100615582834835) (lf 100615582834835)) (lf 105015911276699) (lf 123710025195727) (lf 3162411)) (node (lf 12819095707) (lf 954873085387358340) (lf 132506789404873) (lf 3285391)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 140203907735783) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 15435874311) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 13893198023) (lf 62129856946225)) (node (node (lf 663569) (lf 131952670539816) (lf 663569) (lf 663569)) (lf 99517749035156) (lf 136903762026697) (lf 141303956250849)) (node (node (lf 7969714099905612644488) (lf 136354072559706) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341791) (lf 1585320401457348688) (lf 3195211)) (node (lf 11208532131) (lf 8486430125394151096454) (lf 130307900334251) (lf 3416479))) (node (node (node (lf 73735) (lf 12214255633) (lf 73735) (lf 73735)) (lf 12685025453) (lf 123709085556937) (lf 9445818464107209818288)) (node (node (lf 46730922074131) (lf 109963377180726) (lf 46730922074131) (lf 46730922074131)) (lf 3691421721) (lf 14899962010) (lf 3227913)) (node (node (lf 120409073901723) (lf 139654620758136) (lf 120409073901723) (lf 120409073901723)) (lf 1144019321196232862) (lf 15504007363) (lf 3539287)) (node (lf 88253503491431971867082756) (lf 119310502109321) (lf 7315742765) (lf 12080685108))) (node (node (node (lf 237585) (lf 15704342545) (lf 237585) (lf 237585)) (lf 12819226795) (lf 14497259668) (lf 876635)) (node (node (lf 6641530511650192507012) (lf 128655343566906) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 991257) (lf 53332690034719) (lf 3522841)) (node (lf 846764701413228692) (lf 1613893) (lf 128108608643239) (lf 3457381)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 69826572574823) (lf 15436128358))) (node (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (lf 12550840499) (lf 118761685827734) (lf 141304358756543)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 855787295844221082) (lf 140202833862871) (lf 3359031)) (node (lf 14966841503) (lf 47833655337027) (lf 128108608430249) (lf 3457393)) (node (lf 92919941079177) (lf 15906480331) (lf 140203907735727) (lf 12080021511)))) (node (node (node (node (lf 1597603) (lf 16107044871) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 1712273) (lf 102266661453876) (lf 1712273) (lf 1712273)) (lf 3691307031) (lf 123709622395033) (lf 3195139)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523341871) (lf 1585320401323032608) (lf 3260753)) (node (lf 12013854883) (lf 1477224663142154308) (lf 131407411765419) (lf 3473791))) (node (node (node (lf 1122439) (lf 13422362641) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 8265082710607389065360) (lf 1851570)) (node (node (lf 46732801155093) (lf 123157516910646) (lf 46732801155093) (lf 46732801155093)) (lf 991287) (lf 53332555817045) (lf 3260685)) (node (lf 981886983952629915) (lf 401441) (lf 1053968771877191842) (lf 3277151)) (node (lf 99517413531813) (lf 7969930299079227113608) (lf 16175177963) (lf 12483338298))) (node (node (node (lf 9887797121271134814212) (lf 16643981329) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040583343) (lf 1761367) (lf 17248919741)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 4228341803) (lf 69825498701903) (lf 3195173)) (node (lf 6375596055) (lf 5704851525) (lf 131407143526599) (lf 3424615)) (node (lf 100617059377319) (lf 129207314768067) (lf 69826572574767) (lf 16107217008))) (node (node (node (lf 1695889) (lf 136349643374616) (lf 1695889) (lf 1695889)) (lf 12282388643) (lf 119311441764553) (lf 140754602934462)) (node (node (lf 7895918115861830975622) (lf 139652204838996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 122610245099727) (lf 3522881)) (node (lf 6509830173) (lf 56630687948871) (lf 136904835670185) (lf 3375481)) (node (lf 128104984289417) (lf 1062963875027697860) (lf 140203773485263) (lf 12482723847)))) (node (node (node (node (lf 172037) (lf 17046683655) (lf 172037) (lf 172037)) (lf 1053944578930204834) (lf 53331750412361) (lf 141303419347177)) (node (node (lf 1234000593027235859) (lf 119858847760436) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015642742935) (lf 8265118743802991411352) (lf 3416479)) (node (node (lf 10404369013426501156891) (lf 131956831289446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 140200551866551) (lf 141302345490593) (lf 3424597)) (node (lf 8338730055520019054755) (lf 119310502125765) (lf 1071986469458493610) (lf 1187845))) (node (node (node (lf 1122313) (lf 14362001425) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1744981) (lf 140754200363224)) (node (node (lf 117108257235091) (lf 136351656640566) (lf 117108257235091) (lf 117108257235091)) (lf 434217) (lf 51133398294557) (lf 3211535)) (node (lf 6241394717) (lf 5033730115) (lf 23891312676) (lf 3440993)) (node (lf 1368103) (lf 8560262142083443753096) (lf 15906726061) (lf 14228168788))) (node (node (node (lf 1286277) (lf 92369177608216) (lf 1286277) (lf 1286277)) (lf 7583703085) (lf 188022327394326) (lf 17181802684)) (node (node (lf 47830836371475) (lf 126457259802696) (lf 47830836371475) (lf 47830836371475)) (lf 103916399648939) (lf 69825364418591) (lf 3162407)) (node (lf 10805829783) (lf 117111478853827) (lf 1044962122311188646) (lf 3391851)) (node (lf 127005338427555) (lf 5167996997) (lf 132507192090855) (lf 17046741118))) (node (node (node (lf 1433759) (lf 102265856147496) (lf 1433759) (lf 1433759)) (lf 6863008549520194945170) (lf 136904298930391) (lf 17249067249)) (node (node (lf 10330320810210796666888) (lf 128657222615126) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107381) (lf 140202699612319) (lf 3227975)) (node (lf 725166411895472272) (lf 118211393167559) (lf 1117020816129196200) (lf 3473785)) (node (lf 1044928033423917192) (lf 5302214727) (lf 9372026984762366017742) (lf 14227767303))))) (node (node (node (node (node (lf 1335429) (lf 14630838362) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 139273) (lf 123156577386536) (lf 139273) (lf 139273)) (lf 103915996881045) (lf 123709622493385) (lf 17249018097)) (node (node (lf 88520954912905) (lf 126458467762266) (lf 88520954912905) (lf 88520954912905)) (lf 851282596235411612) (lf 9371954918370892693662) (lf 3457353)) (node (lf 2617548835) (lf 127008023044291) (lf 131407546245323) (lf 3219847))) (node (node (node (lf 1351813) (lf 11275477032) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 101553310987325458780586000) (lf 141303419314353)) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (lf 855784546461073558) (lf 12765570287955624935450) (lf 3383707)) (node (node (lf 120409073885339) (lf 139653681234026) (lf 120409073885339) (lf 120409073885339)) (lf 860289795624386718) (lf 1153045214564843680) (lf 3424599)) (node (lf 3020234789) (lf 119310502125705) (lf 62129722712141) (lf 11274616837))) (node (node (node (lf 6198790635083801870468) (lf 15033573472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 119311307415701) (lf 1040491)) (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 8120606745) (lf 53332690034775) (lf 3522835)) (node (lf 10805813397) (lf 15235342531) (lf 196819494158374) (lf 3375461)) (node (lf 56628540137507) (lf 129206509478091) (lf 62129856929895) (lf 15033171973))) (node (node (node (lf 918828892453732484) (lf 116558433779736) (lf 918828892453732484) (lf 918828892453732484)) (lf 1080961229026328720) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 105015911211163) (lf 140202833862875) (lf 3195179)) (node (lf 14966579355) (lf 954875284410613892) (lf 132506789404841) (lf 3375473)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 132507192058063) (lf 10201653272)))) (node (node (node (node (lf 1597575) (lf 15436144742) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 14966972619) (lf 62129722499121)) (node (node (lf 1187977) (lf 136350717116456) (lf 1187977) (lf 1187977)) (lf 846776247694688404) (lf 119311307448473) (lf 1157564758855909600)) (node (node (lf 972865490711134356) (lf 139652607492186) (lf 972865490711134356) (lf 972865490711134356)) (lf 8523341883) (lf 1585320401457348640) (lf 3342667)) (node (lf 11476967587) (lf 8486466157489772093574) (lf 130307900137643) (lf 3359103))) (node (node (node (lf 188423) (lf 12215001142) (lf 188423) (lf 188423)) (lf 15906250925) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 46731190509587) (lf 116560447045686) (lf 46731190509587) (lf 46731190509587)) (lf 8120623157) (lf 122060489179290) (lf 3178765)) (node (lf 120409073868947) (lf 1144019320927797406) (lf 15504007331) (lf 3440987)) (node (lf 95119098552483) (lf 128106595131529) (lf 7584194637) (lf 12214255621))) (node (node (node (lf 368657) (lf 15704662122) (lf 368657) (lf 368657)) (lf 16040452267) (lf 118761551593620) (lf 876603)) (node (node (lf 7822122132367603810436) (lf 131953878499386) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120508441) (lf 53332690001999) (lf 3277083)) (node (lf 1302559) (lf 4899512387) (lf 131407277777095) (lf 3506533)) (node (lf 96218610196643) (lf 120410416439491) (lf 62129856897103) (lf 15704342533))) (node (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170915) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 118209782145171) (lf 128657088397396) (lf 118209782145171) (lf 118209782145171)) (lf 855787295844155546) (lf 123710025162911) (lf 3178809)) (node (lf 1318945) (lf 47834058006599) (lf 136905372803273) (lf 3482023)) (node (lf 128104447402149) (lf 14027432133) (lf 140203773485287) (lf 12080701492)))) (node (node (node (node (lf 873787397950718084) (lf 16107233392) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 1396149973036613654) (lf 136904298930329) (lf 3219847)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 141302345490649) (lf 3342673)) (node (lf 15235080355) (lf 1477220814650114056) (lf 129207851638955) (lf 3506559))) (node (node (node (lf 1237127) (lf 13422960712) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (lf 3691323417) (lf 53332555817037) (lf 3293453)) (node (lf 981886983818403986) (lf 1441185969645944864) (lf 7315431461) (lf 3318163)) (node (lf 774711505958748292) (lf 8560226109437932765320) (lf 132507057873101) (lf 13422362629))) (node (node (node (lf 1286289) (lf 16644186232) (lf 1286289) (lf 1286289)) (lf 8781505959783715651750) (lf 188022797295686) (lf 2097388)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 11584834534455803985946) (lf 69825498701855) (lf 3227941)) (node (lf 6375858207) (lf 5704884293) (lf 131407143297191) (lf 3457383)) (node (lf 127005338443943) (lf 981897982156300482) (lf 69826438324327) (lf 16643981317))) (node (node (node (lf 1302663) (lf 139648178307096) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 136903762043093) (lf 1153061708313116862)) (node (node (lf 7896026205551422750854) (lf 119861129461846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094074909) (lf 140202699612375) (lf 3547567)) (node (lf 6509830169) (lf 98530627489893313900199942) (lf 1117024664621465800) (lf 3408249)) (node (lf 792726454291169416) (lf 1695823) (lf 140203773485231) (lf 12483354682)))) (node (node (node (node (lf 303109) (lf 17046757502) (lf 303109) (lf 303109)) (lf 3288703013) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 104465887019174) (lf 9150593986187843240088) (lf 3449251)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866543) (lf 141302345441489) (lf 3473749)) (node (lf 1351717) (lf 128106595147973) (lf 1062978719843958954) (lf 1089553))) (node (node (node (lf 40134926082057) (lf 14362484822) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 186923151433796) (lf 17181909224)) (node (node (lf 99516339626131) (lf 139650191573046) (lf 99516339626131) (lf 99516339626131)) (lf 434201) (lf 53332555767885) (lf 3244303)) (node (lf 6241361941) (lf 13356277955) (lf 195720318058532) (lf 3473761)) (node (lf 56627600613411) (lf 1663051) (lf 16175177933) (lf 14362001413))) (node (node (node (lf 1417349) (lf 98966247473176) (lf 1417349) (lf 1417349)) (lf 7583703081) (lf 1540282755446259734) (lf 1933500)) (node (node (lf 47832446984211) (lf 128656283091016) (lf 47832446984211) (lf 47832446984211)) (lf 103916399648923) (lf 105785658228184424395685918) (lf 3211559)) (node (lf 12819112095) (lf 117111747289283) (lf 1071984270166769830) (lf 3441003)) (node (lf 127005875298467) (lf 5436448837) (lf 140203907735787) (lf 1187847))) (node (node (node (lf 1695903) (lf 109962437656616) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 123709622509721) (lf 17249067233)) (node (node (lf 88520954929301) (lf 131955757547606) (lf 88520954929301) (lf 88520954929301)) (lf 12685107373) (lf 140202699579599) (lf 3342663)) (node (lf 1008894837821505680) (lf 127007486189767) (lf 1117024664621220008) (lf 3506553)) (node (lf 1044931881915957384) (lf 6375989323) (lf 9372026984762366017710) (lf 14228185172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c098807100cd 0x224a497c0250142 0xa24498c2b50582 0x24d6165887a9267) (w 0x113a49bc0c90519 0x7642ae444f8192 0x24ee076846c9273 0x24f6238836b0a8d)) (q (w 0x24fe1a183410b31 0x1ba4a0c6511191 0x1e1c35e49438d7a 0x2516001806f0d2a) (w 0xd2a4a3c1c70392 0xe042344949879e 0x24e631989389297 0x12aa4a6c639122d))) (q (q (w 0x25461e9894f89f6 0x254e2de85bb00cd 0x24424aac7510a85 0xd2c0eb836b0a8e) (w 0x6f40d4834d110e 0x8bc12b853b0a72 0xdac22b49578b46 0x1c2c3c1871092b3)) (q (w 0x160c30883c1084e 0x1a9c34f875b0ed6 0xdc44a687750ef2 0x14b448885c706ea) (w 0x23e4422836b0696 0x1dd431c494d8672 0x1c8c4aec6a712b7 0x23e431b894d08ae)))) (q (q (q (w 0x257e33d8672929b 0x16fc48a894d122e 0x19c00b83db07e6 0x80c103824f0422) (w 0x168c423880b0f92 0xfcc1a5494d863e 0x115c4ab836b00ce 0x1a7439187510e92)) (q (w 0x18e43ba87770d4e 0x227c33d8669122e 0x9e4136865b002e 0x23e44a682eb0c66) (w 0x1f2425584c509ee 0x4bc25288471016 0x191c48c831f024e 0x19ec15a8916929b))) (q (q (w 0x9cc32d88b512af 0xfb4033822905d6 0x211c3e4831f129a 0x25363238919024e) (w 0x245c4b0c67b0ce1 0xbac18e88b5056a 0x5c03382790416 0x12ac1e78411078a)) (q (w 0x1f244a6808309f6 0x4bc09688471016 0x25363238919024e 0x15434887830d5d) (w 0x227a4b2c00312c7 0x25a617e89678582 0x25ae2988533002d 0x25b629883d50b3d))))) (q (q (q (q (w 0x1512348c6910005 0x1a5c358496f8b8e 0x1af635e86b180aa 0x25c62fb85f50105) (w 0x4a448286491232 0x14c42998017025e 0x202c3e4859f0b3a 0xf340334973908e)) (q (w 0x1f24324890505fe 0xb0448b4975908e 0x195c4bcc67b12ef 0x227c48286491232) (w 0x49c4a9497b85fa 0x24644b98649120a 0x95404185f50822 0x594423880b0f92))) (q (q (w 0x192418f891892fb 0xf541e889050106 0x196a4bfc8471016 0x192448c89818cf6) (w 0x9440ce4983920a 0xf4c03380830466 0x25fc00b8983024e 0x25f42cd85a107da)) (q (w 0x25ac42382eb02ca 0x25b24c2c7c91016 0x211c3e4812712a6 0x9e400b898312db) (w 0x260e3e4880b130a 0x9b445a82af113d 0xc84175898584e6 0x192448c8983122e)))) (q (q (q (w 0x25fc2d04987920a 0x25ac4c282eb12fa 0x260c48b87c91016 0xad445a4985930e) (w 0xbac4c4c31d130f 0x24644c2801704f2 0x1f2440589050c92 0x166a4c1c983122e)) (q (w 0x9e4175897d12a6 0x260c093896d002e 0x211c40587c912d6 0x22d44ab865892db) (w 0x192448c831d12a6 0x9ec091890505d6 0x211c3e4896d025e 0x1f244a9897a92af))) (q (q (w 0x25b64ab8145108e 0x168411a83ed00cd 0x254c4b9497b8b36 0x25ec4b8891912ea) (w 0x25b4096812f12d6 0x202c3e48957028a 0xc044ba4957908e 0x9e413d801692d7)) (q (w 0x12c41ea896b05e2 0x202c3e48649120a 0xbfc033496d92ae 0x1f241e589738602) (w 0xc044a94975908e 0x5c4ba859f12fb 0xbbc179827904f6 0x211c40587c90642)))))) (q (q (q (q (q (w 0x25d64b6891912ae 0x25c42cd87c912f9 0x211c4b6891912ea 0x25fc00b49839016) (w 0xbc4177827904f6 0x25d44b885a11306 0x202c3e4896d1232 0x25ca4b6c957108e)) (q (w 0xc8418f8083078e 0x202c3e4896b1232 0x18cc17882f3108e 0x16724b9c95712da) (w 0x1f24190897112fa 0xbc417988471016 0x25cc4ab896d0c66 0x1924258890492db))) (q (q (w 0x25cc4b6891912e3 0xb844b8495792ae 0x6ac4b1496d92ae 0x1a9c4aa49638006) (w 0x25c6353871892ab 0x25ce15482a11169 0x25ca4bac0b10881 0x14ac31a497382d6)) (q (w 0x18d42c9867292ff 0xbf444f89770cf6 0x24644ab82d905ba 0x13ec041459392da) (w 0xaa444f496d89fa 0xbb4139826d116a 0x19b432d49778b26 0x2414324891912ee)))) (q (q (q (w 0x18d24bbc5930962 0x260e32f858d8b1a 0x162433c42e385c6 0x245a171c2e30cbe) (w 0x162633d86791312 0x241432482e31231 0x255c2c989770966 0xba42c9898285c7)) (q (w 0x12aa171c95705c6 0x1c8a2c9c599082e 0x1264320497192e2 0x260e1aa843e92ef) (w 0x14e44c2c6a10e99 0x4bc25649898efa 0xbb40b684ac9317 0xb8c2c7865e931b))) (q (q (w 0x25cc33c498f92ae 0x227c16c82dd0b2a 0x19c1e3808305fa 0x83c3e4898f0602) (w 0x202c4ab821505c6 0x9ec4c64595908e 0xf4c00b8083025e 0x19244b5890507aa)) (q (w 0x85c423880b0f92 0xb8e1718957042a 0x255e19085010cf1 0xb8e17185951231) (w 0x18fa2cac0ab0881 0x1dbc3ab496b8aea 0x38406f894692e7 0x1d243c68776931f))))) (q (q (q (q (w 0x264e33e86709323 0x14bc31a49958bd6 0xc8418f8082932f 0x266e10382ee9333) (w 0x241432f894d0959 0x25a417189130c9a 0x246433a867b122e 0x267617189130c8e)) (q (w 0x195a4cfc2df0959 0x104425549a187da 0x12bc16d865a9347 0x267433589990822) (w 0x193448288471016 0xb8c48986471232 0x269615488b4933b 0xbf444f8253053e))) (q (q (w 0x25b4334866f0cb6 0x211c3268905133a 0x244c32389191016 0xb7c25849a785c6) (w 0x19c32b83ed134e 0x19a432d830105fe 0x241442387c9133a 0x244c32389190c9a)) (q (w 0x171c488499d85c6 0xd142c18561134f 0xf64101824b0c66 0x19541f682ef05da) (w 0xc7c27d899d0b46 0x1d6c405884712da 0x245c31c87750d4e 0x245433d864d120a)))) (q (q (q (w 0x244c32389190cfa 0x197a1dfc3bf05c6 0x245c25883bf12d2 0x25b418f86730cf6) (w 0x1934482899d1016 0x244c3238919108e 0x84417943bf85c6 0xefc4a6865e8eb7)) (q (w 0xb8c489864d120a 0x191c4bc8918877f 0x244c1df82fd113e 0xc7c4ce867305c6) (w 0x2464405884712da 0x244c32689050c8e 0x162433843bf85c6 0x191c48c83bf133a))) (q (q (w 0x19a171c2e31226 0x5a1dfc3ed0452 0x1a0433845898a5e 0x25a612a8082929b) (w 0x15724b6c19f051d 0x16824bcc1d30ad6 0x1054041499d842e 0x10544b449a98bf6)) (q (w 0x26ae23b846a92d3 0x1a0c4d6c4970c81 0x26c61aa853c935f 0xa8a4d9c7910ea1) (w 0x179431749b584d6 0x26e623a846c936f 0x1bf24ddc37508ad 0x1dec3c946fd8ee6))))))) (q (q (q (q (q (q (w 0x100c2a149bd8e4e 0x1c224dfc37508ae 0x1d2429e49c18d46 0x27161c089b89387) (w 0x1df24e3c7730dc1 0x270a4e4c7070ede 0x11c24e1c7770d3a 0x1dec3b549cb89ee)) (q (w 0x26cc3ba49cd8ef2 0x1e443c749cf8a86 0x274e3c6871a93a3 0x1dbc38f49d58e06) (w 0x276622189d78e9a 0x20a351c6a30e41 0x11c2390c5010bda 0x7422149db89f2))) (q (q (w 0x11dc320401d8042 0x277e2f2867293bb 0x12ca4f0c35f0891 0xa824f1c4f507a6) (w 0xbf417649e584d6 0x27a61ea84b093cf 0x1de24f5c5750c85 0xd8422449ed8d3e)) (q (w 0x27c62b7863c93df 0x19a4f9c9b30e71 0x1e343a445c18b82 0x1baa4fbc70313eb) (w 0xdac2a146eb8f1a 0x27ee2b1863c93f3 0x14544fec69f0e79 0x94404149ff8e3a)))) (q (q (q (w 0x19cc39086749403 0x280e4ae878e8e43 0x19c2502c3810ab1 0x282627f8a078bf2) (w 0x282e139831d05d9 0x1512506c1d90ab5 0xdc42a34a0f8b9a 0x284e2e685429423)) (q (w 0x16fc2e04a1586e2 0x8400f853c8b83 0x28664ec89b0942f 0xe3250dc12f05e5) (w 0x1e3439d4a1d867e 0x27fc2224a1f8e36 0x288609784b293ff 0x288e350874d142d))) (q (q (w 0x28963a887910e01 0x150a513c4250a25 0x26cc3a34a2986e2 0x1c744fe850c9457) (w 0x1e443914a2d884a 0x74511871e945f 0x1c9e3bd87269447 0x190a518c5df1299)) (q (w 0x1c8c22b4a33890a 0x288c3dd4a358d4e 0x28de0de82a28f77 0x1d3429e4a398a8e) (w 0x1dda51dc71f0d42 0x131c2874a3d93a6 0x29063be8638947f 0x18e2383c76f0e0d))))) (q (q (q (q (w 0x1ddc31c4a4393da 0x291e38d8a458d3a 0x7441514a498886 0x26464c886389497) (w 0x1562526c47908d9 0x11dc47a4a4f86fe 0x11c44014a519206 0x18ba529c0370076)) (q (w 0x26841eb4a558bd2 0x29660ee855a94af 0x7742ae4a5b8bd2 0x297e0ec81fe94bb) (w 0xd9a530c18d0519 0x1c2a531c34107d6 0x275c21f470b8f06 0x299e1aa853914cb))) (q (q (w 0x115a534c63110a5 0x1a4c3484a6b86e2 0x29b64ec85388d23 0x14e2537c4ab1085) (w 0xd5429c4a719322 0x29d6167882694e7 0x20ba53bc0b50881 0x29ba53cc1ff03b2)) (q (w 0x216a537c4c50996 0x6a44d84a7b8c8e 0x29fe357805494fb 0x10fa540c64f1065) (w 0x16945394a83896a 0x24c33e89b6950b 0x191c42749b7812a 0x2a260de8544950f)))) (q (q (q (w 0x24c04785730401 0x23c2b882009517 0x5dc2894a8d8126 0x208a547c671098a) (w 0xb04166882b126e 0x20ba49bc6730532 0x216c49b8a91856a 0x24de42785c50bae)) (q (w 0x15144aec95d0ea1 0x215c0fb81bd126e 0x20dc1aa883b151a 0x24c04785391516) (w 0x110a49bc749033e 0x168c32b4a8b816a 0x216a49bc937151b 0x213c49b86470cfa))) (q (q (w 0x23c2ba8200926f 0x25543b34a938126 0xdc42128a958c22 0x122441f8847152f) (w 0x20dc1aa883b08ee 0x6f40fb4a939526 0x1a9c3a885451533 0x2a4c42b86390eea)) (q (w 0x67c049808f0a72 0x214c2d285c70e92 0x29ea49bc84f126e 0x2a6e4278a93936e) (w 0x2a6a54ec0db08b9 0x2a7e49b884b0ace 0x2a86049808f0401 0xaec4114aa3833e)))))) (q (q (q (q (q (w 0x29cc41d848b154b 0x1d24551856d106e 0xa5a551c5371096 0x8042a886790612) (w 0x216c049808f03ee 0x211c22d84c509a2 0x1af40374297907e 0x15b4064849a8d7b)) (q (w 0xabc100810b1056 0xa5c06a80db1046 0x67c0498091011e 0x1a9c39186ed0c6e) (w 0xa5e41f86390eea 0x464269831102b1 0xc037817501be 0x1abc34a86bf00aa))) (q (q (w 0x1b8434986970d36 0x172c0e686dd0dbe 0x185c308821f047a 0x20dc1a9834f084a) (w 0x6f40c381fb0ada 0x23c042883f052e 0x67c3ef879d0126 0x1b4429b884b03d2)) (q (w 0x1a7c3b587750d4e 0x2a8c42386390ef2 0x20ec23c8aa48233 0x8042b6883714e6) (w 0x1d240cf8093011e 0xeda0acc5371096 0x254047856d0702 0x8f63c38694839b)))) (q (q (q (w 0x7da08cc1590231 0x214c08c882f03b2 0x213c049808f153e 0x46649b884b033e) (w 0x159c29c85a510a5 0xa5e2d2853882b3 0x56414b8a9310a5 0x212c08c884f0e92)) (q (w 0xd5441d4119926e 0x5662408477106e 0x46442b856b0401 0x24c04789371096) (w 0x19ec32b4119833e 0xd3e1368a808623 0xd3c14482fd1501 0x20ac0cf884f0d27))) (q (q (w 0x46608c88270352 0x79234ac563136d 0x16945344697832e 0x1a6e04a80930b46) (w 0x158c34fc6870c7d 0xa4413880ce8d5f 0x1b4602b87a10512 0x14e236ec3550885)) (q (w 0x16ae2d586df86ae 0x1b861378271002d 0x195a376c5a30cbd 0x175c2a249378d16) (w 0x2916522811894d3 0x1842540c4250c2d 0x2a7e4238a93884a 0x212a551c26b0511))))) (q (q (q (q (w 0x15c42b5885312de 0x23c0fb8201037a 0xbf41474aa58126 0x6a4349882a954f) (w 0x291442b8aa5104e 0x67c08c869d0ea6 0x181c3174119909e 0x1a4e3a3853a8c0f)) (q (w 0x4c05083d90961 0x20cc42182fd019a 0x15c3d0864f0c9a 0x2a96427807500b6) (w 0x2a92352c6a50de9 0x14d431a46f581f2 0x29cc1aa89d8954b 0x2aae33e86569553))) (q (q (w 0x12ca32cc67d0cb1 0x46429d4aad87b2 0x2ac60bb8a26955f 0x14ea559ca7b109d) (w 0x110438f86a10e9a 0x2ade0ef855c956b 0x215a55cc1df0ac1 0x2acc4c08abb859a)) (q (w 0x264429d46f58dea 0x23c15d8a78957b 0x2aac53d4a798126 0x14ec2d185a510a6) (w 0x18e43bb869d0e92 0x2afe24888570e93 0x215c42781190e91 0x2b064c889b08e93)))) (q (q (q (w 0x126441b83551431 0x208c55f883b0e92 0x46442780ab0dea 0x1d26343869a8deb) (w 0x131455fc5c50ce1 0x1c8c3a884570a86 0x2aaa561c3710d02 0x1a9c3a3853b0b46)) (q (w 0x18fc2b1884b1586 0x213c53d81190d02 0x170c1888a7a958b 0x213c02d8059158a) (w 0x17142a14ac7906e 0x26dc317884b1593 0xedc1b586570b86 0x1d4438f8443069a))) (q (q (w 0x1d1c3a686a70d42 0x16c02c869b0a76 0x213c04a8093011e 0x2b1c246883b0232) (w 0x1a6e559867b1566 0x15bc350c5c30cad 0x164563869b0c76 0x131c286469b80b6)) (q (w 0x1a82563c4250e9b 0x1a8631d805b00b2 0x158c41b8ac31095 0x1d1c35386a10ade) (w 0x15bc56288368d43 0x1a8429d85a510a6 0x213c53d8119109e 0x2b0e12f86128d43)))))))) (q (q (q (q (q (q (q (w 0x1d262d2874910a5 0xd0c415834f0c69 0x20ec4118367016a 0x20dc2468499076e) (w 0x17142a1836b06e2 0x1a044db862f1096 0x24c047805b0f42 0x1d44559869b012a)) (q (w 0x1d2429d87470d4e 0xd3e42781190d42 0x116a350c5b50c59 0x116a3a4c6a70e46) (w 0x261453949b781b6 0x2b2e2d28ac58efa 0x1dd2566c2cd1045 0x4544114acf945e))) (q (q (w 0x2b4e33d864095a3 0x1a7439d81770a1d 0x2b5605a84410e36 0x1c8c35387390a1d) (w 0x1a9e06d817708b6 0x1de2391c1a90a79 0x44c411477993fa 0x27f6048808f059a)) (q (w 0x1f8c3d0852d0b11 0xe441b383b68b13 0x1d43f1805b0f42 0x10fa56bc095011e) (w 0xd544b8c45712e2 0x4c29a4ad986e2 0x3b40894adb8022 0x2b7e295859895bb)))) (q (q (q (w 0x1e4c570c77b0ea9 0x2b96212850c95c7 0x190a573c1c30a89 0x1de431c4ae98902) (w 0x14e2575cae50ef3 0x1c6c4c14aed8b46 0x1c6e39d869d8d3a 0x192c4194aef95ca)) (q (w 0x1a1c2b1862e95e3 0x1902579c0950126 0x6a429d4af5890a 0x2be656d863495ef) (w 0x44a57dc0ed1499 0x20bc41180ed08f2 0x24404782b5059a 0x2b261b58ac895fb))) (q (q (w 0x150a4cec5331339 0x32408a4aff8b8e 0x2c0e13682ec9603 0x1e3c3c8c7910ecd) (w 0x2c1651787388f1f 0x117a583c0d508b5 0x12445804b0981aa 0x14ea585c091011e)) (q (w 0x29165228b0d8b4a 0x20da587c34d0a71 0x30c0794b11876a 0x2c4e03887e30192) (w 0x208a3a0c7430e81 0xad442b4b158566 0xb3c53c8826962f 0x2c66324885a94f3))))) (q (q (q (q (w 0x2c6e21281770a29 0x1ca43b787570a85 0x2c761b8875788ae 0x1ba4e7c9cf0c71) (w 0x291442746bf8d7e 0x18e434e8776948b 0x213c08c8b0c8d3b 0x2c861388634963f)) (q (w 0x28f631c8a3d087d 0x2c8e1b884250729 0x208a592c76f0ed9 0x15d41dd4b27821a) (w 0xbf41934b29904e 0xd1c13e86349657 0x2cb61c68013002a 0xeec1de835d0721))) (q (q (w 0x25404787e300ea 0x2cc64b98728965f 0x2cce33e85e50ce1 0x20ba57ecafd10ad) (w 0x284c4254b358576 0x10941aa8394966f 0x11161aa84449673 0x19c259dc5c50c21)) (q (w 0x29c0984b3d8bde 0x212c295884e967f 0xbca5a0c5cd0b92 0xa6c31a4b438b2e) (w 0x2d161b589ce8537 0x12ca382c77b0e09 0x192c42d45978b2e 0x2d264fb8538968f)))) (q (q (q (w 0x29ea5a5c2fd0515 0x1dec3a54b4d8cf6 0x2d3e13986348e97 0x1c724ebc9d70a71) (w 0x1f8c370471d8ef6 0x2d1c41946e18f42 0x2d4613982a6968f 0x2c425a9c26b0515)) (q (w 0x254047836b06e2 0x2d5612f86169623 0x10fa5abc5b10a75 0xdc41aa839513aa) (w 0xc7415349d5884a 0x28ee51d843e96b3 0x2d6e012802908a1 0x2d76012814b0b81))) (q (q (w 0x2d7e2a18a2b0a71 0x2d86486848d11b1 0x2d7a5b1c34107b1 0x1e0c35d4b5f86e2) (w 0x2d9632788ca8d77 0x11c25b3c1450961 0x5a42384b2d965a 0x2dae40d808296d3)) (q (w 0x19d25b6c64f11f9 0x2dc61928b6f8a02 0x2dbe041899916dd 0xc745b9c2a9105d) (w 0x18fa5bac6810ce6 0x20ac5ba8b778c32 0x1a0432d8aab05fa 0x2de63408b7696eb)))))) (q (q (q (q (q (w 0x9ac15186970c69 0x1f8c320832708c6 0x15c4183807300e2 0x19c43398af30c5e) (w 0x2aac32d8b7516f2 0x15c02c8093012a 0x187c32b46978d02 0x2dd623b844c95e7)) (q (w 0x2de6442864d1115 0x91c31685b5057a 0xaf43f54b7b864e 0x2bcc5bd83230106) (w 0x13fc28084f70ae2 0x1a0434b86730ce2 0x18bc2df843496f7 0x2dec31f4b7d8c52))) (q (q (w 0x15c431f4b7b8d02 0x2aaa5c0c68116ff 0x1a045bd8b7796ee 0x6a41aa8a3a9707) (w 0x27c624089f0970b 0x2e1e403864d1025 0x2dba5c4c4ff1329 0xc7c3394b6f970e)) (q (w 0x2dbc5c5c5ed170f 0x2e2434086971706 0x16740078a5696df 0x19cc5bd82d91332) (w 0x1a042da85df0cb2 0x280216ccb890d2e 0x11842af86598072 0x27ec2b186730a02)))) (q (q (q (w 0x1a5c34085e51666 0xb645b74a019712 0xc940b48b2c85b3 0x294c4cc85ed0106) (w 0xb6427b86750ce2 0x27c434b845504fe 0xb665008b890d02 0x20c4ccc1650959)) (q (w 0x19d43388a530bda 0x1a5c340845509ee 0x1d642a14a019712 0x2182384c7090e86) (w 0x2dda529c2c90562 0x193c4604a578d02 0x140452b8670965b 0x1a5c3408b890106))) (q (q (w 0x228c327889494af 0x2dde2da8b7896df 0x2dda5bcc6511211 0x2df4579862d0562) (w 0x17b4123867109da 0x27c45c48a0114ae 0x21f25bbc6810d2e 0x19344594b7b8562)) (q (w 0x18b42da8b771172 0x19c42768b7d15e6 0x295c2f682470646 0x1a5c4f88b891402) (w 0x13b45be85710d02 0x295c2f682470ce2 0x2e2434089f10d2e 0x2e2434b86810e42))))) (q (q (q (q (w 0x2dfc15887ea8c5b 0x1fbc4da87f30d02 0x18b401b803905b2 0x10d61f8843485b3) (w 0xa34144814b019d 0x1a5e0b6832c8c5b 0x1c860318065060d 0x2ada4f8c31b12d1)) (q (w 0x1f41944a018a5e 0x268403343298656 0x12b42558235028a 0x170a52bc65b0657) (w 0xa9a55bc06300c2 0x76414f4af383be 0x1bc35d86a896ef 0xbac0a2897a96fb))) (q (q (w 0x1d243ba497b85e6 0x2e0e268845a8e93 0x18443a8c7910ea1 0x2e264ae85468f23) (w 0x96454c4b8d86e2 0x2e4627b8678971f 0xbaa5c9c37908d1 0x85c1754b9584da)) (q (w 0x15d42408644972f 0x2e6e3a486389733 0x26da5cec4990c85 0x126408949bd937a) (w 0x64c1754b9f808a 0x1140854ba1832a 0x2e960c781b89747 0x2e9e050814301a1)))) (q (q (q (w 0x19162ba84990c89 0xa5d4c5a511dd 0x131458e423d847a 0x1cfa5d5c6750b8a) (w 0x150a3b6c76d0ede 0x1d561b8877b0eaa 0x1ade02a87370d6d 0x19d23b7c16f0a29)) (q (w 0x8a410d477b898a 0x1aee35d806e975b 0x19a5d7c20f05d5 0x23ba2dcc5b70b72) (w 0x59c1764bb18c8e 0x1d763c6875c9767 0x12c25dac27b05d9 0x11408a4bb78b1e))) (q (q (w 0xe0423d83b29773 0x2ef602283ba9777 0x16625dfc52b0ac1 0x2f061e9852b0be2) (w 0x2dda5e1c3d30955 0x88c1334bc584e6 0x6c40da821a8447 0x2f2623e8640978f)) (q (w 0x2d8a531c02914c5 0x945d34b6387d6 0x6de01381b6974f 0xda20dcc0270371) (w 0xa41b143698052 0xd9e014836686c7 0x79a0f2c03903c9 0x2440bf41e78072))))))) (q (q (q (q (q (q (w 0x6ee01381ba82ff 0x34a133c09304cd 0xdc07b40d3804a 0x78e01c81e281ef) (w 0x3ca07ac03701e9 0xec4b440f3806e 0x12601a804892d3 0x11a0c1c0910305)) (q (w 0x2440c04047806a 0x5f6048817c8303 0x342134c09304d1 0x9406740d1804a) (w 0x33601280cc819f 0x10e221bc095086d 0xd40254439812a 0xd9601483648097))) (q (q (w 0xe3a1c6c03b0719 0xec1c5438f8076 0xe4601d83908717 0x287221dc0950875) (w 0x25421a4a1d8076 0x88e0498222886b 0x10a5d2c2251749 0x6c02040438036)) (q (w 0x25e629789788083 0xd62213c08d084d 0xcc1bb43598042 0x72e01881ca86ef) (w 0x6b2071c02f01c5 0xec4d441ad803e 0x29762978a5c9353 0x279a52dc52f14b5)))) (q (q (q (w 0x9d457949e784da 0x27c601d89f095e7 0x29825e5c5c71451 0x29c57c4a6184ea) (w 0x251e018894695f3 0xa4c7c02f131d 0x1ad402a40038d32 0x1ace35980548d33)) (q (w 0x1ba02ac6b900a9 0x1b0c03746b58d82 0x1ae6363809c80df 0x62a04ec6c50139) (w 0x1e2c329418b8da6 0x1b0e3c286528d83 0x1caa329c7890ca5 0x1bdc36646c58e86))) (q (q (w 0x1ae637b86b88d8f 0x272366c78d0de1 0x1e340c5409d8f1a 0x1b263c186c88317) (w 0x1b52369c7830dc9 0x1e1c37346d58f0e 0x1b9e3c3870c8dcb 0x1ab2361c7870d85)) (q (w 0x1dcc36546ad8ee6 0x1b5e3b986d68d97 0x1c52001c7730005 0x1d9434c46f18eca) (w 0x1ad63b286b48d33 0x1b6a037c73700dd 0x1bcc02a46db8de6 0xde01b801680ab))))) (q (q (q (q (w 0x5a03dc07b002d 0xac00b46f38f32 0xd601a80168057 0x5a01cc039002d) (w 0x1dc00b403b8076 0x1e603c801680ef 0x5a37bc7e1002d 0x201c00b470d8fc6)) (q (w 0x1cae3fb80168e2b 0x5a39bc7eb002d 0x1f9c00b4743901e 0x1dce3f780168ecb) (w 0x5a3c1c7fb002d 0x207c00b47859026 0x1e2640d80168f0f 0x5a3c5c80b002d))) (q (q (w 0x1ffc00b478d8fe6 0x1f8640180168f33 0x20a00bc817002d 0x34041400b8016) (w 0x3e0078082801b 0x102021c02d0085 0x21c0214041805a 0x10604380408087)) (q (w 0x11a024c0230091 0x8c02540478046 0x20e12182228097 0x1bca111c0271749) (w 0x1e6c01540198032 0xd601180348057 0x1c32379c79f0ded 0x1f1438a46f78f42)))) (q (q (q (w 0x1c563da872a8e1b 0x1d0a395c7a90e6d 0x1e943b247378f9a 0x1d963d687728e87) (w 0x1e123b9c7b90f05 0x1f743c347838fa2 0x1e1e3ec87888f0b 0x1e323c4c7c90f15)) (q (w 0x1ef43cc478b8f62 0x1e663e087e08f1b 0x185a00bc7d5002d 0x1682288c5110eda) (w 0xd2a3cdc5990452 0x9dc3b9479f87aa 0x190a3d0c8ad04ea 0x1f1624687bd8ad2))) (q (q (w 0xa2c3e6c231036d 0x1f8606187d1851a 0x1f8e01d80390ac1 0x1f823f3c0630261) (w 0xa823f0c01104e2 0xacc42e47eb81de 0x12a3f7ca5310f6 0x9bc0db404b811e)) (q (w 0xa223f9c28b0522 0x1fde13786350322 0x15623fdc9a71225 0x5ac07b47ff8a5a) (w 0x201e0b580f49007 0x1662405c5310c69 0x141a407c61b0c3a 0x18d2409c07b00ee)))))) (q (q (q (q (q (w 0x206e299881784de 0x207e01380250519 0x18144d3c07d0a0d 0xfc1cc4a53882e) (w 0x59c0984ba5884a 0x2f3e2098390979b 0x11b25e8c4090875 0x8625e9c03b006e)) (q (w 0x103c5eac5a10f36 0x16e42cc4bd78102 0x85c2dc859a97b3 0x2f6e0ee85608b73) (w 0x21725eec1670265 0x21825efc2bb0572 0xb3e5ef887b059e 0x2f7e211841f0d79))) (q (q (w 0xeea5f0c21712f5 0x3a204c4090826 0x16725f1c4ff0a02 0x131c4874be58412) (w 0x23da5f3c9191206 0x23e25f4c4cb09a2 0x2f9c5f4890509b2 0x192c32488c697cf)) (q (w 0x21e4157887a97d3 0xae4162889297d7 0xb0443c4beb97d6 0x226a5f7c2cb17db) (w 0x10fa5f8c89d098e 0x243a5f9c4bf06ae 0x2fde3258bf58ca2 0x3c005800d0e19)))) (q (q (q (w 0x22428948439086 0x15a431e4bf9811a 0x2ff6212839897f7 0xa825ffc4910c81) (w 0x97c5404c018c66 0x30165828ae49807 0x10fa603ca350ee9 0x109446f4c09943e)) (q (w 0x3b41504c0b9246 0x1086210850c981b 0x3b42354c0f896e 0x1af2609c4791823) (w 0x18f260ac849101a 0x1543b14c1788ee 0x12fc21045b38b66 0x130425f86b08843))) (q (q (w 0x19c1a08b668ec7 0x114424683f306c6 0x2d9e11a8b5b089a 0x268425880a11799) (w 0x295c5b3814b00ce 0x196c32b823516b6 0x2d6e2078b6294af 0xcae32d832b0cad)) (q (w 0x18425b3c1a90a7d 0xe6a60cc5af0846 0x2c01c4c1b807e 0xaf44484c1d801e) (w 0x166a610c64b183f 0x2fea611c533041a 0xd5429f4c258932 0x9d413b87848a7f))))) (q (q (q (q (w 0x30a61618876984f 0x2462615c1930431 0xd541cb4c2d8c96 0x30c61b58394985f) (w 0x30ce45185c91149 0x30d645285cd1141 0x22a261bc3570d79 0x30866108c398c96)) (q (w 0x116a61dc4851821 0x1074289409b8136 0x26604c845a883b 0x1caa61ec00d0f0d) (w 0x343b24c3f801a 0x3106415800b001e 0x20d2621c0410731 0x2ff43fc4c458732))) (q (q (w 0x3325fec033005a 0xa7a623c1430142 0x7842b04c4983b6 0x144c1f0850e9897) (w 0x313e0b384b0989b 0x18d2628cc470961 0x315613a8c538a66 0x1094572813d0a25)) (q (w 0x315e13b8634827b 0x130462cc0b70881 0x313e62784aa98b7 0xd8a62ec40d07b1) (w 0x184a62fc33f073e 0x2f342584c618b62 0x252e240894a98c7 0x319607684850225)))) (q (q (q (w 0x5fa3dec4990f79 0x319e0888113028e 0x117c394870717f9 0x31ae517870098d3) (w 0x20f25efc08d17bd 0xfac2584c6d9826 0x31c623c844c98df 0x115a23ac4750891)) (q (w 0xf94308436d86da 0x54428a43e58846 0x31ac1ca4c738a1a 0x31d635686b298d7) (w 0x114263bc3710729 0xfac1b14c79988e 0x112463ec34118f7 0x6fe0df854498ff))) (q (q (w 0x10fa624c2751891 0x16bc5b344bb8976 0x15438b4c8186ae 0xbc22e4c83884e) (w 0x2542944c858066 0x2542934c878122 0x22c30a4c898122 0x2c943084c8b811a)) (q (w 0x13bc2758c1c991b 0x32463888426991f 0xc1a586c1a91619 0xe6c41a4c93846a) (w 0x287264ac08d010e 0x114a64bc46d0826 0x156a64cc0250052 0x3c01b4c9b8bba))))))))) (q (q (q (q (q (q (q (q (w 0x18cc5ea4c9d801a 0x327e0ec81fc97ab 0x3286296852f0f05 0x19e2651c16301e5) (w 0x258a652c4ff0bf2 0x2c3c44963834a 0x2322653c847001a 0xb8c4a04ca985c6)) (q (w 0x32ae18e82ea9283 0xa7c04f831b01e9 0x5840be4cad936a 0x1da2657c5210a52) (w 0x32ce5618cb193ea 0x2c0c178824d1759 0x8fc0c48204975b 0x8fe0ad85228313))) (q (q (w 0x32d6176822705e5 0x14a265bc22905e1 0xcfc1c84cb98866 0x32f609384b09977) (w 0xbfc18083f300cd 0x295c32d8cbf8cae 0x330e32689269983 0x3316181830500cd)) (q (w 0x25161b983751289 0x151a512ca250731 0xa2a663c45d1662 0x6ac29d4cc98192) (w 0x5a40af810a9997 0x258433a8255064e 0x333e0b0817e999b 0x12144018cd18216)))) (q (q (q (w 0x8c00289af199a 0x333633d8641004a 0x5f428c815f0ce9 0xacc3d841838306) (w 0x334e13687148a33 0x1466685190e85 0x146602e8009000e 0x146413682a90ec9)) (q (w 0x2400380050f62 0x9ac13983068a33 0x17433d865b0a32 0x103c258451980be) (w 0x33562f88bd4999b 0x9cc3dac64b0f69 0x1ec266bc5190fba 0x335e66b87b18552))) (q (q (w 0x1d923dac26d0f69 0x1c00287b519ae 0x146628c87dd0012 0x1ed61ab835112c9) (w 0x19ca14cc2990ac1 0x9ac3d64cd78bde 0x19243864cd98f16 0x30166028a6a99b7)) (q (w 0x2aa266ec2c30ec9 0x18ec2914cdf816a 0x9141334ce18a4e 0x8c01381fd0402) (w 0x1c141cd4ce380be 0x339e0b7810a99cb 0x1452674c4f11329 0x8542cd4ceb82e6))))) (q (q (q (q (w 0xb0415a8cd899db 0x1c00285190f0e 0x88435e45198012 0x5544a14cd98482) (w 0xb7410c41558d62 0x33c6241846a99df 0x33ce1ef83e1087d 0x199a67ac67f0ce1)) (q (w 0x1d9267bc5d309b6 0x38422d4cf98582 0x33f61ba854299f7 0x117219ec33d0781) (w 0xf841ca4cff959e 0x78c2b0435386a6 0x3406267841c87c3 0x3da681c56b0c85))) (q (q (w 0x2b3c535415d82ba 0x136c1b78456959f 0x341e10d82f09a0b 0x342610a831f05e5) (w 0x102685c255065d 0x8541794d0d98ea 0x34460eb855e9a1f 0x1852689c31f05d5)) (q (w 0x345e12f8d15884a 0x207a68cc3e7087d 0x1ec43d68d1b8a32 0x1eb614687ac8f63) (w 0x19e268ec25103c9 0x186c33a4d1f863a 0x91c1334d218cf2 0x17d427d86789a47)))) (q (q (q (w 0x1eb616087ac9a4b 0x7645bb8d2303ed 0x3b423f846c9a4f 0x9401387ac9a53) (w 0x15ac64f47ad8a32 0x1ec40118027193f 0xa0614084429a57 0xd544d8881f0eca)) (q (w 0x27d428c85750f72 0x24002800713a6 0x1dee3bd845a8f73 0x3b440fc2bf0e85) (w 0x140048d1b0eca 0x1ec428c82a1000e 0x1dec3408ce29a5b 0xa8406a8d2d0f82))) (q (q (w 0xee23bdc5190f62 0xdac1b887730926 0x145c1845d0f92 0xa40118009000e) (w 0xf4c2f085988053 0x1ee434f8ce28f93 0x1caa3dcc7ad0fb2 0x346c3b287b9057a)) (q (w 0x1ee600380050012 0x57c671c49702fd 0x34b614e810b0222 0x1f04697c371198d) (w 0xa7c06a80ed037a 0x34c63d885190542 0x7dc0fe85711a45 0x9e02f8023004e)))))) (q (q (q (q (q (w 0xa740858ce30221 0x940118325004e 0x1dca02fc7b100ba 0x17c3bd8d310aea) (w 0x1ea43d28d2b0e6e 0x346c3b282bd057e 0x1400487ad0fb2 0x17e3dc8725000e)) (q (w 0xa450785710fa9 0xaf43d48d2b0e6e 0x35407681bd0f82 0x1ec428c82a1053e) (w 0x140048d1b0eca 0x34b40134029800e 0x9401182bd0f52 0x346c3b287b100ba))) (q (q (w 0xa400380050012 0x1d4c39287ad0fb2 0x207c02f87dd0f72 0x1c0028d1b0eca) (w 0x124464c40238012 0x1468d8765103e 0x33e2012c009000e 0x1e3401287871a36)) (q (w 0x2400380050046 0x1e263845a800b 0x1902004c67d0ce9 0x9624480238d06) (w 0x116a013ca8d0a71 0x106c1db402989b2 0x17e129867280bb 0x26c228cc0f1054d)))) (q (q (q (w 0xe34238477b93ea 0x1ea627c846a8f4b 0xdc43d6c4c708ad 0xd544ec8a7c8f63) (w 0x1f060b180f48f73 0x19ca3eac9f514e5 0xfec21347d98cfa 0x1f7633e89de87f7)) (q (w 0x207e29585f319d9 0x2fea3dcc0b50f71 0x6844b249d98926 0xd444b141a1834e) (w 0x19fc32b496386ae 0x277e268850c92cb 0x137626e83170ccd 0x1c5264cc6470f05))) (q (q (w 0x15d424e4ce38c96 0x1e141368ce29a37 0x50c4f38ce29a57 0x1e141978d2b0516) (w 0x254c182807700f2 0xdc01c89b50dee 0x194438a4ce3800a 0xc144c08ce29a57)) (q (w 0x338e00286f712a6 0x1e1c13582b50f15 0x3143a14d2d99c6 0x1e1c69682cd0516) (w 0x1bdc4a9830519c6 0x17bc2b04ce3800a 0x19243c24d2d8a56 0x336e66d87849a63))))) (q (q (q (q (w 0x267c699c1450261 0xb343a14d35895a 0x34d42838a4d1a6f 0x2aac343878719b6) (w 0x1ec49b86570cbe 0x1403b80370076 0x34ee23b8bd29a73 0x1dc03d868f0a0e)) (q (w 0xa1467c4d3d800a 0x350667c87869a7f 0xc0425883eb00cd 0x350e00282ff05be) (w 0x331418283eb18c5 0x34fc2288d431a82 0x1bdc69e867b0f0e 0x197c69a86571a72))) (q (q (w 0x1132631c00500ee 0x145c3c38d3d9a7e 0x1dc69a8c630d12 0x318e00286570cbe) (w 0x33ba69ac22d04cd 0xfac1eb4cef844e 0x167c14b87829a83 0x18e43bb89f51a82)) (q (w 0x1e1c69f8451069a 0x34e400b863300f6 0x1e432f8cef18c6 0x19ec6984d39800a) (w 0x195c631870d1a72 0x34c60028d3a98c7 0x123c69cc2850199 0x2adc1b0844908a2)))) (q (q (q (w 0x1caa69dc2350b86 0x114415e83ab03f6 0x6e469a814b1a7a 0x34ec67189530eca) (w 0xd437b865b046a 0x1824631803900f2 0xb1c3a14d3d800a 0x338c3b2848f1a7f)) (q (w 0x27d429c4d4198c6 0x11340638d3e9a87 0x338c4a987651a82 0x34fe0028c630dee) (w 0x9b46a0c48f0199 0xd3438a844908a2 0x1ddc4fa85390c9e 0x34fc3c18ab70c72))) (q (q (w 0x34fe3048c630b46 0x1c3425583ed07b1 0x1403d87830c9a 0x12b433f8cda9a8b) (w 0x31c0a1865b0942 0xec23886370296 0x11442248005006e 0x35144a985bb06c6)) (q (w 0x1463186f71a7e 0x34fe212878899b7 0x1a2428d8cdb0f0d 0x1ec31080170872) (w 0x1caa28dc00518c6 0x18e43c385750592 0xeec29c89850efa 0x52c3a1865b0a36))))))) (q (q (q (q (q (q (w 0x168c01d8035018e 0xfcc1b1834d089a 0x35160028c630892 0x44c3258cd30199) (w 0x19ec344817f0f0a 0x1403b8037006a 0x1e1c4c8829699a7 0x34ec3c1865b19a6)) (q (w 0x35142e08953002e 0x11241a683f306c6 0x1463186f7089a 0x15dc2478d3699a7) (w 0x115440986690fc6 0x5c66d85170c66 0x334c3c38c630c3a 0x2cec2b04d45800a))) (q (q (w 0x26e43b98577084a 0x145c3c48d450f32 0x5c3be8cdb164a 0xdc01d861d0c72) (w 0x318c2d186330072 0x26e6002878719a6 0x171459dcc8d0ef9 0x15dc21285610c72)) (q (w 0x18cc01c803b002e 0x323600287730f0e 0x16fc5ae836308a1 0x351e1f983629a8b) (w 0x34e6228814b1a71 0x32343c4848b1a8e 0x318c2d186f71a8a 0x32364dc865b19a6)))) (q (q (q (w 0x2d740a589531a75 0x196c64683ab08a2 0x334c63186f71372 0x34e432d49b9800a) (w 0x1234248863b1a8e 0x26e66698c631372 0x1e1c4aec95d1795 0x1e0c52684910f32)) (q (w 0xa1400b8953019a 0xdc37b8d450296 0x26e42ae873719a6 0x1dcc01c803b0c66) (w 0x146318d4708a2 0x145c69f8610949b 0x5c3c18cdb0b8e 0x168c37b85c112a6))) (q (q (w 0x1df4592877318c6 0x334c526865b0c72 0x18cc4dc855d0e6e 0x323600280390076) (w 0x1cac0fd862304cd 0x184065876515ee 0x27d429d819f191a 0x1e401a86390eee)) (q (w 0x114401c89b90b46 0x293432d8c631a8e 0x27cc28941fb800a 0x10940bb84d11426) (w 0x1e2400b878506e2 0x1a1c33d87990e86 0x1e1c69884910912 0x1dcc526865b03f6))))) (q (q (q (q (w 0x26e42ae873719a6 0x1401c803b0c66 0xedc1f8851a83f7 0x18e43bb89f5161e) (w 0x318c2d180351a7a 0x334c0fd848d0f0e 0x146e002803b1372 0xedc5ae86210cb5)) (q (w 0x1ddc4fa8b0f08a2 0x1e1c28d80170c72 0x334c4dc81fb091a 0xd437b8c630b46) (w 0x25f20fdc0050076 0x144a9451b800a 0x19e00280668c43 0x17021dfc005077d))) (q (q (w 0x1431645c1800a 0x18b6002897a8c47 0xea3f1c0050fc5 0x145e9403b800a) (w 0xe6002803892a7 0xda03dc00500f5 0x1403b4037800a 0x25ee0028bd880ef)) (q (w 0x1e2409c0051025 0x145f04079800a 0x16e600285b892fb 0xcaa4dcc0051839) (w 0x1464e432b800a 0x29360028c8e93e7 0x32fa587c0051989 0x146604bd3800a)))) (q (q (q (w 0x1af612e86bc800b 0x2f66049808f03ed 0xd5441d8025153d 0x2b844fa876b0a72) (w 0x168c2e285450ea6 0x30c554883a953f 0x2ac31a85310dee 0x2cac0e8826b051a)) (q (w 0x2f862d1807300e2 0x16402b831d060d 0x79c0ca8c52983b 0x1cc3398be1183a) (w 0x7bc2b58575106e 0x16402d85c30cb6 0x214c54f863b0ae2 0x212c2ba88370ae2))) (q (q (w 0x224a54fc1bd0ad6 0x228a5f0c8790562 0x52c0664c1d8b8e 0x5d4260850e98c7) (w 0x108c25f89de991b 0x3c0058742991f 0x110264ec823001a 0x2dc6468cbf943e)) (q (w 0x331666684ac9983 0x333606180cb0265 0x34005800f0f15 0x75c2ad4cd3905e) (w 0x196a69cc56719b7 0x170269dc621060a 0x34f632d86570602 0x112269fc26d1991)))))) (q (q (q (q (q (w 0x4ac2564d4588ee 0x9ec3c54d4989f2 0x8d40334d4b84f2 0xbe417d80669a9b) (w 0x353e136828905f7 0xa34144814b1a99 0x354610b859e9a9b 0x354e1518d1d0541)) (q (w 0x2e5263dc93f18f5 0x1b8c0e54b9585fa 0x13741ba831500de 0x283c50981e90cce) (w 0x214c2bc84c50b9a 0x244042868b0a46 0x25cc2a087df012a 0x61c3ba89d10efa))) (q (q (w 0x20dc1a683bb0a7a 0xdac1b88b110626 0x17345078a130cce 0x1a2c2918853098a) (w 0x27d404a8091011e 0x27443be89730eee 0x32ec1de4d558eea 0x18dc6aa4d578776)) (q (w 0x3242264d558c72 0x356e32488429ab3 0x10fc25a84ab1085 0x115c588834d14c6) (w 0x1cc03880751076 0x24bc17e8c469abb 0x16402d865f095a 0x14e42d186491086)))) (q (q (q (w 0x27d4039807100ea 0x24be07c86390eee 0x24bc1a68b1108ad 0x211c2838d5d089a) (w 0x198422a807100ea 0x1dd4517877713a6 0x3554643492f8c72 0x2e6c06a81129aab)) (q (w 0x244047892f1046 0x355442384d11aaa 0x7fc1628826925f 0x32437b81df1882) (w 0x44c08a809f01ee 0x1c403a8a791046 0x24c048808f00e6 0x1344291884694f3))) (q (q (w 0x355604a8091098a 0xef419f8a7906cd 0x254047805b0776 0x3576497884b08aa) (w 0x14f40d48b211055 0x15840ef8d5f8dee 0x357a6b0c52b0b8a 0x3584333830915e6)) (q (w 0x209c1a6835d073e 0x191c427852b0ada 0x14f42d781a09abf 0x110c19c813f0a72) (w 0x357c41d8367087e 0x20bc4ac83b5069a 0x1e7402d80db01ae 0x1f7c04a808f010a))))) (q (q (q (q (w 0x214c2b688271aaa 0x35e06a884b0aca 0x20ec06487231881 0x1cc03880750886) (w 0x25641da47238156 0x208c0868723069a 0x254048808f01ae 0x212c2b688271aaa)) (q (w 0x1ddc4e989f501aa 0x18e43ba8a2f13a2 0x28bc22d892f1aba 0x35e6aa86390eea) (w 0x3da391cd551735 0x256608a8113013e 0x110c05580b5164d 0x197a593c091011e))) (q (q (w 0x12c42cf8d5d85c2 0xd8c29c83410b46 0x20cc4278449069a 0x192432586471086) (w 0x1cc038807500b6 0x212c2958a869abf 0x67c553492f925e 0x9ac32589b11066)) (q (w 0x43441180db105e 0x110c59380ab1056 0x354048808f06aa 0x2a1c6af883a950f) (w 0x18e43bb89f513a6 0x24bc39180d7106e 0x1c8e5178d0481af 0x24be048808f0225)))) (q (q (q (w 0x244047807112b1 0x20fc2768c88950f 0x2c9e1a18d4689db 0x115c29c89f50e49) (w 0x20ec41b837106aa 0x13b6244849309da 0x14e2644c34306c5 0x357e3088d059962)) (q (w 0x12c26b0c42506aa 0x2c544174d63825e 0x20fc23680ef01ce 0x12c2588c36b1622) (w 0xc24421812f1686 0x1c403a86670c92 0x14c437b863300e6 0x262c4214d658a66))) (q (q (w 0x20cc6b284c50996 0x284c4b987950c96 0x1bdc1b38b411622 0x14c4423885b1096) (w 0x1a2433d852b0a66 0x1d402d85a5109e 0x10f4320807300e2 0x14cc05286f69623)) (q (w 0xd1c42183d9095a 0x11a423584cb14de 0x3554291883f108e 0x1c403a805b098a) (w 0x29be04a809100e6 0x213c3258d651065 0x2cda6aacb410c8e 0xef41da854b06d6)))))))) (q (q (q (q (q (q (q (w 0xd9a59bc095011e 0x1e546aa4d678686 0x2cde5378b3712e6 0x2cdc6b4c67b10b5) (w 0x16c21e8d670c82 0x35842e68d68966f 0x35ac34488469ad7 0x35b66aa885a9ad7)) (q (w 0x2442918683098a 0x14e43a389d1012a 0x2c4459b883706aa 0x2d046b44d6f8c82) (w 0x20dc6b788471ac2 0x2c463208b11166e 0x1904588868710a5 0x2cde34386409623))) (q (q (w 0x213a594c36b1651 0x2ca25a6c641169a 0x2b8429e8a130352 0x29bc6aa87930e96) (w 0x30c620867b10b6 0x212c5a685330dee 0x23c039807100ea 0x11341a68641012a)) (q (w 0xd0c1b18b3710a6 0x16c588883b0892 0x11241a183630f8a 0x2c4602d8b111076) (w 0x34e24c848d01a5 0x20dc05586dd1075 0x1b7602b827f01a6 0x6f401f8bd9104d)))) (q (q (q (w 0xdc421285470732 0x122441f8823108e 0x20dc36e84770922 0x14cc42581b901a6) (w 0x16402b86f50a56 0x1d1c4d9827f1622 0xfe3a789c10d46 0x34e2468c8908a1)) (q (w 0xd543a786a31515 0x2c4401f80d31076 0x170c18846dd80b6 0x212c559c52b1566) (w 0x211c212839506e2 0x208c2428497107e 0x182402c83550dba 0x34c41d874f1382))) (q (q (w 0x1b7602d8b11007e 0x2b5c2ba82c3104d 0x2d434d852b0a62 0x120424c883f1046) (w 0x34c41d86dd106e 0xfe588805b007e 0x18ec4138a8d15ed 0x2c442468ad70aea)) (q (w 0x2a7c58c88428d37 0x11446238aa10962 0x209c41d8bd90922 0x162c29c8af706aa) (w 0x1cc03880750b46 0x16413f81b91622 0x2b8c6b246dd8a66 0xc1c5a08a1309a2))))) (q (q (q (q (w 0x1a2433d884710b6 0x16402b86570cbe 0x20dc64483710dba 0x9fc02d85310d36) (w 0x1a6e41f884b007e 0x209c32b863b0401 0x14e429e85a30352 0x14cc34d81b902b2)) (q (w 0x9fc01f8b1f0a56 0x2c44049808f00b2 0x19ec17e8b46807f 0x1a6e2d186570cbe) (w 0x56401f882b0a72 0x2a3c42d41599622 0x35ac6b085c50b9a 0x5643a787410d36))) (q (q (w 0x1214411803f1056 0x211c21284771076 0x2c44240883708fa 0x2d04188885a82b3) (w 0x213c2e185a51ac2 0x211c0ac884b0a56 0x11dc23e88371076 0x2c4402c805b0902)) (q (w 0x16c55941598c12 0xeda34dc60900b2 0xdac41b848d1ace 0x1e4c5708a131452) (w 0x216c5a084d11aaa 0x18ec344867b108e 0x2c4404a808f00b6 0x56441f869b1096)))) (q (q (q (w 0x196c17e8af0951f 0x2a7e01f882b151e 0x42c6a980d31a35 0x18fc25880a50142) (w 0x131419384ed0a06 0x2a7c42d89610ce6 0xbf4299853119c6 0x168c2e1858b0b0a)) (q (w 0x16c54786570cb6 0x1cc038805900ea 0x2c443198091011e 0x56401f882b0c12) (w 0xeda01fc69b1096 0x2a6a0accad7068e 0xfc429852b0ac6 0x1a1c16c86068d37))) (q (q (w 0x254049807300ea 0x181e34d803f10a6 0x1614547c6870c61 0xfc42980950126) (w 0x2a7e2da862a9537 0x25404986071536 0x2a7a303c03f10a6 0x211a54dc0950126)) (q (w 0x216c31884d10d1a 0x17142ef85850eae 0x20fc1a783711536 0x2c4404a80930c0e) (w 0x1a6c425803f10a6 0x18ec30c86568b0b 0xfc42985851622 0x18ec04a80930d42)))))) (q (q (q (q (q (w 0xfc42985851622 0x214c16c8a7a8b0b 0xd3c41f884f007e 0xfc4298b110b0a) (w 0x12042b7815885b3 0x16c6b382d9106e 0x214c5888095011e 0x2a3a0acc69b007e)) (q (w 0x1eb216cc0950126 0x12c43a38843145e 0x211c644858b0dba 0x11dc41f83710912) (w 0x1a6c425848d106e 0x1bdc0618c410142 0x34c37a85330a62 0x1c40ac805b1622))) (q (q (w 0x20ba1a7c07500e6 0x15c44138d530556 0x27c620834f05b2 0x14cc29886f70186) (w 0x1a6c0ac80d30dea 0x1d402d803f10a6 0x2c44319807300e2 0x34e05e84a0807f)) (q (w 0x1e920accacf0c71 0x110216cc48301ce 0x4bc178434f948e 0x181e6b688528b0b) (w 0x30c318c2c71881 0x215c03a807300e2 0x1bdc05e8823007e 0x112437a85330a62)))) (q (q (q (w 0x16d449b468d88a2 0x32242478acc8d37 0xfc42b868d00b6 0x1b764e186388d43) (w 0x32241a18a79165d 0x1a8422a805b0d1a 0xa5a4e1c03f10ae 0x15943bb885313ea)) (q (w 0x1a34644834d0c72 0x270c01f885700b6 0x29e60fb8578948f 0x29ee01f8093011e) (w 0x29ec55585a314e1 0x291c29a8191032e 0x215c06b885b1386 0x1a341a1834d007e))) (q (q (w 0x2bf24e1c84f0d42 0x270e4e1883f007e 0x2f406186311045 0x11344e185330dee) (w 0x1d434683430d42 0xfc42b807300e2 0x1a8633f865a8d1b 0x215a4e1c0bb0215)) (q (w 0x20aa523c03f1522 0xb3416088231386 0x214c52285310dee 0xa840cb8d1d0ae6) (w 0x2440478a470546 0x1ddc4fa85410c66 0x270e01f88570c72 0x216a53dc3470721))))) (q (q (q (q (w 0xa744298679141e 0x7940f385c50ae6 0x1cc0de81970a8a 0x13444234a8f8a82) (w 0x2a6e33e868b10b6 0x195c2d185b5155d 0x18e43bb89f51536 0x149a54dc03f10ae)) (q (w 0xa4423885b0cfe 0x131404a8091098e 0x2942564a9f88b6 0x14c437b88431543) (w 0x214c5228533153e 0x35422d84c51536 0x1c41db83b51386 0x359c04a808f00e6))) (q (q (w 0x28bc3bb89f500b6 0x1a3441f86390eea 0x150453d803f10ae 0x9040aa49c380ea) (w 0x151c22e8353027e 0x88421f84430a86 0x29cc1aa837114d6 0x26fc4e188371362)) (q (w 0x274c3838973145e 0x1ddc3be877513ea 0x2143ce883f0c72 0x215c346883b0fbe) (w 0x33ac3584155807e 0x1e7430585b10ec6 0xd4e346883b010a 0x215c4e1c4831599)))) (q (q (q (w 0x2ac5684a7b807e 0x12d4429844106a6 0x216c26f84e11556 0x1ad439a8a7b14de) (w 0x24404780851286 0x1154346883b0fbe 0xcda1a9c4030b46 0xbd455588530c1a)) (q (w 0x211a201c5a30cbe 0x216c53784d708f6 0xd4c0ab81510806 0xfc55d41518482) (w 0x29ec23441579046 0x5442a1835386d6 0x1ddc4e984c502aa 0x1dfc3a0877d12e6))) (q (q (w 0xd5c31c87810d4a 0x2af4346883b0dba 0x151a201c03f10ae 0x554201835386a6) (w 0x18e43be8973098a 0xd4a201c03f10ae 0x274c262815502a2 0x1d043be89730eee)) (q (w 0x18e43c086a50efe 0x274c68c803f10ae 0x1a3441d86390eee 0x100c29b803f10ae) (w 0x1bdc0778b3482a3 0x46441185330a62 0xdac23884690906 0x13140aa81510a86))))))) (q (q (q (q (q (q (w 0x215c31c877d12e6 0x1bda0a8c403007e 0x8f42998531012e 0x61c23486fb0232) (w 0x15141b5840106ee 0x11543ef879d0a86 0x5521a9c4c502aa 0x19f453c440194f6)) (q (w 0x11ac42d8a8f0ce2 0x24c04783bd14de 0x150402d8d67012a 0x1a342628155007e) (w 0xd441a984010b8a 0x100c0cf81510a72 0x25cc3bb89f50726 0x1a3441d86390efa))) (q (q (w 0x1bda0a8c03f10ae 0x128c299853105b2 0x1a3401f80750232 0xe321a9c1550a82) (w 0x11fc5664401868e 0x100423483530807 0x27d40a888371362 0x20ec03a86390eee)) (q (w 0xfc42b85410d1a 0x210a0a8c4c502aa 0x171c4294353896a 0x14cc413884f0ae6) (w 0x39c41786f70386 0xef41a3846b1822 0x23c03a85410802 0x151c2a1805b1ace)))) (q (q (q (w 0x25431c877d12e6 0x554234836b0d1a 0x55e0ab803f10ae 0x24bc41182a31669) (w 0xdac2338547037a 0x18cc04a808f076a 0x55c0aa805b1ace 0x1a3431c877d12e6)) (q (w 0x188a0abc03f10ae 0x20ac26fc28d013e 0x1a343198823058e 0x3102270c03f10ae) (w 0x3b4523460d855e 0x26c4236819f09c2 0x27d40ab88370802 0x20ec03a86390eee))) (q (q (w 0xfc42b85410d1a 0x1a2c303415782aa 0x29cc2d1865712ca 0x5440aa847b106e) (w 0x1dd44e8877713ea 0x1a3441d81570c72 0x16ca270c03f10ae 0x108408c82210b02)) (q (w 0x2143ce89b114e6 0x1d043bb89f502a2 0x20ec0ab86390efe 0x211c01f88570d1a) (w 0x270c41b460789c2 0x55464686070d6b 0x1384423877f0e82 0x1dd44e881511aaa))))) (q (q (q (q (w 0x1a3441d81570c72 0x1ad2303c03f10ae 0x1ddc4fa815514e6 0x1a3441d81570c72) (w 0x2baa35ac03f10ae 0xb6441b84f706a6 0x1cc03880750906 0x211c0a881550a82)) (q (w 0x14cc29886f709c2 0x168c5558853148a 0x27d4303885b0d6a 0x1a3441d86390eee) (w 0x2b340ab803f10ae 0x29d20a8c03f10ae 0x3e424f84a3039a 0x1a346b3803f10ae))) (q (q (w 0x5560a8884b00b6 0x20ba0abc5a51579 0x23c15a810b01ca 0x162401f88570122) (w 0x14ac37a81511096 0x55441181511096 0x169449b885282ab 0x212c295884f0b46)) (q (w 0xfc42b8abd02a2 0x544425852b0232 0xcd4540411982aa 0xb34072882282ab) (w 0x215c15a882f13fa 0x5444258589007e 0x138c6ad403f8232 0x1d429180d7107e)))) (q (q (q (w 0x254048807300e2 0x4665a7883281af 0x209a0a8c40301ad 0xdac2b081d90596) (w 0x17142e684571096 0x736429803f0cce 0x110c365809901c5 0x1c8c22d83550d7e)) (q (w 0x125424588371076 0xc5418b8acd01f2 0xa4c0a8883f039a 0x1ddc4e987df010a) (w 0x18e43ba8a2f13a2 0x26642d8a9101ae 0x20ac17e832d13c9 0x110c06a882f016a))) (q (q (w 0x28bc351845b136e 0x1cc03887470e9e 0x131432d83550a72 0x168c04a80910a4e) (w 0x208c24988370cae 0x20ec23e883f092e 0x310206bcc870912 0x1cc038807519be)) (q (w 0x54641d88370b46 0x2cac0e6c26b0c69 0x16402d85c319ae 0x1a5401f807300e2) (w 0x13b4425415182a2 0x208c06b865b02a2 0x321c2448493092e 0x2540488527098a)))))) (q (q (q (w 0x20da06bc6570b46 0x16820a8c7770faa 0x168c56242d98432 0x122c41b883b0c72) (w 0x215c1668823092a 0x35e643865701ae 0x18e219ac3d50955 0x18c20a8c85702a2)) (q (w 0x27d429d819f0da2 0x208c21e86390eee 0x168c32a8151092a 0x148c038807300ea) (w 0x19fc3458099098a 0x1a2442b8091012a 0xb04620415181ae 0x192c41982fd06a7))) (q (q (w 0x1d442d81510cbe 0x215c33f807100e6 0x18d20a8c0d70d12 0xd8c2288c470dc2) (w 0x12b424384ab07aa 0x29140a8883b0916 0x210c31c877713ea 0x1c403a805b09b2)) (w 0x216c429803f00e6 0x1a2c04c84c50a46 0x35c34488570cfe 0xa8c091012a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(2,9445854482457324724368),(3,1540284404982276118),(4,140203907596478),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,106663500726277),(14,22817710085),(17,140204444491992),(18,140204444491989),(19,23892852804),(20,1540300897656692758),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,1859729),(32,145138219417609),(33,145140367032329),(35,92369178460297),(36,109961364504713),(37,13423149193),(42,15089778950057228369924),(46,8560194582591139020881),(47,1153061705091506343),(51,112161730035856),(55,14942214005766452543494),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,16107577515),(76,9372026977059811041374),(77,1540282755445907475),(78,1878015339741216787),(102,810733705035423890),(103,954848893111279762),(104,954862087519248530),(105,614085967338297851005363200147),(107,17181712529),(113,10256632915856673923090),(121,819742003801809042),(122,963857191877664914),(123,963870386419851410),(140,124257096048698),(158,12987016787982039982109),(168,15100682327),(170,13577312604388260913185),(171,66528037658660),(172,544992186069606473),(174,963870386621178002),(190,88521290514584),(191,123156108132508),(192,123156108132504),(193,9445881502952087322776),(196,1342104577746755623),(197,1878024136908111907),(208,1541626550355567458638367574507524),(214,10773132750418941878306),(219,94569275629730),(220,98967590576290),(221,98967590600869),(223,1612349146650714147),(229,10846928735012546469922),(230,15168102581),(241,819750800968704162),(242,1035923583082487970),(243,1035927981531652258),(253,959373385271623826),(273,12080996517),(286,14499438098204019703812),(287,8302034751047790223515),(307,131953275027628),(308,131953275011240),(320,1531270607113986085),(331,195720653922372),(332,71939609680754869964038323),(333,124257096229015),(359,100066833662073),(364,589330491430581521023703023778),(369,15033917536),(381,918838240383246480),(392,17114800364),(404,139650796044470),(405,140752388317328),(410,129207516225731),(414,12175256455500821782597),(423,66526628192276),(425,927840490963058809),(428,11953868503918762827842),(433,112163609419970),(434,116561655931074),(435,116561924366530),(436,116561924391109),(438,1540282755446284355),(443,12027664488512367419458),(453,963883583378350274),(454,1035941177416278210),(455,1035945575865450695),(456,1035945575865442498),(479,1067464723593920656),(496,589329282504743889796995547298),(498,13577312605487772573765),(509,12396711969873451384904),(512,1035952722691031239),(513,1013429227599569017),(516,8560293671679284551816),(526,12986944728737727979552),(528,12986944728738130665545),(531,12396644407632502292552),(538,1067476271016558792),(539,1080978823360118984),(540,1080987069898670284),(541,1080987069898670280),(546,1531274456545697812),(551,972894630655205529),(570,118211795820740),(605,1531273906789916740),(622,1720444884026581023),(623,7822234736652945916055),(648,279807093454717276362448961568),(652,7932955736241568268447),(653,1067482316988178576),(671,1603340846676647972),(706,8080520683831013228691),(710,130307899932843),(713,8707921672962852905162),(714,186926976696405),(715,8670992153819391287450),(725,195720251088973),(729,277331515939561721611654660100),(732,596759038692807993911825105040),(736,132507057225872),(774,7600869301969377763383),(784,130307899752592),(785,7822234736652945916050),(790,589330491430527478378198810768),(802,1153058407294771353),(809,1801509127295025210),(812,927846537807249552),(840,14351864145614343290884),(841,27649736740),(843,1144036913717919918),(844,14794631044877875544068),(845,16175161569),(846,66526628192329),(847,16712081640),(848,17114603708),(849,3514709),(850,3547457),(851,3579091739247999639577),(854,3252489),(855,16712081639),(856,14499483139698522718212),(857,14610163604140780027908),(859,14942204997467551956996),(860,1950072933779144723),(861,14351918195407746891782),(862,18776927656592718544963001768453652484),(863,14610172612439680614406),(864,1819523525804507194),(865,1769983929903431738),(866,3514711),(867,3547417),(868,3186967),(870,3416379),(873,3186987),(874,3219749),(875,3252517),(877,3350821),(878,8120729636),(879,195720318197837),(882,3219755),(883,3219787),(885,3416373),(886,1540205),(888,3285329),(889,106663500726289),(894,3252551),(898,3449161),(899,3481929),(900,180877045588038),(901,3187019),(902,981891382267494490),(906,873800593164091450),(909,194069977014345),(910,3449173),(912,112712626946228),(913,1860056470931497033),(915,3449175),(917,873790697559441448),(923,1035934577795940454),(928,3514721),(929,873787398353469464),(932,207264250781718),(933,3449189),(934,12986944727639021772880),(936,3023207),(938,1896075923175432265),(939,495452590168531014),(941,7010605019008228155546),(942,3416427),(945,118780540864369113610452996),(946,873797294629208116),(950,3023201),(951,1585355586030764112),(953,900826588974825544),(956,2891897),(957,229253879242788),(961,1053948976305422442),(962,1144020968852832382),(963,1116999371088609400),(964,1008912980031717472),(965,873798394140835894),(966,954869784503271508),(967,3137905),(968,1616854396015837264),(972,963876983758012502),(973,1071985919098699949),(975,8670987648569087393987),(976,900826590115070006),(978,69521425950597087592202390),(980,986407080079646870),(982,1540284404982276166),(984,12618036870511374032969),(986,1724175665335251888982071854546948),(988,382846104058011673),(989,1736709),(990,136904701452441),(992,963855542610223250),(994,136904701550793),(996,8892393622247847977167),(998,103915124465826),(1000,815249400364548244),(1004,140203907727550),(1006,140203907670206),(1008,117110136438931),(1009,8781690634857503539346),(1011,923340188796805266),(1013,968378385771675795),(1015,12215189656),(1017,846776247292067988),(1019,12617949347),(1021,8634112177563251892320),(1023,1071984270166769859),(1025,1004420376862843026),(1027,1004420374849577106),(1029,15772180658),(1031,9482711950605160300746),(1033,76775054691294352141205650),(1035,15168086179),(1037,15772065955),(1039,1062978720179380399),(1057,981897980142665818),(1176,12215287929),(1177,846776797450502265),(1178,100066833408054),(1180,8560329690579088072873),(1181,972895730301067417),(1182,13208868674100882366502),(1183,1071986469458452675),(1184,15033172059),(1185,14462598659850004201478),(1186,17115575191167699038926681480905146372),(1187,2089281327771555914135819929124868),(1188,8338914723447854104771),(1189,1121523315708190921),(1190,1148554810352320734),(1191,140202431078602),(1192,140203504918735),(1193,972895730032459922),(1194,227056533954630),(1195,1148548761293119647),(1196,65289890285396626838331528),(1197,3375225),(1198,4464621031426389368905),(1199,140204444598462),(1200,140204444598494),(1201,1724175668055445663579429754945540),(1202,17114693857),(1203,123157382897760),(1204,1076469725167599760),(1205,140754200109225),(1206,846776247694557221),(1207,1612350796187099174),(1208,3468402264857574424644),(1209,3481959),(1210,1531274456545533971),(1211,140754200109209),(1212,1121523314097201315),(1213,72846562340430664325890192),(1214,589330491430527478378198753424),(1215,15772475570),(1216,17114800316),(1217,186923151433801),(1218,3481957),(1219,123157517115488),(1220,25300926532),(1221,122060489056403),(1222,8080520683831013138586),(1223,2089303614319446410256819423412228),(1224,2924665),(1225,140203907727582),(1226,140203907596495),(1227,15503605923),(1228,122060489089183),(1229,7010609527555657932954),(1230,1071985917487964323),(1231,999919526484598963),(1232,17181548747),(1233,131406539481295),(1234,123157516910645),(1235,9371954918370892693679),(1236,9408915964909761839248),(1237,1121518367436087446),(1238,140754200305817),(1239,140204444491929),(1240,195718774595620),(1241,3383655),(1242,100617462005910),(1243,1540282755446136857),(1244,7600842276523591581840),(1245,1540287703718486095),(1246,1724930340168327193),(1247,1612476689999913039),(1248,3514697),(1250,1040449725718405270),(1251,3252519),(1252,3088713),(1253,1148538315932745878),(1254,3088753),(1255,66527836299334),(1256,3383679),(1257,3416405),(1258,34155954870292205582065737),(1259,22885007428),(1260,1153058409308496073),(1261,986406529182982294),(1262,140754200223957),(1263,12987079838376689066064),(1264,118761551667395),(1265,1058466323385409690),(1266,104465887043734),(1267,104466155479194),(1268,129207314702490),(1269,136903694819497),(1270,3449209),(1271,118761551667401),(1272,8818439988574923710608),(1273,7600842271575050961040),(1274,3416421),(1275,2924873),(1276,196825936937063),(1277,1153058409979633880),(1279,29319845709414273399390228),(1280,1044962120432017571),(1281,3137657),(1282,8781695141208057897161),(1283,1153061707843354831),(1284,1153061707843297487),(1285,1148521271623344282),(1286,8781695141208057634985),(1287,1612358493171146790),(1288,1612345297286537254),(1289,1612358493171146822),(1290,13208440776058034905161),(1291,2916357),(1292,382846105064603668),(1293,8080529691030267969683),(1294,1035941177416278213),(1295,2892117),(1296,999919527357014163),(1297,696325),(1298,1616836251590639624),(1299,12987016787982039982112),(1300,1612349146651091017),(1301,2941285),(1302,12581188418360430002249),(1303,3383639),(1304,1148554810352296158),(1305,136904768675993),(1306,227055460081734),(1307,100617260548135),(1308,13208693013374449803334),(1309,50583239688228),(1310,66526628192324),(1311,12986944727639021772832),(1312,3473529),(1313,3448953),(1316,66526158290964),(1317,824256599686406294),(1318,68010305569549354142023824),(1319,8781695141208057831625),(1320,9372067505057135509588),(1321,76775645059171102991573206),(1322,77380144830941916288123055),(1323,9445854482457324634256),(1324,8781695141208057569443),(1325,1085495069048692899),(1326,1044962120431952035),(1327,8560329682332281020552),(1328,824258248819630228),(1329,14228742341),(1330,196269000269892),(1331,59379802611785),(1332,1612358492768493606),(1333,1540287703718486089),(1334,59379332710420),(1336,8121057348),(1337,195720318197833),(1339,1531274456545533977),(1342,1603328201487458345),(1343,14315015698961427202052),(1344,13577312604388260913200),(1345,1531277205727518788),(1346,1603343596932210761),(1347,972895179471265937),(1348,196823789453415),(1349,1531270607113986073),(1350,2097261),(1353,13577312605488510935113),(1354,4169459615997910188102),(1355,34156213174254881401921609),(1356,792726454156722215),(1358,1540278906014588953),(1360,122060488761491),(1361,103366375415972),(1362,1053968769662468258),(1363,842272648067317908),(1364,59379332751380),(1365,17114734828),(1366,70730351788226115544826010),(1368,12987016787982039982105),(1370,486439342995439636),(1371,131957302050973),(1372,8781690634857772146851),(1374,8121057316),(1375,140754602934383),(1376,66526158331940),(1377,1657386792662171689),(1379,106389641527147773230243913),(1380,196828622020711),(1381,1697919189106991177),(1385,17114800344),(1386,3579091739247865405465),(1388,3800452668132514504777),(1389,128658297348243),(1390,7969961814378463568008),(1391,1071986469458731210),(1392,3449191),(1393,3137895),(1394,12987016787982040137801),(1395,1612349146650828841),(1396,136904768676041),(1397,4464621025928227291209),(1398,23892697156),(1399,4169401061505434820681),(1401,1040435979809480854),(1402,140754200223897),(1403,195720317935657),(1404,128658296758419),(1405,968391031162069145),(1407,1612350796187099206),(1408,7969952806079697199240),(1409,855787295844245658),(1410,2892119),(1411,188026622558295),(1412,1540314091997552710),(1413,1121513417351569553),(1414,1603343596931948585),(1415,112162871091344),(1417,7859132730048387391633),(1418,10201735223),(1419,16644186167),(1421,12987016787981905764377),(1422,495452590168531017),(1424,15168086163),(1425,99136086636484344456749124),(1426,3481969),(1427,130307363242181),(1430,109963645902920),(1432,2941271),(1433,140203907670238),(1436,12101573072443377524806),(1437,1697919189308506192),(1438,1153061708111864030),(1439,837767947586076827),(1441,71032767638504118662086810),(1442,109409528037479),(1444,22079701060),(1445,102816485359764),(1447,15168135351),(1448,855786745819873430),(1449,103366375415956),(1450,1657386792527724585),(1451,195720653414436),(1452,9408681751339450286230),(1453,128657827389637),(1454,1085497815008977040),(1455,4058770141606545268804),(1456,8043757814362546061384),(1457,128656686538949),(1458,126456320319590),(1459,1603340845535633449),(1460,999917328065355935),(1461,9150512897751291920504),(1462,128657222451259),(1463,128655344173108),(1464,1153061706769293471),(1465,12215001141),(1466,136903627808916),(1467,1040435979809603753),(1468,128657491050555),(1469,102265856147511),(1470,9777125665127778091014),(1471,140754200436905),(1472,140204444623017),(1473,1540300898059345942),(1474,414377899861647401),(1475,1153061708312830127),(1476,66527366266918),(1477,1153061708514156719),(1478,544992185599729702),(1479,761198506106298407),(1480,1148548761561784510),(1481,999917878962102467),(1482,104466155479210),(1483,8670825501939333480611),(1484,1153058408234557609),(1485,66526762426390),(1486,136904768561305),(1487,9187383865151929393302),(1488,855787295844130979),(1489,7416352313939464470676),(1490,99136086609449551411879961),(1491,116560313409685),(1492,1053958868621434964),(1493,77380661371278630511632457),(1494,586854307718535750471763902618),(1495,8670825501939333480621),(1496,128657088569428),(1497,8228103644170304241823),(1498,855787295844024467),(1499,1067482319001313434),(1500,7969898756287098986644),(1501,70126220946838673564442820),(1502,70125667467947571359850649),(1503,1071985919434211494),(1504,1062978720179642575),(1505,129207516225743),(1506,1040435980078080169),(1507,8633891473697612832933),(1508,140754200305879),(1509,13208377722364716834889),(1510,1004404981955256466),(1511,1035950524204638402),(1512,1080987070838218952),(1513,1153029819187290256),(1514,71939757146614470708412578),(1515,71939757254721204609564834),(1517,8781690634857772081315),(1518,1004422574141300882),(1519,2292152470062705267505270049783812),(1520,100067639099444),(1521,9408843898519362584720),(1522,8781713157803979694253),(1523,1144037465285902431),(1524,14631256191),(1525,100067639099513),(1526,98967321780264),(1527,12080971897),(1528,8043744285420178628660),(1529,186923486978125),(1530,139652607492155),(1531,17047437371),(1532,193520556818449),(1533,1153058409308422345),(1534,1477290636524396551),(1535,140754200207513),(1536,124807321936022),(1537,13577312604388260913193),(1538,34155954870293305429254217),(1539,207264250781766),(1540,194069977014340),(1541,8855491107651666583633),(1542,968378385771675801),(1543,12986944728738533318729),(1544,999917878961954969),(1545,999917329071923353),(1546,4665206772184756009858194104090628),(1547,1153058409375523029),(1548,1657386792662081613),(1549,12101424440460393652249),(1550,8633886936558853742644),(1551,139649252048949),(1552,139650057699387),(1553,1071986469458256035),(1554,1153058409308299417),(1555,1144020970262388862),(1556,1143997876691968041),(1557,837765199746654375),(1558,139653009899579),(1559,1477227411921223688),(1560,1477290084553793604),(1561,8855491096657959706676),(1562,8855473082259450224692),(1563,14124629654013445671652665942165471236),(1564,139650056806452),(1565,1121518367435841689),(1566,614080526323379183558149144696),(1567,510089935508051612032952303656),(1568,927840490963058740),(1569,99141657449598618031161368),(1570,12101964876264102830088),(1571,98966449619093),(1572,104465886994595),(1573,8781690634857772146863),(1574,1585320401457225760),(1575,14698496159),(1576,986399381149384853),(1577,15772041379),(1578,15772082339),(1579,15168102547),(1580,1531274456545533981),(1581,1531277205324603421),(1582,1053954476615459010),(1583,128106796474565),(1584,1657386792661680173),(1585,851279295821291666),(1586,9187446923243293974664),(1587,8265114209413078630536),(1588,495210171447647959731914588167),(1589,1544778657552711748),(1590,8191313736063253135377),(1591,120410282172570),(1592,118211795427476),(1593,1585320401323032607),(1594,9777116656828877504516),(1595,12101528030949210136644),(1596,959374484850303128),(1597,8781713157804047007941),(1598,13624737989),(1599,118761551651016),(1600,13134590733973505613865),(1601,1947311891813782304171306845863940),(1602,22951944199),(1604,124808261599429),(1605,202317723713553),(1606,1585320401457291293),(1607,106390158108042179646234701),(1608,14315105791298295660616),(1609,1067457028019355804),(1610,180333329285137),(1611,69521462848593782441025686),(1612,1053948976305422463),(1613,8892389116999288766630),(1614,927837191354384408),(1615,9187518980837935972488),(1616,1053969321632612458),(1617,819740354534367378),(1618,1148544913002586302),(1619,8265069193209423577184),(1620,15033172026),(1621,9408686257138436554922),(1622,529894860848533321948668821653),(1623,9445746394416664510616),(1624,3023205),(1625,1607847196761096233),(1626,855786745484386458),(1627,8744603470484557111450),(1628,9445818456959042003104),(1629,1035945575865442501),(1630,120410080764061),(1631,194069977014292),(1632,3579091739247865405469),(1633,139653681234011),(1634,14698537114),(1635,463918595072901142),(1636,959370086871089305),(1637,195720317935661),(1638,8043739782374401204373),(1639,123160268906652),(1640,67708073848921772820430984),(1641,927841590474686518),(1642,581901641568073349944506171554),(1643,1153061708111863998),(1644,151103483226555375015700246368043690672132),(1645,8781695141208057569449),(1646,7158147437602472796185),(1648,9187528011130492027040),(1649,8744815143515535458450),(1650,1896059428487593992),(1651,689133216292995105),(1652,140203907621071),(1654,8781713157805590405295),(1655,851278747542053026),(1656,999917328266371222),(1657,186922681638989),(1658,140203706294494),(1659,14093884491595019575358),(1660,873797294629208185),(1661,1540282755446136863),(1662,1612349146651091023),(1663,207263780880406),(1664,12986944724889437282336),(1665,136904701575337),(1666,24764055620),(1667,579412764798963876194101248154),(1668,9408897926320587399322),(1669,1144045709810909342),(1670,188180185631259202587132502020),(1671,8670825501388973662362),(1672,8781695141206178521257),(1673,9408686257138100986026),(1674,13577312605487772540976),(1675,13577312605487772540969),(1678,1035932928931324066),(1679,1148548761762881719),(1680,1148550411768807614),(1681,131954214576300),(1682,1148547112294277310),(1683,594281041075375343067129479304),(1684,1013428126947401881),(1685,873800593164091483),(1686,1148547113099509926),(1687,463918595274227734),(1688,9187446939738250166418),(1689,851282594758877330),(1690,131954080358574),(1691,873787398353469561),(1692,8892402627248079102121),(1693,1153051812506804368),(1694,140753663123600),(1695,959370087273767065),(1696,65592084932391524614971538),(1697,27985281092),(1698,136903627808964),(1699,130305551278274),(1700,120410952949907),(1701,873801144262352950),(1702,8744675524780060082320),(1703,918837140468826256),(1704,8707921672961711890595),(1705,8486326530506013032598),(1707,574473699433001613256558190728),(1708,118761551470745),(1710,129754922836123),(1711,508967238280806468),(1712,4169459615997507575881),(1713,120410080764051),(1715,124808798503109),(1716,141303955464318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108728,get4 s2108728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c0a88403107d 0x24404a8099098a 0x1a2c34488570cfe 0x26d4197409581ae) (w 0xdc451a87008133 0x54612d86bc81af 0x454089809f01a1 0x100e048808f00ae)) (q (w 0x27aa120c2411285 0x79c0fb44e1891a 0x2c4c32181b90ad6 0xd8c00a833f08da) (w 0x16c6a2847716ea 0x24c047807300b2 0x13b639c851280b7 0xacc4118491150d))) (q (q (w 0x16e41784e100b6 0x212c1b5856b0ab1 0x199c53584570b8a 0x134401f89d1145e) (w 0x1aaa2c4c095108e 0x55402085b10ec6 0x1c0421f85130736 0x162438c87390ece)) (q (w 0x126441b842506aa 0x2143ce80f9150e 0x13440f4882f0626 0x20ec04a8847107e) (w 0x2164178b1500b6 0x7da0aac2b3105d 0x197c14382fd1856 0x168c2d2884f0b36)))) (q (q (q (w 0x212c30285cd1ac2 0x190c4f5856b106e 0x208c24281150806 0x16c41d808502aa) (w 0x23c039805900ea 0x198401f80930122 0x2c5c3048095108e 0x16d432b405b905e)) (q (w 0x213c049c687010b 0x2c5c02d88530c8e 0xd141c6405b905e 0x5562d88a7e812b) (w 0x20bc02d82b1104d 0xfc325811880b7 0x6340db405b80b6 0x100e135829e8233))) (q (q (w 0x6722c4c03f0c69 0x135420e46078376 0x18c60d486dc883b 0x199a346c3571479) (w 0x67c55e469595c6 0x18f235ec5a50d6b 0x184a365c5690cf6 0x61c29d46d18b4a)) (q (w 0x1bd633d863e8dc3 0x20ac37bc1cd105d 0x1bee01f82bf0566 0x10fa39ac26d0c69) (w 0x1e7602086ab0ec6 0xfe01f82b50ded 0x1b0237bc1d1053d 0x274c21f46c18d6e))))) (q (q (q (q (w 0x1c401f83528fab 0xfe42b807500e6 0x11321a9c2170b35 0x2df402047df891e) (w 0x20ae4fc83b4904f 0x6da417c2fd0cbd 0x16c6b44833831e 0x9cc183865b007e)) (q (w 0x15e02c805704d6 0x1cc0388c4116e6 0x121407b405980ea 0x23c038810b022a) (w 0x16413880570122 0x15e37d8823007e 0x20ec24c8aa9106d 0x1bec411803f1616))) (q (q (w 0x2b4c02c80570156 0x1bb402d885b007e 0x162402c8057050a 0x15e0ca81e2807f) (w 0x188c26f80111aa5 0x44066405984d6 0x1c607682a280b7 0xc7414f407384d6)) (q (w 0x1c241ca407584e6 0x344dc408f86e2 0xa1601f86588123 0x162644781d9123d) (w 0x2c007800d0fc5 0x2943e04659807e 0x1bee52786588ddb 0x34005800f0e6d)))) (q (q (q (w 0x14ac6504709807e 0x1f060528ca28e6f 0x2520ccc19919dd 0x92c6154095881a) (w 0x20de1398caa9047 0x354241dc4730899 0x14bc5ed483f8a66 0x212e2f48d38908f)) (q (w 0x3052427c41717ad 0x9cc65648538f96 0x216e2e38b1c90af 0x258a497c0331289) (w 0x7c0d04937803e 0x17f404085fe8343 0xfc0a180668bfb 0x1fae13b87ea8bff))) (q (q (w 0x2422d6c5ad1995 0x25161298091807e 0x7fa4b1c16912d1 0xfbc1b349b9848e) (w 0x18024e1c3b90776 0x31ac53549f984aa 0x27f61b88355084a 0x19c251ac5f70ce5)) (q (w 0x291e27f8a458bea 0x44251ac3231469 0x5fc0c08147008a 0x29be0ea829e949f) (w 0xfa620283e90871 0x29d64528c1d1141 0x27ca53cc24d0b41 0x237253dc03f0016)))))) (q (q (q (q (q (w 0x19c2543c91d1672 0x2a3e01f867512c6 0x21ea548c0a50261 0x21f254dc2a9057a) (w 0xd545af4a9f8352 0x2ace1ea838a955f 0x7f255dc64b1129 0x120404a4ac583a6)) (q (w 0x2b3e6108894959b 0x19c2568c6471145 0x11424f4ad78bd6 0x70c0e381ac893f) (w 0xc941918c408387 0x2bc632788a295c7 0x228a57ec6511129 0x49c1784b0b8c9a))) (q (q (w 0x2c4e0b689989623 0x2a4258ac6471151 0x17ec33c4a9182c6 0x2c6600980f4962f) (w 0x1ae258ec0ef054d 0x1ac411e80af0236 0x46e2b5855a815f 0x8f600a83d10435)) (q (w 0xf46206834507ad 0xdc45e58b3108bd 0x1b142688a6a87af 0xbf432d46b98eb2) (w 0xfc69d8656963f 0x233c328890a9653 0x2cbe12682189657 0x2cd62cc859d0a66)))) (q (q (q (w 0x1c5259bc2b51165 0xfc006800b001e 0x2d1e15988629683 0x8625a6c25d18c1) (w 0x2dce2cf8599049e 0xfc005800f19c5 0x2f5e189866696fb 0x1a562e68695141d)) (q (w 0x1134228848706c5 0x2f6e635845c97b3 0x2eca60ac25303c5 0x27c0794bb382da) (w 0x15744b1855a983b 0x30fa4b1c03f0546 0x12aa615c03f001e 0x30fe01f80670792))) (q (q (w 0x11a4238848301e5 0xfc310859a98c3 0xecc24c804698d7 0x321e01f8569076e) (w 0x3286296852f0e55 0xa9a17dc03f05f5 0x2daa651c673128a 0x2dae01f84fb09fa)) (q (w 0x30f601f800f1879 0x157a655c233051d 0x2c007800d0076 0x157a656c03f0122) (w 0x15942f38cdf86fe 0x146e01f851a99d7 0x19a310c03f0c41 0xfc4b44067807e))))) (q (q (q (q (w 0x12601f804892d3 0xefa023c03f008d 0xfc4d443bf807e 0x170601f85c09353) (w 0x18b25aec03f16b9 0xfc4f8462d807e 0x2f8e01f8be293e3 0x2a007c03f001d)) (q (w 0xfc006400b807e 0x25ee01f897a801b 0x16e24bec03f12f9 0xfc52b45b9807e) (w 0xcae01f832a94af 0x29324f9c03f13e5 0xfc5874a4d807e 0x2f4e01f8bd2961f))) (q (q (w 0x34f2002c03f0009 0xfc6a74cef807e 0xfe01f8d4c9a33 0x2a68dc0bd0fbd) (w 0x2cba69cc5e10bc6 0x105c0054b2f85ce 0x34ee3398675049e 0xbaa58acb151145)) (q (w 0x224a69ec2ff0416 0x18d413a8d4d856a 0x19ec61c4d4f8a66 0x12ac5b18d4f114e) (w 0x4c45e6832b00fe 0x1d940638895026e 0x11242268d1b06ba 0xb0444d4137891e)))) (q (q (q (w 0x354615a88b09a9f 0x33ba6aac68b19dd 0xbfc0334d5b8cfa 0x4ca6b4c3011acb) (w 0x19ca6b5c2f102ca 0x84c0064d6d8bf6 0x35be2df8b0e8427 0xa226b8c65b0cae)) (q (w 0xc8c58b4d738362 0xd54604874c9aeb 0x19344634d77896a 0xb344384d798c9e) (w 0xb3415a88609af7 0x35fe135803e9afb 0x2eba6c0c48d0c85 0x11dc2344baf85fe))) (q (q (w 0x190424c857a9b07 0xf340334d858c7e 0x361e25684ab024e 0x35140a583f300cd) (w 0x7641514d8996ea 0xa2c06285c09b17 0x29ea6c6c2fd105e 0x363e5c586730bd6)) (q (w 0x86267fccff0c71 0x66e2ce85990336 0x3646138826f0f09 0x4425f1cbe308e1) (w 0x29ea6c9c04b0936 0xa7a6cac5f90bf6 0x36660f08d978646 0xe2a6cdc48b0899))))))) (q (q (q (q (q (q (w 0x1840db4407880e 0xda6cec623019e 0x29ba6cfc52f0a5a 0x8ac1334da184d6) (w 0x11c26d1c1ff03fa 0x369665686590a96 0x1e626d3c26b1b15 0x1e66007800b001a)) (q (w 0x11c26d4c26b16ed 0x155e28080f10aae 0x29ea36bc6d70d65 0x29ea6d5c5e70bd2) (w 0x11c26d6c5f30be2 0x9540064daf81de 0x1e126d8c41702da 0x367a6d9c00b001e))) (q (q (w 0xe1c2b04db581de 0x36e637e86b29b6f 0xda28cc3250a31 0x2c746ca8d9f1b6e) (w 0x2a6ddc519054e 0x36526decdaf09fe 0xe1c01d4d9581e2 0xc9407482a49b7f)) (q (w 0x337e2fc8cde9b83 0x370e007838317c5 0x36f66d785011b79 0x337a6e2c4f119e9) (w 0xdec49c4dc78ada 0x145c2244dc98ada 0x114408184489b97 0x373e0ea82a49b9b)))) (q (q (q (w 0x37461918325001d 0x1da6e9c5ed0fb1 0x78458e4dd584ea 0x211a6ebc2770016) (w 0x7841538dbb08ce 0x9d46df85609b77 0x375c0f08dbb0c66 0x32ca6ddc50109fe)) (q (w 0x7ea6ebcb0d0b4a 0x2426ecc27704ea 0x19f46b84ddb89fe 0x15846cf89ca9bbb) (w 0x14bc296878a9bbf 0x376e2808dda9bc3 0x4d26f1ca63076d 0x15fc2af4de5828a))) (q (q (w 0x5d40bb8d0c9bcf 0x37ae0da82909bd3 0xa326f6c4791ab1 0x17bc33c4def8c66) (w 0x2b160d88ac49be3 0x37ce6628b630961 0x36ca553c26d154d 0x9ec1794db3801a)) (q (w 0x58c05280f69beb 0x37e6128832e9bef 0x311a588c2fb1621 0xa8c6694dfb84da) (w 0xc040334dfd855e 0x380616d865e9bff 0x21d26a6cd4d114d 0x1ddc31c88bd055a))))) (q (q (q (q (w 0x38164cb85769c07 0x23f2703cd690cbd 0x23d2704c8ff052e 0x38042584e0b9762) (w 0x383e34786569c1b 0x384649286471259 0x2292709ce011989 0x385e4948e158582)) (q (w 0x386648084d1122d 0x22a270dc2790c69 0x387e4488e1d857a 0x2482706ca631c19) (w 0x2394495892710b6 0x24741b888e09c43 0x388671089029c47 0x24ac47f84d11229))) (q (q (w 0x244426888fa9c4b 0x24b431888909c4f 0xafc4384e299152 0x191c4924e2b9146) (w 0xcb427d84ae9c5b 0x541b380630262 0x20403f8a630022 0x29ac47e4e2f9c26)) (q (w 0x38ce1cf84689c63 0x38d645282bf10e5 0x228471bc2bf10dd 0x38ee15f88a69c73) (w 0x444089814701a1 0x15840ca86349c7b 0x228c5e588969c7f 0x1132720c8a11136)))) (q (q (q (w 0x28444724e438756 0x672508c9031242 0x4c46624e458362 0x54008836300c6) (w 0x4c2723c07f1c26 0x33142268e498286 0x391c1d5807f0022 0x32709ce131c5e)) (q (w 0x12c2717c3250646 0x12ba723c0110262 0x391c725c16d02ca 0x393633686569c8f) (w 0xd9c53180631c8d 0x9342cd4e47802a 0xb1c4314e4f84aa 0x2fac4684e5191a2))) (q (q (w 0xb2c4484e539842 0x395e32389229cab 0x24b472cc2b5117d 0x397615988749cb7) (w 0x39866be8e5f917a 0x32723ce0d1c8d 0x672731c31f0642 0x390c1b14e658422)) (q (w 0x37cc0988e4900c6 0x1f472380150022 0x399e2998e4e9c8f 0x11841c54e479c8e) (w 0xf5e06d83d69cd3 0x384c5898e470019 0x39ae7008df29c8f 0x2c4c0068e671c8e)))))) (q (q (q (q (q (w 0xcfc1b24e139c26 0x11b42834e47873e 0x39260508e489ccf 0x39b6469864f124d) (w 0x192c737c6471199 0x5145484e6d9cda 0x12ac7268e6c9ce3 0x1f9c1b34e7394c6)) (q (w 0x22f23f3c00f0016 0x39ca73ac2c10552 0x2c00b4e0d9c1a 0xf862b583e09ce7) (w 0x4bc409c9531025 0x38c448d4e778962 0x28bc3238e3191be 0x39ee19f838a9cf3))) (q (q (w 0x2c4a94e7d873e 0x248273fc4f5001e 0x27dc60d4e8196be 0x3a0e54f889493ef) (w 0x39b2742c26b0519 0xeac63e84ab0cda 0x37cc32b8e49089a 0x1ea706ce0d1626)) (q (w 0x3832743cb630682 0x2041934e0d9cd6 0x219c1eb88f09cd7 0x239c45788d511da) (w 0x192c46243d791de 0x30ce61988a89d13 0x2344745c64b1259 0x3a3e30186589d1b)))) (q (q (q (w 0x11c423484850f81 0x24844ae89029d23 0x3a4e49388e51256 0x3a56005840f1ac5) (w 0x3a5e4c58e870955 0x2cd264ccc990f09 0x12c25f2c25517ca 0x2cd274cca630fce)) (q (w 0x213c20b8d6700ca 0x392c5f28e990956 0xa8c1944d6794c6 0x3934226809f04a2) (w 0xeac2268e49095a 0x24fc63d863300f2 0x2c4c12a8e4f17ca 0x24fe7098e0d1ace))) (q (q (w 0x12b463e8e491c85 0x192c6d94c7b8956 0x31ec336832c9c87 0x359c589893f0cae) (w 0x2a49fce0d1c26 0xb9c2584bc39786 0x31bc0334d678b3a 0x197c17f830105b6)) (q (w 0x10fc479493f927e 0x2614351877d0c72 0x206c03b4c6f8e9e 0x1dc13b80a89c1b) (w 0x2342709c16902ca 0x393645588630576 0x23d2720ce411149 0x9c44a94e9b8c96))))) (q (q (q (q (w 0x9542b04e9d84de 0x5b427a8285001e 0x22a456a88769d3f 0x234a750c91911ea) (w 0x9c403b4ea39842 0x21f2752c6351036 0x29ea753c8ab0556 0xb9c2594ea982d2)) (q (w 0x3aae1e9860485cf 0x393c107859b0b3e 0x3abe27b84689d5b 0x18d413d827912a5) (w 0x23f426889129d63 0x3ad62b983629d67 0x223c75bc2b11179 0x3aee107859e9d73))) (q (q (w 0x3af618f84fb001d 0x28f449282971251 0xa5c4774ebf98de 0x31be6378ebf11e2) (w 0x341e18c82731a0d 0x248a510ca2100f5 0x246a75fc91d0bae 0x3afe75f85cd0b92)) (q (w 0x31ec760c07f16c5 0x2c0984ec38956 0x3b1e63e84aa9d8b 0x4543f0815d0221) (w 0xad473a889282bb 0x29ec62489529d93 0x13d427c846d0fd6 0x27cc04882a69d97)))) (q (q (q (w 0x78415349f38016 0x3b3e32588d09d9b 0x3b462558ec314c5 0x3b4e31a854d054d) (w 0x15f474281ef0549 0x59c72441ef9da6 0x3b566f9844d1da7 0x232a76bcaab1cd9)) (q (w 0x3b6646088c514d6 0x12c41258a91054d 0x3b6e5318e990b3a 0x28476ecc2300ed) (w 0x3b7e2568c7b0bfe 0x31f42be85dd15bd 0x12ac76984b08bbb 0x3bc29980369dc3))) (q (q (w 0x334a771c46d0c6a 0x64c03b4ee58562 0x3b9e0b1812b054e 0x4840958edd00cd) (w 0x14cc106859e9dbb 0x14cc109859a9dd3 0x11b404f89529dd7 0x1f662ef87d89ddb)) (q (w 0x2f3405280811ccd 0x12ac2588c4f0336 0xd9c531806300ca 0x7941538e529ccf) (w 0x3bb4283807d02d6 0x308c1138c6b0c66 0x3b7c0a5830707a6 0xd842268b0f1dc2)))))))) (q (q (q (q (q (q (q (w 0x197c30d868b1cce 0xeac49f87d9010a 0x3b5c2ee8565073e 0x1ddc36682d68bbb) (w 0x24b445f86390616 0x192c72642d791a6 0x80c283847905ae 0x145c0cd859d0102)) (q (w 0xbd43908d3903de 0x29459f844d010a 0x313c32f8117179a 0xd9476384b11dc2) (w 0x15cc031806507d6 0x3b5c3ec85dd1d6a 0x10445b14117927e 0x80e76a8ec283df))) (q (q (w 0x353216bc26f132d 0x6d4144430b9cea 0x19e40f784aa8bbb 0x17ec0eb85608d9b) (w 0x27ce53789f28fb3 0x167c627821316e5 0x2f041b38a6300ca 0x82441142138a56)) (q (w 0x29ec6d6859b0ac2 0x2f0423489c509f2 0x92c32c48238a56 0x13f43348d2d0b36) (w 0x27162958bc119ae 0x37c25b9cc2300cd 0x59c76249c5938a 0x166425880630be6)))) (q (q (q (w 0x14ac63e83631d8e 0x3752726c56d1782 0x4ac03b4dd584ee 0x17dc104859a9ca7) (w 0x3ad603e86049ccf 0xf4c2268c7b1dbe 0x73c0ce4ec38956 0x167404082189daf)) (q (w 0x442368a530a0e 0x12c46278a91179a 0xd9c531806300ca 0x82476b80789dbf) (w 0x3bb632588ca9daf 0x31ea777c64b119d 0xea4531852302b6 0x3b1c25584ad0756))) (q (q (w 0x92c2b04ef189ce 0x3bce29585f30b36 0x3bd62cc824f0b3d 0x18d277bc64f1249) (w 0x211c10e82570a9a 0x15b42fd8b3f04d2 0xd943f3806300ca 0x37ba3f3ce7d06ce)) (q (w 0x1c8410e825703e2 0x381431a81d700ca 0x2cfc76283630afe 0x195c0a283ab0cd2) (w 0x3b843f3865f089a 0x13ec27b8b630962 0x7c67688117127e 0x7c60f881171c1d))))) (q (q (q (q (w 0x18c2588af90261 0xeac76a836714c6 0x3b4408b81f10aee 0x7c42738e6c83e3) (w 0x271428341f19da2 0x31ec1d5839f1046 0x2f041098e4d0afe 0x1f9e0f88117127e)) (q (w 0x5fc411c10d1cc1 0x13ec74c85f71db6 0x3b8459f8a911dbe 0x298c03184ab0962) (w 0x27c01b49c586ce 0x33e468d8d7c813f 0x381673a88a699f3 0x18cc04f82a119f2))) (q (q (w 0x19a41138eeb18d6 0x52c3478307198a 0x195c63d8b0f1c92 0x271432f8361089a) (w 0x15dc1d583af073e 0x7c408b893f0fce 0x27cc28e88228fcf 0x2cfc54884e50cae)) (q (w 0x12ac2588ee10af2 0x84c03183ab075e 0x24fc1b3836514c6 0x84e0f887e7022e) (w 0x2c62082bd1855 0x138c73e8e4d1de6 0x3b841e68b0f09ca 0x31ec32b8517089a)))) (q (q (q (w 0x84c32f81f10fce 0x208e4a281f68a3b 0x18cc1508cf91d19 0x208c7758c6b013e) (w 0x8c4113851d0af2 0x19c58783af045a 0x3b840a583cd18fa 0x31ec28b84e5089a)) (q (w 0x3bc4109865f0cae 0x45c49f81f10fce 0x58c0898c4683e3 0x2c3c27e84ad02b6) (w 0x2d8c1e6865f075e 0x31f41d5844d00fe 0x84e0f88c4f14c6 0x1a3c274823f0959))) (q (q (w 0xeac1d486570426 0x45c0f88c4f18fa 0x196442387e2822f 0x84e77b88d083e3) (w 0x8fe524813f1479 0x7da1d4c6d70359 0x394444a451d9a6a 0x1f9e5fc88448daf)) (q (w 0x2352411c0b51491 0x271647688e714d6 0x31de4568c77116d 0x33e64568a6b116d) (w 0x22d4458842518ed 0x399c0334c77915a 0x21b2726c00b024a 0x21b6475889f1516)))))) (q (q (q (q (q (w 0x2324728c64f1225 0x23ec4db886e9ccf 0x12c427d8b629d33 0x13942554ed1895a) (w 0x51459f4edb87a6 0x3bc616088a89dbf 0x3bce46484d11189 0x11322c9c3d30b25)) (q (w 0x50459f4ef9818e 0x3bf60b184709df7 0xda77fce191259 0x2a442564f01814a) (w 0x24453d82a49e07 0x3c1e32588c89e0b 0x12aa6eccdd90c69 0x3a453d4f0989c6))) (q (q (w 0x12c46278b3e9e17 0x28ee0d48a3a9e1b 0x18d4787c1910fa1 0x2282788c26b1d0a) (w 0x45a789c889057a 0x1fc7244f158622 0x3c5e7708df316c6 0x3c6644882b1117d)) (q (w 0x113278dc1e1053d 0x8642ce4f1d9dc2 0x269e04089a68433 0x18d47708f0f1bdd) (w 0xfac78683650aea 0x45c32f8305161e 0x197c58783eb1e3a 0x3c3e08b86570c76)))) (q (q (q (w 0x308c6ea816b1aa5 0x3b2e7658a530a0e 0x3b2c5f08c211d4d 0x52c761840f00ce) (w 0x80c2ba85691dc2 0x317c1b38363089a 0x1a1c3448f0f0e42 0x3c5432b865f0c76)) (q (w 0x181208bc93f022e 0x325f0c5991dea 0xdc45ed4e659cca 0x13a42574ec3884a) (w 0x20bc08b4ecb825a 0x3c5610b82f29e1f 0x3a3a78fccf91161 0x3c8603c807b00ee))) (q (q (w 0x1cac3c185c51bad 0x18c43954f23802e 0x38a2318c7870eca 0x22fa714cbef1c5a) (w 0x3c9644888a90556 0x3c82793c2df0cbd 0x1e46fe4f2984f2 0x1e1c3b28039006e)) (q (w 0x39942a881f09e57 0x13ec7938f2b0a5e 0x3cb632387849e4f 0x14bc73281dd0019) (w 0x396e3238e5a9ccb 0x396c49282c710e1 0x2ae40bf81151a9a 0x396e29784e5082e))))) (q (q (q (q (w 0x326472d82791cc9 0x12ac06881bb1e4e 0x15b46b184b1189e 0x18c03283ab075e) (w 0xd9c1b28a631c8e 0x3caa0ddc1171e1e 0x7c2723c4fb03f6 0x391c297800d0bf6)) (q (w 0x1b3427b84fb1cfa 0x386e2978e1a9c8f 0x396e20984170ac1 0x4bc7238e1b1931) (w 0x24fc0dd8df3025a 0x18d20ddc1171e1e 0xbfc32f4c9984f6 0x399608b8d871c8f))) (q (q (w 0x18c61a68c990c61 0xd94793c1fb0c69 0x3c3c64c86310ada 0x18c60dd852b022e) (w 0x34795c12d05e5 0x207c3188279042e 0x45c49f81bb1782 0xabc152878a8377)) (q (w 0x22e2318c0370072 0x49c033481f8626 0x3cbe25584ad07d6 0x1e1c78786310ec9) (w 0x24fc74b8b5b1ac6 0x27cc1854631822e 0x15e436684fb1e63 0x9e40dd8f0f127e)))) (q (q (q (w 0x45c768812d0c62 0x1b3649f86cc9e67 0x1b3427d8dd30019 0x3b440968631127e) (w 0x3cba366cf33022e 0x3cce13c8d3d9a7a 0x9e470784e51e61 0x3ccc5ad8c4f0af2)) (q (w 0x3c3c0dd86310d9a 0x34f2799c117127e 0x45c3188279127e 0x3c3c1a68e289a7b) (w 0x73c12b4e298d9a 0x3cde778892c9e6b 0x384431c8e790ee9 0x3cd400684f51e6e))) (q (q (w 0x2f4c170861b0c4e 0x313c71485730cbe 0x34f42628b5b0962 0x18c408b8f0f127e) (w 0x6ee79981bb0d9a 0x9e478a46279cca 0x12c4170859e8c63 0x2e5e13c8b968d9b)) (q (w 0x1b3636683eb1ad1 0x2d0e31984a91685 0xdc15382af0f15 0x358c3c387650072) (w 0x1b3636686331686 0x34f641f84a90c61 0x189c69e8f0f0d99 0x197c49f81170376))))))) (q (q (q (q (q (q (w 0x189e33486568377 0x18ec34483eb1ced 0xbfc32b80670cf6 0x45c49f8d3d0602) (w 0x1b36732865f0376 0x34f645c82ad10e1 0x28a2708c6811715 0x244c75f8e298d72)) (q (w 0x246c49388df11fa 0x39e4380839a9ccb 0x248448888dd084a 0x216c4954e77923a) (w 0x39dc32388e51206 0x318c4ac803d1cca 0x39961a6844d06c2 0x3c943238d3d1145))) (q (q (w 0x3441d785750222 0x19c07b8e6506ca 0x341430a43af85fe 0x24ac21285a50b8e) (w 0x18543c78bd69a0b 0x22e460589231d7e 0x3414472478f924e 0xb8c3c786471242)) (q (w 0x95c12c82690aea 0xa7c1d784f5001a 0x204c4cb81970bfa 0x1a1c3448635199e) (w 0xbfc32b867b0c76 0x313c09382df05c2 0x13145ad8d630962 0x45c787893f069a)))) (q (q (q (w 0x6ee32f86cd0376 0x197c0dd82ff1e5d 0x3bd40074117822e 0x24d20ddcc4f0b26) (w 0x1f642bf43af856a 0x197c1af8d648b27 0x92c12785608bfb 0x16942e48d608d9b)) (q (w 0x23bc3dc88708f1f 0x1ee646f888b1146 0x204e45d82ad10e5 0x3a49ac4170c05) (w 0x34ca49fc4f509f2 0x12c4627863505be 0xd041a18d058cbe 0x266a08bc1170026))) (q (q (w 0x35b4007434185fe 0x95a4cdc4fb09fa 0x375c44c4d65844e 0xda2732c88111de) (w 0xdc2374e778ad2 0x9b41444ef58076 0x23ac21288d49e1f 0x233432388d29e2b)) (q (w 0x3cce15f88749e4b 0x34544954f35914e 0x12ca79cc8e51232 0x3cf60078f3b825a) (w 0x2c0c178824d0435 0x3d061e7800e9e7f 0x12827a1c3cf00f5 0x3d1622484510192))))) (q (q (q (q (w 0x1e927a3c3190015 0x11c23d2c00f14f6 0x178c6764f49812a 0x352e1398d4a99db) (w 0x14927a5c00b1879 0x11221d8c5270762 0x19a6a0c4511a82 0x12b425581270792)) (q (w 0x3d3e1bc834a9e9b 0x16127a8c2530c09 0x4b4006458584f6 0x3d4e13c82f304ae) (w 0x39e673c86471d65 0x3ace18d83190019 0x30aa56bc4fb15ad 0xae66698c3d0572))) (q (q (w 0x262a61ecf43129d 0x4942564f439d2a 0x3d5e06584509eab 0x310a590cb210f15) (w 0xe942354c438d5a 0x3141484f5988e2 0x3d7607280369eb7 0x3c92227c48f089d)) (q (w 0x3d6c1674f5f8c96 0x244c6058610859f 0x192c4614f5b9246 0x3d8e06184509ec3) (w 0x175e46585d71199 0x3d9616582cd10b9 0x3d9e228848f188d 0x191c7b4c2c11145)))) (q (q (q (w 0x3db61f981169ed7 0x14521ffc3ff0679 0x3dc63b18f6f82ea 0x3dce32382cb1115) (w 0x45a419c2251065 0x11227bac34d15da 0xf341fa4f77890e 0xcc01885469ef3)) (q (w 0x3dee2db8f788a8f 0x14e27bec20f00cd 0x176c2a24f7f87ce 0x14c43cf4f818382) (w 0x16dc08b8f7a8f3f 0x32a63258ca88b6f 0xbb417581271ef9 0x3df6587865e9ef7))) (q (q (w 0x37fe7bd8baf1bfd 0xf347c1c42f07e9 0xfe42a14f858b6a 0x3e262da8f7c9f0f) (w 0x30aa7c5c2c11131 0x3e245f64c2b8016 0x16d408b8f850596 0x3d3a5f6cf730afa)) (q (w 0x3d2a7a7c53107aa 0x33f27c4c31b0632 0x9e44be45d98bb2 0x854005497d8a66) (w 0xb9c2ce4cfd89f2 0xc647a583d30bc2 0x4b468542e78636 0x9e461182e705e2)))))) (q (q (q (q (q (w 0x83c2c28787172e 0x223a173cd8705fe 0x3e147be88a7057a 0x38b45f6857d022e) (w 0x16d4716457d97da 0x1dca2becbed0afa 0x16140cf81af1582 0x2c440334b97846e)) (q (w 0x33b479e4b1184da 0x2fb629883d50f92 0x2c44676c3cd0b3d 0x3e361e6883e9f0b) (w 0x11aa7c7c1490a4d 0x8da7c8cef501ce 0x25ea0d7c1af041a 0x14c41ea834b1592))) (q (q (w 0x342f18eea841b 0xf6211bc5330f92 0x6d4787497b80f6 0x10c42db42f985f2) (w 0x16de0ea80908863 0xe62564c2c1112d 0x234043883d06e2 0x1bde13a86f69e1f)) (q (w 0x6bc5cb85850f19 0x361c17f8265041e 0x14520d7c5b517da 0x16ca5cbc08d0112) (w 0xf9e1f385b38442 0x2b044c18a73047e 0x2304461883106aa 0x182450b81af0c96)))) (q (q (q (w 0x1ddc4e989f50b02 0x311a5f6c4c50c72 0x11441e684791efa 0x2fb425684ab0892) (w 0x236a5f6c4c50b6a 0x16ca7c9c8d709a2 0x29cc5f98f95847e 0x28a447383551582)) (q (w 0x3e4c78786631952 0x15cc3048a170d36 0x1ddc4e989f50b02 0x18e43be89730e0e) (w 0x198c34d8e268cc7 0x15cc2da811717da 0x3b7417f8e488cc7 0x11441e6861b0bfe))) (q (q (w 0x12ac32f83350cae 0x2fb62da8117095a 0x198e2be84c50cc6 0x51423882e71521) (w 0x12b419a85b50cba 0x1e1c052847085cf 0xb9c30d8edd046e 0x12b425583cd012a)) (q (w 0x16d42be8573066a 0x3862173c663098a 0xb9e33182e70d36 0x6ba30dca6b0ee5) (w 0x3e520d7c57317da 0xd545398ac10842 0x32a40d788c11186 0x1d0450b87e70c96))))) (q (q (q (q (w 0x18e43bb877f13ea 0x2fb42c086090d36 0x6be173857d0ae6 0x83c75d863305e1) (w 0x35a432e466385fe 0x10c62da868b0862 0x18cc2cd82dd0cbd 0x26c426085b285bb)) (q (w 0x2b222d9c98314e6 0x16cc2da865d905e 0x285c2c0860917e6 0x16122d9c4311952) (w 0x1e3474a82151ad2 0xb746ff8d6707aa 0x8346b1878c85bb 0x1e32106c063079a))) (q (q (w 0xb742f18d39127e 0x271427c8237041a 0x28bc3a087e70b66 0x1dfc4fa89d312e6) (w 0x18e43bb877d0eea 0x8362da81170862 0x28f44fa83e714e5 0xd545608777047e)) (q (w 0x20c446088c30c72 0x1824106864b0f66 0x2aea106c5810ae6 0x3df403382ff0582) (w 0x1144312814b1ef2 0x45c106865f0cae 0xb04450420d8b6a 0x3bb42da882f046f)))) (q (q (q (w 0xb9c2be81af041a 0x8362da8e06835f 0x8347bc86250cad 0x3de216ec5b5022e) (w 0x45c7be8b290c4a 0xb7476742e78b6a 0x20bc7b541af835e 0x6bc7368cef0c3a)) (q (w 0xf9e56d8c9885bb 0x6be0d782dd1c59 0x329a16ec011019d 0x37cc2284431801e) (w 0x195c2e08b5d028a 0xbaa2bec65b010a 0x93417645b3840e 0x187c7c785c08c4b))) (q (q (w 0x24fe13c82f08c3f 0x33ba4e2ca431259 0x196a5aec82f0c3a 0x187432f4bed8d16) (w 0xbf47784ca78cb6 0x34e665381af125a 0x3bc469c82e71cd9 0x3e120d7c1af125a)) (q (w 0xb9e0db8191031e 0x3aaa69cc48f1ab1 0x14cc7748c231dae 0x3a747c8803f0022) (w 0x218a01fc1b51e9e 0x2e4c74e4c238c96 0x51c0a4828a9727 0x3866160885e9acf))))))))) (q (q (q (q (q (q (q (q (w 0x130a0cec2170339 0x361a399c0550e66 0x17fc1454e278f36 0x3c241e68b0f007e) (w 0x11ec2718b93095a 0xfb40da8066807f 0xbf441781270512 0x12b4784803f1cda)) (q (w 0xfe23d84e31726 0x16f455e85ff12d9 0xf345878f7d0b46 0xa3c0d88ef492db) (w 0x16f431085ff024a 0x3d3c1e68b0f1efa 0x138c5c984ad1e12 0x6443114e9588f6))) (q (q (w 0x11a456d83470a6a 0x298c01f8e950c6a 0x11ec2718b931e12 0x138c7198f76807f) (w 0x45201fc03f08f6 0x2c3c0bf89a11dc2 0x196c27c8ab705fa 0x120c594832b0cae)) (q (w 0x1a3c2bb8579008a 0x191c6bd447b835e 0x6bc3478b2908f6 0x6bc2bb8579007e) (w 0xa2c0628620807f 0x188e17e882f08f7 0x11ec32f4b9384da 0x38ce2168f7888f7)))) (q (q (q (w 0x3a565948b0f0caa 0x1254062817b1771 0x3a5674a865e9773 0x3d7a74ec621022e) (w 0x168c35a828904da 0xf241c84eab8cbe 0x3b841464ed7878a 0xfd42d186b51e1a)) (q (w 0x11424a83b51dae 0x2c3c21682fd1772 0x3a747558b0f1eda 0x13a45be4ed79772) (w 0x361c126821709ca 0x1841368dff1622 0x39825bec0631efa 0x168c35a83051546))) (q (q (w 0x3b5c74e80631efa 0xfc0d785790aee 0x3b5e17e8e6c807f 0x196a01fc03f1d56) (w 0xfc3478b291dae 0x2edc588403f835e 0x2ee474e4b11824e 0x3b3a5dbcb290d1e)) (q (w 0x2ca43478e9d16fa 0x38b401f81af0aee 0x1044302403f807e 0x20c1308c6b0b3e) (w 0x188432f46058b7a 0x9cc18c8f7a96fb 0x3a76089895914f6 0x20ae2e68f751055))))) (q (q (q (q (w 0x138c27284e91d39 0x18c24a80451b0e 0x20aa74ec17b00c2 0x2c944b986110836) (w 0x17343bb877d13ea 0x12542bc80450c72 0x20ae77681af0aee 0x2df432f85a31d3a)) (q (w 0x6bc2bb85791c2a 0x1a3c32d4e9d807e 0x3a760d78e9d1d57 0x385276bc3cd1ad1) (w 0x283a77ac03f035e 0x8c43be89731532 0x45254cc639045a 0x2a64183817b0296))) (q (q (w 0x45c7198d691dda 0x3a742bc8045007e 0x6bc2bb84951dea 0x168c28d882a9533) (w 0x383c77a8e9d1532 0x2e3c507482b835e 0x1df459289730c26 0x1ad431c85cd008a)) (q (w 0x3bb40d785770af2 0x3bd441585a30a36 0xf5403c482b9d3a 0xbc413c84b11533) (w 0x13a405c8f4b042a 0x49c6c3814d09ca 0x18842de8ecf02f6 0x6bc4158eab0cbe)))) (q (q (q (w 0x38cc6b48ece8173 0x146c767417b822e 0x146c32b417b82f6 0x2e40bd868f1d9e) (w 0x2e60d785771056 0x3daa0bdc1d103ed 0x1122415c03f0172 0x20ac7164b8f891e)) (q (w 0x4bc03d40b98172 0x54c3c986669057 0x1b3c5c1811d0e4e 0x24dc34c80df013a) (w 0x192c4fa853b0356 0x192c36b409d86ae 0x54e1078584823b 0x1b3e61182bf1575))) (q (q (w 0x47632f8d690239 0x45c08e8e331c1d 0x6bc2bb803f0172 0x1b5e163886e823b) (w 0x2b44163864710e1 0x2e401f811d1c5b 0xfe61fc8c82823b 0x21ca641c2cd10bd)) (q (w 0xf7c1fc42c7858e 0x322c3088a130356 0x25cc50b853b0a72 0x1ddc3be89f5164a) (w 0xb1c31c83df8b9a 0x4e464183930a12 0x2e408e85a30c42 0xb1e0d78577007e)))))) (q (q (q (q (q (w 0x474777851b1d55 0x272163c2c7035e 0xd641bb81cb0162 0x1bfc371800309ae) (w 0x1acc19d8bdf0df2 0x8ec20f80550d6e 0x284c50781a50356 0x184c30883e50a8e)) (q (w 0x285c29d85391916 0xf7c4fa8b2512e6 0x18e42e687770efa 0x188409c8c83058e) (w 0x4742d181e9094a 0x15dc1c9803f0172 0x37ca04ec1af0af2 0x4762268449188e))) (q (q (w 0xfc05c809d1c59 0x2e436b88a0813b 0x3cca04ec09d007e 0x27401f88a70172) (w 0x14ec49b8538807f 0x2e628d865a813b 0xfb4163cee108a1 0x195c17e8b0f07e6)) (q (w 0xb3443b43df8cb6 0x24b42bc8bb707cb 0x3bc40d78577007e 0xa221fcc03f125a) (w 0x249c495851b8d7a 0x39b417e826d0daf 0x24b41fc8ef1125a 0x24da01fc03f035e)))) (q (q (q (w 0x31cc4a141af8162 0x15121fcc5d10c16 0x8ec30941c5838a 0x25cc59285d10a8a) (w 0x1bfe06387de8477 0x1f7e3368b2f0965 0x1c22597c4f70ce1 0x3af400587990c36)) (q (w 0x2cbc3388ad7098a 0x7cc148461b8642 0x165c2c24291822a 0xf540dd4597825e) (w 0x19f401f41bb8a62 0x177e2ef8670976f 0x1142639caab007d 0x25f403c4c839c92))) (q (q (w 0x16d46394e2d863e 0x12cc7ac8f4898e7 0x38ce27b816902ca 0x1e9274ec3230ce5) (w 0x2b5c69085ed1c66 0x2aaa719c4f7165e 0x2ab230cc6710c32 0x2352556cec5001e)) (q (w 0x3b1647688e71452 0x186601f8bb70c31 0x3c3cc8a290ee5 0x17b4384800d0016) (w 0x193c76c4ef58b8a 0x2aac6b78ca69e9f 0x329e7a78e309557 0x31cc7198619098a))))) (q (q (q (q (w 0x2edc31c8775145e 0x17b47544619807e 0x2cbc7ac8ad71a42 0x35be15e888a98e7) (w 0x3da2754c57317dd 0x2aac5f74f4f8c9e 0x186601f86190ae6 0x28a2555c01307b1)) (q (w 0x31cc7194abf957e 0x3bd43384c7389ee 0x25cc690832115ae 0x31cc30c86390efa) (w 0xae2719c03f176e 0xc741908ad70016 0x15cc01f8d21063e 0xae630c8bb71c66))) (q (q (w 0x2e2c339800d0c35 0x13ec63986191dea 0x28bc3be897309fa 0x2edc15c86390eea) (w 0x328a15ccea9007e 0xae230dc31d1b1e 0x20d215cc61916ba 0x186a30cc8491e1e)) (q (w 0x193c462461b84e6 0x2ede3278b4096bb 0xc8c690cad71e95 0x19f42ef4d8f864a) (w 0x38ce0428ef68bbf 0xae401f867d11a2 0x389e1e98e269d53 0x19d418f83211a41)))) (q (q (q (w 0xc7c6e94d218cfa 0x3aa46908b6b1deb 0x12b215cc03f0572 0x5947244c839906) (w 0x320a690c4ad08a2 0x59433c4c7b98f6 0x3c3e30086789d53 0x44a722c26f1c89)) (q (w 0x27927afc15f02d2 0x263a7b6cf0501d2 0xf4c3cd4f7786e6 0x3bac72680789ef7) (w 0x3abe1be8eae9c9b 0x2304462895d1199 0x18024aec8cb119e 0x1ea7c2c07f00fa))) (q (q (w 0x3e3e20a84110696 0x2b8a7c8c2c11129 0x19e44a88ae38582 0x3e560da8aa29f27) (w 0x9ac256896d0955 0x39124b6c03f1f26 0x494671800d039e 0x18842c5858f0242)) (q (w 0x254425583cd1efa 0x25b476484ad066a 0x29ec4da41cf807e 0xf8e1f18f7e8b1f) (w 0x25b67be83cd0b31 0x1122722c2b51155 0x37547644f679ece 0x197c7be80a71a66))))))) (q (q (q (q (q (q (w 0x16441e685870c6a 0x73c25683350956 0x3b261e684aa839f 0x73e15c81cf0af1) (w 0x1b4653a86d11149 0x19e27a7cf4f1f21 0xc8c33c4f7f864a 0x39ae03f8e6a9f27)) (q (w 0x4c47cbcab70cbd 0x3e667bf8af91a66 0x22e27cdc64f1171 0x3e7e3278f9d856a) (w 0x3e8647d85c711fd 0x39127d1cd391af9 0x12b47cc8e459f3e 0x3e6615c81cf007e))) (q (q (w 0xf627cfc157119d 0x2940318c6106f2 0x3e52548cf591522 0x3e5c59f43038606) (w 0x27e43008a6f1dbe 0x15e425684ab0822 0xae40e78f991f0a 0x2e8c0a0817e9eb3)) (q (w 0x10445488df71afa 0x3d6425684ab1c92 0x3e647c285790aee 0x19d2548c2b9039e) (w 0x19fc255841113f2 0x2f2c4624f5999ea 0x232c46788c1119a 0x244c0bb88709f2b)))) (q (q (q (w 0x225415f88629f33 0x3e9e327888a9f4b 0xfc0e78f591521 0x3e4c7a541cf8572) (w 0x3df47024a919efe 0xfc54883cd0b16 0x39347a54f59839e 0x2a447024e4d9dba)) (q (w 0x2a460e7803f12a2 0x50c13781b1051d 0x195409287871522 0xcac7ac8e4d0c42) (w 0xcd415c8579039e 0x12ac1e684ad12a2 0x1b6c0d64a91807e 0x110405b81ae835b))) (q (q (w 0x1b6e32788d0835f 0x73c4688a911ded 0x39366ea82a09523 0x12b458981631cea) (w 0x20c0fb4edd866a 0xcd472984ac9eb3 0x17d476e8f4a9ca7 0x2a4401f88a70bee)) (q (w 0x206c7294edd839e 0x17d47a58edd1eff 0x73c548803f0bee 0x1cca0e7c1cf0426) (w 0x26547a54a91827e 0x11a404a84aa9dbb 0x2a4654884429f53 0x10fa3bdc77b0e05))))) (q (q (q (q (w 0x27a548c9d31522 0x3c4431a8d530a62 0xe27d5c81b04d6 0x67c50c4fad831a) (w 0xd5414582890156 0x3ebe32588c09433 0x576064849102b9 0x3a127d8ceed1241)) (q (w 0x2b9a7d9c19f0156 0x163a3a8cac30ea2 0x2a422c7c325128a 0x2d7c3a985b10b5e) (w 0x2392548c3551452 0x24aa573c8f506aa 0x27c3e84fb58c96 0x289651285429f6f))) (q (q (w 0x249a7dcc4890891 0x3ad27ddcebf0b8e 0x3bbc4954eb580fe 0x11c46d780369f7b) (w 0x12ac31a80950a66 0x2547484daf866a 0x35c27dfc4ad0956 0x192c78c4fc18d0e)) (q (w 0x21f415888aa9f87 0x3f1e7d58fc31f8b 0x3f260e78fc11f79 0x16945618cb10a75) (w 0x16945614fcb924e 0x3f1e7e38e6c9f9b 0x3c0e1ec80631e05 0x3ea47e7c63b0655)))) (q (q (q (w 0x3f4e0e785751fa3 0x2c3a7eacf791ef9 0x23d450c8fd79d92 0x27f27ecc26b11ca) (w 0x230c46088c909a2 0x15d47ec864b118a 0x3f4c0e78b290d12 0x3f4e7368fc91f8e)) (q (w 0x73c7ecc5751f7d 0x230471488c89fb7 0x38a62e6864b118a 0x1c044d982951421) (w 0xdc42128b3917b6 0x23d448c88bf06aa 0xa56714890311ca 0x195c58783ed0955))) (q (q (w 0x2482714c6890cb6 0x3f4c7d84fdd8c96 0x3f6c14a8fb09fa7 0x3f4c7e48fc70aea) (w 0x1d5a7e3c1cf1c52 0x2141b884d10bae 0x308446288c11192 0x15ec3438fc71d46)) (q (w 0x187c32b4fc9839e 0x15ec3438fc917da 0x15bc7de4bed839e 0x218a2b7c1cf17da) (w 0x3084567887d0586 0x73c61d8fc717db 0x15be7e38f130ade 0x3ef27e4c6890655)))))) (q (q (q (q (q (w 0x15be0e7856f0ae2 0x30847e9c2bd10f9 0x3f7e7e38fdb959e 0x239c47586b91d89) (w 0x2a4447c4ec591aa 0x3f863e3884511b6 0xd54212808f1d11 0x17347628fe11f5e)) (q (w 0x28446138a36811f 0x39b406a89b3066a 0x109459c8bdb0e02 0x23d448c837106aa) (w 0x1294047890311ca 0x3f7c2ba856f1f62 0xafc432456f839e 0x15d47e8856e946f))) (q (q (w 0x73c7e481cf1fbe 0x3a2614a8fbc8adf 0x3f7c2ba85711f62 0x22427d7c56f039e) (w 0x3f7a614c8a91852 0x15bc0e78faf1fb2 0xf4c1d884368adf 0x5140a484af0a4e)) (q (w 0x8d439083070b86 0x1a2432d86570c3e 0xec60e78fc70ade 0x12722b7c0ef1aa5) (w 0x327230fc6410216 0x2b0c43c4faf857e 0x3f262d288a29f8f 0x226c4418dd711f9)))) (q (q (q (w 0x223415e88a49fa3 0x3f7e327891a9fb3 0x19ec1954fe19196 0xaa44574fe3839e) (w 0x3f9e15488b69fcb 0x21a21d8cfe30761 0x188478b4869857e 0x12b42248143022e)) (q (w 0xec452b863b089a 0x165414541cf839e 0x2840a180ce8763 0x5a47a484b28b2b) (w 0x1e9624087a502ca 0x19e229bc5370505 0x9746f44f499cd6 0x168c3084fe396aa))) (q (q (w 0xaa4159885e9fd3 0x2b5c2f687a49fd7 0x38aa3d2c6710cea 0x193c3c14fed8c9e) (w 0x38bc0058fef9682 0x219a7f8cdd1064a 0x73c37a4867857e 0x218c15988aa9fe7)) (q (w 0x3fde7f98e6c9feb 0x35827fcc1cf0d3d 0xb0c4464ffb8b4a 0x23927fec8a510e6) (w 0x240c490891913aa 0x400615f88a89fff 0x3ffc495500390ee 0x23c47d4fff91ea))))) (q (q (q (q (w 0x3dde7bb8544a00b 0x170a803c86f10c2 0x514183500987da 0x22da805d0090cbe) (w 0x16542564e999d32 0x1761b5805ca01b 0x2b362358acd08e1 0x3ce412f825b104d)) (q (w 0x2b8426784d30ed6 0x2f2c2128e21144a 0x24ac47285c706e2 0x207442c89271232) (w 0x237279cc9031242 0x244448e891b1ff6 0x309c51c500f91da 0x1c0419a80d51366))) (q (q (w 0x3a241aa8b3917b6 0x240c490837111ea 0x400c5ce88e5084a 0x3fe449581cf1fee) (w 0x22fa51ccff31232 0x162c7ea4e898566 0x18d425583e914c6 0x28e47fc8e8904d6)) (q (w 0x2e747f988771fee 0x33645144a39839e 0x26cc4d885391422 0x134c381870113ea) (w 0x27f41aa8b39099e 0x239426084bf06e2 0x24644958a391ffe 0x24843ed881d10b2)))) (q (q (q (w 0x3fcc7fc890311ea 0x336615f88949473 0x73c5ce86cf1471 0xf34587828a9fff) (w 0x9ac25684ab0b2a 0x26f45eb50119fee 0x218c45585cd09a2 0x192c46588c9118a)) (q (w 0x28e47fc8eef2022 0x26f60e78b9d1ffe 0x12947de808f1dd9 0x3fe47f98a39137a) (w 0x124c1e98436937b 0x52431e84af0a4e 0x195c3908621028a 0x28e63448e290cb6))) (q (q (w 0x2ba47d484852005 0x3fe47fb8a39137a 0x192c714cff3039e 0x197c7388acc9f7b) (w 0x35842d184ab095a 0x230c46488c10b9a 0x38a471a8fbd1196 0x26f45748fa9090a)) (q (w 0x73c7fc8ff71472 0x3efc1358dae959b 0x28e44de8acd15d2 0x26f60e78ff91fee) (w 0x2251cc64f11dd 0x3bda566c67d1b1e 0x2bc41608d8f937a 0x38a61928b409b5f)))))))) (q (q (q (q (q (q (q (w 0x36bc738cf9111a1 0xb0461c4daf937a 0x26f46d785df1d16 0xc542ed86669b5f) (w 0x26f46d78e708bb7 0x20642d2809c9b5f 0x250a7dec92910aa 0x17440e24ff38b9e)) (q (w 0x3fde0b8850e838b 0xc8c6d14ff989a6 0x1e1a7ffc6f703a2 0xc8c5e15011866a) (w 0x9dc07282a1064a 0x223c0228fff2022 0x363c45382bd1cea 0x229c74582bf10ea))) (q (q (w 0x36be6d789bd039e 0x192c49285df1259 0x71434850138c9e 0x7163588a7f1286) (w 0x3b7a0adc15b1df5 0xf7419e4edf85be 0x8f6040823c867b 0xffa734c4131cd1)) (q (w 0x139c67a43dd87ba 0x16e629985b887ff 0x362255cc52f1571 0x9bc6b94d89846a) (w 0x3af60b68ebc9df7 0x38b27ddc5411f75 0x122c77c4e2d8bee 0x405e27b84aaa02b)))) (q (q (q (w 0x3a7a3a6c4b50e99 0xb3c5f54e9f8a5a 0x163e12a858e859f 0x33025d6c26d1759) (w 0x9b46c64cc18982 0x369653d8da49b1b 0x36ea71fc52f1c7d 0x6c6f44dbb8bf6)) (q (w 0x3b9e0b28ee69bd3 0x3cfa76aced50891 0x18cc7944f3f84da 0x15be13b856e9e53) (w 0x37f209bcd39026d 0x2c440334dfd8122 0x80e10184489623 0xf427f1c01b1fc5))) (q (q (w 0x9342d08e4f07da 0xf4614285610cb2 0x14ac278867302da 0x17bc341867109ce) (w 0x406e3458d70a033 0x2824338850107a1 0x17bc597852b19ae 0x2c7613b8b1c87a3)) (q (w 0x3a7a597c6091f75 0x16f43314e9f870e 0x36ee1918dba8cc7 0x39fa6f4c0891bd1) (w 0x37547734e7f89f2 0x3ca613d8f289dcf 0x37f22b7c0110add 0x36847b64dfd94f6))))) (q (q (q (q (w 0x3a2c2ef8d8e9edb 0x26c26c7c9bd11a2 0x1c0c4fa89d30502 0x363c49483551672) (w 0x238c1b8891711e6 0x2404468827f1b5e 0x332a140c9bd123e 0x1d8c62c4ccb8b62)) (q (w 0x363e5f98ccb0d62 0x2ef624a84331779 0x3ccc24a81790a49 0x17d45488f4b11c6) (w 0xffc33f85c50bee 0x1b6c4928ecf125a 0x1f5c25290131252 0x2404479891f10aa))) (q (q (w 0xa044de88d10a12 0xffe00a827c8503 0x2dfa292c9750139 0xaf44404b7f8d0e) (w 0xafc15e885c9b5f 0x21415e8fa69d9f 0x3eee24e86409f4f 0x3e9e5bf86811f4d)) (q (w 0x3e9c13f8b7f1841 0xc8c5bf8ea69f4f 0x13ec27e8b411ba6 0x1a1c0428e6e9d4f) (w 0x27d4013501391a6 0x3e9c7539012a03b 0x25ac7dd4ea78502 0x3eee3228dae9f4f)))) (q (q (q (w 0x2a562e385a51529 0x2c809c00d0f19 0xda43cf8fe5146a 0x2a5447786570b76) (w 0x3c5446a838f06e2 0x13f427d88e71f76 0x23c474d88670cf6 0x3f9615f88609f77)) (q (w 0x3b3a7ecc27f1fb1 0x22ea767c67b1f4e 0x193c46f501f8552 0x22b2811c9fd2043) (w 0x19144d282a913fa 0x269633d901f1536 0xd54535901d0e49 0x343b9501d91c2))) (q (q (w 0x408280fc00b001e 0x10c2810d01f146a 0x1714339832313fa 0x407481083710eae) (w 0x26964d2867b12ee 0x235c810c5c71ff5 0x22c451a897711fa 0x19ec3cc88f90552)) (q (w 0x13f476789a511fe 0x3a9c7dd84c509f6 0x192c80149a58502 0x5845cf4ecf84fe) (w 0x15d4204850702d6 0x2392812c499008a 0x192c48c892b13fa 0x23fc8028902a04f)))))) (q (q (q (q (q (w 0x30847679025204e 0x131413f84a5134a 0x26961408ea71f76 0x3e9c7ddc2c910f9) (w 0x39ba802c8630cf6 0x313c1508dd507aa 0x39ba813c16d02d6 0x12c437682a117aa)) (q (w 0x2d04196840f0dee 0x3f6c46989a7204e 0x9fc8028a531fea 0x1b0e36189429cdf) (w 0x28d476c8b311f29 0x2d0415488ab12ee 0x131427d84fd0cf6 0x23c8128fda9663))) (q (q (w 0x2cc446988cf094a 0x9fc75389a51cde 0x17b4339408f8502 0x3c80949a58d02) (w 0x17dc51c4b318016 0x32741568cd29cdf 0x3e564fe901e9d4f 0x193c48d8a351fcd)) (q (w 0x13ec465867b0e12 0x23c4658fdd09fa 0x10d4314408f8502 0xafc43b44358c5e) (w 0x32e62498cb88c5f 0x1a2432b85b51cd9 0x3f9e2ba863c9fb7 0x124c32582bd1122)))) (q (q (q (w 0x125c76750058d12 0x3f6c80284370a52 0x9fc39083070292 0x1a2432b865b046a) (w 0xa0404784e709ca 0x176426e8c36886f 0x2b844e885391996 0x18443b587670e96)) (q (w 0x14a4467841b0b9a 0x1ecc3fa84931972 0x168c34488d31062 0x16d42eb8aae8a53) (w 0x233a2ebc5a31186 0x1ca44b985d7142a 0x52429488c114d6 0x196c11a83070272))) (q (q (w 0x230c13f86890cae 0x23145a0823911a6 0x139427484c5086e 0x3ec4140808f09ce) (w 0x23e140808f09ce 0x38ca21bc1250299 0x90c0fb45298cfa 0xf543cd85a10372)) (q (w 0xa7c07286330f0e 0x1140ea86f7054a 0xaf473a888f0646 0x238c32789250bee) (w 0x21d42628b6b13fa 0x3a2c2948929057e 0x2344140891f04fe 0x23c47989171202))))) (q (q (q (q (w 0x90c2738e8c8487 0x2a52121c08f0502 0x239c46a8f1506e2 0x1d442ba88808503) (w 0x100a294c8af0c7e 0xa04294832300be 0x2ca447785c70b4a 0x2cc47e0867b11e2)) (q (w 0x3a6c4de84fb09fa 0x2bc202fc2431132 0xa063408fc1010a 0xa061408fc11871) (w 0x217c32289fd112d 0x224c15888790566 0x263c4b74529914a 0x15d4811901c8baf))) (q (q (w 0xac442e479b8c7e 0x1e6c6c28f9b0566 0x3942294c5291652 0x14a6294889f1652) (w 0x235c3a8896b1105 0x23f42e390210b4a 0x23e447f88b11652 0x2bc2294c5291136)) (q (w 0x19ec2948c41146a 0x1e6e26284fb09fa 0x40747b683231f29 0x285633d896b1f4e) (w 0x196c56d814b019d 0x9ac6c286351e22 0x1fec5484a959652 0x236c80e87c7108a)))) (q (q (q (w 0x2ca454a896b142a 0x19ec29484a50f36 0x1e6e26284fb09fa 0x2a543e3c3231b41) (w 0x1e6c33d889b0f32 0x13ec27e867b0a52 0x14a614089bd098a 0x192c3cdce8910ed)) (q (w 0x14a47da8295204a 0x90c4de805f0502 0x1fee15888b8852b 0x90c02f85291f85) (w 0x6f434a4295852a 0x285655d88a88d2b 0x103c81286ed0961 0x28440b589a714f6))) (q (q (w 0x116c39489730c96 0x27940de80d5098a 0x269c34b8a150806 0x39b254ac529137a) (w 0x298440380c518d6 0x79400881970326 0x2a54610840313ca 0x269c34b828114a6)) (q (w 0x1a52530c9bd0a52 0x240c47f8403061e 0x1a5c14a8a611136 0x17c1408529134e) (w 0x17e4de84c50486 0x2304140c67b12d5 0x233c46288c313fa 0x16943a842959192))))))) (q (q (q (q (q (q (w 0x2ca446685c70a53 0x131414a887d0cf6 0x3f0446788ab137a 0x115c1ba8f76852b) (w 0x1e4c3938ae11706 0x234c2e683130cce 0x22ac7e088cf052a 0x20c43d989bd098a)) (q (w 0x257a14ac8c51192 0x2d04191840304a6 0x1a564de84fb09fa 0x2e0c3948973141d) (w 0x100c4f281bd01aa 0x1a544d388d30d2e 0x232414a8fc1119e 0x90c02f88c5112a))) (q (q (w 0x2ca47ef405f937a 0x1f4214ac8a10cf6 0x232a34ac4410156 0x17c4658fdd052a) (w 0xacc438405f8486 0x3f5c14542959172 0x394c19286f68ea3 0x2a5672484ac94c3)) (q (w 0x2986135875114c2 0xa84624880b1f6d 0x2dac578cda104d6 0x9bc8084c378cda) (w 0x33b23a8c75104e2 0x20cc2998b0f0caa 0x9ac74287d10516 0x3dfc54a4c499652)))) (q (q (q (w 0x3f5c32f4a959892 0x21d43a880c50c42 0x56c25847518566 0x200c3c3810b07aa) (w 0x12c20adc27104de 0x333c1e68ba31bee 0x56c23d8305161e 0x6ec3c3415b808a)) (q (w 0x2ec06286211dd6 0x13ec27e866902b6 0x21d475b888f0ea2 0x249459488bd0566) (w 0x247c4fe88e30c9e 0x23446ee8929122e 0x23cc4808243114e 0x298454a415b80be))) (q (q (w 0x17c12188a714c3 0x2494594815b186e 0x90c45388d10c9e 0x1d4445e415b80be) (w 0x24940ad84c514c2 0x90c45388d10c9e 0x9140f3415b80be 0x3a2a0f3c20103fa)) (q (w 0x17e02f88d102b6 0x56e4de84e71871 0x1a24121cb291cd9 0x56c122c9bd09ce) (w 0x56c122889482b7 0x9163438cee82b7 0x29fa3a8c63700be 0x176c26e86bb169a))))) (q (q (q (q (w 0x1cf43b58793191e 0xd62530c75706ea 0x28a42a18c1906e6 0x2a561ea85a086b3) (w 0x17dc10a8e2d0a62 0x30de1ea8f3c969b 0x342261cc49913d5 0x2d365a6827b025e)) (q (w 0x160c4d9818912dd 0x316c53683dd0e32 0x1b9437380b71982 0x107c2e3894317be) (w 0x1514515809c8dcb 0x160c10281890002 0xdcc374870f0782 0x1b9e3ab86b700aa))) (q (q (w 0x171c46a896b1cc9 0x2b8447388ef1796 0x18444b58f149457 0x171c5158e650ed6) (w 0x19ec47688f111de 0x238432288729457 0x223429c8355057e 0x2172446c74b15ee)) (q (w 0x2bdc4b582bf12ee 0xaa403a88ac94db 0x29b446f896f037a 0x29b633d853906aa) (w 0x237415f864510dd 0x246c5868a851112 0x1d2c570888d14da 0x17144b0488d8cf6)))) (q (q (q (w 0x2384536c4c5155e 0x3f62624c67b203a 0x19ec48e8c4912d6 0x97412d86e49893) (w 0x32e62e386130c22 0x29dc41088710fca 0x1b943084a77803a 0xafc41088710b8e)) (q (w 0x8ec2a38a171996 0x1c6438f89b3130a 0x237a38ccff914ee 0x1edc3fc88351972) (w 0x27547fc87190c8a 0xbc0188cc68c8b 0x142c3734a778066 0x184c308825d083e))) (q (q (w 0x29dc41a88df0b8e 0x27f2373c4c1097e 0x96c3094a6d94da 0x1edc46f86e70b8e) (w 0x191633d864512d6 0x2d5430885c71115 0x1c664bb87188dcf 0x96c10280010139)) (q (w 0x6242a2875313ea 0x1c3c37483c10b06 0x9741b980550d6e 0x375c30987570f4e) (w 0x142c2608d6f0b8e 0x107c211808d14ee 0x171c6eb409d8dce 0x27438c887f11be)))))) (q (q (q (q (w 0x27633d8a6d0c8a 0x270418e82a918ed 0x2a142e2874f0ce6 0xa0446e8ffb06aa) (w 0xaf444441898cf6 0x27448d81890847 0x1cf43af876b1892 0x27651582d3111a)) (q (w 0x3e8446b896b1fa1 0x23ec47f88fd2042 0xb8c515867b013a 0x62656d8c56813b) (w 0x168c3a884a50139 0x17c33d86570172 0x25ac44b409d8c6e 0x19164508a75155e))) (q (q (w 0x2b8429d81eb0a89 0x21e47e3876b0e96 0x226c44c88a50c8a 0x1d4404e8a751142) (w 0x19ec32b80b90b46 0x2f2a04ec63700be 0x7ae2e384250f22 0x15d4321849910cd)) (q (w 0x1b9e6598af68c8b 0x173476286451b5d 0x27447688f511e2 0x2e7443946458ea2) (w 0x238438cc2bf0aea 0x1c623afc72714d6 0x88468647198ea2 0x14e44d88a8b072e)))) (q (q (w 0x1ca44fa89d30e0e 0x115c1aa84210e4a 0x1cf438c8e2311c2 0x21443e981e90ebe) (w 0x24547128cc1123a 0x3f643a8809d0c8a 0x9cc15144218ea2 0x2b8415f90068e33)) (q (w 0x2fe43b68c8a8ebf 0x15140de87190ebe 0x1c9c57089bf0a86 0x13445c185cd01aa) (w 0x1c9c50b8c390c5e 0x1d7e31b805f0e96 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696116740),(2,1153058408503091397),(3,1540284404982276118),(4,140203907596478),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(14,22817710085),(17,140204444491992),(18,140204444491989),(19,23892852804),(20,1540300897656692758),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,1144050660432199899),(32,145138219417609),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(42,15089778950057228369924),(43,819753550150434983),(44,69521056871586679282237592),(45,810737553594581141),(46,8560194581487600410695),(47,69521499755592179791642744),(51,13691617436),(55,14942214005766452543494),(56,968374537145335961),(57,968374537346662553),(58,140200283398310),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,16107577515),(66,17181843691),(71,616563660879385009243066138677),(72,113261375971486),(73,16712081643),(74,126457461932231),(76,76773837017012310849601686),(77,1540282755445907475),(78,631424684154326151498489823412),(79,106663500767381),(87,4828646273487268707177574572442548048733716484),(92,140753395081403),(102,810733705035423890),(103,954848893111279762),(104,954862087519248530),(105,614085967338297851005363200147),(107,1481740908562669641),(113,10256632915856673923090),(121,819742003801809042),(122,963857191877664914),(123,963870386419851410),(139,129758010237125),(140,94569275646117),(141,9187550532427431878822),(142,8634062633576015757464),(155,7859218301190354968628),(158,12987016787982039982109),(168,2292105426830165765949484571869188),(169,8670956106328527184019),(170,117269973957713831009583108),(171,66528037658660),(172,544992186069606473),(173,75264118786714899429408820),(174,616558824954601489610138919048),(189,6752301057431852834952),(190,88521290514584),(191,123156108132508),(192,123156108132504),(193,9445881502952087322776),(196,128658296987795),(197,1878024136908111907),(204,103915862737067),(205,71939794188730202393526444),(206,71032730672951778725888163),(208,188186834760201105790816354310),(214,15089670863666976956450),(215,841827035144166993446876348422),(219,94569275629730),(220,98967590576290),(221,129758144454851),(223,1612349146650714147),(225,88255385108873683681992741),(226,32702359267591966461027046038783956510260336836612),(229,10846928735012546469922),(230,15168102581),(231,1049465171914481850),(241,819750800968704162),(242,1035923583082487970),(243,70126183859670450447859848),(245,34156139382774986936344649),(247,131407344656581),(248,589329282504779927391449628818),(253,959373385271623826),(257,8634125685620267983034),(262,132506923401403),(265,136355146842232),(268,589330793994077818007768629410),(273,12080996517),(283,126455917781094),(285,1914091971288031279),(286,932356736383549611),(287,66526158290973),(288,118478825850720236066701318),(289,140754535530677),(290,16712081595),(307,131953275027628),(308,131953275011240),(320,140204444295337),(322,113262516822174),(328,576945347238037414245242708116),(330,128655075508330),(331,195720653922372),(332,71939609680754869964038323),(333,124257096229015),(348,1117025214377279707),(355,986405429940093114),(359,6936795519216956711033),(363,15503630499),(364,589330491430581521023703023778),(366,954852741670437013),(369,15033917536),(371,584378731015118026148848926885),(380,102816485318825),(381,112162871140533),(385,100617462063273),(389,16644489396),(392,17114800364),(404,139650796044470),(405,17181688027),(410,129207516225731),(414,1486237360290619461),(416,855786745283059866),(423,66526628192276),(425,8781713157805590405283),(428,61151749710963539121665049607547813957),(433,112163609419970),(434,116561655931074),(435,116561924366530),(436,116561924391109),(438,1540282755446284355),(443,12027664488512367419458),(453,963883583378350274),(454,1035941177416278210),(455,1035945575865450695),(456,1035945575865442498),(468,1541591888941272553707278082113540),(471,12215189625),(472,12544632746370189197397),(479,130305752391836),(488,1153061708111864023),(491,39881586526911834102938031823738617940),(494,1486240109874995269),(495,140752186941621),(496,5050909321196418182810300444950690),(497,23891517517),(498,139648178307193),(499,128658297020563),(500,131956429430987),(508,533621239656033187857368314968307694436358),(509,12396711969873451384904),(511,7195067958345055232146),(512,1035952722691031239),(513,104465887043750),(515,963885232645791938),(516,8560293671679284551816),(526,12987079838375816536096),(528,41376886877677680612964092353398366261),(529,126455112319029),(531,12396644407632502292552),(536,1008919577906888800),(538,633898146676441619514552549552),(539,8080520668986196787347),(540,1080987069898670284),(541,1080987069898670280),(546,1531274456545697812),(551,959377234703327385),(570,118211795820740),(573,1058449278673240217),(591,614085967338297850455674658953),(605,1531273906789916740),(622,1720444884026581023),(623,7822234736652945916055),(624,136903493492905),(630,1855536379099480096),(648,279807093454717276362448961568),(652,9408807852129016660127),(653,6936791021112001437803),(654,72542522829856867729309832),(658,7221379650771100442851810400665606),(660,4169459615448154169385),(667,11363685279701645303828),(671,1603340846676647972),(675,24025817095),(683,77077839584549566758051999),(695,1035946124077498515),(702,140753663385813),(706,986391685037899923),(708,9150409311109021220904),(710,130307899932843),(711,9408915951165329825973),(713,5172628539734807906794770336891055),(714,116558635663509),(715,71032767724088454567911571),(725,195720251088973),(726,195720250826797),(729,7010609527555859275949),(731,927842139895029918),(732,8892402629444485013660),(736,16175177884),(747,487303126946697211152093293777500405628932),(748,1612358492499927119),(749,1720444883556876335),(750,846776247694762153),(751,140203907703006),(766,8707822577826521374876),(767,112161730027669),(770,5152326321579259692758757990015132),(771,559603305986690145413538037923),(774,7600869301969377763383),(780,1477307135977652241),(781,77380661380294631497326750),(783,42540346739770440152377429759517425800),(784,15906726044),(785,1058448728917426329),(786,6936818042713390014618),(787,140203773493471),(790,71939757254703061325463722),(791,139648178307125),(792,1058450378587398298),(802,5050889511435263746699718304628789),(809,1801509127295025210),(812,8781690634858308944030),(814,1062959475772563528),(817,1058456975657246874),(838,66526628192333),(840,14351864145614343290884),(841,27649736740),(842,102765373190331266228781141),(843,1144036913717919918),(844,14794631044877875544068),(845,16175161569),(846,66526628192329),(847,16712081640),(848,17114603708),(849,3514709),(850,3547457),(851,3579091739247999639577),(854,3252489),(855,16712081639),(856,14499483139698522718212),(857,14610163604140780027908),(858,11073953900),(859,14942204997467551956996),(860,13245334258707493216329),(861,14351918195407746891782),(862,90717830389867),(863,14610172612439680614406),(864,2555846080552074081696962081587204),(865,2555846080552147868674356565639174),(866,3514711),(867,3547417),(868,3186967),(869,1148554809681051849),(870,1040455772025512107),(871,102266662223999),(872,911196413097328913449830744112),(873,3186987),(874,3219749),(875,628946084140073060143002009721),(877,136351925076075),(878,8120729636),(879,195720318197837),(880,195720317820963),(882,148923837599656086343697240546948640000628979759978889642988584964),(883,508967238280585257),(885,3416373),(886,117658147291287),(888,3285329),(889,106663500726289),(890,17114800360),(891,104465886945443),(893,71939646596776409353797790),(894,3252551),(895,117111478526105),(898,3449161),(899,3481929),(900,1035941175671111782),(901,3187019),(902,981891382267494490),(906,873800593164091450),(908,102816619479190),(909,194069977014345),(910,3449173),(912,112712626946228),(913,1860056470931497033),(915,3449175),(917,873790697559441448),(921,237712598388855283939478208516),(922,15168135349),(923,127008827916394),(928,3514721),(929,873787398353469464),(932,207264250781718),(933,3449189),(934,12986944727088997507152),(936,75264524637605268425457876),(938,1896075923175432265),(939,495452590168531014),(941,7010605019008228155546),(942,3416427),(943,2580912578930272568327563351238445417213411985268778131509),(945,118780540864369113610452996),(946,873797294629208116),(951,1585355586030764112),(953,900826588974825544),(956,2891897),(957,180875367620644),(961,1053948976305422442),(962,1144020968852832382),(963,1116999371088609400),(964,1008912980031717472),(965,873798394140835894),(966,954869784503271508),(967,4685981960310501318729),(972,963883581633183830),(973,139650191786110),(974,56494157425060838851384654040859222020),(975,1058466322244468931),(976,900826590115070006),(978,5192928283219387810074863796429015),(980,986407080079646870),(982,1540284404982276166),(984,12618036870511374032969),(986,1724175665335251888982071854546948),(988,70729982767761952366329962),(989,1736709),(990,136904701452441),(992,100065961246871),(994,136904701550793),(995,1148518522441556137),(996,8892393622247847977167),(998,103915124465826),(1000,815249400364548244),(1002,229254349103172),(1004,9408879933363896836265),(1006,140203907670206),(1007,636378257294269630332454396066),(1008,117110136438931),(1009,8781690634857503539346),(1011,193529079644177),(1013,118210252169363),(1015,12215189656),(1017,846776247292067988),(1019,12617949347),(1021,128655075131433),(1023,1071984270166769859),(1025,1004420376862843026),(1027,1004420374849577106),(1029,15772180658),(1031,9482711950605160300746),(1033,1080963976328511541),(1035,15168086179),(1037,15772065955),(1039,1053942376886517823),(1041,544982288719847449),(1043,193132550251319538200571092998),(1045,8080606256072827879579),(1047,15839223989),(1049,11476992165),(1051,1148521271623344298),(1053,123709488275604),(1055,1062978718233223331),(1057,981897980142665818),(1059,1071983718196175011),(1061,1085494518957334697),(1063,8670987650768714547362),(1065,569483248557709473859642834972),(1067,64684431255924476971516053),(1069,4169446102449645084745),(1076,117657945423925),(1078,102766959763450588979527748),(1175,2089303612203088261587729672962052),(1176,12215287929),(1177,846776797450502265),(1178,9372026984762365960366),(1179,210470662604424519479910858758),(1180,8560329690579088072873),(1181,972895730301067417),(1182,13208868674100882366502),(1183,846779545692692634),(1184,15033172059),(1185,14462598659850004201478),(1186,131405465313438),(1187,2089281327771555914135819929124868),(1188,8338914723447854104771),(1189,1121523315708190921),(1190,1148554810352320734),(1191,140202431078602),(1192,140203504918735),(1193,972895730032459922),(1194,227056533954630),(1195,1148548761293119647),(1196,65289890285396626838331528),(1197,3375225),(1198,594281949503896141948596985914),(1199,140204444598462),(1200,140204444598494),(1201,70126220951329077374369958),(1202,17114693857),(1203,123157382897760),(1204,131404995747998),(1205,140754200109225),(1206,8781713157805590667445),(1207,1612350796187099174),(1208,3468402264857574424644),(1209,3481959),(1210,1531274456545533971),(1211,140754200109209),(1212,1121523314097201315),(1213,8633995072433504403602),(1214,1071985916682657955),(1215,15772475570),(1216,17114800316),(1217,186923151433801),(1218,3481957),(1219,123157517115488),(1220,25300926532),(1221,122060489056403),(1222,8080520683831013138586),(1223,2089303614319446410256819423412228),(1224,2924665),(1225,140203907727582),(1226,140203907596495),(1227,15503605923),(1228,122060489089183),(1229,77380661335267983220039870),(1230,1071985917487964323),(1231,999919526484598963),(1232,17181548747),(1233,131406539481295),(1234,1148554810351927471),(1235,1144037465621446831),(1236,1148549312122773662),(1237,1121518367436087446),(1238,140754200305817),(1239,140204444491929),(1240,195718774595620),(1241,3383655),(1242,100617462005910),(1243,1540282755446136857),(1244,8560149533948669902984),(1245,1540287703718486095),(1246,9187514498682141180090),(1247,1612476689999913039),(1248,3514697),(1249,70125667485961969869537416),(1250,231464245330046),(1251,3252519),(1252,3088713),(1253,1148538315932745878),(1254,3088753),(1255,66527836299334),(1256,3383679),(1257,3416405),(1258,34155954870292205582065737),(1259,22885007428),(1260,1153058409308496073),(1261,986406529182982294),(1262,140754200223957),(1263,12987079838376689066064),(1264,118761551667395),(1265,1058466323385409690),(1266,104465887043734),(1267,104466155479194),(1268,129207314702490),(1269,136903694819497),(1270,3449209),(1271,118761551667401),(1272,1076469725167837367),(1273,7600914342914796363934),(1274,3416421),(1275,13171335596735547645977),(1276,8855513644349823500479),(1277,1153058409979633880),(1278,34155954870293305093693513),(1279,29319845709414273399390228),(1280,1044962120432017571),(1281,3137657),(1282,8781695141208057897161),(1283,1153061707843354831),(1284,1153061707843297487),(1285,1148521271623344282),(1286,8781695141208057634985),(1287,1612358493171146790),(1288,108208232837444331050614822),(1289,1612358493171146822),(1290,139650460450868),(1291,2916357),(1292,846776247694041161),(1293,8080529691030267969683),(1294,1035941177416278213),(1295,2892117),(1296,67103463594872390540550306),(1297,696325),(1298,4058747610963085148168),(1299,12987016787982039982112),(1300,1612349146651091017),(1302,12581188418360430002249),(1303,3383639),(1304,1148554810352296158),(1305,136904768675993),(1306,1153061708111470767),(1307,109961363914805),(1308,128657088217147),(1309,414377899526103081),(1310,66526628192324),(1311,12986944727639021772832),(1312,3473529),(1313,3448953),(1314,1153061708111790287),(1315,1153061708111732943),(1316,66526158290964),(1317,824256599686406294),(1318,8302039254095380144290),(1319,67707815797175520949682326),(1320,9372067505057135509588),(1321,76775645059171102991573206),(1322,77380144830941916288123055),(1323,1153058408503091386),(1324,8781695141208057569443),(1325,1085495069048692899),(1326,1044962120431952035),(1327,8560329682332281020552),(1328,38365834231082217119950820412320787017032888532996),(1329,14228742341),(1330,196269000269892),(1331,59379802611785),(1332,1612358492768493606),(1333,1540287703718486089),(1335,855784546461147305),(1336,8121057348),(1337,195720318197833),(1338,8855491124149307170868),(1339,6912925703),(1340,8781708649256550129839),(1341,113261375897751),(1342,1603328201487458345),(1343,14315015698961427202052),(1344,13577312604388260913200),(1345,1531277205727518788),(1346,1603343596932210761),(1347,812161209806789387997778976838),(1348,196823789453415),(1349,1531270607113986073),(1350,2097261),(1351,1153061707239186583),(1352,18777576760563004021777789822957649924),(1353,13577312605488510935113),(1354,8781708649257691013290),(1355,34156213174254881401921609),(1356,8670956114574058995858),(1357,12215189557),(1358,1540278906014588953),(1359,837761893560393765),(1360,122060488761491),(1361,103366375415972),(1362,1053968769662468258),(1363,102816485245076),(1364,59379332751380),(1365,1053955576194228371),(1366,4746633558828223189341617905713308),(1367,4058770141606545367113),(1368,12987016787982039982105),(1369,71032472540147332377280711),(1370,486439342995439636),(1371,131957302050973),(1372,1071983718196240547),(1373,102266662019124),(1374,8121057316),(1375,108208306737015008109715529),(1376,66526158331940),(1377,1657386792662171689),(1378,8560329681232299581576),(1379,106389641527147773230243913),(1380,109963243364424),(1381,1697919189106991177),(1382,77078171670982740510433400),(1383,1144016572014460980),(1384,128654941085748),(1385,17114800344),(1386,3579091739247865405465),(1387,1153061708514418895),(1388,3800452668132514504777),(1390,7969961814378463568008),(1391,1071986469458731210),(1392,3449191),(1393,9408767324130752495737),(1394,12987016787982040137801),(1395,1144030867007455301),(1396,136904768676041),(1397,4464621025928227291209),(1398,23892697156),(1399,4169401061505434820681),(1400,1058450378319110319),(1401,1040435979809480854),(1402,140754200223897),(1404,128658296758419),(1405,968391031162069145),(1406,102266661724212),(1407,1612350796187099206),(1408,7969952806079697199240),(1409,855787295844245658),(1410,2892119),(1411,188026622558295),(1412,1540314091997552710),(1413,128654940790836),(1414,1603343596931948585),(1415,13691756725),(1416,71637525768281903221612716),(1417,14698406047),(1418,139653681676340),(1419,1148544913472209071),(1420,963877533245440151),(1421,12987016787981905764377),(1422,968378385771577491),(1423,17181401269),(1424,8338802119712133365814),(1425,99136086636484344456749124),(1426,3481969),(1427,130307363242181),(1428,17181794485),(1429,131956026589296),(1430,109963645902920),(1431,1144042955796766823),(1432,954876382378442836),(1433,140203907670238),(1434,71939794188730202729169068),(1435,119858982232154),(1436,12101573072443377524806),(1437,1697919189308506192),(1438,1153061708111864030),(1439,837767947586076827),(1440,927843789497942074),(1441,71032767728592055201939643),(1442,109409528037479),(1443,102264782405687),(1444,22079701060),(1445,102816485359764),(1446,1148547112294113455),(1447,15168135351),(1448,855786745819873430),(1449,103366375415956),(1450,1657386792527724585),(1451,195720653414436),(1452,9408681751339450286230),(1453,128657827389637),(1454,117660227297366),(1455,4058770141606545268804),(1456,8043757814362546061384),(1457,128656686538949),(1458,126456320319590),(1459,1603340845535633449),(1460,999917328065355935),(1461,9408956492909703970936),(1462,128657222451259),(1463,128655344173108),(1464,1153061706769293471),(1465,8781713157804113813660),(1466,136903627808916),(1467,1040435979809603753),(1468,128657491050555),(1469,102265856147511),(1470,15772123292),(1471,16712081577),(1472,140204444623017),(1473,1540300898059345942),(1474,414377899861647401),(1475,1153061708312830127),(1476,66527366266918),(1477,1153061708514156719),(1478,544992185599729702),(1479,117111478845593),(1480,1148548761561784510),(1481,129205167104153),(1482,104466155479210),(1483,193520556802065),(1484,1153058408234557609),(1485,66526762426390),(1486,136904768561305),(1487,9187383865151929393302),(1488,855787295844130979),(1489,7416352313939464470676),(1490,99136086609449551411879961),(1491,116560313409685),(1492,1053958868621434964),(1493,77380661371278630511632457),(1494,71637488735172821102379162),(1495,1058450378587521197),(1496,128657088569428),(1497,1004406083547447455),(1498,855787295844024467),(1499,927843789497942123),(1500,8301940156211544694937),(1501,70126220946838673564442820),(1502,72846340934452039373889689),(1503,1071985919434211494),(1504,1062978720179642575),(1505,8670969634168966987923),(1506,1040435980078080169),(1507,8633891473697612832933),(1508,140754200305879),(1509,13208377722364716834889),(1510,1004404981955256466),(1511,1035950524204638402),(1512,1080987070838218952),(1513,140750710350011),(1514,71939757146614470708412578),(1515,1720444884026638391),(1516,1013427027838517396),(1517,3210093796932524212246),(1518,1004422574141300882),(1519,2292152470062705267505270049783812),(1520,628946084214071732561583390922),(1521,9408807860376494784662),(1522,8707921659766834151599),(1523,1144037465285902431),(1524,14631256191),(1525,100067639099513),(1526,1144016572014461080),(1527,12080971897),(1528,8043744285420178628660),(1529,186923486978125),(1530,139652607492155),(1531,17047437371),(1533,1153058409308422345),(1534,1477290636524396551),(1535,140754200207513),(1536,124807321936022),(1537,13577312604388260913193),(1538,34155954870293305429254217),(1539,207264250781766),(1540,194069977014340),(1541,8855491107651666583633),(1542,968378385771675801),(1543,12986944728738533318729),(1544,999917878961954969),(1545,999917329071923353),(1546,1076460377775333538),(1547,1153058409375523029),(1548,1657386792662081613),(1549,12101424440460393652249),(1550,819742003801809045),(1551,139649252048949),(1552,139650057699387),(1553,102264782970904),(1554,1153058409308299417),(1555,1144020970262388862),(1556,1144013272674140286),(1557,927837192025522216),(1558,139653009899579),(1559,1477227411921223688),(1560,1477290084553793604),(1561,9372026982009962094644),(1562,8855473082259450224692),(1563,71032583243129772234465454),(1564,136902687924377),(1565,1121518367435841689),(1566,1148538315395580050),(1567,999919526887129244),(1568,927840490963058740),(1569,119997989021192406117449752),(1570,12101964876264102830088),(1571,98966449619093),(1573,8781690634857772146863),(1574,1585320401457225760),(1575,14698496159),(1576,986399381149384853),(1577,15772041379),(1578,15772082339),(1579,15168102547),(1580,1531274456545533981),(1581,1531277205324603421),(1582,1053954476615459010),(1583,128106796474565),(1584,67103315993896003271114898),(1585,851279295821291666),(1586,9187446923243293974664),(1587,8265114209413078630536),(1588,495210171447647959731914588167),(1589,1071985919098437788),(1590,8191313736063253135377),(1591,9150666053127594803268),(1592,118211795427476),(1593,77380661380309477790277847),(1594,9777116656828877504516),(1596,959374484850303128),(1597,8597182657876746256542),(1598,13624737989),(1599,118761551651016),(1600,13134590733973505613865),(1601,8191340774156578275486),(1602,22951944199),(1603,75264155603631956639121576),(1604,124808261599429),(1605,202317723713553),(1606,1585320401457291293),(1607,106390158108042179646234701),(1608,14315105791298295660616),(1609,1067457028019355804),(1610,180333329285137),(1611,69521462848593782441025686),(1612,15168135315),(1613,8892389116999288766630),(1614,927837191354384408),(1615,9187518980837935972488),(1616,1040456319767822376),(1617,633902376736029476273035395222),(1618,1148544913002586302),(1619,103371791689222865970217054),(1620,15033426016),(1621,8744603467186022228116),(1622,8781695141206715383966),(1623,9445746394416664510616),(1624,3023205),(1626,855786745484386458),(1627,8744603470484557111450),(1629,1035945575865442501),(1630,120410080764061),(1631,194069977014292),(1632,436900846606131229),(1633,139653681234011),(1634,14698537114),(1636,959370086871089305),(1637,195720653479981),(1638,8043739782374401204373),(1639,123160268906652),(1640,67708073848921772820430984),(1641,927841590474686518),(1642,581901641568073349944506171554),(1643,1153061708111863998),(1644,102266661453849),(1645,8781695141208057569449),(1646,7158147437602472796185),(1647,9408884439712907468966),(1648,9187528011130492027040),(1649,8744815143515535458450),(1650,1896059428487593992),(1651,689133216292995105),(1652,140203907621071),(1653,1085494517682479270),(1655,17181843643),(1656,999917328266371222),(1657,186922681638989),(1658,140203706294494),(1659,14093884491595019575358),(1660,103371643980144688172294198),(1661,1540282755446136863),(1662,581899224159214536245994938515),(1663,66526292525078),(1664,12986944724889437282336),(1665,136904701575337),(1666,1062973771571871890),(1667,579413671530262612657850040474),(1669,1144045709810909342),(1671,8670825501388973662362),(1672,8781695141206178521257),(1673,9408686257138100986026),(1674,13577312605487772540976),(1675,13577312605487772540969),(1676,112162736873636),(1677,117111478493331),(1678,1035932928931324066),(1679,1148548761762881719),(1680,8191340774156578316474),(1681,131954214576300),(1682,1148547112294277310),(1683,594281041075375343067129479304),(1684,1013428126947401881),(1685,873800593164091483),(1686,1148547113099509926),(1687,463918595274227734),(1688,9187446939738250166418),(1689,851282594758877330),(1690,131954080358574),(1691,873787398353469561),(1692,117111478722713),(1693,9445881488109351452819),(1694,1053942378564239413),(1695,959370087273767065),(1696,7859218306689590853778),(1697,27985281092),(1698,136903627808964),(1699,130305551278274),(1700,120410952949907),(1701,106665178718262),(1702,136351657132084),(1703,117659824758870),(1704,117659958976598),(1705,8486326530506013032598),(1706,16175079611),(1707,574473699433001613256558190728),(1708,118761551470745),(1709,17114734779),(1710,129754922836123),(1711,508967238280806468),(1712,4169459615997507575881),(1713,120410080764051),(1714,71938096881095543866368166),(1715,99517749010589),(1716,13691756731),(1717,539799590273130441112164728978),(1718,1153061707843092655),(1719,128654135607349),(1720,17181843637),(1721,846776247694729379),(1722,1148544913472151727),(1723,3579078225700204445769),(1724,14631256171),(1725,128653061988458),(1726,12215058553),(1727,1067465274155245732),(1728,136904768659657),(1729,1121518367436087494),(1730,9445854494003337429145),(1731,1058467972921122988),(1732,1121526613773295805),(1733,1040432131183288470),(1734,132503701987481),(1735,7971868490305941735667032796561412),(1736,1144020970128171134),(1737,5030592243528567785184281542967444),(1738,9408915964910835785879),(1739,1148518522240229542),(1740,1148544910854865071),(1741,123709353566356),(1742,524941287118136382576026362002),(1743,127008827957394),(1744,855784546662473897),(1745,8855482086162989105288),(1746,71939609662749818309951646),(1747,1040432131384615062),(1748,1040435979809628329),(1749,1085498917339250839),(1750,1076489519061254295),(1752,131406606360739),(1753,1144027566728003710),(1754,1040456322922242199),(1755,8781690634858913095846),(1756,12064512921968861904900),(1757,9408879931715770310831),(1758,9408807860375689478291),(1759,1040449724778561682),(1760,1148518521434792089),(1761,9408807858725817925782),(1762,140203706294479),(1763,9408879922918737649830),(1764,8523301092793580413097),(1765,1157548814259364036),(1766,117111142949015),(1767,855784546259771542),(1768,1148531167764930743),(1769,140203907334319),(1770,106664910282911),(1771,508967238213476393),(1772,124259109716151),(1773,1148540514955804839),(1774,17114734773),(1775,631421359645193179217444257938),(1776,1040456320707346486),(1777,70125519893996081396629640),(1778,981888635099136155),(1779,614090803816416114664568848550),(1780,3579010648063273607177),(1781,846776247359185044),(1782,118211795656857),(1783,124806717800596),(1784,1148547113099706558),(1785,128657558904986),(1786,855786744947359891),(1787,117659959255191),(1788,1144019320927740062),(1789,842271547012087957),(1790,7600860294770123022389),(1791,8670956115124821647538),(1792,129755191402651),(1793,1873633796643029045),(1794,136351657132152),(1795,15839363259),(1796,13135162773048992120900),(1797,139653681938516),(1798,1058452577207967890),(1799,1144050660902011104),(1800,1148554810351902895),(1801,7158196988744320671892),(1802,131953475919984),(1803,136355549446256),(1804,98966248038424),(1805,15503679651),(1806,139650057355305),(1807,139650057699454),(1808,628946084140262229470769823838),(1811,71939757254720655659229371),(1812,77076621919280773914279994),(1813,128654941290602),(1815,1148531167496429731),(1816,103371791689222865969561694),(1818,131953476173936),(1819,126454038577205),(1820,126455918035046),(1821,136351522422809),(1822,65289816489409283917758600),(1823,130857387475107),(1824,886437612311621326649788104756),(1825,1144027566728003643),(1826,128655344189561),(1827,15839223981),(1829,120410080796831),(1830,873802793596739734),(1831,1062978719843868847),(1833,1058467972920918175),(1834,139649252049017),(1835,131957099847792),(1836,139650191573113),(1837,1040455773703495846),(1838,136349643374647),(1839,136351656902776),(1840,16644489368),(1841,1148531167496462499),(1843,128657894359136),(1844,1004422027338637506),(1845,113812272791734),(1846,17047568570),(1847,9408915954462790156347),(1848,136351925567546),(1849,72543150109230114912059504),(1850,16644489269),(1851,9187528014428355788997),(1852,124830224987388032319029375),(1853,963883583378350277),(1854,1049456374747553989),(1855,8228234263954539790498),(1856,628943057840675982739585441860),(1857,837768498012176421),(1858,100617461989524),(1859,1053953926456688786),(1862,139654621249656),(1863,628946084140266739667870007454),(1864,9187478466035421986971),(1865,628946084140262229470769823865),(1866,71335294340408090969014453),(1867,8634076146023091626146),(1868,103371644043195086847918174),(1870,1153061708312797359),(1871,8523400185181669712063),(1872,628941247625101817639655424092),(1873,1144016572014461054),(1874,1058470170266607775),(1875,7600878309168632758325),(1876,1148548761762652315),(1877,1144050660901912764),(1878,42207857228854686786719678552132247725),(1879,9408825884671951364297),(1880,1017932277471527099),(1881,927846539149631651),(1882,1144046262788341919),(1883,136351656640553),(1884,136351657033848),(1885,8707921672961711890605),(1886,9408843900718385979579),(1887,1080992568865448047),(1888,128656485163167),(1889,34155954870289455863332886),(1891,122060489162949),(1892,129207516225741),(1893,1013430326239125663),(1894,8523251546600273993878),(1896,1148546562538381466),(1897,122608030015637),(1898,8634080649623994278074),(1899,1058466322579955899),(1900,103371644043204984734203962),(1901,129207717552335),(1902,77078171670982737490329720),(1903,103915862605979),(1904,120410080755861),(1905,71032361864182091096711346),(1906,927841590474686505),(1907,8080547703229284343963),(1908,1062978718233108643),(1909,8781713157804248031390),(1910,126456320483430),(1911,131953878622320),(1912,139650057355385),(1913,8265105217605241397306),(1914,140203907309743),(1915,136355146301499),(1916,118761551274137),(1917,103366241099939),(1918,999917328065093787),(1919,9372063005311704694879),(1920,106663500800151),(1921,579423041849148337993459122327),(1922,927845989125308574),(1923,123157785600096),(1924,123709756727498),(1925,927842140230459543),(1926,986399381552259228),(1927,631421964218832994419017760942),(1928,100617462022292),(1929,126455918166118),(1930,8265096218101628436561),(1931,1053962722549907605),(1932,139650191917182),(1933,1040435979809603759),(1934,986407079945781434),(1935,103371644043204984465768502),(1936,628946084140266739667064602770),(1937,594283460808654523238397919285),(1938,139653681725498),(1939,1017930626794537106),(1940,76775645036653652596973747),(1941,8080529691030267969695),(1942,1144020968852832363),(1943,999919527021469868),(1944,74961001730448274360705182),(1945,136349643374645),(1946,136351522685048),(1947,139654621200510),(1948,5152326321277028228868244218298392),(1949,999919527357014175),(1951,70729097265500169176367258),(1952,986399931912011934),(1953,986391134409572499),(1954,74961665921339462379929781),(1955,7600918848713782444179),(1956,9408911456362869244086),(1957,1117005968963780728),(1958,999919526887252140),(1959,128655344173177),(1960,9372026984762097385639),(1961,4827755765672994872631162500858019),(1962,122060488810643),(1963,117111143178397),(1964,8855207363836739092616),(1965,911196413097301902847384584298),(1966,873798943896707223),(1967,972882533544042632),(1968,116560715833428),(1969,117111143178387),(1970,11275534457),(1971,959377234703319195),(1972,128654941036650),(1973,128654941085817),(1975,1585320401323032605),(1976,7971858513342350816784248240996356),(1977,128654135779449),(1978,195728707903685),(1980,8707921669113823994052),(1981,8781708649257691111597),(1982,15839363253),(1984,1612358492499599401),(1985,8892393605753562800324),(1986,1080995317913796767),(1987,1612349146651041871),(1988,9150512907099087233144),(1989,116560313131092),(1990,8707921669113622519971),(1991,8818561594561559543954),(1992,102266661969978),(1993,1148548761762848943),(1995,131957100347549),(1996,1053965468308422689),(1998,128655075254378),(1999,8855274891438910292004),(2000,8855473100950074122326),(2001,959377233763803257),(2002,102266662223930),(2004,8486502193434690511048),(2005,1058472368551665832),(2006,106663836426386),(2007,927837191354384437),(2009,100617460949013),(2011,7158151949999670575255),(2012,136904298897604),(2013,102265856147481),(2014,7221151909699457096928905128017938),(2015,75264118773204100748738742),(2016,16712081589),(2018,102266796572730),(2020,1053941276435390516),(2021,76775423189271131501961252),(2022,1657386792662163497),(2023,1121524415219851481),(2025,102265856147509),(2026,8707921669113823920309),(2032,128658297012326),(2033,61146779985815710680922177253446647817),(2034,100065759117365),(2035,1153058408301666473),(2036,1657454962584436816),(2037,12080840759),(2038,128654941290555),(2039,579418205223442587853668991122),(2040,77077655004505645040197806),(2041,970579147049783329211019296774),(2042,102266796441658),(2043,1585320401457348639),(2045,4169459615447751761993),(2046,1080962877890953328),(2047,77077876482523720678924424),(2048,139650057355289),(2049,139650057568382),(2052,1080994218401947820),(2053,72544183167437237571125403),(2054,999919528027816085),(2055,594281949503941184542879891558),(2058,123709353599129),(2059,140202431144138),(2060,1148554809949610209),(2061,16175079605),(2063,927851486079336520),(2064,4169446102449846394953),(2066,628948803854389955714897748121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db64fa89d31b1d 0x1f9c53082bf0f45 0x18bc26885cd1982 0x2743af873d1872) (w 0x18be322842114ee 0x22b23afc3711671 0xdcc0de898f0e32 0x2e0c5098a0f01aa)) (q (w 0x18644df875f11ca 0x1c143938ae1142e 0x90451447918e96 0x274c4d98d8f1422) (w 0x134c381870113ea 0x23944fe875f099e 0x90653b87db10b2 0x27f43f387b714c1))) (q (q (w 0x90426885cd1982 0x17c31787910e7a 0x108453b809d0c6e 0x3dbc35842418c8a) (w 0xaf438c887a8c5f 0x1c9c5c180d50552 0x1e465708a0f037a 0x1e4439e87e714c1)) (q (w 0x307c26885cd1982 0x17c53b82411446 0x1084322809d0c6e 0x90631b805f05c6) (w 0x1e4646e8c391c6d 0x1aa434881a51361 0xe6c1b680b10082 0x1c143938a8b0886)))) (q (q (q (w 0x2c61aa874b0e3a 0xcce33383330c29 0x214c12e85b11501 0x5c419985d50ba6) (w 0x1dac3c98c8f0a26 0x1e4421280b10e7a 0x330440687cb03d2 0x2c6488892109a2)) (q (w 0x108a1b6c1710a25 0x27421082410162 0x191c47e40b18c8a 0x15d45ce88688483) (w 0xaf4441442191ae 0x102210c0b10842 0x10fc3b186ab057e 0x109438e87050736))) (q (q (w 0xccc289442386aa 0xcce3c9876b0e7a 0x13544a18f7102a1 0x185412d833309ae) (w 0x108a354c73d0ed6 0x16c4354874b14fa 0x10842128d610b5e 0x23e448188ff0b9a)) (q (w 0x1efc41e880111f6 0x19143a8809d0162 0x5ce0b9850e8163 0x1acc4a180dd0005) (w 0x316c5c18f81037e 0x2b846658c811b1e 0xdd43a5871d0e4e 0xe268875706e6))))) (q (q (q (q (w 0x6f44c787191125 0x2b845c18a0f01aa 0xdd43d588290e4e 0x323453041bf86e6) (w 0x13443ab81bf0e7a 0x227c45288a9186a 0x1eac450889b1132 0x27405888290fda)) (q (w 0x27631b805f0ea2 0x2c627e83210ce9 0x2e920dfc3730a85 0x54430a442186e2) (w 0x32d410d4423884a 0x1d463ef85a08c8b 0x1e463838c430d7d 0x29ec6698d4b16b1))) (q (q (w 0xeda3d1c091001e 0x358c3c247a7885e 0x20bc2dd8b108fa7 0x2eba433c1b50fbf) (w 0x219c0db82331d5a 0x9b417e828904da 0x219e31b805f013a 0x18841448ead05cd)) (q (w 0x2e5477d82f1024e 0x219c10b826d05fa 0xb9e31b805f013a 0x1e403b80370131) (w 0x1f7c0a98baf0072 0x14cc04cc26d05fa 0x17c04e82e70a62 0x19ec59441538c6e)))) (q (q (q (w 0x2747e0809d02a6 0xb9e75f866682a7 0xa240db8233105d 0x17c39a809c8fbf) (w 0x39e434948678c6e 0x168c81280f91e72 0x3cfc4178f4d0b2a 0xa24145819f036a)) (q (w 0x17c04e82fd04da 0x54c43385350c6e 0x27413682fd0fbe 0x1fda0a9c63700be) (w 0x18dc02f869385fa 0x26020a9c153013a 0x2740a9886785fa 0x26ea0a9c63700be))) (q (q (w 0x54a1e0c3c107ba 0x20ca04ec09d1f82 0x10042364153978e 0x30ec0768b4f09ea) (w 0x32f431043dd890a 0x254c434c3d50376 0xe32446c27904f6 0x39c097846d13c6)) (q (w 0x18d4405853312a6 0x12143218575111a 0x1c143ce839a9303 0x16bc2d886a90e3a) (w 0x1e761aa84251ac2 0x26ee01b80390545 0x278c508c2850545 0x1fac09780ef0636)))))) (q (q (q (q (q (w 0x2d3c40585331376 0x3d440ff4a2384e6 0x3aec3028c6b07a6 0x88c0dc80610b7a) (w 0x18ec240804903ce 0x288c31a8279111a 0x1e431d8da283cf 0x3de2302c9530072)) (q (w 0x7da515cd690caa 0x88c04184f91bf2 0x28ac2c2859705da 0x181409789e30876) (w 0x14cc29886331446 0x79c298804906ca 0xf346b14605813a 0x13e41974a2b9ad2))) (q (q (w 0x16142cb82ed042a 0x12044a9812f1456 0x18cc29885330c0a 0x79e04e8a2303ce) (w 0x79c05cc0b90cad 0x1caa0f3c09d1302 0x9ec13c8d4b0562 0x3b922c2c63510d2)) (q (w 0xdc03c80770546 0x18cc01c872b00f6 0x165a302c5330a62 0x28ac4f182f119fa) (w 0x16143198605025e 0x13d47598d528b0b 0x9cc61d80ed181a 0x2740f385848b2f)))) (q (q (q (w 0x16161f9836883cf 0x368a434c0ed1495 0x9240ff49818632 0x206c40580988493) (w 0x12ca04cc1e704da 0xf246b441e78f82 0x207a4f1cd050cbe 0x3d6a40fc2e70c8e)) (q (w 0x207c3ca8b250c8e 0x40844934a239d7e 0x248448c892b11ca 0x29b62d18a229457) (w 0x29f645c85a51175 0x29f41548fc91149 0x2a2e2628a239446 0x22d445d90211159))) (q (q (w 0x2a2c7d44adb916e 0xfd46b44a8b9456 0xf745454af78cbe 0x26404e8a330aea) (w 0x20bc2628a6c9517 0x254c06281b5187e 0xbf43fb828b0512 0xf745158a8b04da)) (q (w 0x26404e8a330aea 0x29b656d88b887bb 0x22e445d8dd710f5 0xac443c4a8b9126) (w 0x21e675f8a8b0552 0x2a2c32382b11115 0x24747e6888895b7 0xbf434987de9113))))) (q (q (q (q (w 0x1a4e2cb887904da 0x22444938b2f0a51 0x14a6490892b117e 0x2741ee85970d26) (w 0xf7604c8e0b0132 0x165e139831914dd 0x13d427c800d1cfd 0x15d42cb8fa90d27)) (q (w 0x222a3efc09d0c86 0x191c43cc8710592 0xee41a189c294df 0x22a40cf80589623) (w 0x249c5978dd71f96 0x29bc490892b1122 0x1f7e1ee80990fbe 0x2d6623587c10959))) (q (q (w 0x190c2ba8543201d 0x3afc40f879315c2 0x23d44f58a2a9707 0x222448d4b839706) (w 0x1e545708b250a86 0x14a475f881f0f26 0x3cc236836b1706 0x1f7c5ac84c509f2)) (q (w 0x3ce04c809d07ba 0x1ec0e88fcf1b45 0x3c453d84ab0692 0x1214240804908e2) (w 0x1ea1eec597169e 0x10041a3871903a2 0x1c62232c48108ca 0x13d427c84630122)))) (q (q (q (w 0x2d3c2cb846507ba 0x119653688ae87bb 0x3efa294ca2b11e9 0x144a38cc09d0902) (w 0x191c4898f991816 0x12141ee8a6e8f2b 0xf9c07984810a52 0x1e521eec099013a)) (q (w 0x131440f87970e82 0x27424084850e32 0x3cc240852907ba 0x26604c809d07ce) (w 0x95404a84010b41 0x3b46e7846d049a 0xf76367900281e7 0x26d440580ef1375))) (q (q (w 0x3cc1ee881b04d6 0x26f427a869303aa 0x1e2079c09d0132 0xcb41268255152a) (w 0xa94319827504ee 0x118c2db83dd8546 0x26f427c84f501e6 0x218a079c09d0132)) (q (w 0x118e43e84018592 0x3eac2bd8a3317d9 0x3ce04c809d01e6 0x15bc1bc81db0071) (w 0x1204076846d07ba 0x3084373887c87bb 0x38d471c85cd159e 0xf545f085a31c3e))))))) (q (q (q (q (q (q (w 0x181431a827512a6 0x13e434983dd0ade 0x2644de84f51f56 0x274079848113d6) (w 0x368a079c0991cda 0xa144f243dd8122 0x230468b887c8a53 0x14a629489b48b6f)) (q (w 0x1fd4418879d1181 0x144a302c5cd0f66 0x192c30246939bd2 0x32a47b08eed1dde) (w 0x22fc15488a88c0b 0x1a4c1cd46058c0a 0x1c142d785b10e82 0x2f5c1998d610f2e))) (q (q (w 0x23044558355084a 0x3d84777864b0b9a 0x1c6678386cf9dda 0xa423cac1171fa9) (w 0x1e543108655018a 0xa46212851302de 0x11b43cf80e70f09 0x1c147ba8b3906d6)) (q (w 0x2394148873d0e96 0x1c6447a89191256 0x3e40f486051036 0x236c54289128523) (w 0xa447364605922a 0x2742428a330c82 0x26f45e880f3098a 0x1b3c3cd42918132)))) (q (q (q (w 0x26f40f480f3098a 0x2322148c0990522 0xa4604c8291185a 0x14f42d1834d1fa9) (w 0x12044f546cf8a76 0xa4604e82910e33 0x3f123cac57b1465 0xa4407980990c96)) (q (w 0x26614880f31e32 0xeec1dc83ef0871 0xa46164887681e7 0x2540f343b99122) (w 0x314a0f3c46908d6 0x3a4425943ef84f2 0x1e5e12280988873 0x262312c62505e1))) (q (q (w 0x1e5c73640938126 0x7540ff40938126 0xcb4782409984c6 0x3b45088c0c8f2f) (w 0x1cac66e87428f3b 0xec01b84708e57 0x25a420884388e87 0x19d4058831d13f2)) (q (w 0x13dc33d89610172 0x27404984f7137a 0x31cc3d2863c8873 0x24c27b84390d02) (w 0x19ec547409d813a 0x3b2c24b817c8873 0xfc44d085270a42 0x196c32b83011ad2))))) (q (q (q (q (w 0x1fc61b417d8d12 0x5f404e452780fa 0x1f7e34480b88f4b 0x191c3dc4889813a) (w 0x139425882db13e6 0x3884139809d09d2 0x35a41f682fd098a 0x1a2432d8657135a)) (q (w 0xb6e44487a5013a 0x2a1445682ad10c9 0x2b847208d3d1026 0x207a409c3d70e96) (w 0xbf44d688130f26 0xb6c04e86890cb6 0x1e9426288891c42 0x23e047815a85b7))) (q (q (w 0x56e04e863705b6 0x8441038f4d00f1 0x8cc0dc42079316 0xbac419828885b7) (w 0x355404e47a584da 0x27431b808f02b6 0x204e13d8a1a82b7 0x32ba40fc6891359)) (q (w 0x196c1808d69085a 0x56c40f84930d12 0xf241fa415b813a 0x26b617e87a49113) (w 0x27431b815b011d 0x56e0be89bc811f 0x23e04e808f09c6 0x23c04e84e702b5)))) (q (q (q (w 0xe2c01c855c811f 0x156c20a855c813b 0x1044206855882b7 0x5419a8e96882b) (w 0xe2c4bc809c937b 0x25142ac409d8ad6 0xd1409689f38aba 0x27425584ad13f3)) (q (w 0x237a04ec56b1316 0x2740474a119672 0x1e343c78772813b 0x1cdc3c280170f12) (w 0x262c3c2c52f0a5a 0x197a04ec08f013a 0x18d46c3899f0b7a 0x12b44fc8f288f1f))) (q (q (w 0x7fa4cfc6350956 0x27e632183a7874e 0x23c2b5878f133d 0xd41f483b69437) (w 0x262c2558e970076 0x14b4297852b1457 0x23c2b5809d1436 0x1ee43238c28813b)) (q (w 0x30a42e48ffc9437 0x3440888a1a94db 0x9b431d81271bee 0x18d419584ad133e) (w 0x12c4c5808f169e 0x32b2537c78f013a 0x156c0ee81931e56 0x29bc2b4899e951f)))))) (q (q (q (q (q (w 0x286a3c7c08f0f1e 0x321a4cfc63b021a 0x3a5c3c2803b07d2 0x14bc296898b0956) (w 0x1e3c537c08f0a56 0x94c301409d813a 0x1ea129c55d0ab2 0x262c2f8833512fa)) (q (w 0x249c6eb88908f1f 0x187a4bec92b1152 0x2bdc5d3817f0caa 0x102c07b82fd0602) (w 0x15645008ba1095e 0xd9403f815b082a 0x27403d89790096 0xa7a30fc08f1316))) (q (q (w 0x4343f74a0183be 0x10641f886570c76 0xc041e2817f01a2 0x12c2b08ba11ad2) (w 0x280407b861f12f2 0x23c3c78f2900f6 0x34604e807f1316 0x181e17f82e10c0d)) (q (w 0x5fc303899f0cb5 0x10442578127174e 0x25e402580d10aa2 0x1ec50080f70c3e) (w 0x262c047878f1e52 0x25e44d6809d00fe 0x262c04e807b011e 0x2e8432a863e81a3)))) (q (q (q (w 0x30cc7fd461f82b6 0x227c4528899112e 0x18ec08a8a1a933f 0x154c02586070cb6) (w 0x5fc5d3861f0ad6 0x1e9208ac07f156e 0x12bc08a82fd1df6 0x344203840d15ee)) (q (w 0x262c794807b06ca 0x346047809d0f1e 0x20403f8f410955 0x34604e80d1022b) (w 0x25f2303c2a91145 0xd9c1f9882f15b6 0x1ec5008979190e 0xdfc4c581151e52))) (q (q (w 0x1bec20585f10b8a 0x20403f80d10ad2 0x22e2068c09d011e 0x262c03d43678c0e) (w 0x274068852d0a5e 0x36fc748409d811e 0x34631a8b4f04f2 0x187e296852f0e85)) (q (w 0x2744c584ad01a2 0x343a1409d811e 0x15ac51540d1801e 0x14bc2958a6f0f0a) (w 0x1bee4c5808f0a5a 0x248a3c7c3851291 0xea3d2c9131422 0x12b409689f3068a))))) (q (q (q (q (w 0xec2ae49498956 0x91404e49798072 0x18d417284ac813b 0x26b615488be92fb) (w 0x180a04ec97d0139 0x1bec04e497d84aa 0xa144b4855a813b 0x82c17846fb93e6)) (q (w 0xf4c2f8899c9403 0x276122809c9423 0x22644518a85112d 0x5f404e4a1b914a) (w 0x18d45a78056813b 0x104c20b85590ad6 0x27404780811cb6 0x191632282f280af))) (q (q (w 0x29be2838dbf13e5 0xd1432d8edf0961 0x25e453789f30d12 0x2b3e1e484b094df) (w 0x1a2432d8d691dbe 0x2d661f98e7695b7 0x326425489e30696 0x2b3c6b449e3811e)) (q (w 0x3a7c36689e305de 0x3a3c56d85071b7e 0x326431a8a6f1e42 0x2232177c08f013a) (w 0x1f7c05c85070c76 0x326404e8a6f05de 0x23fa177c08f0c6a 0x1e94477488d88ae)))) (q (q (q (w 0x278e1a28c4e8f4b 0x23c64c807704a6 0xf82537c05705de 0x27a43018a6f13c6) (w 0xbbc03e812d00ee 0x23c64c8057169e 0x156202bc08f1c36 0x22c2177c413082e)) (q (w 0x91402b460388ae 0x1dc13d864480af 0x1a2431e49e380fa 0x1e2537c49313d3) (w 0x2b3e49a824f1026 0x157c03c824b1025 0x157a567cacf195a 0x25f6567828512fa))) (q (q (w 0x138c2728a6f0716 0x14ac297852d013a 0x1ea567c08f00ae 0x2744be80811e86) (w 0x15c295852f0a5a 0x1184321497d811e 0x2b3c4be84130a0e 0x3cb439b497d813a)) (q (w 0x358a567c52f0a5a 0x1a246b48adb9342 0x2b3c097800b0c4a 0x139404780570c66) (w 0xcbc3224acf813a 0x29b653688789707 0x2a2c43c82a9133d 0x18ec23680e714da)))))))) (q (q (q (q (q (q (q (w 0xbf46b48d631342 0x1e142a5856b0a56 0x1894047856900ae 0x18cc04e8b83134e) (w 0x1e14097852b0a5e 0x25f42b48057159e 0x269c7a14879811e 0x15a45678785013a)) (q (w 0x267e047805712fa 0x267c27a8f471639 0x1534567878510f2 0x15c04e897d0ad2) (w 0x278a122c245011e 0x14ac122812d02da 0x27402b852d0a5e 0x139c0be4057811e))) (q (q (w 0xe142ac409d80ae 0x2c5c007417d8bf2 0x9164bc817d0df6 0x17147fd8a2b0ee5) (w 0xec01c878d0abe 0x14ac39b80170f12 0x15c04782450a5a 0x5fc0864245813a)) (q (w 0x2582086c127174e 0x23c02b854d8bf2 0x1e16122800d0ee7 0x2a3c4c31f162d) (w 0x23c02b87890a9a 0x17bc7fd878290f3 0x2cc480f80170b8a 0x1dcc00784310cb2)))) (q (q (q (w 0x21e404780570f12 0x15244b04773813a 0x23c2b480570ee6 0x25f66b3817e8ee7) (w 0x1e143b9854d0019 0x15c047878910f2 0x1e41bd87fe8a9b 0x3a9c3b247858bf6)) (q (w 0xd4588849910ce 0x1e1400789790076 0x15c2a684fb011e 0x17147fd873690cf) (w 0x32b480f801712f2 0x21e600784311662 0x19ec43c831f1ad9 0x13ec04e808f10ce))) (q (q (w 0x2a3a433c0570a9a 0x9e40068e630bf6 0x19ec6b648798a5e 0x267e0058979863e) (w 0x13ec047887910ce 0x2d52433c0570a9a 0x278e2d28a851962 0xec2128d2d0f06)) (q (w 0x2cc480f8c2b002e 0x25e400784310122 0x15a42b584fb013a 0x15c2a6808f10ce) (w 0xe2c2fd8846813b 0x272423c015001a 0x219c2b48847133e 0x23c2a684f709f6))))) (q (q (q (q (w 0x14b42ad409d80ae 0x1e8c2fd807903c2 0x15c047824509f6 0x1e8a122c09d0526) (w 0x9143b984fb1b32 0x2741398293011e 0x77c03a424580ae 0x204c33d8d3a8a9b)) (q (w 0x27418e854d048a 0x32b204ec057011e 0x1a047088ad70bca 0x15c047809d0ac6) (w 0x27433d80b0813b 0x17cc2d0409d80ae 0x15366ce87d0848b 0x1dce0478b59022d))) (q (q (w 0x219e20a834513e5 0x267e0ec896316ed 0x336a515c38b13e5 0x3429a4a6d8be6) (w 0x2a3e27d8a069517 0x3f9a567ced108a1 0x204c52b4ad7891a 0x1463184509623)) (q (w 0x2c445acc3df0cb6 0x1122588c24f04aa 0x2e0e2488005800a 0xc7c52b4b119622) (w 0x45a588cb110ce6 0x2c5ac4b9d964e 0x180433884fd1706 0xcaa588cb110afa)))) (q (q (q (w 0x1682588cb1109f6 0x16745c1cc7d164e 0x2e452b4ba198fa 0x144a588cb11174b) (w 0x12446ac4ba7960a 0x8241308256978f 0xc9c14289b88413 0x251412449b99cd6)) (q (w 0x9f4405424987ba 0x30aa5f6c013002a 0x3c01a4bf99dca 0x14c44154c298016) (w 0x17d41e98e270966 0x13f4007482b89f6 0x9dc4034c2d89f6 0x3c140ea82a5053e))) (q (q (w 0x30ce27d84fd0cda 0x2c4261dccbb01e5 0x37045564b118cf6 0x15466ba85f90aa2) (w 0x1912556c67b17fd 0x14bc1508d990dda 0x30fe18e8b4f04e6 0x368a621c63b14ad)) (q (w 0x9d44cb4c4983b2 0x310e62186f498a7 0x30aa639c3231ad9 0x31cc63bcc9d0592) (w 0x13f427d856b0c76 0x30fc62184489903 0x3002621cb11155a 0x39ec31f89f30cda)))))) (q (q (q (q (q (w 0x313c4a786ed1902 0x3c5c2268df30956 0x2ab461f8c4318fa 0xc8c7664c3f9622) (w 0x2f5433d8a349887 0x315c5a787e307aa 0x30fc29585ef12fe 0x112261fcb1118a6)) (q (w 0x15ac37a4c818922 0x5a647cb11190f 0x31042e287831bae 0x398c4c5800f1856) (w 0x2a3c05886750ce2 0x32a633d8b110f12 0x1f8465082b11bc1 0x323c5888ca90e6a))) (q (q (w 0x17944a64735987e 0x39a239acb110e6a 0x46c2af87e18a5a 0x1a0433483dd03ae) (w 0x46e2b58d030c7e 0x253627e84fb18ed 0x13f408d8b1112f2 0x1cd4588804909f6)) (q (w 0x19ec52b47359902 0xe2a39ac73512f3 0x17e47a44c778a5a 0x32864cc8678991f) (w 0x1e44cd863b0ffd 0x358c4a685fb063e 0x39ec5888e1b18fa 0x386c74b894f0236)))) (q (q (q (w 0x2b4c62784910092 0x25e439a8c7d1622 0x1cd65c38cac8237 0x266c3398f230ec9) (w 0x13ec27e8a2a929b 0x1f8c6168c36929f 0xfbc5a6827b1056 0x20ae4bf85ef0a56)) (q (w 0x28c54c49799622 0x211c32c84511dc2 0x17bc29584fb09fa 0x46c4bc8b1112fe) (w 0x38fc12883e09337 0xcd41c58d2d0ab2 0x17bc2958df1191e 0x1b345c1859a87c3))) (q (q (w 0x13f44cd86591cf6 0x17bc4bc83e109f6 0x2c4461f811b0a56 0xf8678184aa8237) (w 0x13dc4d584391b05 0x1b2c588411b8236 0x229a08dc11b091a 0x1d2c29d8beb0352)) (q (w 0x1b2e4b389168873 0x1dac5408ac911c5 0x21ea21cc25f0872 0x1b2c21c888f056a) (w 0x2bdc0eb85a31c2e 0x1e429688670ab6 0x1b2e5e88669195a 0x1cd433782491299))))) (q (q (q (q (w 0x114405e81090d96 0x13f443c84e70236 0x139c2508f4509f6 0x1122365c4490236) (w 0x7842ad855f0fc2 0x1b2c14987a30bf6 0x1cd2365c4fd09f6 0x13f436585e50cfa)) (q (w 0xf7479146cb89f6 0x1cd643c8cad1882 0x105620a852f1879 0x4b40848f410e6a) (w 0x12ac4c58f450942 0x46c22484ad08a2 0x2682084c6cb0f12 0x3d0420a83d90cfe))) (q (q (w 0x12b4255898b025a 0x42636581090f12 0x10520bec52d02f9 0x105665684ab1316) (w 0x4242f286790642 0x32b2084c6cb0f12 0x2c9c6b180790c4e 0x21e473d89f30a5a)) (q (w 0x42427d84fd16b6 0xe62084c1091d8e 0x1c143a085ad0d26 0x2a043b587710e96) (w 0x245c49488a7084a 0x225a2f2c8e3124a 0x189e44f88a51502 0x170c1ed89310bc9)))) (q (q (q (w 0x168c12b825904c2 0x18d457b8b4f05d2 0x1f641b583450962 0x7a45e884c50a5a) (w 0x4242bf81d70bf6 0x46c273831f1e8a 0x2b3c06984488d27 0x139c3498079025e)) (q (w 0x46c27e84fb108e 0x1e8c7a2860c8d27 0x13f427d869316d6 0x30b2349c11b09ce) (w 0x45c5ce8d470fb2 0x46c2bf86931cfa 0x12b2349c4fb0212 0x1e3c00786cb825a))) (q (q (w 0x1cd634987890a5a 0x38023c7c27903f5 0x15244bd867907da 0x1f863c786350a5e) (w 0x42425584ad1316 0x1f82084c7350d26 0x1cd64c5812d1e82 0x4263498ec70211)) (q (w 0x12c42a982e904ad 0x422174c52d0696 0x13f432c41099ab6 0x20ac084455389f6) (w 0xcfc1a282c68213 0x3b542c986939cd2 0x11423f0c1090236 0x2e74101807901a6))))))) (q (q (q (q (q (q (w 0x42408d87e10a5a 0x13ec27e884709ce 0x169459d863881a7 0x46c5b585c50407) (w 0x3d146fe87648fc3 0x1f842a98633173a 0x2c00b8783084a 0x2dac6168431203e)) (q (w 0x13ec27e884701a6 0xb1a069c11b09ce 0x253c4f98867067e 0x34c27e84fb0212) (w 0x1d967f18616858f 0x12c6fb812519a1 0x2f40eb81e1159e 0x211c2fd80790abe))) (q (q (w 0x14b41c580d309fa 0x3b5425084fb058e 0x20ae08d84e70212 0x5c3c184250fc1) (w 0x10c480f8cad0016 0x20ac27384fd09f6 0x13f442382c70a5a 0x157a069c0d309f6)) (q (w 0x17ec0eb855b18ee 0x1f8633e857c858f 0x37dc25081410215 0xcfc0f0844b0262) (w 0x1ffc2ad8ee10962 0x12c009852d10ce 0x34e3f080d28897 0x15441ec83ff0c69)))) (q (q (q (w 0x1fc33c80650a92 0x128405081432016 0x11242288c7b1a42 0x31f47a284ad0212) (w 0xffe08d80d30956 0x19e22a8c67f0655 0x15441ff482b9a42 0x229a1ffc7e101a6)) (q (w 0x2fbc492888f1bae 0x18d413e89391c2e 0x171400a852d068a 0x1fc650806507b2) (w 0x1144641900b0142 0x31f4256811b1666 0x14bc03b49398956 0x3d1449c494d8a5a))) (q (q (w 0x34c08484ab18fa 0x34c2a8811b07fe 0xcfc349844881a7 0x164c4f943ff8716) (w 0x154c084811b07fe 0x13f4069852b0bde 0x93466b43ff89f6 0x9162958245101e)) (q (w 0x92c66b861d0b35 0xf541c58d2d050a 0x9162f7852b048a 0x212c122844b129d) (w 0x13ec27e855307fe 0x17bc29581090236 0x34846f8424581a6 0x42412283ff9d8e))))) (q (q (q (q (w 0xa14696410981a6 0xcd46f881650716 0x42427384ad12a2 0x1e2439a40d381a6) (w 0x42627b84ad0956 0x31ea122c4f71055 0x424122854f1dfa 0x13dc25584ad18fa)) (q (w 0x255c20a410981a6 0x21e2122c4f70f12 0x187c2568949025a 0x13dc12285f91316) (w 0x24e2122c0d30212 0x187c084863504de 0x35244ed83870076 0x12ac63e8c8302c6))) (q (q (w 0x34c27b84ad048a 0x389c4ab8da48213 0x17bc29584f70f12 0x42406984f707fe) (w 0xf241a0806681a7 0x31c616834b0952 0x11241f384a10f1e 0x139c08d863508a2)) (q (w 0x34c27b84fb071e 0x1dd42e389548213 0x18e41b88783002e 0x24a40f5891e848b) (w 0x238c4808925122e 0x17f42d18a7107ff 0x13dc27386350f1e 0x358c1a6811b01a6)))) (q (q (q (w 0x4246f9812716b6 0x2c122901e8213 0x398c5b587090f32 0x13ec27b8ebd063e) (w 0x34c084824589fa 0x2f4c32d41098236 0x112e7a28930882b 0x249449485a507fd)) (q (w 0x13ec6168a8a8a9f 0x112c2a7459389fa 0x12846e686330542 0x91427384f70892) (w 0x112e06981090236 0x19a47a98f3104d1 0x13f427d8b9517a6 0xbac0cb8c8900ca))) (q (q (w 0x112c1a185350422 0x91408486330b26 0x3902084c11b01a6 0x18e43be89730582) (w 0x3d14134c54f048b 0x14d611a90088897 0x13dc069811b0895 0x3e5c5e6459389ce)) (q (w 0x187e57c861d9a66 0x37ca349cab71925 0x13f406985930c3e 0x398c17541098212) (w 0x84613c800d0422 0x99410082330c55 0x189461683d884cb 0x13ec093814b0962)))))) (q (q (q (q (q (w 0x4263f081088b27 0x172c39ac17102a1 0x80c30b851307c6 0x10942d28aeb027a) (w 0x237448d8911123a 0x1ddc4fa87cb101a 0x18643bf8741164a 0x1f2e31c877d0e0e)) (q (w 0x2e5406684790489 0x50c050831f040e 0x34c22884491906 0x12ac5b1807d095a) (w 0x2863f080810212 0x50e17083bf0cbd 0x12ac0698c7d0895 0x320a122c11b0212))) (q (q (w 0x104468f82e198fa 0x11e40b18a7b0f82 0x12b41228fa908e2 0x34c08484ab012a) (w 0x209a050c7e10142 0x340462384d301f2 0x37a47a284510a26 0x345468b834d04b6)) (q (w 0x27043a0876b072a 0x169c512875915c2 0xffc1b88bcb0b52 0x109442a88191202) (w 0x24a449285c7122e 0x31e2122c8e3123e 0x347c18e8b9503de 0x12ac25681270286)))) (q (q (q (w 0x1f040b182e10287 0x9147d4847108f2 0x19f425684ab012a 0x424069811b0656) (w 0x28608485510142 0x16ec2ce8d5d0961 0x7ec31a8dff1686 0x2d347a183ef185a)) (q (w 0x426334866d09fa 0x2b2411b81591a9d 0x91606984c509ee 0x168c0cf8def0b31) (w 0x1ddc4fa85390d9e 0xd3463e8ee10c72 0x19a408482451e8a 0x2f4408d84f70142))) (q (q (w 0x31f4228424589ce 0x18840a2814b0962 0x28412286570cb6 0x1e43108b72848b) (w 0x12841e680bd018e 0x1144224879f1dc2 0x109406b8395069a 0x24a45a685f706e2)) (q (w 0x2dac48b891f1202 0x1314050824511c6 0x139c06984fb071e 0x35e3f0811b09ee) (w 0x391a122cec71905 0xefe6c382e18b7a 0x24c21ffc0a101ae 0x2841228e5318aa))))) (q (q (q (q (w 0x31e4256441181ae 0xe340b189ca8897 0x104223cc335095a 0x4ac259441187fe) (w 0x206c72982448967 0x35c050841107fe 0x169e06b85508823 0x9161ff80d70489)) (q (w 0x14da1ffc0d71941 0x197c1ca80ab05ea 0x1d6437589c108a2 0x161c54b8a290ea6) (w 0xdc445383ff0b8a 0x11e476389011e8a 0x109406b80a10956 0x1fc4718929122e))) (q (q (w 0x46c208891f048a 0x35c2ef85a701a6 0xd746a040a18142 0x3d9c25840d38026) (w 0x1e206bc36107da 0xf646b48d630422 0x13ec05080d301ae 0x87c0e140d789fa)) (q (w 0x70e2e3896f0c26 0x87e12582a71af9 0x9b45ca89e70dda 0x28455b80d71a72) (w 0x7e206bc31f09ee 0x27c10f42458ada 0x4413d8d1b1026 0xd846a080d308a2)))) (q (q (q (w 0x20bc32f8d690602 0x27e06b831f0142 0x34e296852f00f1 0x18c2c940d78c6a) (w 0x2843c784511a82 0x13f427d800b185a 0x26dc64e421f869a 0x28bc29c821f1a72)) (q (w 0x18e43bb877513ea 0x1e8c00b87830b4a 0x30b4005800d0f32 0x13dc26280a1013e) (w 0xeda04fc4fd09f6 0x3e5a10fc579008e 0x2842288d410296 0x10466998f9687ff))) (q (q (w 0x13f41ff861d1be5 0x1c8432f43ff813e 0x3b841ec83ed0a6f 0x164e00984fb08a2) (w 0x35f42d3c3230541 0x37cc05384f70dda 0x2841ff8d1b0b26 0xdec1a540a7813e)) (q (w 0x7741d2855a87ff 0x14bc2ad41dd83e2 0xe962b681d70f0a 0xe22c9c345179d) (w 0xa9c31a81db0692 0x11447708fa304d6 0x34e404f84f7100e 0x28405383df0cda))))))))) (q (q (q (q (q (q (q (q (w 0x1e452e861e8073 0xd746f983ab073a 0x13f40508ed50072 0x2c3c6554039813e) (w 0x49403383df9efa 0x3d8c06183611be6 0x284053803904e2 0x2c0068fee8073)) (q (w 0x13ec04f8039185a 0x34c52c403989fa 0x29e1fe833c813f 0x284224848f1e65) (w 0xcf601c811b114e 0x358c3c38d690421 0x249436d84fd09f6 0xd841ae811b0072))) (q (q (w 0xcf41fecb5b0142 0x187615988bc867b 0xc7c5ca824b054e 0x21d4136811b16d6) (w 0x2842278f63100e 0x249436d811b09ee 0xe619e80390236 0x2adc2e18b3f07bd)) (q (w 0xff401c433d9efa 0x327415d87a28073 0x7bc68f89308577 0x262c25681271a82) (w 0xff601c84ab0142 0x12ac0f78d1f1ce9 0x229c05084ad1ece 0xff601c83fd0236)))) (q (q (q (w 0x171c11d82050b05 0x113c0a18d7c8477 0x187e01c83fd0142 0x16ca103c2071a25) (w 0x50c49945b3863e 0x20bc69c8f2f0466 0xd8417d826d0072 0xbee1fe80a10c3e)) (q (w 0x34e443a81430c39 0xe417d80a10236 0x2e3c225414387fa 0xff6050803905f7) (w 0x2fba30ecf851d51 0xe742af8c8f03b2 0x50c78b844d0756 0x12ac5b181ef0142))) (q (q (w 0x4c457c83fd0072 0x2d8c805807f00c2 0x50c01c84ad0956 0x46c0a1821307fa) (w 0x18d41358d7c83df 0x3d8c641844f129a 0x12b4641861d0142 0xe760f781430072)) (q (w 0x12b42558ec10679 0x50c0f783611e2e 0x84c050839d0072 0x154201cc11b0286) (w 0x42405c414389ce 0x7ec0ee86588213 0x25fc29585ef0146 0x7be05181fa83bb))))) (q (q (q (q (w 0x19b400581d50411 0x195c0a58c63060e 0x18d42c8858b0cbe 0x397a0f7cc5503de) (w 0x87c0f781fb9262 0x3df2104c59307d2 0x7741048f570c42 0x42477083d5079a)) (q (w 0x46c2248451091e 0x13ec27b80390142 0xbec05041dd89fa 0x2d34098420983ba) (w 0xaec7a542fb80fa 0x320a15dc11b025a 0x3d8c17d82bb1c1a 0x12b41048d391eae))) (q (q (w 0xe40508951066a 0xe7c04f41dd83ba 0x17bc0f885530fc6 0x27e27e84fb0a56) (w 0x19a461d8eeb0069 0x1bfc3108657022e 0x13f427d84f7091e 0x28401c835d013e)) (q (w 0xaee5388e5e8413 0x168c2268f1d03de 0xd3408b83ab0af2 0xd7404f84fd09f6) (w 0x82401c81090142 0x380a04fc11b03ba 0x3bac2d181099a86 0x7be49888a70f0e)))) (q (q (q (w 0xbee62a8d370f0d 0x7be1ae834d03dd 0x318c32f85a30575 0x17dc1248bf88577) (w 0xaec22683ad03de 0xd34104809f05f6 0x7741ae84fd09f6 0x27e08d80a10072)) (q (w 0x2c4c37d8c5f03e1 0x37c429585ef12a2 0x2841b0835d0072 0x19c170813083df) (w 0x29c408488a68263 0x51432f85a305f6 0xe408d81310dfe 0x2841b0835d069a))) (q (q (w 0x42604f84ad03ba 0x4c62568e75026d 0x65409881f90fdd 0x197c11682310c6a) (w 0x19c310853318aa 0x4b40908077039e 0xd7401c84ad0212 0x77404f81ef06c2)) (q (w 0x28d204fc11b0142 0x2c27b8d1b1866 0xe404f84fb09fa 0x346c79a8bef0142) (w 0x7ec08d809f0142 0x27c050811b1a36 0x4c60228d568213 0x2f0c2fb8f9303f5)))))) (q (q (q (q (q (w 0xe408d8e531a36 0x42404f80110142 0x3df440d8ce2813f 0x7741b0835d0072) (w 0x1882084c09f0142 0x2c3c68d8181086e 0x46e06180a11efa 0xd8401c84fd0212)) (q (w 0x4de04f80a103ba 0x4240088e530235 0x7741b0809f026e 0xe60a180390142) (w 0x27e0fc822304ad 0xa9a050c0450131 0x42619181db04ea 0x19e208dc5650571))) (q (q (w 0x76466f41378642 0xe63f08038828b 0x60646d835510d9 0x3c540c08425146d) (w 0x28bc44686270c2e 0x1df43ba89d3164a 0x179471e86390eee 0xba41b5825903ea)) (q (w 0x2d3c06b834b01ee 0xf6c1f981e901a6 0x19c2bf85772012 0x126c18f84fd098a) (w 0x6062d184f70072 0x16cc1b484a905d1 0x15dc0328341045e 0xe403c8ab70302)))) (q (q (q (w 0x60618f86730caa 0x19540c0812f1769 0x23aa0c0c31f0ce6 0x165c49841958c0a) (w 0xe6c3b2851283b7 0x27d44e087410ed2 0x2a142d283550e9e 0x24a448b88f3084a)) (q (w 0x76c42a88e3124a 0x2f2c47641db9bce 0x77647388f111aa 0x37d412581db0aed) (w 0x2224254838b00f2 0x45c70383db07ea 0x13dc27d84c50302 0x60618f8bd10072))) (q (q (w 0x13dc0c088470aed 0x1fba0c0c4fd09f6 0x78425880f7021a 0x1e4069855b10ce) (w 0xb1c02580390936 0x13dc27e88470302 0x92c2af40f789f6 0x3dc00988130716)) (q (w 0x60418f84fb09ee 0x197c2c2834a81ef 0x18d413c82df00f2 0x13ec1c780390952) (w 0x170c703410d89ee 0xd0413c80790792 0x4342588635063e 0x23841e0823a821b))))) (q (q (q (q (w 0x29cc19c81a511ae 0x168c03c85390a76 0x1b4c169865f0422 0x16b42d58a7f0e16) (w 0xd0c1b24181942e 0x12a43ad807883b7 0x19540ed8af71112 0x77464681811ad2)) (q (w 0x18647208e310f96 0x25cc5178741032a 0x1dfc4fa875d0e0e 0x18e43bb877d0eea) (w 0x131425286330a9e 0x19cc5e8803909fa 0x13dc07b84fb063e 0x3dc1f380f7021a))) (q (q (w 0x160c053853881ef 0x3dc2fd8268814f 0x104478640f789ee 0xe2c1a280130962) (w 0x7ea086c6330ac2 0x126c0fa8d9912b2 0x8a410e41818afe 0x2adc667818104ae)) (q (w 0x6062bf81d70bf6 0x49418382611ac9 0x197c39083d90962 0x75c31a80d30a5a) (w 0x15fc0eb810d0302 0x211c2fd80f70072 0x34e27d84f709fa 0x253c0f0801304f9)))) (q (q (q (w 0x211c2fd8633021a 0x43627d84f709fa 0x4960bf81491f2d 0x78409289590fdd) (w 0x18d4296838b0abe 0xe4086804b0936 0xb1c27e85fb01ee 0x195a086c4f709f6)) (q (w 0x34c336865b0d26 0x329a069c0f7021a 0x17c31c8775145e 0x13dc26280f701a6) (w 0x2c3444340d38072 0x2fba07bc913113e 0x496069810d8ada 0x1dd4517845711cd))) (q (q (w 0x227c0d781568293 0x55a0c0c8091226 0x656400889b126e 0x4ee22084570276) (w 0x143c09d845711f9 0x157c1b581490302 0x1e1404b88130496 0x13ec637812510f2)) (q (w 0xc7c2fd80d309fa 0x1dd4517877713a6 0x18e43bf87410fce 0x49601c84c509ee) (w 0x75c22b836b0abd 0x27d447c80f70ada 0x3de3ba8a2f0eee 0x382209dc4570329))))))) (q (q (q (q (q (q (w 0x157c1b5813b08ae 0x1e1404b88130496 0x13f427d810d10f2 0x1ddc4fa831f0bf6) (w 0x130431c8775145e 0xe426284f71f16 0x4ee2b68d10821b 0x49407b810d1ed1)) (q (w 0x1d043f385fb01a6 0x131427b86390efe 0x20c04f40f79c2a 0x15b41d281d71026) (w 0xaf418f85fb111e 0x27e06980f7114e 0x3de0ab864f153d 0x157c1b5845716b9))) (q (q (w 0x28bc07b856d03ae 0x2dbc7b486390eea 0x233a07bc4c50bf6 0x496491810d8c9e) (w 0x27c06984f701ee 0x1b0204fc09f0426 0x1a42069cccb17e6 0x5443708a7f01ba)) (q (w 0x32341ba845b04ba 0x151460c81bf12aa 0x3f24450889b0da2 0x1fb43d5889f14ea) (w 0x27d416088991146 0x1df44b98b250eee 0x1d043f38775145e 0x3de70a86390efe)))) (q (q (q (w 0x3da0a4ca391185 0x13dc04f8039098a 0x1ba410280a68303 0x402a86b70e1e) (w 0x1d747de85ad0b56 0x171c42a87d713ea 0x649485a5123e 0x6f44c78b511179)) (q (w 0x1d4c22d896f01aa 0xdd442a87d70e4a 0x29e2e3875706e6 0x8e425287570002) (w 0x131427b89011982 0x247c2e3803911e6 0x17c18f82d31252 0x6044928917114e))) (q (q (w 0x27e01c84f7013e 0x9b44f3812f01ad 0x9ac76640d7863e 0x60606a82b5115e) (w 0xad40c08323115d 0x13dc47386390e92 0x23220c0c039098a 0x3745ef41958c9e)) (q (w 0x21f40d08b55034e 0x16ac46083510276 0x3e7c2d28a85052e 0x9ac62140dd8472) (w 0x323432780dc8277 0x2c944fa85fb032a 0x743bf87410efa 0xdac642877713a6))))) (q (q (q (q (w 0x1dd4517845b08ae 0x1cd428940dd8c72 0x686212836f1502 0x1dfc3a087e701b9) (w 0x35c0c08639098a 0x35c27b8b5d013e 0x27c06b810d013e 0x35409d8f9c81bb)) (q (w 0x28bc06e88fd08b6 0x13dc26286390eea 0x35c10940dd813e 0x6b206bc0dd013e) (w 0x184c37086f904ba 0x171c4b783591586 0x23b42d28157052e 0x27d447588ef11e2))) (q (q (w 0x1df44b98b250eee 0xbf414440dd8c72 0x26fc2eb413b84da 0x69e09d809e8303) (w 0x193c46581811155 0x6b613585a68303 0x67c1a881a70302 0x25cc4fa8157052e)) (q (w 0x1dfc3a087e70efa 0x3543bb89d3003a 0x27c13f80dd08b6 0x18e43ba8a2f098a) (w 0x4ea0d3c0d70072 0x168c55e813b833e 0x27c0d3810d105e 0x16c40d18abc821b)))) (q (q (q (w 0x38406f81c5125e 0x6b445c41a386e6 0x32344df8bf30346 0x43449189131236) (w 0x115c22d8c8501aa 0x9fc11c80dd003a 0x25cc3bb89d3013e 0x1f9c3ba8a2f0efa)) (q (w 0x35c31c877f0e82 0x36e2086c039098a 0x107c309837704ba 0x80c60c85a506a2) (w 0x38248108c8d15fe 0x23e447e88ff1f42 0x43447d87bf11ce 0x2c944b987410fce))) (q (q (w 0x1ddc3be877f13ea 0x35c01c84c50c72 0x3540d6410d89ee 0x18e43ba8a2f08b6) (w 0x169409d853a834f 0x17c18f80a713ea 0x13dc4808929124a 0x27c262891f0072)) (q (w 0xb1a04fc0d7021a 0x9ac6cc40d78ad6 0x27c04e8148821b 0x10944f1413b8072) (w 0x2cb432788c910fa 0x32c454041ad81ae 0x23c2b486f4835f 0x4ec0d6809f0072)))))) (q (q (q (q (q (w 0x23c27b84fb013a 0x1fea09dc09f0072 0x222c15e88a3021a 0xe404784fb01ae) (w 0x30e443840d789ee 0x228c15e888b057e 0x4343de8294835b 0x23c09d80d7035a)) (q (w 0x2740928039013e 0xb1a04fc09f0072 0xb1444040d78ace 0x2b02086c8f31132) (w 0x4ee46888c11d06 0x364c2588aab1005 0x5fc0a0814700c6 0x126c27e84fb12b2))) (q (q (w 0x50602584f70072 0x4ec0a0864f0f71 0x374a086c039021a 0x35c77a810d0646) (w 0x35e27b809f09f6 0x95c119866d0c51 0x9142f682230372 0x43652d826303ae)) (q (w 0x240444d82c51105 0x228c162888a8277 0x434738864f124a 0x27c06b811b1dea) (w 0x27a06bc09f1bba 0x3a74498410d9dea 0x27c2f6867d1bba 0x13dc01c810d00be)))) (q (q (q (w 0xe8452a40d781ae 0x91c4fd855f086a 0x2694340856304a2 0x27c2f680d7011e) (w 0x301a04fc4fb0072 0xe427b88e7098a 0x43615a88ae81af 0x46e29585f71896)) (q (w 0x18e408d836b01ad 0xb3a06bc039013e 0x166c03086550232 0x312c3ec824b18d6) (w 0x131422b836b1a5a 0x1dd4517852b0bee 0x73409d411b813e 0xdac59c88d70ada))) (q (q (w 0x22c40f08bbf0ab6 0x335c08d88f9056a 0x27c29584f70bee 0x180a08dc77d0e0e) (w 0x34b41b5813b856a 0x131408d832304a2 0x1dd4517809f09ee 0x50615a88ba8237)) (q (w 0x46c446836b1896 0x17dc2628775145e 0x35c04f852b09ee 0xac444740d78c72) (w 0x115c1b587d90237 0x28bc480852b117a 0x15b459c88e2828f 0xdac0d6c52b14da))))) (q (q (q (q (w 0x1c04158888f0fb2 0x14ac26288bd028e 0x51e01c88f309ee 0x21d406a816f021d) (w 0xafc22c85131dc2 0x28bc39f842507aa 0x1c1c24d88e30716 0x6b42b688a70e02)) (q (w 0x245c27d84c51b52 0xe447984f71202 0x14ac2ad8323169a 0x7842fb8bbf06d6) (w 0xaf4453410f813e 0x51c087888f039a 0x24a404f89170a56 0x19f404240d781ae))) (q (q (w 0x35e04f80d7021f 0x18e43ba8a2f0275 0x13dc04f8b4d00be 0x22da09dc039098a) (w 0x206c5904147856a 0x168c29c834d0f3e 0x17dc15a893112da 0x17c31c877713ea)) (q (w 0xe427b809f169a 0x2fba09dc13b06d6 0x28bc22d80d51b9e 0x353c19186390eea) (w 0x13145a684f700be 0x27c09d81cd0072 0x2ec5d1413b81ae 0xb2c6be897d10f6)))) (q (q (q (w 0x35449882b519f2 0x2d3402f84fd08b6 0xe426284f7013e 0x18e43ba8a2f1aa2) (w 0x13dc04f8b4d00be 0x35415041ad8072 0xc8c262845b037f 0x1dd45178633035a)) (q (w 0x1e45a6805f0c72 0x35c09d85330a62 0x75e04f803909ee 0x75c1608af11135) (w 0x6b41918b4d00be 0x18cc299853100f2 0xe427b80d70276 0x15a455940d7813e))) (q (q (w 0x93437d8d2d0b42 0x13f427d84f704a2 0xe4047852b0bee 0x14ac2b58a6c8277) (w 0x4ec33d8cd6835b 0x27c06b8039011e 0x35e15a8cd2813f 0x4ee5b584fd09f6)) (q (w 0x4ec14987a3176d 0x24401d8d2d0f06 0x13f427d800b001a 0x151209dc09f185a) (w 0x274c5f981a30ba2 0x18e43be89730eee 0xdd41b980e1128e 0x1d040158c8d01be)))))))) (q (q (q (q (q (w 0x28bc22d84570efe 0x13dc3cc84c50eea 0x2cc431c86f30032 0x13ec005800d0072) (w 0x183200ccc2d09fa 0x334c00c80171bba 0x13f40068c2d0016 0x26d4620401989f6)) (q (w 0x9ac33682a68057 0x1e0c1608c411652 0x2c53d80910c9e 0x1e8c5a0800d185a) (w 0x13ec27e80190526 0x4ec27d84fd0e12 0x13ec27e843116d6 0x34b47f74019813e))) (q (q (w 0xec00c808f013a 0x30b4048800b001a 0xe427d84fd013e 0x27e1a284aa8033) (w 0x14ac06fcf5518d5 0x14b404f856081c3 0x211c1d283ae813f 0x17ec191807d00f2)) (q (w 0x22e209dc08108aa 0x2ec4bf828d0d7a 0x22ec4988d7d04e2 0x4ee191813b056a) (w 0x1e442383a50235 0x17ec19188bd00fa 0x3bda08dc08108aa 0x4ec468811b01c2)))) (q (q (q (w 0x1e2404f824d1666 0x17ec00c8b1704a2 0x37616080dc81c3 0x46e2f6867d0ced) (w 0x46c5a680dd11e5 0x38401c8019063e 0x4347378f9281bb 0xe447980191186)) (q (w 0xfa46f140dd81ba 0x4ee2f689928237 0xc7c0d1c0190cf1 0x134c6c7894283af) (w 0x213448989231146 0x2e5403a893083b7 0x2040eb8945049e 0x20ebc31f00fa))) (q (q (w 0x81a000c9d318b6 0x29a0eec26d05fa 0x171c16987570002 0x1d82000c91f1252) (w 0x5443728c5b0d46 0x3064308861304ba 0x133c4a1876d0ed2 0xb4c2d2800109a6)) (q (w 0x171c42a88190fae 0x229c000c91f1252 0x75c48b892503ba 0x642528b4d063e) (w 0x29e06e80e10472 0x250c327876d1129 0x7411c80f709a6 0x26fc642877713a6))))) (q (q (q (q (w 0x322c4b98775145e 0x18e43be8b250b8e 0x69c0c041e188aa 0x743ba8a2f08b6) (w 0x2bfc1b9877713a6 0x2c942e38c8b12e6 0x72a0c0c6390efa 0x169437082cb0386)) (q (w 0x1b64371864f1f3e 0x9fc0c084d300de 0x25bc6458e6703c2 0x2c944fa82390b8e) (w 0x3f844df8c850eee 0x1df44b98775145e 0x384053805f0c72 0x60606e803908aa))) (q (q (w 0x27d411c81db01ed 0x32143bb89d3003a 0x25cc3ba8a2f137e 0x3de22a86390efa) (w 0x3e4c4a283230805 0x3f840c080f71f3a 0x17c03e80810032 0xe422a80dd014e)) (q (w 0x3de053812501c2 0x26e20c0c2a91059 0xb2c6be887b008a 0xad43af88ad0cf2) (w 0x18e43be870700fa 0x17dc7c98987028e 0x640e7805f01ee 0x115407080dd014e)))) (q (q (q (w 0xad441640dd8072 0x3e4c06e8140828f 0x17c00c80f70bee 0x38422a8039014e) (w 0x33ea053c0190276 0x2db446240dd89a6 0x3de0eb80a701c3 0x193c0d3ca851181)) (q (w 0x1e9431c877713ea 0x52431c877d0e0e 0x272c1b58381024a 0x17ec128809f07c2) (w 0x20400c8039162e 0x43204fc0f703ae 0x2a8463041db8072 0x69c57f836b1396))) (q (w 0x1ddc4fa807d1196 0x76c327877d12e6 0x75c07b809f0032 0x75c0928f9d0c72) (w 0x3b7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,22655951781144169432205111166216817820498865332270),(1,38457178083415398552338548598671439295824240099332),(2,1153058408503115989),(3,1540284404982276118),(4,140203907596478),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,140202766754011),(14,22817710085),(17,140204444491992),(18,140204444491989),(19,23892852804),(20,1540300897656692758),(21,62266432002201985425260596),(26,106663500726409),(27,106663500767378),(28,17114554581),(29,109414427410578),(31,1144050660432199899),(32,145138219417609),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(42,15089778950057228369924),(43,1144051209248342203),(44,69521056871586679282237592),(45,810737553594581141),(46,8560194581487600410695),(47,69521499755592179791642744),(51,13691617436),(55,14942214005766452543494),(56,968374537145335961),(57,968374537346662553),(58,140200283398310),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,16107577515),(66,17181843691),(71,136904634491092),(72,113261375971486),(73,9372067512210538848468),(74,126457461932231),(76,8892375579258613211272),(77,1540282755445907475),(78,136903896236219),(79,5172628539734844800281819519246457),(80,72846340826355751168843929),(83,9408956493459459792983),(87,4828646273487268707177574572442548048733716484),(88,1153061707037761695),(92,17181794491),(102,810733705035423890),(103,954848893111279762),(104,8191322755908301471890),(105,32522202728817430559735101680954793600481600077828),(107,927841590474686585),(110,1540284404713578527),(111,71939757254720655658926227),(112,128657223270486),(113,10256632915856673923090),(121,594281344819634416248291901576),(122,963857191877664914),(123,631424382070445200430872256633),(132,1148518522038804630),(134,116560447348820),(135,17114734827),(138,122060489220291),(139,129758010237125),(140,94569275646117),(141,594281344819616400200514977928),(142,8634062633576015757464),(146,131957100331120),(152,4706088545755149215797724698714265),(155,1148548761762881695),(157,140203907596463),(158,12987016787982039982109),(160,131953610137712),(161,17114603739),(162,77077581330128137985908905),(163,12214804497),(164,128657089052756),(168,2292105426830165765949484571869188),(169,1053941830285353125),(170,117269973957713831009583108),(171,66528037658660),(172,544992186069606473),(173,1044962122311262374),(174,616558824954601489610138919048),(185,12986944728738600034329),(189,6752301057431852834952),(190,1148545463832142019),(191,123156108132508),(192,12214247441),(193,9445881502952087322776),(196,128658296987795),(197,1878024136908111907),(202,123157785436256),(204,103915862737067),(205,71939794188730202393526444),(206,71032730672951778725888163),(208,275402446795499805918752226239762535644730729150070788),(209,1148548761897361598),(211,107601777481063140648722490),(214,1121525515335098537),(215,13171484234766650777648),(219,94569275629730),(220,98967590576290),(221,129758144454851),(223,104465887019031),(225,61151749631735376533631753414062276645),(226,32702359267591966461027046038783956510260336836612),(229,10846928735012546469922),(230,15168102581),(231,1049465171914481850),(235,9408848404317476348025),(237,5172628539734844768753870865555577),(238,9408839397118221656239),(241,819750800968704162),(242,1035923583082487970),(243,569519521534910338388012220568),(245,34156139382774986936344649),(257,544997684701651024),(262,132506923401403),(265,136355146842232),(268,589330793994077818007768629410),(271,5030631862445380626379100524970136),(273,12080996517),(283,126455917781094),(286,932356736383549611),(287,66526158290973),(288,128657222787158),(289,140754535530677),(290,8523301082347280318628),(292,72544367765493358238351496),(297,628946084140271246017618886854),(306,72846562326909967893078152),(307,131953275027628),(320,140204444295337),(322,113262516822174),(328,139648178307113),(331,195720653922372),(332,71939609680754869964038323),(333,124257096229015),(363,15503630499),(364,589330491430581521023703023778),(365,130304208838818),(366,954852741670437013),(369,15033917536),(371,115461271264321231934701630),(375,1044962122311393487),(380,102816485318825),(385,100617462063273),(389,16644489396),(392,17114800364),(404,139650796044470),(405,17181688027),(409,126941897041498023112982608),(410,129207516225731),(423,66526628192276),(425,8781713157805590405283),(433,112163609419970),(434,116561655931074),(435,128655075737706),(438,1585320401457250335),(443,12027664488512367419458),(454,1035941177416278210),(456,1035945575865442498),(467,70125704329909420399337638),(468,1541591888941272553707278082113540),(471,12215189625),(472,12544632746370189197397),(476,139649252262014),(479,129207516225723),(488,1153061708111864023),(491,39881586526911834102938031823738617940),(494,72544109393965143806951560),(495,918833841732690068),(496,70730351788226114873671831),(497,23891517517),(498,139648178307193),(499,128658297020563),(500,131956429430987),(503,15772115107),(508,533621239656033187857368314968307694436358),(509,12396711969873451384904),(511,8523413686633763471555),(512,102264782405673),(513,104465887043750),(515,963885232645791938),(516,8560293671679284551816),(522,17181483195),(526,12987079838375816536096),(528,812122821726079749789688602649),(529,4103490942438335451143823484400086621796483076),(531,12396644407632502292552),(536,1008919577906888800),(540,5030532812734094794247907910098985),(541,1080987069898670280),(546,1531274456545697812),(549,8191340774156578226328),(561,102265856917562),(562,594281949503941184542880481334),(570,118211795820740),(572,5172596350271066055452185973031071),(573,1058449278673240217),(591,614085967338297850455674658953),(601,999919527356784787),(605,1531273906789916740),(622,1720444884026581023),(623,7822234736652945916055),(624,136903493492905),(630,1855536379099480096),(648,279807093454717276362448961568),(652,9408807852129016660127),(653,6936791021112001437803),(654,72542522829856867729309832),(658,7221379650771100442851810400665606),(659,8670969634170376511647),(660,927842140700262550),(666,1080994218401947837),(667,129756130918580),(671,1603340846676647972),(675,24025817095),(678,64079746962663132638675090),(683,77077839584549566758051999),(695,1035946124077498515),(702,140753663385813),(708,9150409311109021220904),(710,130307899932843),(711,9408915951165329825973),(714,116558635663509),(715,102816619552937),(731,911184322067966076071631921210),(732,8892402629444485013660),(736,16175177884),(748,1612358492499927119),(749,1720444883556876335),(750,846776247694762153),(751,140203907703006),(766,8707822577826521374876),(767,112161730027669),(771,128654940913719),(780,1477307135977652241),(781,77380661380294631497326750),(784,15906726044),(785,1058448728917426329),(786,846779546229661850),(790,71939757254703061325463722),(791,7971858513342609071218873367396356),(792,1058450378587398298),(802,70729171052474814881349786),(809,1801509127295025210),(812,8781690634858308944030),(814,1062959475772563528),(817,1058456975657246874),(838,66526628192333),(842,102765373190331266228781141),(843,1144036913717919918),(844,14794631044877875544068),(845,16175161569),(846,66526628192329),(847,16712081640),(848,17114603708),(850,3547457),(851,3579091739247999639577),(852,4683329373911403442166338866921573934539259908),(854,3252489),(855,16712081639),(856,14499483139698522718212),(857,14610163604140780027908),(858,11073953900),(860,13245334258707493216329),(861,14351918195407746891782),(863,14610172612439680614406),(865,2555846080552147868674356565639174),(866,3514711),(867,3547417),(868,3186967),(869,122060489056415),(870,1040455772025512107),(874,3219749),(875,628946084140073060143002009721),(877,136351925076075),(878,8120729636),(879,195720318197837),(883,508967238280585257),(885,3416373),(888,3285329),(889,106663500726289),(890,17114800360),(891,104465886945443),(894,3252551),(898,3449161),(899,3481929),(900,1035941175671111782),(902,981891382267494490),(906,873800593164091450),(908,136903627710633),(909,194069977014345),(910,3449173),(912,112712626946228),(913,1860056470931497033),(915,3449175),(917,7158147440902082330770),(921,237712598388855283939478208516),(923,127008827916394),(928,3514721),(929,999917327796682898),(932,207264250781718),(933,3449189),(934,12986944727088997507152),(936,42706621968369845023650999375186198690),(938,1896075923175432265),(939,495452590168531014),(943,99136086636484344456847433),(945,118780540864369113610452996),(950,1032560773895185343137299169284),(951,1585355586030764112),(953,1121524415018467525),(956,2891897),(957,180875367620644),(961,1053948976305422442),(965,873798394140835894),(966,954869784503271508),(968,578493317627761946534930953163900851453958),(970,75264487744112171928584345),(971,9371873833234554273950),(972,963883581633183830),(973,139650191786110),(974,7933027793835606130841),(976,900826590115070006),(977,9408767321931125080118),(979,72846340844380046826700936),(980,986407080079646870),(982,1540284404982276166),(984,12618036870511374032969),(986,1724175665335251888982071854546948),(989,1736709),(990,136904701452441),(994,136904701550793),(995,1148518522441556137),(996,8892393622247847977167),(998,103915124465826),(1000,815249400364548244),(1001,76774870129267027284869246),(1002,229254349103172),(1004,9408879933363896836265),(1006,140203907670206),(1007,136904970084539),(1011,193529079644177),(1013,118210252169363),(1017,846776247292067988),(1019,12617949347),(1023,1071984270166769859),(1027,1004420374849577106),(1029,15772180658),(1035,15168086179),(1037,15772065955),(1039,16711950489),(1041,544982288719847449),(1047,15839223989),(1049,11476992165),(1051,1148521271623344298),(1053,123709488275604),(1055,1062978718233223331),(1057,981897980142665818),(1061,1085494518957334697),(1063,8670987650768714547362),(1065,569483248557709473859642834972),(1067,64684431255924476971516053),(1069,4169446102449645084745),(1075,8560329705973593170078),(1076,7932924208294793601177),(1176,12215287929),(1177,846776797450502265),(1178,9372026984762365960366),(1181,972895730301067417),(1182,13208868674100882366502),(1183,846779545692692634),(1184,15033172059),(1185,14462598659850004201478),(1186,131405465313438),(1189,1121523315708190921),(1192,140203504918735),(1193,972895730032459922),(1196,65289890285396626838331528),(1197,3375225),(1198,594281949503896141948596985914),(1199,140204444598462),(1200,140204444598494),(1201,70126220951329077374369958),(1202,17114693857),(1204,131404995747998),(1205,140754200109225),(1206,8781713157805590667445),(1207,1612350796187099174),(1208,3468402264857574424644),(1209,3481959),(1210,1531274456545533971),(1211,140754200109209),(1214,1008905834280001694),(1215,15772475570),(1216,594281343602018690347736285320),(1217,186923151433801),(1218,3481957),(1220,25300926532),(1221,122060489056403),(1222,8080520683831013138586),(1224,2924665),(1226,140203907596495),(1227,15503605923),(1228,122060489089183),(1230,1071985917487964323),(1231,8560329705972250853545),(1232,17181548747),(1233,131406539481295),(1235,1144037465621446831),(1236,1148549312122773662),(1237,1121518367436087446),(1238,139650191573045),(1239,140204444491929),(1240,195718774595620),(1241,3383655),(1242,100617462005910),(1243,1540282755446136857),(1244,70124745031654246773407880),(1245,873798944970522770),(1246,999919527021535419),(1247,1612476689999913039),(1248,3514697),(1249,70125667485961969869537416),(1250,231464245330046),(1251,3252519),(1252,3088713),(1253,1148538315932745878),(1254,3088753),(1255,66527836299334),(1256,3383679),(1257,3416405),(1258,34155954870292205582065737),(1259,22885007428),(1260,1153058409308496073),(1261,986406529182982294),(1262,140754200223957),(1263,12987079838376689066064),(1264,118761551667395),(1266,104465887043734),(1267,104466155479194),(1268,136904768757976),(1269,136903694819497),(1270,3449209),(1271,118761551667401),(1272,1076469725167837367),(1273,8560329705973794521246),(1274,3416421),(1275,13171335596735547645977),(1276,75264192465593805678387366),(1278,34155954870293305093693513),(1279,29319845709414273399390228),(1280,6936818042713255731354),(1281,3137657),(1282,8781695141208057897161),(1283,1153061707843354831),(1284,1153061707843297487),(1285,1148521271623344282),(1286,8781695141208057634985),(1287,1612358493171146790),(1288,8671010166567828152483),(1289,1612358493171146822),(1290,139650460450868),(1291,2916357),(1292,846776247694041161),(1293,107603253436816251594113076),(1294,1035941177416278213),(1295,2892117),(1296,67103463594872390540550306),(1297,4868357730336286129722185636372574),(1299,12987016787982039982112),(1300,1612349146651091017),(1302,12581188418360430002249),(1303,3383639),(1304,1148554810352296158),(1305,136904768675993),(1306,1153061708111470767),(1309,414377899526103081),(1310,66526628192324),(1311,12986944727639021772832),(1312,3473529),(1313,3448953),(1314,1153061708111790287),(1315,1153061708111732943),(1316,66526158290964),(1317,824256599686406294),(1318,8302039254095380144290),(1319,67707815797175520949682326),(1320,9372067505057135509588),(1321,76775645059171102991573206),(1323,1153058408503091386),(1327,8560329682332281020552),(1328,38365834231082217119950820412320787017032888532996),(1329,14228742341),(1330,196269000269892),(1331,59379802611785),(1332,1612358492768493606),(1333,1540287703718486089),(1334,8671014676765800259753),(1335,136904768757961),(1337,195720318197833),(1339,6912925703),(1340,8781708649256550129839),(1341,113261375897751),(1342,1080992565644075062),(1343,14315015698961427202052),(1344,13577312604388260913200),(1345,1531277205727518788),(1346,1603343596932210761),(1347,812161209806789387997778976838),(1348,196823789453415),(1350,2097261),(1351,1153061707843330255),(1352,18777576760563004021777789822957649924),(1353,13577312605488510935113),(1354,8781708649257691013290),(1357,12215189557),(1358,1540278906014588953),(1360,122060488761491),(1361,103366375415972),(1362,1053968769662468258),(1363,102816485245076),(1364,59379332751380),(1366,140204444393625),(1367,4058770141606545367113),(1368,12987016787982039982105),(1370,486439342995439636),(1371,131957302050973),(1372,1071983718196240547),(1373,102266662019124),(1374,8121057316),(1375,108208306737015008109715529),(1376,66526158331940),(1378,8560329681232299581576),(1379,106389641527147773230243913),(1380,109963243364424),(1381,1697919189106991177),(1382,77078171670982740510433400),(1384,128654941085748),(1385,17114800344),(1386,3579091739247865405465),(1387,1153058408100339881),(1388,3800452668132514504777),(1389,1153041914888937619),(1390,7969961814378463568008),(1391,1071986469458731210),(1392,3449191),(1393,9408767324130752495737),(1394,12987016787982040137801),(1395,1144030867007455301),(1396,136904768676041),(1398,23892697156),(1399,4169401061505434820681),(1401,1040435979809480854),(1402,140754200223897),(1405,968391031162069145),(1406,102266661724212),(1407,1612350796187099206),(1408,7969952806079697199240),(1409,855787295844245658),(1410,2892119),(1411,188026622558295),(1412,1540314091997552710),(1413,128654940790836),(1414,1603343596931948585),(1415,13691756725),(1417,14698406047),(1418,139653681676340),(1419,1148544913472209071),(1420,963877533245440151),(1421,12987016787981905764377),(1422,968378385771577491),(1423,17181401269),(1425,99136086636484344456749124),(1426,3481969),(1428,17181794485),(1429,131956026589296),(1431,1144042955796766823),(1432,954876382378442836),(1433,140203907670238),(1434,71939794188730202729169068),(1435,119858982232154),(1436,12101573072443377524806),(1438,1153061708111864030),(1440,927843789497942074),(1442,109409528037479),(1443,102264782405687),(1444,22079701060),(1445,102816485359764),(1447,15168135351),(1449,103366375415956),(1450,1657386792527724585),(1451,195720653414436),(1452,9445854482457324355730),(1454,117660227297366),(1455,4058770141606545268804),(1456,8043757814362546061384),(1457,128656686538949),(1458,126456320319590),(1459,1603340845535633449),(1460,999917328065355935),(1464,1153061706769293471),(1466,136903627808916),(1467,1040435979809603753),(1468,128657491050555),(1469,102265856147511),(1470,15772123292),(1471,16712081577),(1472,140204444623017),(1474,414377899861647401),(1476,66527366266918),(1477,1153061708514156719),(1478,544992185599729702),(1480,1148548761561784510),(1481,129205167104153),(1482,104466155479210),(1483,193520556802065),(1484,1153058408234557609),(1485,66526762426390),(1487,9187383865151929393302),(1488,1071985917353828522),(1489,7416352313939464470676),(1490,1153058409576882389),(1491,1544788004810915872),(1492,1053958868621434964),(1493,77380661371278630511632457),(1494,71637488735172821102379162),(1495,1058450378587521197),(1496,128657088569428),(1497,1004406083547447455),(1499,927843789497942123),(1500,8301940156211544694937),(1501,70126220946838673564442820),(1502,72846340934452039373889689),(1504,1062978720179642575),(1506,1040435980078080169),(1507,136903493329049),(1508,140754200305879),(1512,1080987070838218952),(1513,140750710350011),(1514,71939757146614470708412578),(1515,1720444884026638391),(1516,1013427027838517396),(1517,3210093796932524212246),(1518,1004422574141300882),(1520,628946084214071732561583390922),(1521,9408807860376494784662),(1522,8707921659766834151599),(1523,1144037465285902431),(1524,14631256191),(1526,1058453127299514548),(1527,12080971897),(1528,8043744285420178628660),(1529,186923486978125),(1530,139652607492155),(1531,17047437371),(1532,927841590474768542),(1533,1153058409308422345),(1534,1477290636524396551),(1535,140754200207513),(1536,124807321936022),(1537,13577312604388260913193),(1538,34155954870293305429254217),(1540,194069977014340),(1541,8855491107651666583633),(1542,968378385771675801),(1543,12986944728738533318729),(1544,999917878961954969),(1545,999917329071923353),(1546,1076460377775333538),(1547,1153058409375523029),(1549,12101424440460393652249),(1550,819742003801809045),(1551,139649252048949),(1552,139650057699387),(1553,102264782970904),(1554,1153058409308299417),(1555,1144020970262388862),(1556,927837191622869129),(1557,927837192025522216),(1559,1477227411921223688),(1560,1477290084553793604),(1562,8855473082259450224692),(1564,136902687924377),(1566,1148538315395580050),(1568,927840490963058740),(1570,12101964876264102830088),(1571,98966449619093),(1572,72544109506560082629173384),(1574,1585320401457225760),(1575,14698496159),(1576,986399381149384853),(1577,15503646883),(1578,15772082339),(1579,15168102547),(1580,1531274456545533981),(1581,1531277205324603421),(1582,1053954476615459010),(1583,128106796474565),(1584,67103315993896003271114898),(1586,9187446923243293974664),(1587,8265114209413078630536),(1588,495210171447647959731914588167),(1589,1071985919098437788),(1590,8191313736063253135377),(1592,118211795427476),(1593,1153061707843035311),(1594,9777116656828877504516),(1596,959374484850303128),(1598,13624737989),(1599,118761551651016),(1600,136903493451929),(1602,22951944199),(1603,140204444541097),(1604,124808261599429),(1605,202317723713553),(1607,9408879931165477650614),(1608,14315105791298295660616),(1610,180333329285137),(1611,69521462848593782441025686),(1612,15168135315),(1613,8892389116999288766630),(1614,927837191354384408),(1615,9187518980837935972488),(1617,633902376736029476273035395222),(1618,1148544913002586302),(1622,8781695141206715383966),(1627,8744603470484557111450),(1630,120410080764061),(1631,194069977014292),(1632,436900846606131229),(1633,139653681234011),(1634,14698537114),(1636,959370086871089305),(1637,195720653479981),(1638,8043739782374401204373),(1641,927841590474686518),(1642,581901641568073349944506171554),(1643,1153061708111863998),(1644,102266661453849),(1648,9187528011130492027040),(1649,8744815143515535458450),(1650,1896059428487593992),(1651,689133216292995105),(1652,140203907621071),(1653,1085494517682479270),(1655,17181843643),(1656,999917328266371222),(1657,186922681638989),(1658,140203706294494),(1659,14093884491595019575358),(1660,103371643980144688172294198),(1663,66526292525078),(1665,136904701575337),(1667,579413671530262612657850040474),(1669,1144045709810909342),(1671,8670825501388973662362),(1672,8781695141206178521257),(1675,13577312605487772540969),(1676,112162736873636),(1678,1035932928931324066),(1679,1148548761762881719),(1681,131954214576300),(1682,1148547112294277310),(1683,594281041075375343067129479304),(1684,1013428126947401881),(1685,873800593164091483),(1686,1148547113099509926),(1687,463918595274227734),(1688,9187446939738250166418),(1690,131954080358574),(1692,117111478722713),(1695,959370087273767065),(1698,136903627808964),(1702,136351657132084),(1703,117659824758870),(1704,117659958976598),(1705,8486326530506013032598),(1706,16175079611),(1708,118761551470745),(1709,17114734779),(1711,508967238280806468),(1712,4169459615997507575881),(1716,13691756731),(1717,539799590273130441112164728978),(1718,1153061707843092655),(1719,128654135607349),(1720,17181843637),(1721,846776247694729379),(1722,1148544913472151727),(1723,3579078225700204445769),(1724,14631256171),(1725,128653061988458),(1726,12215058553),(1727,1067465274155245732),(1728,136904768659657),(1729,1121518367436087494),(1730,9445854494003337429145),(1732,1121526613773295805),(1733,1040432131183288470),(1734,132503701987481),(1736,1144020970128171134),(1738,9408915964910835785879),(1739,1148518522240229542),(1740,1148544910854865071),(1741,123709353566356),(1743,127008827957394),(1744,855784546662473897),(1745,8855482086162989105288),(1747,1040432131384615062),(1748,1040435979809628329),(1749,1085498917339250839),(1750,1076489519061254295),(1752,131406606360739),(1753,1144027566728003710),(1754,1040456322922242199),(1755,8781690634858913095846),(1757,9408879931715770310831),(1758,9408807860375689478291),(1759,1040449724778561682),(1760,1148518521434792089),(1761,9408807858725817925782),(1762,140203706294479),(1763,9408879922918737649830),(1764,8523301092793580413097),(1765,1157548814259364036),(1767,855784546259771542),(1768,1148531167764930743),(1769,140203907334319),(1770,106664910282911),(1772,124259109716151),(1773,1148540514955804839),(1774,17114734773),(1775,631421359645193179217444257938),(1778,981888635099136155),(1780,3579010648063273607177),(1781,846776247359185044),(1782,118211795656857),(1784,1148547113099706558),(1785,128657558904986),(1789,842271547012087957),(1791,8670956115124821647538),(1794,136351657132152),(1795,15839363259),(1799,1144050660902011104),(1801,7158196988744320671892),(1802,131953475919984),(1804,98966248038424),(1805,15503679651),(1806,139650057355305),(1807,139650057699454),(1808,628946084140262229470769823838),(1812,77076621919280773914279994),(1813,128654941290602),(1815,1148531167496429731),(1821,136351522422809),(1822,65289816489409283917758600),(1825,1144027566728003643),(1826,128655344189561),(1829,120410080796831),(1830,873802793596739734),(1831,1062978719843868847),(1833,1058467972920918175),(1834,139649252049017),(1835,131957099847792),(1836,139650191573113),(1837,1040455773703495846),(1838,136349643374647),(1840,16644489368),(1841,1148531167496462499),(1843,128657894359136),(1845,113812272791734),(1846,17047568570),(1849,72543150109230114912059504),(1850,16644489269),(1852,124830224987388032319029375),(1856,628943057840675982739585441860),(1857,837768498012176421),(1858,100617461989524),(1859,1053953926456688786),(1862,139654621249656),(1864,9187478466035421986971),(1865,628946084140262229470769823865),(1866,71335294340408090969014453),(1868,103371644043195086847918174),(1870,1153061708312797359),(1872,628941247625101817639655424092),(1873,1144016572014461054),(1874,1058470170266607775),(1877,1144050660901912764),(1879,9408825884671951364297),(1880,1017932277471527099),(1881,927846539149631651),(1882,1144046262788341919),(1883,136351656640553),(1884,136351657033848),(1887,1080992568865448047),(1889,34155954870289455863332886),(1891,122060489162949),(1892,129207516225741),(1897,122608030015637),(1899,1058466322579955899),(1900,103371644043204984734203962),(1901,129207717552335),(1902,77078171670982737490329720),(1904,120410080755861),(1905,71032361864182091096711346),(1907,8080547703229284343963),(1908,1062978718233108643),(1909,8781713157804248031390),(1910,126456320483430),(1911,131953878622320),(1912,139650057355385),(1913,8265105217605241397306),(1916,118761551274137),(1919,9372063005311704694879),(1920,106663500800151),(1922,927845989125308574),(1924,123709756727498),(1925,927842140230459543),(1927,631421964218832994419017760942),(1928,100617462022292),(1929,126455918166118),(1932,139650191917182),(1933,1040435979809603759),(1934,986407079945781434),(1935,103371644043204984465768502),(1938,139653681725498),(1939,1017930626794537106),(1945,136349643374645),(1946,136351522685048),(1947,139654621200510),(1949,999919527357014175),(1951,70729097265500169176367258),(1954,74961665921339462379929781),(1957,1117005968963780728),(1959,128655344173177),(1964,8855207363836739092616),(1966,873798943896707223),(1967,972882533544042632),(1968,116560715833428),(1970,11275534457),(1972,128654941036650),(1973,128654941085817),(1977,128654135779449),(1978,195728707903685),(1981,8781708649257691111597),(1982,15839363253),(1985,8892393605753562800324),(1986,1080995317913796767),(1987,1612349146651041871),(1988,9150512907099087233144),(1989,116560313131092),(1990,8707921669113622519971),(1991,8818561594561559543954),(1992,102266661969978),(1993,1148548761762848943),(1998,128655075254378),(1999,8855274891438910292004),(2002,102266662223930),(2004,8486502193434690511048),(2005,1058472368551665832),(2006,106663836426386),(2007,927837191354384437),(2009,100617460949013),(2011,7158151949999670575255),(2012,136904298897604),(2013,102265856147481),(2018,102266796572730),(2025,102265856147509),(2026,8707921669113823920309),(2032,128658297012326),(2034,100065759117365),(2036,1657454962584436816),(2037,12080840759),(2038,128654941290555),(2040,77077655004505645040197806),(2041,970579147049783329211019296774),(2042,102266796441658),(2043,1585320401457348639),(2045,4169459615447751761993),(2047,77077876482523720678924424),(2048,139650057355289),(2049,139650057568382),(2052,1080994218401947820),(2054,999919528027816085),(2058,123709353599129),(2059,140202431144138),(2060,1148554809949610209),(2061,16175079605),(2063,927851486079336520),(2064,4169446102449846394953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108728 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c6d0864f1f49 0x11a407684a3076e 0x2d942a1836b1396 0x73c01c877d12e6) (w 0x2d8c1f485c5013e 0x76c1918f930956 0x20400c81d701ee 0x128c6d0821e83c3)) (q (w 0x272c23480ed1c56 0xc8c01c854306d6 0x25cc48d8f930b8a 0x27c31c877d03c2) (w 0x76c2558b6307d2 0x27e040801901ee 0x1e207bc81b1261 0x93406f41db866a))) (q (q (w 0x12aa06fc5f70cf2 0x127c1d941e18b16 0x7be53183e90236 0x17dc7c980a71aa1) (w 0x7c600c813b013e 0x642fb8f9301ed 0xf347be893081ef 0x76c06f81e117ca)) (q (w 0x3e4c0f88b9101ee 0x75c09d809f0bee 0x42403c409f8032 0x381207bc08107c2) (w 0x42604f801903ba 0x9cc15380ed1e65 0x19e445389450212 0x1f4040831f03ba)))) (q (q (q (w 0x27c00c80a71202 0x75e04f82130213 0x238c1aa8b491671 0x393c1b583810b46) (w 0x944479852b1a5a 0x76e01c85f71722 0x16f432a87f30871 0x26e4775888f0b46)) (q (w 0x4140738103006e 0x3ea41c684a31396 0xcd4338807d0102 0x73c01c85f71722) (w 0x24a408481d703b6 0x245c05389010276 0x3ae201bc09f0032 0x2e441238251074e))) (q (q (w 0x75c0ed81cf0bee 0x29c480813b1252 0x42400c809f122e 0x11472e4105806e) (w 0x298c1de8eb7111e 0xe408284ab07d2 0x22f40eb81db039e 0x29c48089290212)) (q (w 0x6409d809f122e 0x3df44534105806e 0x37c43a81e1057e 0x11a463083cd0906) (w 0x1f401b81050956 0x27c48081d70032 0x368471d4037814e 0x21d425183b7008e))))) (q (q (q (q (w 0xd144e5846901da 0x12ac07b83e916c6 0x17ec4a281cf163a 0xdc7c983230bee) (w 0x240401c807d0102 0x42400c813b014e 0x17ec4b04037813e 0x6401c8037011e)) (q (w 0x1e0c7fd8016806f 0x10c4007800d203e 0xd5447140479662 0x3d2c15a87a2813f) (w 0xdc36580a78bf2 0x1ea06fc0190cf2 0x3d2a07bc115132e 0x4bc17280f71262))) (q (q (w 0x6406f84ad0642 0x146c4784105806e 0xbf413688f311de 0xa2c4ac85948213) (w 0x49c0bf828903e6 0x54c144413b84da 0x9b417e813b05e2 0x2ccc01b857f020a)) (q (w 0x126c06f83210032 0x74c0ad41058072 0x3eb4499413b8a5e 0x5f403d852f02b6) (w 0x37c1908cad1316 0xbf41368105006e 0x238a082c0190616 0xbf413681051432)))) (q (q (q (w 0x64599830b0212 0x2ac55341058072 0xd545608a49033e 0x9e408a807a8213) (w 0x56e6f4839a82a7 0x17142fc800b008d 0x2ccc01b8039020a 0x41606f83210032)) (q (w 0xdfc09d81ef1441 0xe42b68cad02fa 0x24ca09dc0370032 0xbf41368157033e) (w 0x4ec1d741d39f3a 0x2ccc06f8321020a 0x41409d8eb90032 0x6459980df0642))) (q (q (w 0x37c1908037014e 0x19140c98074814f 0x17e43d1812d05e6 0xa4c68f831d04e6) (w 0x29e00c8037014e 0x200206fc1a71199 0x416019802f19fe 0xad409dc64f1155)) (q (w 0x76e0538e4483af 0x84a0eec4cf08ad 0x14720edc0a703b6 0x3a1455184df0202) (w 0x4061358da703b2 0x1ea0f0c1d91b8d 0x40408a81b11542 0x45659980391b4e)))))) (q (q (q (q (q (w 0xcc017845d1001 0x7ce0ec8dc083e3 0x22040ab819f0201 0x7cc42f41019132) (w 0x3a442e41f397de 0x7cc1358da90542 0x7ce33c85f91e0a 0x78431c8acb112d)) (q (w 0x29ea0f0cbef1882 0xfd208acda7022a 0xd3443f83c50852 0xa5c5428b0f0caa) (w 0x1ddc0cf89f50512 0x30ac31c8a8f02ae 0x4040f0826b022a 0x222a080c0391666))) (q (q (w 0xc9408088a3022a 0xb3416082cb03e6 0x84c0ed80370032 0x37447394101814e) (w 0x49208ac3251c5e 0x6459980a70202 0x18446798150814f 0x406645801d0c26)) (q (w 0x184a0e9c1d31261 0x70a0edc25d0b52 0x1b542d281570eda 0x7406e81c91286) (w 0x26fc4b7877713a6 0x322c3ba8a2f12e6 0x18e43be8b250b8e 0x4140ca8b650276)))) (q (q (q (w 0xe40e98b5d021a 0xdd40ee401d814e 0x7600e8f9c8277 0x19f4058899519a5) (w 0xdc00c82b51176 0x767ce81d7003a 0x65630081371e95 0x2ec14481b11879)) (q (w 0x223c13682fd0516 0xacc15888a710ea 0x6430481951cea 0x7402f88bd006e) (w 0x3b720e1c0a70072 0x24a4058c67d0162 0xe400e805f0386 0x7605380370032))) (q (q (w 0x64c0e1c2250435 0xbf45ca84031546 0x25bc0de80748327 0x18e43be897303a7) (w 0xdc18e8193046e 0x34a0ebc0a7003a 0x274c62d87cf13ea 0x23bc45186390eee)) (q (w 0xb4c33084a503ae 0x18e43be8b251916 0x347c0c982e30b8a 0x7401b831d0032) (w 0x3fc433c40d38072 0x5220ebc6090c02 0x33a0a4c03901a6 0x26d41d983050206))))) (q (q (q (q (w 0xd3420d8aa31d0a 0x62414b8203033e 0x3d3c30480391f3e 0xdac0de864f12ba) (w 0x18242e38aff12de 0x25cc4fa8019039e 0x77631c87770efa 0x222c0228fff1879)) (q (w 0x78630482cb1af6 0x237a0f9c0451b45 0x1c1c0c4875f03c2 0x5240ee86390efa) (w 0x3f8401b81d71cce 0x6405380d3039e 0x34e06980e1003a 0x347c18e80090c01))) (q (q (w 0x52608a8f0e81c3 0x5240048325176d 0x52600c803701c2 0xdc18e81931c29) (w 0x640538149132a 0x7e20c4c0d3003a 0x6c40e88aa31a6a 0x62409241d7987a)) (q (w 0x34c00c8149132a 0x1e0a092c0a7003a 0xc947178dd10016 0x4944918009132a) (w 0x7401b801901a6 0x1dac57081d281a7 0x42d2825b0c26 0x247c4928901122e)))) (q (q (q (w 0x23cc2528929063a 0xc740c988a70b8a 0x17c00c8d1f159a 0xe401b801d014e) (w 0x14bc3e8400181a6 0x374400589ba803b 0x3dec3a840a7864a 0x19c432c83d31422)) (q (w 0x37c42f7852b0642 0x18c44c5807681a7 0x5262938125825a 0x401b895101ad) (w 0x1c2206bc019026e 0x72436141378292 0x4ec06e86f30a8a 0x334c005800f001a))) (q (q (w 0x4dc0a480dd8862 0xb4c2c08661094a 0x4de00c803701a6 0x4dc19080dd0e11) (w 0x1df43ba8973145e 0x19842528639020a 0xdc06982d30b02 0x35c2fa85c50032)) (q (w 0xf3479d40d38002 0x9cc6928dff0f46 0x1e6206bc293063a 0x1e641908d250292) (w 0x6406b895101a6 0x492069c001006e 0x25447a585270642 0xdc00c80d301af))))))) (q (q (q (q (q (q (w 0x2c4c19340d38002 0x3760d1803701a6 0x7bc0c284b300ed 0xb2c01c887b0396) (w 0x20b408286bf138e 0x640008335029e 0x21ec0f98d7c820b 0x150c1b581050382)) (q (w 0x28a42a288ad037a 0x22d445b8cd30276 0x25cc0e785c5056a 0x18e43ba8a2f0efa) (w 0x3742f7803701a6 0x37600080190bbe 0x17bc29583250cb1 0x1d7c80f41059be2))) (q (q (w 0x10c45988c290236 0x18e43be87070956 0x38bc19283910e12 0xe433c8335022a) (w 0xdc08281cf0bbe 0x375414f41158032 0x15140de8335024b 0x2cc44768325026f)) (q (w 0x25cc06981150b8a 0x37408286390efa 0xe40008019006e 0x14c40e682368293) (w 0x3b9c310859e8313 0x1da090c4af0242 0x1bdc789419398ae 0xf342c381931efa)))) (q (q (q (w 0x14cc72941218242 0x41438481890242 0x10c2090c019006e 0x4542e28121026e) (w 0x18e43be897301a6 0x400c803701ba 0x12ac08d87a0826f 0xa9c61480170ebe)) (q (w 0x29ec0058091001a 0xa4c01b80190072 0x15140de829e8313 0xe440c48dd50b8a) (w 0x73c0908137066a 0x25cc38380d3022a 0x41431c81490efa 0x642ef803701ba))) (q (q (w 0x2ca457141218002 0x37408a81210cd6 0x354406ec00101a6 0x14c40e68d4e822b) (w 0x17142a281bd024a 0x25cc3cc83250cf2 0x41447d86390efa 0x400c8037022a)) (q (w 0x376000895101ba 0x397208ac0ab1745 0x25b4310814d018a 0x392c1e68e05161e) (w 0x3d2c0b2815f0bde 0x14ac08288bd1be2 0x37402f80370243 0x406980190072))))) (q (q (q (q (w 0x272a000c00112a2 0x35f202fca7b1352 0x17a069c9db01d6 0x2e4400486010d96) (w 0x17e00c80370002 0xc84731800f0e85 0xdc00c898b00be 0x2c068405f8002)) (q (w 0x3441c380d281a3 0x2e4400c80090c02 0x24c2069c0370002 0x4ac2aa8dbf102e) (w 0x34c1f084ad1396 0x24300805f01a2 0xdc0008b910032 0x2bcc58e8dbe80bf))) (q (q (w 0x17c6ca85571396 0x3445c880090c02 0x266400c80370002 0x64000803701a2) (w 0xcd4752893080bf 0x17c068852b020a 0x34e00c80370002 0x34206ec54311d9)) (q (w 0x400c803708f2 0x33c2082c0d300be 0x12cc3a1412581d6 0x4ae752881b0b22) (w 0x41409bc1251af9 0x64000803701a2 0x5264e78910820b 0x1c1c0a489cf150d)))) (q (q (q (w 0x18e43be897301ba 0x3c44e5836b0072 0x17142ef80d1020a 0x402f80d31722) (w 0x393206ec019006e 0x3c44e580dd06f2 0x6401b80d1020a 0x4dc1c640dd8002)) (q (w 0x17c19a80d31396 0x34406e8169064a 0x17e0008019006e 0x272c073815301ed) (w 0x323c6be80d18712 0x34e000801900be 0x34c6de829d1bbd 0x32941c485f91396))) (q (q (w 0x34e02f8001006e 0x37600c840d0955 0x3de17e826d0515 0x11a408182af1a9a) (w 0xe423280dd1396 0x17c000899501a6 0x120c75740dd8032 0x37602f800101ba)) (q (w 0x40e01c84a303cd 0xdf4082c3e718c1 0x400c80dd0206 0x376069805f00fe) (w 0x3744d183271721 0x400c807f006e 0x268c68f40dd80be 0x40e00c80dd00be)))))) (q (q (q (q (q (w 0x87c0eb8fed1f49 0x11a46de80ed0946 0x10342028a631396 0x37408181cf0956) (w 0x644ca803701a6 0x254401c805f0002 0x1b2c7a5405f80be 0xdf447140d38712)) (q (w 0x34c48f81952042 0x35c492803911e6 0x279c79a40d39252 0x376190812d01d6) (w 0x3d2c45e80d11cb9 0x408408288e281a3 0x272c06e80d1123e 0xe4479892901a6))) (q (q (w 0x6405880d7124a 0x17c48b8001006e 0x3462ab85188163 0x9cc68f8f4b01c2) (w 0x2c468f80d71346 0x17c00080370032 0x2c602f89250db6 0x34e7a58b131721)) (q (w 0x21d406bc12b1c75 0x2ce4471812506f2 0x17142a187591382 0x24a401c88f301a6) (w 0x48448f8f4b0bbe 0x35c5c840d386d6 0x3ac0b483d510ea 0x3d2c06989cb202e)))) (q (q (q (w 0x245c00080370032 0x2c44a880b100be 0x17e164887a8003 0x195c32d85351c95) (w 0x25844cc89a88163 0x6433d8675011e 0x12aa069c0390002 0x30a402385690236)) (q (w 0x2ccc01b800b001a 0x17bc2e2867b140e 0x4047801912c2 0x2c201bc0d30072) (w 0x17bc33d86751666 0x4047801912c2 0x18fa000c0370072 0x17b474e40198ad6))) (q (q (w 0xe62fd8670806f 0x3c005800d0f05 0x2c618e8674808f 0xaa069c5f71f25) (w 0x206bca7b0122 0x8cc03340018286 0x9b41458d190196 0x386681808e81bb)) (q (w 0x23d2081c6890cad 0x3f52082c71f087e 0x2f0421d81bb06ca 0x3192049c5090126) (w 0x274c45f873b0ede 0x35dc21f82b11206 0x1094049890f096a 0x23d457388e51256))))) (q (q (q (q (w 0x1452049c04b1122 0x1c1c39d839b1bd2 0x301208dc71f13a6 0x486284890317ce) (w 0x1eb4286834d00b9 0x274c5178741087e 0x1763bb87750efe 0x4960d881d103f9)) (q (w 0x17625a84c700b9 0x401f412b8c72 0x140c0008506807f 0x50e319834a826f) (w 0x4da0a4c44311e9 0x3ecc221414d82d6 0x27d44e9853f02a7 0x1924495418986aa))) (q (q (w 0x656320867b0327 0x68e295856b133d 0x706587836108a5 0x242a0e4ccc90192) (w 0x250448241cf8c92 0x75e19d837683a7 0x1ec20b9c4b902e5 0x9a0eec701145e)) (q (w 0x1d2c1c98ae70d12 0x23c541890e804f 0x78647a871d0a82 0x1d8c35582ad0081) (w 0x1c7442c87db087e 0x6ac4488c9f117e 0x26c401e819f0352 0x10940f0839b1242)))) (q (q (q (w 0xf63a588f50e0a 0x24ac01e80271231 0x26c2013c39315ce 0x224201ec8f50e96) (w 0x9c01e81a916fe 0xf62d78154804f 0x305a013c0271389 0x11320aac5710d0e)) (q (w 0x28746c141e1983a 0x11dc0f0807f02d6 0x11dc64b89aa83c3 0x7be628844c83cf) (w 0x540dc829b03ed 0x1841b18c8904ce 0x3bc02480cd00c6 0x5542828081089a))) (q (q (w 0x3c44ee86890cf6 0x7bc2b581e703c2 0x7be23b857518fa 0x317c03180cd16e9) (w 0x78407781ef1b06 0x3362ba856b03ce 0x20437b882f0659 0xcfc50e803b07e6)) (q (w 0x20434b41ef98be 0x20bc4dd85050dee 0x9ac1f9835f022e 0x7d62ee806683e7) (w 0x2dd406581f3161e 0x7bc234826b0d12 0x15ac0f380ef01e2 0x11dc4ee867b0aea)))))))) (q (q (q (q (q (q (q (w 0x15d40f381e1019a 0x234a066cd450ad6 0x3ba44a941e197ea 0x2fa40f041ef97da) (w 0x7e613c8a0083e7 0x7ee32386491211 0x80e0328c5f1a89 0x1d2c29c834d1a89)) (q (w 0x2cbc2d286110ed6 0x7ba102c425124e 0x2f74282840f0cc6 0x11220f7c0610c42) (w 0x18431081ef022e 0x2394102892083df 0x7bc511892b1232 0x11a407380eb098a))) (q (q (w 0x1a2423b820308da 0xfbc29b41ef8cf6 0x2cbc2d28d5e8407 0x23944908927084a) (w 0x80c0fd892b1232 0xfcc1af811712a6 0xd3406380bd00ce 0x11dc0f78d4516ea)) (q (w 0x11220f7c6890cf6 0x7bc101c0ed03ce 0x15d42b580cd1bda 0x3364ee815508ee) (w 0x232a0aacfe51125 0x190a0f7c8cf1426 0x22ca066c477019a 0x384a102c8b50996)))) (q (q (q (w 0x192c4554207888e 0x342a108c8bf0413 0x84e17882eb02ca 0x201a10ec64b118d) (w 0x27940ef8fb70026 0x9ac4d386970806 0x8ee0b2832c843f 0x113212bcceb14f5)) (q (w 0x77421042618912 0x22fc00088b284d3 0x216213ec4d1098e 0x1f4a14ac8410002) (w 0x30542ae42978376 0xd5460485148537 0x36d44cf42af884a 0xae62b5826b1b4e))) (q (q (w 0x3194606815f12f9 0x27dc542415f84d6 0x27ca15dc355084a 0x3d62162c46702d6) (w 0x1ae450942238446 0x36b454a42c786e2 0x1841078c6a859f 0xb7e1e184a685a7)) (q (w 0xb86350823512c9 0x1e5a172c64d008d 0x3400589bb04e6 0x131c56c42e9801e) (w 0x34ac42142fb896a 0x2c00086810c36 0xc9e174800f001a 0x30aa19cce430e29))))) (q (q (q (q (w 0xc9c5fc433b8562 0x344a9432796fe 0x3eba19ec00f0016 0x26d4620833d090a) (w 0xf721a0ca7b0122 0x3c0058327006a 0xadc6154359801a 0xcf42428c9d06b2)) (q (w 0x32721acc34119a6 0xd046698485056e 0x16bc08d4341867a 0x299c1b4c43f0b62) (w 0x12d41a0835506df 0x34c43c6808f1086 0x5c240901f084a 0x34005800f064e))) (q (q (w 0xd0619e847d0862 0x11c1368d2d0671 0x1cac61582bb0a9a 0x10c41ac83410ad6) (w 0x121423e901f193a 0x34c43c6833d0902 0xc9c00b803b0122 0xaee006800b001e)) (q (w 0x1c3400080570671 0xaec3cc843d1aee 0x3c1938017084a 0x3c9a19cc00d0016) (w 0xce43c686470e6e 0xce6006800f0016 0x469682e51085 0x34005803b0122)))) (q (q (q (w 0xce46d9403b801e 0x17147f4403b8076 0x2c9433d89610cae 0x442187b10e52) (w 0xaec28481370f32 0x5c01d8709084a 0x34005800f064e 0xb941638db285cb)) (q (w 0xc9c00b803b0e12 0x1e64006800b001e 0xac3c5403b8576 0x11c1df87148057) (w 0x1924323864b0e1a 0x4dc007800d0016 0xb9615d8db30a12 0xb92015cad50055))) (q (q (w 0x1a9c015433995a6 0x1e642638a7b0122 0x12d424c8c9d0576 0xec80f848d0f1a) (w 0x210c006800f0016 0xae19c82e50002 0x8e01580230861 0x25cc29c860b1451)) (q (w 0x2f6c392872913ea 0x1c241b88355153a 0x3c19380170032 0x334c06d800d0016) (w 0xaec3cc8a7b0a52 0x31042948cd30676 0x12243c6868314f6 0x3274006800f0016)))))) (q (q (q (q (q (w 0x8c249901f092e 0x327415f802b0862 0xac2188023092e 0x38f2011c2e9002f) (w 0xab464e8bff092e 0x2c007803514f6 0x9fc0158431001a 0x10c4344802319a6)) (q (w 0x338c08140238056 0x8c6208647008e 0xac21880171b66 0x5e006800b001e) (w 0x8e00b82b51e95 0x5c7a582c101ad 0x2c00780230f16 0x1944431400b801a))) (q (q (w 0x35ac5ca400d90d6 0xbc418d8132801f 0x8e13682fd172a 0x20cc2cb847b0435) (w 0x2ec0118225031e 0x3141448d3f013a 0x8e13682fd0516 0x20ba015c4251aed)) (q (w 0xbf400740358c42 0xcbc581400f84da 0xee13681330c4a 0xec03e80350435) (w 0x63c112867b0046 0x27405d800f0512 0xbf414580c51a7e 0x3e17e865b04da)))) (q (q (q (w 0x20bc17e806501b9 0x11341f985fe8047 0x2ac446e403b8892 0x1514437891d1222) (w 0x39e43c9873915c2 0x2392023cebf05ce 0x249c490890303d6 0x6f402389191256)) (q (w 0x1fdc4dd88570ffe 0x123419789350826 0x13144d385070c76 0xfcc2558d450892) (w 0x37466685bb07da 0xbc418481650516 0x3c13682fd172a 0x168c343867b0d12))) (q (q (w 0x7fa023cb1f105e 0x20cc2dd821b0496 0xa2406e8049031e 0x9b417e863b091a) (w 0x2c7c3438083001e 0x2461f984488107 0x35e03380cb0515 0xbf402380830122)) (q (w 0x8e011882f04da 0x199c32485cd1215 0x20e32488b2808f 0x165455b858d05e1) (w 0x20bc011828b019e 0x1a1c007826d05fa 0x30c1454023963e 0x37615988b2819f))))) (q (q (q (q (w 0xbc479f8229105d 0xaba0f5c26d05fa 0xd40f5421b82ee 0x3c07b8595017e) (w 0x8c06780230022 0x19d2007c2fd04da 0x8e7358673082e 0x2a01ac2bd1109)) (q (w 0x194446c40bf864a 0x2c2788a44819f 0x140427f800a83d7 0x2b740b08a4e844b) (w 0x92e0228c1101da 0xc8c19281450015 0xab60648d9a828b 0xabe7708dfb0961))) (q (q (w 0x23da15dcb350cf1 0x192c32889030002 0xb9e2958c9a85cb 0xba61e984f50955) (w 0xc9e2f485e70015 0xb9e0ec856705cd 0x1dc03d80790015 0x24240ab890a80ef)) (q (w 0x2c4338cd480f3 0x5b45b4407b8a56 0x22cc25a88b48673 0x158419c82848677) (w 0x3e3c129433d9b7e 0x194446142538ab2 0x2042f882d88683 0xbbc4f942d98a56)))) (q (q (q (w 0x2c0f18e5a86b3 0x11b4162846883c7 0xdde10b893e858b 0xde619a898b00ed) (w 0x24aa060c0c100ed 0x248a1c5c9191636 0x2a1c6c90b0c9a 0x282433a8d6d0a02)) (q (w 0xc8418f800a871f 0x14921c7ca09071e 0xcba1cec9f513a6 0xe7e17882eb02ca) (w 0x10fa0c9c1931215 0xda46b0411b8236 0xda62e6842506aa 0xbb21d0c2bf10d5))) (q (q (w 0x194446043a59a0e 0x60c67043a7801e 0x163c2fa840b156e 0x40c24b8cf50cea) (w 0x13cc3e380168757 0xeae2b883ab09e2 0x18ec1d5800f0485 0xe9e1d388d88487)) (q (w 0x1d1c51789b71e3d 0x13141eb83550a72 0x340c183f119c2 0x196c2d18ab7161e) (w 0x3c1d38e6d12ca 0x122404784970c76 0x18ec1218b2908aa 0x157a006c56b0ae2))))))) (q (q (q (q (q (q (w 0xcb4691825513f2 0x76426f8169036a 0x15d41358da71b52 0x1e6c0c1c6af0f7a) (w 0x400c121c7bd001e 0x3a821d3c43d0f7a 0x243c48c84b5087a 0x1fc1c880f28757)) (q (w 0x38f45cf8013149e 0x3ce24c80450aea 0x15d45378c390755 0xe9e21e83a7011e) (w 0x10f41d5c08f17ed 0x10f400788d30486 0x90c27088f48487 0xeb624683aa8487))) (q (q (w 0x90c5378be7074d 0x400a1d3c7190aea 0x90c1d3808f0f7a 0x360447a4243887a) (w 0x243a121c5750486 0x27d45178f750f5a 0xd341ca87030e02 0x190c224892106e2)) (q (w 0x24ac48c84250922 0xe9e481824311ca 0x4841d9c4b5121d 0xe9c47a8121811e) (w 0x246412188e51242 0x2b9c3ea43a79256 0x10f443b8b1b0e76 0x168c04943bf8726)))) (q (q (q (w 0x2c945428b55124e 0x22445738105130a 0x10941df8a330ad6 0x22a421e86090726) (w 0x4162b48ae88127 0x4032049c09311ca 0x87e0078f11043e 0x15ac32182430939)) (q (w 0xefe284879b043e 0x11841248d110015 0xe52124c4f509f2 0x239421e8ae70ef6) (w 0xe1c6c8828d033e 0x12b4748859506d6 0x239402484250492 0x15ac32182430572))) (q (q (w 0x10f445483bf0c12 0x343a124c4b5121e 0x9c472428d8632 0xf0613682f0877f) (w 0xf0e2e78f870c21 0xf162f085e30015 0x27c415381630c89 0x193c46942a784e6)) (q (w 0x541738927054e 0x15742ad83271096 0xa9e2b381d90a5a 0x24b46cf80e507c9) (w 0x369c6d486af12c6 0xa9c61381d90ace 0xe8c16d862a85cf 0x2c1318099048a))))) (q (q (q (q (w 0x7642b3855f19d6 0x9940dc81fc848b 0x39412284070092 0x367c297855f01de) (w 0x362c0b489631b56 0xb9c0ec856716ee 0x1da122c2a7184e 0x13cc005426384f6)) (q (w 0xa9e2b58a3284cb 0x99216dc417026d 0x314145426589e2 0x9bc1388076818b) (w 0x134400088a885cf 0x2a193c89b17e2 0xe8e5238a3516e2 0xb1214dc29b0ab1))) (q (q (w 0x15a41c0894b082e 0x2de446642c58902 0x5b433843d79af2 0x330c48743d98ce6) (w 0x99400443dd83f6 0x41eb43e19ba6 0x2a6054807687cb 0x33a41f08037017d)) (q (w 0xf961f28e6c87cf 0x23a1f4c2ab1139 0x1a7c2b186870afa 0x21604283d687fb) (w 0x212201c651120d 0x1a1c67783fd0d0e 0x29e71780a6810b 0xf821fec6511155)))) (q (q (q (w 0x2ae21f0cce9017e 0x4dc011884f0826 0x335c2f78b3d02da 0x36fc14d40238a56) (w 0xe3a138c26b04e2 0x287c58d429b8cf6 0xece1d988f4871f 0x101648985a51229)) (q (w 0x101e2fa85f70015 0x21da205c2bf1139 0xaa444e44119846 0x10c6326800f0843) (w 0xbcc18080a50265 0x1804651824f106e 0x2c433984171f0a 0xf5a052c273063a))) (q (q (w 0x3c30340b18862 0x29432688b907ae 0xf5c1ee867b010a 0x242405888b2849f) (w 0xf5c1ee867b014a 0x23da058c24f010a 0xaa4459424f88fa 0x16940d78b0c85e7)) (q (w 0x227461288d904be 0x21aa0d7c885001e 0x19ec0d784318592 0xc8400541af910a) (w 0x19d45038039086b 0x3c179889c8073 0x10de1eb83dd063a 0xc7421b864d06cd)))))) (q (q (q (q (q (w 0xd9e1eb83dd001e 0x3c45180191add 0xf7433d80b10c9a 0x2f14179443787ae) (w 0x10dc484889d035e 0xd9c6b6826505c6 0x19ec058838d0072 0xf5c1ee8085001e)) (q (w 0x35a456d8b588073 0x274002865b0922 0x141c58986448163 0x9ec4c58cc5134e) (w 0xaba0d7c001025e 0x42288253068a 0xd62129c0770a5a 0xcfc74389bd189e))) (q (q (w 0x1dc296863504a6 0x21423b863b035e 0x27470d80b10d12 0x47401c80011cda) (w 0x4736809d001e 0x191c60f411d8072 0x6be58a8d6f162a 0x246c16389eb11bd)) (q (w 0xe9c323892311fa 0x311c0d780cd1a06 0x214224844d1be6 0x2c434482e3013a) (w 0xe40008e6d001e 0x13443aa8332835f 0x246c46f8c0b1d7e 0x94e491892711fa)))) (q (q (q (w 0x13142558c7d0895 0x47412986471c42 0x6bc23b8491091a 0x274058868905c6) (w 0x47368085001e 0xa1c18340398072 0x12aa08ec14b0462 0x14bc03b41af97a2)) (q (w 0x300c47242538a5a 0x9c213dc9191122 0x8ac0dc426f84de 0x1240dccc9f14be) (w 0x9c62b5871918a6 0x1ea2143c2c51409 0x340a157c48501d6 0x9f445842c58922))) (q (q (w 0x3fac0aa427d916a 0x6e62b581b882ab 0x2a171c1750a25 0xabc01c82e9035a) (w 0x119c57942af811e 0x9dc19e42e99b7e 0x5b43ce896904ea 0x121449d83891822)) (q (w 0xba63f582e8867b 0x5b419e86330f39 0x304449d838905d2 0x2c40e742e9890a) (w 0x11b2058c92b1dde 0x94e129854b01ce 0x1b3401c82cf0a09 0x11b40b581e30102))))) (q (q (q (q (w 0x32647588dbf08d2 0x1a247778e1b04a6 0xba415386430c82 0x35620b5c4851256) (w 0x39c6cf4253890a 0x414d8b2a81cf 0x103c4ce416b82d6 0xf6418f81e3026e)) (q (w 0x335c80c8b3d0046 0x335c18e852b0bde 0x40b58b2b0072 0x2c40b5c67b0032) (w 0x3bbc02b81928163 0x2df202bc16b1256 0x124401c844d018e 0x3d7c063817e8327))) (q (q (w 0x5fe15081130222 0x5fc0728d9f169d 0x22ec13987bd0096 0x2f1c45240e58552) (w 0x2c634480b082ff 0x24ac32580e5119d 0x5fc162849102d6 0x35a202bc0b100ae)) (q (w 0x23c224819306c2 0x24ac02b81cf0932 0x24ac77789770cf6 0x45a058c9770cf6) (w 0x192448581930caa 0x190c5ff867b1256 0x32474240e58922 0x3960728c8082d7)))) (q (q (q (w 0x576025825302b9 0x12c2b7815f1c79 0x654485415f81da 0x5fe02b80e5011e) (w 0x125c47f82fb1229 0x23c485817f090a 0x2c447080e511e2 0x339a02bc057123a)) (q (w 0x65c6a940b18156 0x98a072c6330546 0x1bdc03b417f84f2 0xf4c16c41958fd6) (w 0x315c62a8076839f 0x19cc2fb826483c7 0x7aa131c6830cea 0x1a0c1318321063e))) (q (q (w 0x28d419281ea8537 0x29ac06d886483d7 0x36e74c8cf908b6 0x34a02bc05710e5) (w 0x34e040807d026e 0x11ba167c4b51fed 0xa1216cc37d0906 0x4407a42fb864a)) (q (w 0x46008813281eb 0x1da009c0130265 0x9dc03b4097812e 0x28e05180768267) (w 0x1da097c12f00ed 0x2f403b40bb8176 0x3be0778076817b 0x1da094c12900ed))))))))) (q (q (q (q (q (q (q (q (w 0x30c03b41238246 0x30e13a813280ef 0x17bc56f41339b92 0xc861358c0c84ef) (w 0x312146c2730519 0x9d443440c584d6 0xd9e0618ee2867b 0x1ea14bc001052d)) (q (w 0x115406d4015802a 0x36e270818280f7 0x57a052c0010149 0x2141d3415f85d2) (w 0x7162a381c48307 0x30421c6c477026d 0x99433a43a788fe 0xf5e33f81eb146a))) (q (q (w 0x2312125c4830495 0x10de26284d11826 0xe221ccbe911a5 0x754526443b9f56) (w 0x234a225c073074e 0xf340d7444f8c92 0x1020d7cf7d1faa 0x6bc44a81a91046)) (q (w 0x14e42d181bb06ca 0x1df4383839b1362 0xd5421e86090c72 0x142435886ab01be) (w 0x1ecc3998425118e 0x1aa222cc8c11062 0xafc2e2804119ca 0x6b431a81990b36)))) (q (q (q (w 0x20c43fa8e830352 0x446983550f66 0x23c29588c1084a 0x197c29e8895087a) (w 0x2bb446080df06aa 0x23020d4c8c106aa 0x8fc468445d94e6 0x6bc28486890e66)) (q (w 0x16bc2d881bb06ca 0x20c4594845d0b46 0xd5421e86090f66 0x117646380df1182) (w 0x14e42d785b108b1 0x11664608355047e 0x6a63b186ab0351 0x16bc2d881031192))) (q (q (w 0x11863d988310b46 0x1ecc41884bf0351 0x2304230853f0356 0x13a45a041a9912a) (w 0x6ae3448edb0656 0x6b40d581a91191 0x23c2308b6710fa 0x117444a845911a2)) (q (w 0x37c4608355087a 0x1da454040df918e 0xd542d8825d0faa 0x27d45768e0e8353) (w 0x18dc1a686390eee 0x18840a58eaa8357 0x14240d584511c1e 0x6ae3308e6d0c6e))))) (q (q (q (q (w 0x4054195c2cd10c5 0x3df444a44598c42 0x113428b8ec888bb 0xb0422e446197b2) (w 0x118477083cd08bb 0x232422c86570376 0x19847368be90356 0x117446841ab8c96)) (q (w 0x1a3222cc64b0206 0x1bc41fd445d87c6 0x97439886170c26 0x97639984c30b62) (w 0x97409c86211d29 0x233c4698be90c92 0x1424594901b0cfe 0x3e4446087b31062))) (q (q (w 0x1df4592834d06aa 0x2594469425d8c72 0x168c11087330c92 0x97411f853d0a72) (w 0x142431c877713ea 0xf8a12ec7b31062 0x225212ec25d1322 0x22ac59483e38552)) (q (w 0xca619483fb87ae 0x98443e8019011d 0x98c4698be9057a 0x2ca40a588950652) (w 0x98631086890cb6 0x22ac13082b511a1 0x2c3c062832a84c3 0x16ec31082c1112a)))) (q (q (q (w 0x2ca47d2426184c2 0x9844688689103e 0x1162194c65704c3 0x2302195c27f0e42) (w 0xd341aa83f5085a 0xf34461825d147a 0x197c19588951efa 0x2344194868b0356)) (q (w 0x9765f482610206 0x974469867f07f5 0xd54532425d87ca 0x19d20d3c8c1034e) (w 0x31cc1328a071c52 0xca65e3808e84c3 0x8b4100804518f9 0x188408e8307022e))) (q (q (w 0x64c224844d1e3a 0x45e2488ef90072 0x2fa4116c08f0652 0xac461432b91a6) (w 0x2bd45ff88c1118a 0x233c195867b1872 0x974464822d118e 0xcae24886428057)) (q (w 0xae042802b0f29 0x23121fdc4b513a9 0x26bc46483fb0056 0x23c46388c31196) (w 0xae04288cf1182 0x1cec0818b1b1191 0x299c21f85a313a6 0x40e43188c306aa)))))) (q (q (q (q (q (w 0x12d422cc25d1191 0x214467802b0206 0x23c46388c31182 0x25ac6c284628057) (w 0x10e401580850cf6 0x8b45a3402b811e 0x1002081c8ab1f8a 0x113443e835d017a)) (q (w 0x230424684e10892 0x295c34488c9058e 0x40c015803918aa 0x26cc0f7422d9196) (w 0x14f41b3874706d6 0x3c741a68e8307aa 0x33423b8d450876 0xe4081822d118a))) (q (q (w 0xac467844f118e 0x19ec081c08511a6 0x7be015848d0c82 0x1244462826910c5) (w 0x15ec33d863d182e 0x232c46781ef1182 0x40c00088c70056 0x7be22c808510fa)) (q (w 0x216c4668b2919b1 0x218c23b88c5098e 0x44638bff0c82 0x138446080251192) (w 0x7bc33d8b81119e 0x96465802b0206 0x79a015cb050f61 0x7ac131410381de)))) (q (q (q (w 0x57e242815e83cf 0xa1a0f5c1330345 0x87c66c41ef8ad2 0x10f44318ff503d6) (w 0xe429581ef0a12 0x1ef40f5c001004a 0x1aec01e41ef804a 0x6842ea8171043f)) (q (w 0x1c8c22b83330a26 0x8b6517842509a2 0x108c30b85d5043d 0xdb210fc42502a2) (w 0xabc431426389ae 0x10742e981770b6e 0x8b44628263043e 0x27d43a587410ed2))) (q (q (w 0x109406f87470e9e 0x233c46981ef1182 0x130446380850002 0x10f422c84b5097e) (w 0x37e3d988310fea 0x23140bb872309d9 0x9416280cd10c6 0x7be46484d5084a)) (q (w 0x22ac17487231189 0x1d9c43189d117ae 0xe4c01285b70592 0x7bc43e85d309aa) (w 0xb147e241ef9192 0x8b601280df1186 0x5bc58082bd1129 0x12c11684370a26))))) (q (q (q (q (w 0x94162849110fa 0xe4c46480df1186 0x360c1a68c308097 0x131426888c51a8a) (w 0x12c43181770a26 0x1dac3b887050e82 0x37c46188c9084a 0x191c0d688cc8097)) (q (w 0x15ac15988ab1892 0x9443180491f76 0xcda116c3930c12 0x197c18b817105ea) (w 0x1fd43a286a5043e 0x97c0f787b31062 0x109443e8b550b46 0x230c11682c50096))) (q (q (w 0x8b6464802501be 0x1ecc41887f5043d 0x7bc025822d04c6 0x232406f88c3084a) (w 0x23043e280248097 0x12e06f88c30096 0xf541778c4f026d 0x2fea0f7c1e3066a)) (q (w 0x6443e421f891a 0x144c39f8b2516aa 0x218c212802502ee 0x87c4608ad30922) (w 0x168c6c488c5098e 0x231c33d86570cb6 0x37c46180250002 0xf8c455421f9192)))) (q (q (q (w 0x18d40dd80c305ce 0x231c01c852b0c42 0x8b601281390972 0x97e01282c5168d) (w 0x30c44a88ab1fa6 0x18d41ed81bb1efa 0x12dc46380390a56 0x87c469822d0096)) (q (w 0x37c46180251192 0x19540c98b4684c7 0x37c4618a5704c6 0x8b402584b7118e) (w 0x9a6464821f11a6 0xf5478e8c4f0719 0x31546ec81cf066a 0x98c2de82691156))) (q (q (w 0x12dc46380390a56 0x87c469822d0096 0x232406f88c3004a 0x12c04288ce8097) (w 0x206c03b404b84ba 0x3d60b480f481bf 0x1da0e7c29f136a 0x9ac62986350a5a)) (q (w 0x9ac0ef81ce843f 0x340c0db8b75039f 0x3a14135828b0462 0x36a46918a5e83bf) (w 0x11dc0e787cd0ad6 0xa2c742823103be 0x2f1c02486af04d6 0x9410f80250f8a))))))) (q (q (q (q (q (q (w 0x77c15b88aa83bf 0x97c43e421f90c6 0x87e0ef88ab043e 0x87c16287bd02b9) (w 0x22520aec02503be 0x57401282c51fa6 0x78e29581e283bf 0x77c431815d19b1)) (q (w 0x234c38d89de82bb 0x125c46484250cf6 0x1ef446286431182 0x12c0128a330c7e) (w 0x214467815d1186 0x15ac5bd41df968e 0x23120efc02503be 0x306c4ef886305d2))) (q (q (w 0x1c7c4e987070e76 0x941aa8425087e 0x22ac0ae88c30096 0x87e04288cf03be) (w 0x2332011c3d10045 0x9433d8023034e 0x233c0ae88c30096 0x1a0c13041a7810a)) (q (w 0x77c4558025034e 0x23242688aee834f 0x230c02588c504ba 0x230404288cf02ba) (w 0x21f2116c1a711a6 0x69c46988c9043e 0xae413841a79182 0x8b417481a7043f)))) (q (q (q (w 0x97401281df1156 0x1c744cf8694834f 0x1cf41358105039e 0x5dc56a850f112a) (w 0x574461804b01f2 0x69c2b481df1156 0x120433d8be7004a 0x218c2b486430c7e)) (q (w 0x129401281a70f7a 0x14ac792404b9192 0x15a431f804b0cf6 0x2762025c025034e) (w 0x7ac46341058d12 0x230c08288c90096 0x940d387bd02ba 0xfe2b6803e804b))) (q (q (w 0x173c305862f07f1 0x3c040b180128097 0x4140b18010820b 0x3ac0738358820b) (w 0x92073c46d08d2 0x13d400540eb9842 0x18cc14c415d89f2 0x13ac277800a82c7)) (q (w 0xa742968560834f 0x19c20e7cab901de 0x77e3428b8b04ca 0xcfc05d8f5d0221) (w 0x10cc24a8bbd077a 0x19d20f5c045024a 0x14ac5a7422d886a 0x986325802484bf))))) (q (q (q (q (w 0xe2131cbab12bd 0xacc43542698536 0x9424b80010ca2 0x182c29c427184d2) (w 0xd541b88a29072a 0x25cc13888af115a 0x1c9439489f50e0e 0x33a138c4890926)) (q (w 0x1ec2628753157e 0x125c2498b2b04e2 0x9a401280010d06 0x23a42e28a90819f) (w 0x1944338884111b2 0x131406789f5142e 0x1a0c284827100f6 0x122413480251656))) (q (q (w 0x100c00084970926 0x21413480250002 0x1ec0f3803880f7 0x9423e82e50d06) (w 0x406401c407b84d2 0x1ee341864100f6 0x37141ec8e9d0015 0x19c418f8264819f)) (q (w 0x17447f941e78ce6 0x9c619e844a84d3 0x143a116c2650459 0x3ee263800701f6) (w 0x2632143c56d14bd 0x103c0054299825a 0xa6431284ad0962 0xe1c3b981428533)))) (q (q (q (w 0x18d4173826f07aa 0xe2c47241438a56 0x36c420785a084df 0x39410b8eb305b2) (w 0x9cc0768c0d1aa6 0x294c4d382188537 0xd8c763810300ca 0x78c62a800118fa)) (q (w 0x274c0a9853c8207 0x3c130415393ea 0x14b403b801c83c7 0x36a210cc6330a5e) (w 0x4cc5bb42af828a 0xc640054145828a 0x23a15cc2eb0636 0x1f7c01c42d9800a))) (q (q (w 0x2fdc3ef825c85cb 0x92177c03900f6 0xf2c1a5431f97ee 0x17cc740433386d6) (w 0x239410a8ba10b8a 0xae4109434b869a 0x89e113859c8427 0x22443448b291c39)) (q (w 0x289c49543598072 0x28ec04943639232 0x9ec2d7804b1242 0x274c592873b1a2e) (w 0x21643ed881d0e3e 0x6a421e8ae71122 0x24ac1ac891911ca 0x50c751404b810a)))))) (q (q (q (q (q (w 0x10fa049c09d011e 0x12e21e8ae70096 0xe402580930765 0x12e21e83591232) (w 0x94c45482ab1121 0x22fc1dc804b11ea 0x24c17482028127 0xee4242804b11ea)) (q (w 0x14ac5a780ea8097 0xcac2bd8039178e 0x25b44544093810a 0x345c15e85a30b8a) (w 0x243c38f8b2504f6 0x23d45738d77087e 0x240c295892b084a 0xd6448c88e50096))) (q (q (w 0x24c04280391122 0x50e0d78ea281d7 0x1da401381891151 0x62647a8b550ed6) (w 0x168c0dd83650285 0x3ac1d9809d0312 0x24ac21280391122 0x24644728093010a)) (q (w 0x48449040eb86b2 0x2464042892b01d6 0x23d402588e506b2 0x17f2025cf190126) (w 0x112406380938c42 0x12c14840eb889a 0x14ac0e6404b9122 0x3c1d580248243)))) (q (q (q (w 0x50c0e482908287 0x941d688910096 0x3c620a1c04b001e 0x1e6a0a1c14304d6) (w 0x12e0a1804b0f7a 0x50c02581210071 0x3b5c14c404b9c3e 0xa820a1c12f0962)) (q (w 0x22a20c4cf1b1e16 0x1a3c49682c1163e 0x1a3c59483e4835f 0xb3a0d7cf37035e) (w 0x273430b41c9899a 0x132428642038c72 0x34746064253883e 0x201213dc26b00e6))) (q (q (w 0x1c1c64a42918002 0xf540bf42cf8efa 0xecc042838a86b3 0x22fc10f808f06cb) (w 0x239448c804b0552 0xd9448c436790ee 0x24ac124826e86cb 0x21dc1b2808f0d5e)) (q (w 0x239447a89190096 0xf5462780148493 0x14ac536863505ce 0x23c04e856b0072) (w 0x21402b40158096 0x5448783b3158e 0x92407c84851206 0x15e45488e51232))))) (q (q (q (q (w 0x12741b380270e79 0x7bc4d6402791ca 0x1094295874d121e 0x60c49580390ad6) (w 0x23d448c804b010a 0xefc39e890311ca 0x10fa013c027090a 0x246400a83b315ce)) (q (w 0x1cf438e88a911ea 0x12c121802700ae 0x114432a8102802b 0x9ac405807716a6) (w 0x3c248881b0f36 0x21401c8b29091a 0x2c141b14027802a 0x15e4878be70f62))) (q (q (w 0x294423b8085004e 0x248424688e5087a 0x54248887702ee 0x15c48c40279232) (w 0x21dc013900080af 0x1e6a013c0150922 0x1abc01c81ad1892 0x5424684910092)) (q (w 0x5602580270ad6 0x2394573842506dd 0x23d407083b30486 0x5448c804b03d2) (w 0x12a013c0851256 0x1e42070c027019a 0x5dc39485d10b9e 0x15c3d8875702e2)))) (q (q (q (w 0x207442c890f17ce 0xdc44958919084a 0x24c09740579206 0x3c745298127133a) (w 0x112463e84ab0962 0x7a412188e500ae 0x21401c80150096 0x340c0708921004e)) (q (w 0xa5a00ac04b002a 0x240c1a585a3107e 0x3c746278f09002e 0x122401c8c7d1db6) (w 0x5417780151f72 0xe43ef81e0802f 0x5e00b808f002a 0x54013c6890c7d))) (q (q (w 0x90c02580170ad6 0x27bc03340158096 0x12e3258014802f 0x20a415881cd1059) (w 0x215202bc52b057a 0xe442a40938596 0x112202bc0570596 0x192442c40e186ba)) (q (w 0xb6432488408207 0x1ec42c868900ae 0x192c41841838926 0xaf441441ad801e) (w 0x12d428a41e1835a 0x19020f7c089011a 0x7bc41c8243891a 0x214464587710e82)))))))) (q (q (q (q (q (q (w 0xa540c18845010a 0x7be0f088590cf6 0x78442c867b0485 0x12d454685108487) (w 0x258426282431072 0x22404681ef0b8a 0x211404288510116 0x216433d82950306)) (q (w 0x1314609418383c2 0x1cfc1558513105a 0x7be044808d0e0e 0xe641b58afb0301) (w 0x20d4043808d03de 0x77430c41818306 0x15c4298181107a 0x13c036804d00a2))) (q (q (w 0x60c41a806900d6 0x60416188208303 0xb2441041819052 0xa520c0c181178e) (w 0x21620c0c18103c2 0x604422807b03c2 0x7760078be88303 0xb2441e8af51041)) (q (w 0x1ec33d884507f6 0x23c42081e110b2 0x60c41a81811072 0x15c429808510a2) (w 0x13c036804d00a2 0x15e049806900d6 0x144a049cc6d1071 0x60e26881818ef2)))) (q (q (q (w 0x33fa0f0c0e10185 0x10b41ad83b506d6 0x44403380d51eba 0x6c424a80451772) (w 0xd541674111836a 0x7be41c88350c72 0x20f40f781111d09 0x44602b882504e2)) (q (w 0x10b410185a31ef9 0x2340f583bd10a2 0x209424a80450116 0xf5c42641eb80ae) (w 0x322c2e685a510b2 0x15b442888530406 0xd3459281eb0ae6 0x13c31c8a490efa))) (q (q (w 0x1a4028804d011a 0x20e4045806d00d6 0x209415681110156 0x22e15681ef00ae) (w 0x28341b5856d1889 0x21240ec852b0ac2 0x2342e485cd109a 0x171402b8825010e)) (q (w 0x22c1608828810f 0x22c16688208117 0x21c645408b828e 0x1cfc3828b25010f) (w 0x51e28981118e7a 0x20b45928707010d 0x24a043c77d056a 0x21c14a84b5098e))))) (q (q (q (q (w 0x1d042898b97098a 0x2114044808d0efe 0x20b416688210116 0x51a043c639056a) (w 0x8ec256409389a2 0x144c42084c506f2 0x18e43bf87410c92 0x29044b98a69109a)) (q (w 0x22c4228089011a 0x7540de83210cc2 0x1cc0ec8853067a 0xb3441082c11052) (w 0x15c41282b5105a 0x13c036804d00a2 0x20f20a3c06900d6 0x22404681470306))) (q (q (w 0x6020a3c08b108a 0x2114044808d098e 0x22e0a382950116 0xc8c17d8ddb1329) (w 0x22c41e832100e6 0xb0441482cd1042 0x51c42c808710a2 0xa52043c2b5105a)) (q (w 0xea045c4c709a2 0x131c3f341478452 0x48c0334181908a 0x60e32888308247) (w 0x77c5c585eb0459 0x1bd442c41df8d0a 0x209404388550ad6 0x24c41e41eb80ae)))) (q (q (q (w 0xaa4410882d090a 0x7ac044808d057e 0x9c681884510a2 0x21402b88250ad6) (w 0x20a2044c08710aa 0x21c42a8089035a 0x12d408d408983d6 0x13c0288057011a)) (q (w 0x2f24422409386aa 0x20e404788410126 0x20945cc89dd106a 0x21c42a808900ae) (w 0x21c34488548237 0x1c64412411b8236 0x6b6043885500ae 0x21040d680931069))) (q (q (w 0x21c42a8839011e 0x33408d88450112 0x21c42a8057104a 0x210403d81028127) (w 0x21c42a8089011e 0x12d465f874c8207 0x20f40468103108a 0x23c42080931072)) (q (w 0x46e04388550112 0x20d43938b0701e5 0x22c3a683fb0e7a 0x2d44108103108a) (w 0x2094046827f0236 0x214c049883d00ae 0x13c036804d00a2 0x214428806900d6)))))) (q (q (q (w 0x22404788411072 0x60a046c08710aa 0x21040468829001e 0x21c42a8089011e) (w 0x20d40158180811b 0x1ec33d884515ae 0x15c412864910b2 0x224429808710aa)) (q (w 0x13c036804d00a2 0x24c41e806900d6 0x444416404d811a 0x21442882b30fce) (w 0x1a24422808b052a 0x21040468039174a 0x20f40438855009a 0x3e3405e404f8126))) (q (q (w 0x35a432a844d01d6 0xca40c98491022e 0xe45d2804f1042 0x2094046804d1082) (w 0x224043885500ae 0x6c63a8042809b 0x9cc0d1401b809a 0x242c042890c8087)) (q (w 0x1fc15c839e809f 0xf2c033405180fa 0x85c1078129023e 0x1a6193889e80af) (w 0x2e22035c2bd0fd1 0x1b640c80310066 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,38457178083415398552338548598671439295824240099332),(2,1153058408503115989),(3,1540284404982276118),(4,140203907596478),(5,13825851550),(6,616564567795124153300938989655),(7,16711639221),(8,981874339568910491),(9,981891931754954907),(10,17047691390),(11,972894630990676124),(12,140754200354985),(13,2804229382568962916361),(14,8523418178686975017108),(17,9445881512852390150330),(18,16711630906),(19,16712007905),(20,1540300897656692758),(21,13023865240132984168521),(26,119858042454069),(27,1153061708514123951),(28,2040042),(29,1067471873238204571),(30,14315182367881767813124),(31,1117020815391006889),(32,145138219417609),(33,9187537021625932636329),(35,115461271192207011437330494),(36,13423018121),(37,17047691323),(38,17),(39,119854821408858),(40,9371792768990681841823),(42,15089778950057228369924),(43,8670884048183659585691),(44,69521056871586679282237592),(45,810737553594581141),(46,933476914734918036279056326741),(47,100066832859161),(51,13691617436),(52,1008923976355536948),(53,11274723335),(54,16643842055),(55,14942214005766452543494),(56,968374537145335961),(57,968374537346662553),(58,140200283398310),(59,959373385405841557),(60,8855491117548277809188),(61,17114800353),(65,119858982281270),(66,2040049),(71,136904634491092),(72,130306625151181),(74,126457461932231),(75,13020446739),(76,8892375579258613211272),(77,1540282755445907475),(78,136903896236219),(79,1117002666804420677),(80,72846340826355751168843929),(81,106664641708181),(82,77380661375806427918459063),(83,9408767324130752479406),(84,7158138430403755819156),(87,4828646273487268707177574572442548048733716484),(88,689133215486844949),(92,17181794491),(93,873797844385079445),(94,959373384130699413),(95,1148531167496429742),(96,959373384130732181),(97,13020618931),(98,846777347407585433),(102,136903627808937),(103,1153061708313141431),(104,77077839584549566758142111),(105,9408897946663968497839),(107,7859231813090493743276),(109,628948804112545278160658669737),(110,119858981978137),(111,1058463023441027221),(112,118761551634627),(113,10256632915856673923090),(114,1035952721147265174),(115,8560329700476840362137),(117,8670942609274077405337),(119,968380584794800279),(122,963875334557728919),(123,12550840468),(125,871613154393567495822409670677),(128,61151384105179070044934180040396210182),(130,119857237680279),(132,842272644241465417),(134,116560447348820),(135,17114734827),(138,7416352313939464470549),(140,94569275646117),(142,103916332425365),(144,129208119910581),(145,7527145383217088184475),(146,8560113508450185797768),(149,574464931768911459605554061397),(151,986394983572717723),(152,4706088545755149215797724698714265),(153,1040442027123564713),(155,1008928926440472734),(157,1540287703919812687),(158,12987016787982039982109),(160,131953610137712),(161,8670956109627062108322),(162,9408884439712504668329),(163,1067471873238196379),(164,12544930000984536023060),(166,1008928926440472727),(168,2292105426830165765949484571869188),(169,1878101662074839108),(170,12215287960),(171,66528037658660),(172,544992186069606473),(173,6652870534546689889019975344390177),(174,122610245099694),(175,616561847343072620913102225561),(177,8781690619464139595955),(181,959367338091905177),(185,12986944728738532925465),(189,6752301057431852834952),(190,1148545463832142019),(191,13020651699),(196,8523323608042938187929),(197,1878024136908111907),(202,968380585264734377),(204,103915862737067),(205,71939794188730202393526444),(206,71032730672951778725888163),(208,275402446795499805918752226239762535644730729150070788),(211,123710025162926),(212,4169401060405453332525),(213,1080981021040566393),(215,1144050660901912702),(219,94569275629730),(220,75264155491030419136331912),(221,129758144454851),(223,104465887019031),(224,7969952817076759863444),(225,1053937981793280162),(226,3991987215282222468387090580906244691193888772),(228,1585320401255964703),(229,10846928735012546469922),(230,15168102581),(231,71939609631215274062962839),(233,15034171488),(235,12027664488512367419461),(237,1657386792662163501),(238,136903828873343),(239,140203907621051),(240,972894630990766259),(241,16711590015),(242,1035923583082487970),(243,1153061708313141435),(248,22952984583),(249,17047437498),(250,7527118358321191788700),(252,846779545894019226),(253,15705260159),(258,8265123229804727623734),(259,537330359618640486694688931999),(260,102266796236854),(262,132506923401403),(264,139650460467254),(265,76775608017041075641663658),(268,1040456322788008104),(269,4169401060405453332505),(270,119859250716762),(271,9187518998431061581976),(273,8855247897333098397832),(274,140202699579566),(275,8781713157803979808941),(283,126455917781094),(286,932356736383549611),(287,66526158290973),(288,128657222787158),(290,9372031483960523825278),(293,8265109729454964678809),(295,9187491978484845854806),(297,12987016787981905911887),(299,72846303932862655343345815),(302,15101018170),(303,129208119943351),(304,16711630975),(305,77380661416314626785337417),(306,140202833862830),(307,131953275027628),(308,118478899786350502980222982),(312,8302003207706644914329),(315,1148547663124029642),(317,69521167552051121539530905),(318,1008923976489754678),(320,140204444295337),(322,113262516822174),(323,8523301086196040802440),(326,1058448729051619482),(328,17113497607),(332,986391685037965466),(333,581901339631761848416962150553),(339,1121523315238051993),(342,123709353795737),(343,77077581330124838243049641),(348,7600905337914900496554),(349,631421359829732681397136998572),(354,1121523315103834265),(355,4685981958111478079561),(361,1071985919098577069),(363,15503630499),(365,1076483471210889374),(366,954852741670437013),(367,57495804275338518034201900028971728922),(368,17114603693),(369,1585320401457250333),(370,16711950523),(371,13020602547),(372,1121523315238166681),(375,16711950554),(377,119858981978165),(380,102816485318825),(385,100617462063273),(389,16644489396),(392,17114800364),(399,139654688620730),(400,968378385771700377),(403,963869282814124084),(405,136904768659609),(409,8670987640872371773511),(410,129207516225731),(412,118210789105823),(413,8265123229802445840438),(414,968374536541331609),(416,116560715538516),(423,66526628192276),(425,8781713157805590405283),(428,1058466322579939507),(436,314470925933356882029825302568),(443,1058449279075770522),(455,12581188418360295628825),(456,1035945575865442498),(462,1032474637155720488923407974406),(464,119856968712245),(465,1153061708111732919),(466,579412764798986396391261356186),(467,1013431976378949785),(468,1541591888941272553707278082113540),(471,12215189625),(472,12544632746370189197397),(480,846779546430947482),(481,13578415989046484197455),(482,132507192090782),(491,140203504967863),(494,17047568602),(495,918833841732690068),(496,1148550411231617198),(498,1917114),(499,1153061708514468023),(500,981883680853516329),(503,15772115107),(510,102266795941942),(511,8523413686633763471555),(514,1080992568462647392),(515,140203773485214),(516,8560293671679284551816),(517,119858847760409),(520,139650460221464),(522,17181483195),(528,119858847760439),(531,12396644407632502292552),(536,119856968712233),(546,1531274456545697812),(558,195721190613069),(570,118211795820740),(573,1058449278673240217),(605,1531273906789916740),(622,1720444884026581023),(624,136903493492905),(675,24025817095),(708,9150409311109021220904),(714,116558635663509),(732,8892402629444485013660),(736,16175177884),(748,1612358492499927119),(749,1720444883556876335),(766,8707822577826521374876),(767,112161730027669),(784,15906726044),(785,1058448728917426329),(786,846779546229661850),(790,71939757254703061325463722),(809,1801509127295025210),(814,1062959475772563528),(842,102765373190331266228781141),(843,1144036913717919918),(844,14794631044877875544068),(845,16175161569),(846,66526628192329),(848,17114603708),(850,3547457),(851,3579091739247999639577),(852,4683329373911403442166338866921573934539259908),(854,3252489),(856,14499483139698522718212),(857,14610163604140780027908),(858,11073953900),(861,14351918195407746891782),(863,14610172612439680614406),(866,3514711),(867,3547417),(868,3186967),(875,628946084140073060143002009721),(878,8120729636),(879,195720318197837),(883,508967238280585257),(885,3416373),(890,17114800360),(891,104465886945443),(894,3252551),(898,3449161),(899,3481929),(908,136903627710633),(910,3449173),(913,1860056470931497033),(915,3449175),(921,237712598388855283939478208516),(928,3514721),(932,207264250781718),(933,3449189),(939,495452590168531014),(945,118780540864369113610452996),(979,72846340844380046826700936),(982,1540284404982276166),(984,12618036870511374032969),(986,1724175665335251888982071854546948),(989,1736709),(990,136904701452441),(996,8892393622247847977167),(1000,815249400364548244),(1004,9408879933363896836265),(1006,140203907670206),(1007,136904970084539),(1019,12617949347),(1029,15772180658),(1037,15772065955),(1039,16711950489),(1047,15839223989),(1053,123709488275604),(1055,1062978718233223331),(1181,972895730301067417),(1182,13208868674100882366502),(1184,15033172059),(1185,14462598659850004201478),(1197,3375225),(1200,140204444598494),(1201,70126220951329077374369958),(1202,17114693857),(1205,140754200109225),(1208,3468402264857574424644),(1209,3481959),(1210,1531274456545533971),(1211,140754200109209),(1215,15772475570),(1216,594281343602018690347736285320),(1217,186923151433801),(1218,3481957),(1220,25300926532),(1226,140203907596495),(1232,17181548747),(1240,195718774595620),(1242,100617462005910),(1243,1540282755446136857),(1247,1612476689999913039),(1248,3514697),(1249,70125667485961969869537416),(1251,3252519),(1252,3088713),(1256,3383679),(1257,3416405),(1258,34155954870292205582065737),(1259,22885007428),(1262,140754200223957),(1264,118761551667395),(1266,104465887043734),(1267,104466155479194),(1268,136904768757976),(1269,136903694819497),(1270,3449209),(1271,118761551667401),(1274,3416421),(1278,34155954870293305093693513),(1279,29319845709414273399390228),(1281,3137657),(1285,1148521271623344282),(1287,1612358493171146790),(1289,1612358493171146822),(1290,139650460450868),(1293,107603253436816251594113076),(1295,2892117),(1299,12987016787982039982112),(1300,1612349146651091017),(1302,12581188418360430002249),(1303,3383639),(1304,1148554810352296158),(1305,136904768675993),(1306,1153061708111470767),(1311,12986944727639021772832),(1313,3448953),(1316,66526158290964),(1317,824256599686406294),(1328,38365834231082217119950820412320787017032888532996),(1329,14228742341),(1333,1540287703718486089),(1337,195720318197833),(1339,6912925703),(1340,8781708649256550129839),(1342,1080992565644075062),(1343,14315015698961427202052),(1344,13577312604388260913200),(1348,196823789453415),(1352,18777576760563004021777789822957649924),(1353,13577312605488510935113),(1357,12215189557),(1361,103366375415972),(1362,1053968769662468258),(1363,102816485245076),(1364,59379332751380),(1366,140204444393625),(1367,4058770141606545367113),(1370,486439342995439636),(1371,131957302050973),(1372,1071983718196240547),(1373,102266662019124),(1374,8121057316),(1376,66526158331940),(1378,8560329681232299581576),(1379,106389641527147773230243913),(1380,109963243364424),(1384,128654941085748),(1387,1153058408100339881),(1392,3449191),(1394,12987016787982040137801),(1395,1144030867007455301),(1402,140754200223897),(1406,102266661724212),(1412,1540314091997552710),(1413,128654940790836),(1415,13691756725),(1418,139653681676340),(1419,1148544913472209071),(1420,963877533245440151),(1421,12987016787981905764377),(1423,17181401269),(1425,99136086636484344456749124),(1426,3481969),(1428,17181794485),(1434,71939794188730202729169068),(1435,119858982232154),(1436,12101573072443377524806),(1442,109409528037479),(1445,102816485359764),(1447,15168135351),(1451,195720653414436),(1455,4058770141606545268804),(1456,8043757814362546061384),(1467,1040435979809603753),(1470,15772123292),(1474,414377899861647401),(1476,66527366266918),(1478,544992185599729702),(1481,129205167104153),(1484,1153058408234557609),(1485,66526762426390),(1489,7416352313939464470676),(1491,1544788004810915872),(1492,1053958868621434964),(1494,71637488735172821102379162),(1495,1058450378587521197),(1496,128657088569428),(1497,1004406083547447455),(1500,8301940156211544694937),(1501,70126220946838673564442820),(1502,72846340934452039373889689),(1507,136903493329049),(1513,140750710350011),(1514,71939757146614470708412578),(1516,1013427027838517396),(1520,628946084214071732561583390922),(1521,9408807860376494784662),(1523,1144037465285902431),(1524,14631256191),(1527,12080971897),(1529,186923486978125),(1534,1477290636524396551),(1535,140754200207513),(1536,124807321936022),(1542,968378385771675801),(1543,12986944728738533318729),(1544,999917878961954969),(1559,1477227411921223688),(1562,8855473082259450224692),(1564,136902687924377),(1568,927840490963058740),(1571,98966449619093),(1574,1585320401457225760),(1577,15503646883),(1578,15772082339),(1580,1531274456545533981),(1582,1053954476615459010),(1587,8265114209413078630536),(1588,495210171447647959731914588167),(1592,118211795427476),(1596,959374484850303128),(1598,13624737989),(1599,118761551651016),(1602,22951944199),(1603,140204444541097),(1608,14315105791298295660616),(1618,1148544913002586302),(1627,8744603470484557111450),(1630,120410080764061),(1632,436900846606131229),(1636,959370086871089305),(1637,195720653479981),(1657,186922681638989),(1659,14093884491595019575358),(1665,136904701575337),(1679,1148548761762881719),(1681,131954214576300),(1683,594281041075375343067129479304),(1684,1013428126947401881),(1687,463918595274227734),(1690,131954080358574),(1692,117111478722713),(1695,959370087273767065),(1703,117659824758870),(1705,8486326530506013032598),(1706,16175079611),(1709,17114734779),(1712,4169459615997507575881),(1716,13691756731),(1718,1153061707843092655),(1720,17181843637),(1721,846776247694729379),(1722,1148544913472151727),(1723,3579078225700204445769),(1725,128653061988458),(1727,1067465274155245732),(1733,1040432131183288470),(1734,132503701987481),(1739,1148518522240229542),(1740,1148544910854865071),(1741,123709353566356),(1744,855784546662473897),(1745,8855482086162989105288),(1748,1040435979809628329),(1755,8781690634858913095846),(1757,9408879931715770310831),(1760,1148518521434792089),(1761,9408807858725817925782),(1765,1157548814259364036),(1767,855784546259771542),(1768,1148531167764930743),(1773,1148540514955804839),(1774,17114734773),(1778,981888635099136155),(1781,846776247359185044),(1782,118211795656857),(1795,15839363259),(1801,7158196988744320671892),(1802,131953475919984),(1804,98966248038424),(1834,139649252049017),(1835,131957099847792),(1836,139650191573113),(1840,16644489368),(1850,16644489269),(1858,100617461989524),(1862,139654621249656),(1865,628946084140262229470769823865),(1882,1144046262788341919),(1887,1080992568865448047),(1889,34155954870289455863332886),(1897,122608030015637),(1900,103371644043204984734203962),(1909,8781713157804248031390),(1910,126456320483430),(1911,131953878622320),(1912,139650057355385),(1913,8265105217605241397306),(1916,118761551274137),(1919,9372063005311704694879),(1935,103371644043204984465768502),(1954,74961665921339462379929781),(1966,873798943896707223),(1968,116560715833428),(1970,11275534457),(1972,128654941036650),(1973,128654941085817),(1977,128654135779449),(1982,15839363253),(1985,8892393605753562800324),(1988,9150512907099087233144),(1989,116560313131092),(1998,128655075254378),(2047,77077876482523720678924424),(2052,1080994218401947820),(2061,16175079605),(2064,4169446102449846394953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108728 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c00a807b1011 0x192c3fa408789b2 0x19ec40e800f0113 0x2ce43fc408b8fda) (w 0x1fa406687fd0e32 0x1a244e08809057a 0x21440a8a0f0eb2 0xcc33d881d0116)) (q (w 0xc653b88010062 0x1b2045c6391031 0x13ac1d340318062 0x18e44e48bfc811b) (w 0xde01b82248127 0x16657a89dd00b1 0x1b457a82b70fc9 0x2d60188a771002))) (q (q (w 0x67c3fe89b10ff1 0x190402c89dd0902 0x15043f480b50fe2 0x27d40188a771002) (w 0x1b43f685470ea6 0x277461787fc80b3 0x1645cc87f9016b 0x1b4018802d0066)) (q (w 0x1d644e08a771002 0xcc05a40598a8e 0x20040368031005a 0x20045cc87f914ee) (w 0x2704036803114ee 0x16403585470eb2 0x166681806a8063 0x1fa4159821f0fe1)))) (q (q (q (w 0xc440687e50592 0x1fc415887e880d7 0x203403582e9054e 0xb243f4406b8062) (w 0x1c045178c8480db 0xb40198355072e 0x2d603588010ffa 0x2052079c2911039)) (q (w 0x21c6344103810a 0x403d88051012 0x1ac400802f0066 0x1b2043c1030726) (w 0xc440684891a06 0x2ff4404406d816a 0x117c394870700da 0x40c1c9802f0066))) (q (q (w 0x2022088c06b1002 0x200408884d100da 0x1b6043881d00d6 0x1a2400286491009) (w 0x1b43f280b50922 0x31a2002c087103a 0xcc002880909a2 0x20740818393005e)) (q (w 0x160358801010e 0xafc3f2849900b1 0x143fc8031101a 0x51400780da80b3) (w 0x1ef43f282c90fd2 0x1fe42b480590fda 0x166018880d000a 0x117c00384d101e5))))) (q (q (q (q (w 0x1f92035c02f0066 0x1643f882b30f7a 0x143fc8031101a 0xe0424180e6800b) (w 0x24c40a40598ada 0xc440685670ada 0x2062036c0051032 0x30ba043c0050596)) (q (w 0x22a049c02d0066 0x24c3fc408b800a 0x1c1c51781f100b2 0xc4406877d0eea) (w 0x22c04387e90ffa 0x21e16687e480b3 0x166002881900b2 0x157429586471021))) (q (q (w 0xc4406856d03b2 0x20340998d8a8117 0xb3440c40938062 0x14bc4b140b5800a) (w 0x2d43f281891eba 0x22c1bf837b0126 0x20340ec856d0266 0x3fc229408b8062)) (q (w 0x2024262848b0a46 0x1ac22f834d0836 0x1c1c51783970732 0x200431c877d0eea) (w 0xb4017803301da 0x21c02c80051032 0x1440c808b0ff2 0x362c1398088805b)))) (q (q (q (w 0xb6018880d005a 0x206401682cb0fd1 0x1b40be402d800a 0x6c4404800b1eba) (w 0x26d46e082ad1b32 0x1fb40ec826b02d6 0x1f9416582c10fd2 0x1640028819016a)) (q (w 0xb440e8031101a 0xb415a87f0805b 0x7ea002c0051032 0x3d414f402d9652) (w 0x98400a402f8546 0xce0268a7e8063 0x1aca02cc04d0d61 0x13402a406b809a))) (q (q (w 0x1b6026869880ab 0x1be002804d00dd 0x21e02680050d75 0x226002804d0d7d) (w 0x22e002804d1285 0x2ba049c04d0ec5 0x1cca057c005009a 0x13454840b5809a)) (q (w 0x14026815081cf 0x14026800281e7 0x140268a608007 0x13400286a881eb) (w 0x40e02681c481ff 0x682080c0050201 0xea2088c04d000a 0x1343da4117809a)))))) (q (q (q (q (q (w 0x1341ce411b800a 0x13401e411f800a 0x140268268807b 0xce0438032800b) (w 0x45a026c7c301cd 0xd544d885390442 0x45e324801481cf 0x3bfc26380011219)) (q (w 0x11d2094c9171202 0x5c4079414586c2 0x1dac39e8a271502 0x5f60438c9082a3) (w 0x3e0a05fc323017d 0xffa0c0c5bf06c2 0x17c43041838a5a 0x6e4270804880bf))) (q (q (w 0x64e77c86208313 0x33220d0c0770899 0x6c474241a384d6 0x6e675a832c835b) (w 0x10620e2c2271669 0x7ae05f866b0cda 0x7be06180ef1aa5 0x2fa017c275005d)) (q (w 0x2b1a0dcc1b90bea 0x271c0e5402b8056 0x1f409b40898112 0x2ca421041f18102) (w 0xc7a0fdc90d0072 0x80e01c807b0172 0x98c26281b90ce1 0x21ac4bb88d913fa)))) (q (q (q (w 0x2ca444e8085057e 0xe8c47b8a35120a 0x2fa400a8023120e 0xe410181fb1166) (w 0x29aa10fc04f121a 0x6e433a4227974e 0x89a0dcca350ce2 0x2b5c46c822d884a)) (q (w 0x5dc0dc84c5006a 0x87c4748bff10d6 0xe8c01188f7120e 0x22740428be9002a) (w 0x13c48280391652 0x243410181fb1166 0x8e48680390172 0x2c8a01aca310371))) (q (q (w 0x67c5ab41b98e0e 0x22cc06c8e850206 0xd4405580ad0166 0x26dc22d8bf3137e) (w 0x1d2c3e1843f0882 0x2b657087270e3a 0x67c0558e8501b9 0x1c6446c89b1088a)) (q (w 0x1d2c38e80ad11ee 0x18dc02782bf113a 0x1c6457288d8815b 0x2b439e8637009e) (w 0x19ec02540ad920e 0x23dc4ea88d912d6 0x9431b804f015a 0x241c15f889d001e))))) (q (q (q (q (w 0x2f9c14088d8815b 0x18dc027845513aa 0x36605689070a12 0x39c2a281c71165) (w 0x16bc3a58ae1006a 0x358439e80b31212 0x5dc58d89ff2042 0x10941aa89070f86)) (q (w 0x7a433d89610b8a 0x13140078637009e 0x23dc38c88d9015a 0x12c15f889d01b2) (w 0xafc44e800f004a 0x236406d80dc806b 0xd400c867b0436 0x22740078637009e))) (q (q (w 0x341274035857e 0x1a24013896b0c82 0xafc44e8035120a 0x3440f886a801b) (w 0x241c4ea88f6804f 0x9c482801915ea 0x30e446c8637009e 0x28b201ac00d10d6)) (q (w 0x241c153843f17ce 0xd433d801506d2 0x13c61c88d906aa 0x3443581e90c6e) (w 0xe2006c027120a 0x19ec01840279652 0x2b60138035801e 0x18dc46c8b6113d5)))) (q (q (q (w 0x242402180248167 0xb1c323864b120e 0x23a415988b30166 0xb1c48340d9801a) (w 0x36443582c50166 0x19ec48288f7002a 0x23a44858689019a 0x102a06cc085001a)) (q (w 0x3645ff886b015a 0x2412006c00d11d2 0xb1c05940ad85de 0x19ec00a40ad815a) (w 0x23dc042890b015a 0x314c0c440ad819a 0x9fc056890701ba 0xd444e40ad81f2))) (q (q (w 0x9c2054035815a 0x2ab44354027806a 0x33447b4035804e 0x2cc01a8015058e) (w 0x15c448582c5120e 0xd6013886b0656 0x2ffc01a86891209 0x8a013c02710d6)) (q (w 0x173402640238c6e 0xafc073403591ee 0x283c0c38041009b 0x2b8435689b10736) (w 0x3fc035874b0e0a 0x542e68d610b62 0x130425f80230cf6 0xd541778905084a))))))) (q (q (q (q (q (q (w 0x7a43e1857511b2 0x241c01388e9001a 0x132020c637009e 0x2b844d88a0f030e) (w 0x16c443580ff0e96 0x173447b8d611466 0x8c33d8015058e 0x241c0f487c3084a)) (q (w 0x3425f84c10082 0x18dc027802711d2 0x8e0ee889c801b 0x236461c886b057e) (w 0x3446c8281002a 0xd446c400d920a 0x27a4249847d002a 0x104006850900f6))) (q (q (w 0x13c01388e9120e 0x10c5f4400d8c6e 0xbcc0114027801a 0x191c4848027006b) (w 0x360068c87002a 0xafc29581cd1139 0x5443586471212 0xc07a40278f7a)) (q (w 0x1f0c01185cd1982 0x18dc027800d110a 0x23dc00a8027120e 0x872001c50917ce) (w 0x241c484852b169e 0x236402782c70c8e 0x5431b88f70006 0xb0c0af886a8007)))) (q (q (q (w 0x142400688850726 0xa6c4844023887a 0x34174821d0c8e 0x8c46c83a1002a) (w 0x540f18003113a 0x2fa400783e88007 0x3400188b3110a 0x97c01a4003802a)) (q (w 0x381a011cbe90072 0xcac2bd844906c2 0x168c21880850922 0x8c48385cd0dce) (w 0x2fa4027800f113a 0x221431b800311d2 0x2fa2001c015001a 0x241400a80390fbe))) (q (q (w 0x8e18880038006 0x16ec58782bd1139 0x196c00688850046 0xe01c80030cf6) (w 0x53409b81610225 0x8ac0ff400d8812 0x3d74151402383fa 0xd600081d2804f)) (q (w 0x52c11a809100cd 0x32f41ac82988083 0x792021cb7d024e 0x5b4142404d831a) (w 0x109c02a8716809f 0x2461ab84ba80d7 0xc6172807b0061 0x89203dc9831159))))) (q (q (q (q (w 0x3a408940ad9b76 0x2ec00e40b382f2 0x84200ec52f0a5a 0x366000809d813a) (w 0x22c406c8d771165 0x20e047808281b3 0x19ec04e40db917e 0x143450f807a813b)) (q (w 0x109404e833b040a 0xc445a87bd115a 0x19ec45f80851176 0x19ec45f8083115e) (w 0x22d421280d88107 0x22bc04288bb0062 0x190424c8485115a 0x2765ff80838106))) (q (q (w 0x22c206cc32b0105 0x19ec06688bf058e 0x22b445b8031116a 0x15c42708d031176) (w 0x36404184911536 0x2f1c041409d813a 0x20c04e88928107 0x22b41c7807a8107)) (q (w 0x22d404188610aea 0x1ee04288bb0062 0xcec03d86f501b5 0x1ee457808f0062) (w 0x22b2047c08302a9 0x22dc0bb84e1045a 0x142413e80851176 0x218403d80cd1162)))) (q (q (q (w 0xc445a407b8106 0x9fc047403180f6 0x10c32a81ba80f7 0x3c33d82108087) (w 0xc403d88930032 0x3c041805e801f 0x3c52188bc801f 0x197c0cc859a801f)) (q (w 0x4f4088897f0b46 0x1f642ac85671176 0x3c7c1b585ef0a56 0x1dac45887af0f5a) (w 0x22cc007873d181e 0x992007c8ad0002 0x5fc0a140199ada 0x10e05c80430063))) (q (q (w 0x11341b080c100cd 0x9e40ce405f8892 0x20e16f865280f7 0x21600186391219) (w 0x260048995017d 0x23e00182c11219 0x19f40478d711139 0x19d42fd8264813b)) (q (w 0x19fc1eb81e7014a 0xb34156886a814b 0x682060c003121a 0x8f409140cd93c2) (w 0x83c02b800b078e 0x105c0054057842a 0x243206cc25502da 0x7ca06dc003056a)))))) (q (q (q (q (q (w 0x227206ec6611aaa 0x368459b40e7811e 0xb2c442808f113a 0x3d61328003121a) (w 0xa240cf847b00f1 0xb3444e886b05fa 0x1e6001890d0582 0x242a07fc2730c12)) (q (w 0x1a5c19780ff1aaa 0x87207fc16d04ca 0x406c44e41118632 0x3fc1918b368227) (w 0x22ca091c003121a 0x243c08880db81b6 0x227207fc0ff0246 0xb0445988851b52))) (q (q (w 0xc48682b50596 0x7cc13980788223 0x243415a88b30cc2 0x10422641238006) (w 0x1063508965090e 0x243c07ac0ff01e9 0x1a141f340ff8246 0x243c06e80fe8247)) (q (w 0x2adc18340dd81ea 0x3fe165888481eb 0x17a09bc2c11139 0x304474405f81c2) (w 0x306001890d026e 0x386485808f0225 0x9ac03c896503e5 0x23c44e82b51166)))) (q (q (q (w 0xc48680e10c12 0x19541f8852080f3 0x23645518d7f092a 0x37429d8a73033e) (w 0x22cc03c85a313ea 0x1ddc166886b056a 0x304047889d0c72 0x158203cc003121a)) (q (w 0x3062968dd1070a 0x17e406082d7004d 0x4446ba80a710d6 0x23c44e826b059a) (w 0x3fa053c003121a 0xc48680a703b2 0xc165890c814f 0x30455c802681bb))) (q (q (w 0x2fc337826b0826 0xb34088889d10d6 0x37444281d9011e 0x23e0538003121a) (w 0xc2406a8a890549 0x25cc2e680470e92 0x11e3ba89d10efa 0x31450581050541)) (q (w 0x7d2053c26d063a 0x3061358b0f018a 0x21206ec53306a5 0x1df2070c5a31312) (w 0x242c04289070372 0xfac6ee88d904ee 0x3df40f983e506c2 0x11441a680e1105e))))) (q (q (q (q (w 0x21aa042c079120a 0x21406480e1859a 0x382042c003121a 0x243404288f71bda) (w 0xd3c47440858006 0x416001890d010a 0x18542d880930009 0x142c26980f30c2e)) (q (w 0xf92049c4c1097e 0x74418e80bb0a62 0x116c06a89b50542 0x92c47b89bf0126) (w 0x4143e1835511b2 0x2c940558a4904d6 0x1dd4517877d12e6 0x23a404e890b0c72))) (q (q (w 0x24140478907010a 0x446001890d00f2 0x18d2089c09308b5 0x44a088c26b0222) (w 0x35407688f7137e 0x28bc08881cd01ca 0x1df43ba8b2512e6 0x1f0c04e890b0c72)) (q (w 0x1e4482808511d2 0x2ac0828003121a 0x2434070808f120e 0x16ec1f2409d8006) (w 0x2cda070c2fd161e 0x276001890d013a 0x1a3c082c5b5105d 0x243c0f983dd005a)))) (q (q (q (w 0xb60018079013a 0x27601680f703e5 0x142a185310665 0x5d45d180591eba) (w 0x145207bc16f02e2 0xcdc30785130126 0x92c47b813b01ee 0x6b43e182cd10d6)) (q (w 0xd5c58782f5157a 0x1b741a68ac111b2 0x28bc3be8973164a 0x1a943bf87410eea) (w 0x19f44858b570f02 0xa2c17e83e51652 0x27d4742819f04d6 0x23a401686390eee))) (q (q (w 0x36c0478907010a 0x243403c8905013a 0x2bc00240798006 0x3540de85450316) (w 0xb5418682a1053e 0x242c5ab80790612 0x2ca44fa89730cfa 0x1ddc3be878106a2)) (q (w 0x1b741ab88c707ca 0x67c14582fd0c72 0x9ac0478e85120e 0x21447487c301b6) (w 0x2740168003121a 0x39c001890d01fe 0x1600a892c8007 0xfd200ac02511a1)))))))) (q (q (q (q (q (q (q (w 0x1924001402d869a 0x21608b800280f3 0x3ba047c53103dd 0x24e139880b07de) (w 0x10a03dc53300f5 0x2e2021c08507de 0xe601c80430cf6 0x92021c18f0385)) (q (w 0x400180390ca2 0x43288002810b 0x94042804a813b 0x27400240258072) (w 0x76319801c8073 0x1662025c0010005 0xeda042c59b00ae 0x94730409d885a))) (q (q (w 0x36e2b98130815f 0xa8414581651bc9 0x202c07780df0152 0x39e40d800104d6) (w 0x15da07bc0250af1 0x9448f40ff804a 0x44e01288748223 0x23ca08bc025114d)) (q (w 0x942514131804a 0x4ee0128900826f 0x238a09ec0250941 0x944944143804a) (w 0x55601288bc829b 0x1a3a0afc0251249 0x943eb4161804a 0x5e6012891682db)))) (q (q (q (w 0x16220c3c025111d 0x947464189804a 0x6360128e748317 0x3e220c7c0251e89) (w 0x9404f4199804a 0x67601281ae813f 0x4a201fc025007d 0x941854129804a)) (q (w 0x6be3258014804b 0x16820dcc64702bd 0x95431980c3068a 0x7546e78071049a) (w 0x3b41d38d29034e 0x8c6918b76834f 0x8e0ec8133050e 0x1f24005831b0541))) (q (q (w 0xc20ddc2730b6a 0x3540dd85330a62 0x1dd40018a2f08b6 0x28455d86390c92) (w 0x1a40128bef0ae6 0x2b44241889b092a 0x409580028063 0x226c44c80311152)) (q (w 0x1254241848f113e 0xc65f780450ae6 0xf84125800d0011 0x4ae2b980a1008a) (w 0xc1b583351385 0x6ee21e864908ae 0x3d720e1c42f1c0d 0x17841ae8c6701ba))))) (q (q (q (q (w 0x70c06d83bd00fe 0x228c2da81bb1132 0x18e43ba8a2f0c8e 0xc9c44d800d142a) (w 0x1142b9889f0496 0x2fbc018812b1de2 0x104c290400d804a 0x10cc5de868b1882)) (q (w 0x114018800d0166 0x945f785730142 0x9418d8a14801b 0x3a46e082a50582) (w 0x9416082cd10be 0xc1398afc8063 0x2c451f407f8002 0x123c44c84b50882))) (q (q (w 0x1fc150832518ce 0x28bc3a0800701aa 0x1ddc3ba877f13a6 0x217c022889f0c72) (w 0xc0128bef059a 0x30d42a240a18002 0x2843be8ef112e6 0xb3442f800d0c72)) (q (w 0x940ec8237037a 0x2e3444b40a197de 0x6f40ec82370142 0x3742050cbef004a) (w 0x30c0b18a150bf2 0x3541528d8b04e6 0x28bc22b845b06d6 0x22844ad8bef004a)))) (q (q (q (w 0x2c622a806902b2 0xe1c6db80d908e1 0x362c15286330186 0x2d1423840db83b2) (w 0x36c11b85c501b2 0x2fbc166885f01da 0x29e45ea40d9804a 0x2fc77886471146)) (q (w 0xcf406d8383012a 0x2fbc166885f01da 0x9406182730c66 0x28541918dc2812b) (w 0x30c06c80950672 0x3b403882a504e6 0x25601282cd10be 0x376c0ae80791de1))) (q (q (w 0x940ea80ed08e2 0xdac5c4407997de 0x3b406d823700f2 0x940de82cd10be) (w 0x94125809517de 0x1e6166885f17de 0x1e444d80a10161 0x35403f82a2812b)) (q (w 0x18e43ba8a2f08b6 0x9444d80a100d2 0x26412b407f80f2 0x4cc2b68d8b0046) (w 0x22544c082a48133 0x11c32580d5007e 0x3445286391736 0x1fc7788099046e)))))) (q (q (q (q (q (w 0xc404a8897008a 0x1e444d80690142 0x2fbc01282cd10be 0xc62578002801b) (w 0x1c201fc4ab0005 0x8a023cc0d009e 0x32011c0450ada 0x1934001404f8582)) (q (w 0x2fbc0c340698002 0x1e66bd815e80e3 0x57a03fcef10009 0x8dc08840959f3a) (w 0x28633f80ce8133 0x15a058c1410299 0x9cc15c4057842e 0x3662b682ae819f))) (q (q (w 0x46a052c1df0149 0x30c01340218042 0x600080a6804f 0x1200bc487002d) (w 0xf3400140a79d26 0x46e1ea800281b7 0xa095c4f50005 0x138c001413387a6)) (q (w 0x56627280028283 0xa0aec4e90005 0xf24001416389f2 0x4b609680028377) (w 0xa093c1270005 0x4bc00141c3879e 0x71e2568002825f 0x4d2001c4b10005)))) (q (q (q (w 0x12940094135894a 0x4625280108027 0x212052c31d0149 0x1941ef408581ba) (w 0x88c6b480ce83a7 0x1141da842d0856 0x94419041d9892a 0xac40c341dd80e6)) (q (w 0x12a0efc3af02aa 0xdc00441e39616 0xf5c00640098cfa 0x360f18117004a) (w 0xb8c0a885cb1525 0x6433a4037884a 0x546090800c8033 0x19e458b80d10015))) (q (q (w 0x72068c0ad194a 0x14b41358f5d1b16 0x2ea4478401d8a5e 0x274c135869483c7) (w 0x7960f186390eee 0x12c0f284b50809 0x1f746d482d703c6 0x36a410c863483c7)) (q (w 0x340a881e304d6 0x6633f801883c7 0x7960af85a50299 0x5443ee801903c6) (w 0xe240e784708033 0x2b605f85f9015a 0x54400c831d07c9 0x9ec05d8dea8033))))) (q (q (q (q (w 0x103409b81c50576 0x3bc238846b06fa 0x9ac62a86350a62 0x89433c80bf1a3e) (w 0x3c4150413787ae 0x9ac09b84070cd6 0x18415d40f18746 0xc74335840d026a)) (q (w 0x27942388165017e 0x315406f80ef0152 0x12c1d180f11016 0xf9206fc22504d6) (w 0x169443940f19a3e 0x3c209bc079059a 0x3c611285a301be 0x168c190866b0cad))) (q (q (w 0x54409b81e482a3 0x342d180df01e2 0x18d2078c0090032 0x9ac2fb8eeb011e) (w 0xc8c6d0807d0102 0xc8c6d08f648103 0x168c04081e503ba 0x64004800d01e2)) (q (w 0x42c0f6804c8013 0x2ac06a8e850546 0x274c517844108b6 0x6613587770eea) (w 0x1361b9835112e1 0xca034c06902bd 0x3322019c17502e2 0x12047c27305fa)))) (q (q (q (w 0x123c4f740f18c8e 0x14bc29680bc8217 0x5460dc8004826f 0x59601f8ed30005) (w 0x4ae0b1812b0015 0xbf44f385950515 0x1f4021805082c7 0xf04312804280fb)) (q (w 0x57c03480f08087 0x2b605680d082e3 0x57a068c34518b9 0x4fc05a41758c9a) (w 0x71609781c6827f 0xa0e7cd6905d9 0x17140cd41e3824e 0x79e06d803e83cb))) (q (q (w 0x520f6c159007d 0x35408a41ef8ca2 0x45625a845b0882 0x7ce2cc80db00cd) (w 0x7d608d85310b31 0x49c0fa85b9025d 0xb9c6b9807683eb 0x7fe099803e83f7)) (q (w 0x197a101c06d0e61 0x816033844d0296 0x812051c0a31549 0xfac01f42058b86) (w 0x84622684510a2e 0xc0e383eb1b95 0x34fa10bc211188e 0xad413e421b85fa))))))) (q (q (q (q (q (q (w 0xad4104421d8252 0x2bc10d81ae8413 0x87e057821b0412 0x2c404a8a7d006d) (w 0x12c6ee800f181e 0x1ebc5928a2f0e82 0x27b445f88b5115a 0xad43be87750efe)) (q (w 0xab410e8d390c72 0x87c05781df1bda 0x5410f8038801f 0x3e00780af0436) (w 0xb6c0f8819b0371 0xfc32b81670a2e 0x2c3c63e83f30006 0x74c226845105fa))) (q (q (w 0x14007826b0516 0xec417403788aa 0x31f40b2800305f2 0xe6064813d031e) (w 0xfb41af8dcb007d 0x20bc32d81fb00ce 0xee06582fd05f2 0x57c5be80db161d)) (q (w 0xe401d81650c8e 0x32408982c9030e 0x1422a80370196 0xe60028649006f) (w 0x3bc10381350151 0xb240c381ad032a 0x1134228811306be 0xbf4587830518e2)))) (q (q (q (w 0xcb201dc26b0516 0xa8c0fb8169048e 0x57a0b3c1d10dee 0x59c03b86471016) (w 0x61c002826b023a 0xec06481130592 0x2df40dc419b801e 0x3c01d80cb0336)) (q (w 0x1f4009419b800a 0xa245be81fb175a 0x66c17e882f0fee 0x44c02482c9030e) (w 0x9ac01d80cb0192 0x11cc0b0419b801e 0x32c1a185c10892 0xa2c0fd865b0cbe))) (q (q (w 0x74e007826b0c6a 0x5940b381bb00ed 0x4aa0b3c26b023a 0x3bc01f82a303aa) (w 0x11440d68c7d06be 0x74c17e8b0f02ce 0x3c1358ded0092 0xb24076811282cf)) (q (w 0x59c0c3821901ca 0xe409d819b0c6a 0x18d2072c00f04d6 0x68c11881b70322) (w 0x7a4164811302d6 0xba0c8c00f04d6 0x28409e402f83a2 0x2c6407f85490342))))) (q (q (q (q (w 0xa7c6cb81691b46 0x9ac31a8ddd0546 0x286007802f0092 0x2840de8d2f0311) (w 0x6440c381430276 0x202c0ba40a1801e 0xec07f8fff00ee 0x9ac02480a1015a)) (q (w 0x6440c38ddd0096 0x3b0a050c00f01ca 0x4ec0bc8111069a 0x37b4156801d08a2) (w 0x53431a80a10192 0x9ac0a180e51bba 0xd84587401d801e 0x76a050c28b08a2))) (q (q (w 0x202c00d815f0b8e 0x5cc626807701fa 0x1c9c59286c70e7a 0x1c0bb87290e5a) (w 0xbc02081790252 0x44c0f483930276 0x37740a6804b1a72 0x28405580d90222)) (q (w 0x32c033814504d6 0x1e181826b0142 0x6040b28161163d 0xbc03b86490376) (w 0x32c00b8067028a 0xc0c69c826b0142 0x3c00e8007000a 0x68c24781c0800f)))) (q (q (q (w 0x61c16481130192 0x1e007801d000e 0xe409d819b02cd 0x3a00dc2c9030e) (w 0x10a40c7401d839a 0x191c00280bf17c6 0xd240af83f50a3e 0x74403b880b068e)) (q (w 0x3004151865703aa 0x1c06a826b003a 0x44c16481870892 0x3fc100401d801e) (w 0x292c06640398092 0x9ac070801d088e 0xb240c3800701aa 0x7aa00ec00f0226))) (q (q (w 0x18d432d82a1068e 0x57c1f683f101e2 0x7ec32f806316fa 0x1c06a826b003a) (w 0x3c08982c9030e 0x259401d813c803b 0x11341f9801b0096 0x9ac00e80a108a2)) (q (w 0x35a00dc00f0226 0x61c181801b161e 0x3c13581130592 0x4d402580368037) (w 0x25c05480e3029e 0x1144377835f0d92 0x7a469c81b105a2 0x354135829304fe)))))) (q (q (q (q (q (w 0x2c3c04780f9000e 0x5ac638813b060a 0x6c064800f0346 0x7408c82a2803b) (w 0x6c0b581a30462 0x3c135800701aa 0x19c0da8f64800f 0x68c14582890196)) (q (w 0x1c007826b161e 0xb340ab88728037 0xa245be819f00f2 0x1c007826b0346) (w 0x7680d801b00c6 0xde228834d0db9 0x7417e819f023a 0x75469a403b800e))) (q (q (w 0x12407f803903fa 0x7480d826b1a4e 0x1c7b280170092 0x6c0318065001e) (w 0x192405340178076 0x5e1568016803b 0x324003819f006d 0x113201bc00f02d6)) (q (w 0x104201dc0a1027a 0x1060038037059a 0x20bc32d85c102c1 0x5c031808f85fa) (w 0x4d2020c0410036 0x3bc0ca80a91c26 0x9ac0d6845106be 0xa746e1406380c6)))) (q (q (q (w 0x39c0318da30146 0x12c18e83250646 0x9ac05680ff024a 0x51402480411bba) (w 0xdc7b2800f0036 0x1ad401c4049800e 0x2b40248da104ce 0x19413f8009028a)) (q (w 0x3d94020826b1bba 0x6c0078007006e 0x202c32680788037 0x6c01d802f00ee) (w 0xdc7b280410096 0x3c1358007002e 0x3e3248004800f 0x7b200bc08101bd))) (q (q (w 0x6d43e8401b8386 0xbe14781b3051e 0x82c0fc80510021 0x50462381c6806f) (w 0x31e400140399076 0x35a410b89a117a6 0x31f46e581c68077 0x92020c1e3024e)) (q (w 0x35541f24049800e 0x18402f40638d36 0x17a030cb7d06ee 0x1840a582ff00b6) (w 0x32dc32f4061988e 0x1de6b4817f040a 0x844040c83f0179 0x31fc01f409781b6))))) (q (q (q (q (w 0x42c0c98e068143 0x29e328825c8147 0x311c5ec80130035 0x8a417880cf00a2) (w 0xe92009c27300ce 0xfcc2288c4700b6 0x4e139801300ca 0x1c00dc2c11629)) (q (w 0xec0208b7c80a3 0x192403f40418172 0x1c028804100b7 0x146003807f0356) (w 0x33a054c1ab00fd 0x6a05fc65f028e 0x35a432a835f012e 0x2840018159017e))) (q (q (w 0x10540248c7d000e 0x286028848b0892 0x202064c137169d 0x32400e819301d6) (w 0x31f46cd80490142 0x76028848b0892 0x31f400e805b02c9 0x122c0038d9b0892)) (q (w 0x2adc009401d80a2 0x192401d80410cbe 0x25c6b44013800a 0x5c4324865f0bfa) (w 0x4442e68b5f0b46 0x31c064834d082a 0x4c2458d9b0892 0x4ec0a680050286)))) (q (q (q (w 0x740028049035e 0x311c03b4013800e 0x11241ae836100c2 0xeec0bd80f6803b) (w 0xfc29180d1020e 0x8cc117842b02b2 0x1dc10280bf006e 0x28c06380bd0192)) (q (w 0x7846b4865f003a 0x11241ae8361089a 0x1c054801d890e 0x740c580130092) (w 0x4e0248013000e 0x16a00ec2cd1c31 0x1c0098039000e 0x2340238c10806f))) (q (q (w 0x112449d833f0186 0x124009803708e6 0xf5c07a401380c6 0x1a8405282e112ca) (w 0x1c02480130246 0xde003804f0027 0xe60fa812d0789 0x166201dc0db0006)) (q (w 0x6e2020c5310796 0xec6b44047806e 0x2e40b085b50cbe 0x1fc00980470c92) (w 0xdc0d74047800e 0x1c03f4047808e 0x332c0194047808e 0x12dc4fa85d10b9e))))))))) (q (q (q (q (q (q (q (w 0xac11387250eae 0xae21287b106e2 0x9415e818900e9 0x4a40158033801a) (w 0x50c0bc813b029a 0x12c009803702da 0x11c6ad8007001a 0x1a45d7805e8027)) (q (w 0x18d40898197091e 0xafc03a8273063a 0x4c01b800d004a 0x3002009c047000e) (w 0xae18e8b4f0126 0x12601b8069008d 0x3401582a902a9 0x4c0248037000e))) (q (q (w 0xdc0f74007808e 0x1e023804b000e 0x191c46f8aa911dd 0x2b9c0cf8aa70156) (w 0x1ddc4fa85390a76 0x18e417e865f0b46 0x16545d64013800e 0xb0450d402b85ba)) (q (w 0x54431c877713ea 0x4e00381510026 0xf9201bc141007d 0x35a45be40138026) (w 0xdc0e380db024e 0x1263248141008f 0xb0443986231149 0x4c0588273059a)))) (q (q (q (w 0x8fc11080b480a3 0x1460288eee80b7 0x19c0e2812706ed 0x17e06d811b1ad2) (w 0xc643164061807e 0x5740ac800b042a 0x18e169827300c2 0x18a03ac62103e5)) (q (w 0x23b429588af0c92 0xad47b085c50b9a 0x206084802480ef 0x20604082b51159) (w 0x1174560805b14e5 0x14241aa87bb087e 0x204104405b8c92 0x18c29588dc8103))) (q (q (w 0x1ddc4e989f500b6 0x97202dc6390c92 0x171402d808d8c96 0x1c03b80810b9a) (w 0x23202dc01300a2 0x161c70340778092 0x2c096803101b6 0x182018c5f30be2)) (q (w 0xc6295803105a6 0x199c32488ed098a 0x25cc4e88a291ec2 0x239c31c877d0eea) (w 0x11a040c00711aa 0x3d843338649098a 0x11e0408a03000e 0x130c2d8801f0405))))) (q (q (q (q (w 0x260c5398ac1047e 0x185200fc45d06aa 0x40407985b100d6 0x4e4310865c80d7) (w 0x235c67b84dd00d6 0x117412e801f0f6e 0x2c944e8864b0c92 0x1df43ba89f513a6)) (q (w 0x20628486390eee 0x5fc310821301b9 0x15c093812f1ad2 0x71c0ff80db0236) (w 0x192412e84c5006e 0x1dd44e8864b0cce 0x16c02380810c72 0xa2023c01300a2))) (q (q (w 0x9cc2958063037e 0x239c46188af11da 0x17c40ae800a8053 0x23b402bc0310be6) (w 0x3d8451486490052 0xa600388d511ce 0x8fc043803d0201 0x7a02dc3550e46)) (q (w 0x274c28480638c92 0x2df2040c77713ea 0x9cc17e8163018a 0x2044568ac90127) (w 0x16c4604081800e 0xa404088c50f66 0x2c944b98a2f0cca 0x1ddc3be877513a6)))) (q (q (q (w 0xc3c18b83090c72 0x3e2a014c313062a 0x16e00388af0126 0xc4c28480631159) (w 0x50402f80368103 0x2ebc049c64900bf 0x27d44e9808104e6 0xa402d86390eee)) (q (w 0x18a014c3090626 0x18e43bb89f513a6 0x1c01488c31182 0xc3c02880130a12) (w 0x9cc5a54029808e 0x5240558e5900fe 0x18e43bb89d315ce 0x7a023c029000e))) (q (q (w 0x18e43bb89d313ea 0x23d449588e50ca2 0xa402388d3000e 0x36c7be401f8a12) (w 0x46c0bf4029806e 0x49c10a86250b42 0xb4c03a800b0602 0xc402b815d02b2)) (q (w 0x11e32480318a56 0x7c0028013011a 0x10fc09f844280a3 0x1d4c2d885af13a6) (w 0x17343248a29155e 0x5b428480510222 0x4ec04f814d000a 0x1c00f81310286)))))) (q (q (q (q (q (w 0x15e2de809280a3 0x5fc17582551dd5 0x83c096800b025e 0x71c0ff811b05fe) (w 0x15c01b805f0282 0x4c324864b002a 0x4e028801f000a 0x17fc1bd835b0139)) (q (w 0x2b1402182330176 0x9b414580450512 0xfcc0c1401f8ada 0x19c8048649025e) (w 0x2a9c01780430362 0x9b4003801f0056 0x4c7b98ab705fa 0x54417e826d0dae))) (q (q (w 0x96c0be401f905e 0x184c26e8cf719e6 0x274c59289d10c22 0x18e43bb877d0eea) (w 0xae75f85091762 0x1df459283310c25 0x3afc2d1802b0c72 0x1c1c98e570482)) (q (w 0x9b436b801f0026 0x7e0a8882f05fa 0x6e00f801b02a1 0x2eec008856d036d) (w 0x402421683f3006e 0x10c119807d00ce 0x20bc55b82fd04da 0x4617e826d0512)))) (q (q (q (w 0x75c21386fd0e25 0x184450983c306ae 0x27d459289730a72 0x246c31c87770efa) (w 0x1424003864711de 0x395c0dc84550726 0x4c00d80111d7e 0x442d1882e8023)) (q (w 0x447b581b88023 0x21dc13888be8023 0x6c72a82cd056a 0x4403f8011000a) (w 0x564005401187ca 0x49c03086251766 0x9b44178b7d0b7a 0x6e008864905fa))) (q (q (w 0xc404c401f9c2a 0x4400d85cd0c92 0x6c7c5402b803e 0xd340ec402f800e) (w 0xdac03581bd047e 0x2fbc2a185d9141e 0x117400e8099004a 0x1eec32484dd0062)) (q (w 0x4c1c98509000e 0x353c4e889d313ea 0x1df43ba8b2512e6 0x7c00886390eee) (w 0x7600d802f0056 0x5342e680470221 0x1b7a00fc011003a 0x22c0438059007a))))) (q (q (q (q (w 0x13140ff800a8057 0x7dc33381d5005f 0x1dac30a82590662 0x6940e58a0f15c2) (w 0x2dc2138283033e 0x1b8c388805305ee 0xaa403780870056 0xbc2ed402b9996)) (q (w 0x1bac015402f8472 0xae26e864913ea 0x4bc310853117c1 0xfc00181e302b2) (w 0x2240ec818514c6 0x150c507836b037a 0x1424003802b0ea6 0xaa401884dd0726))) (q (q (w 0x114059802f057a 0x44324818d092a 0x1b1458440038026 0x66400587591b9e) (w 0xfdc26d85d906ea 0x125402280b30006 0x63415e8113030e 0x19240188111057e)) (q (w 0x5340b680110026 0xe08b80070262 0x9a015c0470021 0x168c03d859f0a62) (w 0x298c29e8539033e 0x1140ec8223069a 0xafc15e8113030e 0xaa40aa8117000e)))) (q (q (q (w 0x150c507836b037a 0x1d2c570802b0222 0x6c08b80030f26 0x740a6813b003e) (w 0x77a001c0110026 0x23200dc0af1772 0xf1c1c840038006 0xd341fa83b50796)) (q (w 0x30421685bb02a6 0x22fc24a8023008a 0x395416682b510ee 0x23d431c877700fe) (w 0x4c0038003000a 0x12400840038022 0xa200ec08d0006 0x9400d86210c92))) (q (q (w 0x440018013117e 0x69c43b4013856a 0xb3400980771caa 0x12001c0030022) (w 0x3554001c003003a 0x12f462c4011811a 0xc80d807e8027 0x13c04780038022)) (q (w 0x13a008c003156e 0xf940018011105e 0xc0dc819c8023 0x2ca402740118022) (w 0x6e008800302c2 0x4400181610171 0x24f2008c01b0316 0x6e03980ed037a))))))) (q (q (q (q (q (q (w 0x191c0088d8d00f1 0x763238f6907ca 0x441668d8d10ed 0x7400183e5009e) (w 0x6c0ee812a803b 0x15cc02287a68037 0x115c1a68ae706d6 0x248400d890302a6)) (q (w 0x21dc45f82450182 0x4472a82cd056a 0x25cc3bb800711ea 0x7e3ba8a2f0efa) (w 0x82200ec01d02a1 0x13c008801d020a 0x78a011ce590006 0x83c00580670266))) (q (q (w 0x35a417682f10636 0xe401d828d04e6 0x79c7be400b8b6a 0x48477640278b6a) (w 0x4400e80230016 0x792014c003009e 0x131400d866703e2 0x36c013897313a2)) (q (w 0x3043be877500ca 0x16d443e88630c72 0xb2c166864b0016 0x4400e80230006) (w 0xa6001804f0052 0x3b640a9842f0059 0x30400d80db1de6 0xb2c166887d10c6)))) (q (q (q (w 0x1df43ba8973145e 0x48446586390eee 0x2c18788c30b6a 0xc0038029009e) (w 0x2e008801d0046 0x18e400f84c5004d 0x13c0058011003a 0x834008400b8006)) (q (w 0x742da803b003a 0x2c00281af0022 0x3a005c649000b 0x240a00dc0050046) (w 0x1142b9824b00ba 0x21dc34e863911ca 0x246425a8e55059a 0xc003800b11ea))) (q (q (w 0x3c00d80050022 0x2140e74003800a 0x19fc58f400584e6 0x19fc594800307ca) (w 0x193404a400b8006 0x58a007c0030096 0x1c17e831d0002 0xf94000c26b0006)) (q (w 0x1c086400f801e 0x6e25a89408023 0x44001800b0096 0x2c01a8002803b) (w 0x1ddc4e983b0803f 0x7413682fd0c72 0xad41fe40118022 0x4600880030096))))) (q (q (q (q (w 0x12c00880010681 0x6c00ec0070006 0x6e00580030096 0x3ec0b7801910c5) (w 0x28bc46284c7147e 0x11043bf87410eea 0x484328877713a6 0x2c31c800101a6)) (q (w 0x12c00d800f0022 0x6600f801d0006 0x25fc00b86550515 0x110405580190746) (w 0x7431c877713a6 0x9ac001800f0036 0x67c55a40118022 0x2e4c0f740198156))) (q (q (w 0x4a43538113001e 0x1c09884b502aa 0x2c0bc80030096 0x45200dc0110276) (w 0x7ba00ec71d0e4e 0x12c008801b0002 0x2e4c05740018006 0x12c00881ef001e)) (q (w 0x64551400f8006 0x5c32a826b0516 0x2b400480690746 0x5e425a800f04d6) (w 0x44098827f0016 0x4001804b000e 0xc160800c8003 0x19fc05c40098002)))) (q (q (q (w 0x24034400b814e 0xc025800b0006 0x10940d4815a8017 0x5d2007c355170a) (w 0x7ba008c04b021e 0x2400085410066 0x24200bc0030096 0x662d7835713ae)) (q (w 0x101c29880410009 0xc7415080e91eba 0x614328801504e6 0x47c01085a302e2) (w 0x332c0098975087e 0x4c425a89f513a6 0x2c0bc814d004a 0xafc08980070096))) (q (q (w 0x240018001001a 0x26c3288082800b 0x15403681030e1e 0x1c7c39789851996) (w 0x5c408a801d0b02 0x3304287814302de 0x4ec0948a6b009a 0x724088801902da)) (q (w 0x4e0bc84b504a6 0x50c212800f0a29 0x1cec3a980130496 0x44c00287030e4a) (w 0x6415e82bf00e2 0x34330814d004a 0x1c09884b50002 0xc025800b02f2)))))) (w 0xc0088009002e 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108728 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3959,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1003 u92 92),(R u7 Z1976 7),Z2855⟩,⟨⟨(R u71 Z313 71),Z4037,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 Z1283 28),Z2257,Z3295⟩,⟨⟨Z555,Z4129,Z555,Z555⟩,(R u126 Z1517 126),Z2427,Z3652⟩,⟨(R Z790 u96 96),Z1780,Z2700,Z3864⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3979,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1076 6),Z2022,Z2899⟩,⟨⟨(R u65 Z399 65),Z4057,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1371 u92 92) u123 123),Z2274,Z3335⟩,⟨⟨Z610,Z4157,Z610,Z610⟩,Z1576,(R Z2482 u110 110),Z3713⟩,⟨(R u50 Z849 50),Z1830,(R Z2752 u125 125),Z3902⟩⟩,⟨⟨⟨Z162,Z3997,Z162,Z162⟩,(R u7 Z1129 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z454,Z4078,Z454,Z454⟩,(R u32 (R u28 Z1388 28) 32),Z2342,Z3386⟩,⟨(R u70 Z661 70),(R u65 Z1673 65),Z2594,Z3762⟩,⟨Z905,(R Z1874 u5 5),(R u126 Z2794 126),Z3920⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4017,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1190,Z2201,Z3211⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,Z1462,Z2408,Z3501⟩,⟨(R u71 Z721 71),Z1730,(R Z2646 u123 123),Z3808⟩,⟨Z942,(R u6 Z1920 6),Z2835,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R u71 Z1993 71),Z2859⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4042,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1317 u92 92) u122 122),Z2261,(R u126 Z3302 126)⟩,⟨⟨Z568,Z4135,Z568,Z568⟩,Z1534,Z2435,Z3658⟩,⟨(R u1 Z804 1),Z1789,Z2730,Z3870⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3983,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),Z2038,Z2907⟩,⟨⟨(R Z417 u105 105),Z4062,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 (R u28 Z1376 28) 32),Z2317,Z3351⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,(R Z1582 u96 96),(R Z2487 u110 110),Z3721⟩,⟨(R u50 Z860 50),Z1837,Z2757,Z3906⟩⟩,⟨⟨⟨Z189,Z4003,Z189,Z189⟩,(R u71 Z1146 71),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z463,Z4082,Z463,Z463⟩,(R u32 (R u28 Z1392 28) 32),Z2384,Z3422⟩,⟨(R u70 Z673 70),(R u65 Z1685 65),Z2621,Z3776⟩,⟨Z916,Z1883,Z2808,Z3924⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4022,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1215 u96 96),(R (R Z2217 u105 105) u123 123),Z3245⟩,⟨⟨Z506,Z4114,Z506,Z506⟩,Z1471,Z2412,Z3524⟩,⟨(R u71 Z729 71),(R Z1745 u114 114),Z2681,Z3827⟩,⟨Z951,(R u70 Z1935 70),Z2839,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u71 Z2000 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4047,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1321 u92 92) u122 122),Z2265,Z3317⟩,⟨⟨(R Z577 u92 92),Z4141,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u32 Z1540 32),(R Z2459 u64 64),Z3689⟩,⟨(R u65 Z828 65),Z1798,Z2738,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),Z2051,Z2911⟩,⟨⟨Z431,Z4067,Z431,Z431⟩,(R u32 (R u28 Z1380 28) 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3373⟩,⟨(R Z627 u69 69),(R u32 (R u28 Z1592 28) 32),(R u121 Z2531 121),Z3746⟩,⟨Z873,Z1842,(R u50 Z2766 50),Z3910⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4007,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,(R u28 Z1399 28),Z2388,Z3460⟩,⟨(R u7 Z695 7),(R u50 Z1701 50),Z2627,Z3784⟩,⟨Z926,Z1890,Z2813,Z3930⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4027,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1252 121),(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R Z1479 u125 125),Z2416,Z3591⟩,⟨(R u32 Z749 32),Z1754,Z2691,Z3831⟩,⟨Z990,(R u70 Z1947 70),Z2844,Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3973,Z35,Z35⟩,(R Z1051 u69 69),Z2005,Z2886⟩,⟨⟨(R u1 Z370 1),Z4052,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1359,Z2269,Z3321⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,Z1571,Z2468,Z3707⟩,⟨(R u65 Z835 65),(R (R Z1824 u44 44) u52 52),(R Z2747 u125 125),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3993,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,Z2061,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z448,Z4072,Z448,Z448⟩,(R u28 Z1384 28),Z2333,Z3380⟩,⟨Z633,Z1640,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3758⟩,⟨(R Z896 u114 114),Z1849,Z2783,Z3916⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4013,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1163,(R (R Z2192 u41 41) u44 44),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,Z1456,Z2394,Z3495⟩,⟨Z709,Z1715,(R Z2641 u123 123),Z3791⟩,⟨Z933,(R Z1901 u69 69),Z2823,Z3934⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4032,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1260 121),Z2253,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z527,Z4124,Z527,Z527⟩,Z1512,Z2421,Z3641⟩,⟨Z772,Z1774,(R Z2695 u114 114),Z3860⟩,⟨(R Z999 u92 92),(R u7 Z1965 7),Z2849,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R u7 Z1978 7),Z2856⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4038,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1294 u25 25) u58 58),Z2258,Z3296⟩,⟨⟨Z557,Z4131,Z557,Z557⟩,(R u126 Z1525 126),Z2430,Z3653⟩,⟨(R Z791 u96 96),Z1783,(R Z2723 u49 49),Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3980,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),Z2025,Z2900⟩,⟨⟨(R u65 Z402 65),Z4058,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1372 u92 92) u123 123),Z2275,Z3337⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,Z1578,(R Z2483 u110 110),Z3716⟩,⟨(R u50 Z852 50),Z1832,Z2753,Z3903⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,(R u71 Z1139 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z457,Z4079,Z457,Z457⟩,(R u28 Z1389 28),(R Z2353 u62 62),Z3388⟩,⟨(R u70 Z664 70),(R u65 Z1676 65),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3763⟩,⟨Z907,(R Z1875 u5 5),(R Z2802 u114 114),Z3921⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4018,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,Z2203,(R u61 Z3225 61)⟩,⟨⟨Z495,Z4110,Z495,Z495⟩,Z1465,Z2409,Z3505⟩,⟨(R u71 Z723 71),(R Z1742 u114 114),Z2678,Z3817⟩,⟨Z945,(R u6 Z1923 6),Z2836,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R u71 Z1994 71),Z2862⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4043,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1318 u92 92) u122 122),Z2262,(R u126 Z3304 126)⟩,⟨⟨(R Z574 u92 92),Z4136,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 Z1535 32),Z2437,Z3661⟩,⟨(R (R Z814 u25 25) u49 49),Z1794,Z2732,Z3871⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u70 Z1095 70),Z2042,Z2908⟩,⟨⟨Z421,Z4063,Z421,Z421⟩,(R u28 Z1377 28),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3352⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,(R Z1583 u96 96),(R u121 Z2525 121),Z3722⟩,⟨(R u50 Z863 50),Z1839,(R u50 Z2759 50),Z3907⟩⟩,⟨⟨⟨Z190,Z4004,Z190,Z190⟩,(R u71 Z1148 71),(R (R Z2165 u105 105) u110 110),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z466,Z4084,Z466,Z466⟩,(R u32 (R u28 Z1393 28) 32),Z2385,Z3425⟩,⟨(R u70 Z676 70),(R Z1687 u105 105),Z2623,Z3778⟩,⟨Z919,Z1884,Z2809,Z3927⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4023,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1246 121),(R (R Z2219 u105 105) u123 123),Z3246⟩,⟨⟨Z507,Z4115,Z507,Z507⟩,(R Z1476 u125 125),Z2413,Z3564⟩,⟨(R u71 Z730 71),Z1746,Z2682,Z3828⟩,⟨(R u28 Z953 28),(R u70 Z1938 70),Z2840,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,(R u71 Z2002 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4048,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1322,Z2266,Z3318⟩,⟨⟨(R Z578 u92 92),Z4142,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 Z1541 32),(R (R Z2460 u44 44) u64 64),Z3691⟩,⟨(R u65 Z830 65),Z1799,Z2739,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),Z2054,(R u121 Z2943 121)⟩,⟨⟨Z434,Z4068,Z434,Z434⟩,(R u32 (R u28 Z1381 28) 32),(R (R Z2328 u105 105) u125 125),Z3375⟩,⟨(R Z628 u69 69),(R u32 Z1595 32),(R u121 Z2532 121),Z3749⟩,⟨Z876,Z1846,(R Z2777 u62 62),Z3911⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4008,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1155 71),(R (R Z2169 u110 110) u122 122),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,Z1428,Z2389,Z3479⟩,⟨(R u7 Z700 7),(R u50 Z1705 50),Z2630,Z3786⟩,⟨Z928,Z1892,Z2814,Z3931⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4028,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1255 121),Z2250,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z521,Z4120,Z521,Z521⟩,(R Z1480 u125 125),Z2418,Z3613⟩,⟨Z752,Z1760,Z2692,Z3854⟩,⟨Z993,(R u70 Z1950 70),Z2845,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3974,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1053 u69 69),Z2011,Z2890⟩,⟨⟨(R u1 Z379 1),Z4053,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1362,Z2270,Z3322⟩,⟨⟨Z586,Z4153,Z586,Z586⟩,Z1572,Z2469,Z3708⟩,⟨(R u65 Z837 65),(R (R Z1825 u44 44) u52 52),(R Z2748 u125 125),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3994,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),Z2062,Z3095⟩,⟨⟨Z450,Z4073,Z450,Z450⟩,(R u28 Z1385 28),Z2334,Z3382⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3759⟩,⟨(R Z897 u114 114),Z1850,(R u126 Z2787 126),Z3917⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4014,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1172 32),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,Z1457,Z2399,Z3496⟩,⟨(R u71 Z714 71),Z1720,(R Z2642 u123 123),Z3801⟩,⟨Z935,Z1905,Z2824,Z3937⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4033,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1261 121),Z2254,(R u126 Z3291 126)⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,Z1513,Z2422,Z3644⟩,⟨Z778,Z1775,(R Z2696 u114 114),Z3861⟩,⟨Z1000,(R u7 Z1968 7),Z2850,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1025 u5 5),(R u71 Z1988 71),Z2857⟩,⟨⟨Z315,Z4039,Z315,Z315⟩,Z1301,Z2259,Z3298⟩,⟨⟨Z562,Z4132,Z562,Z562⟩,(R u126 Z1526 126),Z2432,Z3654⟩,⟨Z792,Z1784,Z2727,Z3867⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3981,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),Z2028,Z2902⟩,⟨⟨(R u65 Z405 65),Z4059,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1373 u92 92) u123 123),Z2276,Z3339⟩,⟨⟨Z613,Z4159,Z613,Z613⟩,Z1579,(R Z2484 u110 110),Z3718⟩,⟨(R u50 Z854 50),Z1833,(R u50 Z2754 50),Z3904⟩⟩,⟨⟨⟨Z187,Z3999,Z187,Z187⟩,(R u71 Z1142 71),(R (R Z2143 u44 44) u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,(R u28 Z1390 28),Z2382,Z3403⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3764⟩,⟨Z911,Z1880,Z2806,Z3922⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4020,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,Z2205,(R u61 Z3226 61)⟩,⟨⟨Z503,Z4112,Z503,Z503⟩,Z1466,Z2410,Z3517⟩,⟨(R u71 Z726 71),(R Z1743 u114 114),Z2679,Z3823⟩,⟨Z947,(R u6 Z1924 6),Z2837,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u71 Z1997 71),Z2863⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4044,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1319 u92 92) u122 122),Z2263,Z3307⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,(R u32 Z1537 32),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R u65 Z821 65),Z1795,Z2733,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),Z2048,Z2909⟩,⟨⟨Z425,Z4065,Z425,Z425⟩,(R u28 Z1378 28),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3353⟩,⟨⟨Z622,Z4166,Z622,Z622⟩,(R Z1584 u96 96),(R u121 Z2528 121),Z3724⟩,⟨Z866,Z1840,(R u50 Z2760 50),Z3908⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4005,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z468,Z4085,Z468,Z468⟩,(R u32 (R u28 Z1394 28) 32),Z2386,Z3439⟩,⟨(R Z682 u110 110),Z1693,Z2624,Z3780⟩,⟨Z921,Z1886,Z2811,Z3928⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4024,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1249 121),(R (R Z2220 u105 105) u123 123),Z3247⟩,⟨⟨Z510,Z4117,Z510,Z510⟩,(R Z1477 u125 125),Z2414,Z3572⟩,⟨(R u71 Z732 71),Z1748,Z2683,Z3829⟩,⟨Z980,(R u70 Z1941 70),Z2841,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3971,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4049,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u28 Z1330 28),Z2267,Z3319⟩,⟨⟨(R Z579 u92 92),Z4143,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 Z1543 32),(R (R Z2461 u44 44) u64 64),Z3692⟩,⟨(R u65 Z832 65),(R (R Z1820 u44 44) u52 52),Z2742,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3991,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),Z2059,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z437,Z4069,Z437,Z437⟩,(R u32 (R u28 Z1382 28) 32),Z2330,Z3376⟩,⟨(R Z630 u69 69),(R u32 (R u28 Z1604 28) 32),(R Z2537 u114 114),Z3754⟩,⟨Z882,Z1847,(R u126 Z2781 126),Z3912⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4009,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1156 71),Z2170,(R u126 Z3199 126)⟩,⟨⟨Z474,Z4102,Z474,Z474⟩,(R u61 Z1443 61),Z2390,Z3489⟩,⟨(R u7 Z704 7),(R u50 Z1707 50),Z2632,Z3787⟩,⟨Z929,Z1895,Z2815,Z3932⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4029,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1257 121),Z2251,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,Z1481,Z2419,Z3619⟩,⟨(R u32 Z755 32),Z1763,Z2693,Z3858⟩,⟨Z996,(R Z1952 u110 110),Z2846,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3977,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1055 u69 69),Z2016,Z2896⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4054,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1365,Z2271,Z3331⟩,⟨⟨(R Z604 u5 5),Z4154,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1573,Z2471,Z3710⟩,⟨Z840,Z1827,(R Z2750 u125 125),Z3900⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,(R u7 Z1120 7),Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z451,Z4074,Z451,Z451⟩,(R u32 (R u28 Z1386 28) 32),Z2336,Z3384⟩,⟨(R u6 Z648 6),(R u1 Z1647 1),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3760⟩,⟨Z898,Z1851,(R u126 Z2788 126),Z3918⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4015,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1178 32),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z487,Z4107,Z487,Z487⟩,Z1459,Z2401,Z3498⟩,⟨(R u71 Z717 71),Z1721,(R Z2644 u123 123),Z3803⟩,⟨Z937,(R u6 Z1912 6),Z2833,Z3938⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4034,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1263,Z2255,(R u126 Z3292 126)⟩,⟨⟨(R Z549 u44 44),Z4127,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u126 Z1514 126),Z2424,Z3645⟩,⟨(R Z786 u96 96),Z1777,(R Z2697 u114 114),Z3862⟩,⟨(R Z1001 u92 92),(R u7 Z1971 7),Z2853,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,(R u71 Z1991 71),Z2858⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4040,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1312,Z2260,(R u126 Z3301 126)⟩,⟨⟨Z564,Z4134,Z564,Z564⟩,(R Z1528 u96 96),Z2433,Z3656⟩,⟨(R u1 Z795 1),Z1786,Z2729,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3982,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),Z2033,Z2903⟩,⟨⟨(R u65 Z411 65),Z4060,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1374 u123 123),(R Z2298 u41 41),Z3341⟩,⟨⟨Z616,Z4161,Z616,Z616⟩,(R Z1581 u96 96),(R Z2485 u110 110),Z3719⟩,⟨(R u50 Z858 50),Z1834,Z2756,Z3905⟩⟩,⟨⟨⟨Z188,Z4000,Z188,Z188⟩,(R u71 Z1144 71),Z2158,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z460,Z4081,Z460,Z460⟩,(R u28 Z1391 28),Z2383,Z3410⟩,⟨(R u70 Z670 70),(R u65 Z1682 65),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3775⟩,⟨Z913,Z1881,Z2807,Z3923⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4021,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1213 u96 96),Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z504,Z4113,Z504,Z504⟩,Z1468,Z2411,Z3519⟩,⟨(R u71 Z727 71),(R Z1744 u114 114),Z2680,Z3826⟩,⟨Z950,(R u6 Z1925 6),Z2838,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u71 Z1999 71),Z2875⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4045,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1320 u122 122),Z2264,(R Z3315 u96 96)⟩,⟨⟨(R Z576 u92 92),Z4139,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u32 Z1538 32),(R (R Z2458 u44 44) u64 64),Z3670⟩,⟨(R u65 Z824 65),Z1797,Z2736,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),Z2049,Z2910⟩,⟨⟨Z428,Z4066,Z428,Z428⟩,(R u28 Z1379 28),(R (R Z2326 u110 110) u125 125),Z3372⟩,⟨Z625,(R Z1585 u96 96),(R u121 Z2529 121),Z3737⟩,⟨Z872,Z1841,(R u50 Z2765 50),Z3909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4006,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),(R (R Z2167 u105 105) u122 122),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z469,Z4086,Z469,Z469⟩,(R u28 Z1395 28),Z2387,Z3446⟩,⟨Z686,(R u50 Z1696 50),Z2626,Z3782⟩,⟨Z925,Z1889,Z2812,Z3929⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4026,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1251 121),(R Z2221 u123 123),Z3257⟩,⟨⟨Z516,Z4118,Z516,Z516⟩,(R Z1478 u125 125),Z2415,Z3581⟩,⟨Z739,Z1751,Z2690,Z3830⟩,⟨Z981,(R u70 Z1944 70),Z2843,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1048,(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z368,Z4051,Z368,Z368⟩,(R (R Z1348 u25 25) u59 59),Z2268,Z3320⟩,⟨⟨Z580,Z4144,Z580,Z580⟩,(R u32 Z1544 32),Z2467,Z3696⟩,⟨(R u65 Z834 65),(R (R Z1823 u44 44) u52 52),Z2745,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3992,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2060,Z3052⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,(R u28 Z1383 28),Z2331,Z3378⟩,⟨(R Z631 u69 69),(R (R u32 Z1611 32) u64 64),(R u50 Z2560 50),Z3756⟩,⟨(R Z894 u114 114),Z1848,Z2782,Z3915⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4010,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1158,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,(R Z1449 u25 25),Z2392,Z3491⟩,⟨(R u7 Z706 7),(R u50 Z1710 50),Z2639,Z3789⟩,⟨Z931,(R Z1900 u69 69),Z2817,Z3933⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4031,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1258 121),Z2252,(R Z3261 u125 125)⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,(R u32 Z1493 32),Z2420,Z3620⟩,⟨(R u32 Z758 32),Z1768,(R Z2694 u114 114),Z3859⟩,⟨(R Z998 u92 92),Z1958,Z2847,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3978,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),Z2019,Z2897⟩,⟨⟨(R u65 Z396 65),Z4055,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1370 u92 92) u123 123),Z2272,Z3333⟩,⟨⟨Z609,Z4155,Z609,Z609⟩,Z1575,Z2478,Z3712⟩,⟨Z845,Z1828,(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨Z161,Z3996,Z161,Z161⟩,(R u7 Z1122 7),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z453,Z4076,Z453,Z453⟩,(R u32 (R u28 Z1387 28) 32),Z2340,Z3385⟩,⟨(R u6 Z651 6),(R u65 Z1670 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3761⟩,⟨Z902,Z1852,(R u126 Z2793 126),Z3919⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4016,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1181 32),(R (R Z2195 u44 44) u59 59),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z490,Z4108,Z490,Z490⟩,Z1460,Z2407,Z3500⟩,⟨(R u71 Z720 71),Z1724,(R Z2645 u123 123),Z3805⟩,⟨Z939,(R u6 Z1918 6),Z2834,Z3940⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4036,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,Z2256,(R u126 Z3293 126)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,(R u126 Z1516 126),Z2425,Z3651⟩,⟨(R Z789 u96 96),Z1778,(R Z2699 u114 114),Z3863⟩,⟨(R Z1002 u92 92),(R u7 Z1973 7),Z2854,Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
