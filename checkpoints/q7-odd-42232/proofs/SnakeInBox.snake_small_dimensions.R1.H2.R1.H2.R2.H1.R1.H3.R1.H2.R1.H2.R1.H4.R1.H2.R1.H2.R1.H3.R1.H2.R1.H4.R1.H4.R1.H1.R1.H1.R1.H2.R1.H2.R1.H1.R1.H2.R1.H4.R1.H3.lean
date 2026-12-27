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
private def s2108728 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12482723857) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 14966972619) (lf 1657386792527724592)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 123709622493337) (lf 3514795)) (node (lf 18143619768341) (lf 12685107357) (lf 8265145767599913156766) (lf 3473751)) (node (lf 11208532131) (lf 118211393151171) (lf 130307900334251) (lf 12214902838))) (node (node (node (lf 565253) (lf 16107044881) (lf 565253) (lf 565253)) (lf 11611234469) (lf 8265082710607389065360) (lf 3080313)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 100617260679318) (lf 14967070875) (lf 3522835)) (node (lf 120407194837147) (lf 140200551866527) (lf 141302345441441) (lf 3506533)) (node (lf 88253503491431971867082756) (lf 128107132035271) (lf 16175177963) (lf 15704563818))) (node (node (node (lf 110512261243017) (lf 128653061865496) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 186922681532436) (lf 2105533)) (node (node (lf 117108257235091) (lf 131955623329876) (lf 117108257235091) (lf 117108257235091)) (lf 3557105689) (lf 1745101) (lf 3195179)) (node (lf 1286299) (lf 14161584323) (lf 196819494158374) (lf 3506545)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 69826572574767) (lf 12214255623))) (node (node (node (lf 1679533) (lf 139649252048936) (lf 1679533) (lf 1679533)) (lf 132503030849709) (lf 119311441649815) (lf 17249067233)) (node (node (lf 47832447049751) (lf 126458870415456) (lf 47832447049751) (lf 47832447049751)) (lf 105015911276699) (lf 123710025195727) (lf 3424585)) (node (lf 14966579355) (lf 7822338331541218279556) (lf 132506789404841) (lf 3383707)) (node (lf 1384489) (lf 1679563) (lf 140203773485231) (lf 15704342535)))) (node (node (node (node (lf 1597573) (lf 14227767313) (lf 1597573) (lf 1597573)) (lf 129204361715875) (lf 16040845519) (lf 141303419314353)) (node (node (lf 663569) (lf 128655075131446) (lf 663569) (lf 663569)) (lf 103366241173652) (lf 136904298930377) (lf 3227913)) (node (lf 119307280507017) (lf 1564735) (lf 9371950412022486253726) (lf 3440987)) (node (lf 12013854883) (lf 7896134315035445444742) (lf 129207851638955) (lf 13422862408))) (node (node (node (lf 1613957) (lf 17046683665) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 14698586323) (lf 17181909208)) (node (node (lf 12013756563) (lf 119860189937736) (lf 12013756563) (lf 12013756563)) (lf 3691421737) (lf 122610245066907) (lf 3277079)) (node (lf 120407194820755) (lf 1144019321196298414) (lf 15504007331) (lf 3457383)) (node (lf 99517413531813) (lf 128107132035269) (lf 15906726061) (lf 16644087928))) (node (node (node (lf 237585) (lf 98967321215016) (lf 237585) (lf 237585)) (lf 16040468655) (lf 117112149942421) (lf 1720444884026638398)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 991273) (lf 53332690034775) (lf 3359031)) (node (lf 12684861589) (lf 14161633475) (lf 131407277777095) (lf 3424633)) (node (lf 100617059377319) (lf 120410416439491) (lf 140203907735787) (lf 13422362631))) (node (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (lf 1080961229026328720) (lf 972895731106496662) (lf 17249018081)) (node (node (lf 100615985504407) (lf 139653010145376) (lf 100615985504407) (lf 100615985504407)) (lf 855787295844221082) (lf 140202833862871) (lf 3195211)) (node (lf 1318945) (lf 1630279) (lf 136905372803273) (lf 1105925)) (node (lf 128104447402121) (lf 15906513101) (lf 9372026984762366017710) (lf 16643981319)))) (node (node (node (node (lf 1335443) (lf 14630469649) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 53331750395977) (lf 9445818464107209818288)) (node (node (lf 1712273) (lf 109963645616186) (lf 1712273) (lf 1712273)) (lf 1499191) (lf 9150593986187843240136) (lf 3260685)) (node (lf 972861642219094152) (lf 8523341879) (lf 193520556818464) (lf 3440993)) (node (lf 8338730055520019054755) (lf 1646665) (lf 1062978719843958954) (lf 14362386518))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 15906349229) (lf 14430134467) (lf 1040475)) (node (node (lf 46730922074131) (lf 131954818023496) (lf 46730922074131) (lf 46730922074131)) (lf 450585) (lf 1794261) (lf 3195173)) (node (lf 981871590655615122) (lf 4228259873) (lf 7315431461) (lf 3441003)) (node (lf 810742502202318980) (lf 7969930299079227113608) (lf 1957999) (lf 1105937))) (node (node (node (lf 1286289) (lf 116559507521576) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 1761367) (lf 140203773386943)) (node (node (lf 7822122132367603810436) (lf 136353804124246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228341803) (lf 53332690001999) (lf 3440961)) (node (lf 6375612447) (lf 4899512387) (lf 131407143297191) (lf 3539321)) (node (lf 127005338427555) (lf 981897982156300482) (lf 132507192058063) (lf 14362001415))) (node (node (node (lf 1695889) (lf 126455917625396) (lf 1695889) (lf 1695889)) (lf 12148170915) (lf 136903762043093) (lf 3187075)) (node (node (lf 118208171532435) (lf 139653412798566) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 122610245099727) (lf 3375445)) (node (lf 123705863954585) (lf 56630687948871) (lf 1117024664621465800) (lf 1089553)) (node (lf 8560081976655523119240) (lf 5302214727) (lf 9372022478413690945710) (lf 10200743953)))) (node (node (node (node (lf 1089541) (lf 15435874321) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 101553310987325458780586000) (lf 1859763)) (node (node (lf 1234000593027235859) (lf 123157785346106) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 100617327796375) (lf 1794139) (lf 3211535)) (node (lf 17044376608787) (lf 105015911309487) (lf 15101321433) (lf 3375461)) (node (lf 3557072931) (lf 1477224663142154248) (lf 7315742797) (lf 15033475168))) (node (node (node (lf 1368199) (lf 117657945423896) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 8043744303020015894674) (lf 745531)) (node (node (lf 46732801155093) (lf 119860995244116) (lf 46732801155093) (lf 46732801155093)) (lf 8120623129) (lf 1843413) (lf 3162407)) (node (lf 2214830101) (lf 4765294659) (lf 195720318058532) (lf 3408241)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 69826572574823) (lf 11274616839))) (node (node (node (lf 1417349) (lf 126455112319016) (lf 1417349) (lf 1417349)) (lf 7583703087) (lf 1540282755446259734) (lf 1153061708313116862)) (node (node (lf 47830836387863) (lf 128657491050586) (lf 47830836387863) (lf 47830836387863)) (lf 105016045559963) (lf 69825498701855) (lf 3211591)) (node (lf 12819112095) (lf 5704884293) (lf 1071984270166769830) (lf 3277179)) (node (lf 8486285992611741450374) (lf 5167996997) (lf 140203773485287) (lf 15033171975))) (node (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 136903762043081) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 136355548954736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399665325) (lf 140202699612319) (lf 3490133)) (node (lf 1335331) (lf 127007083520195) (lf 1925227) (lf 11275378728)) (node (lf 1400875) (lf 14027448519) (lf 62129722499121) (lf 12080021521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483436602) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 16040714443) (lf 132507192107241)) (node (node (lf 139273) (lf 119858981978166) (lf 139273) (lf 139273)) (lf 3557072917) (lf 136903762026697) (lf 3547567)) (node (lf 1677910037) (lf 12685058221) (lf 9371954918371161194654) (lf 3490135)) (node (lf 11476967587) (lf 127007486173379) (lf 131407411962059) (lf 12482723845))) (node (node (node (lf 1122437) (lf 16107315312) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 8855446076609906966672) (lf 141303956185305)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 14698569931) (lf 3195157)) (node (lf 102814874558611) (lf 140200551833775) (lf 9445746397715736690848) (lf 3359079)) (node (lf 95119098552483) (lf 128107668906183) (lf 132507057873101) (lf 16107044869))) (node (node (node (lf 6198790635083801870468) (lf 131951596797976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 186922681532436) (lf 1941693)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (lf 8120606761) (lf 1745053) (lf 3309867)) (node (lf 10805813397) (lf 15235326147) (lf 131407277777123) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 129206509478091) (lf 69826438324327) (lf 12214919222))) (node (node (node (lf 918828892453732484) (lf 100067638165556) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849705) (lf 122609976533143) (lf 141304358969585)) (node (node (lf 84022336846697872777953286) (lf 128657893703776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911211163) (lf 140202833862875) (lf 3457353)) (node (lf 12819095703) (lf 918844288368394372) (lf 136904835915977) (lf 3441023)) (node (lf 2751782949) (lf 15906480331) (lf 140203773452495) (lf 15704580202)))) (node (node (node (node (lf 1204359) (lf 14228267092) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 8781650092566125297862) (lf 9445818464107210014928)) (node (node (lf 1187977) (lf 131953610063926) (lf 1187977) (lf 1187977)) (lf 99517749035156) (lf 123709622395033) (lf 3178765)) (node (lf 119307280490633) (lf 4228341791) (lf 1843297) (lf 3318163)) (node (lf 15235080355) (lf 8486430125394151096454) (lf 1071986469458690250) (lf 14227767301))) (node (node (node (lf 1105927) (lf 17046839422) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 14295916739) (lf 16712007896)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 3691421721) (lf 999919527894007962) (lf 3162395)) (node (lf 120409073901723) (lf 1144019321196298398) (lf 15772442819) (lf 3506535)) (node (lf 774711505958748292) (lf 128107668906181) (lf 16175177933) (lf 17046683653))) (node (node (node (lf 368657) (lf 100066832859176) (lf 368657) (lf 368657)) (lf 11745452199) (lf 14564368533) (lf 141304358887647)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 991257) (lf 53332690034767) (lf 3359035)) (node (lf 1286293) (lf 15235375299) (lf 131407277777063) (lf 3449251)) (node (lf 127005338443943) (lf 129206509461699) (lf 132507192090831) (lf 13422878792))) (node (node (node (lf 9961593105864873607174) (lf 117659824472116) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080961228892078224) (lf 999917878962077846) (lf 17248952545)) (node (node (lf 118208171548823) (lf 128658296356966) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844155546) (lf 123710025162911) (lf 3342667)) (node (lf 6509830175) (lf 47833655337027) (lf 136905372803241) (lf 1089543)) (node (lf 128104447385737) (lf 1679557) (lf 8855513644349823500462) (lf 16644104312)))) (node (node (node (node (lf 1597587) (lf 14630920282) (lf 1597587) (lf 1597587)) (lf 1053944579064430763) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 3691307031) (lf 8265118743802991411352) (lf 3293453)) (node (lf 972865490711134344) (lf 8523341871) (lf 1585320401457250336) (lf 3473761)) (node (lf 1351717) (lf 44535120453701) (lf 1071985919098699946) (lf 14630469637))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 14430134419) (lf 1040443)) (node (node (lf 46731190509587) (lf 136352864600136) (lf 46731190509587) (lf 46731190509587)) (lf 991287) (lf 1794253) (lf 3227941)) (node (lf 981886983952629915) (lf 401441) (lf 23891640388) (lf 3506539)) (node (lf 1368103) (lf 8560226109437932765320) (lf 62129856929895) (lf 1187975))) (node (node (node (lf 1417361) (lf 117659019165736) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 188022797295686) (lf 140754603065566)) (node (node (lf 7822230220957683957892) (lf 139652339056726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584834534455803985946) (lf 69825498701911) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 5704818755) (lf 1071984270166999238) (lf 3187075)) (node (lf 127005875298467) (lf 1053955576194228418) (lf 132507192058031) (lf 14362402902))) (node (node (node (lf 1302663) (lf 128654940913716) (lf 1302663) (lf 1302663)) (lf 12148170899) (lf 119311441764505) (lf 3195139)) (node (node (lf 118209782145171) (lf 131957099724906) (lf 118209782145171) (lf 118209782145171)) (lf 4094124085) (lf 140202699612375) (lf 3391829)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 1117024664621465768) (lf 1187973)) (node (lf 1044928033423917192) (lf 6375989323) (lf 1974385) (lf 10201735192)))) (node (node (node (node (lf 73733) (lf 15436226662) (lf 73733) (lf 73733)) (lf 7315234853) (lf 101553901283135817486237712) (lf 1728691)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 105015642742935) (lf 1558297154224209946) (lf 3244303)) (node (lf 32437539397651) (lf 105015911309471) (lf 17248821471) (lf 3391845)) (node (lf 3020234789) (lf 1477224663142137864) (lf 7315742765) (lf 15435874309))) (node (node (node (lf 1630343) (lf 119856968712216) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 1744981) (lf 1702429935492874298)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 434217) (lf 15101239453) (lf 3211559)) (node (lf 10805813403) (lf 5033730115) (lf 1892455) (lf 3441009)) (node (lf 56628003266595) (lf 1663051) (lf 62129856897103) (lf 11275395112))) (node (node (node (lf 1679493) (lf 128654135607336) (lf 1679493) (lf 1679493)) (lf 7583703085) (lf 119311441748119) (lf 140203706269886)) (node (node (lf 47832447000599) (lf 131956025983066) (lf 47832447000599) (lf 47832447000599)) (lf 103916399648939) (lf 69825364451415) (lf 3227975)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 1071983720075411622) (lf 3309947)) (node (lf 8486322021408760414342) (lf 5436448837) (lf 131407411994831) (lf 15033491552))) (node (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 119311441666201) (lf 3416479)) (node (node (lf 7896026205551489900678) (lf 139654083887216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916399665309) (lf 140202699579599) (lf 3359063)) (node (lf 2617548835) (lf 118211393167559) (lf 13355938164705535279146) (lf 12080021509)) (node (lf 10994520702001000833058) (lf 14966989007) (lf 1657386792662171728) (lf 12080783412))))) (node (node (node (node (node (lf 1204357) (lf 13422362641) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 14966972615) (lf 141303419363561)) (node (node (lf 270353) (lf 123157516910646) (lf 270353) (lf 270353)) (lf 103915996881045) (lf 119311307448473) (lf 3383707)) (node (lf 84122774184073) (lf 12685058205) (lf 9371954918371161129118) (lf 3359067)) (node (lf 15235063971) (lf 127008023044291) (lf 131407411962027) (lf 12483338298))) (node (node (node (lf 1220741) (lf 16643981329) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 8855446076609772716176) (lf 140754200363224)) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 14698569883) (lf 3227925)) (node (lf 120409073885339) (lf 140200551833759) (lf 15772475619) (lf 3408231)) (node (lf 99517145063587) (lf 119310502125705) (lf 132507057873069) (lf 16107217008))) (node (node (node (lf 7379382255801213173892) (lf 136349643374616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 14295916741) (lf 17181802684)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 8120606745) (lf 1008926177527169180) (lf 3391789)) (node (lf 12684894365) (lf 13624729795) (lf 128108608643271) (lf 3375481)) (node (lf 100616656707747) (lf 129206375243971) (lf 69826438291503) (lf 12482723847))) (node (node (node (lf 253969) (lf 102266661453876) (lf 253969) (lf 253969)) (lf 132503030833321) (lf 999917878962176198) (lf 141304358969569)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 102816351084699) (lf 123710025195679) (lf 3490121)) (node (lf 14966579351) (lf 954875284410613892) (lf 136904835915945) (lf 3473791)) (node (lf 92919941079177) (lf 14027432133) (lf 140203773452463) (lf 16107044871)))) (node (node (node (node (lf 1335431) (lf 14362001425) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 1319057) (lf 136351656640566) (lf 1319057) (lf 1319057)) (lf 846776247694688404) (lf 136904298930329) (lf 3195149)) (node (lf 720660063086346376) (lf 8523341883) (lf 53332689952801) (lf 3375457)) (node (lf 12013887651) (lf 8486466157489772093574) (lf 1071986469458690218) (lf 14228168788))) (node (node (node (lf 73735) (lf 92369177608216) (lf 73735) (lf 73735)) (lf 12684992677) (lf 14295916691) (lf 140754200363224)) (node (node (lf 7748434236364146507923) (lf 126457259802696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120623157) (lf 15101288661) (lf 3359007)) (node (lf 120409073868947) (lf 1144019321196232862) (lf 15772442787) (lf 3359083)) (node (lf 810740302977712260) (lf 128106595131529) (lf 16175177901) (lf 17046741118))) (node (node (node (lf 630801) (lf 102265856147496) (lf 630801) (lf 630801)) (lf 12819226795) (lf 14295802005) (lf 141304358887615)) (node (node (lf 117110136348821) (lf 128657222615126) (lf 117110136348821) (lf 117110136348821)) (lf 8120508441) (lf 69825498701915) (lf 3391803)) (node (lf 1548445) (lf 8338874188302428700867) (lf 128108608413863) (lf 3473785)) (node (lf 127005875314855) (lf 129207314800843) (lf 132507192090799) (lf 14227767303))) (node (node (node (lf 1302673) (lf 119858847760436) (lf 1302673) (lf 1302673)) (lf 12282405043) (lf 999917328870719638) (lf 1157564758855909600)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 846779546229620890) (lf 140202833862863) (lf 3178833)) (node (lf 6509830173) (lf 56630687899719) (lf 132506789159081) (lf 1106053)) (node (lf 792726454291169416) (lf 1941709) (lf 9372026984762365821102) (lf 17046683655)))) (node (node (node (node (lf 1597603) (lf 15033171985) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 62128917192781) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 1396149973036613654) (lf 9150593986187843240088) (lf 3326221)) (node (lf 972865490711117960) (lf 8523341855) (lf 1585320401457250336) (lf 3490145)) (node (lf 2751766563) (lf 1477224663142154308) (lf 1941613) (lf 14630821978))) (node (node (node (lf 1122439) (lf 109961363914776) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 14698569923) (lf 876635)) (node (node (lf 46732801122323) (lf 139651399532616) (lf 46732801122323) (lf 46732801122323)) (lf 3691323417) (lf 1794205) (lf 3309861)) (node (lf 981886983818403986) (lf 1441185969645944864) (lf 23891640356) (lf 3285391)) (node (lf 56627600613411) (lf 8560262138234951729288) (lf 69826572574827) (lf 10200743943))) (node (node (node (lf 1679505) (lf 119858042454056) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 188022797295638) (lf 140754603065534)) (node (node (lf 7822230220957885309060) (lf 123159932829786) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105016045559987) (lf 53332690001951) (lf 3547567)) (node (lf 10805829787) (lf 5167980613) (lf 1071984270166999206) (lf 3195259)) (node (lf 127005875364007) (lf 1679437) (lf 140203907735759) (lf 14630469639))) (node (node (node (lf 1433735) (lf 131953475846196) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 136904298930391) (lf 3219847)) (node (node (lf 118209782210711) (lf 136355146301546) (lf 118209782210711) (lf 118209782210711)) (lf 4094124061) (lf 122610245099679) (lf 3424597)) (node (lf 1008894837821505680) (lf 98531217785703672605851654) (lf 1080992019110232232) (lf 10200743941)) (node (lf 1044931881915957384) (lf 7449862223) (lf 62129856946257) (lf 11274616849)))) (node (node (node (node (lf 172037) (lf 15704342545) (lf 172037) (lf 172037)) (lf 90673421238059478307651620) (lf 123709085556937) (lf 15168323762)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 104465887019174) (lf 14967070931) (lf 3260687)) (node (lf 10404224882845128286226) (lf 140200551866551) (lf 17248821465) (lf 3424613)) (node (lf 3557105701) (lf 128106595147973) (lf 7584194637) (lf 15436128358))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 22817710148) (lf 2105581)) (node (node (lf 83417800140907063963435012) (lf 126458065109076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 434201) (lf 1843405) (lf 3227943)) (node (lf 10537361557) (lf 13356277955) (lf 196819964190790) (lf 3457393)) (node (lf 56628540137507) (lf 12175256455500821782594) (lf 62129856897071) (lf 12080021511))) (node (node (node (lf 1417373) (lf 131952670539816) (lf 1417373) (lf 1417373)) (lf 7583703081) (lf 122610110881991) (lf 17249067257)) (node (node (lf 47830836371475) (lf 136354072559706) (lf 47830836371475) (lf 47830836371475)) (lf 103916399583387) (lf 69825364418591) (lf 3375433)) (node (lf 10671579287) (lf 112713432342723) (lf 136905372803303) (lf 3416479)) (node (lf 8486322024707362447494) (lf 14027432139) (lf 131407411994799) (lf 15435874311))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 136903762043033) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 139654620758136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107381) (lf 140202699579551) (lf 3408215)) (node (lf 2886000675) (lf 127007486189767) (lf 131407546245291) (lf 12080685108)) (node (lf 102816082665643) (lf 16040730831) (lf 1657386792662171696) (lf 12214255633))))) (node (node (node (node (node (lf 1335429) (lf 13422960712) (lf 1335429) (lf 1335429)) (lf 102816082649251) (lf 16040714439) (lf 141303419347177)) (node (node (lf 401425) (lf 126456051843126) (lf 401425) (lf 401425)) (lf 103366241173668) (lf 136903762026649) (lf 3178761)) (node (lf 119307280507029) (lf 851282596235411612) (lf 9371954918370892693662) (lf 3391835)) (node (lf 11476983971) (lf 127008023109831) (lf 131407411765419) (lf 13422362629))) (node (node (node (lf 1351813) (lf 16644186232) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 14430150867) (lf 17181909224)) (node (node (lf 14161207443) (lf 117661166649416) (lf 14161207443) (lf 14161207443)) (lf 450613) (lf 14698504347) (lf 3211543)) (node (lf 102815008776339) (lf 860289795624386718) (lf 15504007363) (lf 3424615)) (node (lf 99517413499043) (lf 128106595147913) (lf 15906726093) (lf 16643981317))) (node (node (node (lf 7379454313395251101828) (lf 139648178307096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 14295916693) (lf 2089087)) (node (node (lf 99516339658901) (lf 119861129461846) (lf 99516339658901) (lf 99516339658901)) (lf 335897) (lf 1826911) (lf 3440941)) (node (lf 1319069) (lf 15235342531) (lf 128108608643239) (lf 3408249)) (node (lf 127004935774371) (lf 129207314784459) (lf 132507192090855) (lf 12483354682))) (node (node (node (lf 385041) (lf 109963242962996) (lf 385041) (lf 385041)) (lf 797232803100295312) (lf 999917878962176150) (lf 17249018097)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 855787295844221098) (lf 123710025162959) (lf 3162443)) (node (lf 14966841503) (lf 954875284611965060) (lf 128108608430249) (lf 3506559)) (node (lf 128104447402149) (lf 1712333) (lf 9372026984762366017742) (lf 16107233392)))) (node (node (node (node (lf 1597575) (lf 14362484822) (lf 1597575) (lf 1597575)) (lf 837765199746654370) (lf 62128917192783) (lf 8892402629997261095088)) (node (node (lf 1450129) (lf 139650191573046) (lf 1450129) (lf 1450129)) (lf 103366241058964) (lf 136903761928345) (lf 3244301)) (node (lf 7969714099905612644488) (lf 4228309023) (lf 193520556818512) (lf 3408225)) (node (lf 15235113123) (lf 8486466157489704943750) (lf 1071986469458493610) (lf 14362001413))) (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (lf 15906218149) (lf 14698602707) (lf 1040491)) (node (node (lf 1220629) (lf 128656283091016) (lf 1220629) (lf 1220629)) (lf 450601) (lf 1843419) (lf 3391779)) (node (lf 837756402579759250) (lf 1144019320927797406) (lf 1053968771877191842) (lf 3391851)) (node (lf 810742502000967812) (lf 8560262142083443769540) (lf 1080994218401956012) (lf 1187847))) (node (node (node (lf 9887797121271134814212) (lf 109962437656616) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 972894631594852500) (lf 141304358756543)) (node (node (lf 6641530511650192507012) (lf 131955757547606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1531963) (lf 53332690034719) (lf 3350935)) (node (lf 1302559) (lf 1613893) (lf 131407143526599) (lf 3506553)) (node (lf 100617059360931) (lf 129207314768067) (lf 140203907735783) (lf 14228185172))) (node (node (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (lf 12550840499) (lf 119311441764553) (lf 3162371)) (node (node (lf 100615985488019) (lf 136354877866086) (lf 100615985488019) (lf 100615985488019)) (lf 855786745484361882) (lf 140202833862815) (lf 3342673)) (node (lf 6509830169) (lf 56630687883331) (lf 136904835670185) (lf 1187845)) (node (lf 1044931881915957412) (lf 1695823) (lf 9372026984762097385646) (lf 17046757502)))) (node (node (node (node (lf 873787397950718084) (lf 15033573472) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 62128917192777) (lf 1859795)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 105015642841255) (lf 9150593986187708924056) (lf 3162383)) (node (lf 1269787) (lf 69823216672799) (lf 193520556703776) (lf 3514795)) (node (lf 3020202019) (lf 1477220814650114056) (lf 7584194667) (lf 15033171973))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 14698569875) (lf 876603)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 8120623145) (lf 15101239501) (lf 3326245)) (node (lf 1286173) (lf 1597507) (lf 23891312676) (lf 3375473)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 62129856929871) (lf 10201653272))) (node (node (node (lf 1286277) (lf 123156577386536) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 188022327394326) (lf 140754602934462)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 69825498701903) (lf 3342661)) (node (lf 10805829783) (lf 5704851525) (lf 1044962122311188646) (lf 3219847)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 140203907735727) (lf 14630838362))) (node (node (node (lf 1695879) (lf 136351522422836) (lf 1695879) (lf 1695879)) (lf 12282388643) (lf 123709622509721) (lf 3227907)) (node (node (lf 6715326495144419672198) (lf 139653681234026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074925) (lf 140202699612367) (lf 3473749)) (node (lf 1008894837821472912) (lf 118210990497987) (lf 1117024664621220008) (lf 10201636888)) (node (lf 1044931881915941000) (lf 14027448523) (lf 62129856716849) (lf 11275477032)))) (node (node (node (node (lf 303109) (lf 15704662122) (lf 303109) (lf 303109)) (lf 11879686315) (lf 132506252353737) (lf 2039929)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 104465887019158) (lf 14967070923) (lf 3293455)) (node (lf 102815008792731) (lf 140200551866543) (lf 17248821409) (lf 3457381)) (node (lf 3557138469) (lf 119311039013063) (lf 7584194605) (lf 15704342533))) (node (node (node (lf 79790579942186610048679940) (lf 126454038577176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 22817710100) (lf 17248919741)) (node (node (lf 99516071190675) (lf 128657088397396) (lf 99516071190675) (lf 99516071190675)) (lf 991285) (lf 1843357) (lf 3309863)) (node (lf 12684861595) (lf 13624713411) (lf 196819964190758) (lf 3482023)) (node (lf 56628540203047) (lf 12175328513094859710530) (lf 69826572574799) (lf 12080701492))) (node (node (node (lf 1679517) (lf 136350717116456) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 122610110881943) (lf 17249067249)) (node (node (lf 47832446984211) (lf 139652607492186) (lf 47832446984211) (lf 47832446984211)) (lf 105015911276715) (lf 123710025195735) (lf 3408201)) (node (lf 12819095707) (lf 117111478853827) (lf 132506789404873) (lf 3359103)) (node (lf 8486322024707295297670) (lf 13758980293) (lf 140203773485263) (lf 15436144742))) (node (node (node (lf 927837191354318982) (lf 116560447045686) (lf 927837191354318982) (lf 927837191354318982)) (lf 6863008549520194945170) (lf 136904298930389) (lf 3482023)) (node (lf 1253401) (lf 12685107373) (lf 9371954918371161194702) (lf 3424599)) (node (lf 1306066984232058915) (lf 127008023060679) (lf 130307900334283) (lf 12214255621)) (node (lf 129204361732267) (lf 13893198023) (lf 1657386792661942320) (lf 12215001142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f4097806d00c5 0x18a47fc025013a 0x218a480c12f000a 0xa1c481c2b3057e) (w 0x241e164884a920b 0x155a484c0cb0515 0x3b4234490b839a 0x243e0e38556921b)) (q (w 0x24462188433002d 0x244e23683690a81 0x24561a1833f0b15 0x1aa48bc6391131) (w 0x1d5c34c49198d32 0x246e001806b0ce6 0x21ba48ec1bd037e 0xf241a6491f850e))) (q (q (w 0x248e1bf84649243 0x18a485c6191215 0x14f2492c5a90b4e 0x1d4c37649278e46) (w 0x1882494c4190dce 0x24b6342892b8e8a 0x197432a492f8df6 0x24ce15988e69263)) (q (w 0x197432949358cba 0x24e615988e7126f 0x19bc49dc7530d15 0x24fe001893d809e) (w 0x5a4a0c2bf10dd 0x16424a1c52b0a5a 0xa4a2c52b079e 0x16cc29f466f8cde)))) (q (q (q (w 0x13c33a868c928f 0x1fa4a5c6991293 0x23a44a6c5e10bbe 0x4b409388d50c62) (w 0x163c295852d002e 0x205c3ed87990b22 0xbfc1e38062929f 0x205c3cc863111aa)) (q (w 0x254e15f88e692a3 0x197432b49558cba 0xbfc1f0806292af 0x253c40b8799027e) (w 0x2354092892492b3 0x100c474894f0c62 0x1e6412a807f0bbe 0x253e0af88170fb6))) (q (q (w 0x1fc318831f11d1 0x1f6c1e783cb11aa 0x504098495b902e 0x8bc128819092bb) (w 0x4941e6806300fe 0xf8c4ad801712ba 0x57c4a7858d0b26 0x1f6c4a1881705ce)) (q (w 0x24944a2495f8f32 0x258640b8799024a 0x18c40b0895711d1 0x5c4b088d512ba) (w 0x1f6c4af827b05c2 0xab4437495f8f32 0x258e13a826f110a 0x257c473832105ce))))) (q (q (q (q (w 0x259646a863111d2 0xb9c4a7895b0b25 0x1e643ed894312c6 0x258e4b2895f11ce) (w 0xc744b2c2b31109 0x5c13d82e712cf 0x235431888e912c6 0x257c47387990fb6)) (q (w 0x253c492858c92bf 0x258400b827b05ce 0x1e644a1895f024a 0x19124a7c8170fb6) (w 0xc744928885126a 0x2354173863111d2 0x253c096827d0246 0x25624a7c8170f32))) (q (q (w 0x4fc40b8799124a 0xf8c031494f929e 0x25662c685930462 0x257e2c884b51249) (w 0x5a4a8c30112a1 0xbb44b0c27b04fa 0x23544af83cf12a2 0x205c3ed87990c62)) (q (w 0xbfc031495f929e 0x1e641e289638602 0xc044924969902e 0x5c4b4859112d7) (w 0xbac177827b04fa 0x205c3ed87990642 0x25a64af88e9129e 0x25342c6879912d5)))) (q (q (q (w 0x205c4af88e912d2 0x256c00b496d8fb6 0xbb4175827b04fa 0x25a44a6859312da) (w 0x1f6c3cc895f11d2 0x258a4adc94f102e 0xc8418f807f0786 0x1f6c3cc895111d2)) (q (w 0x186417682ef102e 0x163a4a8c94f12b6 0x1e64190894d12d6 0xbb417788170fb6) (w 0x25444a7895b0c32 0x257e259806292a3 0x18c446a830105fe 0x1864176895111d2))) (q (q (w 0x205c3cc894f12b6 0x10dc21a8016929f 0x2354180895e92a3 0x81440b87990c62) (w 0x67c49e495b929e 0x1a14493493d8006 0x25a634286f092c7 0xd5c493896d887a)) (q (w 0xa7c442492786da 0x10fa4b8c2a712df 0x1bcc21f4973816a 0x5944b849758cf6) (w 0x25344aa865712e3 0x205c3ed86170b16 0x149430e495590de 0x18742c2865492ef)))))) (q (q (q (q (q (w 0x21bc4aa89530cba 0x205c3cc82fd12d6 0x23a44a782d705b6 0x12d4031495392b6) (w 0x1e644adc4b312ab 0xb7c30e4979902e 0x25ee2c5863d0caa 0x1604322864f05d1)) (q (w 0x192c322497d8c32 0xa9c437464b8afa 0x25fe13a826f110a 0x192c4bd498185d2) (w 0x235431888e912fa 0x254c4a7820512f2 0x25e62c0861c8c97 0x23a44a683211301))) (q (q (w 0x192c25588d50c62 0x25ee3ed881712a6 0x197432d896711cd 0x235431888e90c8a) (w 0x25ec4a9864b0956 0x259c31e865292cf 0x12ac46a863111d2 0x25ba325c97b0c96)) (q (w 0x28c32e88e70566 0x1f6c2c589430c8a 0xb8c49282e512a6 0x253c40b87990282) (w 0x259c2c2861c92cf 0x259e4a7864b05ca 0x18c446a812512bd 0x1e64325896711d2)))) (q (q (q (w 0x192e4a78205102e 0x17ec059859f009d 0x1bb433984190006 0x1a6433886750d16) (w 0x6f40df806b0d2e 0xdb41b882a5110a 0x10fc29f853d0366 0x22ec39186f30e76)) (q (w 0xf54342867b0cfa 0x1d1c3a483370856 0x188400b80630e8a 0x239c055811f02ba) (w 0x2394470865d05d2 0x1764322814f0642 0x16c42be894d0b92 0x205c40a87d90f2e))) (q (q (w 0x232430d8953040a 0x235431888e91222 0x253c106864b12a2 0x257220cc7990fb6) (w 0x205c49280ab023e 0x254430b84190b16 0x1f6c4a7820d0c96 0x25a437d457d8f32)) (q (w 0x253622a843f0ddb 0x20f44afc0db0172 0x25a6247862892cf 0x215a4b7c3570879) (w 0x25bc455856f055e 0x25ee38f867f0dee 0x15bc437819d10ad 0xd5c0c988ab051a))))) (q (q (q (q (w 0x189c4bd85330a6a 0x22ec49a814b1266 0x21ba4bec61b0856 0x215c0d5819d051a) (w 0x189c4bd856f0a6a 0x19fc38f497b8f32 0x22ec4bd89329303 0x18c44748595126a)) (q (w 0x19fc37b896e9267 0xd5c299897b8e3e 0x22ec49988ab1307 0x25f400b80a1085a) (w 0x15f4174831d110a 0x10642c58595124a 0x254446a863111d2 0x254c32586170c36))) (q (q (w 0x81440b87db0f32 0x1fa20cc94f041a 0x1974473457d8802 0x1bcc33d87470c42) (w 0x194c190857c8c97 0x18c4474864b0caa 0xf8403184b511aa 0x81440b87db0f32)) (q (w 0x253c20c85870416 0x67c12d821c8afb 0x1a2c027859f05ee 0x126c08e86ab0ce2) (w 0x1a1433d87050d8a 0x2d41ac87450e8e 0x10fc21e8621029e 0x239c472886f00fe)))) (q (q (q (w 0x197c13784c70802 0x1954174865b0cba 0xb3c3ed88150f2e 0x161c1dd820b03f2) (w 0x12d446a81370afa 0x1e641f080630282 0x253c20c8205102e 0x22142008938823b)) (q (w 0x474190831d00fe 0x161c10588170fb6 0x196a08ec94f0832 0xb5c16d858712e2) (w 0xf0c03f82fd10de 0x1e6408e830100c6 0x253c1058419040a 0x255208ec8170fb6))) (q (q (w 0x1e6431888d5078e 0x10644a78205102e 0xeee216861c826f 0x1e641f084c300c5) (w 0x10644a78205102e 0x4dc08e88e88833 0x10fa08ec4191176 0x10660568137815e)) (q (w 0x1ca22bec56f0c4d 0x37c48e45878e7e 0xa9c48f464b81c2 0x1d1a355c645045e) (w 0x1aaa362c71b0eba 0x18c31788e9126a 0x12cc40b8799096a 0x194a355c63511aa))))))) (q (q (q (q (q (q (w 0x1e5e2ea87058cbe 0x221248fc5290c39 0x18bc474831d0d56 0x1e6425a806305fe) (w 0x18d446a84b3102e 0x24a2355c11d11c6 0x17ec1eb83bd06ae 0x1c6c39d857b0a66)) (q (w 0x1a1433d867d0e5a 0x165c3a287470e92 0x239432d85b10c42 0x191432e865f11ce) (w 0x5c03f833707de 0x804095812d0942 0xba40fc822503fa 0x1f6c40a86ab05ce))) (q (q (w 0x12c445d862f11d2 0x1e6425a806305fe 0x18d446a84b3102e 0x4764bf811d11c6) (w 0xf5e190831f00fd 0x2212355c1fd05d5 0x16cc470472d854e 0x24ce10382ee9253)) (q (w 0x194a49ac529002d 0x95403f49398cc6 0x71c2b28556929f 0x2556106859292a7) (w 0x25c62f2840700fd 0x119a4a7c407129d 0x18a24bec42708e2 0x2616332897f891a)))) (q (q (q (w 0x18a4c3c3570a6d 0x1d84391498987d6 0x263613682a09317 0x11a24c7c5cf0c25) (w 0x1b6a4c8c42708de 0x264e34d86db8e86 0x265637f874b0ec5 0xdc422983f50a79)) (q (w 0x265e34086e487eb 0x1b2a4ccc71b0a6d 0x1d0c35e46cb8d0a 0x9e413b80169337) (w 0x1b8c39f874c933b 0x1d1c33d8998933f 0x2686279846c9333 0x268e29e898b0e89))) (q (q (w 0x1bca4d2c7610ebd 0x26a636f89a78eba 0x1c7c4d5c73f0ded 0x1be24d7c441135b) (w 0x175c03f46818d02 0xf3c25546f989fa 0x26ce27a846c9363 0x11024dac42708d1)) (q (w 0xe2a4dbc021003a 0x10c41fc86250742 0x13a4291846708d6 0x18a21d0c4750cca) (w 0x173c32a43f988e2 0x13c41e684aa9373 0x26f6136829e9377 0xcba4dfc2fd05d1))))) (q (q (q (q (w 0x15bc31549c182ce 0x271633e87489387 0x1c324e3c5690c49 0x16b403149c99316) (w 0x27363ae871a9397 0xda429e49cf8dbe 0x274e2ae862493a3 0x145c4eac67d0e21)) (q (w 0x1fa4ecc6f513af 0x1be432b49db84a2 0x269438646f98caa 0x277e496875e93bb) (w 0x194a4f0c37f0aa5 0x279627d89e38bc6 0x279e13a831d05d1 0x14fa4f4c1cd0aa9))) (q (q (w 0xdb42a049eb8b72 0x27be2dc853c93db 0x14da4e5c5ab1395 0x261a4f8c021003e) (w 0x4b417749f3935e 0x27de19e838a93eb 0x1bcc4fcc75d0e1d 0x27664ec844293f7)) (q (w 0x27c24fec12d0955 0x14524ffc67f0e3e 0xdb429e4a01882e 0x28164c587189407) (w 0x105c37a89d50a1d 0x28263b086fa940f 0x27fe4db89ff0ded 0x114a505c74b0dfd)))) (q (q (q (w 0x172449c4a0d932a 0x284623e862a941f 0x1a14509c6fb08a5 0x15040d982a0942b) (w 0x19fc38f8536942f 0x269c3a34a198dee 0x287626485109437 0x1b8a50fc1d30541)) (q (w 0x27143104a218e7e 0x1b8c4d584409447 0x19ec3a386209357 0x289e0e282a0944b) (w 0x26d2362c6c50c41 0xdf42a949b588e6 0x28c25a812e9453 0x28ae21784ab08da))) (q (q (w 0x28b646984711189 0xdc01d846d0fa5 0x205c23a8522945f 0x28c60468091101e) (w 0xd92519c5d30c25 0x12244644a3587d6 0x11d44534a3788f2 0x18a51bca371156)) (q (w 0x28ee1f68a39897e 0x155251ec3e107a1 0x7d251fc5d303a2 0x29407b4a41839a) (w 0x191426189ca9487 0x291e0c0828a948b 0x292619f83df06c9 0x28f2373c7530dcd)))))) (q (q (q (q (q (w 0x292e30e83490946 0x10f24ddc42f1375 0x293e2998a4d935a 0x208a528c3b3100d) (w 0xdb42294a538c2a 0x19be338866e94ab 0x14ca52bc9af0a65 0xb343fb4a5986ae)) (q (w 0x2e421f4a5b8ace 0x297e24787f314bb 0x206a530c62f1055 0x165c41185cf0a7a) (w 0x29960ce898694c7 0x200a533c68b009d 0x165c52c4a698c6e 0x23c32f898e94d7))) (q (q (w 0x165429a498f8122 0x29be0d9853e94db 0x23c045856d03ed 0x22c2b581f694e3) (w 0x24243f94a73811e 0xa5c15f82cb0ff6 0xacc3ff4a758caa 0x170c4158a7514ef)) (q (w 0x1c8a53ac81f0b62 0x29d429f892d925a 0x29cc41381ed0366 0x29c440383571016) (w 0x64c047808b0a66 0x2e42204a718e36 0x29d621e880a94e7 0x29e625886351025)))) (q (q (q (w 0x29c429886f314ea 0x197c4154a71903e 0x29c640f8a710c5e 0x23c045856f03ed) (w 0x17ec4b1873694eb 0x205c1b6841714f7 0x202c238847f101e 0x29d653a880706ae)) (q (w 0x29f629f81b303d9 0x18843a286850e46 0x22c2998a75104e 0x16cc38d8193011e) (w 0x207c53888230b2e 0x29d64c78a6094e3 0x36c22b4a7f903e 0x206c2b08a7e9503))) (q (q (w 0x22c0fb4a7f94e2 0x1ae2541c193011e 0x1fca49dc04f1276 0x202c2408a858572) (w 0x2a0c2b3880714b2 0x1206298881b0e36 0x152c32d83090529 0x23c04581ed03ee)) (q (w 0x115426384d31056 0x1aa14ac80f102e 0x32c248494b9296 0x7dc08687fb0ace) (w 0x35c06d87f3055a 0x23c046808b052a 0x1bec364861f0326 0x203c31087450d0a))))) (q (q (q (q (w 0x13541878152852b 0x1ac0b680df0232 0x19cc34d804f0006 0x19c433a86790d16) (w 0x70c35c86bb0d7a 0x17ec10b82390b6e 0xd541a884170c02 0x5ec0f88567100e)) (q (w 0x20440782950366 0x1ebc3b7808f0116 0x14c440d81e10326 0x1cec3a286850d5a) (w 0x205c31087490cfa 0x11cc54241198902 0x159c4038a591016 0x64c047808b03ee))) (q (q (w 0x54e298881b0e36 0x4620e1c7570ce5 0x7340f6411982a6 0x29fc41181190ffe) (w 0x64c40f808f0116 0x208a08cca711036 0x54e2b085330b2e 0x208a0f8c5970a65)) (q (w 0x1c6c0a981f114ea 0x29c440d8119103e 0x201c1ab880a8233 0x7da0a9c47908e2) (w 0x206c08c88270aca 0x64c047808b14e2 0x20ac18e88028233 0x29a211cc62f0c6e)))) (q (q (q (w 0xbf4534429584de 0x207c187c295050e 0x1fdc0ce87fb0326 0x15744c741198232) (w 0x16542cb8a5286a3 0xa2a240c091011e 0x199c3134531815e 0x14ca339c55d0ce3)) (q (w 0x5a2ccc59906b2 0x150233ac27104e6 0x289408c46798372 0x1ae620b86008d5b) (w 0xa1a35dc4170bf5 0x251c40d46bd84da 0x6cc2b585651046 0x23c04581ed03ee))) (q (q (w 0x67418787fa8d93 0x1ab441386c90fee 0x64c08c867b0e4a 0x112c06a4119903e) (w 0x1dcc31b880305fa 0x1b4a187c81f00a2 0x3fc18746838d06 0x1b2632f8644861f)) (q (w 0x1312369c3d30955 0x298440f4a258896 0x19fc38f853494a7 0x2892538c43f0dee) (w 0x156a512c05500a2 0xd442974a7583a6 0x4c05082730c3a 0x112c06a80d10022)))))))) (q (q (q (q (q (q (q (w 0x1dcc32e86450b5e 0xd4602a805300a2 0x294c1a882cb104d 0x14d2187c30f01fe) (w 0x280c40d43518d8a 0x18844ba874694ff 0x112c057880b12eb 0x1b144c34a83904e)) (q (w 0x2a161ab89f28d8b 0x202c541848f100e 0x2bc18787f30896 0x199c240430f8232) (w 0x131c2d886529507 0x1bec39184530a7a 0x114a543c36d0cc6 0x204c33f84c90e02))) (q (q (w 0x16c453184b10e52 0x1c6429a85950c22 0x206c1b68a870d0a 0x23c33186270aba) (w 0x205c08c881f0122 0x298e40f8a6108fe 0x2a144058a79103d 0x29c253cc8070232)) (q (w 0x202c08c881f0902 0x294c32e8a790906 0x208c2cb8a708903 0x120c40584810ad2) (w 0x120608c881f14f2 0x12740d581850c39 0x1fec32982950516 0x158c2b78a5f0bd6)))) (q (q (q (w 0x10f42628357100e 0x14c02887730876 0x207c038806f00aa 0x19fc37b8623061e) (w 0x1324287430f8e3e 0x204c542c41714f3 0x202c24184b1100e 0x19ec387850b061e)) (q (w 0x202a187c8230e36 0x122423f880712de 0x19fc37b830f102e 0x2a1c40d430f8e3e) (w 0xc3c2b4855d100e 0x202a187c7190d0a 0x15a4403898714c6 0xc3c29a85971046))) (q (q (w 0x207c5308119103e 0x19fe12e85fc861f 0x298e2cb8a831045 0xd0c3fd82950c39) (w 0x1fcc1b283410172 0x120c24783b31016 0x14f41b4836d100e 0x263c309881b0b62)) (q (w 0x22c02a87730cc6 0x294c2408091011e 0x14d438c86850e46 0x207c08c830f14c6) (w 0x17242d08610852b 0x162a1a0c091011e 0x1bec22a44819496 0x36c525c685131f))))) (q (q (q (q (w 0x18a44134a638de2 0x452544c2cb1507 0x263a545c08d0116 0x1bc4089868501ae) (w 0x22c54580af087e 0x263e405880f011a 0x4c2545c0db08a9 0x1b40288a8d8156)) (q (w 0x1d344c08a58951f 0x18e44014a918b2e 0x263c54487f29527 0x1c42848661098e) (w 0x144262851900da 0x1fca4c7c49d00aa 0x2a564138a898596 0x253254bca090e89))) (q (q (w 0x2a6606b880f015e 0x1b43d9811501f1 0xe3a54dc08d0116 0x1ecc1dc83b114b6) (w 0x296e048808b00e2 0x1fcc52d8357100d 0xd3c54d801301ca 0x296c08a80fa94b7)) (q (w 0x1bec34286f1087a 0x22c03687b308aa 0x296e06b880f011a 0x131c28d8a991506) (w 0x2bc52d4a839016 0x296e40780d7129a 0x209c54cc65d0c51 0x1b4541850714b6)))) (q (q (q (w 0x296e40584c700e2 0x1c3c541c16f0a21 0x2e421f86f30cf6 0x2a7638685109537) (w 0x5bc22a86fb0d0a 0x12bc2844a9f81b6 0x197428345098a0e 0x1c403686290a36)) (q (w 0x27564ea87488a37 0x22c16581130fe5 0x146c4138a5b011a 0x24d228cc5190a37) (w 0x24d63d987730a4e 0x10fc06b80af0219 0x19ec37d86f308aa 0x296e3a287470d0a))) (q (q (w 0x1254310808d0116 0x2a86405880f0c3e 0x1dcc1c783650765 0x22c03887b300aa) (w 0xd0c1d94aa38122 0x2440458aa3068e 0x114c376843c9547 0x2a961b683570ddb)) (q (w 0x2a9e2b782c70fed 0x201c2478aa30fe6 0x206c405880f154a 0x2aa618786269547) (w 0x209c32e8aa312ee 0x2a8630e880f1542 0x2aae00880130a5d 0x146428d84c71541)))))) (q (q (q (q (q (w 0x298c52f4aa1931e 0x9e43fd87ff155b 0xb7c1074aaf84e6 0x1bc02986550b26) (w 0x2abc00b4ab18c32 0x123c1d5834d0fe6 0x206c55288070746 0x1dcc1878ab10bb2)) (q (w 0x189c30c880f0f66 0x2ab42494aaf8cba 0x1ffc07e810d0fe6 0x9c413b80d30ff6) (w 0x1443b98aaf0022 0x234045806d0f66 0x1ffa556c80b101e 0xafc3fd4aaf855a))) (q (q (w 0x9b453b4ab1904e 0x2a8455688271562 0x127c28d898f098e 0x1b403885190a02) (w 0x1426038806d0a12 0x162a28cc0ed0225 0x16842f8451b8a4a 0x263e3a587268be3)) (q (w 0x18c44094aa18ec6 0x2ab6415850909be 0x14fa558c4170a1d 0x15bc3fb8ab38372) (w 0x2ade23c862a956b 0xdfc2b18479076d 0x188255cc0910116 0x18724eacab113aa)))) (q (q (q (w 0x14941bf834d12c2 0x1aa55dc7b30ee6 0xc5c19c83731326 0x192429f853d047e) (w 0x103c55d881b0b72 0x1c4421e850f069e 0x19f4391875f0de6 0x1d1c3a486850cf6)) (q (w 0x11443d780810e8a 0x18cc401862f103e 0xc5e31089d5100e 0x14f44c9c98b0de1) (w 0x250c05680af087e 0x118c1bb89610c3a 0x2aee3d9877306d2 0xd3c55a89930879))) (q (q (w 0x22c55d83b1076e 0x2ae440d84790122 0x2ad62ca85329327 0x2ae440d85b91325) (w 0x200c317881f1016 0x25ba4c9c82b0c66 0x1c3c55dc67b0de6 0x201c55fcab1157b)) (q (w 0x131c18b88271326 0x83a18bc82b1016 0x14ac2c9861d04ea 0x264e0378053002a) (w 0x200c560c275053d 0x1d8c32486330612 0x118c29e87270cfa 0x264c1b283b106d2))))) (q (q (q (q (w 0x17bc2dc862f103e 0x1dcc23c8ab91036 0x22c038806f00aa 0x20ac2f984c70122) (w 0x9d422f82a48cfb 0xc241b488030762 0x14f40d983650c66 0x16e429f89930c92)) (q (w 0x1543b9881b0bde 0x244045807100de 0x1c9e2f9882b098e 0x9d44c9c6331005) (w 0x20ac39385250c3a 0x1c8c3af862f103e 0x209c31087450d0a 0x202c55f88070cfa))) (q (q (w 0x128418b87ff098e 0x144262842f093e 0x1424556881700aa 0x18f430743179056) (w 0x19f6048808f0c26 0x200c3ff827505d1 0x192431983090622 0x199c41389df0e4f)) (q (w 0x19f42d886150c82 0x277e2d08091011e 0x19ec07386f30831 0x188416587470fe6) (w 0x162c41386191286 0x1ecc3b986050cce 0x18a220cc9df0b42 0x5bc3f9867b88fa)))) (q (q (q (w 0x1d1431088270a22 0x161417749df8e1a 0x200c3ff82750c3a 0x1924184830d0622) (w 0x16c44ef86850ebe 0x23c04885a10c22 0xc5c4118a530832 0x1314217849f0942)) (q (w 0x1444158aad102e 0x142440584c700aa 0x13a427984c4862f 0x1540288509062e) (w 0xd0431a881e862f 0x13cc409865f0833 0x1a160ce85348a13 0x26d24efcaab0c39))) (q (q (w 0x11cc08949b581da 0xb2c3ff87f301da 0x2ab6046808b0566 0xfe255cc0c50519) (w 0x14b44aa4ac38cba 0x2b162d9853c92ab 0x118c563c44d0761 0x2340458113022a)) (q (w 0x2a2418b846f0122 0x2b0c41389d5100e 0x13a440b8317098e 0x1412237c5091046) (w 0x1c403684b10972 0x452237c46f062e 0x9bc17445098196 0x1cde3b087369587))))))) (q (q (q (q (q (q (w 0x1b425884b90a01 0xc5e237831700e2 0x1152237ca090e19 0x10a430e4ac981ae) (w 0x2b1e563810e8853 0x17aa565c5850421 0x1ecc3b989351286 0x12aa566c07100de)) (q (w 0x186c1e7894505ca 0x1fec13a8aae959f 0x1872557c82704de 0x2b36252812d159a) (w 0x2a3c0088acb0c39 0xb9c1748acd0262 0x14c028865b155e 0x190418b806f00da))) (q (q (w 0x2abe2cb8534951f 0x197c54746ad8d5a 0xec44034a8f8cba 0x4c09686d29597) (w 0x1c5638b8714959b 0x1ffc23982b10fe5 0xacc4134ad1863a 0x1ffc56880fb090e)) (q (w 0x3ee03687b3063a 0x3ec547ca8f0cad 0x5bc4eb40fb862e 0x3ee07d8a9293af) (w 0x3ec568c6311055 0x1c442648a8281f7 0x145a541c7490e96 0x14f2569c41702de)))) (q (q (q (w 0x114c380873f0e52 0x206c56bc36d15ab 0x189c2ec830e95b3 0x194c2d88ad90cba) (w 0x203c24188070cba 0x203c2648ad108e2 0xc5c544882708e2 0x289407d810d102e)) (q (w 0x22c0288055098a 0x43207dc813011a 0x296c310430f81ae 0x12e440582cb0fe6) (w 0x289607d808d0116 0x1aa4d1c9a30c41 0x1ab440f469b8d36 0x188455d87468d5b))) (q (q (w 0x195c18e8a9294b7 0x136c41582b30ffe 0x3ec28e8317144a 0x5421c4a259026) (w 0x46455744398022 0x173c2ec8823103e 0x2b4432985b114fe 0x1d8439f87230e3e)) (q (w 0xd5c21e86f10dee 0x11fc244880b100e 0x204c18b8a25104e 0x2a52512c0fb0a3a) (w 0x28944078a3108ee 0xc5c07d850b0a3a 0x1476213846481f7 0x148a512c2730c39))))) (q (q (q (q (w 0x286c21e45238cc2 0x25841074a1b8c42 0x29fe39f873c9463 0x2a4e409865d15a1) (w 0x1c433e85f10c29 0x17c6048808f00de 0x2a4e07d8a930c51 0xd1c54ac27f0c39)) (q (w 0x2aee1c58013002a 0x2b66409865f15a1 0x2b6431884191055 0x161c38044199026) (w 0x197c2e7865295b3 0x2a4c556882695b7 0xda406b8ac6955b 0x1d8437d845308aa))) (q (q (w 0x2a0c40387450fe6 0x203c26489d50c42 0x209c20c8823155a 0x22c25c88171526) (w 0x3ec4098091011a 0x13142918ad08833 0x15440980fb0832 0xc5c048808d00a2)) (q (w 0x2a240768a7681f7 0xc5c07d842f08ce 0x148e05182e88833 0x2a0e20b83570729) (w 0xd5c2214a93900e 0x2b1e2ec8652955b 0x9dc51583cf002d 0x10bc23680f304ea)))) (q (q (q (w 0x207a56ec61d15a3 0x9d456888030c6e 0x11b407989350c3a 0x1dcc3d9849706fe) (w 0x187c217831700da 0x24d607d84af0832 0x14413a8279025d 0x1ecc4ce4adf80da)) (q (w 0x267c1ca499d8ee6 0xda4570c3570c42 0x3b4403846d082e 0x10bc18b893508f6) (w 0x12bc40b880b0832 0x118450b493581f6 0x285e30c881b06d2 0x11b407989430d59))) (q (q (w 0x285e3b987b3142e 0x2b72571c99d0c39 0x10bc03687730f66 0x187413a8a6895bb) (w 0x1ca450b8add103e 0x1d7438d874d0e7e 0x106449a86210e8e 0x29a618b80fb085e)) (q (w 0x2b76403841715c1 0x29a4571836906ee 0x1cfc38d8729142e 0x18843a3874d0eba) (w 0x10642178317126a 0x3ec25788171016 0x6e40fa87f6926b 0x22c2a081b3142f)))))) (q (q (q (q (q (w 0xe2c1d187ff011e 0x206c1b487b300e2 0x29a41bb8a9294d3 0x1d3439f86e30e52) (w 0x205c40584190c42 0xda449a80fb095e 0x144054812e8dc7 0xdfc56e4a6980da)) (q (w 0x205c40583690dc6 0x1fea371c0fb095e 0x5c1388a93855a 0x1ab256ec7730f66) (w 0x1b456e8a2b079e 0x1ffc217846d014a 0x2a3e18b8a8e95bb 0x1c6c56e826f1525))) (q (q (w 0x106431087470eba 0xc5c07d89350ffe 0x3ec21786e30c3a 0x12ac2c482ee8dc7) (w 0x200c40f8943025a 0x1dcc3d986330c5e 0x27445154a938c32 0x1ab429285831036)) (q (w 0x20ac32d8a8f0b62 0x10bc18b806d1526 0x1ca43a3875d0e36 0x1b8c310874d0e7e) (w 0xbb256ec41901f6 0x160c2c486530c82 0x1b405184ab064e 0x186407d831700de)))) (q (q (q (w 0x2b863b987b31286 0xe2c2a083a3142d 0x1c4570846d06d2 0x10bc18b808f0116) (w 0x206c29587ff01f6 0x1ecc037852503be 0x1bc036832f0a5a 0x18843a6873f0e52)) (q (w 0x2b7420c89350dc6 0x1d1c3ae871b0d5a 0x3ec25884190c42 0x4c05186d28833) (w 0x203c0768a888dc7 0x187456f84aa926b 0x11ec1c58347068a 0xc5c3d980711512))) (q (q (w 0x19f250bc0fb085e 0x18742a2c5450a9e 0x119c50b8385133a 0x10bc18b893508da) (w 0x3ec40784191046 0x16340c6820e8833 0x12ac1e985a10b8e 0x151430e896114d2)) (q (w 0x1ecc0388055070a 0xc5c03780530ee6 0x28c22a2c0fb085e 0x162c2c683cf031a) (w 0xda44d1467d8c3a 0x106620c8a76926b 0x12aa50bc74b0dc1 0xd142554a318b12))))) (q (q (q (q (w 0x9c447f801714ef 0x290c08a80d304de 0x2a4c30e40a5814a 0x1ecc02a832f014a) (w 0x1b402980510ee6 0x12c4046808b00de 0x203c217846508ce 0x296415831701f6)) (q (w 0x23fe56f8a771339 0x23fc30e894314a5 0x119c05280f308ca 0x203c18b80fb085e) (w 0x209c54c87730f66 0x18cc41540a58832 0xe544eb86e094ef 0x1514411841702a6))) (q (q (w 0x1ecc03883450716 0x11f43f984af102e 0xda40528479100e 0x3ec4078419104e) (w 0x25142d085ee8dc3 0x2a3c1c28a530b26 0x29a417082e512c2 0x1c430e86e10956)) (q (w 0xc5c03787730f66 0xb9607d880f085e 0xe54370c9cf0a65 0x207c20b81530b2e) (w 0xe2c2a285251046 0x1c41b482e5068e 0x3ec25788170f66 0x209c0528479100e)))) (q (q (q (w 0xa22172c80f0832 0x110c05c87fb05fa 0x14dc38f873f0dee 0x151651581530232) (w 0x15437183d301a2 0x1b4028877300e2 0x186423e87f31016 0x1fea38fc42f08da)) (q (w 0x261c0c9828b0556 0x26c3ff8153149a 0x1dcc3d9894301e6 0x11f43f984b11016) (w 0x18640528479100e 0x106441382e508da 0xc5c07d880f085e 0x3441a5854492c3))) (q (q (w 0x18644b086e30e3e 0x1443b9807100aa 0x1fcc258880b00da 0xb9423680a508fa) (w 0x106441380fb085e 0x14da2a2c80f062e 0x2b4408c8153135e 0x9b43fd80b90ee6)) (q (w 0xb94236806d1486 0x151430e87b3062e 0x29423e87f3085e 0x202c4078419104e) (w 0x1872052c0fb0962 0x2aa4052415392a2 0x106632e8a6085cb 0x1c72172c81f05ca))))))))) (q (q (q (q (q (q (q (q (w 0x106431245458e96 0x1c7613a861c8833 0xb961728419103d 0x202a38fc9ad0a65) (w 0x201c2cb84b11306 0xb942ae85631046 0x2ac2172c0fb103e 0x203e411882b09a6)) (q (w 0x203c4b0c65d158d 0x10f4379875d0e1e 0x12c440b880b06ae 0x29407d8317095e) (w 0x158c403855d05ca 0x273e3a586f4935b 0x19d24ebc4af01f5 0x115a33ac7730f66))) (q (q (w 0x1bc406d87610df6 0x123c52f83690fe6 0x24404583b90766 0x1bcc4fc880e949b) (w 0x154c21e85c70bb2 0x2934403838906ae 0x26743ff86750ff6 0x1ecc038805506ca)) (q (w 0x202c29284510ee6 0x2b3c31e86268b8f 0x171c1e784ab14d2 0x149405283170c3a) (w 0x275c40b89ad05ca 0xbb22e3c0fb0962 0x19d610685910c86 0x114c558836914a1)))) (q (q (q (w 0x1d2c3b086ff0e1a 0x24404587630ebe 0x19d453b8802933b 0x1ecc4a884a3094a) (w 0x14942e3861b0ee6 0xc5c4b082e501f6 0x9d415242e585ca 0x19d6251861c8b8f)) (q (w 0x16c42dc86531055 0x2586136828892a3 0x22c1b4836d1595 0x97430049ad8122) (w 0xd5c4b68a8693af 0x206c20c8569100e 0x12c440580a505ca 0x201a20cc81f01f6))) (q (q (w 0x17c42698569154a 0x205c172881b1056 0x202c33380a5095e 0x10622f8c0fb0962) (w 0x199c2f88341052a 0x24dc5304295814a 0x1bc038881f0bd6 0x35c08687f28833)) (q (w 0x115428880af0202 0x1bd437f870d087e 0x1d8c3af874b0ec2 0x25e22f8c08d0116) (w 0xba432282e7094a 0x200c3ff82fd04ea 0x192431983090622 0x134c41185b90be2))))) (q (q (q (q (w 0x20ac14a84af102e 0x206c07d84b11016 0x18722f8c0a505ca 0x190c3938aa3094a) (w 0x29426984b108a2 0x16e407d84af102e 0xb9440d82951046 0x2a8c240496d9056)) (q (w 0xc443ff827512da 0x208c2dc84510c92 0x1c403785ef09a6 0x205c14a84191056) (w 0x3ec2588317095e 0x120605282e51036 0x1c3452f880f100d 0x1d7c3a587610dea))) (q (q (w 0x12044c9480f8ec6 0x20ac2f887fb101e 0x12bc40b82950832 0x3ec258880b062e) (w 0x250a240c0a505ca 0x129c401858b025a 0x1dcc3d987270c66 0x12bc40b80a509a6)) (q (w 0xa5441185b901f6 0x1fca2f8c2e51036 0x123c22a85110202 0x1bd437f870d0886) (w 0x1d841a7891506c2 0x1d8c3af899d0e96 0x190431e86230be2 0x20ac2f784d30902)))) (q (q (q (w 0x1bc3b9807100aa 0x202c14a84191046 0x3ec25788170962 0xd8618b80a505ca) (w 0x14d220ccaa70c4d 0x10643f944818b3e 0xdb420cc807091e 0x2544052865d0a7a)) (q (w 0x197418b82e51036 0x17c614a882306c2 0x1bcc21e83570831 0x202c2f887250eba) (w 0xd8432e80fb0962 0x10664d4843c86c3 0xdb42f8c357072a 0x18f431446f5882e))) (q (q (w 0x18bc1b2881f122a 0x134c2dc8ad5135a 0x15454c882b0bde 0x205c037877300e2) (w 0x29407d84b1095e 0x208c172881b06c2 0x26b45094055852a 0x286c3a2834f0ec2)) (q (w 0xa9214ac4d30c42 0x23fc09782e5863a 0x10d41a287ff0956 0x6cc06b864b0026) (w 0xfd42a08457071e 0x201c39486fb0762 0xd4c39f8761135a 0x1d343a2834f06ae)))))) (q (q (q (q (q (w 0x1dbc03886211436 0x20403680510f66 0x11443d780910116 0x35c22b40518a76) (w 0xa54028882a80db 0x286421e40519016 0xa56187845480e3 0x2bc046808b09a6)) (q (w 0x234045830e86c3 0x96c300430f815e 0x14340b6804f0b3e 0x196a37fc0810ede) (w 0x86610c83350612 0x7b43ff82990515 0x2ec3fd82b3021a 0x14d40c98219009e))) (q (q (w 0x1bfc28b85f50bee 0x1ac34c87570d1a 0x2043b785b10b7a 0x1ebc047808d0116) (w 0x1cf43a3875d0e36 0x1c44368874d0e7e 0x2bc31087490e96 0x6944a181528433)) (q (w 0x4340f6826d01ca 0x2cc3fd891d0ffe 0x1dcc3d9876f0176 0x23c046808b0102) (w 0x54e0d980af0f5e 0xafc17889610ff5 0x8fc0df83350ffe 0x1a2c3a9869700d6)))) (q (q (q (w 0x14d42cf85f9009e 0x2043b781ed0326 0x6cc3d7808f0116 0x1ac12c85ff0a1a) (w 0x13c34587530d2e 0x7b40c985350b3e 0x86429f81b302a6 0x1ab4187845509aa)) (q (w 0x2043b788230ae6 0xdc429d87af011e 0x1ca439e871b06de 0x1d2c368874d0e7e) (w 0xd8441580af0e92 0x1d1c3ae86f3087e 0x2441a783b30c42 0xda450d83590116))) (q (q (w 0x209c02884950922 0x12c4228880b062e 0x15407d84af102e 0x8e432b4153814a) (w 0x16c429f81b90ffe 0x1fdc29a85950c22 0xd042b6881f0232 0xd8441581530cbe)) (q (w 0x1c6c3798729087e 0xd3c3ae873f0766 0x188450d87470e9a 0x202c048808f0116) (w 0x205c0288491092a 0x11442578317104e 0xda407d84b100aa 0x154413892f014a))))) (q (q (q (q (w 0x1a7439a86a88233 0x13540a9c06b01c6 0x114c120864b012a 0x14f41fa854108ae) (w 0x1bcc39486fb087e 0xd4c3ae873f0ec2 0x286c3a3874d0e8a 0x125407f81190c42)) (q (w 0x1ebc040876f00a2 0x12bc40b8827062e 0x12c4405845100aa 0x19f2028c0a501f6) (w 0x194c31e858b0946 0x208c35685250bb2 0x14c3b987b315b6 0x154413831700de))) (q (q (w 0x22c14a405381f6 0x1b2037c0af011a 0x14c1d8810f06d2 0x2bc03784d31056) (w 0x1c6c37986fb087e 0xd5c3ae8761100e 0x286c3a38745069e 0x244046808b0c42)) (q (w 0x1542578817104e 0x29407d84b11016 0x40c22b40539036 0x1bcc37d8369087e) (w 0x1d743b088070762 0xd3c1ab87f3092a 0x286c02987470e8a 0x1144048808b0c42)))) (q (q (q (w 0x12bc05284b11016 0x14402a882701f6 0x14f4502853280a3 0x237424188a880a7) (w 0x1b619f83d280ab 0x22ba029c36d00a5 0x1d4c34b406f8c6a 0x3ee31b889a8103)) (q (w 0x11b2081cabb08d9 0x1fac03f411982c6 0x8e631b88cc8433 0xc9411fc4fd0cad) (w 0x1fc1eb823e852b 0x29622880a4847f 0x216a14cc3e70841 0xaec187c8550c6a))) (q (q (w 0x91c30885a1062f 0xaec3dd4341864e 0xd04191807f06c3 0x13cc2b4856b0532) (w 0x194c27d84fd09d2 0xd0633180a50caa 0x183430985ab0841 0x198c1a086268a1b)) (q (w 0x17de2b586268683 0xd5c038467d8cc6 0xc1a346c19d0d17 0x131234bc14d0502) (w 0x5640b183a112fa 0xd8403f84fd0cae 0x175c2e7869700c2 0x198c05283410baa))))))) (q (q (q (q (q (q (w 0xf4a34bc14d0cfa 0x12ac2368699868a 0x28bc03f815f02c6 0x13cc21784b30cae) (w 0x29433184510d2e 0xd042eb85d50b92 0x1a7623c89c68d2f 0x1aa6449896f1121)) (q (w 0x1ab60128029089d 0x180c32984f3062d 0x1b242d086250ad6 0x1f8a18bc6630d2e) (w 0x22a2368c7d70c6a 0x1be527835700de 0x224c379c6391171 0x1e5a037c06f0df7))) (q (q (w 0x1a7403746ff89f6 0x1b4411f406f8cc6 0x175c18f86548da3 0x1bc368c6d10e1b) (w 0x1be37f8663014a 0x165436486d10d2d 0x1bfc33180a500de 0x1c341b0823e80df)) (q (w 0x11c431283170ad6 0x1bfc33180a500de 0x163c0078a3c80df 0x19541a082d707ae) (w 0x198c2d085c90d92 0x276a11fc6ff014a 0x11742ac83178072 0x274c2ae865509fa)))) (q (q (q (w 0x29433185cf15b6 0x8fc03743418dfe 0xc940b1810280df 0x28bc1eb85d700fe) (w 0x13cc21786570ca6 0x294228828100de 0xd0437f86630d3a 0x11b4259869880df)) (q (w 0x1fc0af81630956 0x194c5078a2f0bae 0x1144279842f0cae 0x40e37f80a50cc6) (w 0x1b9438b872b0a79 0xb1c1578830847f 0x189c2b5830f06c3 0xc94081846708fa))) (q (q (w 0x198c27e8163141e 0x1a6631b88908d2f 0x64c0388357115e 0x1b9633186268da3) (w 0x244410986d10321 0x534262805b00c2 0x185c37286030d92 0x194c50781dd0c36)) (q (w 0x40c37f807f09fa 0x294331869d0682 0x20dc163885083bb 0xe8419283d703ba) (w 0x11ac23e897d02b2 0x1a7434b84310716 0x13f41a081630cc6 0x77637f80a500fe))))) (q (q (q (q (w 0xd06439863710c9 0x77633185f703b9 0x143a1d0c3571151 0x168418743938726) (w 0xf5e31c88d8861f 0xa6430882af061d 0x175c123865309d2 0x1a7437f810303ba)) (q (w 0x2132187c663014a 0x18d44414603855e 0x18442d0830f1112 0xc8c32984e90532) (w 0x40c0ee85d7048e 0x198c052869d0dfe 0x194c274850d0ad6 0x2940ee85d7048e))) (q (q (w 0x1be437f86630d3a 0x29637f80a50cc6 0x198c2fb82af0f75 0x1bc3df898d0f86) (w 0x1be05280370072 0x342052c3e90841 0x40e14582870292 0xcb20eec6630c49)) (q (w 0x184183429982ce 0x12f451c430f80be 0x130c260806287d3 0xbb418d8a8c89d3) (w 0x143613a861d05ce 0xca619580790651 0xcae0b1816712f9 0x17e02f805d0b5d)))) (q (q (q (w 0xa7234bc1d30549 0x2ac4ef46d1839a 0xb9c09f89588157 0x292c3a246e585de) (w 0x1bfe26984548df3 0x1c8a38dc6311171 0x24b42a047238e6e 0x1872394c36d0e4f)) (q (w 0x13cc32d4737885e 0x22e431a88be8e93 0x1d4e1bb84648e97 0xb9a291c27d0a45) (w 0x834173475f84de 0x15bc23c862c8ec3 0x1ebe37c86208edf 0x2a2a3fbc48f0c55))) (q (q (w 0x123c0894803932a 0x61c17348078082 0x104086480b8312 0x206e0c181ae901f) (w 0x18b62b7848f0c59 0xa40fc597117d 0x1cfc38941c38386 0x136c229473d8e7a)) (q (w 0x13c38586928e7f 0x208e0b485168d27 0x842413c4c70cad 0x204035482b844a) (w 0x23fe10282e68103 0x18a488c9250c89 0x22fa2d1c5a30b4a 0x58417445a58c5e)))))) (q (q (q (q (q (w 0x1cbe3ae872e925f 0x11924a1c0410229 0x1041db4951885e 0x25b6292855a92b3) (w 0xf3429285db0b15 0x18341fe861492f3 0x264e1e6859087fb 0x9a24cac2750da1)) (q (w 0x6a4108499d843e 0x11d431449a9834a 0x271e0148a48935b 0x6b2036c3df00d9) (w 0x9c0d541ad804e 0x6be01381ae8357 0xd8a1b3c02906cd 0xa41b243638052))) (q (q (w 0x76601c81d886cb 0x76a0efc03903bd 0x2340ba41db8072 0x6c601381b082eb) (w 0x352134c08f04d1 0xdc07e40d5804a 0x75e01c81d681fb 0x3da07cc03701f1)) (q (w 0xec4a740f7806e 0x11601a804487bf 0x5da021c0350085 0x23c135408d811a) (w 0x99e047826682ef 0x342069c02501a5 0x9406740d1804a 0x9ae0488422819f)))) (q (q (q (w 0x1092210c0910841 0xd402344238122 0xe2e01d838a808f 0xe221c6c03b0719) (w 0xec1c743898076 0x109601b8a42871f 0x27da4a7c0291469 0x24405249db8076)) (q (w 0x23e047899c8123 0x2f2052c2211035 0x22420d401d803a 0xfe00d803e817b) (w 0xd6a20dc52912a5 0xcc1ba435b8042 0xdce019837286eb 0x38a0e0c0310381))) (q (q (w 0x7c0d040e3805e 0x206e01d89708343 0x26fa4a9c529147d 0x9dc34b497184de) (w 0x26762d98a028d2f 0x2b324dfc277148d 0x10dc37149df886e 0x2ae05480aa8dc7)) (q (w 0x192a48ec0311239 0x19dc001464b805e 0x19de348804e8007 0x13a347c68f009d) (w 0x1a7c035404f8d2a 0x266350809880d7 0x8720bfc6af02fd 0x1d6c31d421d8d8e))))) (q (q (q (q (w 0x1a563aa863a8d23 0x1c0a31dc7590c75 0x1b5404c469f8e2e 0x1a863ae86cc8133) (w 0x5fa357c75d0e0d 0x1d5c351417f8eba 0x1ac63ab86b08d47 0x1ba2360c7570d81)) (q (w 0x1d5c34a46c78eae 0x1a263a186888d2b 0x1aca352c7430d49 0x1d0c00146b38e86) (w 0x19de39a86768007 0x1ada035c70b00d5 0x1b3c02746b78d9e 0xde01b8016809f))) (q (q (w 0x5a03bc077002d 0xac00b46cd8ed2 0xd601a80168057 0x5a01cc039002d) (w 0x1cc00b403b8076 0x1d603a801680e7 0x5a367c7b1002d 0x1f5c00b46d58f66)) (q (w 0x1c0e3e380168dd3 0x5a383c7bb002d 0x1edc00b470b8fbe 0x1cd63df80168e2f) (w 0x5a3a1c7cb002d 0x1fbc00b47558fc6 0x1d663f580168eaf 0x5a3adc7db002d)))) (q (q (q (w 0x1f3c00b475d8f86 0x1ec63e980168ed3 0x1fa00bc7e7002d 0x3403f400b8016) (w 0x3e007807e801b 0xfa03fc76d00fd 0x11201fc083005a 0x8c02140458046)) (q (w 0x11e01180468087 0x292047c243011d 0x6436640a5804e 0xae3b5802a8033) (w 0x1b3a01ac0230069 0x1dcc36a46cd8ee2 0x1fe3b9807e8d9f 0x1c0a36ac7950dd1))) (q (q (w 0x1de438346e98f0a 0x1c1e3ce870a8e07 0x1cd2385c7770e2d 0x1e243a147178efa) (w 0x1d0e3d087548e6b 0x1d623aac7ad0ead 0x1e643ad47578f52 0x1d6e3c0875c8eb3)) (q (w 0x1ec23aec78d0ed1 0x1e9400b47698f22 0x144c39e8600802f 0x162c11285928a27) (w 0x1dae1e7834c8c03 0x21f413b82790e69 0x1dc62b1862a8edb 0x8b40d547958906)))))))) (q (q (q (q (q (q (q (w 0x1ece14582890f63 0xe42ad47b7818a 0x9414747bb8076 0x9cc3db47bf804e) (w 0x3cc14f47b78022 0xeee13983ba8f87 0x20b23e3c14b089d 0xd861b0884b0562)) (q (w 0x6aa023c08b008d 0x22e144828f04e2 0x9c430e8185050d 0x1f3e49488e28f97) (w 0x3f23e9c5270aa5 0x59407c47d782ca 0x1f7e295861c8fb7 0x181c2c547e38856))) (q (q (w 0x1cc28347e78c0a 0x1ec27f47eb80ee 0x9c430e44ff8a06 0x9414545038a5a) (w 0x1e428347ef804e 0x27de20485ef1253 0x5942f7854908d1 0x13fc204850500f2)) (q (w 0x105c01e839893f3 0xec01b8468940b 0x164c300820e9427 0x28be03e84011433) (w 0x163251ac5a30b15 0x156a51cc20d0b46 0x5840984a3f83a2 0xae415b882c9487)))) (q (q (q (w 0x212c16688308573 0x103c4a542b98572 0x83437242cd882a 0x284c1a384688dcb) (w 0xfec20283b6948f 0x13ec27e800e9493 0x29360ff858e9497 0x23a446984c911bd)) (q (w 0x133426988c6949f 0x235426d88c894a3 0x225a527ca4f14a2 0x212a528c6330c62) (w 0x218a529c849055a 0x294e52982b70586 0xb2452fc2bf1091 0x29a636383be94c3))) (q (q (w 0x29de43684c910d5 0x237a543c3590879 0x2a363198a898c72 0x2a3e504816f1539) (w 0x3c005800d0da9 0x21428a48139026 0x158c3124a938112 0x2a8e20b8398953b)) (q (w 0xa7a553c4870c51 0x97435c4aa98c32 0x2b2e20383889577 0x114c566c46f1561) (w 0x2b760a684c495a3 0x10f256fca150e89 0x105c4574ae193f6 0x3b414f4ae391e6))))) (q (q (q (q (w 0x1046208850e95cb 0x11cc573c0ed08cd 0x1f744a54ae9884e 0x11c43124aeb9032) (w 0x2bbe4e7843c95db 0x17ea29cc19d0a71 0xe6a578c59d082a 0x2c01c4af3807a)) (q (w 0xaec4304af5801e 0x163257cc63315ef 0x2a7257dc52d0406 0x11f43bb4afd891e) (w 0x2c063878ab095ff 0x2c0e0e9838715e9 0x83a582c2c1108d 0x16d44714b07830e))) (q (q (w 0x18cc4744b0991ca 0x2c361ab83969617 0x2c3e43985b510e9 0x2c4643a85b910e1) (w 0x2be4589c63310f1 0x10bc23e8ae695f3 0x25e04b8454962b 0x1d5a04ac09508a9)) (q (w 0x343814b17801a 0x2c6e0a381149633 0x2c007800d0e2d 0xfc1cc47fb8ff6) (w 0x2c7e1cc8804963b 0xcc0168aa30f91 0x2c860ea855a9547 0xe5a591c1610159)))) (q (q (q (w 0x14b430e403d807a 0x1872593c277164b 0x10fa594c43704f2 0xe741b14b2b8176) (w 0x167c2fe4b2d867a 0x248e23c8922965f 0x2cc6076847d0225 0x5d23b8c48f0ee1)) (q (w 0x2cce08881130286 0x11643808a211545 0x2cde50486dc966b 0x1442166c0890599) (w 0xdac2294b3982da 0x143c0a8851686d7 0x2cde59b839482a3 0xe5259dc6890d1d))) (q (q (w 0x6d429f4b3d86da 0xd642ce8538836b 0x1bbe02786ee967f 0x2d06019802f08ad) (w 0x2d0e04480870bfd 0x2bd25a2ca7f0bf5 0x2aba273c4eb09ce 0xe6c40244eb833a)) (q (w 0x276a5a3c0890106 0xda5a4c469080a 0x28625a5c00d001e 0x7340f94a198c32) (w 0x149c2948742969b 0x2d460ae80f6969f 0x2d4e27d85e30cb5 0x1d6249ec1991279)))))) (q (q (q (q (q (w 0x205e40b800d0016 0x245a5aac11d1131 0xc741734917823a 0x26c18d80f896af) (w 0x1ce25acc98d053a 0x2d7633f8b5b939a 0x2b0c176824d1055 0x8ec0be81fa9057)) (q (w 0xba411182ee82fb 0x2d7e19e838e8477 0x26225b0c63511ed 0x26263228303060a) (w 0x2d8e181830500c5 0x246e1b783711235 0x115c5b2cad90a81 0x2da6065828896cf))) (q (q (w 0x4325b5c19f0a69 0x954193816302b2 0x4325b6c9370cae 0x56c0ba4b6f82ea) (w 0x11f43eb810d16e3 0x8c002898516da 0x2db632e8629004a 0x1e023d0c6370f41)) (q (w 0x57c1934b738562 0x2db45b9870a96eb 0x15c0048007000a 0x2dde319878496db) (w 0x1c0a5bcc2a70f01 0xd4c49f4b7b84ba 0x100c2554b7d86b2 0xc9403f890116ff)))) (q (q (q (w 0x16402b805b16da 0x195c12a861b0ee6 0x1fa3b9c9370cba 0x1dcc19082e116fe) (w 0x197449b865704aa 0x134c26487ad0daa 0x240038005098e 0x177c2d749018c36)) (q (w 0xb5403f86450baa 0x95402c805b0642 0x16be32e8657126e 0x1e243858a8f14a9) (w 0x13143568483090e 0x16c00287070ee6 0x186c02b8009000e 0x1dce2d787991202))) (q (q (w 0x178c03f832516d9 0x195c12a85af0ee6 0xe222d7c65d126e 0xa5c2ad47738ac6) (w 0x13dc31c86d4852f 0x1e140048007000a 0x1fc1918b6c951f 0x1e442d78167151e)) (q (w 0x1fc2f087a0951f 0x2a3c32a84090f0a 0x1e163c885af0cba 0x1ab42418ad70f11) (w 0x1c1c3c284f9098a 0x240430d805700b6 0x16c43c885af0f32 0x2432e8a8f0caa))))) (q (q (q (q (w 0xa8a356c005000e 0x5945b686270a96 0x102435685e500fe 0x16bc32e8a8f0caa) (w 0x176432a407f8f22 0x13e45b787768a97 0x16c3c684c512be 0x1c5c02b80250046)) (q (w 0x1c002800904de 0x1c2a02dc2750f02 0x18a402d84870556 0x1c5c32e87991202) (w 0x242d787d704de 0x9d43c08005000e 0x5a02dc79100fe 0x10f42ae89a71602))) (q (q (w 0x1455283570f3a 0x1e0203fc009000e 0x9bc13a871712be 0x16be0048007000a) (w 0x1ab63ad826d0ef9 0x1e223c0c9fb0a21 0x18c436a4785957e 0x1400380090962)) (q (w 0x1e223d0c05b0f5a 0x199c313856900fe 0x295203fc78d1202 0x16bc5bb47d7959a) (w 0x1f5c39a848f0e16 0x1400b878d1202 0x16be3cc8009000e 0x19043df8a9b0e2d)))) (q (q (q (w 0x1dc42b1870b0c4e 0x24040048007000a 0x5c2d7879d0f0a 0x24043d0878d00fe) (w 0x1e6400280070012 0x16e3c8805b0f5a 0x454088815702e9 0x1c5c54d877700ff)) (q (w 0x113c320878d0f7e 0x1e64480805b0c52 0x8c0048007000a 0x186c02b8029004a) (w 0xaf438b405b8f22 0x1c0028b7304da 0x18a4246870b0012 0x1400480070cd2))) (q (q (w 0x2bfc314405b80b6 0x9a22d7c05b057a 0x9c0f981f7048a 0x5d23c2c0590046) (w 0x1e3608a811101d6 0x11f402b80250046 0x16bc33482bd0eee 0x2ddc3d6405b80b6)) (q (w 0x1df4136826f16da 0x5a4086405b80b6 0x1e7627687968b5f 0x1ab23d0c20b0b19) (w 0x16c3ab82bf0566 0x16e0048007000a 0x119a16dc2db041d 0xf6c21e46ad88f6))))))) (q (q (q (q (q (w 0x1efe330865287b7 0x1152480c2bf0e2d 0xcec1de4a8f81c2 0xef632584548677) (w 0x156a566ca9708ad 0x269c52e4aff83ae 0x2db62b2862a9603 0x29525b7c15701f9)) (q (w 0xc7c1774a97952e 0x9541974b738416 0x2dfe125858c96ef 0xbba59dcb3b007d) (w 0x72c2ac4b818416 0x2e1620b85fe9707 0x16c3f74b8784ba 0x2de65bc877d1713))) (q (q (w 0x7023bec28b0ef9 0x9440ec493b9276 0x2e3618e865a9717 0x2e3e32d86050cad) (w 0x196a5c8c24704d1 0x162a5c9c5df09ee 0xafc3be4b958812 0x1df602d8025004e)) (q (w 0x9c5a6c5651699 0x11025cbcb790046 0x1fbc38b82838506 0x15bc3c48357130e) (w 0x1c4d389cd00b6 0x11523c4c009000a 0xaf438547ef904e 0x2e2438b80ed104f)))) (q (q (q (w 0xa7c00380050012 0x1e125cccb7900b6 0x2e643c887ef0cc6 0x16c5bc829f01ae) (w 0x1cd424483b48fdf 0x115c3cc836906da 0x2400380050dfe 0x162a014c0290046)) (q (w 0x1e123ccc3cd0b96 0x1df43d487890ce2 0x1e1415d87028f0b 0x140048b890e2e) (w 0x12340ba4785800e 0x43408881590f13 0xdb45b34b998536 0x35c07681b30f22))) (q (q (w 0x2de402d829f053a 0x7cc2b58b909737 0x164011802703da 0x4343c48110804f) (w 0x8c19280270536 0x1665bc8057004a 0x1fbc5cd856f0e69 0x1ddc5cb870700b2)) (q (w 0x1c5c15d82bd0ef2 0x243be87a91712 0x1e1437e8007000a 0x27ac2b587a480b3) (w 0x1de45cb87070052 0x3b40d987910576 0x16c14f829d01ae 0x245c4871716f2))))) (q (w 0x9a014c007000a 0x8c15d87791732 0x1c5c5bc8057004a 0x1c00280091712) (w 0x1bf43be87a90052 0x1643d687850e4a 0x145c48717104e 0x13c009000e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,106663500726277),(14,10182836931263069331474),(19,1089621),(21,106663500726279),(26,106663500726409),(27,873787398286360708),(28,873790147803627652),(29,896322989347455108),(30,12101392913613734617113),(31,145138219417609),(33,92369178460297),(34,109961364504713),(35,13423149193),(39,15089778950057228369924),(40,145),(41,4058770141606545268804),(42,8043757814362546061384),(47,131957302050973),(53,14942214005766452543494),(54,128656686538949),(55,140204444623063),(56,5704810532),(57,873787398823231620),(58,873794545850138756),(59,932351786366419076),(63,8265114208313566986376),(64,14351918195407746891782),(69,846776247292067988),(70,123156108132504),(71,16107577515),(72,1067476271016558792),(74,1540282755445858323),(75,1540282755445907475),(76,1950072933779144723),(82,12080996517),(85,128658296758419),(94,12396716465226540220488),(103,810733705035423890),(104,954848893111279762),(105,954862087519248530),(106,954862087519273109),(113,10256632915856673923090),(123,819742003801809042),(124,963857191877664914),(125,126456320319590),(126,963870386419851410),(129,64079746962660932944281732),(140,8191322758108935610527),(142,15033917536),(155,22818234453),(168,193520556703775),(169,1582161660512826952449269436645382),(186,123156108132508),(187,131953275011240),(190,1342104577746755623),(191,1878024136908111907),(208,10773132750418941878306),(213,94569275629730),(214,98967322140834),(215,98967590576290),(216,98967590600869),(218,1612349146650714147),(224,10846928735012546469922),(225,14499438098204019703812),(235,819750800968704162),(236,1035923583082487970),(237,1035927981128999074),(238,1148554810352271576),(239,1035927981531652258),(248,195720653922372),(268,9150512897751291920504),(270,126941195826498353548836900),(284,128657222451259),(285,855786745484386458),(287,180877045588038),(307,97318457409704),(308,131953275027628),(309,1080987069898670284),(321,1531270607113986085),(330,1153061706769293471),(331,71939609680754869964038323),(332,1144036913717919918),(348,100066833662073),(358,2292152470062705267505270049783812),(365,6973675499864565571746),(370,9408681751339450286230),(391,112712626946228),(395,927846537807249552),(404,139650796044470),(405,1121514519010992287),(413,12175256455500821782597),(416,128655344173108),(424,8121057316),(429,11953868503918762827842),(432,12215189656),(433,112163609419970),(434,116561924366530),(435,116561924391109),(437,1540282755446284355),(441,12027664488512367419458),(442,12027736546106405347394),(452,963883583378350274),(453,1035941177416278210),(454,1035945575865450695),(455,1035945575865442498),(457,12986944728737325310021),(464,981894675970039877),(477,124259109609619),(478,56826586140753354088908871572736049156),(491,128657491050555),(493,186922681638989),(495,1076469725167599760),(500,123706602029188),(506,1612476689999913039),(508,140754200223957),(510,9445818463007429746864),(520,1585320401457225801),(524,22079512644),(525,1121523314097201315),(528,1008921229322191048),(529,1080987069898653896),(530,819753549076562071),(532,124259512524978),(540,981902380739748003),(567,2892119),(576,195720653414436),(627,557140423225748309131459166340),(628,117109532262532),(629,1603343596931948585),(639,1144037465621479638),(641,129206710608035),(644,7969952806079697199240),(646,68312352435422232300568732),(649,34156139337734041719144480),(652,7969961814378463568008),(653,1071986469458731210),(654,999917878962200774),(657,855787295843999891),(664,99517749035029),(668,1603340845535633449),(674,3449189),(677,1153061708111863998),(702,140754200109225),(707,3481959),(716,195720251088973),(721,8892398125842777112708),(722,128657088569428),(727,689133216292995105),(739,855786745819873430),(760,46734613487686),(763,140754200436905),(768,1071985919098699949),(769,102265856147511),(790,1153058407294771353),(797,1801509127295025210),(805,2089303614319446410256819423412228),(823,14351864145614343290884),(824,16712081640),(825,16712081639),(826,124259512443058),(827,14794631044877875544068),(828,1612345296145539113),(829,140754200223897),(830,140204444623017),(831,1657386792662171689),(832,3514709),(833,3547457),(834,195720317935657),(836,3252489),(837,5704851492),(838,46734143561769),(839,14610163604140780027908),(840,1819523525804507194),(841,14942204997467551956996),(842,1769983929903431738),(843,1040435979809480854),(844,109963645902920),(845,14610172612439680614406),(846,1153058409979502793),(847,3514711),(848,3416379),(849,3219733),(850,3252501),(852,1531340434961809466),(853,7010609527555657932954),(854,8191322758109136625814),(855,3416411),(856,3219749),(857,3252517),(859,3350821),(860,13577312604388260913200),(861,13577312605488510935113),(862,103366375415972),(864,3219755),(866,66526158331940),(867,3219787),(868,140203907711164),(869,3383611),(870,106663500726289),(871,106663500726417),(872,1040435979809603753),(873,579423041849166354041907200154),(874,981891382267494490),(877,3252551),(880,22079701060),(881,70730351788226115544473747),(882,4827795385798881102874204188049540),(883,3187019),(884,873800593164091450),(886,423386199433461828),(887,12433447803443052937220),(889,119860995194939),(890,4169428084752130941001),(892,207264250781718),(893,119860996030548),(895,1540300898059345942),(897,873790697559441448),(898,140203907727582),(899,1035934577795940454),(901,873787398353469464),(902,1153061708514156719),(906,3514721),(907,873797294629208116),(909,119860995547220),(910,124258908332215),(911,22885007428),(913,3023207),(915,66527366266918),(916,544992185599729702),(918,123157516910645),(919,3416427),(922,900826588974825544),(923,124259512541362),(926,3023201),(927,1540300897656692806),(929,1053948976305422442),(932,1148548761561784510),(933,128657491918932),(937,8191327264458147438787),(938,1144020968852832382),(939,1116999371088609400),(940,1008912980031717472),(941,873798394140835894),(942,954869784503271508),(943,855787295844245674),(944,8670825501939333480611),(948,963876983758012502),(949,71032730817084561135534275),(950,900826590115070006),(951,1153058408234557609),(952,136904701452441),(953,75264229494198190269325506),(960,187473242865696),(966,67707815860218768370335880),(970,136904701550793),(971,140203907596495),(972,8892393622247847977167),(974,140203907621071),(976,8781713157805590405295),(983,66526762426390),(984,103915124465826),(985,815249400364548244),(987,117110136438931),(989,71939609680752668994322564),(991,140203706294494),(993,968378385771675795),(995,972894631594852509),(997,115461338865827),(999,8634112177563251892320),(1001,1071984270166769859),(1003,4169428084752600719433),(1005,1004420374849577106),(1007,129206710722738),(1009,129206912049330),(1011,9482711950605160300746),(1013,628941248031083332740756684932),(1019,136904768561305),(1021,927840490963058740),(1025,1724930340168327193),(1027,9187383865151929393302),(1029,855787295844130979),(1031,7416352313939464470676),(1033,981897980142665818),(1035,8265069193209423577184),(1037,9408915964909761839248),(1039,1053958868621434964),(1041,193524851810384),(1043,873787398353469493),(1045,586854307718535750471763902618),(1151,8670825501939333480621),(1152,873797294629208185),(1153,12215287929),(1154,846776797450502265),(1155,100066833408054),(1156,959366238378950809),(1157,8560329690579088072873),(1158,7969961829224420925593),(1159,8560329705973257412771),(1160,9445791415016285667460),(1161,108207052178267416849866790),(1162,1071986469458452675),(1163,15033172059),(1164,14462598659850004201478),(1165,17115575191167699038926681480905146372),(1166,2089281327771555914135819929124868),(1167,127007687327907),(1168,68312389428000567644946627),(1169,9187519002281500098761),(1170,1067482314773233796),(1171,495452589698752585),(1172,9371954918370892693679),(1173,3375225),(1174,2941049),(1175,8228103644170304241823),(1176,140204444598462),(1177,7010605019008228155546),(1178,109409528037479),(1179,140204444598494),(1180,1148554810352320734),(1181,12628761323979081256974991411682344964),(1182,1541626553982344917482255098626052),(1183,1541626551262151142884897198227460),(1184,123157382897760),(1185,7969898756287098986644),(1186,1062978719374139562),(1187,1612350796187099174),(1188,14499483139698522718212),(1189,1582216129875072045039775274549252),(1190,423386199433068564),(1191,14228693186),(1192,999919528296767686),(1193,1085495069048692899),(1194,1071985917487964323),(1195,140204444467390),(1196,70125667467947571359850649),(1197,120408067145860),(1198,119857371898002),(1199,3468379745757912539161),(1200,103366375415956),(1201,227056533954630),(1202,123157517115488),(1203,554643080323193967415113736245),(1204,140754200109209),(1205,8744815140767158894724),(1206,1071985919434211494),(1207,22817710153),(1208,104466155479194),(1209,186922681409555),(1210,8120868884),(1211,129208120131762),(1212,1062978720179642575),(1213,23958560841),(1214,1121518367436087446),(1215,140754200305817),(1216,3481957),(1217,7248453705),(1218,140204444491929),(1219,195718774595620),(1220,9445795923565393084548),(1221,3383655),(1222,100617462005910),(1223,3449191),(1224,968391031363518614),(1225,8707921672962852905130),(1226,1040435980078080169),(1227,3514697),(1228,25300598820),(1229,3252519),(1230,13208377722364716834889),(1231,3088713),(1232,9408825884121859932310),(1233,66527836299334),(1234,3383679),(1235,3416405),(1236,8633891473697612832933),(1237,180875367579668),(1238,140754200305879),(1239,196268530368532),(1240,8670969634171383210138),(1241,8080642293666678038678),(1242,968391031162069145),(1243,22817710085),(1244,1153061708514517182),(1245,1058466323385409690),(1246,104465887043734),(1247,824258248819630228),(1248,1144036913717887150),(1249,136903694819497),(1250,3449209),(1251,14228742341),(1252,2941281),(1253,1085497812794343556),(1254,3416421),(1255,3449173),(1256,196825936937063),(1257,1153058409979633880),(1258,544997683829129289),(1259,1657386792527724585),(1260,3579051200253008281620),(1261,1035941177416278213),(1262,3137889),(1263,70730351788226115544768659),(1264,8781695141208057897161),(1265,1153061707843354831),(1266,1153061707843297487),(1267,1148521271623344282),(1268,8781695141208057634985),(1269,1612358493171146790),(1270,1612345297286537254),(1271,1612358493171146822),(1272,2916357),(1273,382846105064603668),(1274,8080529691030267969683),(1275,76775645059171102991573206),(1276,5152326322788296183855921955012818),(1277,2892117),(1278,8191340772507713495187),(1279,696325),(1280,12987016787982039982112),(1281,1612349146651091017),(1282,99136086609449551411879961),(1283,1535789601850638409),(1284,3383639),(1285,3449175),(1286,210562785665094),(1287,1148554810352296158),(1288,136904768675993),(1289,65289927305004255789858948),(1290,227055460081734),(1291,3449161),(1292,71939757146614470708412578),(1293,8120868932),(1294,1585320401255981088),(1295,1040432131183239318),(1296,3481929),(1297,3448953),(1298,124258908283027),(1299,824256599686406294),(1300,8781695141208057831625),(1301,67103463630901187827941534),(1302,9372067505057135509588),(1303,71939757254721204609564834),(1304,71032767724088456044175514),(1305,77380144830941916288123055),(1306,596759038692808002157692452996),(1307,1121515610670022728),(1308,4888650044971483086125671260487812),(1309,1067476818288836740),(1310,119860593516738),(1311,8781690634857772081315),(1312,8560329682332281020552),(1313,1004422574141300882),(1314,9445818450360092721284),(1315,562090067762867631467000905860),(1316,8560293671679284551816),(1317,9408843898519362584720),(1318,8781713157803979694253),(1319,1144037465285902431),(1320,14631256191),(1321,100067639099513),(1322,1540287703718486089),(1323,59379332710420),(1324,195720318197833),(1325,8120868937),(1326,186922681409561),(1327,98967321780264),(1328,12080971897),(1329,1535779155818766361),(1330,1603328201487458345),(1331,14315015698961427202052),(1332,14499618266382263214146),(1333,1603343596932210761),(1334,23892697124),(1335,196823789453415),(1336,59379332448276),(1337,1531270607113986073),(1338,8781690634857772146851),(1339,8043744285420178628660),(1340,1585320401255981136),(1341,4169459615997910188102),(1342,108205354870621763005169767),(1343,3481969),(1344,1540278906014588953),(1345,12101573072443377524806),(1346,12987016787981838770249),(1347,22817710157),(1348,139652607492155),(1349,1540282755446136857),(1350,17047437371),(1351,1540282755446136863),(1352,1697919189106991177),(1353,193520556818449),(1354,68312057278507104712540306),(1355,1697913690676453449),(1356,17114800344),(1357,436900846606131225),(1358,1153058409308422345),(1359,436900846740365337),(1360,3137895),(1361,1477290636524396551),(1362,463922444504834121),(1363,140754200207513),(1364,124807321936022),(1365,128658297348243),(1366,186922681573396),(1367,195720653922340),(1368,1585329197751713865),(1369,1612349146650828841),(1370,23892697156),(1371,136904768676041),(1372,7859159751647963676819),(1373,13577312604388260913193),(1374,23690125385),(1375,508960090515742793),(1376,104466155495574),(1377,855787295844245658),(1378,1612350796187099206),(1379,1153061708111864030),(1380,188026622558295),(1381,1076477972109123778),(1382,207263780880406),(1383,71335294326897291684176051),(1384,4169401061505099178054),(1385,1585329197751541785),(1386,495452590168531014),(1387,495452590168531017),(1388,2941271),(1389,140203907670238),(1390,1008926177527169213),(1391,207264250781766),(1392,23690125380),(1393,8855491107651666583633),(1394,968378385771675801),(1395,8191327264458147291289),(1396,999917329071923353),(1397,4665206772184756009858194104090628),(1398,1153058409375523029),(1399,28253528132),(1400,1657386792662081613),(1401,12101424440460393652249),(1402,62266099929281262238433412),(1403,139649252048949),(1404,139650057699387),(1405,1071986469458256035),(1406,1153058409308299417),(1407,589329282504743889796995547298),(1408,229253879078937),(1409,4685768992811240399326955795775620),(1410,1143997876691968041),(1411,837765199746654375),(1412,8855491120847215517792),(1413,139653009899579),(1414,1477227411921223688),(1415,8855491096657959706676),(1416,8855473082259450224692),(1417,139650056806452),(1418,9187478468235586101401),(1419,614080526323379183558149144696),(1420,510089935508051612032952303656),(1421,972863841443676296),(1422,99141657449598618031161368),(1423,12101964876264102830088),(1424,8781690634857772146863),(1425,67405362877754689415446675),(1426,129206710583459),(1427,129206710624419),(1428,124259512279187),(1429,186922681409565),(1430,128106796474565),(1431,1657386792661680173),(1432,9187446923243293974664),(1433,8265114209413078630536),(1434,495210171447647959731914588167),(1435,1544778657552711748),(1436,193520556818461),(1437,188180185631259202587132502020),(1438,12101528030949210136644),(1439,13134590733973505613865),(1440,22951944199),(1441,202317723713553),(1442,1914091971422290000),(1443,180333329285137),(1444,569519823655680271254642270358),(1445,62266099888742817472839812),(1446,9187518980837935972488),(1447,1053969321632612458),(1448,819740354534367378),(1449,1148544913002586302),(1450,15033172026),(1451,9408686257138436554922),(1452,529894860848533321948668821653),(1453,3023205),(1454,1607847196761096233),(1455,1035945575865442501),(1456,139653681234011),(1457,918838239980290180),(1458,188573156950054),(1459,463918595072901142),(1460,959370086871089305),(1461,195720317935661),(1462,136904701575337),(1463,963870386621178002),(1464,123160268906652),(1465,9408897926320587399322),(1466,860289795624386715),(1467,1144045709810909342),(1469,7158093394406944940081),(1470,1724175665335251888982071854546948),(1471,8781713157805590306983),(1472,8670825501388973662362),(1473,8781695141206178521257),(1474,13577312605487772540976),(1475,13577312605487772540969),(1476,1482885),(1477,1035932928931324066),(1478,1148548761762881719),(1479,1148550411768807614),(1480,131954214576300),(1481,1148547112294277310),(1482,8707921672963121340618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108728,get4 s2108728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4440ab851f02e9 0x8c5538487022a 0x1c5c4138057004a 0x2400380051712) (w 0x1d5c5c489008047 0x14013875d0046 0x1152002c009000e 0x197c32b40078992)) (q (w 0x8e33286288013 0x10341d9402588fe 0x7641298b7e804f 0x15e12986548053) (w 0xf202cc0f50549 0x11b201ec36d06ae 0x1324229405b8716 0x29923bbc36d02af))) (q (q (w 0x19523bcc357135e 0x197c4dc477d8cbe 0x14942ee87a08f0b 0x1e4605c87788f13) (w 0x24fa3d2c4891539 0x24f20cac19b032a 0x143a3d4c35906a6 0xc5432447ad89a6)) (q (w 0x18e4374431589ba 0x1b54144826f09bb 0xc142d4895b0296 0x1fbe00286cf124a) (w 0x209e29285d90ab5 0x83a480c6350e85 0x112c1d8493d8442 0x11360a584c5089a)))) (q (q (q (w 0x1b5436486310ea9 0xbfc26e493f8962 0x12c436a86cf09d2 0x284a49fc93f000a) (w 0x8a413449af88e2 0xb6e11182da9373 0x15942d88b7b0bfd 0x295438385570ab6)) (q (w 0x1c443898a0b14fe 0xe401d84171562 0x132449f80170c32 0x12c436a84b90eb2) (w 0xb1c3854a65800a 0xedc2b78703021e 0x299439a844d0906 0x12c401b803b006a))) (q (q (w 0x5d403b893f04d6 0x130c03984b90982 0x186c4d74a65800a 0x29943b449af800a) (w 0x121408749af935e 0x29940b7870a94cb 0x144439a8169089a 0xec01a84c91562)) (q (w 0x9ac25886d5006e 0x1d3c38a80770982 0x5c25c87590c42 0x144d78757127e) (w 0x131c5588734889b 0x11343b4846d1322 0x1d5c310874f0e2a 0x5c25c8759135e))))) (q (q (q (q (w 0x186c01b803b127e 0x240436a444d800a 0x190c25884c31222 0x1422686cf0c7a) (w 0x1b3e5a2874c889b 0x25aa480c92d1339 0x14492493f800a 0x18e0028062924b)) (q (w 0x272a4adc00512b5 0x1451d496b800a 0x26be0028a449323 0x168a081c0050205) (w 0x141f445a3800a 0x13a600284e887d3 0x1eea4e5c005148d 0x1401d47bb800a))) (q (q (w 0x284e0028a128077 0x1da01cc0050071 0x1401b4077800a 0x1ce0028072806f) (w 0x1faa51ac0051469 0x1403a47eb800a 0x1b9600286e480eb 0x2bd251cc0051471)) (q (w 0x145814a3b800a 0x24460028910948b 0x139a523c0051695 0x145b144e7800a) (w 0x16002898894cb 0x40a4a5c25b1295 0x218a4c4c28b0142 0x21ca54ec849055e)))) (q (q (q (w 0x58c07c4af58b66 0x2c0e30d829d0542 0x1c2a5a2c4150f59 0x1fcc006800f0016) (w 0x1fce4fd843e8e17 0x1d6a5a5c0bb1672 0x1ffc006800b001e 0x2d8e0e585548fff)) (q (w 0xfa44b582ff0c89 0x9bc5b44b79897e 0xfb40a6806296f7 0x10dc21a875a96ff) (w 0x9ec13e875a9713 0x2e661188062972f 0xbee17c82fb00c5 0x2e625cdc26f050e))) (q (q (w 0x52614582870292 0x3425ccc20d0b21 0x2e2c14f4b9d8026 0xbf43af4b9f8542) (w 0xd1c1a2858a8ebf 0x2d7c1dc4ba1871e 0x26c07e4b5f876e 0x75a5d1c1150226)) (q (w 0xd0c1b1480b9016 0x2e9e5048a54974b 0xd5c2fd8b5b0a65 0xd0c1b24ba9882e) (w 0x2eb628284669757 0x2f25d7c6670c51 0x188205ec1390dde 0x4b417646ef952e)))))) (q (q (q (q (q (w 0x26664cc8620952f 0x40a5d8c3470715 0x1fea5d9c28b0136 0x165c1a84bb5855a) (w 0x2ee615f87fa976f 0xcba5ddc4350c39 0x61c1774bbd931a 0x285436e4bbf865e)) (q (w 0x252e12c894a942b 0x270a120c2411231 0x77c0f64bc18906 0x2f161a2838a9787) (w 0x1cda5e3c59f14cd 0x6040d54bc984ea 0x2f36136829c9797 0x18725e7c1b10321))) (q (q (w 0x2a843244bd184da 0x165c0c983509543 0x2f562cb85fc97a7 0x189a0bdc17b0a69) (w 0x9bc30e4bd78cba 0x1214065894297b3 0x2f760e2829c97b7 0x10f2348c6930d21)) (q (w 0x10bc4d04bdf934e 0x2f86106858c9343 0x75a5f1c1830355 0x445cf41898312) (w 0x2f9613681031766 0x9b45f3c0ed0541 0x9d418e829c97d3 0x27764ee87ac97d7)))) (q (q (q (w 0x8fe1b6823f0729 0x28ea5f6c0af0511 0x14418b4a3b801a 0x217c0e688ee862f) (w 0x3c00687ba97df 0x28a45f8c0510016 0x2c00787069453 0x2d3a5f9c051001a)) (q (w 0x28c5a84b4f8a4a 0x24f60c1893c96a3 0x2f1216dc18d05b5 0x92c5834bc587fe) (w 0x2d5e13a8b56960f 0x28fa5ccc52d1731 0x185c4e54a3f8a52 0x28be2048a2e9397))) (q (q (w 0x2d62575c79b15d5 0x16cc56b4b5984ea 0x246e019891a95af 0x6523d4c01f0f51) (w 0x1f42f4401f803e 0x9e43e141958bce 0x166e2cd8b6a8bcf 0x94c2f4c0511475)) (q (w 0x28ee0b183de8f87 0xd925fac24703e9 0x2fde1da83b707ca 0x29525fcc2550bd5) (w 0xdb41ab8417166e 0x2ff62f0865497f7 0x13ec5ffc5df0ca5 0x2ff61918bfc9803))))) (q (q (q (q (w 0x2340a180410221 0x72414e408d82ea 0xfdc1ee826a9807 0x21d457a887087bb) (w 0x3016126859295eb 0x291e028800b148d 0x301e4768a831159 0x4ba604c0a3025d)) (q (w 0xc9a605c4ab0282 0xaec4254c0d82c6 0x6744264c0f854e 0x304e1f083d29823) (w 0xe22029c35700a5 0x18cc4324c15879e 0x306657c8864982f 0x184260dc62f10e5))) (q (q (w 0x1754329426184c2 0x12560208494983b 0xd5620983550729 0x104e0dc81bd0341) (w 0x307e19283230ff5 0x2192610c63710e5 0x18d44394c238c72 0x309e09282ec984b)) (q (w 0x3022614c63110f1 0x179432d4c0982ba 0x30b600980f89857 0x262617c0f30549) (w 0x25240e180b30236 0x541e582108133 0xffc1a283d08167 0x185c0b28b228237)))) (q (q (q (w 0x134c52a41c38c32 0xa221e5c72b0d3e 0xbf44888b238296 0x29944884c3180a2) (w 0x30ce02884b3096a 0x30d644f863911b5 0x30de1a88193051d 0x64c2b783a100e1)) (q (w 0x2374147808b0c4e 0x52c2d48595186e 0x244426188b90c8a 0xe8602886391866) (w 0x14b461bc24d041d 0x28d42c786551873 0x11251ac0510b92 0x215431381ed0ade))) (q (q (w 0x2b41578285017e 0x58c0af888303be 0x9542ef800b064a 0x149436a8c370b1e) (w 0x185c30c852d0a56 0x40a142c051059e 0x7b414586290216 0xc9444182af10aa)) (q (w 0x177c49e8011001a 0x93c16d8b07186e 0x2e4414285910b16 0x20ea085c051059e) (w 0x22a415888550c5a 0x231c44187d7055e 0x204c0b284fd137a 0x131c20488d70bc2))))))) (q (q (q (q (q (q (w 0x42c32b854b0caa 0x23542748a35186a 0x190c53283e107d2 0x18e41d08303029a) (w 0x14461982cf151a 0x7435186a68217 0x115404a891d01c6 0x2ce428788c7081e)) (q (w 0x204426384fd0596 0xce432b814f0f26 0x1c5421f853f0a7a 0x286c4d385871412) (w 0x1d1c3a687450e9e 0x177c61a88130c42 0xb3c2d885c90bc2 0x18e4546854b11ae))) (q (q (w 0x163a04aca8d0caa 0x220a142c58b1872 0x177c40983250566 0x237404a828504aa) (w 0xf8445c88d50216 0x299432184e907d2 0x2a3431c83a10606 0x1446198281059e)) (q (w 0x2c00786e8812b 0x20ca085c051001a 0x2b405f82db8562 0x185c30c852b0dd2) (w 0x40a19ccc370b22 0xda4450846b08fa 0x262c3a3853d0c42 0x2cba1d0c6f1134e)))) (q (q (q (w 0x14c421f46a384b6 0x164421c893d0742 0x4429682710a06 0x58c0af887b0672) (w 0x194444d810b064a 0x16c412a85df0bb2 0x224c53283e1050a 0x2944451830309d2)) (q (w 0x25432282fd1866 0x13f421c433980a2 0x42c1d0c6570a06 0x16442c5824f0bbe) (w 0xf8418184e90a5a 0x30cc52888a314ca 0xce404a864505fa 0x93c107453180a2))) (q (q (w 0x21ea51ac5910b16 0x225421f883314c6 0x13f405780bf053e 0x178400581c302ca) (w 0x195437484c70812 0x28d430c852b0cae 0x224c45183390a62 0xbf427483e114a2)) (q (w 0x30cc322830314ca 0x24720e1c051012a 0x161c21f853f0162 0x2a2c37e8701134e) (w 0xce656a836f06e2 0xce4419880f0115 0x5944b0833990f6 0x53c3c188010cae))))) (q (q (q (q (w 0x58c19c45319136 0x20042648531064a 0xce644d814f0f06 0x64c3b783511141) (w 0x2254298c28f0116 0x42c4c188910672 0x16542d885df0bb2 0x51c0a585a90c86)) (q (w 0x30cc52888a3112e 0x130c44984bf1132 0x14404a81c3124a 0x100450c82888673) (w 0x195432981670216 0x228c0a586430672 0x70c4928c3314a2 0x224219cc051012a))) (q (q (w 0x190c2ca89830a62 0x16a426188930296 0x1e403e86530a02 0x294445183390bc2) (w 0x70c49284bf1866 0x21ea19cc051012a 0xe84192853f0372 0x1c64085889b1316)) (q (w 0x14d42d885e10bb2 0x300442683d10b26 0x10e40c98183034a 0x14b41388503051a) (w 0xfb42ca8339002a 0x2494261814b0c86 0x30cc52888a30386 0x30c204ac051012a)))) (q (q (q (w 0x192204ac09504de 0x2a844f541c38622 0x26c3d943398b72 0xe8613c8011131a) (w 0x14425b84bb00c5 0x12ee59b8456896f 0x155c3e9825303ad 0x59c49745318c32)) (q (w 0x25860a08c08925f 0x298e21784ab1342 0x28ec2aa4aa18806 0x28ee02882a10aae) (w 0x2c66028800f1631 0x2cbe02882ff12b5 0x1194236847b01ed 0x144492858c966f))) (q (q (w 0xebc24780429863 0x30e602885630766 0x30ee118822f051d 0x13a217dc05105f5) (w 0x1f0c15244e980a2 0x13e410c4c3d8caa 0x2c5a10cc05109ee 0xa3258bc051001e)) (q (w 0x29943228c3f845e 0x11cc2274c4180a2 0x16842c74c43884e 0x3401d8558988b) (w 0x1442f4800b001e 0x31261be8558988f 0x2572625c55f0ba2 0xbb4173895d82be)))))) (q (q (q (q (q (w 0x24fe028893e989b 0x18a492c0511249 0x1441ef406380a2 0x116028804487bf) (w 0x206a021c0510085 0x1444ad481b80a2 0x25ae028896a92b7 0x26ba4c8c0511321)) (q (w 0x1442d149af80a2 0xfa602883e88b47 0x3a525c0511495 0x144005400f80a2) (w 0x36028800c8017 0x28e2372c0510dc9 0x1445224a3980a2 0x24460288910948b))) (q (q (w 0x2992273c05109cd 0x1440024a6580a2 0x2de60288b78800b 0x5225cdc0511735) (w 0x1445bf414980a2 0x2dfe1718c3680a3 0x195c12784090015 0x8041734c4f8caa)) (q (w 0x4c4031815f05fe 0x314e159886298a3 0x220262ac2bf10d5 0x19ac5bc4c578566) (w 0x316617f84e896f3 0x18c44694c5b935e 0xc0417f806298bb 0xbb40af813098bf)))) (q (q (q (w 0x318e2f2865498c3 0x32632c2250c89 0x2b2c2ab42098412 0x16ac5324acb8aaa) (w 0x319e0d282868b57 0x84a634c3231855 0x2b8453c42138446 0x13045324c6b86ae)) (q (w 0x26bc2d58c6d8c8a 0x18dc31a88968b57 0x31be1658840935f 0x31c616582b31061) (w 0x23fa639c4830c55 0x11c428e48ff85fe 0x18a424785748a3b 0x10dc3834c758c4e))) (q (q (w 0x181c1194707886a 0x73415046078c12 0xa24063896a8c13 0x175452346438c86) (w 0x188263bc70d0caa 0x9c43aa4acd959a 0x14843294c7984e6 0x444086813b02ea)) (q (w 0x292c218846c8a43 0x178c2f28a469497 0x754191829c98f7 0x31fe02e81aa98fb) (w 0xda640c10301a2 0x300a641c5290a4e 0x177c32d4c8584da 0x7cc1138268990f))))) (q (q (q (q (w 0x2914236426983ea 0x9b43044a4583aa 0x2c00687689913 0x2c01d4769801e) (w 0x1b42645c385070e 0xf3c51a4c8d84da 0x11b42198072991f 0x1e434b85511496)) (q (w 0x154627e80f5064a 0x291a359c6b30d1d 0x1d52648c5dd0bb6 0x11b2649c4330862) (w 0x3264ac0f30866 0x325e204816704aa 0x3266005800f0ea9 0x320a64dc781087d))) (q (q (w 0xe142ad4c9d81e6 0x1b6e36d868e993f 0xda02cc32500b1 0x30bc63d8c83193e) (w 0x2a650c059054a 0x31ea651cc9509f6 0xe1401d4c7b81ea 0xc9407482a2994b)) (q (w 0x31262f18c48994f 0x292e00783811495 0x328e64a84fd1945 0x242a654c5671891) (w 0xa8a485c56706f2 0x1f1c0674cab8392 0xc9400740cf889e 0x175c3be4cad8646)))) (q (q (q (w 0x32be13b80728efb 0x9e400581d5185d 0x32842318a3e9963 0x156a650c1d5054a) (w 0x328430c8277194a 0x13f427d8cb103aa 0x13ac2cb8b5c9943 0x32ce27d85e89963)) (q (w 0x268265ac65f0b55 0x32ca65bc55b1906 0x271c1d94cb389fa 0x310e0658c429973) (w 0x32ee0b6816f1675 0x299465ec1a9051d 0x310c06583eb09d2 0x10cc078846c9887))) (q (q (w 0x33062ec865a997f 0x16b618185ad0c89 0x3f264cc00d1931 0xcba661c15d0146) (w 0x5741774cc584a2 0xbec6134cc782c6 0x314e6298876984f 0x332646781f11199)) (q (w 0x21d22d2c5a51189 0x134c4734ccb857e 0xaec43c4ccd91a2 0x22c2668c861199f) (w 0x2392669c8ed06da 0x335647d88cf09a6 0x335e43982bd1081 0x216a66cc62f11e9)))))))) (q (q (q (q (q (q (q (w 0x233266dc873033a 0xe742324cdd94aa 0xaf44214cdf8756 0xaf441f4ce190ea) (w 0x21da672c87119c7 0x50c0694ce7857a 0x22d2674c1110226 0x27b646988f113da)) (q (w 0x32675c13d025d 0x1632676c3250646 0x2182677c255049a 0xabc4284cf18592) (w 0xacc4474cf390fe 0x33de158884499eb 0x3267ccc71111a 0xd9a67dc31f0642))) (q (q (w 0x1d267ec3a907ca 0x33aa67fc435086e 0x18dc47b4ceb813a 0x18bc44e4d019146) (w 0x1da680cd010c66 0x2232681c435086e 0x251a682c2bf054e 0x2c00b4d078372)) (q (w 0x2bfe2b28afe9a13 0x33764578cdd11d5 0xea61d483e50841 0x13c4007800b1425) (w 0x343660888649a17 0x1da687c26d0515 0xc9a688c06d067e 0x18cc44a4d1380fa)))) (q (q (q (w 0x2c3e58788789a2b 0x228468bc63311f9 0x346e2f68bf09a33 0x11b4232847d16a1) (w 0x2ae61398ab89a3b 0x347e12a8a4d0509 0x342a690c6331931 0xbec1464d0b885e)) (q (w 0x5040af812e9a47 0x188421e88c29a4b 0x1c844c086810e9a 0x34a65328a949a4f) (w 0x193c27b8cad0c8a 0x340421a80150026 0x4c21a8d250956 0xfac4e3894f1756))) (q (q (w 0x57c03684aa9a57 0x34942554d2d80f6 0x9dc13c80769a5f 0x34ae2588d2a9a63) (w 0x34ba699cc090955 0x271c4a78013086a 0x14b44c94d358962 0x3a4c9c203001a)) (q (w 0x253c5d58015145e 0x347c0b384b107d6 0x34ae6958d35093e 0x224a69ac409001d) (w 0x34de68c8af91436 0x34e60a5814d0519 0x231269dc62f1189 0x9cc5094d3d8c66))))) (q (q (q (q (w 0x9542ad4d3f84e2 0x59c2788317001e 0x21e454d88469a83 0x228a6a1c8e9118a) (w 0xf3c6974d4595f2 0x9cc0394d2f8026 0x34ba6a3c61d0a06 0x9cc0684d2f886a)) (q (w 0x21326a4c287051e 0x7b26a5c87b0552 0x10242f74d4d806a 0x3a6a7c49f0b16) (w 0x546978a2f02ce 0x219415588329aa3 0xb541194d5390f6 0x58c52342d585be))) (q (q (w 0x16441e685ee9aab 0x33bc1028d578b1a 0x348e1378d229ab3 0x253a6adc4f312a1) (w 0x9ec0d64d5d8962 0x34b60b38d2c835b 0x3c27b85d50815 0x3a6afc31f0642)) (q (w 0xabc4464d618816 0x26646b2c85f1ac7 0x91c18c82330326 0x1c741974d67849a) (w 0xbfc6af84351ace 0xcfc21a834f1a5a 0x33f46ae8343067a 0x256c1f583670ada)))) (q (q (q (w 0x8142c8433d9a56 0x34ac4ad833d1abf 0x12c46ae8343067e 0x12ac170861c867b) (w 0xc7c27b800e9acf 0x23d40f888f89ad3 0x22fa6b5cd271436 0x349c6b588c103e2)) (q (w 0xcf46b5c34f1a4f 0x12ac0b38d34867b 0x1644677891505c6 0xb8e1a1833f086a) (w 0x357417184b10679 0x91c119433d9a56 0x9bc0d64d35849a 0x27f64fe8076835b))) (q (q (w 0x359e21a8d691acd 0xcbc69a81ad0c39 0x359c4ad871d05fe 0xfac1b3856f086a) (w 0x34b41a1833f067a 0x34ac6ae82e3086a 0x170c47942e38962 0x16d4475433d91da)) (q (w 0x4ba19ec33d0b72 0xfac1b1433f8016 0x359e68685369a57 0x4543db8b6f0221) (w 0xacc68288628f6f 0x35b60ea82a496df 0xa726b7c6331141 0x295444d4d718c36)))))) (q (q (q (q (q (w 0xda6b9c891112a 0x11a430e80f30a5a 0x35de15787fe9aeb 0x4a4152818700e5) (w 0x80c2c84d7982ba 0x8242c64d7b8a5a 0x9c448f4d7d8a5a 0x36066828c529aff)) (q (w 0x156a6c1c1a9050d 0x32ba6c2c5e50396 0x4a40394caf84f2 0x17840ff858c9b0f) (w 0x362603c85ee83ff 0x29326c5c1a30321 0x18cc44d4d8d8bc2 0x3646319889e9b1f))) (q (q (w 0x364e2c5824f0b21 0x21026cac63711e9 0x26c01b4d978c6e 0x366e68288769b33) (w 0x1eee5f88a3f0f75 0x6826cecd951141 0x26e40f646b38d66 0x368654988149b3f)) (q (w 0x22f445b8a551149 0x186c0e782a49b47 0x21f459e88869b4b 0x21f452a8886967b) (w 0x220420b8b3c9b4f 0x1b7259ec87d110a 0x238a365c2d30d96 0x36ae44c8da98c6e)))) (q (q (q (w 0xa942f48da50071 0x2a2c41f4da58c36 0xafc43c4dad9196 0x2e561e68b949b5f) (w 0x26ca666cccd11f9 0x265c3a049b3885e 0x36ce05180369b63 0xe2a6d2c4371b49)) (q (w 0x291c1514db5880a 0x18cc44c4db78bd2 0x36ee0ce80709b73 0x343c30e81850f65) (w 0xaec4384dbd84da 0xabc4474dbf90b2 0x36645cf4dc190c2 0x24a603e89289b87))) (q (q (w 0x2a7654e8af91a95 0x352e2c58d930bdd 0x22026e2c20d05dd 0x1cc68d4dc79b4e) (w 0x95a6e4c07500ee 0xaa44474dcb83ce 0x37226e6c86110f2 0x10242ad4dcf84f6)) (q (w 0x9f430e4dd1880a 0x375609582ee9ba7 0x216a6ebc3111111 0x23f26ecc8590b86) (w 0x9ec6e24ddb9b5e 0x1d8613d87609b8b 0x280a6eec6630e19 0x10243084ddf8796))))) (q (q (q (q (w 0xacc4834de187f6 0x7f46e582329bc7 0x37960d682e69b97 0x181a6f3c2fb05cd) (w 0x93c2ad46079bca 0x16d45d44de58496 0x1e444204de98b2e 0x22bc42d8873117e)) (q (w 0x1384272800e9bd7 0x37be20485ec9bdb 0x37c627884f5001d 0x37ce13d820105dd) (w 0x19126fac20512b5 0x19b400247e78fce 0x159c69bc34f1a6e 0x88c3f38d4b06ce))) (q (q (w 0x13e42588df5146a 0x2e546c98ded001e 0x5424f83eb128a 0x22325cacd5d0686) (w 0x298442f88770552 0xbfc11d8ac304ea 0x364e1b3856d1a02 0xea400785d704c1)) (q (w 0x357427b84f90cbe 0x364a130c4af12b6 0x2e5425083eb05c6 0x986130895b0962) (w 0x35aa1d4c2ff0d55 0x9862588261172a 0x1aae42782af10f9 0xfac2b484b106cd)))) (q (q (q (w 0x336c0384b9584c2 0x3734679862f19b7 0x8ec4b882751ad7 0x15bc2b18d4f1a02) (w 0x3574494834306ce 0xd3c4ad84af0962 0x98425083eb05c6 0x36ec43a4d4f972a)) (q (w 0x21a26c9c85d1182 0x373642888bf1962 0x26046b3863719b5 0x364c6e6843d0dee) (w 0x35744a283670ade 0x195417f82230b62 0x12c432e80050c8a 0xb8c1a78d4f12b6))) (q (q (w 0x165ca826107d6 0x12c46a7c3eb06cd 0x364e1d4895a9acf 0x2eac5238d4b1a02) (w 0xeac1ce856308d2 0x13c427a84b11ace 0xb8c5ca800509e6 0x128424f849d07d6)) (q (w 0x15a41b3400584c2 0xe762b1836684c3 0x37cc11d827d1a21 0x134c466449d8956) (w 0xec01b846a972b 0x35860fe8d609a23 0x348c13782211bcd 0x379e13782869acf))))))) (q (q (q (q (q (q (w 0x37b645d84171149 0x8ea6fac0750bd5 0x228a6fbc61b094a 0x34026fcc89d0c5e) (w 0x37ee097807b1a96 0x181e3028d610c0d 0x19125cac62f1729 0x2cb4171856d0c0e)) (q (w 0x256c17f836719fa 0x10d400284ab0256 0x12c44e383eb06ca 0x3c12f8dca8c0f) (w 0x181c2b981950816 0xb8c17f8d5f0256 0x256c67e8bab165a 0xd9421a80050956))) (q (q (w 0x181e25889c707d6 0x34044a282230fcd 0xd94303895b1756 0x1f9e25889c707d6) (w 0x1ec3f38d4b1a4d 0x2eac1a78607025e 0x1425584b50026 0x271c1f58365086a)) (q (w 0x2e3c69346078962 0x286c45e47e79abe 0x18843a6858714fa 0x33f615e884494fb) (w 0x43c53e8d6190ee 0x1af45e14a7d81a6 0x87c11085b114fa 0x349c48a89450446)))) (q (q (q (w 0x1e40aa8b8f0ae6 0x181c3f38c09025e 0xeac5d582e3069e 0x540098367075a) (w 0x14255895b096a 0x271c1f58365086a 0x9bc6b543ab8962 0xd3c6af871d0c3a)) (q (w 0x15bc4e3895b1756 0xd9c1b284350756 0x2eac6fd84b107d6 0x271c25584b50026) (w 0xfac1b2843504c2 0x255c1d580050962 0x98600282e30756 0x23ea1b2c5450e21))) (q (q (w 0xeae45a88e9170a 0xd9c6af855f1a4d 0xfac1a789c71756 0x34dc258895b04c2) (w 0xd9c2b3855f095e 0x181e13084b107d6 0x10d4007812b0955 0x2e3c2588d268fcf)) (q (w 0xb8c1a786071982 0x2bca002c261000a 0x12c41ce42e39b62 0x161f58261000a) (w 0x2b0c176824d0421 0x12ac1f082fb073b 0xfae1e4800e85f7 0x16e0078a4700b5))))) (q (q (q (q (w 0x1e82303cbc508d9 0x9d45cb47a18b9a 0x29f60058b1692af 0xbea5c2c3770699) (w 0x17ba17dc26f025a 0x9f454b4b9784a6 0xc6c18c800c952f 0xb841e484aa9757)) (q (w 0x307627b8c1c9a6f 0x1ffc58b82b71631 0x2c5e0c38028856f 0x28965c48a250eb5) (w 0x35ae43482ad10fd 0x119a344c6891639 0x355a58ec46d0746 0xa60148b17039e))) (q (q (w 0xda58bc0c7051d 0x18cc6fc4d5781ca 0xae658b82b89b63 0x23cc4718ae30bf5) (w 0x37ee3198892962f 0x37f616482cb1059 0x37fe07983770075 0x18bc700c2bf10e5)) (q (w 0xfce1f9833a9c07 0x216a702c16d0a2d 0x38263178e078592 0x9825f1c22117c5) (w 0x1502130c34f156a 0x18a2a0c0330062 0x171429f4ab5840a 0x14ac3b54e0b836e)))) (q (q (q (w 0x2d563198b548ed7 0xbb2706c9450eb9 0x85405e4e0f894e 0x256c21f85110a1e) (w 0x8147078c44817b 0x9bc04a895b0c0a 0xafc4344e1194ca 0x2c660058b189c27)) (q (w 0x18cc4268e1114bd 0x297e70484b30592 0x2e1629583cf1709 0x1b92704ca970ead) (w 0x2a372c52d04f6 0x3822708c4f50416 0x18141028afb128a 0x1816532864512b6))) (q (q (w 0x181443b82bb10bd 0x297c6b78a5f0966 0x3362302ca5f19b2 0x181652f86050b42) (w 0x1cd252fc1a90465 0x2a5c0c981a30d8a 0x309c0314e098466 0x1e843f34c2784de)) (q (w 0x1e8629583cf0f32 0x309c70ac3c70b21 0x68c1018232984f 0x542958c8e8347) (w 0xbe40d48de6991f 0x2a5c0d187569bcf 0x7242f44e17840a 0x386e15f88669c33)))))) (q (q (q (q (q (w 0x20c406836d0731 0x9dc5ee4e1d8112 0x382454b875c97bb 0xbfc13282050346) (w 0x68e2d087a112b6 0x382604480850a2d 0x68c70fc6330d51 0x68e3108747134e)) (q (w 0x16843d082ff1c2d 0x1e864ad8d6f04ca 0x68a70bca550e69 0x68e30284b10ada) (w 0x8146af861905d9 0x269c70f8e2185fe 0x127c25086210e8e 0x387e2d0895b0962))) (q (q (w 0x387a711c2bf10e1 0x12847104e1f8ada 0x68a712c95b093e 0x1e840d1c6051c3e) (w 0x168471247a18c0a 0x68e0d187a11ade 0x22fa3d0c62f115d 0x269c3d0862f12de)) (q (w 0x68c25886210e8e 0x374a302c6050ada 0x181466c4e1f9556 0x173452641a38346) (w 0x3c40b45a38b46 0x205e0fe82e68c0b 0xbb2526c24d05d1 0x15b46784e2784f6)))) (q (q (q (w 0x38a452d88b49c53 0x68c25888fd118a 0x6140c18c268347 0x18cc4194c278356) (w 0x1d4e3a98d3e9c53 0x50e0a181450511 0x18a0a2c20d0321 0x61408141918352)) (q (w 0x254455583470a5e 0x5cc4a141038e6e 0x36c20b9c48b018e 0x12cc4ad81a91736) (w 0x15cc257866d1866 0x6a46a449438346 0x30cc257866c92a3 0x8b44884d3f8346))) (q (q (w 0x12bc336895b096a 0x100c2f74d498346 0x23c12f8c310b22 0x12d448845ef8b52) (w 0x36c60d184af0cda 0x363c0d9892d13d5 0x8a402081ed1b22 0x256c6a48db105fe)) (q (w 0x24b60d185710ae6 0x7b26a4c4d30385 0x2492715c22d0452 0x2cbc6b74e2d896a) (w 0xb32496c92d1b62 0xc5459c86490626 0x238c46684d30f5a 0x250c4968e029adf))))) (q (q (q (q (w 0x1912496c92d19b2 0x2a5a66cc4b318be 0xaf460b4db1840a 0x19b466c8e039c52) (w 0x24b44a181a3095e 0xb1431788409c5f 0x38bc4ad85a91836 0x33f2162c943125a)) (q (w 0xb144a18877125a 0x14d43d48532858b 0x23f469f8dae925b 0x2f4c1434943858a) (w 0x9bc47b88fb1a7f 0x36bc47e8d0105fa 0xb140d188fd1286 0xb1605a87a88347))) (q (q (w 0x16f42fa81511231 0x6ee0dd853e82a3 0x16f429f82370bf9 0x12aa11bc58714fe) (w 0x1d724a1c64f16fe 0x33ec0078b7f8016 0x197c6194e2f8642 0x10d43b54e318346)) (q (w 0x38ce27986528ed7 0x2c3b48e1717e5 0x194c60e84c71ad2 0x19d26b4c3211c66) (w 0x14b42c6858b031a 0x19d67188a60831b 0x185c0968a31152d 0x385e32f81a29463)))) (q (q (q (w 0x1842718c5c90ca5 0x256c25982650842 0x172470b84af183a 0x19d633a856d0346) (w 0x1b9618f86e500e9 0x181a33ac5a10ce9 0x58c0af84ab163a 0xc8c32a4e3589e6)) (q (w 0x175c71a805a9c6f 0x13cc7198c1d171e 0x25bc4574e39885e 0x1aa63548637117e) (w 0x1b4e19f800f0da5 0x22f445b8a031149 0x269c33a86a89c77 0x19d625886210e8e))) (q (q (w 0x3c3b48a030e69 0x175c5f9800d0016 0x175c6aa46a98b62 0x38cc58e8c1d171e) (w 0xaec42d4d55885e 0x38fe2b68a609c7b 0x2982720c6371c01 0x19d42b6895b0b5a)) (q (w 0x355471c46759c2e 0x1aa43294d5589e6 0x161c5c78321183a 0x355433a86210e9a) (w 0xada71cc1a31c2e 0xc741908c1d0016 0x15b40d18b8f063e 0xade33a8e171c72))))))))) (q (q (q (q (q (q (q (q (w 0x1c3432a800d1ad1 0x13dc6aa86750d52 0x28243a6858709f2 0x385c15b86210e8a) (w 0x30f215bce3f0346 0x256a33ac31d18ee 0x385c15b86a98b5a 0x206470e8804856f)) (q (w 0x19d613a86748e1b 0x42a6b4c6371129 0x307453e4e178c6e 0x38e619283231c3b) (w 0x3674718c65f1c61 0x127c6224e3f8346 0x19446ca8e43849a 0x68c4508e3f0432))) (q (q (w 0x38c46ca4e3f856e 0x39143be82189c8b 0xadc0d188a11c7e 0xc7c1908e1c9c7f) (w 0x1df270ec65f0cae 0x387410c8e45863e 0xade0d182b71c7e 0xcfa70ec3e10955)) (q (w 0x196a09dc1550276 0x58c08941558bd6 0xc8c523433f82b2 0x38fe19f81131746) (w 0x36dc723c0e91379 0xf7c5508a469c93 0x9542178e35163a 0x39361b7864a9c97)))) (q (q (q (w 0x1802725ce4b0cad 0xdec6ad4e4f879a 0x28c70e86e29ab7 0x2a862038aa08dc7) (w 0x361e2558d7b1b0d 0x224444a89011139 0x17aa480c89b113e 0x1da728c07b00f2)) (q (w 0x394e2038403069a 0x7272ac2bf10c9 0x10fc34786a50596 0x1fe4434877b150e) (w 0x1d1c4d382f305ea 0x24c08b81f905a6 0xf3403b84ab0b1e 0x307a00ec7470d42))) (q (q (w 0x85400e82f5857e 0x256c31e818d1a5e 0x395432d83090ca6 0x6360d486bc803b) (w 0x74352c95b0c82 0x760d184b10ca6 0x256c32081a91a69 0x28c39b84ab0afe)) (q (w 0x140c606803704e6 0x337c5c28b1d0e92 0x34d4193457f9866 0xa1a69ac1a90cb6) (w 0x1dac0398e5784e6 0x2bec69a807b1742 0x18f432081a9000a 0x15fc61981a312b6))))) (q (q (q (q (w 0x15c400e8b6f0aff 0x7631081a3056e 0x30ca5d0ca471319 0x128c3004d358d4a) (w 0x7472cc61712b6 0x218c52e8830803b 0x34cc14f4e5b90fe 0x1daa699c6190b06)) (q (w 0x21c438b853d06d2 0x187413b8279057e 0x1425a85b11a66 0x68c326895b0b52) (w 0x2dbc310874d0b0e 0xdc58e4e5d803a 0xbd432b4b85970a 0x742ef8e5d16de))) (q (q (w 0xacc43d4b6f8346 0x2e140788a469cbb 0x160c6c340f1963a 0x23c7064b859a8e) (w 0x9cc05781ed087e 0x31c4143828f0082 0x77c0d482b70ae2 0x269c0d185e10a06)) (q (w 0x1a9418186210e8e 0x256c2d48b6f1866 0x2ee25b7c01d0962 0x24f41118073050e) (w 0x128c2d485911af6 0x10d430d861712b6 0x17842ef8b6f086e 0xadc2b981a3003a)))) (q (q (q (w 0x2bd45ea8874803b 0x2ee67208e5496df 0x4bc2554bd5803a 0xf2603d80130792) (w 0x196a706c3250cb5 0x1ec6894e418646 0x397e31b88889a27 0x18dc730c2b31111)) (q (w 0x398c21f88929cc7 0x1d1c4d3828f015e 0x1af4258801d0c42 0x15cc4ad83030352) (w 0x233a00ecbd5056e 0x39725eac8cb0b66 0x2edc44f4e5d9cc6 0x636181818c9cc7))) (q (q (w 0x10dc21a8d031be9 0x22744ce88949beb 0x399644d889f1122 0x399e471816f1081) (w 0x39a644582af10b9 0x20ca735c40307a5 0x2132736c865057a 0x33ac4074e6f8cfe)) (q (w 0xf3442284ab01ca 0x21dc53e8175057a 0x1efc69a8e0d1c82 0x15c42bf85728f7f) (w 0x1efc2bfcd9b0346 0x15c42b9852b0eae 0x12d400e81a3056e 0x39c64ad85a915f6)))))) (q (q (q (q (q (w 0x7fc53e8e0d0afd 0x68c15b8e711c9e 0x39644ad85a9003a 0x68635b81a08aff) (w 0xb1621f80bb0589 0x365235bc6371141 0x15fe00e88a10afe 0x43c3928b011089)) (q (w 0xe9c604813b0a7a 0x1dac25583690746 0x9e465780d3079e 0x16c41928d330c3a) (w 0x21dc2f085df14fa 0x341425888c3096a 0x32bc14f43a3800a 0xe9c04781ec9603))) (q (q (w 0x2e140ef876b128a 0x29f44ad86a50352 0x142ef85e10a06 0xe8a002c1a31866) (w 0x15c443b895b0b52 0x15fc0d188ef056e 0x18f400243a3803a 0x15c42b983a31866)) (q (w 0x1600e857f056e 0x256c25185a91af5 0x10d421b87570747 0x746ce801d000a) (w 0x362c1098c64800b 0x2584255401d838a 0x15c65508bf88427 0x195a2bfc79714f9)))) (q (q (q (w 0x23122b8c6530ae2 0x84a2e1c8bf0b86 0x2a924b0c465178a 0x14ac6cc4b8589a6) (w 0x9b46de861d173e 0x25842334c098a06 0x60401c4961885e 0x2bc0c989f298cb)) (q (w 0x27ce1ab8289050e 0x34ce42982bb10d5 0x1eda6c5c6331121 0x23c23dbc0cb090e) (w 0x33bc1964e0d9b1e 0xa44c6829d02c6 0x1c8c559402984da 0x1f0c5d047238cfe))) (q (q (w 0x8a41464ab3864a 0xca412b8177044e 0x76c6cc85830b12 0x140c30e821301e2) (w 0x1d4c58e8cdf1812 0x11e4232837706f6 0x3c62ba842f000a 0x5de46283571169)) (q (w 0x16a0edc63311f5 0x194c71a8c0104aa 0x258431186570ae2 0xcf42d988f68653) (w 0x194c6898bf88b13 0x62c71547538cae 0x2c7613887cb0c3a 0x4bc5d0c07b1b11))))) (q (q (q (q (w 0x2a625586010152 0x22c2097cd9111f5 0x1266fc8c106ae 0x342194c42f0652) (w 0x199c354409f813e 0x6040638b029b13 0x249431f81490512 0x10d401487ef0b4e)) (q (w 0x9b46048617086e 0x3702014cc331b12 0xabc44241498c66 0xabc43d485790ae) (w 0xa40a48e35909a 0x3c60028d8901e2 0x39c60028d89025d 0x165c33f8b5b0a69))) (q (q (w 0x1bfc4714e7391ee 0x165c33f4e75919a 0x3c60788d009cef 0x8bc61d809f050d) (w 0xf4e25983d2813f 0x23a261dcd3501e1 0x39e645a88c51752 0x254261dcc3b1a01)) (q (w 0x12d44ad847d14ca 0x142b789610966 0x22446ef889892a3 0x377e2dc8633112a) (w 0x1b744c5829313d9 0xdb420b8a830976 0x2314474888f06ae 0xa4e6ef88d3116a)))) (q (q (q (w 0x38326efc63311e1 0x3c42b789510526 0x142578c3b1ce2 0x22445c2889881e3) (w 0x351457c88951126 0x22d4346886092a3 0x3c44a84b8590f2 0x15a40974951895e)) (q (w 0x20ca4a8c00512a2 0x2be460c884d0582 0x1458a80f11877 0x25460788dbf12a2) (w 0x144a8856b025d 0x351615d884c92a3 0x3c4738cc1915f2 0x22ec1e58e3a9cf7))) (q (q (w 0x232271dc8a5116e 0x345273ec8ab124e 0x362c1ab8417047e 0x8fe2dc8e3b1cfa) (w 0x23a22f8c4170be1 0x234c45a88c50dea 0x15bc4a88e0d047e 0x38a268ac0051cf6)) (q (w 0x269c2218c170172 0x38ac0d989eb0e4a 0xd5c5d485950c8a 0xaf441a4d8b8b72) (w 0x1146c58e2990ce 0x27626c5cdfb1b72 0xd5c20b80b902de 0x231447488471c57))))))) (q (q (q (q (q (q (w 0x339273fc879116a 0x256c6c5ce7f1b16 0x345458a89610c46 0x39ec2b7895101e2) (w 0x4ba4a8c4af000a 0x15bc2b58e0d0526 0x25464a880051cf6 0x2c1643c8b0510c1)) (q (w 0x188c23e8d8b19c1 0x15bc2b5896112b6 0x3c400289511cf6 0x3cc5cf40f1895e) (w 0x2994117864492a3 0x1d4a68ac4b312b6 0x12cc68a8a650d7a 0x1432e8d891866))) (q (q (w 0x186c5cf475381e2 0xc9467686d3148e 0x10dc73584aa8da7 0x4342494d8b8026) (w 0x362c706c0d30c52 0xc9c606815902be 0x11c25984b50da6 0x15a40378e310f2e)) (q (w 0x24dc32e865704aa 0x1b4e3a9800501e2 0x307c606c2bd0e15 0x195c19282550bbe) (w 0x39ae33f8848983f 0x39ee21f80b91b2d 0x263c4d3873b1cd6 0x2c0c0d9853f0e4a)))) (q (q (q (w 0x3a066e68d250956 0x21ca055c0ab1b15 0x269c73d8d8b8b2e 0x6cc740853f0e4a) (w 0x373469284ab1606 0x214c65888cc9607 0x2c0c6df4e7b90d6 0x100c25980ab1c96)) (q (w 0x307c32b8ce117f2 0x1d4c369857512d2 0x3c449b85b10cba 0x32c444e4b03800a) (w 0x3384581884d10ca 0x15d44b48c1f0b62 0x197436989370ea6 0x21d2581c0f1000a))) (q (q (w 0x164260fc85d0576 0x3c2725cd870c2e 0xd82740c0051532 0x15d45818e81091e) (w 0x23aa369c0050da6 0x3a0644d8b038c6e 0x2c4dc822d1a99 0x249448889930bd2)) (q (w 0x12d412a85df1a5e 0x746fa499392b6 0x349425586170c36 0x264c5fc80ab0806) (w 0x24dc12a84b312b6 0x197432b83250ad6 0x1bd4437401d800a 0x21d4434886b10ce))))) (q (q (q (q (w 0x249c46040ab90e2 0x21fa4c9c8cf1162 0xa9c43e49b9854e 0xa9c4404d258dea) (w 0x264c4dc8e7d1a4a 0x26e615388869327 0xca400e80ab1326 0x16c4369856f0ad6)) (q (w 0x1d4c00280f1126e 0xaf441c4005895e 0x2ae2588004803b 0xa22078c4d31535) (w 0x4f40684137826e 0x181c255413d813a 0x11e402d815f02c6 0x64c4c3405b885e))) (q (q (w 0xda420683ae8653 0x1b4e689865a8c0f 0x1d4e15382b1105d 0x195c60e85d700b5) (w 0x18dc66b405b8ca6 0x42c31b87429327 0x20de15e88369a4b 0x34046a6c0ab17ad)) (q (w 0x18541fe84209beb 0x256c4b586450452 0x19c21fec4b3096a 0x165c5d444218156) (w 0x23a437a88b48c2b 0x21e273ec8d311e2 0x23ea741c847057a 0x39f447d4e7f9cfe)))) (q (q (q (w 0x8fc4654e7d918a 0x119c6ff84649d0b 0x393429f4dff88f2 0x3a1e41f88311c9b) (w 0x9a6d6cdad110d 0x1854456402786d2 0x22f447088ed11d6 0x3a0c3fb8e7c9d13)) (q (w 0x3a2e6a684210156 0xa2746c2b1111d 0x30cc74680298d4a 0x35344238df51d16) (w 0x108473e80ab0fee 0xaf44324e7d9a9a 0x1fdc7018e7c9d17 0x35340144e8f8156))) (q (q (w 0x70a014cdf51866 0x21ec2dc84d31006 0x226c44c88951066 0x10846c880290c66) (w 0x2ac3fb8e8f1cfa 0x4bc11f8d8e8053 0x10846a68e7d0052 0x258423e8e828053)) (q (w 0x2ac2578029156e 0x2a2097c6331a9a 0xf3c6478737096a 0x2762054c42f0a56) (w 0x2242401c0b906ae 0x226441988651c56 0x11f4670812f1126 0x12bc0148ab712c2)))))) (q (q (q (q (q (w 0xa22097c0ab0842 0x276405480af18f2 0x5bc61986410c7a 0x22d41ab8417108e) (w 0x353446288e911f6 0xa455b896108fa 0x4bc0558421095e 0x1a946044c799bea)) (q (w 0x31e2647cc33085e 0x276273ec4211b22 0x6a472b4bed97da 0x31e272bc8570eb2) (w 0x9cc5f64c798c66 0x1ba40b78357082e 0x31e444988331122 0x18f40548e7d1cae))) (q (q (w 0x11f4647895b0c82 0x30cc2818ab712c2 0x12bc014842f025e 0x2ac6a684211bea) (w 0x2a631b88be8053 0x4be32f8e390011 0xafc210c0291b29 0xc940854bed9842)) (q (w 0x323e0df853e98f3 0x2fb46a6ce551141 0xafc5894bed8052 0xa45f68e311a2e) (w 0xc4c2e2864897db 0xa45f68d4c8627 0x1fa42cb892c8b8b 0x24625f6c8f9104a)))) (q (q (q (w 0x16f40dd4df58b76 0x38e60b585108377 0xc8c1344e5589aa 0x203a72bcbdd038a) (w 0x34c1e481ff0276 0x256c2558213124a 0x14ac21a83cf096a 0x12d43df413b8eae)) (q (w 0xa8419283170bbe 0x10dc13c80e5053e 0x217c0208e570276 0x108443b82bb1a0a) (w 0x21dc68b82bd108a 0x4ee2e280290156 0x299c48c81bb0cdd 0x8c402841bb9292))) (q (q (w 0x7fe1ec833a80a3 0xfca059c07d0165 0x14b451c423187b2 0xf262948a748677) (w 0x16221ecc27118cd 0x178437243f38a76 0x168e02e85a28b13 0x14c22e2c4f314c5)) (q (w 0x10d46d24531802a 0x1efe2958d508dcb 0x359a51cc5271a81 0xae45294a6380c2) (w 0x29d612a8ab28573 0x3102415c26f1055 0x17946504ab380c2 0x6e00d8cba9883))))) (q (q (q (q (w 0xe72633c15f1af1 0x18646e7439d84de 0x254613c89509943 0x4d21fec4af07f9) (w 0x2514725413598a2 0x32ee62f8d2898a3 0x46a290cceb0a41 0x9342c98cef07c6)) (q (w 0x46e18b855b17e2 0x1494276865502ce 0x1994694c65309c6 0x16b41f44d418bb2) (w 0x13f408d4d518cd6 0x14942a589e50ca6 0x30ba08dc5d91c66 0x17cc1f94c2f84f2))) (q (q (w 0x28e61c28a3887e7 0x31026b3c5a91c41 0x21400d4c418646 0x342e27a8d0a8037) (w 0x3282633ccaf18cd 0x444a84ca184fa 0x4d6008813492a3 0x10826bccc851c91)) (q (w 0xa44508d171c62 0x269c14189868843 0xd5c54186df139a 0x239c461842111f2) (w 0xa0409d88b306da 0xa447788d11142 0xa0e2cf8b6a8277 0x2a1c1418b2b1291)))) (q (q (q (w 0x122c20f89588843 0x4ee257813a92b3 0x772496c9731259 0x17da0eec569091e) (w 0xaec4284b6b8cce 0x20b26e7cb6b1b4b 0x38ce15e8e218576 0x392633185690c4d)) (q (w 0x3924725c4930c51 0xaec4274e498cc6 0x34cc2638dcf154a 0xa0472481dd16d6) (w 0x2dac57c41dd8276 0x224a0eec1dd0502 0x22426e7c8991536 0x373c4198969154a))) (q (q (w 0x77444a88930cce 0x392a0eec13b098e 0x18b46d24dcf8afa 0x29ee2cb8a7a9c93) (w 0x1dac5bf4e7d8b66 0xd9c4928d8d1af6 0x12cc25a849f12b6 0x1d725bfc4f909ee)) (q (w 0x2dfc45f4e8f801a 0x22941c6836d1cfa 0x13dc45b8e491bda 0x230469e88370cba) (w 0x2dfe15e8830871b 0x38ca60fc281183d 0x222a719c65d1b9e 0x18dc4574e49854e)))))))) (q (q (q (q (q (q (q (w 0x21f2749cbfb1d23 0x18b439682a717f6 0x1cb632e8e49181e 0x1cd2724caa51161) (w 0x3a56005800f001a 0x3a4674a8bfd1d21 0x19541918bfb0c09 0x3a441b68ad50b62)) (q (w 0x1cb432e89691c92 0x3a462d986148e5b 0x2ff44b488cd114e 0x1da446482a71102) (w 0x38cc39688cf0cba 0xe3426384f709f2 0x3a0a396c13b03ba 0x201a719c2810c66))) (q (q (w 0x2924283816502b6 0x3a5e24780410ade 0x23a447d8bfb1169 0x3a144694e998c66) (w 0x38cc74b8e99119e 0x131c140872d15f2 0xe3609d81dd071a 0x224c2638a9b1065)) (q (w 0x1a5448c472d9132 0x35cc56c8e648d2b 0xa9c43d896917fa 0x13dc27c865d0216) (w 0x3a5c7384ad9898e 0x2b64451889f047e 0xa040ee838d0e5a 0x175c32a41dd8276)))) (q (q (q (w 0x3c747423f8cc6 0x1784054438d8016 0x1c2c15587fe8e5b 0x38ce5fd8e9495b3) (w 0x18dc4758bfd1371 0x13dc44d865d17e6 0x77444d8ddf09f2 0x24430641dd8276)) (q (w 0xaf442340918c26 0x26e62b786248c27 0x1df20eec4af03b9 0x18dc47a8e659c86) (w 0x7b2738c2190bae 0x18042c981af0486 0x39430c8757079e 0x7245ee82a3053a))) (q (q (w 0x341442f83230082 0x18dc47a85e10576 0x131c10c8bfb1166 0x39c447c82bd108a) (w 0x4ec47782811a2e 0x230c47388d11142 0x138c68c475783ba 0x4ee0ee813b0eae)) (q (w 0x22946f6836d1cf9 0x15bc42841dd916e 0x138e43f86270e46 0x138c19180571799) (w 0x22fc2d9859703ba 0x362432e88c11866 0xa427b84f9071a 0x15e09d88691a7a))))) (q (q (q (q (w 0x30820eec323047d 0x1fec11f85d71c86 0xa427b84f91b12 0x138c6c48b1289c7) (w 0x18b45fd886689c7 0xabc42482b1105e 0x251a3abc87510c6 0x3a4c7244b138c96)) (q (w 0x20b269ec6270ade 0x31d472f82b1055e 0x1d5e3ab8c331a7a 0x1d5c4378c331b51) (w 0x1c8c2be88528eaf 0x16cc7488597114e 0x233c4408c33119a 0x1d5e3ab886b1192))) (q (q (w 0x1d5c3fd8bfd1841 0x131c27b84f90cba 0x35e41918e329843 0x19742be8dcf1c92) (w 0x31d468a8be49a7b 0x39243e789269af3 0x35e42be8d3d1156 0x19743ab8c211866)) (q (w 0x1f3e26384f709f2 0x1da46bc83231909 0x1d5c3e7865d10d6 0x131c27b84f90cba) (w 0x211a3abc4e30052 0x3a5c31987cf9d1a 0x138c3ab81db0526 0x76e09d802900ae)))) (q (q (q (w 0x522149c2af1111 0x76c09d80570eae 0x76e0d983388293 0x15f2610cc1710f1) (w 0x161c31989ed0d4a 0x35c26384550e02 0x30845e689bd0366 0x1d5c01489290532)) (q (w 0x31c6188d009a7b 0x62c0c389bf0fb6 0x2f344de81d90022 0x138c4fb8d3d15f2) (w 0xa43ab89290532 0x2f3418681da8fb7 0x1f6c43588d3119e 0x1d5c49482990292))) (q (q (w 0x131c09d805709c6 0x19742be40578052 0x224c5fd88910293 0x76e44c889f112a) (w 0x16cc186c5970e45 0x213432e8c33113a 0x21ec01484c703b6 0x39320edcd89113e)) (q (w 0x263c37f845306e2 0xc4432487631416 0x227c0ed88a30b72 0xa4263887b1b12) (w 0x225444c88010f06 0x2f34129893083b7 0x13dc27c810b0646 0x161c4f544e38052)))))) (q (q (q (q (q (w 0x6cc06b86ff0e02 0x228c14c8bcd137a 0x362444f84e31252 0x2254432889903b6) (w 0x15e014813b00ae 0x21c432e8c331605 0x10fc05787b283b7 0x377c0ed889a8533)) (q (w 0x15e09d80571136 0x76e44482b11081 0xa22271c65f0d51 0x190465e46a98c82) (w 0x1d5e619895b0e47 0x14b4532863f1c29 0x343c3d9828917c6 0x370a3edcc3304da))) (q (q (w 0xa1c5f181a7128a 0x9b44ad863d0c82 0x295a3edc7db1866 0x6ec1d9859f069e) (w 0xda41b7840d082a 0x2ce472a850f01be 0x1c3c22a845307ea 0x1bc44d3898b1412)) (q (w 0x1d5c02080af087e 0x22cc3f488250f4e 0xac442288f917f6 0x24a646188ef000a) (w 0x127c4ad863d1b19 0x217c4948219137f 0x23d404a888d1ac6 0x228427188e70c6e)))) (q (q (q (w 0x15c468813b10ee 0x1f6e69a87da9253 0x24a402b813b10ee 0x15c450863711ea) (w 0x9c412f81de9253 0x6a414381f703e6 0x2a0a4fbc95b0c82 0x22cc1b683571356)) (q (w 0xac442289f70082 0x23e44778757015e 0x143ed8d65111a 0x23d404a8929098e) (w 0x138c47388d10c6e 0x4ec43b88c31142 0x9140ef400580ae 0x345a09dc1f703e6))) (q (q (w 0x1602b88a1000a 0x191202bc52b1775 0x12cc25a8c5f12d6 0x187c00287578cce) (w 0x2043518a668fb7 0x1d8c5a28313062a 0x2b541b887110e76 0x2bc41b7835a8103)) (q (w 0x38ba18aca030a7a 0xf3c2c9435b863e 0x82c2c4852b0d47 0xf3c3f345898bc2) (w 0x26ae24789c29253 0x162413e812d16e5 0x262c0be89468b13 0x295c11886f10af6))))) (q (q (q (q (w 0x1b1c05d8b4b1656 0x16cc48c82cd0d82 0x15f46e640bb881e 0x22fc4ce85b3114a) (w 0x37b20bec98f116e 0x373439d85fb0afa 0x230445f85b302fa 0x210a0bec65d117a)) (q (w 0xd5c15e88b10c5a 0x1514342885d0a66 0xaf44b4882c8463 0x21f2360c6850afa) (w 0x251c0d982a717d6 0x14cc1ab86c1115e 0x18b441f46c18cba 0x29ac42c88ad057a))) (q (q (w 0x8c436088eb09d6 0x8c632e8545131e 0x131c02985b1126d 0x27de72488b10d83) (w 0x23b44fb857d183d 0x96405d49f78cba 0x16cc2fe85fb04b6 0x1fc442087b514af)) (q (w 0x17ea581c9b714ba 0x1fc442085b30176 0x15044f88283057a 0x1bdc4c58981046e) (w 0x8de72a8b030de2 0x1f244028a57115d 0x395411b862d0f0e 0xc45b34a578dea)))) (q (q (q (w 0x2fea581c033005e 0x197452b46c18d82 0x8de4b4823694af 0x213c45785b31961) (w 0x19743608a57046e 0xc741538b3c846f 0x16c43908655132e 0x22b430a835714d6)) (q (w 0x2162360c65d0292 0x23ac36087218576 0x1cc439d89f7046e 0x5f416782310e22) (w 0x229c2be8e7a8463 0x233c4668e9117aa 0x5f432e82311196 0x2aac594417d823a))) (q (q (w 0x1f6c24c817c8463 0x197466c8e2d0b2a 0x219a0bec61f000a 0x21c457a80530afa) (w 0x14d40f1853e80a7 0x39ac39d8545131e 0x21a443a80531092 0x5f457a887110d6)) (q (w 0x336471685950fb6 0x14e30f80050cba 0x15bc315848f106d 0x78e5ae868482fb) (w 0x16e471d817d1b49 0x14c45e88c51182 0x1fdc421417d8fb6 0x22c411bc2bd0ade))))))) (q (q (q (q (q (q (w 0x8da342ca0b14aa 0x86c59d42378fb6 0x14cc4c38a73072e 0x1c044e689a71442) (w 0x114c1ab84110dfa 0x1c4411b8cd31162 0x20843d181e10d0a 0x239466a8b4b11da)) (q (w 0x307c3ed805302fa 0x9d415042378fb6 0x263c15e8e868d0b 0x2a4c39e8b428d83) (w 0x14fc0d986850d82 0x282c4c783f50a7a 0x134c37f85b901ae 0x282c4f889ab0c26))) (q (q (w 0x1b0630f80050a8a 0x1cc64e689a70841 0x368404082bd0ee9 0x184c26985b91696) (w 0x14c36087111356 0x1b060be82371606 0x21f239ec36d1505 0xdbc0d9864b0d0a)) (q (w 0x1bfc4f789eb01ae 0x1c341fa873d116a 0x285c505898f13e2 0x90450147758a8a) (w 0x269c4c5842113da 0x135436f86dd139a 0x22d45fd873d09a2 0x90658187ab1052)))) (q (q (q (w 0x2fec6d087870101 0x90426985b91696 0x1436087750e22 0x8dc58180530c3e) (w 0x38144a4424182fa 0xaec342884a8d83 0x282c37f80d7054e 0x1dd64c789eb0366)) (q (w 0x1dd43888da10101 0x2bdc26985b91696 0x14581824113fe 0x8dc0be80530c3e) (w 0x90630f8005023a 0x1dd645689ab19c5 0x1a1c3378199130d 0xe6c1b580b5007e))) (q (q (w 0x285c5058a730882 0xfe1ab8545139e 0x2d632483310bfd 0x2bac12d859f0d71) (w 0x5ac05a85c10b7e 0x1cec3b18b450a2a 0x1dd420b803f0e22 0x2d2c3ee879b03c2)) (q (w 0x1c8447088f109a6 0x5f402982370482 0x8de31788cc8333 0x229c2b787f70039) (w 0x7415d8852803b 0xd5c577401d8332 0x1c4405a85148483 0x252a05ac7630e76))))) (q (q (q (q (w 0x2d426c84d71c0a 0x904388873b0bfe 0x90620b8ba90b3a 0x234c46785b9003a) (w 0x20343e888cb1192 0x1f6c02981990f1e 0x374001401d82fa 0x382c0da868f1232)) (q (w 0x2cfc2108b2b0dfe 0x273c505898f0506 0x2b541b783710a8a 0x1a14431400389a6) (w 0x27ac06b81b30c96 0x1fe4505898f0dfe 0x5f61b783710ef6 0x5f43888b390101))) (q (q (w 0x21e458884d315aa 0x21c4435886f10ea 0x743fc87bd0ef6 0x187c00287db00a6) (w 0x13e41908656803b 0x5f61b7853c80a7 0xa720ccc36d1409 0x8ec10841b584ea)) (q (w 0x164c68189428663 0x2884344869a86d7 0x1ffc4ab82e48883 0xb962f4800f148e) (w 0x256a26bc4a705d5 0x356447f44d98352 0x9bc26c81ab045e 0x16fe13782fd050e)))) (q (q (q (w 0x170630f8005003a 0x24941438d59184d 0x1d7c1ec82ed024a 0x17fe106826f05fa) (w 0x187c002801d0b82 0x1cc01b8bbc8b83 0x36c447f803900ea 0x1a1e13782fd12b6)) (q (w 0x2f8c0d5822d152d 0x14ac29686868d13 0x187c002801d0b82 0x170432e8c328b83) (w 0x3bc4de45c1803a 0x36242e040ef8636 0x136414345c1803a 0x1426cc2fd04de))) (q (q (w 0x2f8c5cd468f8c3e 0x9bc1ce82ed00c2 0x1c8619e86488dff 0x1a3c37f84a517b1) (w 0x1400e82fd0b82 0x136400e468f8c3e 0x39d23bac61f000a 0x23da3cdca090c5e)) (q (w 0x1bdc4c0879b155e 0x253466a843f0de2 0x2e7c6de80d7015e 0xa1c2d281930c2e) (w 0x74137868f05fa 0x17043ba861f000a 0x1e6e26987208d1f 0x23dc4478d0710c1)))))) (q (q (q (q (w 0x262c3cd88f111f6 0x2bc21f86f1134a 0x169434788570f66 0xa1c5f1875f0612) (w 0x7413782fd0eea 0x17062e0861f000a 0x69e14381a712b5 0x187c00282fd04de)) (q (w 0xa1a2e0c5c1003a 0x9bc17e865d1a2a 0x1400e85c10d1f 0x170600e8d890c3e) (w 0x17fe6c4852d0bfd 0x17fc2df852b0d0d 0x7430f80051b12 0x1a3c2e088d3046e))) (q (q (w 0x7630f8005003a 0x357a11bc9a917c5 0x2ec423444d789ae 0x2c540768bc909e2) (w 0x2b3a2dfc47d085e 0x284c2e0c63d1c4a 0x17fe217827b04fa 0x4b423489bb0715)) (q (w 0x15c2968a1301ce 0x18ac2b785ff0e6e 0x1dd623e842f0c52 0x1e6e01b80390541) (w 0x26ec3d1c3170541 0x179c09680f30636 0x2f2402b852d0f36 0x2e5c0fa47db84ea)))) (q (w 0x357c2f78c31079a 0x2940d7805d0b52 0x188c23c80450276 0x10bc30e827b0bfe) (w 0x13b8fb6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,38457178083415398552338548598671439295824240099332),(2,69521499755592179791642744),(3,1540284404982276118),(4,140203907596478),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(13,3579010648063273607177),(14,9187514499781652824276),(15,188186834760201105790816354310),(17,140204444491992),(18,140204444491989),(19,8560194581487600410695),(20,9187514498682141180090),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,99135717629538678218235929),(31,69952530040111200529713519997352984580),(33,11275534473),(34,13423018121),(35,13423149193),(39,15089778950057228369924),(40,1941693),(41,1153061707037761695),(42,8043757814362546061384),(43,129207314702514),(44,9408807852129016660127),(45,5192928283219387810074863796429015),(47,131957302050973),(49,13691617436),(53,14942214005766452543494),(54,128656686538949),(55,140204444623063),(56,5704810532),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,8265114208313566986376),(64,4683329373911403457025246632363345984528367620),(69,846776247292067988),(70,67707815797175520949682326),(71,16107577515),(72,633898146676441619514552549552),(74,17181794485),(75,1540282755445907475),(76,4828646273487268707177574572442548048733716484),(79,71636677078430278810304664),(82,12080996517),(84,128657088217147),(85,1049465171914481850),(89,932356736383549611),(90,126941897041498023112982608),(93,148923837599656086343697240546948640000628979759978889642988584964),(94,3925393975350290403897058127703951401006792708),(103,65289853518029061671288978),(104,954848893111279762),(105,954862087519248530),(106,954862087519273109),(113,10256632915856673923090),(119,842273747780231315),(120,4685909891720541544473),(123,819742003801809042),(124,963857191877664914),(125,126456320319590),(126,963870386419851410),(129,38884584380629203267928437706313842840),(133,927843789497942074),(140,8191322758108935610527),(141,1153061708111864023),(142,15033917536),(151,77078171670982740510433400),(154,8043699248328822980763),(155,1531327239547142229),(157,23478202583228960572849697336037420620611331629208),(158,116558635663509),(161,99517749010589),(162,71032730672951778725888163),(164,140204444295337),(168,65139311481449363752120155634839715846),(169,1582161660512826952449269436645382),(170,631421964218832994419017760942),(171,1540284404982276166),(185,8301940156211544694937),(186,123156108132508),(187,1144030867007455301),(189,195720317820963),(190,1612349146651091011),(191,1878024136908111907),(196,819753550150434983),(198,100617462063273),(200,918833841128644764),(202,1144046262788374758),(204,812122821726079749789688602649),(208,15089670863666976956450),(209,1144050660432199899),(211,986391684635312291),(213,94569275629730),(214,102816351060133),(215,98967590576290),(216,98967590600869),(218,104466155495590),(221,32702359267591966461027046038783956510260336836612),(224,10846928735012546469922),(225,1720444884026638391),(235,819750800968704162),(236,1035923583082487970),(237,128655075508330),(238,1148554810351870127),(239,1035927981531652258),(241,508967238280585257),(248,195720653922372),(255,1486237360290619461),(260,1058459173606678686),(265,8191340772507713486999),(268,9408956492909703970936),(270,126941195826498353548836900),(280,1053968771340230803),(283,1053941830285353125),(284,128657222451259),(285,855786745484386458),(287,1148554810351927471),(288,2576145827361679730382131647528964),(304,1603409575885365445),(307,97318457409704),(308,8855482086162989105288),(309,1080987069898670284),(321,195720653479981),(322,71939794188730202729169068),(329,128655075131433),(330,1153061706769293471),(331,71939609680754869964038323),(332,12544601219522859647061),(347,1117025214377279707),(348,6936795519216956711033),(354,102761830924513524303659014),(358,2292152470062705267505270049783812),(362,71333670855770826777927844),(365,102264782405687),(369,13614057454504576884761),(370,9408767321931125080118),(378,9408767324130752495737),(381,4746633558828370686730265003573395),(390,4169459615448154169385),(391,112712626946228),(393,1720444883556876335),(394,61151749710963539121665049607547813957),(395,113262516822174),(404,195724143403081),(405,1121514519010992287),(408,579413369261873683508621492378),(412,4685981958111276548134),(413,8892402629444485013660),(414,1080992568865448047),(415,972882533544042632),(416,128655344173108),(424,8121057316),(426,1477242805352472646),(429,9408794353975390855252),(432,12215189656),(433,112163609419970),(434,2924897),(435,116561924391109),(437,349852647164885770433749009405572065624226),(441,12027664488512367419458),(442,12027736546106405347394),(452,963883583378350274),(453,1035941177416278210),(454,954876382378442836),(455,1035945575865442498),(457,12986944728737325310021),(462,70729097265500169176367258),(464,824258248886763667),(465,129207314833571),(468,855786745283059866),(469,911200644559031482935084433456),(477,124259109609619),(478,56826586140753354088908871572736049156),(484,1071983718196240547),(485,13245334258707493216329),(489,1053962723154026690),(491,128657491050555),(492,103366241099939),(493,186922681638989),(494,131956429430987),(495,131404995747998),(500,1843372),(501,986399931912011934),(505,1144042955796766823),(506,1612476689999913039),(508,140754200223957),(510,1153054011329044680),(520,1585320401457225801),(521,88255385108873683681992741),(524,22079512644),(525,1121523314097201315),(528,973128477820549521680449536004),(529,1080987069898653896),(530,819753549076562071),(532,124259512524978),(540,981902380739748003),(544,578493317627761946534930953163900851453958),(550,959373385271623826),(567,2892119),(576,195720653414436),(586,614085967338297850455674658953),(590,4746633558828370731771210086326426),(603,15101239468),(605,3210093796932524212246),(619,4787230566592647686698882890571946),(620,120409074081961),(622,873800593164091483),(625,140203907571893),(627,8302039254095380144290),(628,1745068),(629,1603343596931948585),(639,1144037465621479638),(641,129206710608035),(644,7969952806079697199240),(646,68312352435422232300568732),(649,34156139337734041719144480),(652,7969961814378463568008),(653,1071986469458731210),(654,1121518367436087494),(656,5172603775492121688178703755034760),(657,855787295843999891),(664,70126220825230486764150952),(668,1603340845535633449),(672,24025817095),(674,3449189),(677,1153061708111863998),(680,77077839584549566758051999),(696,5192928280499046461524916219601082),(702,140754200109225),(703,77078171670982737490329720),(707,3481959),(708,1148547112294113455),(716,195720251088973),(717,195720250826797),(721,1085496716369977517),(722,139653681938516),(725,140753663336629),(726,140753663074477),(727,689133216292995105),(735,616563660879389506245691367577),(736,9482684920208752599219),(737,9371999948312939389012),(738,9408825884121323061434),(739,855786745819873430),(755,118210252169363),(756,113261375971486),(759,5152326321579259692758757990015132),(760,508960089911664710),(763,140754200436905),(767,77682154866361648044007603),(768,1071985919098699949),(769,102265856147511),(770,1008919577906888800),(771,8560262138234816569415),(772,1040432131183288470),(777,139648178307125),(778,4169459615447751761993),(790,1153058407294771353),(797,1801509127295025210),(801,1085497814472343705),(805,2089303614319446410256819423412228),(823,14351864145614343290884),(824,16712081640),(825,16712081639),(826,77380661380294631497326750),(827,14794631044877875544068),(828,1612345296145539113),(829,140754200223897),(830,140204444623017),(831,1657386792662171689),(832,3514709),(833,3547457),(834,102816619479190),(835,76775460501638579655975074),(836,8080516169785152913555),(837,5704851492),(838,46734143561769),(839,1148554808875507893),(840,2555846080552074081696962081587204),(841,14942204997467551956996),(842,2555846080552147868674356565639174),(843,1040435979809480854),(844,109963645902920),(845,14610172612439680614406),(846,1153058409979502793),(847,3514711),(848,3416379),(849,8781708649257691013290),(850,1157545513039863977),(852,141299392331924),(853,109963377967176),(854,8191322758109136625814),(855,3416411),(856,3219749),(857,1541591888941272553707278082113540),(859,136351925076075),(860,13577312604388260913200),(861,13577312605488510935113),(862,103366375415972),(864,973127259929463663492323213316),(866,66526158331940),(867,3219787),(868,140203907711164),(869,12138236856667090534426),(870,106663500726289),(871,1697919189308506192),(872,1040435979809603753),(873,9408911456362869244086),(874,981891382267494490),(877,12064512921968861904900),(880,22079701060),(881,70730351788228314701947027),(882,66196474077746041871122582),(883,3187019),(884,873800593164091450),(886,423386199433461828),(887,544992186069606473),(889,119860995194939),(890,4169428084752130941001),(892,207264250781718),(893,119860996030548),(895,70729097265500168907931802),(897,873790697559441448),(898,140203907727582),(899,1035948324979753062),(901,927837191354384408),(902,1477307135977652241),(906,3514721),(907,873797294629208116),(909,119860995547220),(910,124258908332215),(911,22885007428),(912,115461271264321231934701630),(913,1157524621647749268),(915,66527366266918),(916,544992185599729702),(918,9408915954462790156347),(919,3416427),(920,126045016344620517864636420),(922,900826588974825544),(923,124259512541362),(926,99136086636484344456847433),(927,1540300897656692806),(929,1053948976305422442),(932,1148548761561784510),(933,128657491918932),(937,12080840759),(938,1144020968852832382),(939,136905372688571),(940,1008912980031717472),(941,873798394140835894),(942,954869784503271508),(943,104466155479210),(944,1058450378654703779),(948,963883581633183830),(949,1058466322244468931),(950,900826590115070006),(951,1153058408234557609),(952,136904701452441),(953,75264229494198190269325506),(954,616565172442510416798616461465),(955,12618036870511374032969),(956,382846104058011668),(958,140203907334319),(960,187473242865696),(962,140203907670206),(964,1062978720179380399),(966,67707815860218768370335880),(968,382846104058011673),(970,136904701550793),(971,140203907596495),(972,8892393622247847977167),(973,873798944970522770),(974,140203907621071),(976,128656283263048),(977,7600918846514423644310),(978,1153058409308496073),(980,210470662604424519479910858758),(982,1585336894333050960),(983,66526762426390),(984,103915124465826),(985,815249400364548244),(987,616558824954601489610138919048),(989,589329282504779927391449628818),(991,8670956110177086423214),(993,131405465313438),(995,972894631594852509),(997,115461338865827),(999,139650191786110),(1001,1071984270166769859),(1003,4169428084752600719433),(1005,1058466323385245879),(1007,129206710722738),(1009,129206912049330),(1011,67103463590368790980288686),(1013,76775054691294352141205650),(1015,8744815143515535458450),(1017,23690125332),(1021,927840490963058740),(1023,927841590474686518),(1025,29319587432475394031484953),(1027,9187383865151929393302),(1029,57430913249739798144680103),(1031,7416352313939464470676),(1033,981897980142665818),(1035,7010609527555859275949),(1037,1148549312122773662),(1039,1053958868621434964),(1041,193524851810384),(1043,1148547113099509926),(1045,71637488735172821102379162),(1051,116558433779765),(1067,123157517500512),(1151,1058450378587521197),(1152,594281949503896141948596985914),(1153,12215287929),(1154,846776797450502265),(1155,100066833408054),(1156,959366238378950809),(1157,8523301092793580413097),(1158,7969961829224420925593),(1159,8560329705973257412771),(1160,140753260478620),(1161,108207052178267416849866790),(1162,1071986469458452675),(1163,15033172059),(1164,14462598659850004201478),(1165,2089303612203088261587729672962052),(1166,2089281327771555914135819929124868),(1167,127007687327907),(1168,68312389428000567644946627),(1169,9187519002281500098761),(1170,15906726044),(1171,495452589698752585),(1172,71032583243129772234465454),(1173,3375225),(1174,881516070650737554236553428998),(1175,1004406083547447455),(1176,140204444598462),(1177,7010605019008228155546),(1178,109409528037479),(1179,140204444598494),(1180,1148554810352320734),(1181,12628761323979081256974991411682344964),(1182,102266259726501),(1183,130307900022971),(1184,123157382897760),(1186,1062978719374139562),(1187,1612350796187099174),(1188,14499483139698522718212),(1189,2292105426830165765949484571869188),(1191,14228693186),(1192,1035946124077498515),(1193,1085495069048692899),(1194,1071985917487964323),(1195,106665178718262),(1196,72846340934452039373889689),(1197,1794220),(1198,119859586490514),(1199,3468379745757912539161),(1200,69521425968616984666505402),(1201,227056533954630),(1202,123157517115488),(1203,554643080323193967415113736245),(1205,16175177884),(1206,1071985919434211494),(1207,22817710153),(1208,104466155479194),(1209,186922681409555),(1210,8120868884),(1211,129208120131762),(1212,1062978720179642575),(1213,23958560841),(1214,1121518367436087446),(1215,140754200305817),(1216,3481957),(1217,7248453705),(1218,140204444491929),(1219,195718774595620),(1220,7822369846291974095000),(1222,100617462005910),(1223,3449191),(1224,15906644140),(1225,128654941290555),(1226,1040435980078080169),(1227,3514697),(1228,8120729636),(1229,3252519),(1230,13208377722364716834889),(1231,3088713),(1232,1148538315932745878),(1233,66527836299334),(1234,3383679),(1235,3416405),(1237,136902687924377),(1238,140754200305879),(1239,14631256171),(1240,8670969634171383210138),(1241,986406529182982294),(1242,968391031162069145),(1243,22817710085),(1244,1153058408301666473),(1245,1058466323385409690),(1246,104465887043734),(1247,9482775000999272341679),(1248,1144036913717887150),(1249,136903694819497),(1250,3449209),(1251,14228742341),(1252,2941281),(1253,8375794705192021311634),(1254,3416421),(1255,3449173),(1256,196825936937063),(1257,1153058409979633880),(1258,544997683829129289),(1259,1657386792527724585),(1260,3579051200253008281620),(1261,1035941177416278213),(1262,1724948482781536336),(1263,70730351788226115544768659),(1264,8781695141208057897161),(1265,1153061707843354831),(1266,1153061707843297487),(1267,1148521271623344282),(1268,8781695141208057634985),(1269,1612358493171146790),(1271,1612358493171146822),(1272,2916357),(1273,846776247694041161),(1274,8080529691030267969683),(1276,5152326322788296183855921955012818),(1277,2892117),(1278,549711573879897610147098747042),(1280,12987016787982039982112),(1281,1612349146651091017),(1283,1535789601850638409),(1284,3383639),(1285,3449175),(1286,210562785665094),(1287,1148554810352296158),(1288,136904768675993),(1289,7969961829224152318098),(1290,180875971715142),(1291,3449161),(1292,71939757146614470708412578),(1293,8120868932),(1294,1585320401255981088),(1295,1040432131183239318),(1296,3481929),(1297,3448953),(1298,68312389355929228570542134),(1299,824256599686406294),(1300,71939646596776409353797790),(1301,67103463630901187827941534),(1302,9372067505057135509588),(1303,8670987650768714547362),(1304,71032767724088454567911571),(1305,77380144830941916288123055),(1306,71335294344902343740719266),(1307,1121515610670022728),(1308,8523400185181669712063),(1309,70126220951329077374369958),(1310,119860593516738),(1311,1071983718196175011),(1312,8560329682332281020552),(1313,1004422574141300882),(1314,571995401465880107155968999574),(1315,113261375897751),(1316,8560293671679284551816),(1317,9408807858725817925782),(1318,6936818042713390014618),(1319,1144037465285902431),(1320,14631256191),(1321,100067639099513),(1322,1540287703718486089),(1324,195720318197833),(1325,8120868937),(1326,186922681409561),(1327,71333560148283137287602345),(1328,12080971897),(1329,855786745685713044),(1330,13691756725),(1331,14315015698961427202052),(1332,14499618266382263214146),(1333,1603343596932210761),(1334,23892697124),(1335,196823789453415),(1336,59379332448276),(1338,9408915951165329825973),(1339,8043744285420178628660),(1340,1585320401255981136),(1341,4169459615448154374214),(1342,1117005968963780728),(1343,3481969),(1344,1540278906014588953),(1345,12101573072443377524806),(1346,12987016787981838770249),(1347,22817710157),(1348,139652607492155),(1349,1540282755446136857),(1350,17047437371),(1351,1540282755446136863),(1352,1697919189106991177),(1354,68312057278507104712540306),(1355,986391685037899923),(1356,17114800344),(1357,436900846606131225),(1358,1144016572148777128),(1359,436900846740365337),(1360,77077839544019371282784442),(1361,1477290636524396551),(1362,463922444504834121),(1363,140754200207513),(1364,124807321936022),(1366,186922681573396),(1368,1585329197751713865),(1369,1153021022355955860),(1370,1058458075168858268),(1371,136904768676041),(1372,959370086870974611),(1373,13577312604388260913193),(1374,23690125385),(1375,508960090515742793),(1376,104466155495574),(1377,855787295844245658),(1378,1612350796187099206),(1379,1153061708111864030),(1380,188026622558295),(1381,70126220951341722899071142),(1382,66526292525078),(1383,71335294326897291684176051),(1384,4169401061505099178054),(1385,1585329197751541785),(1386,495452590168531014),(1387,4169446102449645084745),(1388,7600878309168632758325),(1389,140203907670238),(1390,1008926177527169213),(1391,207264250781766),(1392,23690125380),(1393,8855491107651666583633),(1394,968378385771675801),(1395,8191327264458147291289),(1396,999917329071923353),(1397,569483248557709473859642834972),(1398,1153058409375523029),(1399,28253528132),(1400,1657386792662081613),(1401,12101424440460393652249),(1402,8855491124149307170868),(1404,139650057699387),(1405,1071986469458256035),(1406,1153058409308299417),(1407,5050909321196418182810300444950690),(1408,873802793596739734),(1409,6912925703),(1410,1144013272674140286),(1411,102266125508775),(1412,8855491120847215517792),(1413,139653009899579),(1414,1477227411921223688),(1415,9372026982009962094644),(1416,8855473082259450224692),(1417,487303126946697211152093293777500405628932),(1418,9187478468235586101401),(1419,911196413097301902847384584298),(1420,927837192025522216),(1421,972863841443676296),(1422,7748447757609664274568),(1423,12101964876264102830088),(1424,8781690634857772146863),(1425,103366241173661),(1426,129206710583459),(1427,129206710624419),(1428,124259512279187),(1429,186922681409565),(1430,128106796474565),(1431,14698389691),(1432,9187446923243293974664),(1433,8265114209413078630536),(1434,495210171447647959731914588167),(1435,549710364954050971720331018386),(1436,193520556818461),(1440,22951944199),(1441,202317723713553),(1443,180333329285137),(1444,569519823655680271254642270358),(1445,436900846606131229),(1446,9187518980837935972488),(1447,127008827916394),(1448,100065961246871),(1449,1148544913002586302),(1450,15033426016),(1451,1148521271623344298),(1452,64684431255924476971516053),(1453,3023205),(1455,574473699433001613256558190728),(1456,139653681234011),(1457,8781695141208057569449),(1458,188573156950054),(1460,959370086871089305),(1461,16712081577),(1462,136904701575337),(1463,911196413097328913449830744112),(1464,123160268906652),(1466,860289795624386715),(1467,1144045709810909342),(1468,16175079611),(1469,959370087273767065),(1470,1724175665335251888982071854546948),(1471,100065759117365),(1472,8670825501388973662362),(1473,8781695141206178521257),(1474,9371846808337248141397),(1475,13577312605487772540969),(1476,986404329086009398),(1477,1035932928931324066),(1478,1148548761762881719),(1479,1148550411768807614),(1480,131954214576300),(1481,1148547112294277310),(1482,1053959969072488543),(1484,1062978718233223331),(1485,112162736873636),(1486,954870333856481429),(1487,8486326530506013032598),(1488,1144046262788341919),(1489,65289890285396626838331528),(1490,124808261599429),(1491,1860043277261791305),(1492,4169459615997507575881),(1493,927846539149631651),(1494,5152286702359551268872271613378710),(1495,16712081624),(1496,1035952722691031239),(1497,7822234736652945916055),(1498,7600869301969377763383),(1499,66528037658660),(1500,128655344173177),(1503,5152195083914909636979437472039066),(1504,136903493492905),(1505,569507430690105025281710637192),(1506,126457461932231),(1507,117269973957713831009583108),(1508,1017933926738911415),(1509,94569275646117),(1510,104465887043750),(1511,559603305986690145413538037923),(1512,124258908299445),(1513,90717830389867),(1514,8855473100950074122326),(1515,17114800360),(1516,124258908332213),(1517,7859218298442515480729),(1518,104465886945443),(1519,27985092676),(1520,8781713157805590405283),(1521,11476992165),(1522,69521056871586679282237592),(1523,968374537145335961),(1524,968374537346662553),(1525,140200283398310),(1526,7221151909699457096928905128017938),(1527,9150409311109021220904),(1528,8781690634858308944030),(1529,1035941175671111782),(1530,8560149533948669902984),(1531,70125667485961969869537416),(1532,8855513644349823500479),(1534,1153061708111470767),(1535,1153061708111790287),(1536,1153061708111732943),(1537,855784546461147305),(1538,8781708649256550129839),(1539,812161209806789387997778976838),(1540,8671005658018787795112),(1541,67103463608383188885553298),(1542,927837191354384437),(1543,12215189557),(1544,837761893560393765),(1545,128656686538946),(1546,71032472540147332377280711),(1547,102266662019124),(1548,1144016572014460980),(1549,128654941085748),(1550,1153061708514418895),(1552,139650460450868),(1553,102266661724212),(1554,128654940790836),(1556,139650057068596),(1557,1148544913472209071),(1558,963877533245440151),(1559,968378385771577491),(1560,1071985919098437788),(1561,140753260732597),(1562,131956026589296),(1563,860289794953273506),(1564,75264155603631956639121576),(1565,1144016572014461080),(1566,633902376736029476273035395222),(1567,8744603467186022228116),(1568,9408879931715770310831),(1569,968391030021103769),(1570,1085498367852232874),(1571,8781695141206715383966),(1572,9408884439712907468966),(1573,1085494517682479270),(1574,8043627195683594125458),(1575,9445881488109351452819),(1576,584378731125942617324121309343),(1577,136351657132084),(1578,117659824758870),(1579,117659958976598),(1580,14295736507),(1581,140753663336635),(1582,139652338770006),(1583,13691756731),(1584,539799590273130441112164728978),(1585,1153061707843092655),(1586,106663836426386),(1587,8080547703229284343963),(1588,1148544913472151727),(1589,3579078225700204445769),(1590,140753327792309),(1591,128653061988458),(1592,12215058553),(1593,136904768659657),(1594,9445854494003337429145),(1595,77380661380285835404099735),(1596,77076621919280773914279994),(1597,9408915964910835785879),(1598,1148544910854865071),(1599,92370051023005),(1600,524941287118136382576026362002),(1601,127008827957394),(1602,855784546662473897),(1603,1148547112495603902),(1604,1040432131384615062),(1605,8523364145386782736542),(1606,1040435979809628329),(1607,1612349146650828847),(1608,1076489519061254295),(1609,1144032517013389438),(1610,999917328065290387),(1611,131406606360739),(1612,1144027566728003710),(1613,436900846605959188),(1614,1040456322922242199),(1615,8781690634858913095846),(1616,76775645036653652596973747),(1617,9408807860375689478291),(1618,1040449724778561682),(1619,1148518521434792089),(1620,9408879922918737649830),(1621,855784546259771542),(1622,1148531167764930743),(1623,106664910282911),(1624,508967238213476393),(1625,1148540514955804839),(1626,140203907522741),(1627,631421359645193179217444257938),(1628,70125519893996081396629640),(1629,68312057359575746430124178),(1630,846776247359185044),(1631,999917328065093779),(1632,1148547113099706558),(1633,117659959255191),(1634,1144019320927740062),(1635,842270998262964375),(1636,13135162773048992120900),(1637,131953475919984),(1638,9372063005311704694879),(1639,139650057355305),(1640,139650057699454),(1641,8855473093253559672903),(1642,9372026976514685665375),(1643,128654941290602),(1644,140753327841467),(1645,8633886966795087814724),(1646,103371791689222865969561694),(1647,1080980472224153669),(1648,131953476173936),(1650,126455918035046),(1651,136351522422809),(1652,65289816489409283917758600),(1653,102265185853589),(1654,1148531167496429731),(1655,1062978719843868847),(1656,139649252049017),(1657,116560447733844),(1658,139650191573113),(1659,136349643374647),(1660,16644489368),(1661,1148531167496462499),(1662,136349643374645),(1663,120410684645538),(1664,17047568570),(1665,120410684907682),(1666,16644489269),(1668,72543150109230114912059504),(1669,8228234263954539790498),(1670,837768498012176421),(1671,100617461989524),(1672,8191327264457073377426),(1673,113812272791734),(1674,140752186679461),(1676,139654621249656),(1677,628946084140266739667870007454),(1678,75263823593768775060996251),(1679,8707921659766834151599),(1680,1144027566728003643),(1681,918837140468826260),(1682,579418205223442587853668991122),(1683,1117024664688427076),(1684,9445881514501926084833),(1685,13423386818),(1686,8634062630276407222431),(1687,8670969634170376544442),(1688,113812474093747),(1689,117659825143894),(1691,549711573879897606298606723251),(1692,99517749035165),(1693,139652204683348),(1695,6936791021112001437803),(1696,1148554809949610209),(1697,76775054641736061723590750),(1698,102265856147509),(1699,8670987643621016510623),(1700,14093884489946423287863),(1701,628946084214071732561583390922),(1702,136351925567546),(1703,14228717765),(1704,16175079605),(1705,837769598329880634),(1706,77380661380309477790277847),(1707,873798943896707223),(1709,9408825884671951364297),(1710,14698455234),(1711,8707921672961711890605),(1712,136351522685048),(1713,136351656640553),(1714,136351657033848),(1715,1058456975657246874),(1716,117660227297366),(1717,954863188641259604),(1718,8523251546600273993878),(1719,4259921489376436367726610256509558702332755972),(1720,116011228913830),(1721,103371644043204984734203962),(1722,581897108391433735659549286578),(1723,927841590474686505),(1725,1062978718233108643),(1726,8781713157804248031390),(1727,127007687352483),(1728,16644489396),(1729,846776247694762153),(1730,9408879933363896836265),(1731,4787230565383721957163943314432159),(1732,136905372688565),(1733,1053941276435390516),(1735,126456320483430),(1736,131953878622320),(1737,986392784549568666),(1738,136355146301499),(1739,128653061480472),(1740,106663500767381),(1741,136351657132152),(1742,136355146842232),(1743,72542522829856867729309832),(1744,193529079644177),(1745,103371644043211582743494740),(1747,103371643980144688172294198),(1749,128657894359136),(1750,103371644043195086847918174),(1751,139650057355385),(1752,8670956106328527184019),(1753,106663500800151),(1754,1035950523265114306),(1755,927845989125308574),(1756,123157785600096),(1757,46733808017449),(1758,945856539209826452),(1759,126455918166118),(1760,139650191917182),(1762,1058450378587398298),(1763,103371644043204984465768502),(1764,628946084140266739667064602770),(1765,39549320100205198233345256197312585897),(1768,1040455773703495846),(1769,124258908332179),(1770,8080529691030267969695),(1771,1053942376886517823),(1772,8634112146777865838632),(1773,139654621200510),(1774,1148554810351902895),(1776,9445818463006825767088),(1777,12215189625),(1778,1040455772025512107),(1779,102816485318825),(1780,4685981960310501318729),(1781,70729982767761952366329962),(1782,8265096218101628436561),(1783,9372026984762365960366),(1784,1004423127856865454),(1785,855786745148760218),(1786,970579147049783329211019296774),(1787,986404329623085229),(1788,139653681725498),(1789,116560715833428),(1790,11275534457),(1791,75263823593768775262331042),(1792,128654941036650),(1793,102266662223999),(1795,128654135730282),(1796,23623114769),(1798,2854834343872097859406036948315810977285292168),(1799,8080588238375783645354),(1800,581899224159214536245994938515),(1801,116560313131092),(1803,927843789497942123),(1804,927842139895029918),(1805,109963243364424),(1806,999919527894032538),(1807,1053968770736283795),(1808,92369177714712),(1809,126455917781094),(1811,846779545692692634),(1812,109963243618376),(1813,4169401056556357165081),(1814,15906726107),(1816,140203907703006),(1818,102266796572730),(1819,1153061708312797359),(1820,193520556818463),(1822,128654135607349),(1823,631414709925937440259013025928),(1824,1148548761762848943),(1826,140203907309743),(1827,855784546662342809),(1829,77380439942808953041780888),(1831,8781708649257691111597),(1832,1080995317913796767),(1833,72241656596165144261968018),(1834,193520556761119),(1835,77077876482523720678924424),(1836,130857656082643),(1837,12544740833311136612406),(1838,128655344189561),(1840,128655075254378),(1841,8855274891438910292004),(1842,77077913403062056788910255),(1843,1053965468308422689),(1844,131953610522736),(1846,102266662223930),(1847,111228038350008171214241850),(1849,76775423189271131501961252),(1850,103371791662201263306391574),(1851,1657386792662163497),(1852,628941247625191875337679388780),(1853,70730056464659653896028246),(1855,628946083771246275505362763902),(1856,128658297012326),(1857,139650057568382),(1860,594281949503941184542879891558),(1861,102266661453849),(1864,4169446102449846394953),(1866,927851486079336520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe403a862304d1 0x33140f647f79426 0xba4052808f09ea 0x4b43208a971462) (w 0x18643ed842f0fee 0x4ec022852d0a56 0x13d419747f7803a 0x2a5c51882e90416)) (q (w 0x11e4509812d0c82 0x1864295852d0fee 0x743ed842f0276 0x1f6e7168cd88277) (w 0x4ee00e87750276 0x9ec4ab82af0e05 0x10bc30e85c104fa 0xa846bb45c18fb6))) (q (q (w 0x1dc01b807500e6 0x14ac30c80390e06 0x384451847038a5a 0x4b432089bb05da) (w 0x17043ed86190e06 0x13c45d58b9e8b83 0x9d458a80ed15ca 0x7409d85c08eeb)) (q (w 0x17060768a268277 0x1a1a3fbc31904d1 0x4ec137850300ae 0x12aa09dc01d085e) (w 0x119c1a2868796a2 0x375a4a1c42f08ca 0x372a390c7210c5e 0x18f4255825f05c2)))) (q (q (q (w 0x291c259895b1976 0x119c1a2838101d6 0x10bc13d8a1308ca 0x29fc3178b16929b) (w 0x255e19e87210eca 0x23ec45a8e9111ed 0x4524b4c8f111d2 0xea412f82d503d6)) (q (w 0x256c25080d302ea 0x16544ab4115896a 0x131c27a8df1022a 0x187413d8a13129a) (w 0x15bc2df8629085e 0xb9a08ac01d1422 0x3ac320807d065e 0x10bc23284670716))) (q (q (w 0x22242cb888a85ab 0xa9c6c58874929b 0x255e4ab898b929a 0x3a4443e49a9898e) (w 0x27b644388851116 0x14bc0c789a905a9 0xbb216ac61912d2 0x256c250864103fa)) (q (w 0xb541a384651be2 0x65421781150c32 0x15bc4b485bf0c52 0x136409d801d1422) (w 0xb564f68888822b 0x212a2dfc5750c55 0x218c444888b1962 0x23dc1f98cb09353))))) (q (q (q (q (w 0x21e447888fb10c2 0xa9c157884893db 0x26a619e89a913ef 0x27b23e5c2fd0f95) (w 0xddc50987cb1352 0x39dc42c49ed88ca 0x128437f49ff91da 0x10bc4d482fd0f96)) (q (w 0xfcc18646ff8eea 0x23ec447886111ee 0x27b437f830d91e2 0x10bc08a87750b7e) (w 0x4ec2d2813b003a 0x21045718802822b 0x238c43988af1cce 0x40e08185bf8c5e))) (q (q (w 0x1bfe13a83191805 0x13c427a800d1a15 0x169408189688eeb 0x18ac2b786ff0eea) (w 0x7413a81150276 0x2104163885a8207 0xd0c5fb47cb8c5e 0x64c5f24343876a)) (q (w 0xfcc6588e7310f2 0x23c447d886111ee 0x45409d81030f96 0x12ac03d8c128207) (w 0x119c4a18b5101ee 0x14f47444803885e 0x1d8c4c7862b0ade 0x25a24a1c33d0e42)))) (q (q (q (w 0x250e4a188c51386 0x29fc29e89ff11d5 0x1c843b18765131e 0xda44a1830d067a) (w 0x131c27a80f708d2 0x10bc08a81031006 0x108a081c13b003a 0x383a08ac40b0966)) (q (w 0xd2c62f8077031e 0x3d452381150782 0x1c7413a847908da 0x1da0c7c6ff085e) (w 0x2ec41a38685038a 0x1a120e2c47908c2 0x13c427a845f0bd2 0x1c7437f81c5031e))) (q (q (w 0x23c5e1418f885e 0xbac6f98a63014a 0x11b407b807902c6 0x11f423c80451a3a) (w 0x399c5718516838b 0xb5443f430d91c6 0x2724317830c8783 0xc3619e8e890a7a)) (q (w 0x712211c9691189 0xc3462f80d106d2 0x387c25984b512b6 0x7423c847d085e) (w 0x399c5718514838b 0x2e1a186c62f11c6 0x216c571835705c6 0xb8e47988af1082)))))) (q (q (q (q (q (w 0x11f40ca818f0f95 0x387c08184790846 0x63e09d801d085e 0x1c843b387150619) (w 0x11e423e81c5098e 0x3a444274195803a 0x215c15782e310ba 0x63c1e0819519e6)) (q (w 0x11e4211833d1d12 0x10bc70f810308fa 0x12aa081c13b003a 0x52c06a413b9826) (w 0x2f145d8859281ab 0x32ac234824d04aa 0x380c741418f81da 0x15c079879a832b))) (q (q (w 0x654281826d131a 0x10bc3ba81c9031e 0x74081802909e2 0x954351807480af) (w 0x9dc13c832d049a 0x63e15082a30c32 0x13c402b845f1c32 0x74081802909ea)) (q (w 0x656163883280af 0x284461d41c5909a 0x10bc02b8c090aea 0xe202bc103003a) (w 0x63c4a88377039e 0x11e421780ed08d2 0x2be40f1884c831f 0x338467285b91832)))) (q (q (q (w 0xf3c6a5859519a2 0x1c0c39b82771426 0x13d43ba818f12a2 0x40c01484f11812) (w 0x10bc02b84791386 0x15e0818d01003a 0x63e4c683171379 0x1f1440082411121)) (q (w 0x1452120c5b90f06 0x18cc12042e38036 0x2d546fd8d8f1b22 0x223c15388788483) (w 0xe6a120c241061b 0x16742cf871505c6 0x2d45d48767142e 0x21ec1ab84170386))) (q (q (w 0x364431985b91122 0x36e40e1cd8f1bf6 0x1dac073875485c7 0x984541836908d2) (w 0x2ac43888545142e 0x231447488fb116a 0x10bc120850305c6 0x29ac471424183c2)) (q (w 0x3402130c8e51156 0x7423e8a110482 0x40c0148057098e 0x131c0e187ce8483) (w 0x90401481e100ae 0x2c2c44c41c38206 0x28420e1c1030386 0x11e44e142418ade))))) (q (q (q (q (w 0x70e00e81c305c7 0x38d219ec5751421 0x70c02b81030c66 0x15e0e180571b82) (w 0xedc1da83e504d5 0x70e16388468207 0x2f1434343b590c2 0xede217846508ce)) (q (w 0x12aa1f2c27b1649 0x15a22fc42f1a3a 0x293417644618eae 0x291c30c82a48d0b) (w 0x168c2c8832d0bd2 0x19144ad849f0446 0x13c402b86670b42 0x74230802909ea))) (q (q (w 0x168c2308d008b47 0xff42b58a9c8b47 0x15c2d186670d3a 0x15c6c4801d08c2) (w 0x98c0e481f480af 0x11861968db687fb 0x168e07687a315c9 0x1a1e01d803708d9)) (q (w 0x2fe41ef840308bd 0x1f6c32b8053063a 0xa4279865d126e 0xa600e805709e6) (w 0x198c6aa805b0c49 0x7402b84f30052 0x1e403d8928803b 0x16e33487da8053)))) (q (q (q (w 0x231200ec4af0039 0x2f8c143445f970a 0x27d234ec26f05ce 0x19a44bf46a384fa) (w 0x1c8609e82ec8e07 0x155a3b2c75316fd 0x155a3bac3890072 0x202a3c1c555080e)) (q (w 0x256c62f8df70e3a 0xffc2a947a38966 0x1f0c2a947cb8806 0x249456748038aae) (w 0x24a654188ae9017 0x134c6a4803f0ec5 0x1f8447b88af15c6 0x250e5068d48807f))) (q (q (w 0x21fc4428ba910f9 0x23343cf803e92d3 0x26a63178e78807f 0xfe4d4803f10e5) (w 0xfe01f868b1155 0x23146f689dd1a91 0x25a401f88b71176 0x250c445403f9316)) (q (w 0x233c4728cd511f6 0x7bc2d88193007e 0x72c12f83690aaa 0x15940f087e7069a) (w 0xea42f6403f803a 0x256c1a284a70aa6 0x1dd4405803f04bf 0x187413d827d04de))))))) (q (q (q (q (q (q (w 0x256c1b38df70e3a 0x742b284b50966 0x1d746f48734807f 0x2d3c3aa80170eb2) (w 0x277a345c5290a4e 0x1dd6292868b0966 0x7d201fc01d007e 0x26a6315898b874a)) (q (w 0x135a4a1c4d31285 0x256c25a8925040a 0x1f9a26bc4b318be 0xde412f85570396) (w 0x37dc30e84d71942 0xfc00e856512b6 0xec01a83b2937b 0x12cc6ae826b13be))) (q (q (w 0x26f429385290a4a 0xfe00e8565007e 0x26f66f5862f1609 0x156c3dd81871ba9) (w 0x61c6ea8c469393 0x39e20e8c55503a2 0x25a673d89691286 0x233c47d89431115)) (q (w 0x2a0a4a1c11d12d2 0x17c445744198832 0x17c42da8b848be3 0x217434688b08be3) (w 0x23a22f8cb0f0be2 0x16d445f49699612 0x25a42f888c1118a 0x91411985951286)))) (q (q (q (w 0x16544a1424583fa 0x15542d882490466 0x1f9c1b481fd048a 0x317c34e825f0a62) (w 0xfc0d6871d0966 0x256c6fb861d1942 0x2bfa0d6c4d7003a 0x129c1d482338bda)) (q (w 0x256c6fb84d7069a 0x188c08789bc848b 0x5d412b822b0c8a 0x12ac03c81fd1986) (w 0x15342a483450fce 0x11c1b381ad048a 0x317c34e80d30e3a 0x12d425989df007e))) (q (q (w 0x37dc30e8ca104f6 0x34e26b801d12b6 0x34c2b183790a61 0x37dc38e861d1942) (w 0xfc00e895b09ae 0x1a2c01d8c3881a7 0x12cc6ae826b13be 0x34c29385290a4a)) (q (w 0x17b201fc01d007e 0x34e2ab855304a6 0x211a087c1d30539 0x22d443c88610f22) (w 0xfac08a41ad918a 0x9f46508e530706 0xd9c6fb861d04f6 0x1f403d84b312b6))))) (q (q (q (q (w 0xfc08ac01d09ae 0x92615388728457 0xd9e317825f9112 0x201c1b38753111d) (w 0x18742558cc304de 0x1e8c0ba8df7132a 0x1e0c3e584b512b6 0x8ac2b18a290bb6)) (q (w 0x7401f807d00f6 0x4b411d895a8457 0x1864293852900ee 0xfe00e803f0456) (w 0x1c7413d8ca51a39 0x14a4343422b8c3a 0x914069423b8a4e 0x32841158ca5093a))) (q (q (w 0x1c7439b89df04f6 0x256c259842f09ae 0x14944ef823a8457 0x8ae259842f0456) (w 0x11e4291823b0229 0x8ac1c3846508da 0xfc21784b318be 0x34343403f803a)) (q (w 0xe0c4904115801e 0x238c49488f28457 0xe401d85568477 0xfe3ab803e848b) (w 0x12ac405834501a5 0x10d430e82e1096a 0x10dc6e943a9848a 0x30c40398b7687d7)))) (q (q (q (w 0x156a16fc2df1016 0xd14119825504a2 0x12ac25a82df1b92 0xea430e871d05c2) (w 0xa84197423387d6 0x33fc01b803900e6 0xfac119861b086a 0xbf41b3830c8467)) (q (w 0xe8c5d5818705da 0xfc119827b123e 0x9542f642df803a 0xc5c09582de85c3) (w 0x247c1d182e10aaa 0xfc00e823304f6 0x61c59782ec85bf 0xe243dd855b0256))) (q (q (w 0xe8c17082df0ac6 0x5413d891f0e6e 0xfc00e83eb0466 0xec1d9868a8467) (w 0x253c13589df006a 0x149429485270966 0x8ca16fc01d0466 0x7416f85630eea)) (q (w 0xc5c1ef85548467 0x10dc12242df9006 0x38744ef430d886a 0x187469b807686cf) (w 0xfc1198d0307d6 0x127610082ec8753 0x9ec259895b18be 0x100c1ff83c8894f)))))) (q (q (q (q (q (w 0x187425284a68a47 0x25521d4c3a904f6 0x23ca252c3cd0bb6 0x18bc3cf87e11ade) (w 0x269c38786f1134a 0x336c2cb885c8a93 0x261c1ab819d0a66 0x26043d08549161e)) (q (w 0x2e142d2843f0dee 0xa1c61c85a5015e 0x156414d81cd015a 0x39fc2df85a48a93) (w 0x151c1d082a101ca 0x15242b2856301cb 0x2a5c110832f192a 0xfc4ad8c5f042a))) (q (q (w 0x149430c807d00f6 0x100c1ee894f07c2 0x1dc09684ab07fe 0x185c00e85290a4e) (w 0xd9a01fc2330752 0x1d5c01f4233825a 0x74c5df403f895e 0x1ec30d8d030952)) (q (w 0x1c740c4436780fa 0x154c2b283670c3a 0x1f46e884050812 0xbba0c4c03f003a) (w 0x329440143318662 0xe2451f43678a0e 0xbbc16f82550ac6 0xd9a103c00d040e)))) (q (q (q (w 0x12846c94367895e 0x346c25785071472 0x7401f83eb1b92 0x141c31185fe8743) (w 0xd9c1d0805b0fb6 0x7430e83eb007e 0xe8622988ce86cf 0x285411dc23b117d)) (q (w 0x22d21d4c62f119a 0x234c47488fb15a2 0x34c1b483790752 0x741f58073098e) (w 0x6241b384f509ca 0xea422f40d3807e 0x2bfc2b2856306d2 0x59c26b85ed01a6))) (q (q (w 0xd9c03c84e509ea 0xfc2638bd90e3a 0x1faa069c01d0312 0x10d42178dc900b6) (w 0x741f5803f01a6 0x7443b989c880b7 0x1e40b38dc50bda 0x247c39b84a9040e)) (q (w 0xfac02d801504f6 0x16e01f801d0312 0x34e20284090aa5 0x16a0c4c4531101) (w 0x2f8c176405b8eae 0x1cc13e8330840f 0x19a4312436780f2 0x1a8c03a43a98912))))) (q (q (q (q (w 0x1a8a1f5cdef049e 0x311c2ac80750496 0xb842ac43eb87d6 0xe24170c3eb062e) (w 0xfc26f84e10752 0x16c29285290a4e 0x8542a443eb803a 0x1a24313864112b6)) (q (w 0xcc44a7832f039a 0x102403b8559025a 0xb8403e84f107f6 0x149c30c8617007e) (w 0x7402d85250a52 0x117431542e187d6 0xfac17084050a0e 0xcbc19842e1807e))) (q (q (w 0xfac597868487d7 0x4b429285290c32 0x158c02d84af0d16 0x3921f5c01d05c2) (w 0x14942b1868b0aca 0xfac02d8619003a 0x3963ab82e1095e 0x394095816706cd)) (q (w 0x16c29385290a4a 0x154a01fc01d007e 0x3a02dc5e30706 0x91402d82df1856) (w 0xecc1f3826a81cb 0x16c430a8735129e 0xd43ae80770ab2 0x5c3ac803b0072)))) (q (q (q (w 0x740728527169e 0x24da072c4af007e 0x7401f82e18bc6 0xfee072800d07d7) (w 0x2a22ec31f1855 0x7401f845d05c2 0x176430a874288bf 0xe3474a80170b62)) (q (w 0xfac007860517e2 0x117c00e803f08ba 0x150c49b43eb895e 0x742b1803f07d6) (w 0x50e0a1817487d7 0xfec1f582e10019 0xfc00e845d08be 0x1d41bc87d285c3))) (q (q (w 0x2b6438b43798bca 0xd41a1848f0d1e 0xde400782450076 0xfc17084f7003a) (w 0x16c430a8b4e8687 0x311c74a8017048a 0xfee0078605071a 0x19741fd831f18c5)) (q (w 0x13dc257801d0686 0x7421a1c03f05c2 0x9ec0068cfb0bca 0x197463141d18a52) (w 0x117e00583fb863e 0x13dc00e81d10686 0x275a1a1c03f05c2 0x12862cb8a6b16b6)))))))) (q (q (q (q (q (q (q (w 0xec20b88270e86 0xe3474a8b19002e 0xfec00786050bd2 0x158c2b284f7095e) (w 0xfc170801d0686 0xe242f28a3e87f7 0xfea26fc015001a 0xd0c2b184df08be)) (q (w 0x7417084f309ee 0x149c2aa42e1807e 0xb942f2807503aa 0xfc00e80e509ee) (w 0xb92072c2e10522 0x3941f584f718fa 0xb8413a8291003a 0x74c5f540e5807e))) (q (q (w 0x1a8c32e8c4e8687 0xb8418e834301ca 0x311a072c03f003a 0x198c6ee8c1d0b9e) (w 0xfc00e80e50aba 0x39432e805281cb 0x14942f640e5807e 0xe403a82450ab2)) (q (w 0x32043d940398076 0x73451d86d0848b 0xd0e2ee8b6285c3 0x26e21f5c4f713c5) (w 0xd2c54a43fb8906 0x12ac09d8013002a 0xd2e193865102be 0x145222fc5750c4d)))) (q (q (q (w 0x30422744e188de 0xc9c18b8bf48183 0x9fc3f144e59a26 0x2c6213fc013002a) (w 0x3c01a45439aee 0x13e400745498016 0x734134454d89ee 0x16fe13b891e8b4b)) (q (w 0x35b22e7c32318c5 0x19745fe45db8646 0x17b629383888bbb 0xbb22f8c5e30da5) (w 0x9bc69182f90442 0xf4e1e982128bff 0x14d4529819d10ed 0x386c45946898a8a))) (q (q (w 0x974344873b0d72 0x16e293805a8d13 0x8ae293822b001d 0x1a2e2cb86cf0c41) (w 0x72c2aa85ed0ab1 0x32c443b45ed8bca 0x1ca347c8f510be 0x183a34ec5270a52)) (q (w 0x7de13281f7045e 0x22b447089d511d9 0x183e09484aa84cb 0x251c2fe82170825) (w 0x159c0f742178b66 0x149c29480748827 0x10c1d946cf8c3a 0xc8c14f45738ae6))))) (q (q (q (q (w 0xde429485548da7 0x7fa38bc5670396 0xc7c40b41ff87e2 0xffc1a2813a87e3) (w 0x1d5e0288c3e8e6b 0x95a3acc04116bd 0xff23b9c1ef014a 0x9dc15247758082)) (q (w 0xada0e7c323039e 0xc8432d42b78abe 0x1e8639a84aa8abf 0x22ea3d1c1cd1891) (w 0x267445e426184c2 0x1eee45b88c1114a 0x186c254893319fd 0x15ec0ff85328953))) (q (q (w 0x2ac41b28a6a83ff 0x23e447388c306cb 0x23022bdc8b311ea 0xb141a847cb9bda) (w 0x28843a389a71546 0x22c23e9c6210e9a 0x1f4c43347e194b2 0x1d1c4e687e113aa)) (q (w 0xe4c1d047d38c42 0x165c3e947e19162 0x143c57187cb0fc2 0x282438a82611b42) (w 0x1d1c3a2874f139a 0x131c2bd86211a4e 0x29822bdc4b109e6 0x22da3e9c57b0ace)))) (q (q (q (w 0x1f863a28a0908a6 0x238c43782c5176d 0x1ea45db42c58fb2 0x114c09c87d110d6) (w 0x114c4664139887e 0x1f8416285110272 0x1a8c125855906d2 0x1f4c0e883790126)) (q (w 0x15ec27c84f71a4e 0x1d1c4d3831f0bca 0x1c546d087451412 0x131c27986210e9e) (w 0x159c5c140938962 0x24e0498cca8273 0x72c351808f0ee5 0x179442f85670e2e))) (q (q (w 0x24c43b82bb063e 0x18dc608408f8af6 0x114c6b44093976e 0x159c0e5855906d2) (w 0x18843a28a090126 0x131c2f283411c02 0x74631b889e8127 0x13cc04982c591e6)) (q (w 0x23c6ce808f0af6 0xa0c5438690811f 0x299c06e866e8127 0x115412d894b02f6) (w 0x5f44b18b3906e2 0x21ac5b7853f15e2 0x21bc57a8d8b10e2 0xafc43987bd0ef6)))))) (q (q (q (q (q (w 0x161c53f8747139a 0x36843a28a090e9a 0x332c310874f0e2a 0x2a6054889282fb) (w 0x13cc04784c702f9 0x1b0c0fd81fe8683 0x402786930dd6 0x1cbc5f6859b0b32)) (q (w 0x16cc41287a7139a 0x647c859711de 0x6cc32585c71119 0x1c9422a894701ae) (w 0xdc441287a70dfa 0x7ee2d98ad506de 0x8d424c8ad50002 0x131c27988d11696))) (q (q (w 0x23bc2d984b11186 0x1418f82cf11f2 0xd0447a88e710ee 0x23e25884f3011e) (w 0x12a44b8812d0d9d 0x35b21a0c31f04de 0x35c159887f04da 0xde4191887e86f3)) (q (w 0x22dc31086f90566 0xde625884c709e6 0xb32254c6371131 0x7c4eb819b01ba) (w 0x22441a98139109a 0x165c53581f10b32 0x176a00fc2351cc6 0x18dc00f40dd84da)))) (q (q (q (w 0x27342f284a91672 0x1d3c38a874d14fe 0x2d043a389a7136e 0x282422a845306d2) (w 0x1c546d086210e8a 0xde431084c70e9e 0x13cc6b4808f0682 0xd040e8808f0682)) (q (w 0x374730401f811e 0x7c466845501ae 0x131c31087451412 0x367200fc08f09e6) (w 0x7e00f808f0682 0x5ec325825b1275 0x16cc4a3867f0bfa 0xfd4669836f0b2e))) (q (q (w 0x114c22a8b390b32 0x99466e89f10f76 0x29fc3a389cd04c2 0x1d14504874d0b0e) (w 0x18843a787151b42 0x1b5c12d81a081bb 0xc5433f85fd02f6 0x2edc0f885b3128e)) (q (w 0x22fc46088bd0b2e 0x29fc3a389cd1176 0x4e6310874d0b0e 0x66e13782fd050d) (w 0x23a0d0c3f51625 0x68443d41d18336 0x1b4a0d0c6371136 0x7440d0826584da))))) (q (q (q (q (w 0x2edc0f8819306a6 0x36843a68587139a 0x269c4db874f0e2a 0x4e422a80d70e8e) (w 0x2824263808f0502 0x7c25886210e8a 0x66e0c9819a83a3 0x23b41fa85990179)) (q (w 0x161c4e681d111ca 0x1d3c38a8da10e9a 0x26dc11a80dd0722 0xa0409c8747134e) (w 0x1d1450484c7011e 0x7c25884f30c42 0x167c0cb8350817b 0x38406f81bb1236))) (q (q (w 0x99444440dd86de 0x2ce41fa8a8701ba 0x2f447988e311d6 0x114c22a8b4101ae) (w 0xa0411a8139136e 0x161c3a389a7011e 0x36843a28a090e9a 0x7c310874f0e2a)) (q (w 0x1b6a05ec4b1098e 0x103c2fe837304b6 0x1a2c578859706a6 0x33247488b39158a) (w 0x232446688cf17aa 0x2f4465878f116e 0x29fc2c387151b42 0x1d1c3a6874f139a)))) (q (q (q (w 0x7c25884c70c42 0x35c13240bd89e6 0x18843a28a0908aa 0x165c0cd8534832f) (w 0x1418f81fb139a 0x13cc46888f911ea 0x23c26388ef0962 0x17b200fc01f017a)) (q (w 0x9b463e408f8aca 0x7c07280a8817b 0x105c250419b8962 0x1a6431b8899109a) (w 0x2d6c35c41d1811e 0x742b18bd684cb 0x66c0e8801f0962 0x7427984f701ca))) (q (q (w 0xa4a0cdc01f0962 0x216c15d8873017a 0x12c400e84f7011e 0x26ac420408f89e6) (w 0x21cc15d885b057a 0x2f43b881da83a3 0x740cd808f03a2 0x39416284b1003e)) (q (w 0x17b200fc01f0962 0xb0c428408f8ac2 0x1b1205ec8c310d2 0x66e45088911a1a) (w 0x2e8c0a3c14702e9 0x13cc258849109f2 0x18dc6f541d1808e 0x12c405e819b03a2))))))) (q (q (q (q (q (q (w 0x66c191877c8337 0x7c27b808f1c8a 0x193c306408f89e6 0x2940d78257045e) (w 0x98c0e584130bae 0xb0c42940a592a6 0x216a0cdc8d110d6 0x18dc47a88730586)) (q (w 0xadc72280a51a9a 0x7c271801f011e 0x296722801e811f 0x197c2718e371205) (w 0x294002801f0bae 0x23e04784f30962 0x1564048839f1465 0x1574128824713a6))) (q (q (w 0x23c00e823f0cc6 0x13dc258801f0bae 0x22dc2638ade803f 0x21fa047c4b109e6) (w 0x178459080918566 0xda404740a58a4a 0x12c400f8621014a 0x18fc5e582b8811f)) (q (w 0x92c618858d00ba 0xda44138b211b0a 0x14942f084c708a6 0x29600f87451412) (w 0x159c0cd8d7117a1 0x15541b48a83114e 0xacc44081d512da 0x17842a580a51192)))) (q (q (q (w 0x288400f852509e6 0xacc0c440a58e9a 0xc8c128882706d2 0x7c27984c7014a) (w 0x222a052c7451412 0xda459081898566 0x1d1450480a50742 0x149427985e1098e)) (q (w 0x23e310808f003e 0xda46c282af10bd 0x2344292888d08a6 0x2a0c45940a59412) (w 0xda429283430ace 0x1b74157885f1b0a 0x1494263888d014a 0x29625888c309e6))) (q (q (w 0x2940cdc9bf17f9 0x23c47c801f11ce 0x23c2f08e64811f 0xacc443408f803e) (w 0x240c4df8c32814b 0x13cc00f8589000a 0x23c00f819b0962 0x164c2b18c14811f)) (q (w 0x94412682df104e 0x178427c84f709e6 0x66e258801d0a4a 0x72e29285650685) (w 0x740cd865d0a95 0x7e00f808f0962 0x13dc047c2b30ffd 0x385a0cdc21909f2))))) (q (q (q (q (w 0x1d0c0cd829105ca 0x342f4803b104e 0x153427c84f70016 0x16f429f419b803e) (w 0x1d1c4d38a8701ba 0x2474310874d0b0e 0x37c1b8836f01c2 0x1d3c38a802b1672)) (q (w 0x1d14504845508a6 0x642798769098e 0x12c41c686210d9a 0x13e427b800b001a) (w 0x138c5da40198a9a 0x2c3ff8019002e 0x13dc27c800d0a9a 0xae4c687fa8033))) (q (q (w 0x30cc136864f0549 0x18dc3a182bf0ff6 0x15340058a470bd2 0xa44172810b001a) (w 0x2fcc27b84f90032 0x8640cd84f709f2 0x7c27b84f90c0a 0x3944138d248033)) (q (w 0x3401d8019003a 0x7c2a685e90016 0x6625884f709f2 0x7e21a83451815) (w 0x376292863d0b19 0x4c293801f0ab5 0x137c38b8de2803f 0x1794191807900ea)))) (q (q (q (w 0x222206fc07d08a2 0x2fc4bb828b17a6 0x222c4818c7104e6 0xc8c06f84370566) (w 0x228406e8d9481bf 0x9343298adb01be 0x94403c845d003e 0x3762f280191856)) (q (w 0x196206fc2bf0271 0x230a070c5d70cbe 0xdc41de40df81be 0x162406f410b86de) (w 0x12c400c831f01c2 0x1cb472040df81ba 0x230c00c88930122 0x256a06fc0df0962))) (q (q (w 0xf7465c40e187e2 0x66e2eb87048273 0xc7c0e8c0190cb5 0x1354210891883b7) (w 0x207447188f310e6 0x1d7c5f589028433 0x1f40ed87c3049e 0x20edc31f00f2)) (q (w 0x382000c9a71656 0x7ea070c26f05fa 0x16cc1678ad50002 0x1cca000c8ef11f2) (w 0x252c05d8b2b0d02 0x2bc42fd85fd04b6 0x134448c87310e72 0xb3c2cb800109aa)))))) (q (q (q (q (q (w 0x16cc41287e90f4e 0x21dc000c8ef11f2 0x76c47388f501c2 0x8d424c8589063e) (w 0x219205dc0df01ba 0x135448c86370e62 0x269c4db823502fa 0x28241fa8b410e8e)) (q (w 0x16cc5a185870e8a 0x1144310874d14fe 0x11540cb81a083f7 0x269c4db87451412) (w 0x161c562836f0e8e 0x1d3453f85b31686 0x85c0e041978c42 0x398c2cb817b0592))) (q (q (w 0x1ac35a86bf0c6e 0x7ec140819709aa 0x16cc4a38b431b56 0x1d1c53f89cd046a) (w 0x282474083f51682 0x18843a685870e8a 0x114406e80bb000a 0x5f2035c0df0962)) (q (w 0x26dc4e682350432 0xfd45a08747134e 0x1d342c387451412 0x2f320bdc4510c42) (w 0x398472087c30646 0x64740806b02f6 0x2ec002807900fa 0x374258845101be)))) (q (q (q (w 0x1ff2035c0bb058a 0x104272417b854e 0x196c1648c711096 0x1e4159873d10fa) (w 0x294310874d1442 0x1ac2f08e4112ca 0x2ec00c80ab000a 0x12c422880dd01be)) (q (w 0x37e15987fc814b 0x178472080a50311 0x2ec002801900d6 0x66c06e84510962) (w 0x1354547406b8032 0x2ee11c8894814b 0x224206ec1db00d6 0x273431b817d94d6))) (q (q (w 0x288411d86210e8e 0xb1405486210e9a 0xf4c4d0836906fe 0x30ac2f28251003e) (w 0x1e403e80190962 0x7e06e842f03b6 0x2cda0cbc4b10121 0x2b141b489a10dc6)) (q (w 0x1e403e889b02fa 0x161c3a389cd085e 0x640cb86370e9a 0x18840ed80dd003e) (w 0x6860ed82c51cc2 0x10c64286371cd9 0x119407684970766 0x3ec29e83691342))))) (q (q (q (q (w 0x2ac258874d0b0e 0x1b41ee85b1003e 0x39043e18c2f1816 0x37421781a10646) (w 0x1f403c801903b6 0x125c642857283f7 0x268423280ed19ae 0x10bc258853d06d2)) (q (w 0x23ac72085b10646 0x18843a681fb0b0e 0x302c03683dd003e 0xc8c72087c3185e) (w 0x76c06e842f0342 0x7e03e80790032 0x224c44c8a831121 0x686541886681bb))) (q (q (w 0xf7409c8495075d 0x1ac62b41fb938e 0x66c00f85e11c82 0x297c4ad42198032) (w 0x240c6f1823594ca 0x194c31e8d1f078e 0x8643a48247049a 0x66c00f85e11c82)) (q (w 0x1d200fc01903b6 0x73e03e83d3039e 0x76e00f80e11b35 0x9d415280ed19f9) (w 0x196c43b87c303b6 0x1e403e831f01c2 0x7c00c806b11a2 0x76e00f8d9d01c3)))) (q (q (q (w 0x22cc1ab86e11505 0x33bc1b4837f0b2a 0x9444618525104e 0x86625885e10e92) (w 0x16a431f808b0d11 0x13946be885f0b2a 0x4240738107006e 0x25841c584971342)) (q (w 0x34bc329807900fa 0x2ac25885e10e92 0x23e407081db0432 0x239c03588d10336) (w 0x359201bc01f0032 0x1d2412382511316 0x76c10c80ab0bc2 0x1ac468819b11f2))) (q (q (w 0x38400c801f11ce 0x10467b4239806e 0x271c1dc8d6310be 0x8e4233821307ba) (w 0x864055842f0962 0x23e4070888d03b6 0x7c473806b11a2 0x8e601b80190336)) (q (w 0x18f415e823510ed 0x271c23d88450ae6 0x28ac23283dd078e 0x1e410c80370472) (w 0x23e421784b111ce 0x6432980e10336 0x17843a4824d048e 0x1ac00f88d103b6))))))))) (q (q (q (q (q (q (q (q (w 0x10c6428ce6806f 0x3b442284970766 0x1b41a289a108ca 0x30bc60581cf07ba) (w 0x17842f287c30156 0x1f401b8e410646 0x234421784b100f2 0x38400c819b00d6)) (q (w 0x179449b401f803e 0x64258801f003a 0x1d0c30a8016803f 0x1814007800d1d2a) (w 0x37b43454037871a 0x22ca021c8c3117e 0x1b6481806b86ae 0x349c66f8d270086))) (q (q (w 0x12c401b812b12e2 0x2b6c00c8233003e 0x6432d85e30b62 0x29f415982e481c3) (w 0x240c347419b8bc6 0x7ec29841cf8ace 0x73c48188f883b7 0x4ec39a861d03b6)) (q (w 0x4ac34e84ab12e2 0x2b6c258801f0336 0x196c2f182330b62 0xd9a070c0e10032) (w 0x7c0cd812b094e 0x38421a80190cb6 0x73e6b588c281c3 0x76e2588d4f0455)))) (q (q (q (w 0x8660ed891f00ed 0x2b6c0e7806d1a4d 0x2302036c4b10032 0x9bc46188bf1a7e) (w 0x2e8c09e41cf85fa 0x5d414381eb0512 0xa1a115c26f024a 0xbf411582ed046e)) (q (w 0x7c2bb806d04de 0x384190801915b6 0x1e0a036c4b10922 0x2e6a115c529038e) (w 0x1dc17d84b30352 0x6402d822b1a06 0x1e0c6328904846b 0x8de02d80770a52))) (q (q (w 0x75c25587350ab1 0x8dc0088437025a 0x3841908c47046a 0xbf4137806d003e) (w 0x22ca036c0191b02 0xbf4137806d13e6 0x6456d8d81039e 0x76c03b406d8962)) (q (w 0xe6a0e7c61b04f6 0x2c01b41d78036 0x12c403685b10bc6 0xc8400c8adb003e) (w 0x7ec4fe406d81c2 0x16c1be822b0c2e 0x12c42b38c471452 0x24120edc01f0032))))) (q (q (q (q (w 0xbf41378bb70326 0x76c6f1422b9cc2 0x2b6c070832100da 0x1b40ed8d650032) (w 0x6456d80e10642 0x384190801f0336 0xcc40c38bea80db 0x178c172812b05de)) (q (w 0xa445c6831d04ea 0x1b600c801f00da 0xcc0178acd0fa1 0x66e31b887a81c3) (w 0x1b472e41db8566 0x8de2688452846b 0x8d603682351b39 0x1af45d981051b3d))) (q (q (w 0x9b464481cd1a1e 0x8e60e68ca8820b 0x1f4211fc6a507d5 0x91e019802f08ae) (w 0x412125c1cd194d 0x21a44288bb70326 0x2984125882e820b 0xa7c074882c8497)) (q (w 0x36dc125826d191a 0x219a125c65b0bc6 0x1fec11c86211522 0x8fc523423994c2) (w 0x1904143423f9912 0x2c641f58bb70326 0x41411c826d047e 0x216a082c4b115b6)))) (q (q (q (w 0xc940828873047e 0xb2c15f82c90496 0x367411a801f0032 0x32b4684410580da) (w 0xb1211ac32519da 0x6456d806d020a 0x17ec1ed894a80db 0x4165a189b70bfa)) (q (w 0x85a115c22b1205 0x1ac42cb8bb70e62 0x26dc05281bf1232 0xfd44a38747134e) (w 0x2d0c3a28a090b0e 0x18843a68a7f0b66 0x38425480fb0336 0x12c41158d690122))) (q (q (w 0xdc411b40fb80da 0x3ee07d8e608337 0x197c02987970ffd 0x7c00c82b31116) (w 0x3ee73081db01f6 0x76e2f5855f14f9 0xabc43b84d910bd 0x3ec002888d1a0a)) (q (w 0x15fa07dc06d0962 0x842029c65f00a6 0x2f3435e81870442 0x2faa0c3c2fd0ebe) (w 0x161c10bc9470366 0x61c71186210e9a 0x1b407d801f063a 0x1e7c4e680928457)))))) (q (q (q (q (q (w 0x18843a389a71656 0x126411588bf10e6 0x29fc5a182cf0c8e 0x61c2d886210e9a) (w 0x7c18e8019171a 0x2a4049c4b101f6 0x41c068422b8962 0x343c4c683af060a)) (q (w 0x64c1a7840d0d7a 0x398c11881f10d16 0x24045dc85f30962 0x251c1b481b30c6e) (w 0x2ac2f985b3158a 0x1d342c389cd0032 0x216a0f8c6210e8e 0x16c432982c90d4a))) (q (q (w 0x8e60208268846f 0x6cc1648c6f10b6 0x1cf445782370a7e 0x1d342c38a210be6) (w 0x8ac0f88e010c42 0x2ac740801f1b56 0x3ec00c806d0126 0xe32049c0930176)) (q (w 0x23040048797064a 0xc7400485ea8177 0x8d40aa41f1971a 0x241928e1682ab) (w 0x6400f81f102aa 0xc740c38cca82ab 0x1b40aa8797003e 0xb1404980fb0032)))) (q (q (q (w 0x24c00c81550f2e 0x1d0a0aac06d01f6 0xc946768cad0016 0x55447980090f2e) (w 0x3ec00f80190126 0x1cec4c782168127 0x42cb82590bfa 0x23bc47a88d111ce)) (q (w 0x230c24c88f9063a 0xc740c388770b62 0x1400c8b8d025e 0x12c400f80fb00da) (w 0x14a43d940018126 0x32b4005879a80db 0x393c1b54093864a 0x194c5f883cd094a))) (q (q (w 0x33042ec85250642 0x190451884d681f7 0x4ac6e287db00e6 0x163a0aac029025f) (w 0xf344ad863d040a 0x7c329808f030f 0x23e00c855f0002 0x1cc4ad86411b61)) (q (w 0x85e014812b1b8a 0x6fc34a422b97e6 0x66c05286cd0a7e 0x1ffc005800f001a) (w 0x8ac10b80a58c0a 0x15e432384990cae 0x6400f80fb059e 0xc840528bf2837f))))) (q (q (q (q (w 0x1d142c38a09037e 0x126431080e10e9a 0x3ec16785790c8e 0x177c2d88019003e) (w 0x256a047c001011e 0x29618e827511fe 0x3ee5c981550ed1 0x5562ef81870ca5)) (q (w 0x23c3b4832101f5 0x7c00c80a502aa 0xc84097408f8002 0xa60aa8a7d0052) (w 0x400f8019011e 0x29672c84aa811f 0x124471f8a251cb5 0x12c42b381c703d2))) (q (q (w 0x34bc413890702b2 0x7c04783270a4a 0x378a07dc0190002 0x269c07d83890ace) (w 0x34bc15986210e8e 0x400c808f03a2 0x378c0e38a2481f7 0xacc07d85551206)) (q (w 0x640e8808f1a5e 0x378a07dc0010a4a 0x222c39e887d03f6 0x28841598885110e) (w 0x38c425886210e9a 0x400f8b75014a 0xe3c04780190156 0x744697819701f6)))) (q (q (q (w 0x29604780010032 0x3ee3b5834f1435 0x5e40398b890c1d 0x12c442581c103f6) (w 0x38434d899b0592 0x407d814f0ffa 0x8e463840e18032 0xda407081b71096)) (q (w 0x14fc43e81b30a7a 0x221c3ff819b1406 0x2ac2d882b3110a 0x1d14504874d0b0e) (w 0x7c04781970c42 0x6471880a50bb2 0xc945f840a58002 0x38666085d90a4a))) (q (q (w 0x185c2c98601186d 0x1cf474a412f9816 0x18141c685490272 0x18843a68a21025e) (w 0xc941c7800b17e6 0x196c697823519da 0x3840558e310962 0xa8a097c019003e)) (q (w 0x61e21a83cf0426 0x61c0cbccaf0539 0x22f4192853f0366 0x23c09785b1071a) (w 0x384310874d0b0e 0x400c801f014a 0x2f4471141878962 0x16420cdc4350a56))))))) (q (q (q (q (q (q (w 0x4860908c67124a 0x48425583a30e0d 0x6de59480728243 0x2f420dfcbdd1b7d) (w 0x4840db81bf0946 0x18f46c3895a8243 0x66c09086170b06 0x195c00f80e117e6)) (q (w 0x3ec0cb41218032 0x14fc29e81b306d2 0x16c40c381210c0a 0x1d342c3808f025e) (w 0x400f80a50c42 0x161c4e880fa8337 0x1db207dc6210e9a 0x5c39e8c0b0272))) (q (q (w 0x3437282a50a92 0x12c4523800b0bd2 0x6de148801f0032 0x16c429f81b30539) (w 0x3ec1c781b7195e 0x16c405581210336 0x161c510808f025e 0x38431081870e9a)) (q (w 0x64718801f014a 0x30cc17a40fb8002 0x29409780fb0c9a 0x315c052c001011e) (w 0x14ac5e88c5481f7 0x14fc0d98197086a 0x1da4192865b0b62 0x232c310874d0b0e)))) (q (q (q (w 0x6400f80fb01c2 0xb4a052c0a50002 0x35c15040fb85e6 0x18843a28a0908ae) (w 0x30dc58383c906d2 0x34c42928e4f0b26 0xf3432d8d131a5e 0x2942ef8019011e)) (q (w 0x393c4ad41218002 0x24f4146412f8bbe 0x12ac2c7864119d6 0x1ec09786170c7a) (w 0x344c3298d2f1a62 0x4be2ef83cd0cb6 0x294097812118a9 0x6400f8001011e))) (q (q (w 0xa6c29084aa8243 0x10472b82691a06 0x219c1658a61105e 0x344c03d82bf0e7a) (w 0x388c3a68a210156 0xf3432d812f0c42 0x25046658e310bbe 0x6400f812f1c62)) (q (w 0x12c40908e1318aa 0x404780a5025e 0x323a052c019003e 0x2bc40741218b7a) (w 0x366c72c8d46830f 0x330453e8d2f0bb2 0x1400f852501c2 0x23c00c84b1014a))))) (q (q (q (q (w 0x18f44bc41978002 0x142ec8653032e 0x12c4000808f014a 0x206c4d040018032) (w 0x3ac6384005948e 0x12ac39a808f9366 0x17ac002812b085e 0x7c00087490012)) (q (w 0x1cd44d980f50032 0x17ac002812b0956 0x7c00c87490012 0x1a1a002c001085e) (w 0x2961908cfb001e 0x7c00c8233000a 0x1a1a002c001085e 0x2a5c4a280a50ec2))) (q (q (w 0x256c2d4820505fe 0x2c08a40a5885e 0x4541c2808e822b 0x6400485eb085e) (w 0x65e00f80010e92 0x227444f86151121 0x9c439b419b9132 0x4a42a78ca51206)) (q (w 0x65c1e9813b1342 0x17ac002842f022a 0x43a480190012 0x30bc6524005803e) (w 0x31ec2a889a10d2e 0x1d2400485eb000a 0x7c000842f022a 0x1e844d040058032)))) (q (q (q (w 0x4a6217816302be 0x7c2178115000a 0x227a002c0190002 0x25bc45540dd81ba) (w 0x6de4b788b0832f 0x3846978d471205 0x10bc08a8cc10a4a 0x7c0008005014a)) (q (w 0x14f445e40e18032 0x1aac5418856837f 0x24f410f81ef1cd2 0x256c31e81df18a2) (w 0x4545e2838b002a 0x7c05280ab085e 0x161c0df8a210cae 0x6471883690e9a))) (q (q (w 0x12c400087490b62 0x70607080050c42 0x1a1a0e3c0eb0d59 0x351c28185830c1e) (w 0x71c63841d1885e 0x10bc08a81c103df 0x23c00c8001003e 0x4217801f022a)) (q (w 0x268c470408f8032 0x7044d18c068383 0x1d342c381bf1442 0x26841b484b10c42) (w 0x10bc08a808f01ea 0x3843a485b11c62 0x6400f8001000a 0x7061bb8b00837f)))))) (q (q (q (q (q (w 0x23c07a89a1037e 0x6400f842f022a 0x7bc1c5408f8002 0x29469780e11342) (w 0x23c0b18325000a 0x64217801f022a 0x73c10c40058002 0x268403d80e708f6)) (q (w 0x23e217838708ca 0x1400f85f118e2 0x32da052c0010032 0x26840528ca30536) (w 0x7c5a983870bc6 0x10a052c0050002 0x22fc45e88c10b66 0x301c56281b68087))) (q (q (w 0x1e5c13083690476 0xa22070c4b10032 0x314c08ac2fd04de 0x26842328107055a) (w 0x28842c3804301c2 0x1d1c3a689cd134e 0x12c421783c10c42 0x140008797014a)) (q (w 0x11ec6ad40438032 0x10e00280010086 0x3862588497076d 0xdec083ce1f166d) (w 0x10bc00c804301c2 0x294002807b0002 0x2a8419387488087 0x6403d801f0086)))) (q (q (q (w 0x7fa021c0050002 0xdcc36c86c70b2e 0x335c6708ce51346 0x14bc4e6872f066e) (w 0xe440fc82010e8e 0x2d5c5e48a630c42 0x1904076849701a2 0x1194651895b096a)) (q (w 0x195c2d884071342 0x7c24c831d171a 0x12c41f7842f08a2 0x29400280010f2e) (w 0x302a070c0190086 0x264c73641b78462 0x3b424b85730d4a 0xfdc4e389a108ca))) (q (q (w 0x3842b881b707fe 0x1ec21780a50086 0x1400080190f2e 0x78400d40438962) (w 0x2f428b839906aa 0x22ec05d87cb114a 0x3ec0d08874814b 0x1c5406e80a5032e)) (q (w 0x1d3c4d386a11442 0x7e431087470e9a 0xda41bd82150b1e 0x18f41848b75025e) (w 0x5542e2811712b6 0xf3460089bb1726 0x7c25880430bbe 0x1400080190f2e))))) (q (q (q (q (w 0x29f4095813a800b 0x10e2178387070a 0x76c748837b1165 0x12c4461804311de) (w 0x10e47c802911ea 0x4ac07589711ac1 0x23c67b40a58642 0x22ca047ca7d111a)) (q (w 0x23c4778e91020e 0x23e402189a1014a 0x23d425888c3085e 0x7c00c80530052) (w 0x10e00288e70002 0x7c4029c55100b1 0x16613a8b8d14fa 0x211409e8a6319cd))) (q (q (w 0x12ac4d0895b01da 0xa402c8403080e 0xc745c684b1085e 0x400f80190086) (w 0x23d435b8029800a 0x10644594043800a 0xda41bf805980d6 0x230c66081631342)) (q (w 0x29f471888f90962 0xe940ef826880d7 0x256c31e838b15f6 0x194c0b18d2f08ce) (w 0x2ac53e842f0e92 0x38c40358d6310be 0x2960e88ce6811f 0x22cc0e38377108a)))) (q (q (q (w 0x14f439589971506 0x230c217808f0b62 0x29f471888f90962 0x1ae1b4806b11de) (w 0xf3c42280a50e91 0x26842e280eb02c6 0x23e2035ca7d00d6 0x12c44618e3100b2)) (q (w 0x3d44d0836911ce 0xc9407a89a10382 0x7c00c8a7d00d6 0xa400288e70002) (w 0x1b2c54140598086 0x163c17988b303f2 0x18f443b836906f6 0x4bc18485c5022e))) (q (q (w 0x177c1e68c011376 0x38c447c80591726 0x400f80190086 0x228425888c311ce) (w 0x39ba000c0050052 0x115c380857d14fe 0x21ec419859701b6 0x1644a889d113e)) (q (w 0x212a014c2b11b2d 0x20c42be8043858e 0x16c456d80050052 0x278c21a838915fa) (w 0x4a4192815f0f42 0x7449b85d91036 0xda400c865d0cae 0x16258800101ca)))))))) (q (q (q (q (q (w 0x4e42ab86171815 0x342a480370ac6 0x39400f800b0bd2 0x16c432e89e315b6) (w 0x7400c89370bb2 0xa600284b10002 0x1bdc53f8637162d 0x66c14780af087e)) (q (w 0x15f461c40378152 0xc0c3228595006e 0x12ac4ad8d1507ba 0x39400f8d2d0696) (w 0x17642d889e315b6 0x14258801d126e 0x195c014815f064a 0x7e00c80010cba))) (q (q (w 0x5640b184b51c19 0x1cc002841b008e 0xa400f8437086a 0x7400c865d0cae) (w 0x69a01bc4b10002 0xda02cc95b0606 0x1646ae826b1872 0x10dc039841b0966)) (q (w 0x2b6c00f861b086a 0x7400c865d13c6 0xa400284b10002 0x195c2ec80290252) (w 0x7400c865d126e 0x189a000c4b10002 0x175c71b40058aca 0x625780008033)))) (q (q (q (w 0x1d0a00fc5e50ca5 0xa6007800b001a 0x390201bc31d0cad 0x17a401540598bc2) (w 0x11cc486406b948e 0x2965b6801c811f 0x1914054c4bd14c9 0x17a205dc6690157)) (q (w 0x39646f283cf1a8e 0xda42c6858b0ab6 0x28845c38a830b62 0x2f64bc852514fe) (w 0x37637b843d1189 0x22d42858057017a 0x23ec43088c502ee 0x1c3c4118b3080af))) (q (q (w 0xabc46989a7111e 0x15c46f8c6b087a 0x5dc45a88fb082e 0x15e0238861118a) (w 0x1c3c1cd801b0a2d 0x6e37b89a71442 0x142c4698a4f0fad 0x3342438b1a817b)) (q (w 0x143c1a7802681c3 0x282438a843d02ae 0x1d1c3a2874f134e 0x3ee00980fc804f) (w 0x1884013c4c9004d 0x41e00081a281fb 0x141a094c3ed0989 0xd32097c5010002))))) (q (q (q (w 0x4ba09cc6190c36 0x424134413b82ca 0x2db40e686090aca 0x55631888fa8213) (w 0x14940cbc56505c1 0x6863208b688337 0x23b455289ab1161 0x14463641a38992)) (q (w 0x191417f83e8834f 0x6fe1d38046836f 0x186c2188c65050d 0x71e48b88d48383) (w 0x73e36e8a090eed 0xfa20e8c0ed19d1 0x5dc57741db8b52 0x2f1a0f7c8c50722))) (q (q (w 0x10b406041f18b3a 0x36d423440c1890e 0x33c04d801312fa 0x2bb2067c427089e) (w 0xd8a0fcc56b0cce 0x3de07b80130982 0x1ec0b289db0a39 0x2d244be40f781ee)) (q (w 0x34020fdc471084e 0xd8c5d289150e3a 0x7e44fc84c10c7a 0x3dc1fc86690cba) (w 0x15bc258856503f6 0x7bc42708e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,38457178083415398552338548598671439295824240099332),(2,140754200354985),(3,1540284404982276118),(4,140203907596478),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,1153061708514123951),(13,844304426195576367740635938856),(14,136904634491092),(15,1153061707843354799),(17,140204444491992),(18,140204444491989),(19,933476914734918036279056326741),(20,1053955574180593770),(21,62266432002201985425260596),(26,106663500726409),(27,1153061707239088311),(28,628946084066479752377110118546),(29,109414427410578),(30,99135717629538678218235929),(31,1144051209248342203),(33,100066832859161),(34,13423018121),(35,13423149193),(39,15089778950057228369924),(40,1941693),(41,77077839584549566758142111),(42,8043757814362546061384),(43,2832533601332469497794482635150785246579900513),(44,1148547112495407279),(45,1148545463832142019),(47,131957302050973),(49,13691617436),(53,927842140230500404),(54,8523418178686975017108),(55,140204444623063),(56,5704810532),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,8265114208313566986376),(64,4683329373911403457025246632363345984528367620),(69,846776247292067988),(70,67707815797175520949682326),(71,7933059333877747081369),(72,116560447348820),(73,77076621919279124311294114),(74,17181794485),(75,1540282755445907475),(76,4828646273487268707177574572442548048733716484),(79,71636677078430278810304664),(82,1121516718235746473),(84,15101042869),(85,140753327890613),(89,932356736383549611),(90,126941897041498023112982608),(93,136905037193397),(94,628939434309916156168833343561),(96,1121513418358202515),(103,5050889509017264529007674656194712),(104,954848893111279762),(105,1044962122311393487),(106,116560313385109),(110,1909665894209929284),(111,12214804497),(112,9187437914944326279304),(113,10256632915856673923090),(114,136903896236219),(119,842273747780231315),(120,4685909891720541544473),(123,616564567721328176954745364632),(124,963857191877664914),(125,963877534856102039),(126,574464931768911459605554061397),(129,594281344819634416248291901576),(130,61151384105179070044934180040396210182),(131,136355080093915),(132,616566683636516273304081080473),(133,6936839128509930887525012957429764),(135,1040435979809603747),(138,12550840468),(140,8191322758108935610527),(141,1153061708111864023),(142,15033917536),(144,1612350795918270511),(148,1067476271620587676),(151,1008928926440472734),(154,8043699248328822980763),(155,1531327239547142229),(156,909835989534924979),(157,1008928926440472727),(158,116558635663509),(161,1008905834280001694),(162,71032730672951778725888163),(163,15033704606),(164,140204444295337),(168,65139311481449363752120155634839715846),(169,1582161660512826952449269436645382),(170,139654083772507),(171,1540284404982276166),(185,8301940156211544694937),(186,123156108132508),(187,1144030867007455301),(189,12214247441),(190,107601777481063140648722490),(191,1878024136908111907),(195,7416352313939464470549),(196,131953610137712),(198,100617462063273),(199,927842140700262550),(200,918833841128644764),(202,102264782405673),(203,9187519004478375608489),(204,812122821726079749789688602649),(205,9187537021625664159913),(208,1157542214370738329),(209,41377089716613883777394529673572704341),(211,140751784091829),(213,94569275629730),(214,76774611865835098239860862),(215,98967590576290),(216,98967590600869),(218,104466155495590),(219,140753327890619),(221,32702359267591966461027046038783956510260336836612),(223,128106460676233),(224,7933050314582723453074),(225,139648178307113),(226,102265856917562),(227,15034171488),(229,1121525515335098537),(231,12138421524594925690953),(232,534855084556332310025536159880),(235,6652870534546689889019975344390177),(236,1035923583082487970),(237,15906726113),(238,1148554810351870127),(239,1035927981531652258),(241,508967238280585257),(247,1896155095327817801),(248,14315182367881767813124),(251,72846562326909967893078152),(252,1121528812796551337),(253,75264118741675603815604374),(259,6936818042712920203418),(260,1058459173606678686),(270,126941195826498353548836900),(288,1121514518205505689),(290,64079746962663132638675090),(291,22952984583),(292,128654940913719),(303,128655075737706),(306,13171484234766650777648),(307,97318457409704),(319,8670929088578986623156),(321,195720653479981),(322,71939794188730202729169068),(330,1153061706769293471),(331,71939609680754869964038323),(332,12544601219522859647061),(358,2292152470062705267505270049783812),(362,594281949503941177944601960502),(365,102264782405687),(368,8560329705972250853545),(369,136903627710633),(390,8560329705974667042978),(391,112712626946228),(393,1720444883556876335),(395,113262516822174),(404,195724143403081),(405,1121514519010992287),(408,70729171052474814881349786),(412,4685981958111276548134),(413,8892402629444485013660),(414,75264487744112171928584345),(415,972882533544042632),(424,8121057316),(429,9408794353975390855252),(432,12215189656),(434,4169446099151110185033),(435,70729318639943150436868250),(442,12027736546106405347394),(452,963883583378350274),(455,1035945575865442498),(457,12986944728737325310021),(462,70729097265500169176367258),(465,129207314833571),(468,136904768757961),(469,911200644559031482935084433456),(474,139649252262014),(477,124259109609619),(484,1071983718196240547),(485,13245334258707493216329),(491,128657491050555),(492,103366241099939),(495,131404995747998),(498,129206710657187),(500,1843372),(504,9408686257138100986029),(505,1144042955796766823),(506,1612476689999913039),(508,140754200223957),(509,1153058408100339881),(510,8892375579258613211272),(520,1585320401457225801),(529,628946084140262234969133875326),(530,819753549076562071),(532,124259512524978),(540,981902380739748003),(544,578493317627761946534930953163900851453958),(550,959373385271623826),(559,9445854494003337691304),(560,9371873833234554273950),(567,2892119),(576,195720653414436),(590,6936818042713255731354),(603,15101239468),(605,3210093796932524212246),(622,873800593164091483),(624,1544788004810915872),(627,8302039254095380144290),(628,1745068),(629,1603343596931948585),(639,1144037465621479638),(641,129206710608035),(644,7969952806079697199240),(646,68312352435422232300568732),(649,34156139337734041719144480),(652,7969961814378463568008),(653,1071986469458731210),(654,1121518367436087494),(657,1040445327000658083),(668,1603340845535633449),(672,24025817095),(673,927841590474768542),(674,3449189),(677,1153061708111863998),(702,140754200109225),(707,3481959),(721,7933027793835606130841),(722,72544109506560082629173384),(725,140753663336629),(726,140753663074477),(727,689133216292995105),(735,127007687368867),(736,7932924208294793601177),(737,9371999948312939389012),(743,1153061707843035311),(750,1148554809949216943),(755,118210252169363),(756,113261375971486),(759,5152326321579259692758757990015132),(763,140754200436905),(767,7527113854721228750996),(769,102265856147511),(770,1008919577906888800),(771,8560262138234816569415),(772,1040432131183288470),(777,139648178307125),(790,1153058407294771353),(797,1801509127295025210),(801,1085497814472343705),(805,2089303614319446410256819423412228),(824,16712081640),(825,16712081639),(826,77380661380294631497326750),(827,14794631044877875544068),(828,1612345296145539113),(829,140754200223897),(830,140204444623017),(833,3547457),(834,846779546229661850),(838,46734143561769),(843,1040435979809480854),(847,3514711),(852,141299392331924),(855,3416411),(857,1541591888941272553707278082113540),(860,13577312604388260913200),(861,13577312605488510935113),(862,103366375415972),(864,973127259929463663492323213316),(866,66526158331940),(867,3219787),(868,140203907711164),(872,1040435979809603753),(874,981891382267494490),(883,3187019),(884,873800593164091450),(886,423386199433461828),(887,544992186069606473),(889,119860995194939),(890,4169428084752130941001),(892,207264250781718),(893,119860996030548),(895,102816619552937),(897,16711950489),(901,927837191354384408),(902,1477307135977652241),(906,3514721),(909,119860995547220),(910,124258908332215),(911,22885007428),(912,64080005257618059313741973),(913,1157524621647749268),(915,66527366266918),(916,544992185599729702),(927,1540300897656692806),(933,128657491918932),(937,12080840759),(938,1144020968852832382),(939,1067452629435916436),(940,4706088545755149215797724698714265),(941,873798394140835894),(942,954869784503271508),(943,104466155479210),(944,1058450378654703779),(946,100067638968373),(948,963883581633183830),(949,1058466322244468931),(951,1153058408234557609),(952,136904701452441),(954,72846340826355751168843929),(955,12618036870511374032969),(956,382846104058011668),(958,140203907334319),(960,187473242865696),(962,140203907670206),(964,1062978720179380399),(966,67707815860218768370335880),(968,382846104058011673),(970,136904701550793),(971,140203907596495),(972,8892393622247847977167),(973,873798944970522770),(974,140203907621071),(977,77077581330128137985908905),(978,1153058409308496073),(980,210470662604424519479910858758),(982,1585336894333050960),(983,66526762426390),(984,103915124465826),(985,815249400364548244),(987,616558824954601489610138919048),(991,8670956110177086423214),(995,972894631594852509),(997,8855446078258770772049),(999,139650191786110),(1003,4169428084752600719433),(1005,140753260732603),(1007,129206710722738),(1009,129206912049330),(1015,8744815143515535458450),(1017,23690125332),(1019,594281343602018690347736285320),(1021,927840490963058740),(1023,927841590474686518),(1025,8560329705973794521246),(1027,9187383865151929393302),(1031,7416352313939464470676),(1033,981897980142665818),(1039,1053958868621434964),(1043,1148547113099509926),(1045,71637488735172821102379162),(1051,116558433779765),(1151,1058450378587521197),(1153,12215287929),(1156,959366238378950809),(1157,8523301092793580413097),(1158,7969961829224420925593),(1159,8560329705973257412771),(1160,140753260478620),(1161,108207052178267416849866790),(1163,15033172059),(1164,14462598659850004201478),(1169,9187519002281500098761),(1170,15906726044),(1171,495452589698752585),(1173,3375225),(1174,881516070650737554236553428998),(1175,1004406083547447455),(1176,140204444598462),(1178,109409528037479),(1179,140204444598494),(1180,1148554810352320734),(1182,102266259726501),(1183,130307900022971),(1188,14499483139698522718212),(1189,2292105426830165765949484571869188),(1190,1080992565644075062),(1192,1035946124077498515),(1194,1071985917487964323),(1195,4868357730336286129722185636372574),(1196,72846340934452039373889689),(1198,119859586490514),(1199,3468379745757912539161),(1203,554643080323193967415113736245),(1205,16175177884),(1207,22817710153),(1208,104466155479194),(1209,186922681409555),(1210,8120868884),(1211,129208120131762),(1213,23958560841),(1214,1121518367436087446),(1215,140754200305817),(1216,3481957),(1217,7248453705),(1218,140204444491929),(1219,195718774595620),(1220,7822369846291974095000),(1222,100617462005910),(1223,3449191),(1224,15906644140),(1226,1040435980078080169),(1227,3514697),(1228,8120729636),(1231,3088713),(1234,3383679),(1235,3416405),(1236,75264192465593805678387366),(1237,136902687924377),(1238,140754200305879),(1239,14631256171),(1240,8670969634171383210138),(1242,968391031162069145),(1248,1144036913717887150),(1249,136903694819497),(1250,3449209),(1253,8375794705192021311634),(1254,3416421),(1255,3449173),(1259,1657386792527724585),(1260,3579051200253008281620),(1264,8781695141208057897161),(1265,1153061707843354831),(1266,1153061707843297487),(1267,1148521271623344282),(1268,8781695141208057634985),(1269,1612358493171146790),(1271,1612358493171146822),(1273,846776247694041161),(1275,12080971831),(1276,5152326322788296183855921955012818),(1277,2892117),(1280,12987016787982039982112),(1281,1612349146651091017),(1283,1535789601850638409),(1284,3383639),(1285,3449175),(1287,1148554810352296158),(1288,136904768675993),(1289,7969961829224152318098),(1291,3449161),(1292,71939757146614470708412578),(1293,8120868932),(1294,1585320401255981088),(1295,1040432131183239318),(1296,3481929),(1297,3448953),(1302,9372067505057135509588),(1303,8670987650768714547362),(1306,71335294344902343740719266),(1307,1121515610670022728),(1310,119860593516738),(1312,8560329682332281020552),(1313,1004422574141300882),(1314,571995401465880107155968999574),(1315,113261375897751),(1316,8560293671679284551816),(1317,9408807858725817925782),(1319,1144037465285902431),(1320,14631256191),(1322,1540287703718486089),(1325,8120868937),(1326,186922681409561),(1328,12080971897),(1330,13691756725),(1332,14499618266382263214146),(1333,1603343596932210761),(1334,23892697124),(1335,196823789453415),(1336,59379332448276),(1338,9408915951165329825973),(1339,8043744285420178628660),(1340,1585320401255981136),(1341,4169459615448154374214),(1342,1117005968963780728),(1343,3481969),(1344,1540278906014588953),(1345,12101573072443377524806),(1346,12987016787981838770249),(1347,22817710157),(1348,139652607492155),(1349,1540282755446136857),(1350,17047437371),(1356,17114800344),(1357,436900846606131225),(1359,436900846740365337),(1361,1477290636524396551),(1362,463922444504834121),(1363,140754200207513),(1364,124807321936022),(1366,186922681573396),(1368,1585329197751713865),(1369,1153021022355955860),(1370,1058458075168858268),(1371,136904768676041),(1372,959370086870974611),(1373,13577312604388260913193),(1374,23690125385),(1375,508960090515742793),(1376,104466155495574),(1377,855787295844245658),(1379,1153061708111864030),(1380,188026622558295),(1381,70126220951341722899071142),(1382,66526292525078),(1385,1585329197751541785),(1386,495452590168531014),(1387,4169446102449645084745),(1390,1008926177527169213),(1392,23690125380),(1394,968378385771675801),(1395,8191327264458147291289),(1396,999917329071923353),(1397,569483248557709473859642834972),(1398,1153058409375523029),(1399,28253528132),(1401,12101424440460393652249),(1404,139650057699387),(1406,1153058409308299417),(1409,6912925703),(1411,102266125508775),(1414,1477227411921223688),(1416,8855473082259450224692),(1420,927837192025522216),(1421,972863841443676296),(1422,7748447757609664274568),(1423,12101964876264102830088),(1424,8781690634857772146863),(1425,103366241173661),(1427,129206710624419),(1429,186922681409565),(1430,128106796474565),(1432,9187446923243293974664),(1433,8265114209413078630536),(1434,495210171447647959731914588167),(1436,193520556818461),(1440,22951944199),(1441,202317723713553),(1443,180333329285137),(1445,436900846606131229),(1446,9187518980837935972488),(1447,127008827916394),(1449,1148544913002586302),(1450,15033426016),(1451,1148521271623344298),(1452,64684431255924476971516053),(1453,3023205),(1456,139653681234011),(1458,188573156950054),(1460,959370086871089305),(1461,16712081577),(1462,136904701575337),(1464,123160268906652),(1468,16175079611),(1469,959370087273767065),(1470,1724175665335251888982071854546948),(1471,100065759117365),(1472,8670825501388973662362),(1475,13577312605487772540969),(1477,1035932928931324066),(1478,1148548761762881719),(1479,1148550411768807614),(1480,131954214576300),(1482,1053959969072488543),(1484,1062978718233223331),(1485,112162736873636),(1486,954870333856481429),(1487,8486326530506013032598),(1488,1144046262788341919),(1491,1860043277261791305),(1492,4169459615997507575881),(1493,927846539149631651),(1494,5152286702359551268872271613378710),(1495,16712081624),(1496,1035952722691031239),(1497,7822234736652945916055),(1504,136903493492905),(1506,126457461932231),(1510,104465887043750),(1511,559603305986690145413538037923),(1512,124258908299445),(1515,17114800360),(1517,7859218298442515480729),(1519,27985092676),(1520,8781713157805590405283),(1521,11476992165),(1522,69521056871586679282237592),(1523,968374537145335961),(1524,968374537346662553),(1525,140200283398310),(1527,9150409311109021220904),(1529,1035941175671111782),(1534,1153061708111470767),(1535,1153061708111790287),(1536,1153061708111732943),(1538,8781708649256550129839),(1540,8671005658018787795112),(1542,927837191354384437),(1543,12215189557),(1547,102266662019124),(1549,128654941085748),(1552,139650460450868),(1553,102266661724212),(1554,128654940790836),(1556,139650057068596),(1557,1148544913472209071),(1558,963877533245440151),(1560,1071985919098437788),(1561,140753260732597),(1562,131956026589296),(1563,860289794953273506),(1566,633902376736029476273035395222),(1568,9408879931715770310831),(1569,968391030021103769),(1570,1085498367852232874),(1573,1085494517682479270),(1574,8043627195683594125458),(1580,14295736507),(1581,140753663336635),(1582,139652338770006),(1583,13691756731),(1584,539799590273130441112164728978),(1585,1153061707843092655),(1588,1148544913472151727),(1589,3579078225700204445769),(1591,128653061988458),(1593,136904768659657),(1594,9445854494003337429145),(1595,77380661380285835404099735),(1596,77076621919280773914279994),(1598,1148544910854865071),(1599,92370051023005),(1601,127008827957394),(1602,855784546662473897),(1603,1148547112495603902),(1604,1040432131384615062),(1605,8523364145386782736542),(1606,1040435979809628329),(1608,1076489519061254295),(1609,1144032517013389438),(1611,131406606360739),(1612,1144027566728003710),(1613,436900846605959188),(1614,1040456322922242199),(1615,8781690634858913095846),(1618,1040449724778561682),(1619,1148518521434792089),(1622,1148531167764930743),(1625,1148540514955804839),(1626,140203907522741),(1630,846776247359185044),(1631,999917328065093779),(1632,1148547113099706558),(1635,842270998262964375),(1638,9372063005311704694879),(1639,139650057355305),(1640,139650057699454),(1652,65289816489409283917758600),(1654,1148531167496429731),(1655,1062978719843868847),(1656,139649252049017),(1657,116560447733844),(1658,139650191573113),(1660,16644489368),(1664,17047568570),(1671,100617461989524),(1672,8191327264457073377426),(1673,113812272791734),(1676,139654621249656),(1680,1144027566728003643),(1684,9445881514501926084833),(1685,13423386818),(1689,117659825143894),(1692,99517749035165),(1693,139652204683348),(1696,1148554809949610209),(1697,76775054641736061723590750),(1698,102265856147509),(1704,16175079605),(1705,837769598329880634),(1707,873798943896707223),(1711,8707921672961711890605),(1715,1058456975657246874),(1720,116011228913830),(1721,103371644043204984734203962),(1722,581897108391433735659549286578),(1725,1062978718233108643),(1726,8781713157804248031390),(1727,127007687352483),(1728,16644489396),(1729,846776247694762153),(1740,106663500767381),(1744,193529079644177),(1745,103371644043211582743494740),(1747,103371643980144688172294198),(1750,103371644043195086847918174),(1751,139650057355385),(1753,106663500800151),(1757,46733808017449),(1758,945856539209826452),(1760,139650191917182),(1763,103371644043204984465768502),(1772,8634112146777865838632),(1773,139654621200510),(1776,9445818463006825767088),(1777,12215189625),(1779,102816485318825),(1786,970579147049783329211019296774),(1788,139653681725498),(1790,11275534457),(1791,75263823593768775262331042),(1792,128654941036650),(1795,128654135730282),(1796,23623114769),(1808,92369177714712),(1809,126455917781094),(1811,846779545692692634),(1812,109963243618376),(1813,4169401056556357165081),(1820,193520556818463),(1822,128654135607349),(1827,855784546662342809),(1829,77380439942808953041780888),(1832,1080995317913796767),(1834,193520556761119),(1837,12544740833311136612406),(1840,128655075254378),(1850,103371791662201263306391574),(1857,139650057568382),(1861,102266661453849),(1864,4169446102449846394953),(1866,927851486079336520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108728 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc28e84c11659 0x7fe6c1806281ef 0x77c0f685ef1a01 0x19740fc842500f2) (w 0x11458e8de70f8e 0x18640d486bd084e 0x33c1fc86411b06 0x13a42b284710ade)) (q (w 0x162c68041df81ee 0x25f423489f9178a 0x379c6c1861903be 0x12c427486410c7a) (w 0x11c421380f7019e 0x15bc334865d03f2 0x228a067c56507f2 0x35ec50940f79512))) (q (q (w 0x3da0efc42704fe 0x12c432e81ed94a2 0x84e13d849c8403 0x856317863111b1) (w 0x35ec6af83471425 0x105c1f98a7a842f 0x23a445a88f111ee 0x80410b821511f6)) (q (w 0x2cb406084b10c7a 0x11c42138369178a 0x306030865d0cd2 0x1c5429983930a79) (w 0x1cec3a08545131e 0x23dc1f985970bf6 0x359c0ef4201882e 0x249452185050802)))) (q (q (q (w 0x23c20efc4b100ba 0x23ec47488b50402 0x3ac26381df12ae 0x304234846501ce) (w 0x19743348471084e 0x7a415140c189d2 0x2dc42828b310656 0x7ec20287c70962)) (q (w 0x3040768ae9011e 0x15bc2b280cf1886 0x19740fc8471084e 0x218a047c3f90cd2) (w 0x23c31540c196fe 0x1334441408f88e2 0xc4444140cf910a 0x7a6319887a83bf))) (q (q (w 0x50410341f9911e 0xbf4322896b1a72 0x23a2100c26f0cce 0x18cc44b420796aa) (w 0x86638d88c4842f 0x91210fc6311075 0x2b2a115c7b30136 0x185c21a830d03a6)) (q (w 0x8ce6258a468463 0x223a0ccc1cf0331 0x444142358c62 0x8de26984c9111e) (w 0x8e640880011051 0x105c1ab8ae10a2d 0x322464e82e08477 0x50a11fc56504da))))) (q (q (q (q (w 0x9b45988ae502b2 0x384065878c8287 0x18c445a424b88e2 0x118c0b28802849b) (w 0xdb41e589ee84af 0x9861df849a84b3 0x3262131c4271425 0xa2134c8130c62)) (q (w 0x9d4230426b8c6a 0x3c006800b0f36 0x19d426e881284ff 0x3400580010cc6) (w 0x98a145c27f001e 0x3484374426388e2 0xa461578b18851f 0xa2e5b5828b0a85))) (q (q (w 0x34509842f04d1 0x9a654c800f0016 0x1fec134847d1819 0xa4e52385e9131a) (w 0xab638889cf14b9 0x1ffc23e82b50e15 0x6a149c2690526 0x10f42cf82b78b3a)) (q (w 0xd5c161c9830573 0x105c131875d0526 0xa2c00b84791d2a 0x1814006800b001e) (w 0xa3a131c26908ea 0x31ac36a8001007e 0x105c13187690876 0x2c007828b002e)))) (q (q (q (w 0x10a436a4269801a 0x18bc5a78631089a 0x3c00582690eba 0x9ac4094269801a) (w 0xec2f48001104e 0xee007800d0016 0xee01d82691931 0x1ddc50587110a1d)) (q (w 0x1da400088130992 0xec5f9841704c6 0x2c007828b002e 0x96464c4269801a) (w 0x5c01d8bf304d2 0x34005800f0516 0x1d6a01dc2630ed2 0x12c400e402b8056))) (q (q (w 0x2c31886d504d3 0x326429d800f001a 0xe62b1803884d7 0x3a5401c826b17e5) (w 0x34007828b0076 0x2a6c01540398016 0x9ae54c80388057 0x291c2f48a9f0055)) (q (w 0x1c2c13187690992 0x3a54241875d091e 0x34007800b0076 0x9ac01c80011026) (w 0xac01186048057 0x14cc2fa8a028047 0x1bf438089cd0b0e 0xdb41ab8a810976)))))) (q (q (q (q (q (w 0xa2c00b800517e6 0x36c006800b001e 0x1da4523818f0ffe 0x63c3ff829104c6) (w 0x1d743328a470ff6 0x34007800b08fe 0x122474a848d0e16 0xaf401586050046)) (q (w 0x1814011848d0e16 0x8e13f80178056 0x1c2c553848d19d1 0x3c01a8a470556) (w 0xac302800d0016 0x19a401187ff0502 0x2ea011c02b0c0a 0x1fec31780290fde))) (q (q (w 0x181400b8c990046 0x34005800f0056 0x5c1598a7c802f 0x29f415f806a8047) (w 0x3c011875b002e 0x6da005c00d0016 0x1984055400d83b6 0x8e2cb88ae801f)) (q (w 0x1d7a014c3030c89 0x704234402b98c2 0x2fa407681eb037e 0xd6508847d0286) (w 0x2bc318843f1171 0x39413782890073 0x1d8c4e782fd16f6 0xbb418d81308077)))) (q (q (q (w 0x1ae13782fd0ebe 0x2ae4ae8e470261 0x2ac56183090c91 0x24941e2858b0b62) (w 0x2f8c37f82110a56 0x197401a8a4f0076 0x18c0c1879b0cd2 0x39405f806b0442)) (q (w 0xa24063828716f6 0x31aa01dc26f05fa 0x26ac45a80ab882e 0x237c47d8be3036f) (w 0xec46988c511d2 0x394143803500d6 0xa2405f80c716f6 0x1974334826f05fa))) (q (q (w 0x2f8c62640358cce 0x2fc5bd80e5050e 0x6dc13782fd0512 0x231433388fb11a6) (w 0xbf45bd80e511be 0xee334865d11d2 0x1d5464987df0845 0x1ae1ec82e316da)) (q (w 0xae13782fd0055 0xec23e806b17c5 0xa2406380bf0056 0xbf41438b7b01ca) (w 0x199c32e866904de 0x3ac098839c8077 0x10c430e89cb0a56 0x1414688406b84de))))) (q (q (q (q (w 0x11f4035807700e6 0x2fc0638b7b01ca 0x5a035c26f0512 0x6de03b807500e6) (w 0x4c4342832f1585 0xe401d41bf84de 0xbf41448b7b01ca 0xe63b189cf04de)) (q (w 0xe4324863103bd 0xf14295858b0b62 0x6fc03c8211124a 0xd401d806b149e) (w 0x88403186690cba 0x31c0158183036e 0x2fc1438b7b01ca 0xd613782fd0512))) (q (q (w 0x18c01a83ed0c89 0x31c05f802b0442 0x2dec143828901ca 0x18a015c26f05fa) (w 0x9bc62682251646 0xd617e864507da 0x18c415809d1565 0x9bc0088b231222)) (q (w 0xe617e864507da 0x401dc4b1007d 0xa2201ac039006a 0xa1a01ccb2301a2) (w 0x313401c84e90442 0xac13782fd0076 0x236a01cc0350cba 0xfe32486310b72)))) (q (q (q (w 0x220a035c2b1043d 0x1ae03580d18c62 0x1ac4478a9f108d 0x231a0c1ca4f038e) (w 0x18c446b41b798ba 0x2f8c39041bf91e2 0xa6c64482870512 0x20ec46b82b11106)) (q (w 0xa220e0c26f0c62 0x77e13781db818a 0x2d620f5c2b11105 0x77c03582890382) (w 0x274144406b84de 0xe413782fd12e2 0xd432e803a8383 0x1c444e7813683bf))) (q (q (w 0x5bc0ed88c50a22 0x70403588e9108e 0xe4015826f05fa 0x19a432e81df149e) (w 0x28c5d6406b806a 0x2f8c19782ed00fa 0x11c4047832b1b7a 0x9bc17e80c51572)) (q (w 0x77c01a865d0cd2 0x8460e080390866 0x326a10fc0610989 0x238446b816f099a) (w 0x149441f88f1117a 0x4f4061821f073a 0xbf41088115015e 0xd432e86690056))))))) (q (q (q (q (q (q (w 0x10cc30e81df0022 0x1ae035826f0072 0xbf41ce805d043d 0xda45b284528423) (w 0x26340c781b30816 0x13fc0db818301de 0xd5c41a40ef949e 0x14443e5816f0886)) (q (w 0xce447241838a1e 0x1d9c4e787150306 0x28da0c1c03f0ec6 0x8ea0c7c8bb13e6) (w 0x22e4454822182de 0x60c26688db1076 0x28b40bb80708307 0xb8c0c9818f0306))) (q (q (w 0xa1c0d981e70c56 0x3bc228898d1812 0xf9c29d861d0b0a 0xbb410f806307c2) (w 0x4f410880c304de 0x2bc050809b0022 0x1ac0e08309022a 0x1974333803903be)) (q (w 0xbf401580350cd2 0x119c23c8bb08307 0xcbc03d892f197e 0x18742c280ef0306) (w 0x87c03183e107ce 0x26c17686850422 0x45409e80a10186 0x19a4015826f05fa)))) (q (q (q (w 0x77c01c80110cba 0x70401a806b0a76 0xbf4137803903b6 0x195420486568057) (w 0xaec42a40359a26 0x1ae25f89108073 0x22a204dc3250015 0x2ffa077c8910c72)) (q (w 0x2a0c1c00b09da 0x2320c7c4fd09f6 0x2b9c076851902b6 0x1e8c00541c18082) (w 0x196a0edc323064a 0x446341df850a 0x79e319863911a6 0x8462e985d10015))) (q (q (w 0x1cc03b80750015 0x1d60b3811880e7 0x11b4233837f092d 0x10dc21a807280ef) (w 0x156c03a83168233 0x18e4449421f994a 0x98e30d89888477 0x6aa069c0d31005)) (q (w 0x95c232426b845e 0x834713425788d2 0xa2e21a89b084ff 0xa3e4338a5510d5) (w 0x19ec46d8e2b1075 0x21b446a88a90bee 0xac3188a4f0ede 0x2b4c47d429181ca))))) (q (q (q (q (w 0x211c5b5829391d2 0x269c387876f116a 0x21e433d884714ba 0x3940158a4f0522) (w 0x20ec31a88408523 0xb163a98e5a8557 0x20bc4378ad310cd 0x18d447942cf90ea)) (q (w 0x1d9416742d391b6 0xb1616289a70e1e 0xb12167c76f0cf6 0xb52162c0ff0afa) (w 0xb14155862d054e 0x177c16781c714ee 0xc8400585e30f2e 0x194c01b865704aa))) (q (q (w 0x131c072802b0522 0x22dc33d88368523 0x21a445d88b90992 0xa46072802b0522) (w 0x63a155c0e50e95 0xd6c32b86550bc2 0x22e431888c51802 0x11bc52a42c581ca)) (q (w 0x22e445d88b7150a 0xaac16282cf914a 0xa442be88c1117a 0x13f400542ab81ca) (w 0xaaa162c65718c6 0x279416242ab800a 0xc8418f800a858b 0x20ea162c9e5058a)))) (q (q (q (w 0xb5643688d51536 0x259c46442df8c62 0x17c32242e590de 0x20fc4af88ca80bf) (w 0x2a6c43542f390e2 0x269c49642f5953e 0x15f441a42fb939a 0xbd441c88430fae)) (q (w 0xa4401582e505e6 0x20d2172c0050556 0xbce41e8843157e 0x2a6c43a8abf10cd) (w 0xb943b781c705e6 0xaac14880e50056 0x232455288aa85cb 0x18c447b42f391c2))) (q (q (w 0xc3605e88fa85eb 0xc3431782f511b1 0xc3655888ce85eb 0x21d443387d710d5) (w 0x19ec17982a710e2 0xac00282e50c5a 0xc32172c2ab0522 0x1a179caa5157a)) (q (w 0x17f411e8a0902a6 0x167c17b821d0e32 0x1a0a9c73b0506 0x1a9c39580e30d3e) (w 0x54a071c9490376 0x1ea407182830a8a 0x252c4b9843d06a6 0x29e42078e55082a)))))) (q (q (q (q (q (w 0xc4c18e83aa81c7 0x35c166829f0b7a 0x260453f80070506 0x1bc437b89a51412) (w 0x1054207894b01c6 0x2a6c13a8e5514f2 0xc7445a40e39696 0x1c06b8631053e)) (q (w 0x9d407187111416 0x22a443e8867114e 0x20143e487871162 0xaac148802b05e6) (w 0x22b2071c0e505ca 0x235c47688cb0156 0x1415580e501c6 0x2a9447040e38afa))) (q (q (w 0x23242be88ab000a 0x38e155829101c6 0x110a0a9c0e5038d 0x87605c816f0f02) (w 0xd5c10e8abf1085 0x87455f8874843b 0xa44015821d9c52 0x38c33d82ab0ede)) (q (w 0x220a071cb6b02a6 0x38c32e82a7046a 0x66c45e415381ca 0x8d646088bf059e) (w 0x8f648b87d70499 0x8f446a87d71151 0x6de52781bf036e 0x236c47281a3119d)))) (q (q (q (w 0x6dc07280e30cce 0x1bfc4d582350212 0x293c333815304ea 0x42607280e30cba) (w 0x6fa0a9c24d1151 0x26ac2bc815305ea 0x38c32e8667038e 0x54a0d1c10901ca)) (q (w 0x55446d41b786ca 0x293c33381c7036e 0x34ec07280e30cba 0x197408481a30ee2) (w 0x30a4436410981c6 0x1974015810902ab 0xb7a084c0e501c6 0x4246a1871b149e))) (q (q (w 0x38c32e802b149e 0x197410c410981ca 0x2d20d1c0e501c6 0x16e420b835715de) (w 0x18c446d88a911ae 0x7bc3888ab0836f 0x3940db88fb116a 0x260c0cf82b6836f)) (q (w 0x5dc4b7841700e2 0x10f2038c8fb116a 0xae45d4401b8036 0x67e2dc841706ae) (w 0x133446d88a911ae 0x11f45b681b700e2 0x197433381e10482 0x68c08480e501c6))))) (q (q (q (q (w 0x42615e883a80e3 0x18c430941b7899a 0xb5407180710cba 0xac0388613036e) (w 0x68c07280e30cba 0x19740aa80e5038e 0x1c6072802b01c6 0x12fc181809f0051)) (q (w 0x11fc246862307d2 0x27e054806a8053 0x2e4412a89a90ab1 0x2ecc0b181a9065a) (w 0x9b46448c8d039a 0x2a633987710ade 0x38e3b8802b0f9e 0x40a0d1c43b1a85))) (q (q (w 0x4c046807b071e 0x1042b78ce9100e 0x26ac0d1408d891e 0x2a32081c56f0752) (w 0x38c21d81a3803a 0x38e21d802b1146 0x38e0718bc11189 0x40a0dbc4830345)) (q (w 0x15bc07183a9149e 0x1dc4741410385c6 0x10ec0718103003a 0x38c63988c481c7) (w 0x7405e40e38ade 0x1c3c0bb8bde817b 0xe4421d884715a6 0x23dc2ca80568207)))) (q (q (q (w 0x260453f8a6b13ae 0x1594430817701ba 0xe4420b81031422 0x15e43c843b0be6) (w 0x22d406ec563156d 0x1f4196405780ae 0x38c249410380f6 0x8d618c8b80837f)) (q (w 0x8f6219843100e5 0x16342c983e307a1 0x185c218842f0483 0x16342018590849b) (w 0x7bc45a42918c2e 0xade13782ec8557 0xae62e585cd0015 0x2a13ec27d00e5))) (q (q (w 0xd2451a42cd89de 0x159450842cf802a 0xb3627682cc85ab 0x1312061c0c300e5) (w 0xa2216fc0010cc2 0x9cc03942e5818e 0x2b74322427184e2 0xbce0638b1a84e7)) (q (w 0x29dc269800110f1 0xa5400542f590d6 0x2ea14acc0117fa 0x17a028c06b00a2) (w 0x4a4322405f860a 0x4a631c884c80d7 0xdfc491840904ad 0x227212bc4790ac6)))))))) (q (q (q (q (q (q (q (w 0x168417bc9af07ae 0x4bc2eb8938861b 0x59c32943118016 0x2d8446f43138caa) (w 0xb340044215842a 0x417b43158efa 0x2b60568072862f 0x21b218bc3171a01)) (q (w 0x199c62d43278552 0xc4c2e482f68657 0xcbe01a83138622 0xce6338855d04d1) (w 0x21621a0c63911ad 0x15742b588711b76 0x214a1a1c67106ae 0xd0c52a828f0552))) (q (q (w 0x10f43788a091b8e 0x15a42ae856b06ae 0xaa443e428f8ce2 0x15ac1478867109e) (w 0x2d92147c6710ad2 0x21fc6d181b906da 0x22dc4528851117a 0x15742b4856b051e)) (q (w 0x1a7c52a41b98ce2 0xe4436428f8e56 0x19e409488548687 0x6e4195828f06da) (w 0x4a6338856b0672 0x4a443d86391105 0x4a60dc832b0672 0xce409483411135)))) (q (q (q (w 0x6e419586710aba 0x3bc338856b1a66 0x19c42b481b90656 0x15ac60740ef8672) (w 0x1bc19c81550ce2 0x2a9447840ef81de 0x121c5d7412991a6 0x1c645278ba682ab)) (q (w 0x67441d853712fe 0x235c43683570f22 0x33420dcc8c710aa 0x15ac33381b90c62) (w 0x6e619c86710aba 0x6e433d86310359 0x15a42b5843b0cce 0x1e4441d41ad8ce2))) (q (q (w 0x15ac0d6885510da 0x6e433d83390ce2 0x18cc6b941ad8cce 0x6e64b786f11412) (w 0x19ec6a88a4f0252 0x19c42b4855d0cce 0x4a60d6802b0672 0x1b7c5f289cd0651)) (q (w 0x23c44238dc1007a 0xf621d88d310c2 0xf46a88a4f0371 0x19c42b4855d0ad6) (w 0x4a40d6802b0672 0x19c42b58360807b 0x1872147c1290373 0x6140c0898d08b6))))) (q (q (q (q (w 0x9b45f28951048a 0x4a401e828f0c52 0x19c42ae856b0cce 0xce40a9843b035a) (w 0x31da01ec6710ad2 0x9d418e829f02ca 0x29d47234129806e 0xf9c30885d50622)) (q (w 0x64321826704e6 0xce4338856b04da 0x199c2d6898500de 0xce43338985065e) (w 0x54e01e806f0876 0x3bc2638a0f05ed 0x33b404941658672 0x191418782728127))) (q (q (w 0xc3419c8667030b 0xce4333815312fe 0xc8418841538876 0x3bc2638b8f0f2e) (w 0x54c5bc82010252 0x1bc338856b0cce 0x2de472540ef807a 0x10ec33885690cce)) (q (w 0x4a6077803d00de 0x19c42b482cd1c95 0x64077806f0876 0x26a077c03d0cce) (w 0x640778b8f0f2e 0x3be01e86710cce 0xd40b28d510625 0xf4037812901de)))) (q (q (q (w 0x21ea01ec3390cce 0x199c2d540ef8c72 0x54e0aa81b88253 0xf4338856b19e5) (w 0x26c18a415382a6 0x18e41a141558f3a 0xce4338856b0252 0x4a601e83390de6)) (q (w 0x21344498aa70329 0x19c42b586670252 0x163c2e14129807a 0x1844133824303ba) (w 0x9cc03083e107ce 0x1bf42d889cd14da 0x1ddc0ce836d15aa 0x214445e88b70992))) (q (q (w 0x22ec43488a51172 0x4a45bc82010656 0x15a42ae856b0cce 0x54c01e83390ce2) (w 0xce4195821882a7 0x4a40a9806f007a 0x28bc20283c8807b 0x2b1c0b3812f006a)) (q (w 0xd6292854b0bb2 0xbda037c9fb15a5 0x197408d82c5085e 0x33b41c383c88253) (w 0x177c2f0800a82a7 0x8f4104824c82cb 0x6b64c18890832b 0x20ec0dcc2bd10d9)))))) (q (q (q (q (q (w 0x165437d81ad0c72 0x109c217865d030a 0x4a432e845e830b 0x109c0c28071007a) (w 0x2122094c65d135a 0x20ba0c2c2bd058e 0x26b20c2c1851c42 0x185c0cb41ad8cd2)) (q (w 0x4a410341978c36 0x133410e41dd835a 0x211c15682928403 0x8040844207918a) (w 0x77471482070e36 0x6b40948427085e 0x80443c41dd807a 0x774436886f10d2))) (q (q (w 0x6b40948427085e 0x10cc0e84129807a 0x11a0d6c47d084e 0x8f430d81ad0b82) (w 0xa9c43641298252 0x4c20d6c6350056 0x2d5c17783010146 0x39442f58c3d049e)) (q (w 0xc7401b86550812 0x6b417b40a384ea 0xbdc0158248835b 0xf405186351112) (w 0x74617b82150cba 0x28c46c81ad1105 0xf417b82150cba 0xa9c44140a383a2)))) (q (q (q (w 0x165c13284ea835b 0x21b457e88a904ba 0x20ea0e8c8550056 0x19740e881dd858e) (w 0xc8400541d190aa 0x7e32b89e3003e 0xc7401581ad10d9 0x97a100c2f7042a)) (q (w 0xac18e82010c6a 0x38f2100c2f7042a 0x18d40158873000a 0xbdc10a865d0146) (w 0x7444ca81ac840f 0x47410388d910da 0x7c1008c63059a 0xac32e80a305a6))) (q (q (w 0x7e17b8215007a 0x7c000803b1a01 0x218455d88b4803f 0x89c0d7403b91d2) (w 0x16fc0228b4d1482 0x2782051c56505c6 0x121c5b6411d84ae 0x221411b8880835f)) (q (w 0x3063a980c083a3 0x1fa100c16d0a29 0x118c34b407f8196 0x9e410f4207994a) (w 0x59c2d183df04ee 0x11f4486838715ce 0x81e2f382068413 0x59c10486190b45))))) (q (q (q (q (w 0x2b9c4868387040e 0x287c11e420788fa 0x81e07682070c36 0x11f4125851f0a11) (w 0x39e0738c828413 0x44419f80c902e9 0x2442064c29f0226 0x86662c82158986)) (q (w 0x343a0fdc0ed03f5 0x82433d421d8196 0x87e02387b70413 0x11c4a8814319d1) (w 0x2bc2d7414381da 0xa840c58b9e846f 0x9ec13e418b8c32 0xeec3f180728487))) (q (q (w 0x19542f082cc848b 0x60a124c6650cae 0x19941248321063e 0x2ff419281828497) (w 0x295406d88348307 0x36e6d68da708aa 0x1f403c812f00b1 0xdec23d846a80b3)) (q (w 0x3e600880f8849b 0x4c2008c0110261 0x29c03940138026 0x4c613c8072814f) (w 0x1ca04ec09d00e5 0x2840394257885a 0x4b609680728143 0x1ca05fc0bf00e5)))) (q (q (q (w 0x49c03940f381e6 0x48e0918072824f 0x4c2039c0c500e5 0x10ac12b40c584ee) (w 0x95e48580c48263 0x146a12ec3a30231 0x9b4572425f8bb2 0x8d613a823484cb)) (q (w 0xb92133c23d1bfd 0x49c1b3427984da 0x9de13b85c084fb 0x35d2118c42f0461) (w 0x114406d428f818a 0x2a65e080a881b7 0x6ea0a1c2070285 0x4c430e41bb8a82))) (q (q (w 0xb162a381d3055b 0x3662169c47715cd 0x195a172c5270a52 0x19840c18bfd059a) (w 0x70623d81c085ef 0x139a186ca511145 0x8f45f482d30392 0x2f7c39c86b885a7)) (q (w 0x96e1ab859f04b6 0x21ec04a82a710c9 0x12bc528430f85ee 0x228c330830e8623) (w 0x5f2187c3170622 0x195a0bec89112f6 0x173c16689e318f2 0x228c1348a50859b))))))) (q (q (q (q (q (q (w 0x225405588928623 0x26ac33d8aa71122 0x225c44f83110cba 0x2ae187889904d2) (w 0xcf2189c4870c55 0x1bd444a803d0156 0x224c44d89851132 0x2ae01e889f1122)) (q (w 0x2ee17b80bb1aa5 0x1c3c05d8ad31131 0x16542cb89a7113a 0x224c1ab8983087a) (w 0xc3c44c40bb9066 0x227c05580ba862b 0x712055c891007a 0xf432e857d18ea))) (q (q (w 0x2ae00e830d0156 0xc4205dc1a70429 0x2ac24186290cba 0x22540cc8832834f) (w 0x19743128aed090e 0x227c0d388910aea 0x444b80ab1136 0xc5401e884d0622)) (q (w 0x227405d8e8a8333 0x11c444a84c915ae 0x225c55386291066 0x224401288990002) (w 0x197433e889f1782 0x226c05583110332 0x2ae2378776804b 0x50a0c1c1830491)))) (q (q (q (w 0x10bc08e414388fa 0x6bc16d411d8ac6 0x140c0394199804a 0x26340b180f8834f) (w 0x111c35440f9853a 0x149c039416384da 0x71613685bf0c3a 0x943148163089e)) (q (w 0x343c11684e882c7 0x9b422582158512 0x9b40e980f88493 0x58e124816281f3) (w 0x1424074866902e9 0x32c023811101c2 0x1e540d78487154e 0x6ac00a8d2a82eb))) (q (q (w 0xa24116879516da 0x29020d5cd0f04da 0x1ec42b28c8d1722 0x8b40d5847101f2) (w 0x19cc13682891a1e 0x1e540ba804502c6 0x11240e24175804a 0x58e012816302ea)) (q (w 0x20cc0b182b510f5 0x5d40cc884c82eb 0x87a0bac16310f6 0x5d40d781998ee2) (w 0x21920b1c02502c6 0x58c01281af1a8a 0x20cc0b18e8a82eb 0x2af43d6416382ea))))) (q (q (q (q (w 0x226420b865d1146 0x22543158891091a 0x9450886270ee2 0xf444f81631126) (w 0x1594301417585b6 0x22520bac02502ea 0x2bcc3d68833040e 0x1bdc4d38a210e1e)) (q (w 0x941ab8417087a 0x5d443d81631126 0xd20d5c03d113e 0x5f444e40358236) (w 0x224c012865d006a 0x46e01e889f02c6 0x9408d86650599 0x2afa08dc17510f6))) (q (q (w 0x2254187889909a6 0xf444f81631126 0x5f608d88a31122 0x228c44c81ab1099) (w 0x28a08dc8910236 0x46c0cb80a3847e 0x5d443d817d040e 0xa6208dc30f004a)) (q (w 0x37407c89cf05c2 0x1444432871104da 0x224c07f816f1536 0x158c0ba887b02c6) (w 0x197452780250236 0x158c315862708f2 0x9408d87711066 0x37e207fc8990932)))) (q (q (q (w 0x189c07f865d0a4a 0x3fe012811b0ac6 0x21920bec6690f49 0x474136889501e2) (w 0x228c292825d12ee 0x3fc44b8001003e 0x58c449817d1132 0x21ec08d87711066)) (q (w 0x41a012c02502ea 0x1b040a840f18ace 0x4a07fc5bb0bea 0x42083cdb302ba) (w 0x8f2083c10702ba 0x34a08dc617121e 0x11a423280eb01ce 0x2be401240d38236))) (q (q (w 0x13d4278800a81cf 0x46e30c829681d7 0x3cc14d85270ab5 0x331c34b411d8792) (w 0x8342918bab0016 0x1c743c481311732 0x2c1a0a8c52504ea 0x58e5e686bd0446)) (q (w 0x7a0bac6330049 0xac441d417d8496 0x9424680010c72 0x17d4299419782fa) (w 0xd5c1b68a03072a 0x161c0cb887f10fa 0x1bf438089cd1442 0x249a0cbc47f0912)))))) (q (q (q (q (q (w 0x194c45488b90b62 0x65c06d84c70c72 0x5f40128c350cca 0x4246848908fe) (w 0x5f401280010682 0x60c00f40db807a 0x11d40f3866501b6 0x7a06dc17d004a)) (q (w 0x2e7206dc0db1a82 0x1ecc13180a118fe 0x36c31440a18c3a 0x16f46fa40db8cca) (w 0x60e13b82d282fb 0x132400381010a21 0x65e2b38a408203 0x164a0d5c6690019))) (q (q (w 0x2eac1268c970802 0x2b945cf818b041a 0x1fa0c5c27501da 0x5d2070c48701c2) (w 0x1cc03641c58056 0x1b630c85290a4e 0x1ce0ed82570da1 0xb9c18d83190015)) (q (w 0x79e0d5801e83b7 0x2a3418786690431 0xf42116c01f01b6 0x8fe2c685910806) (w 0x9261b483c50699 0x282125c2230b1d 0x333a050c26d01f2 0x7c430866900a2)))) (q (q (q (w 0x23a450088fa81f3 0x23c46dd805684c7 0x2e1c01d859d01fe 0x1bdc4d38a7f0e1e) (w 0x218441487ab0fda 0x22d412d843b02ee 0xf447d80f911d2 0x3fe21d8177087a)) (q (w 0x82443c82a910c1 0x11c1da80ff118a 0x1f1c5b84209911e 0x81c0fd8b3115ce) (w 0x3fc46284270412 0x11c07c83b508fa 0x149438e80e681ff 0x148c4aa810281cf))) (q (q (w 0x3a464883c90712 0x10ac16280c9053a 0x3fc073861b0262 0x11c0708313090e) (w 0xc4c2ba80f9003e 0x1efc05f40e7807a 0x9b45f181630f66 0x21e42c683c91642)) (q (w 0xaec2ca85b106d2 0x288401d8b871506 0x237c37b80e514fe 0x23140bb8c6b087a) (w 0x234c29288fb082e 0x3e447488b501fe 0x39c01e801f10c2 0xec05e88f08077))))) (q (q (q (q (w 0x3e4474803d11f6 0x370407380ff116a 0x28201dc8610386 0x68c01240bd8a4a) (w 0x6840e140e78056 0x6dc430862901ce 0x39e01d802b004a 0x39e073826d1b81)) (q (w 0x39c01d87710f9d 0x1e5405e801e81f3 0xec073877101f2 0x334401d80e701ba) (w 0x14b404e844e8077 0x76c28682ed0522 0xbfc13a82050fc6 0x114a05ec4c309d2))) (q (q (w 0x10f41a7850f0c0e 0x54296823e81cf 0x18c1178b9a802b 0x17c32283ed01f3) (w 0x15e415f887905fa 0x1aa07fc66d11fa 0xbf41448847018e 0x8646d782cb04de)) (q (w 0x3fc47b866d0fb6 0x30cc18b40ff91fa 0x40e6ed80ff0cda 0x2a320b1c4cf1c71) (w 0x3fe07f88a30206 0x40e20784cb0a1d 0xeaa0d1c24305d9 0x154c2d885170666)))) (q (q (q (w 0x28843878a8306d2 0x10f437b89a714fe 0x23a40bb88b5082e 0x231447d848d091e) (w 0x29401e801f0a4a 0x401d801d0aca 0xaf402b81be836f 0x231447d803b11d2)) (q (w 0x29401e84af108e 0x6dc000803b003a 0x2e2c57240578962 0x1f52052c26d17d2) (w 0x28845a341b78002 0xf414941bf8e9a 0x1c420e1c847116a 0x70e45a81c303de))) (q (q (w 0x105c53c805711bd 0x22d4474803d11f6 0x11f4155871111a6 0x70e01d80e30386) (w 0x293c3bb846f04c5 0xf402b81db91be 0x22d421d8a2d08e2 0x211c0b788f10906)) (q (w 0x7be47481c3090e 0x1f3a0edc1db11d1 0x19cc00f81cb0b4a 0x70c2418487008a) (w 0x11601d81ef0aca 0x22d40bb84170585 0xec0f088c501c6 0x5de01e88fb11d2))))))))) (q (q (q (q (q (q (q (q (w 0x5de0bb808f0075 0x1c042de85bb0881 0x1ddc56a816b02de 0x20a446f8a4f03b6) (w 0x23ec47484170fda 0x22d402b88d306da 0xf401d81e101c6 0x1145b6817711e2)) (q (w 0x8b425680458076 0x6ac07b4057808a 0x15c00e8045003e 0x38e334862680af) (w 0xec02b8565008a 0x1161af844e8077 0x14202bc6330075 0x31ac40640518cd2))) (q (q (w 0x1fc407082071012 0x20540448811058e 0x9b430e825d01ef 0xaec3fc82af0ffa) (w 0x7842b18805008e 0x25fc0c241778a4a 0x20940bb866900a2 0x2092028c1e10592)) (q (w 0x8c407b41778592 0x9b440280470c3a 0x1fe43f887fd091e 0xb1c15780e30c56) (w 0x78416488250576 0x2092028c0510a4a 0x14602882c9003e 0x204207bc6311051)))) (q (q (q (w 0x61602882690c62 0x20020e1c0db1052 0x18a20e5c02b0c66 0x1c5470441db8906) (w 0x20845a1874103df 0x7ee0e18815007a 0x614414865d03b5 0x163c16b828483b7)) (q (w 0x1914139806107c2 0x131c0ed85130b2a 0x16c400f8931126e 0x21c042808903f6) (w 0x70c40a803d1042 0x614414865d0002 0x1ff42638ae8810f 0x288438982a90a2a))) (q (q (w 0x5ea0edc0850112 0x76c1cc8369136a 0x21c40280830112 0x20340e7870c82f7) (w 0x1340288aeb02f6 0x19c02580690092 0x5ee043880500ca 0x1fe40bd82c10fe1)) (q (w 0x38602380e082f7 0x5ec07082c70fe1 0x386285808703c2 0x38607081850471) (w 0x38607081c31029 0x1fc20bdc02b14a1 0x1bd4163880d0cf6 0x20a406d865d102a))))) (q (q (q (q (w 0x20140708809030a 0x2bac01e8821010e 0x1a4024804d00a2 0x5dc03280670096) (w 0x24240d484b680a3 0xec41b48acc810f 0x35c6ab841d06ba 0x1040b9811100c6)) (q (w 0x3860d481a50916 0x20143108357037d 0x38468741739012 0x1fd40c1880d02e6) (w 0x25d440440e180a2 0x9b404380e1015e 0x2c7a070c0510fea 0x156c4f483690ace))) (q (q (w 0x207440c81cd0a4a 0x20c04485b50b72 0x20e2d880510fea 0x38607082bf0ff1) (w 0x37c07082cb0fe1 0x29fc0418b4281bf 0x14543888713142e 0x20540f7874e8107)) (q (w 0x20a06fc62101be 0x134c11c408389a6 0x13246d040e18992 0x48c0314173902a) (w 0x60e31c880082ef 0x20942b28bd71051 0x61602887f501be 0x1ff423e80831019)))) (q (q (q (w 0x22415e82a70fe2 0x20544108185010a 0x1fd42b280e316da 0x37c412803d00a2) (w 0x20c0e587f88107 0x20e0c280df104a 0x13402880890035 0x205200dc3570096)) (q (w 0x2014404801b135a 0x1443fa876f07f2 0x2092042c0df104a 0x21604280df0cd2) (w 0x209402882e30fe9 0x6c402418581be 0x21440a8809030a 0x209402887f5011e))) (q (q (w 0x36c07b401b81be 0x2094041801d1022 0x1fcc53c408581be 0x20340448085102a) (w 0x74408801b1012 0x3de06f88250106 0x20145058ac90119 0x38453c86f50e22)) (q (w 0x2e43f88085102a 0x1fd4044828101ee 0x2bac00d880d00a2 0x12c0348049009a) (w 0xf4410806500ce 0x20c00e88111012 0x60a042c0df104a 0x204404287f90056)))))) (q (q (q (q (q (w 0x37c4128083003a 0x20140558172810b 0x36c32e881507f6 0x1443fa86311052) (w 0x20c57580df104a 0x12c0348049009a 0x6c406806500ce 0x12c4408401b810a)) (q (w 0x66a00dc0850036 0x184583404984ea 0x236c01e88dc8097 0x47c1e28062809b) (w 0x1461068205024e 0x4141df86e703e1 0x1c5439d849b1672 0x1cac4c789a70d5e))) (q (q (w 0x19600d84c90e4a 0xefc37e86af0935 0x246432586c708aa 0xdc403281210a7e) (w 0x1fa403183d515aa 0x19600d84c90f4e 0x2344032829f1119 0x13a4461861d047a)) (q (w 0x23e429583370af2 0x53c46e88e711de 0x57408b8cc10002 0x19742e485b1040a) (w 0x162c49786570cc2 0x49c295811f124a 0xba417380510ec2 0xbd443740658642)))) (q (q (q (w 0xa2414f890280cf 0x1d1c4d3843f015e 0x42c43f40698c42 0x13240ab829f0a7e) (w 0x22ec3c588b9116e 0x28243a6858700d2 0x187411e86210e8a 0x1b62034c01b0ec2)) (q (w 0x55c1ba849b14d2 0x232c54281030992 0x1a447088ed11ae 0x1d3c3578a090e2a) (w 0x8f431087470e8a 0x198403284e90c3a 0x162c32b85b10b92 0x33040008579124a))) (q (q (w 0x1440ae8117125e 0x1d84093852b066e 0xba408f806307aa 0x19619082e7040a) (w 0x185c050822b173d 0x3ec08840698c36 0x1040b8827104da 0x20e0658bdb010e)) (q (w 0x1c9a042c2bb0f71 0x2263f480310066 0x132401d80db0fb1 0x18cc3e2408d89b6) (w 0x19743f6802b0157 0x2a0c3e440b98f7a 0x1ee404787cd05c6 0x19a44cb87d90576))))) (q (q (q (q (w 0xf43f289eb0e56 0xcc32e87ed0172 0xc658187d10062 0x22205cc6210fd1) (w 0x267c55140318062 0x640c740df8c42 0x19ec1fc8be48033 0x19ec15a87b481c3)) (q (w 0xc458187d10112 0x1f344c387c881ef 0x3841fc84790326 0x1ee407b87c10c52) (w 0xc458187d10a76 0x1ef42a08725139a 0x2c343e640e18112 0x1dbc3e480f787f2))) (q (q (w 0xc4016803301c2 0x265c58187d10112 0x3da070c5410e56 0x224018802d0066) (w 0x1dbc3e48b030fa2 0x2240188b030fa2 0x2142a0872b132e 0x2db4042403181c2)) (q (w 0x197431887ec810b 0xac405187c08113 0x10bc3da82c70f72 0xc43ee80890faa) (w 0x1f0415787b88113 0x1f74044820705aa 0x28e33d80898062 0xc43ee80890009)))) (q (q (q (w 0x22416387b88113 0x2d02044c0a30f6a 0xd5c1cb86dd1412 0x1f443e6802d0066) (w 0x6dc3f640a38112 0x3de01e87e481c3 0x1f543ec808d1669 0xbc019800101b6)) (q (w 0x3dc1c880890fa2 0x12c431887d48113 0x22604487ed0146 0xaf43da848f0109) (w 0x2243e480310fba 0x1cc01580a8810b 0x1dc43da82c70f72 0x1f242b180850f7a))) (q (q (w 0x1ce01887dd0112 0x116400384d301c1 0x1ed2017c02f0066 0x1cc3e082b10ee2) (w 0x2243e480310fba 0xdfc23d80d280e7 0x37c3f240858ace 0xc43ee85610ace)) (q (w 0x1fa2044c0730fd2 0x2c32046c0730592 0x2e2016c02d0066 0xb43e440a380e6) (w 0x28845048247010a 0xc43ee874d0e8a 0x28c04687b90f9a 0x21616587b4805b))))))) (q (q (q (q (q (q (w 0xb603987e9005a 0x23603982cb0fd1 0x1cfc3ec84ad0fa9 0x18843a28a09005e) (w 0x1fa401980ed0fa2 0x1fa4042802d00e6 0x9d4055402f80e6 0xc43ee802f0c12)) (q (w 0xbc16487b8805f 0x16a017c0730fd2 0x1f640058d570112 0x329c0438c7d034a) (w 0x734136821d131a 0xb2415f87b90f7a 0x1cc3f4808d0f6a 0x1fb401887dd005a))) (q (q (w 0xacc3e0402d805e 0xb603987e9005a 0x186c24280cb0089 0x1004120402f84e2) (w 0xf8400a40318b26 0x5d401d40159732 0x11600d89488067 0x19da027c01b009d)) (q (w 0x6c04c405b8036 0x6c4a54073805a 0x6c0014085805a 0x6c0404003805a) (w 0x6c0dd4081805a 0x23600d86b28113 0x266016801b16f9 0x28e016801b05f5)))) (q (q (q (w 0x6e016801b02f9 0x261c299821b0119 0x18c401d402d86ae 0x132400088dc811b) (w 0x2ae47388d1199a 0x21205ccaa917a1 0x1c4450086b902d6 0xc8c04d40858e76)) (q (w 0x10e02188308137 0x343a069c26d16d1 0x9ac14640df834a 0x32c39184e881c3) (w 0x31d401781a081ef 0xcb2017cbc1007a 0x92c14240fb9742 0x3140798b9e820b))) (q (q (w 0x3ec2ef809a8217 0x52c182828881f7 0x45e09c82428223 0x195a08fc4e114a9) (w 0x3ee5fe865301f6 0x3ea08fc417023d 0x64c24040fb941e 0x220c06c8d0f0112)) (q (w 0xd4c05780b1016e 0x2a2c22a8a8707ea 0x15143c9843d087e 0x2c64c78a0b139e) (w 0x64c0578d0f03d5 0xb8c4548987155a 0x15144e780b1118e 0x187c02682bd10da))))) (q (q (q (q (w 0xb8c55888a88163 0x2c4388861f009a 0x197402b40b191ae 0x231c37a88a90afa) (w 0x9430f804d0162 0x235c15e886d0056 0x293c0a488a88163 0x187c02684510dea)) (q (w 0x36605888d70a16 0xb429f81bd1105 0x16742a2898f01f6 0x2ea438880b711b2) (w 0x5bc56989d91d22 0x105c1ab88d70f26 0x78432e89370b62 0x131c015861f009a))) (q (q (w 0x231c17188a90162 0x15c15e886d01b2 0xaf4436802b004a 0x22a405481ea805b) (w 0xb4002865d0442 0x21b4015861f009a 0xa4314402d857a 0xb446a866901c6)) (q (w 0x20ea014c2bd10da 0x231a016c0290e06 0x1433d88d70dea 0x187c026802d11aa) (w 0xa441d89ab1152 0x10f45278a068153 0xec0cf88d705aa 0x22a41ab80a90cba)))) (q (q (q (w 0x78430f804d1356 0xb446a80291076 0x22e405d801e8053 0x1974019402d8052) (w 0x270a016c02d0056 0x15630f88a900aa 0x235c46c80490049 0x15412c862f0c66)) (q (w 0xa445c82b11106 0x15412c88d68093 0xec024883b035e 0x23c32e88d5118e) (w 0xa445c88db0cd2 0xb40dc4049807a 0x22e40248aa71076 0x5ec43640298052))) (q (q (w 0x21b2024c1ad005b 0x236415e85250142 0x20ec21d80290c5e 0x20202ac7710076) (w 0xb42dc8b4b0006 0x13401488550f26 0xec02a88d70c3e 0xe2858a4f118e)) (q (w 0x43414f8159028d 0x18742c583491aae 0x2d6c29c402d84ea 0x151405a405593ae) (w 0x165401685b10a6e 0x10e43bc80af00aa 0xb0413a861d1076 0x7144368217033a)))))) (q (q (q (q (q (w 0x18bc46b88d90a4a 0xd5c0268259082e 0x293c00188a9008e 0xa442a861f118e) (w 0xe21d850b0076 0xe4416081431075 0x10ec285802910aa 0x18bc0c588d8805b)) (q (w 0xec0148207042e 0x21b401688a90212 0xe01d81c50006 0x2154528802b064d) (w 0xec01480031106 0x74c1068bce8007 0x14940a882ad0b52 0xa402482750056))) (q (q (w 0xf92016ca51003e 0xeb40648d57088a 0x121c1898575017a 0x77413a87e3007a) (w 0x16e444181e30b2a 0x21b401688d7055e 0x7c528804d0056 0x187c28580031172)) (q (w 0xe01d802910aa 0xec00f81ab14a1 0xe2001c00311aa 0x10e4034402d8052) (w 0xabc4418c09052a 0x97c016886d18ea 0x36c32e827307c2 0xf401488550006)))) (q (q (q (w 0x11e15d886c8073 0x215401c85a714ca 0x22c43640398052 0x1ac2d4814b005a) (w 0x36c32e80390c8a 0x11a016c0290006 0xc32e802d0176 0xe00f802910aa)) (q (w 0x4ec097815b0225 0x89c0fa40299492 0xbcc03f402d83e6 0x355c15040398082) (w 0x12600081c6808f 0x12c462f81350425 0x41a026c4c109d2 0xc841984055827e))) (q (q (w 0x6040ec406980f2 0x79c06d803280d7 0x1fe32e808c8067 0x8f2040c96f10f9) (w 0x17644bb8cc102a6 0x286620818e8117 0x2a60b880e90225 0x2c60e082770479)) (q (w 0x10042c782d70c89 0x2c2ea85a10f2e 0x1e5a05ac321063e 0x9b44bb40b79bc2) (w 0x2f607281f88177 0x31ac44140c98002 0x342064c8810192 0x346447801d803a))))) (q (q (q (q (w 0x20205ec65d0179 0x2f4067850f13f6 0x22143b8887d082e 0x223c01e888b0066) (w 0x223c00e887f0cba 0x105c064401d8cba 0xf44458033110a 0x123c23e887d10fe)) (q (w 0x2a9c00ec01d0c52 0x326189801c817b 0x23c44782591101 0x221c01988850cba) (w 0x2f045b6888b10fa 0x742438c0f0ad6 0x2f2064c0bd0192 0x87a05ec01d01ee))) (q (q (w 0x7405e8199005e 0x740648862803b 0x21f40378080803b 0x221400e88310ade) (w 0xbe01e888b0066 0x21fc0178bd701a1 0x1be00e80c0805f 0x5bc5e0811f10f9)) (q (w 0x74401e888b110e 0xbc04788810a16 0x2212017c01d1062 0x1ba017c02f0066) (w 0x19740fc406f8502 0x1bc43180050056 0x740214005805e 0x288c4464005800a)))) (q (q (q (w 0x2a14445401d800a 0x176429285530ac2 0x22040ab8dc706d2 0x4441801d0e22) (w 0x8f4236401d90fa 0x10e13d8144805f 0x26a037c2610c75 0x2372004c0090f2e)) (q (w 0xa92040c003057e 0x94c11a82e700aa 0x41a02ac275049e 0x23e17382ef0602) (w 0x21a01cc4850071 0x2154441883b04da 0x237416482b30596 0x2cc0bb40878006))) (q (q (w 0x814028800b0786 0x102400540518416 0x2372059c25502ce 0x21b205ec0030566) (w 0x2f444140c18102 0x2154646886c817b 0xacc16482bf1106 0x2152064c00311ba)) (q (w 0xafc43640cf8592 0x34404388b881a3 0x32f2043c00311ba 0xfa421f8303015e) (w 0x1d1c4d382c910aa 0x21c040886d0c42 0x156a043c00311ba 0x3462938cad0706)))))))) (q (q (q (q (q (q (w 0x6946bf821d0871 0x3b42f180d1008e 0xa8404988551076 0xb2416580c918d2) (w 0x2374040886d04da 0x73406740938006 0x24e00188dd0126 0x36600182c911b9)) (q (w 0x101406883c9008d 0x20ec04d865104da 0x20416580c910da 0x237406c8855039a) (w 0x1a2023c0930006 0x2e84282406982c2 0x130c02640818812 0x35c53782a2809b))) (q (q (w 0x16e401f86f90612 0x1d144d2874d0b0e 0x197c05a8654807f 0x41c14f40938b92) (w 0x9bc18e827913ce 0x299413c81fe816b 0x291415240c984da 0x14a4293827d01e6)) (q (w 0x34613a871d12ee 0x20ea06cc52d17c1 0x33a06dc0cb0596 0x13a42608a65197a) (w 0x237406d800311ba 0x25d445c40db8006 0x2bc00188dd01b6 0x29942d3831681c7)))) (q (q (q (w 0x4540f640f785fa 0xb3c12440fb81c6 0x355c00d853d0a56 0x5ac0b6880f008a) (w 0x17e428b404582d2 0xb2c41d8045066a 0xd440d480df0f26 0xd6407b8a6505e2)) (q (w 0x26641a786c51152 0x1d3c38a874d0b0e 0x236c24087510d06 0xbf418b80950cbe) (w 0x343c0c9826d0512 0x38c3108747139a 0x11c46b80db1172 0x21c46a80fb017a))) (q (q (w 0x6a022c00311ba 0x6cc29f817f00e6 0xc2c14f829d01ae 0x1204022830905a2) (w 0x27342c3865f11b6 0x1d343a88353012a 0xd6444b83170e8e 0xa2417e86211332)) (q (w 0x11c68788d70326 0x22e43c980bd04da 0x38c00188dd01b6 0xc46e80cf01f6) (w 0xec47e40038182 0xee01288a08037 0xa022c6310005 0xcc0384047811a))))) (q (q (q (q (w 0x21e295810a80e7 0x1cc13a897707ca 0x7c01581290e3a 0x160409182ec817b) (w 0x9d438e83e50a56 0xc2060c93f124a 0xa6c1bd846b0102 0x10c3b08bab16ae)) (q (w 0x185c11e8431041a 0x16a449f81b10182 0x8f410680148063 0x5c2ee8504802b) (w 0xc6c56040438066 0x3cc147837b0086 0x1c741f2852b04ce 0x1cc0728031002a))) (q (q (w 0x374019802b007a 0x5600f80bd08f2 0xc6072807f0005 0x23c0da820b03b1) (w 0x10e03980e504ea 0xc6c0188c751859 0x10e4053803d00e6 0x10e402180e5002a)) (q (w 0x232021c0e5002a 0x10c5cf4081863a 0x5413a861d0872 0x76200ac07301ca) (w 0xf84152858f00aa 0x244426282d905ba 0x9d40568141124a 0x161432a808c8087)))) (q (q (q (w 0x10c0018275011e 0xac01e8c7501aa 0x5430b852d0a56 0x5601980e500e6) (w 0xce07280810005 0x394001807f002a 0xcc2a5808c802b 0x5401880e50006)) (q (w 0xc632e8036802b 0x13200ac015003d 0x5a019c01504ea 0x102403482ff07e2) (w 0x24c401884e90432 0x5413a80330cba 0x542588047063a 0x5e2588046802b))) (q (q (w 0x5e00b865d0431 0xac00a89f70009 0x7c0d5801700e2 0x1431c8024800b) (w 0xa00ac0010006 0x15a00bc0010c72 0x160028025002a 0xa00ac0170035)) (q (w 0x8c45840178002 0xbe40fe82b6803f 0x1dac08b80ac8047 0x131c24f845306d2) (w 0x90c05640258232 0xd3c05780250516 0x9608c8a1b087e 0xae2c680510b15)))))) (q (q (q (q (q (w 0x1d62018c00519f1 0xf8414240338ada 0x16b43228a650caa 0x168432f80930b92) (w 0x14ac51e8c44806f 0x8a411180b71862 0x1724000814d060e 0x197c01b85a10126)) (q (w 0x23ba01bc5a10d92 0x14422403d800a 0x11e00288768087 0x125a026c0051185) (w 0x144684051800a 0x15e00288b280ab 0x2232034c00511f1 0x1447a4071800a))) (q (q (w 0x1fe002866c80e7 0x239a040c0050f4d 0x1442f408d800a 0x24e0028bee811f) (w 0x1da05bc0051a31 0x1407f4077800a 0x30600280f0817b 0x3602055c0050155)) (q (w 0x3cc1524005800a 0x356319803a819f 0x14a40ea8527019d 0x18bc03940cf8c32) (w 0xb45c886d081b7 0xb60e68257032e 0x1e64005831b053d 0x9206ec2750b42)))) (q (q (q (w 0x374296852b025a 0x269c504845501ae 0x18c43a387450006 0x15b43ba8c170c42) (w 0x122c033800514c2 0x11ec435848510d2 0x3f400140259836 0x21a401288790002)) (q (w 0x11ec242886f10d6 0x2984020856d0916 0x2c40148008804b 0x15b43ba804102aa) (w 0x37620687ac8053 0xd7c59980d91aad 0xcc1dc807b0b96 0x1684073886901ba))) (q (q (w 0x282438a862f10e6 0x1d1c3a2874f134e 0xbd44358c210c42 0x1042b6886f0162) (w 0x298401280291b5e 0x7dc4c84029800a 0x19ac3fd84070c16 0xa4054841f12b2)) (q (w 0x15b43ba8041004a 0xa012c00514c2 0xc6c61040298956 0x329c15182bf000a) (w 0xafc165882f01d2 0x9d46114033800a 0x287203dc0010006 0x1214434843f046e))))) (q (w 0x1ec14f83251666 0x282438a800701ae 0x1d1c3a2874f134e 0x20bc020886f0c42) (w 0xc0028a610596 0x78002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,1785946),(2,1491124),(3,77077286047100121035497524),(4,140203907596471),(5,13825851550),(6,140753260781755),(7,140203572076725),(8,981874339568910491),(9,981891931754954907),(10,8456699963),(11,2089050),(12,9445881516150388089015),(13,17046683768),(14,56829669416150588117591347770742784054),(15,1080992566852034632),(17,842272647866065050),(18,72846267039377805586407476),(19,933476914734918036279056326741),(20,999914579554418778),(21,71939794188743396600070299),(22,72544109506569978837803144),(23,999917328065118358),(24,1491096),(25,98967187873913),(26,9445881512852390150330),(27,17114734827),(28,8265100722255575720089),(29,12483231802),(30,15436021862),(31,7647062697688745981707615027839063),(33,10201530392),(34,1785983),(35,12080578612),(36,17114595424),(37,112712425496743),(38,14228062292),(39,1842014031989407748),(40,1008925627771322520),(41,77077839584549566758142111),(42,14362280022),(43,13422755912),(44,9408897946663968497839),(45,1805985234970443780),(47,1153053461707137181),(49,13691617436),(50,9408897926870947217567),(51,1008923976355536948),(52,16107110512),(53,1035923583082487973),(54,1040456322788008104),(55,544509282877826401287856176274141098754074),(56,12214796342),(57,15704457322),(58,968389381894693023),(59,571996006187066865446431162518),(61,1148518522374479924),(63,141304291786976),(64,983045),(65,557138307568846154461424722073),(66,69786761958417664371314779254482501636),(67,71032878427068695603118242),(68,487303126865505672410533518177031822655492),(69,77077692010600827519951026),(70,15033368672),(71,11275272232),(72,116560447348820),(73,824250549083619368),(74,17181794485),(75,1540282755445907475),(76,25692219515670119061798916),(77,140201558532279),(78,106663500800149),(79,140753260781749),(80,1148544913539522743),(81,1878060423946084380),(82,69521167552051121539530905),(83,116011497177239),(85,123159664590943),(86,63475763668198435427893396),(88,8265109729454964678809),(89,16040845503),(90,77077064627628293817278617),(91,17047175288),(92,945860387634847894),(93,1058472920119435445),(94,139654084690046),(95,873797844385079445),(96,128107803123881),(97,873797844385112213),(98,13020618931),(100,918834941445611673),(103,8523418197379478118575),(104,69823657405502943237988535),(105,959370087005331609),(106,12483289208),(108,1071986469458370723),(109,15704514680),(112,71635791603187893757296788),(117,122610245099694),(119,102266795941942),(121,968380584794800279),(124,1067465274423681180),(128,106398090135932982180126741),(129,1585329197751689295),(130,71939794188730202729193658),(135,1040435979809603747),(136,12148162717),(140,14698569890),(141,8781690619464139595955),(142,71939609631215274062962839),(150,986394983572717723),(152,14295916706),(155,1531327239547142229),(158,116558635663509),(169,77077802691061419875950755),(177,193520556793887),(178,140203773485214),(195,7416352313939464470549),(196,131953610137712),(198,100617462063273),(199,140202699579566),(200,918833841128644764),(202,8781708643209840279710),(209,873801694353637530),(211,8670929096825860694165),(232,1008923976489754678),(235,6652870534546689889019975344390177),(239,631421359829732681397136998572),(244,102266796236854),(256,1585320401457250333),(264,132507192058014),(266,959367338092019860),(281,72846303932862655343345815),(285,116560715538516),(286,14430134434),(290,8670987645269411512482),(294,8191322756459869184150),(299,1040442027123564713),(301,508960089911664685),(303,1148547663124029642),(306,968378385771700377),(315,968374536541331609),(319,1058449279075770522),(321,195720653479981),(328,1062978718837366954),(330,1153061708111732919),(332,12544601219522859647061),(347,846779546430947482),(348,132507192090782),(367,1157565306195509404),(370,127008827957397),(379,140203504967863),(391,15101018170),(395,1917114),(413,8892402629444485013660),(500,1843372),(510,8892375579258613211272),(520,1585320401457225801),(540,981902380739748003),(628,1745068),(657,1040445327000658083),(707,3481959),(767,7527113854721228750996),(772,1040432131183288470),(838,46734143561769),(861,13577312605488510935113),(862,103366375415972),(886,423386199433461828),(887,544992186069606473),(906,3514721),(910,124258908332215),(911,22885007428),(915,66527366266918),(916,544992185599729702),(939,1067452629435916436),(943,104466155479210),(962,140203907670206),(983,66526762426390),(1009,129206912049330),(1019,594281343602018690347736285320),(1039,1053958868621434964),(1151,1058450378587521197),(1160,140753260478620),(1161,108207052178267416849866790),(1170,15906726044),(1173,3375225),(1178,109409528037479),(1182,102266259726501),(1190,1080992565644075062),(1208,104466155479194),(1209,186922681409555),(1216,3481957),(1234,3383679),(1235,3416405),(1248,1144036913717887150),(1250,3449209),(1254,3416421),(1255,3449173),(1284,3383639),(1285,3449175),(1292,71939757146614470708412578),(1294,1585320401255981088),(1317,9408807858725817925782),(1322,1540287703718486089),(1325,8120868937),(1328,12080971897),(1330,13691756725),(1336,59379332448276),(1343,3481969),(1347,22817710157),(1359,436900846740365337),(1370,1058458075168858268),(1396,999917329071923353),(1416,8855473082259450224692),(1424,8781690634857772146863),(1427,129206710624419),(1429,186922681409565),(1445,436900846606131229),(1449,1148544913002586302),(1450,15033426016),(1469,959370087273767065),(1478,1148548761762881719),(1482,1053959969072488543),(1506,126457461932231),(1523,968374537145335961),(1524,968374537346662553),(1525,140200283398310),(1538,8781708649256550129839),(1552,139650460450868),(1554,128654940790836),(1557,1148544913472209071),(1563,860289794953273506),(1569,968391030021103769),(1583,13691756731),(1591,128653061988458),(1602,855784546662473897),(1603,1148547112495603902),(1604,1040432131384615062),(1605,8523364145386782736542),(1606,1040435979809628329),(1615,8781690634858913095846),(1622,1148531167764930743),(1625,1148540514955804839),(1626,140203907522741),(1630,846776247359185044),(1655,1062978719843868847),(1656,139649252049017),(1658,139650191573113),(1671,100617461989524),(1684,9445881514501926084833),(1692,99517749035165),(1704,16175079605),(1707,873798943896707223),(1720,116011228913830),(1726,8781713157804248031390),(1727,127007687352483),(1751,139650057355385),(1772,8634112146777865838632),(1777,12215189625),(1790,11275534457),(1792,128654941036650),(1795,128654135730282),(1809,126455917781094),(1840,128655075254378),(1850,103371791662201263306391574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108728 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x36bc2c38b110a7d 0x9431080070e9a 0x388c0d982cb105e 0x1e5308005039a) (w 0x388c003872910cd 0x298400281b3039a 0x30842f18cac800f 0x182413a80c50236)) (q (w 0x11541b480d70546 0x29840028a0908a6 0x19c37788711256 0x2cc23640a988a2) (w 0x18640628385193e 0x3760e686090546 0x16c4059893508d9 0x9dc11e80dd1c46))) (q (q (w 0x2984165882f01da 0x301450c40b3800a 0x26c6d7862f10e6 0x8f406e8381178a) (w 0xb2c41780ed04ee 0x31413a861914c2 0xc8c52540df800a 0x2cc06f80751842)) (q (w 0x2f9c1518275018a 0x20bc0768277047a 0x1d60028a610596 0x32cc07580451b5d) (w 0x3b413b823d08da 0x11653080050392 0x388c02283690e4d 0x3b413b823d01ba)))) (q (q (q (w 0x140d982cb105e 0x14058807514c2 0x116165882f14c2 0x11443580070151) (w 0x35c03d82a080eb 0x18843a28a0908aa 0x14435800700ce 0xff4119407b808a)) (q (w 0x95c2b38609005a 0x21943fb82a2805b 0xfc31980d70182 0x9443a86210f5e) (w 0x1ec6d7802d1c46 0xcc03a88670082 0x1144358067000e 0x298400282cb105e))) (q (q (w 0xa012c2bf000f 0x23a016c0010c6a 0x31bc039403394c2 0x1166d7801a807f) (w 0x1a2033ce6100e5 0x1842ff40758312 0x86010809880c3 0x22a03dc48b0105)) (q (w 0x405a40838142 0x22e21780028003 0xa04cc1190005 0x13c400140a9879e) (w 0x2d625780028167 0xa060c4f50005 0x12c400140c58966 0x37e095800281bb))))) (q (q (q (q (w 0xa071c1250005 0x4b400140e5896a 0x39e24c81328007 0x10e2075c49907a1) (w 0x126400940f18932 0x4624c80108027 0xe207bc4990989 0x364015403980f6)) (q (w 0x2fa412882648057 0x1c4157808e80f7 0x309400b40d99bc6 0x197c00c800881f7) (w 0x1417b80068013 0x1aea003c0fb008e 0x105c10080850b6e 0x17643308d288033))) (q (q (w 0x91402e82de808f 0x321c1e18523186e 0x163412f826d0802 0x35c2042c5250bb2) (w 0x21404d80eb0096 0x5c01a861d0692 0x17642c6825f04da 0xac4b8404b8a4a)) (q (w 0x1494023804b063a 0x11e00385950bb2 0x196c61580530015 0x2302029c0a116a6) (w 0x9b414c4085903e 0x2143108747134e 0x5c078878501d7 0x35fc07540fb991a)))) (q (q (q (w 0x9b40298c8d01f6 0x1b430e40eb8f0a 0x3ac1368c8d0262 0x9b40878007008e) (w 0x165c034406d800e 0x1e1403680eb80e6 0x474017406d808e 0x178c050838702a6)) (q (w 0xc7418b402f8136 0x32f2023c04700da 0x4140ef80a5017e 0x119c1bd83ff00a2) (w 0x187429580f308da 0x26c5c6826d164e 0x34e403140518cb6 0x162c49e82030786))) (q (q (w 0x14430b8291047a 0x9b432d8b8d0136 0xa7a028c2f7031e 0x1440b2864d01ea) (w 0x77a028c29504da 0x19341ff80e700ba 0x11b40af809b063a 0x69c07980ad0172)) (q (w 0x14421387e3164e 0x63c1368017052a 0x1765c6831680a3 0xfc16585971085) (w 0x1654028805c80db 0x296c00f405d831e 0x3b4574824d010a 0x1b4075401f81d6)))))) (q (q (q (q (q (w 0x14402e85eb003e 0x11c003818f0b2a 0x21c30e401f8012 0x9b42f08d7d032a) (w 0xc8c642807900fa 0xc8c6428dfc80bb 0x165402e80eb00f6 0x11c0048007003e)) (q (w 0x4340f2806a8013 0x2bc06b8d0f0542 0x269c504843f08aa 0x7e13687470e8a) (w 0x11e1b783530dd9 0x6a016c02d00e5 0x36c00d406b8c5e 0x304059800a80db))) (q (q (w 0x2fc17280770017 0x18c00180610046 0x187407280c50a4e 0x8e045826f1afe) (w 0xbf44b8813d0511 0x1cc016806a80c3 0xbe017805280d7 0x272029c63500e5)) (q (w 0x317c17440138026 0x1de31c803a80e7 0x115421f80d7030d 0x14ac00182ec80f3) (w 0x14ac2c5407b8c32 0xcec001407d8152 0x2dea001c0e300fa 0xacc0e8407d85fa)))) (q (q (q (w 0xacc0f440858156 0xc403e80d4810f 0x26e018807d010e 0x1d4033894d0031) (w 0x1c5465a801d0822 0x21f43bf8a7f1412 0x1d3c4e2888f110a 0x1884159874d0e8a)) (q (w 0x310c25c80850072 0x6604d803101b2 0x1f401d809b0029 0x37200ac0190062) (w 0x9b410a40198c62 0x23c0c684e8803b 0x740658043058e 0x6a46fe401d802a))) (q (q (w 0xa2414380cd00c6 0x541368a6501a6 0x6a00ac4c1003a 0x174028401d8c62) (w 0x14631880bc8073 0x9202ec639061d 0xae203ac0150972 0x162a001c00301be)) (q (w 0x11b203ec52b078a 0xc6418d80f31916 0x14a438e80d10a4e 0x6402240858e3a) (w 0x24c5f54019802a 0x23e00380050576 0xc7401688ff09d1 0x5403a800504ea))))) (q (q (q (q (w 0x1d403b40158032 0x5600c8017002a 0x2d200cc26500c1 0x12f406440758c62) (w 0x6613780188127 0xacc4238093111d 0x6c0228cf10596 0x3e4012404580ea)) (q (w 0x31462f8645008a 0x1d6022807f01ca 0xc5c03a804500a1 0x11406d80bc80a3) (w 0x254012405180a2 0x1d6028804500fe 0x3940628c5f1221 0x2dc028804500fe))) (q (q (w 0x11405e863100ea 0x2e540228b5480a3 0x54011831680eb 0x1d40228025008a) (w 0x3b40d989128047 0x161c03fc03f17d2 0x24e47586210e9a 0x24a04ac62f00cd)) (q (w 0x1d404580950c5e 0x1140128023098e 0x322470340238c62 0x28240228e7501ae) (w 0x18bc700862f0e8a 0x33c2318b2080eb 0x8440ea8319054a 0x9d404280c10016)))) (q (q (q (w 0x1d4045862f113a 0x188404a80510c66 0x21606280c880eb 0xfe164803f1bb2) (w 0x14fc18481b30545 0x1d342c3803f0c92 0x23ac5048e7501ae 0x2543a289a50c5e)) (q (w 0x3804022802300ea 0x2c03f40238c5e 0x1d342c380190632 0x18bc47580230116) (w 0x5403a8095062e 0x18c4310862f1c02 0x31c06281908017 0x9bc17e8289050e))) (q (q (w 0x9467882cb108e 0x18d40058045062e 0x2e036800b11ee 0xadc07280c51569) (w 0x21c2d0800305fa 0x11401280510016 0x394031401999ea 0x8a01fc0c50047)) (q (w 0x317c1768023840a 0x168400180c504ea 0x2134042883280c7 0xb24165863300c6) (w 0x94028800b0032 0x214423406d808a 0x1b400c8cf10596 0x68a00cc045004a))))))) (q (q (q (q (q (w 0xfc01482050152 0x962d0800318be 0x8e62f802305d5 0x2704105807b19dd) (w 0x9fc04c80250046 0x1442d0800318be 0x6c06a80c50016 0x18c06a40038032)) (q (w 0x14400c801b0006 0x2e31880038016 0x66001801d19ea 0x15b4058802711a5) (w 0x296c31088b50082 0x23a467882cb108e 0x11400a800b118a 0x7400c800300a2))) (q (q (w 0xac03940038006 0x44009400b84ea 0x1d5c3af82b70642 0xbf413783e9044a) (w 0x17c18b800f002e 0x27c0018d510cc2 0x19a007c0030cc2 0x4600180170c6a)) (q (w 0xbf418e800100c1 0x61368003002a 0x242008c011062e 0x1240014013802a) (w 0x269c09b4019801e 0x9bc17e86210e8e 0xacc07740138026 0x4e0098003002e)))) (q (q (q (w 0x5c00980010475 0x38200dc0150006 0xd2405380c31912 0x16a4492820f0b26) (w 0x2ec02580f10c7e 0x5c00a85d90a4a 0xc02c800104da 0x760008003006a)) (q (w 0x4040b4801f1065 0x282444a84c9143a 0x10fc3a787150e8a 0x7431c8747134e) (w 0x3c310800100b2 0xc00b80110026 0xa2200cc0190036 0xa5404180390c7e))) (q (q (w 0x269c21f80af0032 0x4400d86210e8e 0x4e009826d0006 0x66057819314e1) (w 0xbf41378289050e 0x6e0098015009a 0x3dc0d2807d017d 0xa1c2ca81650222)) (q (w 0x9bc00d80650512 0xc00b801505fa 0x10c00880770037 0x5c03880ab153e) (w 0x154007808d0006 0x1e200ec0d90026 0x1da00fc9cf1416 0x5c009801d0002))))) (q (q (q (q (w 0x6c01840018006 0x1dc06c8011001e 0x3e00180170026 0x9b414480190d79) (w 0xb414a80390c7e 0x3c136802f0012 0x54009804d0502 0x1a000c0010006)) (q (w 0x260008003057e 0x3602e86610019 0x3400180090059 0x75a006c003002e) (w 0xd5c346841704b6 0x5c01b8052801f 0x14ec04780768023 0xc00b80090002))) (q (q (w 0xd6438f8a868027 0x1f400540198b3a 0x3a46ab81650a56 0xec13a831d053e) (w 0x165403581790c72 0x25cc21e80a30042 0x27344d382831656 0x5c0348005009a)) (q (w 0x1c15e8043002a 0x2e00480030002 0x1bac04b863900dd 0xa0c027805b0112) (w 0x15e437b87091302 0x5a40358079003e 0x11c5a5851100ae 0x20402a80ab14aa)))) (q (q (w 0x40c0b1803d0032 0x3c28b401b811a 0x6c0588057082e 0x1b7c37e870f0e4a) (w 0xaf401980430016 0x1a400280190576 0x13400080070c8e 0x5c006808d002a)) (q (w 0x4400480130006 0x90006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  intro h28 h32 h44 h50 h52 h58 h59 h61 h64 h110 h114 h122 h123 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108728 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3987,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z315,Z4067,Z315,Z315⟩,Z1269,Z2262,Z3337⟩,⟨Z528,(R u126 Z1517 126),Z2430,Z3721⟩,⟨(R u65 Z821 65),Z1783,Z2733,Z3910⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4007,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),Z2059,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z403 65),Z4087,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1372 u92 92) u123 123),(R u110 Z2306 110),Z3410⟩,⟨Z610,Z1576,Z2480,Z3782⟩,⟨Z866,Z1831,(R u126 Z2781 126),Z3930⟩⟩,⟨⟨⟨Z187,Z4027,Z187,Z187⟩,(R u7 Z1129 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨Z451,Z4119,Z451,Z451⟩,(R u28 Z1389 28),(R u126 (R u110 Z2372 110) 126),Z3519⟩,⟨(R u110 (R u70 Z668 70) 110),(R u65 Z1675 65),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3831⟩,⟨Z919,Z1880,Z2815,Z3949⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4047,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1193,Z2205,(R u126 Z3293 126)⟩,⟨⟨Z493,Z4141,Z493,Z493⟩,Z1466,Z2410,Z3654⟩,⟨(R u71 Z727 71),Z1741,Z2680,Z3881⟩,⟨Z951,(R u110 (R u70 Z1940 70) 110),Z2847,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3993,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1043,(R u71 Z2004 71),Z2903⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4072,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1318 u92 92) u122 122),Z2266,Z3353⟩,⟨Z562,Z1534,Z2434,Z3737⟩,⟨(R u65 Z832 65),Z1794,Z2745,Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4013,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u121 Z2096 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u65 Z411 65),Z4104,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 Z1377 28),Z2315,Z3427⟩,⟨Z619,(R Z1582 u96 96),(R u121 Z2529 121),Z3789⟩,⟨Z882,Z1837,(R u126 Z2788 126),Z3934⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4032,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1146 71),Z2152,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,(R u32 (R u28 Z1393 28) 32),Z2383,Z3572⟩,⟨(R u70 Z676 70),(R u65 Z1684 65),Z2626,Z3860⟩,⟨Z929,Z1889,Z2834,Z3955⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4052,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1213 u96 96),(R Z2220 u123 123),(R u126 Z3302 126)⟩,⟨⟨Z506,Z4146,Z506,Z506⟩,(R Z1477 u125 125),Z2414,Z3663⟩,⟨Z739,Z1746,Z2690,Z3896⟩,⟨Z987,(R u70 Z1947 70),Z2854,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),Z2022,Z2909⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4078,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1322,Z2270,Z3376⟩,⟨(R Z577 u92 92),(R u32 Z1541 32),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3760⟩,⟨Z840,Z1799,(R Z2751 u125 125),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4017,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R u121 Z2104 121),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z425,Z4109,Z425,Z425⟩,(R u32 (R u28 Z1381 28) 32),(R u126 (R u110 Z2361 110) 126),Z3489⟩,⟨(R Z628 u69 69),(R u32 Z1595 32),(R u50 Z2560 50),Z3805⟩,⟨(R Z897 u114 114),Z1847,Z2806,Z3941⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4037,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),Z2170,Z3257⟩,⟨⟨Z469,Z4129,Z469,Z469⟩,(R u61 Z1443 61),Z2387,Z3616⟩,⟨(R u7 Z695 7),(R u50 Z1696 50),Z2639,Z3864⟩,⟨Z937,(R Z1900 u69 69),Z2838,Z3959⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4057,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1251 121),Z2252,Z3318⟩,⟨⟨Z513,Z4157,Z513,Z513⟩,Z1481,Z2419,Z3707⟩,⟨Z772,Z1763,(R Z2694 u114 114),Z3901⟩,⟨Z1000,(R u7 Z1971 7),Z2858,Z3979⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u6 Z1074 6),Z2033,(R u121 Z2943 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4082,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1362,Z2276,Z3384⟩,⟨Z581,Z1571,(R u110 Z2462 110),Z3775⟩,⟨(R u50 Z854 50),(R (R Z1824 u44 44) u52 52),(R u50 Z2759 50),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),Z2112,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z437,Z4114,Z437,Z437⟩,(R u28 Z1385 28),(R u126 (R u110 Z2367 110) 126),Z3498⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3827⟩,⟨Z907,Z1851,Z2811,Z3945⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4042,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1172 32),(R (R Z2195 u44 44) u59 59),(R Z3261 u125 125)⟩,⟨⟨Z481,Z4135,Z481,Z481⟩,Z1457,Z2392,Z3644⟩,⟨(R u71 Z720 71),(R u50 Z1710 50),(R Z2645 u123 123),Z3870⟩,⟨Z947,(R u6 Z1912 6),Z2843,Z3963⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4062,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1258 121),Z2257,Z3322⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,Z1512,Z2424,Z3713⟩,⟨Z792,Z1775,Z2700,Z3906⟩,⟨Z1004,(R u71 Z1991 71),Z2875,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1037,(R u71 Z2000 71),Z2886⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4068,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1283 28),Z2263,Z3339⟩,⟨(R u28 Z530 28),(R u126 Z1525 126),Z2431,Z3722⟩,⟨(R u65 Z824 65),Z1784,Z2738,Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4008,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),Z2061,Z3095⟩,⟨⟨(R u65 Z405 65),Z4089,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1373 u92 92) u123 123),(R u110 Z2307 110),Z3413⟩,⟨Z612,Z1578,Z2486,Z3784⟩,⟨Z872,Z1833,Z2782,Z3931⟩⟩,⟨⟨⟨Z188,Z4028,Z188,Z188⟩,(R u71 Z1139 71),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z453,Z4120,Z453,Z453⟩,(R u28 Z1390 28),(R u126 (R u110 Z2374 110) 126),Z3524⟩,⟨(R u70 Z670 70),(R u65 Z1676 65),Z2621,Z3854⟩,⟨Z921,Z1881,Z2817,Z3950⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4048,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1196,Z2214,Z3295⟩,⟨⟨Z495,Z4142,Z495,Z495⟩,Z1468,Z2411,Z3656⟩,⟨(R u71 Z729 71),(R Z1742 u114 114),Z2681,Z3883⟩,⟨(R u28 Z953 28),(R u70 Z1941 70),Z2849,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,Z2005,Z2906⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4073,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1319 u92 92) u122 122),Z2267,Z3372⟩,⟨Z568,(R u32 Z1537 32),Z2435,Z3756⟩,⟨(R u65 Z834 65),Z1795,(R Z2747 u125 125),Z3917⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,(R u70 Z1099 70),(R u121 Z2098 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u65 Z412 65),Z4105,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u28 Z1378 28),(R Z2328 u125 125),Z3441⟩,⟨Z622,(R Z1583 u96 96),(R u121 Z2531 121),Z3791⟩,⟨(R Z894 u114 114),Z1839,(R u126 Z2793 126),Z3937⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4033,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1148 71),(R u110 Z2156 110),Z3245⟩,⟨⟨Z463,Z4126,Z463,Z463⟩,(R u32 (R u28 Z1394 28) 32),Z2384,Z3589⟩,⟨(R u110 (R u70 Z677 70) 110),(R u65 Z1685 65),Z2627,Z3861⟩,⟨Z931,Z1890,Z2835,Z3956⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4053,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1215 u96 96),(R Z2221 u123 123),(R u126 Z3304 126)⟩,⟨⟨Z507,Z4153,Z507,Z507⟩,(R Z1478 u125 125),Z2415,Z3670⟩,⟨(R u32 Z749 32),Z1748,Z2691,Z3897⟩,⟨Z993,(R u110 (R u70 Z1949 70) 110),Z2855,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1054 u69 69),Z2023,Z2910⟩,⟨⟨Z368,Z4079,Z368,Z368⟩,(R u28 Z1330 28),Z2271,Z3378⟩,⟨(R Z578 u92 92),(R u32 Z1543 32),(R (R Z2459 u46 46) u64 64),Z3761⟩,⟨Z845,Z1800,(R Z2752 u125 125),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R u121 Z2106 121),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z428,Z4110,Z428,Z428⟩,(R u32 (R u28 Z1382 28) 32),(R u126 (R u110 Z2363 110) 126),Z3491⟩,⟨(R Z630 u69 69),(R u32 (R u28 Z1604 28) 32),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3808⟩,⟨Z898,Z1848,Z2807,Z3942⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4038,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,(R Z1449 u25 25),Z2388,Z3619⟩,⟨Z709,(R u50 Z1701 50),(R Z2641 u123 123),Z3866⟩,⟨Z939,(R Z1901 u69 69),Z2839,Z3960⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4058,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1252 121),Z2253,Z3319⟩,⟨⟨Z516,Z4158,Z516,Z516⟩,(R u32 Z1482 32),Z2420,Z3708⟩,⟨Z778,Z1768,(R Z2695 u114 114),Z3902⟩,⟨(R Z1001 u92 92),(R u7 Z1973 7),Z2859,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4004,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),Z2034,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1365,(R (R Z2298 u41 41) u46 46),Z3385⟩,⟨Z586,Z1572,(R u110 Z2464 110),Z3776⟩,⟨(R u50 Z858 50),(R (R Z1825 u44 44) u52 52),(R u50 Z2760 50),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),Z2117,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,(R u32 (R u28 Z1386 28) 32),(R u110 Z2368 110),Z3500⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),Z2594,Z3828⟩,⟨Z911,Z1852,Z2812,Z3946⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4043,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1178 32),Z2200,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z484,Z4136,Z484,Z484⟩,Z1459,Z2394,Z3645⟩,⟨(R u71 Z721 71),Z1715,(R Z2646 u123 123),Z3871⟩,⟨Z948,(R u6 Z1918 6),Z2844,Z3964⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4063,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),Z2258,Z3331⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,Z1513,Z2425,Z3716⟩,⟨(R u1 Z795 1),Z1777,(R Z2723 u49 49),Z3907⟩,⟨(R Z1025 u5 5),(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,(R u71 Z2002 71),Z2890⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4069,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1312,Z2264,Z3341⟩,⟨Z555,(R u126 Z1526 126),Z2432,Z3733⟩,⟨(R u65 Z828 65),Z1786,Z2739,Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4009,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),Z2063,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z408 65),Z4102,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1374 u123 123),(R u110 Z2309 110),Z3415⟩,⟨Z616,Z1579,(R u121 Z2525 121),Z3786⟩,⟨Z873,Z1834,Z2783,Z3932⟩⟩,⟨⟨⟨Z189,Z4029,Z189,Z189⟩,(R u71 Z1142 71),(R u110 Z2148 110),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z457,Z4122,Z457,Z457⟩,(R u28 Z1391 28),(R u110 Z2377 110),Z3528⟩,⟨(R u70 Z673 70),(R u65 Z1679 65),Z2623,Z3858⟩,⟨Z926,Z1884,Z2824,Z3951⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4049,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1202,(R Z2217 u123 123),Z3296⟩,⟨⟨Z503,Z4143,Z503,Z503⟩,Z1471,Z2412,Z3658⟩,⟨(R u71 Z730 71),(R Z1744 u114 114),Z2682,Z3884⟩,⟨Z980,(R u70 Z1944 70),Z2850,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,Z2011,Z2907⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4074,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1320 u122 122),Z2268,Z3373⟩,⟨(R Z574 u92 92),(R u32 Z1538 32),Z2444,Z3758⟩,⟨(R u65 Z835 65),Z1797,(R Z2748 u125 125),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),(R u121 Z2100 121),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z417,Z4107,Z417,Z417⟩,(R u28 Z1379 28),(R u110 Z2356 110),Z3460⟩,⟨Z625,(R Z1584 u96 96),(R u121 Z2532 121),Z3801⟩,⟨(R Z895 u114 114),Z1841,(R u126 Z2794 126),Z3938⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4034,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1150 71),(R u110 Z2161 110),Z3246⟩,⟨⟨Z466,Z4127,Z466,Z466⟩,(R u28 Z1395 28),Z2385,Z3591⟩,⟨(R u110 (R u70 Z679 70) 110),Z1687,Z2630,Z3862⟩,⟨Z933,Z1892,Z2836,Z3957⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4054,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1246 121),(R Z2222 u123 123),(R Z3315 u96 96)⟩,⟨⟨Z510,Z4154,Z510,Z510⟩,(R Z1479 u125 125),Z2416,Z3689⟩,⟨(R u32 Z755 32),Z1754,Z2692,Z3898⟩,⟨(R Z998 u92 92),(R u110 (R u70 Z1951 70) 110),Z2856,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3999,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,Z2025,Z2911⟩,⟨⟨(R u1 Z370 1),Z4080,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1348 u25 25) u59 59),Z2272,Z3380⟩,⟨(R Z579 u92 92),(R u32 Z1544 32),(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R u50 Z849 50),(R (R Z1820 u44 44) u52 52),Z2753,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,(R u121 Z2107 121),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z431,Z4112,Z431,Z431⟩,(R u28 Z1383 28),(R u126 (R u110 Z2365 110) 126),Z3495⟩,⟨(R Z631 u69 69),(R (R u32 Z1611 32) u64 64),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3823⟩,⟨Z902,Z1849,Z2808,Z3943⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4039,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,Z1455,Z2389,Z3620⟩,⟨(R u71 Z714 71),(R u50 Z1705 50),(R Z2642 u123 123),Z3867⟩,⟨Z942,Z1905,Z2840,Z3961⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4059,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1255 121),Z2255,Z3320⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,(R u32 Z1484 32),Z2421,Z3710⟩,⟨(R Z789 u96 96),Z1769,(R Z2696 u114 114),Z3903⟩,⟨(R Z1002 u92 92),(R u7 Z1978 7),Z2862,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4005,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1079,Z2048,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1370 u92 92) u123 123),(R u110 Z2303 110),Z3386⟩,⟨(R Z601 u5 5),Z1573,(R u110 Z2473 110),Z3778⟩,⟨(R u50 Z860 50),Z1828,(R u50 Z2765 50),Z3928⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u7 Z1126 7),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨Z442,Z4117,Z442,Z442⟩,(R u32 (R u28 Z1387 28) 32),(R u126 (R u110 Z2369 110) 126),Z3501⟩,⟨(R u70 Z664 70),(R u65 Z1670 65),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3829⟩,⟨Z913,(R Z1874 u5 5),Z2813,Z3947⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4044,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1181 32),Z2201,(R u126 Z3291 126)⟩,⟨⟨Z487,Z4137,Z487,Z487⟩,Z1462,Z2401,Z3652⟩,⟨(R u71 Z723 71),Z1720,Z2678,Z3875⟩,⟨Z949,(R u70 Z1935 70),Z2845,Z3967⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),Z2259,Z3333⟩,⟨⟨Z526,Z4166,Z526,Z526⟩,(R u126 Z1514 126),Z2427,Z3718⟩,⟨(R u1 Z804 1),Z1778,Z2730,Z3908⟩,⟨Z1032,(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u71 Z2003 71),Z2896⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4071,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1317 u92 92) u122 122),Z2265,Z3351⟩,⟨Z557,(R Z1528 u96 96),Z2433,Z3735⟩,⟨(R u65 Z830 65),Z1789,Z2742,Z3915⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4010,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),(R u121 Z2093 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u65 Z409 65),Z4103,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 (R u28 Z1376 28) 32),(R u110 Z2311 110),Z3424⟩,⟨Z618,(R Z1581 u96 96),(R u121 Z2528 121),Z3787⟩,⟨Z876,Z1835,(R u126 Z2787 126),Z3933⟩⟩,⟨⟨⟨Z190,Z4031,Z190,Z190⟩,(R u71 Z1144 71),(R u110 Z2150 110),Z3211⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,(R u32 (R u28 Z1392 28) 32),Z2382,Z3530⟩,⟨(R u110 (R u70 Z674 70) 110),(R u65 Z1682 65),Z2624,Z3859⟩,⟨Z928,Z1886,Z2833,Z3952⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4051,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1210 u96 96),(R Z2219 u123 123),(R u126 Z3301 126)⟩,⟨⟨Z504,Z4144,Z504,Z504⟩,(R Z1476 u125 125),Z2413,Z3661⟩,⟨(R u71 Z732 71),(R Z1745 u114 114),Z2683,Z3885⟩,⟨Z981,(R u110 (R u70 Z1946 70) 110),Z2853,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1051 u69 69),Z2019,Z2908⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4076,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1321 u92 92) u122 122),Z2269,Z3375⟩,⟨Z575,(R u32 Z1540 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3759⟩,⟨(R u65 Z837 65),Z1798,(R Z2750 u125 125),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R u121 Z2102 121),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z421,Z4108,Z421,Z421⟩,(R u32 (R u28 Z1380 28) 32),(R u126 (R u110 Z2358 110) 126),Z3479⟩,⟨(R Z627 u69 69),(R Z1585 u96 96),(R Z2537 u114 114),Z3803⟩,⟨(R Z896 u114 114),Z1846,(R Z2802 u114 114),Z3940⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4036,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R Z2167 u122 122),Z3247⟩,⟨⟨Z468,Z4128,Z468,Z468⟩,Z1428,Z2386,Z3613⟩,⟨Z686,Z1693,Z2632,Z3863⟩,⟨Z935,Z1895,Z2837,Z3958⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4055,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1249 121),Z2251,Z3317⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R Z1480 u125 125),Z2418,Z3696⟩,⟨(R u32 Z758 32),Z1760,Z2693,Z3900⟩,⟨(R Z999 u92 92),Z1958,Z2857,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),Z2028,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z379 1),Z4081,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1359,Z2275,Z3382⟩,⟨Z580,Z1553,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3763⟩,⟨(R u50 Z852 50),(R (R Z1823 u44 44) u52 52),(R u50 Z2754 50),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4021,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R u121 Z2109 121),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z434,Z4113,Z434,Z434⟩,(R u28 Z1384 28),(R u110 Z2366 110),Z3496⟩,⟨Z633,Z1640,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3826⟩,⟨Z905,Z1850,Z2809,Z3944⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4040,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z474,Z4134,Z474,Z474⟩,Z1456,Z2390,Z3641⟩,⟨(R u71 Z717 71),(R u50 Z1707 50),(R Z2644 u123 123),Z3868⟩,⟨Z945,(R u6 Z1909 6),Z2841,Z3962⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4060,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1257 121),Z2256,Z3321⟩,⟨⟨Z521,Z4161,Z521,Z521⟩,(R u32 Z1492 32),Z2422,Z3712⟩,⟨(R Z790 u96 96),Z1774,(R Z2699 u114 114),Z3904⟩,⟨(R Z1003 u92 92),(R u71 Z1988 71),Z2869,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4006,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),Z2054,Z3052⟩,⟨⟨(R u65 Z402 65),Z4086,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1371 u92 92) u123 123),(R u110 Z2304 110),Z3388⟩,⟨Z609,Z1575,(R u110 Z2477 110),Z3780⟩,⟨(R u50 Z863 50),Z1830,(R u50 Z2766 50),Z3929⟩⟩,⟨⟨⟨Z162,Z4026,Z162,Z162⟩,(R u7 Z1127 7),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u126 Z3199 126)⟩,⟨⟨Z450,Z4118,Z450,Z450⟩,(R u32 (R u28 Z1388 28) 32),(R u126 (R u110 Z2371 110) 126),Z3505⟩,⟨(R u70 Z667 70),(R u65 Z1673 65),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3830⟩,⟨Z916,(R Z1875 u5 5),Z2814,Z3948⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4045,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,Z2203,(R u126 Z3292 126)⟩,⟨⟨Z490,Z4139,Z490,Z490⟩,Z1465,Z2409,Z3653⟩,⟨(R u71 Z726 71),Z1721,Z2679,Z3880⟩,⟨Z950,(R u70 Z1938 70),Z2846,Z3968⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4066,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1263,Z2261,Z3335⟩,⟨Z527,(R u126 Z1516 126),Z2429,Z3719⟩,⟨(R (R Z814 u25 25) u49 49),Z1780,Z2732,Z3909⟩,⟨Z1034,(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
