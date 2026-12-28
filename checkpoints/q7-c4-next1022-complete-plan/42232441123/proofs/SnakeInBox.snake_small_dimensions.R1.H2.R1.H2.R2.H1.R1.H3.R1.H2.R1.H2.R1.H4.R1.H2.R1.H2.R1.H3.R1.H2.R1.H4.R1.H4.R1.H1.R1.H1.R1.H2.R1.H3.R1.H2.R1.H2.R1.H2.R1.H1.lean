import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2457215 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195163) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 128655343566906) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6644342851) (lf 53332690001951)) (node (node (lf 927837191354318982) (lf 3342673) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 972891882211819656) (lf 811077)) (node (node (lf 14564139157) (lf 3539327) (lf 14564139157) (lf 14564139157)) (lf 855785096552530070) (lf 14027432137) (lf 69826438324271)) (node (node (lf 12819095707) (lf 12482723857) (lf 12819095707) (lf 12819095707)) (lf 12685107381) (lf 53332287332425) (lf 17181958366))) (node (node (node (lf 303109) (lf 3408169) (lf 303109) (lf 303109)) (node (lf 32438613270563) (lf 126458065109076) (lf 32438613270563) (lf 32438613270563)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 3422740499) (lf 3490139) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 129207314768067) (lf 15503769766)) (node (node (lf 10404368998033204142098) (lf 14362386518) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639145) (lf 14698586323) (lf 203416228479026)) (node (node (lf 3422855203) (lf 16643981329) (lf 3422855203) (lf 3422855203)) (lf 9298010295745849426076) (lf 136903762026697) (lf 141304224751841))) (node (node (node (lf 13490266249) (lf 3522871) (lf 13490266249) (lf 13490266249)) (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834057990211) (lf 1585320401457250336)) (node (node (lf 12147925139) (lf 3211631) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 14832771277) (lf 59930565173291)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 1531270608053633044) (lf 8120901689)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 122610379350171) (lf 3326211))) (node (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 12282159251) (lf 3473785) (lf 12282159251) (lf 12282159251)) (lf 9002857885867424759972) (lf 14027448523) (lf 7315742797)) (node (node (lf 1302559) (lf 15033171975) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 12617996333166656798742) (lf 141304224719069)) (node (node (lf 30239321546787) (lf 109963377180726) (lf 30239321546787) (lf 30239321546787)) (lf 17248542897) (lf 123709890928845) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 97322144410151951708749891) (lf 69825364451407)) (node (node (lf 401425) (lf 3424597) (lf 401425) (lf 401425)) (lf 11879702697) (lf 58829979639883) (lf 892997)) (node (node (lf 972865490509791368) (lf 11275378728) (lf 972865490509791368) (lf 972865490509791368)) (lf 1515577) (lf 1728595) (lf 17248919761)) (node (node (lf 14966841503) (lf 14227767313) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 119311441764553) (lf 17114579134))) (node (node (node (lf 1351813) (lf 3309867) (lf 1351813) (lf 1351813)) (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 5436448843) (lf 843817)) (node (node (lf 102814874558611) (lf 15033475168) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 14430134467) (lf 1859795)) (node (node (lf 3422904355) (lf 17046683665) (lf 3422904355) (lf 3422904355)) (lf 69823216705567) (lf 15101272265) (lf 17249050849))) (node (node (node (lf 630801) (lf 3391803) (lf 630801) (lf 630801)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 123710025212113)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 15906611405) (lf 13355938164705535475786)) (node (node (lf 4093911069) (lf 12214255623) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 121510330671253) (lf 140754200461528)) (node (node (lf 29140078370853) (lf 102266661453876) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 999920078253801626) (lf 3482023))) (node (node (node (lf 647199) (lf 3342663) (lf 647199) (lf 647199)) (lf 4228243499) (lf 5973286983) (lf 811075)) (node (node (lf 14429905047) (lf 3375485) (lf 14429905047) (lf 14429905047)) (lf 9002857885867424645268) (lf 14966972619) (lf 8389501005)) (node (node (lf 6375612447) (lf 15704342535) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 999917878962176198) (lf 139104664527037)) (node (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (lf 12685025441) (lf 139103322218653) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3293473) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 126457259802696) (lf 92919941079177) (lf 92919941079177)) (lf 15235326147) (lf 123710025195727)) (node (node (lf 1450129) (lf 3359063) (lf 1450129) (lf 1450129)) (lf 11879686313) (lf 120410416455883) (lf 1603340847549022244)) (node (node (lf 972878685320413320) (lf 12214902838) (lf 972878685320413320) (lf 972878685320413320)) (lf 66524279119913) (lf 5704933395) (lf 17181802672)) (node (node (lf 1319071) (lf 14630469649) (lf 1319071) (lf 1319071)) (lf 139100906021021) (lf 136904298930391) (lf 17249067261))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 128657222615126) (lf 129204361732267) (lf 129204361732267)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 14161207443) (lf 3391845) (lf 14161207443) (lf 14161207443)) (lf 12148170915) (lf 7315529805) (lf 991305)) (node (node (lf 120407194820755) (lf 16643981317) (lf 120407194820755) (lf 120407194820755)) (lf 16711622837) (lf 8043744303020015894674) (lf 16980582645)) (node (node (lf 11476967587) (lf 102265856147496) (lf 11476967587) (lf 11476967587)) (lf 11732696719070564040734) (lf 1794139) (lf 2105569))) (node (node (node (lf 9887797121271134814212) (lf 3277117) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 3473779) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 5436465223) (lf 130307900137643)) (node (node (lf 12684861595) (lf 13422362631) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 9002984002601856041108) (lf 140754200232120)) (node (node (lf 88253503491431971867082756) (lf 119858847760436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833759) (lf 123709890977997) (lf 3178761))) (node (node (node (lf 1433745) (lf 3195211) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 99135164195684672269221896) (lf 7181459523)) (node (node (lf 7896026205551422750854) (lf 3473789) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947558) (lf 53331750412361) (lf 15906726061)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 999917328870719638) (lf 1153060609204125884)) (node (node (lf 127004935774371) (lf 138550679928886) (lf 127004935774371) (lf 127004935774371)) (lf 1153025970829459632) (lf 9298167940976811278492) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3457315) (lf 1597603) (lf 1597603)) (node (lf 828755251310133384) (lf 139651399532616) (lf 828755251310133384) (lf 828755251310133384)) (lf 8338874188302428700867) (lf 140202833862871)) (node (node (lf 1812111379) (lf 3539287) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 129207314784459) (lf 15503999174)) (node (node (lf 50031738724379) (lf 13422862408) (lf 50031738724379) (lf 50031738724379)) (lf 12416639157) (lf 6107586627) (lf 140753327751344)) (node (node (lf 15100813469) (lf 15435874321) (lf 15100813469) (lf 15100813469)) (lf 16980091053) (lf 16711885015) (lf 17249067233))) (node (node (node (lf 1368199) (lf 3359031) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 123159932829786) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 46732801122323) (lf 3391851) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 13758980293) (lf 1925227)) (node (node (lf 981871590655615122) (lf 17046683653) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515689) (lf 48933972254741) (lf 16980549813)) (node (node (lf 15235080355) (lf 119858042454056) (lf 15235080355) (lf 15235080355)) (lf 17114325179) (lf 1558295504352788506) (lf 3219847))) (node (node (node (lf 1417373) (lf 3309887) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 138554169589866) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 47832447049751) (lf 3375481) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 6375989323) (lf 1062978719843958954)) (node (node (lf 14832378013) (lf 14362001415) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 12617996333166656897094) (lf 208915598770236)) (node (node (lf 774711505958748292) (lf 136351522422836) (lf 774711505958748292) (lf 774711505958748292)) (lf 17248542909) (lf 139103053766869) (lf 3244301))) (node (node (node (lf 1695879) (lf 3490125) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 972891882211819716) (lf 15504007331)) (node (node (lf 12416458903) (lf 3383707) (lf 12416458903) (lf 12416458903)) (lf 101717107859607) (lf 14027448525) (lf 16980484269)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 66526426882133) (lf 210015244632158)) (node (node (lf 100617059360931) (lf 117660227125306) (lf 100617059360931) (lf 100617059360931)) (lf 1153024871049330848) (lf 53332690034775) (lf 3227927))))) (node (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 136351925076026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 1187857) (lf 3342675) (lf 1187857) (lf 1187857)) (lf 1369121227842879504) (lf 972891882211803272) (lf 811045)) (node (node (lf 12416458889) (lf 57349) (lf 12416458889) (lf 12416458889)) (lf 828762948696850582) (lf 15101206733) (lf 69826438291535)) (node (node (lf 14966579355) (lf 12483436602) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 66526963769429) (lf 17181958334))) (node (node (node (lf 565253) (lf 3457321) (lf 565253) (lf 565253)) (node (lf 58827831877675) (lf 128657088397396) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 140202699612375)) (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (lf 3691405347) (lf 981897982156300482) (lf 127008761233574)) (node (node (lf 87421711769747) (lf 14630469637) (lf 87421711769747) (lf 87421711769747)) (lf 1515703) (lf 14295916739) (lf 2007267)) (node (node (lf 6644080675) (lf 16644186232) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 14564368585) (lf 17249050873))) (node (node (node (lf 7379454313395251101828) (lf 3178809) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438178) (lf 139652607492186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 12986944728738332016672)) (node (node (lf 14295408787) (lf 3285391) (lf 14295408787) (lf 14295408787)) (lf 33538930286643) (lf 15906513101) (lf 59930564976683)) (node (node (lf 1946378261) (lf 11275395112) (lf 1946378261) (lf 1946378261)) (lf 34638710399027) (lf 1531272257522401300) (lf 206716306915384)) (node (node (lf 29139809902627) (lf 138549740404776) (lf 29139809902627) (lf 29139809902627)) (lf 17114325151) (lf 121510733439131) (lf 3350935))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 1646665) (lf 1859683)) (node (node (lf 14429642899) (lf 3506553) (lf 14429642899) (lf 14429642899)) (lf 9002857885867424759956) (lf 14027448519) (lf 7315742765)) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 12617996332616565440534) (lf 141304224719037)) (node (node (lf 30239724216359) (lf 116560447045686) (lf 30239724216359) (lf 30239724216359)) (lf 17248542881) (lf 139103322218709) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 117661166649416) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 663569) (lf 3473749) (lf 663569) (lf 663569)) (lf 11879702697) (lf 58829979607107) (lf 892965)) (node (node (lf 972878685320429716) (lf 12080021509) (lf 972878685320429716) (lf 972878685320429716)) (lf 31339772813353) (lf 5839167571) (lf 17248919729)) (node (node (lf 1318945) (lf 14228267092) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 136903762043093) (lf 141304359002361))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 10994736874783114616866) (lf 119861129461846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 140202699579599)) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (lf 92484965266054652776169490) (lf 5167996997) (lf 8121016393)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 16711622839) (lf 14430134419) (lf 1859763)) (node (node (lf 6644129827) (lf 17046839422) (lf 6644129827) (lf 6644129827)) (lf 69823216672815) (lf 16711950553) (lf 17249018081))) (node (node (node (lf 368669) (lf 3440955) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 138553498501216) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 12147990677) (lf 3359091) (lf 12147990677) (lf 12147990677)) (lf 33538930286629) (lf 8707854109071898132676) (lf 13355938164705535475754)) (node (node (lf 4093878293) (lf 12214919222) (lf 4093878293) (lf 4093878293)) (lf 34638576115755) (lf 9003002018649834406084) (lf 140754200461496)) (node (node (lf 3020234789) (lf 109963242962996) (lf 3020234789) (lf 3020234789)) (lf 140200551866543) (lf 990912328639266970) (lf 3514795))) (node (node (node (lf 647215) (lf 3408201) (lf 647215) (lf 647215)) (lf 7449468971) (lf 5436416069) (lf 811043)) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 14966972615) (lf 8389500973)) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 999917878962176150) (lf 139104127525053)) (node (node (lf 88859811084653856798556166) (lf 126456051843126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248526513) (lf 139103053717709) (lf 3326223)))) (node (node (node (node (lf 1597575) (lf 3359011) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 128656283091016) (lf 101716705222793) (lf 101716705222793)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 1712273) (lf 3408215) (lf 1712273) (lf 1712273)) (lf 1450157) (lf 129206509478091) (lf 1892455)) (node (node (lf 1269787) (lf 12482723845) (lf 1269787) (lf 1269787)) (lf 1405189058262908980) (lf 6107619411) (lf 15839396016)) (node (node (lf 15100813471) (lf 14630920282) (lf 15100813471) (lf 15100813471)) (lf 12685058221) (lf 15101272279) (lf 17249067257))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 136353804124246) (lf 102815948431523) (lf 102815948431523)) (lf 918844288368394372) (lf 9371954918371161194654)) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 7315497029) (lf 991273)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 12416622761) (lf 1744981) (lf 16712114389)) (node (node (lf 15235063971) (lf 109962437656616) (lf 15235063971) (lf 15235063971)) (lf 12819325111) (lf 1558297154224275530) (lf 3162371))) (node (node (node (lf 1286289) (lf 3309885) (lf 1286289) (lf 1286289)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 123709890961617)) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 6376005711) (lf 129758144512202)) (node (node (lf 14832345243) (lf 13422878792) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 9003002017000365523092) (lf 1153058410180837560)) (node (node (lf 99517145063587) (lf 123157382692916) (lf 99517145063587) (lf 99517145063587)) (lf 9371806279240076607646) (lf 139103322218715) (lf 3227913))) (node (node (node (lf 1695889) (lf 3260747) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 119311039013063) (lf 7181459491)) (node (node (lf 10805764245) (lf 3506557) (lf 10805764245) (lf 10805764245)) (lf 11437260579666835947542) (lf 53331750395977) (lf 139104127639757)) (node (node (lf 6375596055) (lf 17046683655) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 1777753) (lf 1153060608667254972)) (node (node (lf 100617059377319) (lf 139650191573046) (lf 100617059377319) (lf 100617059377319)) (lf 1153025970829459616) (lf 9298154428528259072156) (lf 3277077)))) (node (node (node (node (lf 873787397950718084) (lf 3522851) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802173576) (lf 117661971955796) (lf 828759099802173576) (lf 828759099802173576)) (lf 1613893) (lf 123710025162911)) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 120410416439491) (lf 15503999142)) (node (node (lf 50031738740763) (lf 14227767301) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 6107586579) (lf 811091)) (node (node (lf 1843361) (lf 15436226662) (lf 1843361) (lf 1843361)) (lf 16980091037) (lf 123709622493385) (lf 2105599))) (node (node (node (lf 1630343) (lf 3408183) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 126458467762266) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 1843297)) (node (node (lf 46732801187861) (lf 3441003) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 14832738507) (lf 61030211084363)) (node (node (lf 981886983952629915) (lf 17046741118) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622825) (lf 1531272257522516036) (lf 16443416757)) (node (node (lf 12013887651) (lf 123156577386536) (lf 12013887651) (lf 12013887651)) (lf 12819292335) (lf 12765570287405265141786) (lf 3227907))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 139653681234026) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 10256632915856606773254) (lf 3408249) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103915996995733) (lf 7449731147) (lf 129207784521898)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 103366625961301253300994070) (lf 25502392380)) (node (node (lf 810742502000967812) (lf 138550545711156) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819308721) (lf 121510733455517) (lf 3260685))) (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 7969930299079227113608) (lf 15772442819)) (node (node (lf 14563942551) (lf 3408255) (lf 14563942551) (lf 14563942551)) (lf 105015642841255) (lf 14027448521) (lf 1135037413930401964)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 53332287348809) (lf 210015244632126)) (node (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 69825498701915) (lf 3277079))))) (node (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 8486322024707362447494) (lf 138550948364346) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5570650179) (lf 69825498701855)) (node (node (lf 139273) (lf 3375445) (lf 139273) (lf 139273)) (lf 11879702701) (lf 1663051) (lf 7315677253)) (node (node (lf 14563942537) (lf 1187973) (lf 14563942537) (lf 14563942537)) (lf 855785096552431766) (lf 15101206729) (lf 69826438291503)) (node (node (lf 12819095703) (lf 13422362641) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 66526426865737) (lf 140754602934462))) (node (node (node (lf 1122437) (lf 3195179) (lf 1122437) (lf 1122437)) (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (lf 5704851525) (lf 122610245099679)) (node (node (lf 3422773267) (lf 3375457) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 1053955576194228418) (lf 991335)) (node (node (lf 102815008792731) (lf 14630821978) (lf 102815008792731) (lf 102815008792731)) (lf 16711622839) (lf 14295916691) (lf 2007251)) (node (node (lf 2886000675) (lf 16912449553) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 16711885013) (lf 17249050849))) (node (node (node (lf 237585) (lf 3211577) (lf 237585) (lf 237585)) (node (lf 1053944578930204834) (lf 126458870415456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687948871) (lf 1585320401054597152)) (node (node (lf 99516339626131) (lf 3309935) (lf 99516339626131) (lf 99516339626131)) (lf 31339638579221) (lf 14832738501) (lf 61030076801099)) (node (node (lf 4093878299) (lf 12080021511) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 134705007239381) (lf 141303956283577)) (node (node (lf 2751766563) (lf 139649252048936) (lf 2751766563) (lf 2751766563)) (lf 105015911309487) (lf 999920078253867210) (lf 3416479))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (lf 1433647) (lf 44535120453701) (lf 843875)) (node (node (lf 12282224791) (lf 3187075) (lf 12282224791) (lf 12282224791)) (lf 9002839869819446395028) (lf 14966989007) (lf 68726792478797)) (node (node (lf 2214846487) (lf 15435874311) (lf 2214846487) (lf 2214846487)) (lf 855787295844221098) (lf 118211661586583) (lf 141304224653533)) (node (node (lf 56628540153895) (lf 117659958689846) (lf 56628540153895) (lf 56628540153895)) (lf 12685090993) (lf 123709890928797) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 119860189937736) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 1187977) (lf 3490133) (lf 1187977) (lf 1187977)) (lf 1450159) (lf 12175256455500821782594) (lf 565285)) (node (node (lf 972878684649324680) (lf 12080685108) (lf 972878684649324680) (lf 972878684649324680)) (lf 66524279136309) (lf 6107603027) (lf 15906513073)) (node (node (lf 1297054836638056464) (lf 14362001425) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 139100906021045) (lf 14564384981) (lf 17249067261))) (node (node (node (lf 73735) (lf 3195187) (lf 73735) (lf 73735)) (node (lf 10994736881380318609451) (lf 123159664394326) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111478853827) (lf 140202699579551)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 7315497035) (lf 8121016361)) (node (node (lf 120409073885339) (lf 15436128358) (lf 120409073885339) (lf 120409073885339)) (lf 12416622761) (lf 14698569923) (lf 1728691)) (node (node (lf 87650737709102135901454371) (lf 98967321215016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216672799) (lf 16711885001) (lf 2105593))) (node (node (node (lf 630813) (lf 3473723) (lf 630813) (lf 630813)) (node (lf 7315365933) (lf 139653010145376) (lf 7315365933) (lf 7315365933)) (lf 127007083520195) (lf 123710025212065)) (node (node (lf 14295474325) (lf 3391859) (lf 14295474325) (lf 14295474325)) (lf 33538930286613) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 10805813403) (lf 12482723847) (lf 10805813403) (lf 10805813403)) (lf 34638576115739) (lf 8117540287063797563540) (lf 1153058410180837560)) (node (node (lf 3557105701) (lf 116560312827956) (lf 3557105701) (lf 3557105701)) (lf 140200551866527) (lf 999919527894007962) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3424585) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 5973286981) (lf 7181492323)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (lf 34638441930775) (lf 999913480378728646) (lf 16980484331)) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 972895731106496662) (lf 1153060609204256988)) (node (node (lf 96218610196643) (lf 128655075131446) (lf 96218610196643) (lf 96218610196643)) (lf 17248526497) (lf 139103053717661) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3391779) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161600707) (lf 123710025195679)) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (lf 1450153) (lf 120410282221763) (lf 7449927751)) (node (node (lf 32437673631771) (lf 12483338298) (lf 32437673631771) (lf 32437673631771)) (lf 1405189058262908968) (lf 5839151171) (lf 140753327751344)) (node (node (lf 15100813471) (lf 15033171985) (lf 15100813471) (lf 15100813471)) (lf 12685058205) (lf 136903762043081) (lf 141304358969569))) (node (node (node (lf 1122439) (lf 3506485) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 138552827412566) (lf 129204227498147) (lf 129204227498147)) (lf 954875284410613892) (lf 9371954918371161129118)) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 12249124497688531386436) (lf 598057)) (node (node (lf 120409073868947) (lf 16912449541) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 48933972369429) (lf 16712114357)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 1558297154224275482) (lf 3187075))) (node (node (node (lf 1417361) (lf 3162431) (lf 1417361) (lf 1417361)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 141302345474265)) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 7449747535) (lf 129758144512170)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 9003002018649834291348) (lf 2072701)) (node (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (lf 12819341489) (lf 123709890977949) (lf 3178765))) (node (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 114912455614601) (lf 15772475619)) (node (node (lf 12416376981) (lf 3539325) (lf 12416376981) (lf 12416376981)) (lf 11437233557518980268054) (lf 12396576851988690042896) (lf 139104127639725)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 53332287348821) (lf 2089087)) (node (node (lf 127005338443943) (lf 109963645616186) (lf 127005338443943) (lf 127005338443943)) (lf 1153025970829394080) (lf 9298167940976408625308) (lf 3162391)))) (node (node (node (node (lf 73733) (lf 3195173) (lf 73733) (lf 73733)) (node (lf 828759099802157192) (lf 119860995244116) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734412128323) (lf 140202833862863)) (node (node (lf 5570207763) (lf 3391835) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 129206509461699) (lf 127008761233574)) (node (node (lf 50031738707987) (lf 14228168788) (lf 50031738707987) (lf 50031738707987)) (lf 12416639157) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 136904298930389) (lf 17249067233))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 1585320401457315920)) (node (node (lf 10182836931262867980292) (lf 3457387) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824083) (lf 15906480331) (lf 61030211084331)) (node (node (lf 981886983818403986) (lf 1187847) (lf 981886983818403986) (lf 981886983818403986)) (lf 2039993) (lf 1531272257522515988) (lf 1135043461982617780)) (node (node (lf 15235113123) (lf 126455112319016) (lf 15235113123) (lf 15235113123)) (lf 12819292319) (lf 122610379350227) (lf 3260675))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 9445746397716005126304)) (node (node (lf 10256777031044682629126) (lf 3424633) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103915996881045) (lf 7449731143) (lf 1941613)) (node (node (lf 14832345237) (lf 14630469639) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 12617996333166656897046) (lf 208915598770236)) (node (node (lf 810742502202318980) (lf 139650057355316) (lf 810742502202318980) (lf 810742502202318980)) (lf 17248542905) (lf 139103053766861) (lf 3293453))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 936859236700815496) (lf 15772442787)) (node (node (lf 14563860617) (lf 3441023) (lf 14563860617) (lf 14563860617)) (lf 105015642742935) (lf 15101206735) (lf 69826438324327)) (node (node (lf 14966595743) (lf 12214255633) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 66526963769431) (lf 210015244501054)) (node (node (lf 127005875298467) (lf 123157785346106) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 53332690001999) (lf 3293463))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 139650460008506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 270353) (lf 3391829) (lf 270353) (lf 270353)) (lf 11879702701) (lf 58829979623499) (lf 6644342821)) (node (node (lf 828750302433935496) (lf 11274616837) (lf 828750302433935496) (lf 828750302433935496)) (lf 855784546461073558) (lf 8265082710607389065360) (lf 13503516619794991923246)) (node (node (lf 14966579351) (lf 13422960712) (lf 14966579351) (lf 14966579351)) (lf 16980091067) (lf 66526963769417) (lf 140754602934462))) (node (node (node (lf 1220741) (lf 3260715) (lf 1220741) (lf 1220741)) (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 5704884293) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 1679437) (lf 843849)) (node (node (lf 120407194837147) (lf 15033171973) (lf 120407194837147) (lf 120407194837147)) (lf 12416639145) (lf 14698602707) (lf 2007219)) (node (node (lf 6644097059) (lf 16912621692) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 136904298930377) (lf 2105597))) (node (node (node (lf 368657) (lf 3359035) (lf 368657) (lf 368657)) (node (lf 1053944579064422562) (lf 128657893703776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834789) (lf 15906480325) (lf 61030076801067)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 134705007206597) (lf 136905641107641)) (node (node (lf 3557072931) (lf 100067638165556) (lf 3557072931) (lf 3557072931)) (lf 105015911309471) (lf 999920078253867162) (lf 3449251))) (node (node (node (lf 253959) (lf 3227975) (lf 253959) (lf 253959)) (lf 7449485359) (lf 4899528773) (lf 876643)) (node (node (lf 14429708439) (lf 3219847) (lf 14429708439) (lf 14429708439)) (lf 9002857884217955877012) (lf 13893198023) (lf 68726792478765)) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 122609976533143) (lf 139104664527069)) (node (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 17248526521) (lf 139103322218701) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 123158724870216) (lf 101716168335525) (lf 101716168335525)) (lf 14161584323) (lf 123710025195735)) (node (node (lf 1319057) (lf 3539285) (lf 1319057) (lf 1319057)) (lf 11879686313) (lf 12175328513094859710530) (lf 7315431461)) (node (node (lf 972878685320429704) (lf 12214255621) (lf 972878685320429704) (lf 972878685320429704)) (lf 66524279136297) (lf 5704933443) (lf 17181802704)) (node (node (lf 123705863954589) (lf 14362484822) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021037) (lf 123709622509769) (lf 141304359002337))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 9371954918371161194702)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 5436448837) (lf 6912811049)) (node (node (lf 102815008776339) (lf 15704342533) (lf 102815008776339) (lf 102815008776339)) (lf 1515701) (lf 14698569875) (lf 134155586912434)) (node (node (lf 11208532131) (lf 100066832859176) (lf 11208532131) (lf 11208532131)) (lf 11732412989545260630046) (lf 9150593986187843240136) (lf 17249018081))) (node (node (node (lf 630829) (lf 3522875) (lf 630829) (lf 630829)) (node (lf 11879686315) (lf 128658296356966) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 123710025179345)) (node (node (lf 14295670933) (lf 3424627) (lf 14295670933) (lf 14295670933)) (lf 31339638464533) (lf 5436465227) (lf 13355938164155175485482)) (node (node (lf 10537361557) (lf 12483354682) (lf 10537361557) (lf 10537361557)) (lf 34638576050203) (lf 9003002018649834406036) (lf 136905573990584)) (node (node (lf 3557138469) (lf 117659824472116) (lf 3557138469) (lf 3557138469)) (lf 140200551833775) (lf 123709890978005) (lf 3383707))) (node (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 5973352521) (lf 6913024035)) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 1712209) (lf 15906726093)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 999917878962077846) (lf 1153060609204256956)) (node (node (lf 100616656707747) (lf 136351656640566) (lf 100616656707747) (lf 100616656707747)) (lf 855787295642878112) (lf 8265136760400524181660) (lf 3195157)))) (node (node (node (node (lf 1597587) (lf 3424547) (lf 1597587) (lf 1597587)) (node (lf 828759099802173604) (lf 138551887888456) (lf 828759099802173604) (lf 828759099802173604)) (lf 15235342531) (lf 123710025162959)) (node (node (lf 1543675923) (lf 3490135) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 129206375243971) (lf 7449927719)) (node (node (lf 32437539397651) (lf 13422362629) (lf 32437539397651) (lf 32437539397651)) (lf 1405189058262892584) (lf 5839151123) (lf 17181573296)) (node (node (lf 1319069) (lf 15033573472) (lf 1319069) (lf 1319069)) (lf 16980091061) (lf 14564384969) (lf 17249067257))) (node (node (node (lf 1237127) (lf 3522869) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 139652339056726) (lf 129205167038635) (lf 129205167038635)) (lf 954875284611965060) (lf 9371954918370892693662)) (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 14027432139) (lf 8120770601)) (node (node (lf 837756402579759250) (lf 16912523388) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 46734814781461) (lf 16980549845)) (node (node (lf 12013854883) (lf 117659019165736) (lf 12013854883) (lf 12013854883)) (lf 12819325087) (lf 1558297154224209946) (lf 3195139))) (node (node (node (lf 1679505) (lf 3277119) (lf 1679505) (lf 1679505)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (lf 11363446580124630417428) (lf 5302214727) (lf 129758144315562)) (node (node (lf 12684894365) (lf 14228185172) (lf 12684894365) (lf 12684894365)) (lf 11584834533905444192282) (lf 1761367) (lf 25502392428)) (node (node (lf 99517413531813) (lf 128654940913716) (lf 99517413531813) (lf 99517413531813)) (lf 12819341473) (lf 121510733455565) (lf 3195149))) (node (node (node (lf 1433735) (lf 3457357) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 119311039013061) (lf 15504007363)) (node (node (lf 14563860629) (lf 3359103) (lf 14563860629) (lf 14563860629)) (lf 11437260579116744491030) (lf 114912858317001) (lf 16980484301)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 48934106603593) (lf 69826438225983)) (node (node (lf 127005875314855) (lf 116560715481146) (lf 127005875314855) (lf 127005875314855)) (lf 1153025970560958624) (lf 1826911) (lf 3211543)))) (node (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (lf 5704818755) (lf 140202833862815)) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 129207314800843) (lf 127008761233574)) (node (node (lf 10404224882845128286226) (lf 14362001413) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 14430150867) (lf 679987)) (node (node (lf 2885984291) (lf 15704662122) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 15101272277) (lf 17249050873))) (node (node (node (lf 9740205138888510980100) (lf 3473719) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 136354072559706) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 1585320401457315872)) (node (node (lf 10182981046450943836164) (lf 3539307) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 6863008549520194945170) (lf 14027432133) (lf 59930565173323)) (node (node (lf 1286173) (lf 1187975) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 12544182333624451366932) (lf 2039929)) (node (node (lf 8338730055520019054755) (lf 128654135607336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325175) (lf 122610379350219) (lf 3285391))) (node (node (node (lf 918828892453732484) (lf 3457347) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 9445746397715736690848)) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (lf 6936804533563976614036) (lf 7449862223) (lf 8389501035)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 12617969311018801217558) (lf 208915598770236)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (lf 12819243169) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 1695919) (lf 3244369) (lf 1695919) (lf 1695919)) (lf 855780697969082534) (lf 972888033719779464) (lf 893027)) (node (node (lf 10805747849) (lf 3506559) (lf 10805747849) (lf 10805747849)) (lf 855785096552530086) (lf 123709085556937) (lf 69826438324303)) (node (node (lf 10671579287) (lf 12215001142) (lf 10671579287) (lf 10671579287)) (lf 11658617006051033448476) (lf 66526426882121) (lf 1720444884026638398)) (node (node (lf 127005875364007) (lf 126456320278586) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 69825498701911) (lf 3162395))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c09b806f00bd 0x2922531c0270152 0x29965128a330aea 0x299e2c185791459) (w 0x299c50d857d143d 0x15fc5074a6594ca 0x161c5054a678afa 0x1d0a533ca67145a)) (q (w 0x7dc34f4a6994ca 0x29b6074856c94d7 0x43a537c1f10d3d 0x10343694a71864e) (w 0x1f1c4774a738822 0x29de3f1806c94eb 0x1b43db88e70fc5 0x79c0f48a79800e))) (q (q (w 0x29f62128a0e94f7 0x1dea53fc4530ad1 0x1cac5354a81874a 0xabc1c0836694d7) (w 0x1bd4379805e9507 0x1f84472887a8deb 0x20e647c8838950b 0x1443d988e50fa9)) (q (w 0x19f400d4a87800e 0x1ecc0034a898cf6 0x1443dc87d68f67 0x6fa546c7e31517) (w 0x12f402f4a8f84fa 0x2a4636a86db04c2 0x2a4e15d82bd0035 0x221254ac5dd00bd)))) (q (q (q (w 0x19d43974a978f9e 0x29f653e8a1e9533 0x14f454dca971121 0x22d254fc55d153b) (w 0xedc1b34aa18f92 0x2a9609a85c69547 0x29ea553c0b70a79 0x1e0253dc0d901ae)) (q (w 0x106c20c4aa98f1a 0x1db2555c53b0872 0x199c3674aad897a 0x2ac633c801a955f) (w 0x22da559c7930f01 0x2ad647488b791f2 0x1b2633386df0d91 0x218255bc23f0db5))) (q (q (w 0x15aa430c86f11ca 0x1a55cc51f0b16 0x1ee63dc87b70cd2 0xb4a556c4bb1559) (w 0x209a55dc29b06ea 0xe5c3b748279186 0xfe255ec7390f22 0x16242b64abf872e)) (q (w 0x143429f4ac18a3e 0x219e46b88669587 0x1eb43a54ac58fca 0x225446f88fc958f) (w 0x2b062298ac09593 0x2b2e010801f05ad 0xd44423c7cf108d 0x2b3e192874a959b))))) (q (q (q (q (w 0x6a568c7310f46 0x23da569c2b9056e 0x2b5e46c8ad591f2 0x222a56cc8ed110d) (w 0x14fc56dc8b51192 0x2b7e3e5888c95bb 0x2b86156831b0605 0x17a571cad70e85)) (q (w 0x236c3a14ae58732 0x2ba64438ae78f8a 0xcec575c2950435 0x1f363e6883695db) (w 0x173241bc7a30e95 0x2b9c4184aef8942 0xa541fc4ae785ae 0x2bce282865e95e3))) (q (q (w 0x2bd615683190601 0x1df257bc5f70ad5 0xee45414af98bf6 0x2bf62ca874895f7) (w 0x1d2a57fc51f0ad9 0x162c3a44b018662 0x2b0a582c7331607 0x1d32561c023003e)) (q (w 0x23b44754b078b16 0x1db2585c8db1613 0xcec3a54b0d8bd6 0x188424f85cc961f) (w 0x208e3e488229623 0x8c00f850b0a7d 0x2c5615a83009627 0x1df258bc29507ed)))) (q (q (q (w 0x1de258cc7cf11ee 0x1df258dc55909ba 0xd9a58ec74315ae 0x2c644174b1f870e) (w 0x2c8e2d0874e9643 0x200258fc2b5163d 0x4843f1880191ce 0xabc1b34b2580da)) (q (w 0x1df426f877a964f 0x2cae392856a9653 0x1d22596c7310e91 0x17dc58c4b2f8e6a) (w 0x1ffe47287fe9663 0x15ba599c7c711b9 0xcec3a74b3588a6 0x2ce637c805e966f))) (q (q (w 0x20c2458c8ed1161 0x13543bc483191da 0x1d3259ec6431677 0x23da59fc31f0e6a) (w 0x1f2c4794a97952e 0x2025a0c88d0eb6 0x2b544524b4384fa 0x2b860fb8ae0968b)) (q (w 0x1df25a3c4530d31 0x7dc34d4b498bfe 0x2c561d98b149697 0x246a5a6c6df0d21) (w 0x1ccc5914b4f9626 0x2d4653a88889647 0xd9a5a9cb411625 0x29d44194b55856a)))))) (q (q (q (q (q (w 0x2d5e1df8af494eb 0x1d6a5acc6f71671 0x15cc3a44b5b94ea 0x1c0e381877896bb) (w 0xdb25afc3970ee1 0xa644854b61826a 0x221c47688a696c7 0x2d9e184874a96cb)) (q (w 0x16d25b4c72b0da9 0x1faa5b5c5130bf2 0xfba3e1c06d0f86 0xb823f5c32d052a) (w 0x150a5b6c2af0702 0x2bc25b7c023003e 0x134c59d4af1865a 0x1fd447288089677))) (q (q (w 0x7c14c8ae68feb 0x230c42b4ae78042 0x2dc603683af0fce 0x2d225b9c5990e9d) (w 0x246c4938b13152e 0x224254bc5a50b56 0x2a6c2ac4b7591f2 0xcdc39a8ac696ef)) (q (w 0x2de646f8894958f 0x2d245bdcac90ab1 0x24c25bec43f0bfe 0xcf43a84b7f8f5a) (w 0x2d3a5c1c5991703 0x243a5a7c5730b4a 0x2aec14c8913162a 0x22343e5883505ae)))) (q (q (q (w 0x1d443988b4f126a 0x354010801f0e96 0x242c5c1891f067a 0x1f2e4988b7f158e) (w 0x23a2446c57516a5 0xee41f84b4f95aa 0x2a5c4838939052a 0x2c5448782ed0616)) (q (w 0x22341b783751226 0x16ac493830901aa 0x24d42cc891f0ae6 0x1cd4398891b1216) (w 0xc243a587510e66 0x1f3c4488558911b 0x1f2c5bf888c952f 0x19d434c47cb9262))) (q (q (w 0x2c0639a8b00911b 0x2d4e33181df0d35 0x2d225bfcad911b5 0x17e431f4b85874a) (w 0x2e260fe8302970f 0xc0a5c5c19b021d 0x6bc1704b8d83de 0x2e460f68218971f)) (q (w 0x15e45894b9383a6 0x2e5e14a83f0972b 0x2ce60ac84c91671 0x1a6257fc58d15fd) (w 0xe5c1714b9988a2 0x2e762d4865e9737 0x1e125c5c3391715 0x13ec38b4b9f877e))))) (q (q (q (q (w 0x2e8e27087169743 0xfd254ac5df1529 0x15c25d2c179030a 0x26ca5d3c56b08e6) (w 0x26f25d4c6a70d52 0x2eae5d48a110d6a 0x1db43b783991529 0x2ebe1cd8770975b)) (q (w 0x1be437b8a9500be 0x1ad448c4bb1975a 0x2ed635a89869767 0x1c625d9cbb31762) (w 0x15402b80930df6 0x2ee62628434976f 0x1bea5ddc4590d31 0x2ef6264805f0bd2))) (q (q (w 0xbfa5dfc45b0d31 0x7ec34d4bc18642 0x2b961cd8ae49787 0xc845e2c1f70435) (w 0x2f261b783f8978f 0x1dc43b785ed16b1 0x1bdc5864bcb8e6e 0x1cdc3d38bcb15ca)) (q (w 0x2f2e29085c6961b 0xbe60d782f905c9 0x2f3620684b90869 0x2a1a437c8e510dd) (w 0x46408e848b090e 0x88c11385b50b66 0x1fa445188c48447 0x2c42462c06d0e0e)))) (q (q (q (w 0xefc1fb4b118a4e 0x2ede0488bb6979f 0x1d5a5e7cbcf12fd 0x10fc2ac4bd18dbe) (w 0x2f561b783f497a7 0x11f23d9c7b50f65 0x264a3dac4390836 0x16a44c34bd78b8a)) (q (w 0x2f6e4d18bd98d62 0x1c4a5eec6b1130d 0x15437d80930122 0x168c4c34bdf80ae) (w 0x2f5a5f0c9a30d62 0xfd25ebc5f70bf6 0x2f8e048808f0f4e 0x263c3588597130d))) (q (q (w 0x2f9e36e871897cb 0x1c5a5f4c0930122 0x2fae049809107ba 0x23c5f587a707f1) (w 0x2f8e5ef8be30122 0x2fae04980910e31 0x171a3eac7d500a1 0x1da45f54bed8bee)) (q (w 0x1d8e5ef8be30ec6 0x24c048878d0e2d 0x2f7e352899a8ed3 0x244047830d179d) (w 0x1b2c256848c979f 0x1bec3894be38d9e 0x15c02a876917df 0x1b25f8c0930122))))))) (q (q (q (q (q (q (w 0x239c3db4a8d951a 0x23419c821c8f6f 0x262a5f9c1c10122 0x16542c58987084a) (w 0x2fde14b872097eb 0x1d625fcc2a10e41 0xe344d38bfb8dbe 0xb9c1b78bf91306)) (q (w 0x15cc29f8bf7016e 0x142c4cf86670ec6 0x16842ca898b131e 0xc7c4bf86b5130e) (w 0x14fc05b82e4863f 0x2fde333850b17ee 0x2fdc4c585a11769 0x1d8e3b18573133e))) (q (q (w 0x1d8c4c785951769 0x221c0e0868d063e 0x7344bd88eb119a 0x268a18fcbf312ee) (w 0x2fcc4bb831f0d66 0x1a3628a87b2863f 0x8743b1c3090e85 0x24404686b312ee)) (q (w 0xe1c4c14bf38382 0x2fde1d183a507ea 0xc7c3e288db17e5 0x23410e431f8ae6) (w 0xcfc4bb4bf38122 0xcdc4bd4bf9839a 0x2fe618f89a317f2 0x2ed25fec78b0e95)))) (q (q (q (w 0x7045f989770b5a 0xc7e18f89a317f2 0x142c2128add0d21 0x2ed62ff877895bb) (w 0x234359821d12ed 0x1e343b74bf38122 0x2ffe25285cc97f3 0x30062ac843908f9)) (q (w 0x150a601c5d30ee1 0x7f434f4adb95b6 0x262c56d8690980b 0x2b6e2b9858b17ea) (w 0x1d2a5fac50b0a79 0x2b744c34335866a 0x15cc56d85ad131e 0x22245fa8be495b7))) (q (q (w 0x15cc3ab88ef0f8e 0x2b765ec89968f8f 0x1f1e56d87c71345 0x262c56dc5a517c1) (w 0x1f1e33386df0f8e 0x15745a482ed0e85 0x1f1444888f711b6 0x14fc44288870f9e)) (q (w 0x6c226847d0836 0x76c4bf85ff0182 0x2fc40d781f71356 0x2fcc4bb899b0436) (w 0x15448286b30d4a 0x24c048808d127e 0x142c05b81010ae6 0x155c2d78adb1316))))) (q (q (q (q (w 0x2f9431d89a315b6 0x4064d18add1346 0x22d4348879f17d1 0x109429f888b0f92) (w 0x16b44c789870a16 0x2b6c4c581010b32 0x15cc05b87c7134e 0x40618f899f0cce)) (q (w 0x4da18fc32512fd 0x17e431e47c78a5e 0x222e285853a8f93 0x14ea45ac36f05a5) (w 0x1864298499f884a 0x16f402b80530bde 0x34a298c019002a 0x2b6e0298905015a))) (q (q (w 0x43a56ecae917e9 0x261a5ecc08f011a 0x268c4bb847b0d6e 0x2cbc1998415081e) (w 0x4240568adb0036 0x23c046893f120a 0x2362597cbd90126 0x1adc4d14bd996ea)) (q (w 0x444193832b12ee 0x2b6e047808d15b6 0xc7408880b7153d 0x11ec4c3857715b6) (w 0x3c400d8415081e 0x191c59780d50162 0x18e42f785310f1e 0x14c48285bd0be6)))) (q (q (q (w 0x1cc037893f00ae 0x17dc049808f011a 0x103e4c5898f0a16 0x2a7a298ca9b0ab9) (w 0x268c2bc85bd8a16 0x2dc05380f1167e 0x3544c7806f127e 0x2a7e24189868f1f)) (q (w 0x2b6e049808d0905 0x2b6c597c425130d 0x1f3c442853b0836 0x142c2bc855d1122) (w 0x44256dc0d5131e 0x1e3c56d89a3066e 0x4423c7c08f011a 0x24fc07880a7067a))) (q (q (w 0x2cfe047808d00de 0x38419580d30221 0x2340298905167e 0x192c3c7c78f011e) (w 0x44259fc98b0bee 0x2dc3e788d90ec6 0x15e42ae85bd1122 0x23c0468b3f1346)) (q (w 0x262c4c7850b0bee 0x1e2c3c745bd81aa 0x18dc2fa8adb1346 0x1bc02b80530b7a) (w 0x16f64c585f700e6 0x22443e788a50c7d 0x1e3e5bb8bf48f17 0x16f4047833d021d)))))) (q (q (q (q (q (w 0x2dc56e4adb811a 0x23408781090612 0x268c2bc85bd011e 0x2b764c5898f15b6) (w 0x23c0468309021d 0x106c23d8b2e967f 0x221c2ac853b0872 0x236c3e787c51122)) (q (w 0x15e459f874311b2 0x191c2de8adb1346 0x142c2fb8093011a 0x2ac22dec98b131e) (w 0x191e49f89050cee 0x221c2ac87b50a75 0x236c3e787c51122 0x142c049808d11b2))) (q (q (w 0x10d423e47b58aea 0x24fc02b890508c2 0x2ac6049808d00e6 0x2ac420b841108f9) (w 0x14ea56dc093011a 0x10fc21285591536 0x2b6c4c34a9b8a16 0xcf43a54adb9536)) (q (w 0x224c47688cc965f 0x2dde54c8bf0967f 0x265c2ba85f715b5 0x266c4c5898f0b7a) (w 0x2b6e207872f16ee 0x117434f8a9b1335 0x1cc49f8019036e 0x261c395898f1316)))) (q (q (q (w 0x221421c8a9696ef 0x10944cd853b0d3e 0x2ddc100850b1536 0x16b4195833f130e) (w 0x265c2ba8071127e 0x2ff4395898b131e 0x1ed63da874296ef 0xadc4bd897f061a)) (q (w 0x265c2ba85f70562 0x262c4d185af131e 0x1ed25f0c5bd15ba 0x25ec18685750bee) (w 0x2aac2ac47b59346 0x1f3c3e28891110e 0x224628588d911b6 0x1d0c1848791179d))) (q (q (w 0x25fc15c801b1122 0x24fc482897b0f6a 0x268c39585750bee 0xb6c3c883f88f6b) (w 0x23c0468309020e 0x3c444887430122 0x1ed415682b30036 0x2ddc4d185af17c2)) (q (w 0x24fc4828adb0e56 0x15d456e840f0bee 0x16fc4c5898f132e 0x1bc03985bd0c62) (w 0x1d843b38bea85b7 0x184c2f942db85b6 0x15c02982db0bea 0xb6c2de863685b7))))) (q (q (q (q (w 0x17ca16dc07300de 0x15c02985f50c1e 0xc8c08742db85b6 0x23c046840f81d2) (w 0x184e574853c8b7b 0x1b23b0c8df1079 0x221c4cf47b5958a 0x1c5a443c8a70f8a)) (q (w 0x224604980910f3e 0x24438b87650e25 0x1a944d147658126 0xb6e3b282da9557) (w 0x186431187690be1 0x11ea30cc05300ae 0x43c08885670a92 0x1624049808f011a))) (q (q (w 0x178c31a447b85b6 0xb6c039806f0bb2 0x3a4195810e958b 0x229a56dc08f011a) (w 0xc943a74add9612 0x2dde399858b15d3 0x1ac454f4bcf85b6 0x151c54fc093011a)) (q (w 0x2f3c4d182db0a8a 0xdd45aa89828a8b 0xfbc2e0831912f6 0x1b7438a864b0c6a) (w 0x1d6c3ab83a306de 0x1f1447b88eb0efa 0x1bc46c88db0f9e 0x24c048808f00e6)))) (q (q (q (w 0x2b144d389ab0bee 0x15cc2de45478c32 0x2d565a787788b7b 0x16f43a14be18eae) (w 0x151e2a38bcf1346 0x1df45e7cb4f0eb5 0xfdc1fc83a306de 0x1bea5f2c091011e)) (q (w 0x2bd439780ed1512 0xebc1a083a1055a 0x1b43f387bf10ae 0x2cec0b3871307de) (w 0x18f431f82710746 0x23dc45387790efa 0x23a447587cf0f8a 0x15c02a8053120a))) (q (q (w 0x2440478083127e 0x20e175893d0126 0x1d5c3dfc6dd0e25 0x192c2de89970106) (w 0x15142a3830917ca 0x147c2fb80930122 0x26ac56289a705b6 0x33c08840838c32)) (q (w 0xc344bd858d0a8b 0x151e047808d0612 0x1d6c1d1836f07dd 0x1f1447b88eb0efa) (w 0x23c46c88db0f9e 0x11ec4c345bd8122 0x17dc2de87430b0e 0x186456289a71356)))))))) (q (q (q (q (q (q (q (w 0xb6c041897f0a8e 0x11ee35989768107 0x192c4cb80830672 0x20c3d689a28107) (w 0x24c04887168107 0x2c1a041c0830b7b 0x173c31c46198e66 0xb6c039806f0c6e)) (q (w 0x2dd445240838106 0x1b4c395836685b7 0x20c3cd85bc8c97 0x1f161ba875a8107) (w 0x1ccc3e7c5a50e91 0xcdc2d2854490af 0x2ffa19bc08f011a 0x2f7a47bc017026a))) (q (q (w 0x147c53f493d88a6 0x22ae45688aa958b 0x266a583c791173d 0x1da44d54be58d4e) (w 0x15c3b285f08ed3 0x19542de4beb80a6 0x1f940364beb97d6 0xbcc53d82f08fcb)) (q (w 0x2fc63d2865e94f7 0x1a6a5bfcb7f0a75 0x2443df4bfd83e2 0x3540844c078126) (w 0x23bc46f88950ac6 0x181c2898c070eae 0x10e422989ab131e 0x261c4cd84810f32)))) (q (q (q (w 0x2a7c35886a50a92 0x197c4c989a7011a 0x23c02980570be2 0x268c041809317d6) (w 0x15c2f8865f0f56 0x24c5f5808f00a6 0x23c5fb45498106 0xc7c1fb48958122)) (q (w 0x24404783a3112a 0x15263b28548863f 0x15242f78bf10be5 0x23c029805717d6) (w 0xfba2a4c0830126 0x24fc56948958672 0x2cc09b4ad3920a 0x261a059c06f00a6))) (q (q (w 0x2fae2b98587158a 0x2afa420c85d1081 0xc24186897b0f4e 0x17d255fc091011e) (w 0x15c2a38bf18f62 0x301c3ab4bf780a6 0x236c604c8ed11d6 0x2fae5f587429817)) (q (w 0x20c2e789971816 0x2fdc5ef8bf10a92 0x25fc4d3805300ae 0x23ac5f3875697e3) (w 0x15cc3a188db11da 0x14c02b85f50cbe 0x20c0498091011e 0x265a5f3cbf1134e))))) (q (q (q (q (w 0x20c5f385cf17d6 0x23bc46f88dd0a92 0x269c5f88be90eae 0x2fa62c9865e97cf) (w 0x14c02b85470bea 0x25fc0418093011e 0x2f9c5ef454797e2 0x3a42b545478a8e)) (q (w 0x149c041865517cf 0x24c0478be90a92 0x16245624be98106 0x25dc35b8987158b) (w 0x17d4352899b178e 0x15c3b2854717d2 0x20c048808d00a6 0x237c4364547931e))) (q (q (w 0x191c569872e90db 0x25da569c52708b2 0x1d3c4cd83290d52 0x3b42c5873315a6) (w 0x17d42c58ab90ad2 0x149c041805300ae 0x263c2a389a30a92 0x2ae42c88ada9573)) (q (w 0x2ae64c785471346 0x15c2fa87ab0cbd 0x268c049808f00a6 0x268a569c0830a8e) (w 0xcde5698547066e 0x2fba56dc7ad0e91 0x15c071872f1512 0x24402a8905127e)))) (q (q (q (w 0x15ac56987330126 0x268c041898f0a4e 0xfba544c5490a8e 0x15441ad835f01ea) (w 0x2a4c209840b0b9a 0x2440478905127e 0x149c2b587330ad2 0x151c4d18083131e)) (q (w 0xc241f740f58a92 0x1dd41d283d305e6 0x244047807100de 0x237c41e897f0532) (w 0xd6e4c187c511de 0xbcc18487970e99 0x1e5c3c2435f8532 0x26ac1af83a317d3))) (q (q (w 0x23bc46f883d06b6 0x3d44c183a10f8a 0x1ccc19b897b1512 0x14c2b580d515a6) (w 0x1524293808300aa 0x269c4c785471346 0x17d207acab912fe 0x14c02b858b0b22)) (q (w 0x3d42a389a3131e 0x151c4d18b2d01eb 0x151c4d180f50f3e 0xcde353898681eb) (w 0x151c4d1859901e9 0x23fc3bc40f5931e 0x22ca1adc897115a 0x1d945db435f91be)))))) (q (q (q (q (q (w 0x19542d285f48a8f 0x1d9402980570a8e 0x1cc43cf87488a8f 0x20f639985f48cab) (w 0x14c02b865f0e92 0x22ce0418093011e 0x22ca544c2b50e5d 0x151c32a88b38f5a)) (q (w 0x19563d587168a8f 0x195255cc8df1111 0x1b6a32ac0930122 0x12842e680b306c6) (w 0x117434c40b38cea 0x19d42ab893f00e6 0xd8c2d08ada86c7 0x17d4290872f0166))) (q (q (w 0x3d4041805300ae 0x19542a386750a92 0x1cc441e40b38eca 0x14c02b86550166) (w 0x197c2d383368167 0x14c02b85f50f56 0x266c0418093011e 0x169445940b38166)) (q (w 0x3c2059c7650166 0xcde0878111014e 0x1fea1b1c29b05a5 0x1b406d87e71186) (w 0x195655489aa8a8f 0x1d0c18485a3066d 0x23bc5e388df11ba 0x261c4bb8c070eae)))) (q (q (q (w 0x1bc49f86b10d66 0x268c048808f011a 0x18ec2be85f5134e 0x3d42ab805300ae) (w 0x1d9405989a31336 0x106c2d48a9e80a7 0x23bc46f88890a76 0x1ac44c38c070eae)) (q (w 0x173c4c5850b0af2 0x3d42a48053132e 0x1d944d380b31346 0x9c015855280a7) (w 0x1c8459f855881eb 0x152647287e0866f 0x293a3f0c1510b95 0x28223fdc6650cce))) (q (q (w 0x6142b8483d8d4e 0x22ce4b680809113 0x2b4e28f858b0a9d 0x2b6e14d829913bd) (w 0x1cc459fc5990e91 0x1604286899e976f 0x27d44fe89fb133f 0xac2a84beb93ee)) (q (w 0x1e4c3a44bf1804e 0x301e145871697ef 0x1e0a605c6a71441 0xe45a14c0d8796) (w 0x303e2128a0c9687 0x141a466c8cd0e41 0x3941804c118986 0x15d44454c13877a))))) (q (q (q (q (w 0xf9c1ec82fe982b 0x190c2688558982f 0x17a402f4c198bfa 0x138c38945e98bce) (w 0x19e46024c1b88ba 0xeb4306877c980b 0x1d6c0a4863e983b 0x17a60fc8ef1152)) (q (w 0x17141308151155a 0x17643b88bcb1843 0x7f41834c238a42 0xa841d28352984b) (w 0x30a60fb82fe984f 0xfba432c8e510c9 0xc2418689cd0702 0xd940a88a909857))) (q (q (w 0x1a945104c2d86da 0xad417f81f7185f 0x1bbc3694c318642 0x30d628087129867) (w 0x289c3ac805f0dba 0x1e9c1b783850706 0x262c48e83f707de 0x1ec42828716986f)) (q (w 0x30ee2898a1c9873 0x1d4261ec6ed0e79 0x1eb45124c3f8f5e 0x16b45044c419862) (w 0x289462087510d4e 0xbfc0fb8a211862 0x2892618c321056a 0x8fc1b24c41985e)))) (q (q (q (w 0x13d4542806c9887 0x311637e8778950b 0x311e47688eb0eb1 0x2a4c624c44d0d31) (w 0x1042d6810e9897 0x313e39a8b6c989b 0xd92628c4390d31 0x41a629c1b7036a)) (q (w 0x6c40ed4c558082 0x2a40a780d298af 0x316621c8560829f 0x1dba62dc5ad0ea1) (w 0x114c4464c5d870e 0x2da65b4836498bf 0xfd23dbc7b7000d 0x16643a84c618332))) (q (q (w 0x3196584889298c7 0x319e38884c30e2d 0x1562634c12f0035 0x1f72635c6070a26) (w 0xd9a3eec0511146 0x2a4e0408a9318d2 0xeb4634c6050ef9 0x9c413782f098db)) (q (w 0x31c61be875a98df 0x1b2639c2550485 0x1ce43b745498a92 0x1bbc378805e98eb) (w 0x1dbc59c877098ef 0x31e6281865c9673 0x236a63dc5131435 0x11345494c47988e))))))) (q (q (q (q (q (q (w 0x1a6c34c8c5308a2 0x31f63528a249527 0x7d434e84750435 0x7d410d469d9526) (w 0xd9c0bb80410102 0x13ec1f7869d0e56 0x10410d469d852a 0x1b9c37280509527)) (q (w 0x1f8c47387d70eae 0x1f5e63886ff00da 0x28223f1c45308f1 0x1cac6254c7f8d62) (w 0x320619c83f09897 0xfca641c33b18b5 0x23b445c4c85829a 0x321e3d68c409173))) (q (q (w 0x7c43898c7718e5 0x2a4c34e814d03ea 0x312c1b2836707de 0x255c4c5891d0672) (w 0x1f8c532469d990e 0x237c46e87430ae6 0x30dc38988ef098e 0x1f8e51287b10a02)) (q (w 0x30ba419c8df1065 0xe0c615805f0fc6 0x1a741c283e707da 0x1eb4512898b123a) (w 0x289463f8c3113c6 0x32041f3c2950f5a 0xf9c633469d852a 0x262c48e838500be)))) (q (q (q (w 0xf9e14a869d0706 0x44234ec6b11449 0x16b43a747e38082 0x23bc599874291bb) (w 0x30c60ac85ee9857 0x22f261bcc470e85 0x2d1432148bd9192 0x311e0208480968b)) (q (w 0x3152625c6750d45 0x31cc1b580a9015e 0xedc04084fb0e26 0xf9c4ab898b076a) (w 0x19e433b801b18fe 0x255c48e872b0cea 0x1a642288c7e98e7 0xf841da808118e6))) (q (q (w 0x1eb451283e307b2 0x262c4ab83b707ba 0x85a1eec3e7190e 0x1bc455b81db040e) (w 0x247437e87111446 0x28841dc8a290766 0xed41db80811746 0xa544ab898b07ce)) (q (w 0x321e272871698e7 0x1c44644c6dd0ead 0x1dec47d88ed11d6 0x1d2c391873518e6) (w 0x28a414a83dd0746 0xfe2475c3e70772 0x23ac63e4c73832e 0x1cc463e48eb9442))))) (q (q (q (q (w 0x289c1c383f91672 0xf744c5891d11d6 0x1dba475c2951442 0xcec6204b398dda) (w 0x16ac3a848eb91d6 0x1a7263ec33b1883 0x282434c8723161e 0xa5438b84fb09c6)) (q (w 0xedc04083dd11d6 0xf9c4ab898b076a 0xf9e020810e87bb 0x2f3234ec2b51851) (w 0x9c0a748eb8056 0x76601481d8829f 0x10da0edc02903b5 0xac21944378056))) (q (q (w 0x10d601584348867 0x81a101c0390405 0xa40ee42078072 0x3c601b80f083bb) (w 0x812100c0390401 0x9c06942058072 0x34e0498506804f 0x117a021c0350085)) (q (w 0xec22e445f8076 0x118601d846088bb 0x2b4a015c02b1771 0x24c60845078e66) (w 0xcc61988c4e95a7 0x2f25dcc25118ad 0x22c27a40bd803e 0x7600e803e89eb)))) (q (q (q (w 0x111a01fc0230851 0xc40f544298066 0x36e01780da83d7 0x2fa0e8c02103a1) (w 0x21c0c640bf803e 0x111e33a86da831b 0x372044c0890505 0xc3457340dd805e)) (q (w 0x2b9e33c8bc28507 0x304a19ac7350669 0xcfc6264bc38646 0x304615b8c24979b) (w 0xbe2609c73916bd 0x1e9c5d842f9856e 0x23de29788f69763 0x292260dc03b1835))) (q (q (w 0x1e9c5d94a6994d2 0x2ade33e8ab69767 0x1a3ddc7bb000d 0x1f0400347bd8f7a) (w 0x1f063ed8050800f 0x1423ecc7d900a1 0x1f9c03640518fbe 0x1b63f4806c8fb7)) (q (w 0x6b23efc8130359 0x205c0d647e79036 0x204e40a81ac8fd3 0xaaa0d6c8190359) (w 0x217c20442ab905a 0x205643c84b48813 0x147225ac8770969 0x2344390451d9106)))))) (q (q (q (q (q (w 0x20664658720902f 0x1c8240dc8cf0e41 0x2354390482d91a6 0x6b646481ac8e43) (w 0x12d2204c8c90811 0x22b444b44b59192 0x21de45688a090bf 0x213a40ac8ad1029)) (q (w 0x21743f3484f90ba 0x217647c889a8fcf 0x20623efc8f90fbd 0x23b4424481991f2) (w 0x21e6476889c9093 0x2332409c8ed1025 0x237c3f4488391da 0x206e46f881a8fd3))) (q (q (w 0x1fba42ac8e510a9 0x239c40e47ef91ce 0x20964738824903b 0xaaa438c8e710e1) (w 0x235c3e942ab91ce 0x1fc646b87f08fa7 0x1eea3fcc8d70ff1 0x230c43947bb91ae)) (q (w 0x1ef646187bc90e7 0x1f6a3e0c8c30f81 0x228c3fe47db9186 0x204645188108ffb) (w 0x201a036c8a300d9 0x216c003480790b6 0x14642d8050800f 0x6a01bc0370035)))) (q (q (q (w 0xd400d407980f2 0xe601c801a806b 0x6a01dc03b0035 0x1dc00d407580ea) (w 0x216e49f801a80ef 0x6a44bc95f0035 0x250c00d489b929e 0x22864b3801a913b)) (q (w 0x6a451c9470035 0x25b400d48ad92a6 0x23264b1801a9187 0x6a465c9710035) (w 0x255c00d48cd9296 0x6e4ad801a919f 0x202007c00f0101 0x4c04040118022))) (q (q (w 0x214016801c8027 0xb60128042803b 0xd2021c0291771 0x241442d4035804a) (w 0x2161d98b1e8103 0x226a42dc925112d 0x242444e4897922a 0x227649688a09137)) (q (w 0x22b2450c90d1145 0x24cc46148a39232 0x230e49488c8915b 0x2332464c9371195) (w 0x247446748cb9222 0x6e490801a919b 0x2eea467c5771535 0x95436d48d18cee))))) (q (q (q (q (w 0x9740ec48d38da6 0x17a46ac2e505c6 0x235e2df85db11a6 0x271a46fc1cd1575) (w 0x6d417f48e58656 0x1a8a473c9ef115a 0xc12476c03b0072 0xafe15f80370072)) (q (w 0x274c4e7857d13b1 0x241612786d491f3 0x235a486c0ed0601 0x152a46bc0830bae) (w 0x17a488c55102ba 0x20fa48ac9331346 0x234016483f835a 0xba415881d89243))) (q (q (w 0x19dc34c492d85c6 0x18cc03e862e927f 0x18ce03d86368c5f 0x18da4a1c3a50ef9) (w 0x4da4a3c07300de 0x1b7c52d494b8306 0xec01b856c929f 0x1b6c469824092a7)) (q (w 0x256e03f84e912af 0x1b524afcc770da5 0x2d324b1c23f18ee 0x297a4b3ca570ff6) (w 0x25b64f78a031286 0x27124b8c1fb0d45 0x161c4d94a9b8d66 0x1b7c4f64b1f9376)))) (q (q (q (w 0x3441ca82e2969b 0x11dc3894bb98e76 0x2eee3528a2e88ef 0x1acc4dd857d136d) (w 0x8fc6164c258e86 0x13942758480989b 0x315e11886d6989f 0x290a645c2a105e1)) (q (w 0x32365268a370bf2 0x323e2fd85ff1455 0x323c51c86071459 0xd1c2da4c8d991a) (w 0x236c418887905a6 0xc4414d81cd0e86 0x26bc4e389e70a16 0x250c3be89e313ca))) (q (q (w 0x26b418689ae868f 0xc3c18889c6991f 0x2ccc6128c8f991e 0x15721a3c34711fa) (w 0x1fbc05e4c918a26 0x19ac53c4c9394ee 0x2642678a78992b 0x16cc334866b0c7a)) (q (w 0x220c455853d0b6a 0x236c4718ad910f2 0xfcc1cd8b58992f 0x18fc277818b0e1e) (w 0x1a0429d4c998c7a 0x32644548ab91036 0x144c64cc90912ee 0x26b44db89b90536))))))))) (q (q (q (q (q (q (q (q (w 0x1acc4dd89c3136a 0x32764008a769937 0x326c64fc6b31361 0x14f455c889e9937) (w 0x6340a081470b6a 0x18fc59d87db101e 0x29e2650c50d0c7a 0x19ac2da809909ba)) (q (w 0x21e429e85590cd2 0x229c55c8b791036 0xea41d38ca11152 0xa6c286877d0ef2) (w 0x3296404818c9947 0x2640a187b30236 0x19a433585b50c7e 0x206c43c88ab0a7a))) (q (q (w 0x23f447d88ff1572 0x143414d8ca3194f 0x28fc5018a3313b2 0x24c4524896b1342) (w 0x299464d8ca3944a 0x32a61b88a869937 0x3252655ca9b14bd 0xc8c64d4c958cd2)) (q (w 0x32ac6468a65068e 0x32346558ca3193e 0x17e44e7434794ca 0x1acc4dc4c9b93a2) (w 0x32b63328a2e9947 0x26b2657c6b3136d 0x1e141a34cb18d66 0x32ce3548a50868f)))) (q (q (q (w 0x1f5465ac4270a75 0x2ec05c83710f66 0xb5c1b186690cd6 0xa6c56c88311106) (w 0x250c56789e6996f 0x248c65b88fb1973 0x7342ba899112ba 0x1cc45b3850b0e62)) (q (w 0x28e44dc8a411456 0x32da65dcc8d1486 0x263448f8b6796ce 0xe9c6504cbd92b2) (w 0x229c47d877d0752 0x25645168731197a 0x143451b8a35131a 0x1c4344cbf839a))) (q (q (w 0xcc26b8cc18852 0x123c439880e9987 0x18fc2678873831a 0x15645ba88a50c7a) (w 0x2ec05c811b1986 0x19ac3338425084e 0x16d42d986650cd2 0x220c561853b17ea)) (q (w 0x143414d8ad910f2 0x6343e0880e998b 0x4642548371198f 0x1f342da85b306c6) (w 0xa6c40d8721113e 0x332604581cd0a1a 0x2fd421280b91981 0x19a433280330a76))))) (q (q (q (q (w 0x12a46544cc18cd6 0x16cc1b18119023a 0x223c42e87cd0b6a 0x19a43358cc1110a) (w 0xcc0e6850d1992 0x36a447c08b09a2 0x46408e818d0fea 0x330440d47f582ca)) (q (w 0x1fd42da889f1572 0x1f2c0b2888f0616 0x157431e863f09a2 0x331444988a70ab2) (w 0x2d9a3e5c50d0536 0x1cc44ca892712c2 0x131c262876c8feb 0xfca447caad0832))) (q (q (w 0x223c57287711862 0x1cb415b82b9057e 0x223e19283010e56 0x250c21c80d513d2) (w 0x224c47d85590aba 0x24a44cb87310fea 0x32fc3e58a4d1496 0x7342868c8d0e7e)) (q (w 0x250c44188fa8feb 0x15d45968a4a9863 0x2cb451a4ca98ae6 0x1fd63fa85731952) (w 0x23ec4a18acf135d 0x14ec3438b66965b 0x15d45968ad91106 0x241c4a089b70e62)))) (q (q (q (w 0x26ec4e289c312ea 0x323465d850d0fea 0x1fe43f246878536 0x2cb61d385468feb) (w 0x278a337c66f0851 0x250c21c80d5111e 0x224c47d85590aba 0x2874289891d1316)) (q (w 0xe6c37a488f8e62 0x330a5b3c76d0ee2 0x136c53b4cbb8d6a 0x23fc3be8779074e) (w 0x1edc65d855910be 0x16d42d9811b023a 0x220c33286690cd6 0x262448d888f10f2))) (q (q (w 0x2d7450e851312aa 0x26d450d8a270e62 0xa6c64686871452 0x250c56789c68d0f) (w 0x19ac661488f91f6 0x1aa46614cbf8cca 0x331665f8883054e 0x29dc441866b0f6d)) (q (w 0x1de41d3834d09b6 0x156442f88ff0efa 0x107c08d811d198a 0x14ec2da85b3084a) (w 0x15d44478ad910f2 0x27444e787310a1a 0x242c4a2897913b6 0x27744e689ad13a6)))))) (q (q (q (q (q (w 0x47a343cc8d0d0e 0x59404f81418282 0x118c21384f4911f 0x227c55c8beb0a76) (w 0x2204402888f0b6a 0x59413887c30fb6 0x18fc3be877909a2 0x23ec2ac855d0c7a)) (q (w 0x26044a68893114e 0x27f42ba89fb0a1a 0x1eec401488f93ee 0x5ac441811f053a) (w 0x33262ac855d197e 0x136c1388c9d023d 0x1df43bc863f02ce 0x217c5ba88ff114a))) (q (q (w 0x107c05d80b91992 0x2fd42da85b308c6 0x2b6443c8beb0a76 0x27e42868575111e) (w 0x25344c089c913f6 0x27f44fb8a071226 0x1b2a343cc8d0d0e 0x22de42e88b70446)) (q (w 0xd1e1a387850d0d 0x15642d984d71981 0x2de440d88791586 0x142c47e88fb1572) (w 0x1f2c4e246878536 0x1cfc343877d149a 0x107c04b8cc48d0f 0x15642ae85b3084a)))) (q (q (q (w 0x2de443c853b17ea 0x1df447e88fb1572 0x1a1c4ee89ad1216 0x14ea343cca90a16) (w 0xc243a685ad181e 0x23f447d8cb71572 0x1df42ba81cd0e62 0x26444dc89d11482)) (q (w 0x290c51c892312ba 0x32f2343c50b0d0e 0x73428688fb16ba 0x28ac4e7877d0e62) (w 0x1a1c51b8a35136e 0x2d742ac4687991a 0x16d42d9811d1976 0x21e433286690cd6))) (q (q (w 0x23f447d8b791036 0x1df4289829b0e62 0x287450d89cd144e 0x1a1c51489b51236) (w 0x2e46644687991a 0x16cc231841f0176 0x2fac60a8bf50b6a 0x23f456c887916f2)) (q (w 0x15d43be888f0a1a 0x25344e489fb13f2 0x27f44fb8a071226 0x1acc52447cb991a) (w 0x28fa5f5c9bb111f 0x32a64dc8c9d8d66 0x26b465dc29b1105 0x28ca65eccc5197e))))) (q (q (q (q (w 0x109465e4cbf995e 0x16cc29d80970806 0x2b0e43c8ac30a7a 0x26d465ec6b31449) (w 0x15642ae8ac3198b 0x2de46548cbf0a26 0x1df447e88fb1572 0x1f2c3438a651956)) (q (w 0x16b43a44687991a 0x26f2561c9cb0f97 0x1acc4ec4cc98d66 0x216a666c9ad1997) (w 0x264c009800f0022 0xe8c3c0868690b7 0x2b943b74347868e 0x17b42f586878dea))) (q (q (w 0x1ccc56745eb96ce 0x22c04386428bdb 0x13743da84288deb 0x1ed601983a70ef2) (w 0xc24667c5a50e99 0x26ac2f58a5a99a3 0x2b3c4f8493b9276 0x63266ac3a519a7)) (q (w 0x203c2da863f0232 0xe9c3bc84dd0fb6 0x335e0b886f50066 0x1db266cc7f10fb1) (w 0x17ac4df4cdb8dda 0x337e08e8a8699bb 0x1d32670c0d50601 0x199c4414ce38656)))) (q (q (q (w 0x30942f588db148e 0x28e452485130622 0x1cdc49489971376 0x335c2ae4ce58536) (w 0x339e5ba88ab0ab2 0x236c46c88e310f2 0x1df452b8311184a 0x1bd435a87b499d3)) (q (w 0x1c6c44988a70ab2 0x1df41d486690cca 0x236467388e28f6b 0x1df44998311184a) (w 0xfd418888b499cf 0x17ac04780911346 0x1ed4418887919ce 0x1c6c14d873719d2))) (q (q (w 0x1df41d181cd0cce 0x268c2f58a568f6b 0x1ed245ac7371266 0xc442be8c2515ae) (w 0x1df23dac667116a 0x22ac2ac855d19ae 0x238c43c8b7515aa 0x337245ac8db11b2)) (q (w 0x1cdc3da89771212 0x1cdc49d47b58cce 0x264c2f58a3c9277 0x199c49d87b5124a) (w 0x1ed66728737191a 0x2c32492c3111849 0x236449289a31266 0x24ee14d85131032))))))) (q (q (q (q (q (q (w 0x35434c872b0601 0x15744de83090872 0x15f43528c25066e 0xe8c49d89c1135e) (w 0x206446c877d1286 0x220c47d882d10be 0x271249dc29b0a26 0x236449d8a5f124a)) (q (w 0x24ee14d85131032 0x264e1d483a71519 0x33943da893b1951 0x1ed665f8ccd191a) (w 0x144c2be88b51249 0x297451a89c314c2 0x1ed45208a4b13b6 0xd041a38c8d10ae))) (q (q (w 0x138c06943478c5e 0x22d647d87788f6b 0x249633686fd1106 0x200a49dc3a505e5) (w 0x309609080bf0fe2 0x2822654c7611915 0x283a65fc5750af6 0x32fe65f8a1f0aee)) (q (w 0x212c44f822306a1 0x3376455863c99af 0x2a5c46c4ce591c6 0x339e5b2853a952f) (w 0x33a61b881c905a5 0xc8c675c0e90601 0x33be279863c99db 0x33c633885191105)))) (q (q (q (w 0x33ce28f858d17cd 0x33d64cc89651519 0x16245f889a31619 0x1ad450a851f0e6e) (w 0x2fc635987371606 0x2fc43598b0514b9 0x38c44d4bf1868e 0x2b045a386770cf2)) (q (w 0x1ac435289b3137a 0x270c39b8b031382 0x17aa581c34717e2 0x146c3dd45eb8e6e) (w 0x33de33587ba97e3 0x26cc2cb80e90215 0x11ac1848c8f0316 0x1d0c31e863f016e))) (q (q (w 0x2ccc455853d0a76 0x160c47e88ff1572 0x325c3b18c9899f3 0x14344a0890712ea) (w 0xe9c1d483a30b06 0x270467c85fb0efa 0x26e428685fb176e 0x1d8e14d89c3136a)) (q (w 0x283264bc5990e99 0x14443d94c998d6a 0x133c2474cf98a1e 0x21d40c686410952) (w 0x19ac3db80071016 0x47408d84070cce 0x202e2da85b30232 0x28fc28685fb1036))))) (q (q (q (q (w 0x33ee512893112d6 0x21e447e829b167e 0x33f647f88ab11f6 0x22ac67e873119f5) (w 0x23f447d88ff10f2 0x1ec1014cfb8536 0x15ac22c84550c6a 0x221c50a4cfd8ada)) (q (w 0x33f42b985971942 0x1cb415b82b90072 0x3a41918301060a 0x25ac4d0896d0a1a) (w 0xd045db8a251266 0x1df41d383a90746 0x28fc3988cb8910f 0x2edc51f4887910e))) (q (q (w 0x221e67d88870bf6 0x206c43c88ab1015 0xa6c47e88fb11fe 0x17ec286893512de) (w 0x1d3439383009017 0x27c419280e90b32 0x202c3be89430746 0x289c5208a5d0bf6)) (q (w 0x1acc3b1480b910e 0x221e14d8ce88ec7 0x2c0c1a387631015 0x202e0e68cb68ec7) (w 0xc442c1874311b6 0x290c2868bb714be 0x26a44e28a611452 0xd1c3b1893912e6)))) (q (q (q (w 0x213c48047639606 0x292c5db834692db 0x1d8c4dd888f0ec6 0x2ede2868ca68ec7) (w 0x271c64bc325192d 0x25144858bb71286 0x21ec27a4bb78bf6 0x109426787b31943)) (q (w 0x16cc31e841f084e 0x2ae443c88ab0a76 0x143447e88fb11fe 0x272a653c2a9054e) (w 0x165465cc53b084a 0xc9444f874d1572 0x329c3be834d0b6a 0x242c5db82a1138e))) (q (q (w 0x274428685fb128a 0x2d7439889cd13a6 0x26b44ed8ccb0e62 0xd1c581876313ba) (w 0xb5418f8b20868f 0x56c263830900be 0x141c2a5874d016e 0xdbc39880f50b16)) (q (w 0x10343f0474d84c2 0x1684263843300be 0x176407a854f0aa6 0x1d8e13085210e62) (w 0x2ab42e580a91295 0x308c3b1815b00be 0x1db4130852101ea 0x2a639885d90ee2)))))) (q (q (q (q (q (w 0x44c5a4896d06a5 0x263c4a38bcb063e 0x1cc42ec877106de 0x1d345318bec863f) (w 0x2a402b831f0a0e 0x17643b8876d04c2 0x1cc414d83410a42 0x17742ef8686863f)) (q (w 0x262c5d8450796ce 0x30842e34687923a 0x1a1a3a6c7710eda 0x9ac59246878e62) (w 0xc7e18f86868ec7 0xc7c4d580a91451 0x215c51340a98682 0x2ec2054c3470152))) (q (q (w 0x148407a831f92ee 0x2ec2343c7370bb2 0x1cdc2ec80f51346 0x3d634386b30a42) (w 0x19022ecc6b31369 0x3d46624687831a 0x1f863598a5c81eb 0x8ac1aa80990241)) (q (w 0x270a48ec801104a 0x50c1a947e18fc2 0x3c01c494785aa 0x5f41fa494b8026) (w 0x2a407a87e092db 0x2ec16a40a9868e 0x2ec207ac29b06e6 0x24244bb8a638e62)))) (q (q (q (w 0x2c0e285855c955b 0x206a18fc909063d 0x18fa338c50f0ce2 0x2eca590c6f5198e) (w 0xbca3e5c7310f96 0x198c34c4b5d82d6 0x1f2c5564b678872 0x2ece398874a955b)) (q (w 0x1dac54a825b07e1 0x2ede2c187428ed7 0x15245e5cb3b0c79 0x2fb631f818d1012) (w 0x30861a9876306a1 0x372611cbe713dd 0x1fd61798c6f0fea 0x1076287841d0a75))) (q (q (w 0x329e28880b90c25 0x1f943ea841d0f76 0x180c1d38cc58a92 0x2b643bc877b0c0a) (w 0x20c407a88d915aa 0x332e2c1874311b6 0x15243ea84270a85 0xea41d38bec99d3)) (q (w 0x22ac46c8ad50efa 0x236c41880f511c6 0x25d44a085830e86 0x33e421387d499f7) (w 0x236c56c86130a86 0xb446104cff8e86 0x212414d8ca719fe 0x1d0c46d883101ea))))) (q (q (q (q (w 0x18143018777038e 0x73c0e38ccb19f6 0x250448389750b62 0x1c8c34c42d18b06) (w 0x2eb4653c4531843 0x1b744de89b31997 0x26dc34886a50d62 0x32dc38d850b0a6e)) (q (w 0x22c441882d105ae 0x27042c1874311b6 0x25dc48389091282 0x3312168c29b12ea) (w 0x160c3a188db15b2 0x28546658a50996f 0x1a4435a86a90dba 0x1c6c28585371466))) (q (q (w 0xd7c419880b05ae 0x24c414d88fd11f6 0x26844b589a31266 0x332e35a8a14998b) (w 0x33ee074856b0b2e 0x114c67fc5970ad1 0x28cc29386a914a2 0x2d242fb86b5142a)) (q (w 0x34060e68cc50efa 0x35407482f313dd 0x199452884530ada 0x1d8416b85351106) (w 0x15cc47e88fb1066 0x15a42298cb29a07 0x2854681877d0bee 0x15cc53285810a4e)))) (q (q (q (w 0x734299829b1a02 0x245412d8bac9a03 0xfc418081970e4e 0x129c19180e907e6) (w 0x221c1b187d506de 0x268c499893101ea 0x149c67d4d039342 0x33ee2fb85ff1466)) (q (w 0x14c460a4d0593de 0x28cc21380db0a16 0xb5c68187d50172 0x24c414d80f5110e) (w 0x295a298c9ef1342 0x63431f4d038cce 0x13427a4d078176 0x21ec67486b50c7a))) (q (q (w 0x1a0440c4d098a92 0x8841aa46818a7e 0x143c28881210f76 0x342402583710d02) (w 0x1f94498829b1a0e 0x29dc40085491012 0x22ac42389a112d6 0x14c4417883515be)) (q (w 0x16c42a487e50ff2 0x73468289a112d6 0x14c619183f08443 0x2b943b98a950526) (w 0x1bb433a86d30932 0x1c0c37f8a5114ae 0x331468287790442 0x27bc4d18933039a)))))))) (q (q (q (q (q (q (q (w 0xae422582be8443 0xc042b68681856e 0x285419180e9106b 0x15cc53285810a4e) (w 0xe941d389ef0442 0x24cc68083a30752 0x72110c5330682 0x48435b88030fa6)) (q (w 0x9ac137820b06ae 0x224105426784ce 0xd5c27981a5003a 0x20040c681210c8a) (w 0x1f44404882b0faa 0x99c65b854914ee 0x1dec3be86050c06 0x2b5447088231092))) (q (q (w 0x2b2c47188ab11b2 0xb5c05c888701ea 0x160c3a188db1062 0x160c5f640898536) (w 0xb443598220834b 0x1dac5d64221955a 0x3a418087270e9a 0x17dc2ff8a330a4e)) (q (w 0x2ec2133c9a31266 0x24cc07483010e4e 0x109429f42d19346 0x1fe406d80b90852) (w 0x14fe3e187e510d2 0x19a429f84d10c79 0x15742ac88830cca 0x25ac1688a330a16)))) (q (q (q (w 0x23ec4f782671342 0x22ac47e8b791572 0x20d450a42d191fe 0x29942c0852701d2) (w 0x1d3649985330ae6 0x1dae4d189331761 0x256c36987670b89 0x7fc01b894b0942)) (q (w 0x199452b8a5103fa 0x157444988830cce 0x3a40708a330a16 0x2f0c18082ff01aa) (w 0x1dac39187250e4e 0xd041d182670e9a 0x268c49989ef0536 0x7f422d894a84cf))) (q (q (w 0x1dae24f86da8ecf 0x165c3e9c4530ad9 0x3a46658cb31057 0x3c45648358a4e) (w 0xef426688b292b7 0x27bc168853f0776 0x2ae44d0896b1346 0x23f440d86690cca)) (q (w 0x142c0358cc085a3 0xb440348cc080d7 0x157440d855900d6 0x2ae4498829b0a16) (w 0x1ae3be88fd16f2 0x33ec03588351465 0x444ad406b93de 0x15ac2b686210896))))) (q (q (q (q (w 0x3a450a83bb077a 0x29942c0874d0a4e 0x268c133806b0ae6 0xd04185831113de) (w 0x8841848aad0a66 0x26cc226889a80d7 0x26f435881fd0d32 0x157444988830cca)) (q (w 0x3844db85ff0a16 0xc0417f80d501d2 0xe8c18f87230e4e 0x99e2c183090536) (w 0x165c168c6b11365 0x26dc29380e90ad6 0x20aa18fc5f70bfe 0x31442ac453f81d2))) (q (q (w 0x26dc4adc50b106b 0x2ec439187250a7e 0x1a9435889bd1366 0xc7c3be88fd16f2) (w 0x27042c18c8f04ce 0x88403589771212 0x1f2c4e2406b955a 0x8864e286b314be)) (q (w 0x882133c50b146d 0x1ae054834700d6 0x32dc18281df0fbd 0x27c4301832301d2) (w 0xe941d38345034a 0xa6c04483a30752 0x2b5449a89a512de 0x3d447188ab11b2)))) (q (q (q (w 0x1d0c46d8831110e 0x142c51a871b0b06 0x14ec210801c8443 0xfc40d382810416) (w 0xa6c1b782211106 0xe8c470882315b2 0x32dc1d289f10646 0x180c2a487d50fa2)) (q (w 0x238c45580f5034a 0xe9c1d488d915aa 0x221c4b781cd0112 0x160c3a188db1062) (w 0x7341b18935134a 0x160c3a188db1062 0x69640588fa8113 0x15d42858cd50efa))) (q (q (w 0x25bc59f8a350bfe 0x27c20d3c935134a 0x1c9c1d183a519d6 0x10866318a348443) (w 0x22452e833d0a16 0x15723e5c5b11386 0x15d406a880b1126 0x27c451a83010bfe)) (q (w 0x25bc1d183a50442 0x8863938935134a 0x6962ba81a51691 0xbcc3be80d515ed) (w 0x10823efc83b11f6 0x69c3e58221034a 0xcf449a89a512de 0x16c44e1808914ba)))))) (q (q (q (q (q (w 0x229459e8ce88113 0x217c5ba8ad911fe 0x62c06a855d1126 0xea41d383f30602) (w 0x142c2ba85ff0746 0x7f4266894a834b 0x2ae45fa41a783fe 0x15d40d28b4911fa)) (q (w 0x2b3c3938b83146a 0xdbc1b98371059a 0xc2449a89a512de 0xc4452e830b13e2) (w 0x2cb20d2c9c30112 0x69c53b42218752 0x19a405c87b714a6 0x220c16c866b0cca))) (q (q (w 0x3542ae88931062 0xea41d382ff0602 0x26944b7829b0746 0x142c4d38935126e) (w 0x5ac4018120834f 0xd4c05d80b90f76 0xb642ae866b0cd2 0x20cc5bc881b1092)) (q (w 0x69c5a488fd11f6 0x7342ff85750a16 0x1c9c5c18bc3146a 0x27c452e81a519a6) (w 0x224184830b0622 0x24d44b7829b0b62 0x6d412040899386 0x143c28887b6834b)))) (q (q (q (w 0x1ac0448a60834f 0x223a035c3470152 0x26ec4cb892914c6 0x1ae1a3806b1496) (w 0x1ee2044c5ff1605 0x10743db40a98cd6 0x1ad456142cd8faa 0x26b465889d90e62)) (q (w 0x29da035c06b13b6 0x2f2a166c549059a 0xb3616683478c06 0xb3420ec3230e99) (w 0x2edc4b589a113de 0x2b2c16a81c30172 0xd041b180f5110e 0xea41d1829b06ea))) (q (q (w 0x20cc55c83a7074a 0x23a456a88ef1666 0x10863e288f31156 0x285422c86af14a1) (w 0x165c15b82b9057e 0x3a42b583010ae2 0x17dc2ff8a330a4e 0x6323dcc9330746)) (q (w 0x96440483a1027e 0x13541f983f70a92 0x18fc3bc863d0316 0x27bc3a687b909ab) (w 0xc24188896b1342 0x23cc56a88ab0842 0x1d541a087c511d2 0xe9c1d283a90746))))) (q (q (q (q (w 0x1d3658487c48843 0x14fc52247cb91b6 0x16143568527141e 0xc443e5874314d2) (w 0x14cc21089e91492 0x1aac4de4421874a 0x165c44d89b308b2 0x15c42b582b70572)) (q (w 0x26dc29380e90602 0x1354405c5f70bfe 0x2b5445587430612 0x23bc47488f31666) (w 0x27044d785830f8a 0x10844dd89751282 0xea41d187550682 0xb32210c3a7074a))) (q (q (w 0x237a411c959131a 0x1f14477888f9066 0x318c62d8a0a91c3 0x1bd40178220926f) (w 0x24dc2ff850b0aba 0x73435a82d90172 0x2de441983a50536 0x23cc455834711de)) (q (w 0x1f141ba88e915aa 0x1d4249bc8e10612 0xc2449b8a638ae6 0x73c166493791c2) (w 0x26da534cad5038e 0x29a4556c5751706 0xd8c07a82d50172 0x25d41d383a90536)))) (q (q (q (w 0xc52534c941120e 0xd1c561c5491086 0x2ab44a089750e7e 0x2b54455893714d2) (w 0x23a44798ab91066 0xea41ba87c511de 0x1c0a49bc3a7074a 0x1562534c60b16f6)) (q (w 0x182c58d4aad89ba 0x1ad462d8a0e95ef 0x24dc4dd89e9064a 0x108603583a50842) (w 0x26840e180b90599 0x3d444382d512d6 0xa6c1ba8bb706c6 0x23a456a8b331066))) (q (q (w 0x2ae45b788f31156 0x14f2166c7c511de 0x69a49bc5110172 0xb6429e8b1b8386) (w 0x24dc596c1210176 0x25ac4d08a771002 0xdd45b782cd0622 0x23bc4198ab90536)) (q (w 0x2e409042cd8f8a 0x2cf614d80f505aa 0x200459e830b1845 0x149c4b589a114ee) (w 0xb342b98a650b06 0x20cc29985b106ea 0x323a166c7c511de 0xb344e08bb7063e))))))) (q (q (q (q (q (w 0x17dc3e288ef1666 0x1eea18fc6030c0a 0x15ac33880e91292 0x149c2cc822b0fbe) (w 0x200c4028823104e 0x3d44438b3d0386 0x20cc2d8829b06c6 0x17dc3bd826b1692)) (q (w 0x2ae449b877d0c0a 0x2eb65c189589047 0x149c5e5c59917cd 0x29dc4028b2c97db) (w 0x2eb45f6898d0fb6 0xb62596c9370b62 0x4840e68bad8176 0x25244be87db100a))) (q (q (w 0xc2c49b85b1165a 0x2d24419829b1046 0x18142fb877b04d6 0x208e55c877d0c06) (w 0xb6429e819f034d 0x29dc40281210176 0x208c4ba89410fb6 0x2c242d88b6f126e)) (q (w 0x22ac47788331572 0xd44135835311e6 0x1dec1ba829b108e 0x2b543be86030c0a) (w 0x8aa0cfc7c511d2 0x201440d88270d8e 0xb5459e81c30a6a 0x20cc14d8363110e)))) (q (q (q (w 0xc243a841c384d6 0x16c41ba81c31047 0x2cf20e1c57311de 0x25043ed88051046) (w 0x67c2b981c312ea 0x9ac3028603063e 0xd4c1a8877b0efa 0x23a4419884715aa)) (q (w 0xa6c1ba87c511de 0x2b34417419f8b62 0x208e3a688fa8387 0x72409080b905b1) (w 0x6ac363822b0096 0x206c423835306a2 0xa6c47788e91066 0x1b440288290f8a))) (q (q (w 0xdd43bd8b290fb6 0x142c4118961132a 0x26ec2d88b83145a 0x223c42541c997d6) (w 0xa6c1ba826b06a2 0x8ac411877a8457 0x252c271870e904f 0x1c9c3ac8bc30dba)) (q (w 0x213c3a581fd11ea 0xd4433a86990d36 0x1c141358a47148a 0x24a414d83750e02) (w 0x291a443c265132e 0x1b74360821f0daa 0x2124331875906a2 0x23f447d881b1612))))) (w 0x28b428588870ef6 0xc2418589e91706 0xa6c1ba81c9104e 0xe4cbeb1376)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,963876983758012502),(14,17717329929),(19,954862087519248530),(21,121510263562434),(22,109962438246537),(26,106663500726409),(27,873787398286360708),(28,873790147803627652),(29,896322989347455108),(31,11953868503918762827842),(33,12080996517),(40,15089778950057228369924),(41,14832246886),(53,77380624410230995486212155),(54,14942214005766452543494),(58,873787398823231620),(59,873794545850138756),(60,932351786366419076),(64,106663500726417),(65,14967087249),(66,139100771770522),(68,103367843486943064869216278),(84,1769969080590188548),(89,16711917713),(94,1243022086335799314),(95,1243039678521843730),(105,1008921229322191048),(109,1252030385236402194),(110,1252047977422446610),(120,963870386419851410),(122,11363577187812761837597),(128,128657424294033),(160,10404224884494529945618),(167,116560313409685),(198,158331889238044),(207,2854800314803948557306805650748729084539789365),(210,837765199746654375),(211,14499523693536048365572),(214,128451984121095870547787811),(225,11400367093718708535338),(228,2854800314803705066879873076427439745941282846),(232,10773132750418941878306),(236,94569275629730),(237,98967590576290),(238,98967590600869),(245,10847144907794660253730),(256,819750800968704162),(257,1035923583082487970),(258,1035927981531660455),(259,1035927981531652258),(272,2576059157352649281102317875232774),(273,57491281268285435705404506314727538692),(277,309518559800501382992261144617),(307,1144031961552691283),(321,544983937114873861),(341,118779101842672837326028818),(351,3935257936545192331395960245731460),(358,1520403213519521276535093839324410177335434734418352390171),(360,109962438058024),(365,2892119),(380,73751227320066710067929236),(399,185596095366827992042336333615722432097178793009332251),(408,136901748498596),(410,140754199945385),(411,29622150964808873643917362),(419,14094897809208430493775),(429,188574767890526),(431,3449189),(433,11363464597822077575204),(494,116560783286356),(499,7969898764534040232086),(516,128451984265228652957433923),(519,972895729294246024),(526,337597330811771110036556115644056068628565),(528,348491351259709181028502026079850073645109),(532,12027736546106405347394),(537,112163609419970),(538,116561924366530),(539,116561924391109),(547,129208120066218),(558,963883583378350274),(559,1035941177416278210),(560,1035945575865442498),(571,1062968822561546416),(573,11275477113),(602,15680218895398507987012),(618,19184980848648198963642804562985370543365524902737062739968006),(634,1513254010252525640),(643,77380587606845080606998660),(654,123313754401981196552126482),(664,1153025970829451440),(671,1040449725517078711),(674,7969952807730373984392),(675,193134968324319695793813585926),(676,14351918195407746891782),(734,2097297),(748,116559507824724),(756,9335065932720770252932),(757,9445872505651926794372),(758,140754200207543),(777,4464508429339667660820),(780,1153058408234655928),(791,1144037465621479638),(793,9371954918370892693679),(803,127008827916433),(805,71335294236809355748401306),(810,139103120269438),(823,98531107105239230348541987),(824,1896074272699867186),(832,35727079643807514545075630806977110148),(835,106396097887574670346272796),(838,117571246064808974679588868),(846,8523251548799699968169),(868,1630371791967707210),(890,1585320401457315857),(897,1720444883556876367),(912,237501088940082),(934,229256563482677),(944,3449143),(945,18444864051511679574889418418651529222),(946,16980353169),(947,4685768992811240399326955795775620),(948,16979730558),(949,1058470171944542378),(965,1544788004810981408),(967,28413003779760660815593492),(985,14351864145614343290884),(986,1008921229187940551),(987,14499438098204019703812),(988,2765590522879503330151249660681346437591064617),(989,14647012050793696116740),(990,14794586003383372529668),(991,13960085613),(992,14794631044877875544068),(993,15089787958356128956422),(994,208915598368821),(995,8080624266071344644251),(996,12986944727089064632400),(997,207266330927157),(998,3547445),(999,140754200461525),(1001,8523368657784919367830),(1002,14315015698961427202052),(1003,517250301749835605489713145393023891324932),(1004,14610163604140780027908),(1005,14794640053176776130566),(1006,14942204997467551956996),(1007,8438017250203577189429330403844146),(1008,138555109474428),(1009,7969898764534040232084),(1010,14610172612439680614406),(1011,130869835760325128897200163),(1012,127243058301481241373081635),(1013,855787295441494176),(1015,3219733),(1016,3252501),(1018,3456766605433942619774236396823993001365864454),(1020,3252503),(1021,15705358435),(1022,3318039),(1023,3186971),(1024,3219739),(1027,3350811),(1029,36391470498054014850067611146588512296),(1032,3318049),(1033,126034132481866612198375459),(1034,15827792847988184399940),(1035,233103042428978),(1036,227055728476210),(1037,231453774987314),(1038,3219749),(1041,210564865810485),(1042,3219755),(1045,1040449725517078678),(1046,235302065684530),(1048,3416373),(1049,3449141),(1050,103371680990678046988755026),(1051,139104933019832),(1052,3383607),(1054,116561655160916),(1055,93997598262078939068661795),(1056,3547447),(1059,3383611),(1060,3416379),(1063,3547451),(1066,3187007),(1067,17181909205),(1069,981897980142665818),(1070,3383643),(1071,3514711),(1072,2711877),(1074,3187015),(1075,3252551),(1078,3449161),(1079,3187019),(1080,3219787),(1081,262466865186226009009524293660),(1083,3514715),(1084,3416411),(1089,229254751731762),(1092,8191322758108935610527),(1093,1531272257656758340),(1094,15772475590),(1096,16980582545),(1098,855787295105949856),(1099,873800593164091450),(1101,873790697559441448),(1102,1035934577795940454),(1104,873797294629208116),(1105,900826588974825544),(1109,3514721),(1110,1116999371088609400),(1112,3416421),(1113,9150512897751291920504),(1114,228706942304350),(1115,4605253625684767295239665535438140985753780228),(1116,3416427),(1118,3481963),(1121,1008912980031717472),(1122,274854729019061305799199555590),(1124,1135013769598091388),(1125,873798394140835894),(1126,954869784503271508),(1127,463922444504834121),(1128,15503909059),(1129,129207784521901),(1130,73751264213560905136619668),(1131,71032730835105008368394372),(1134,136905573867704),(1135,11363757331797856657449),(1136,562982392772861993),(1138,1121498024120860724),(1139,5030517959871622627934341807669302),(1141,14228742341),(1142,8523413682233099305092),(1147,70730351788226115544768659),(1148,9150593984536293089332),(1154,1062978719843754157),(1158,7932955736791659724947),(1160,9002984002601856041117),(1162,1117004869317918840),(1166,35901635328231150842732386880409452967549609410581),(1168,13423149193),(1170,4685954936513512489010),(1174,73751411801025943231070356),(1179,1531272257522278419),(1181,93696436758871651297673238),(1182,968384434159100025),(1183,15503769795),(1185,1720444882952609847),(1187,6369439205351388386427540016087069),(1189,62266099929281262238433412),(1191,1144042956669296749),(1193,65289927305004255789858948),(1195,8670987639222433071266),(1197,103371680990678046988755029),(1199,8670987639220419559556),(1201,71032730672943531717427332),(1203,881488270006118985874903957540),(1206,9445737372922416595103),(1208,1040455772025512099),(1225,21103076649220553042591711637287256068),(1231,1531277205727518793),(1329,140754199969881),(1330,1117015867253227609),(1331,1008923977697927257),(1332,38387195198408261932539974),(1333,1040440377856123049),(1334,972895731106496695),(1335,1040455772025462947),(1336,7969817691493806293128),(1337,129758144274627),(1338,3121461),(1339,14462598659850004201478),(1340,1582191371073917402547305542893572),(1341,3456755716564354659121853792878012350811127812),(1342,1008922878186094661),(1343,8523395679932775022793),(1344,1720444884026351671),(1345,104466155479194),(1346,200569863221943473470368251910),(1347,1541626551262151142884897198227460),(1348,1099002567986733239),(1349,14499483139698522718212),(1350,1582216129875072045039775274549252),(1351,68311356266199657768845475),(1352,71032730681954579262865540),(1353,905324691983769766),(1354,9335047917222749143172),(1355,13909268418326325510214),(1356,1099007517198532786),(1357,139649252049017),(1358,1544783056404627476),(1359,118760410325113),(1360,3481957),(1361,846779546229530778),(1362,8191345281055680061587),(1363,1531305792828514386),(1364,17114833118),(1365,16644186215),(1366,103367253177621907281428559),(1367,1630363545428901930),(1368,8486466160788374044817),(1369,17114800350),(1370,3121515),(1371,129206173786275),(1372,3449173),(1373,11363757331797856657444),(1374,140204713017525),(1375,1139490428438388791),(1376,1040449725718405270),(1377,2434082288313514355252555893833734),(1378,1040453574143418569),(1379,2039989),(1380,3137879),(1381,1387139475112869893),(1383,140754200461495),(1384,16980582583),(1385,1067476271016558792),(1386,3383679),(1387,3137913),(1388,3416405),(1389,102266795630643),(1390,3121505),(1391,3514709),(1392,1040432131384615062),(1393,210564597612600),(1394,1139522868595523716),(1395,15503581347),(1396,136905573990583),(1397,101166412513416),(1398,136900540416136),(1399,8670969634171383210138),(1400,1153024870847946912),(1401,9445746397715736633504),(1402,104465887043734),(1403,115465033918149040544563279),(1404,1720444883154198590),(1405,140200283381914),(1406,1153058410180829385),(1407,118211795796118),(1408,17181909173),(1409,12617996333166656921622),(1410,140754200223957),(1411,140204712902839),(1412,3416445),(1413,3121529),(1414,139102516281476),(1415,140754200461481),(1416,1058466323385409690),(1417,1531272257656758277),(1418,102816686727318),(1419,1153025970560901280),(1420,227057674731582),(1421,973046563614373936499181797380),(1422,4686017981960090533944),(1423,8265042157314450858024),(1424,7139648369266013083201284318920708),(1425,136903493492920),(1426,1825609996878532713806429142777862),(1427,855787295844245658),(1428,210015244378174),(1429,1103503968993730710),(1431,17181909236),(1432,227064117452862),(1433,3449209),(1434,8523395679932774949014),(1435,136905573990569),(1436,1153060609204248764),(1437,210015244394575),(1439,140754200461527),(1440,22885146684),(1441,927846537807249552),(1442,14130642861308324216864),(1443,127008761372873),(1444,1720444883154165822),(1445,127008761110697),(1446,1053942376752324662),(1447,3137917),(1448,3121493),(1449,15502958631),(1450,209465488818270),(1451,140200014946454),(1452,1139541008322789508),(1453,20737663036),(1454,93694038668630720082337819),(1455,1153060609204125877),(1456,8080529691030267969683),(1457,98959737905157),(1458,2892117),(1459,15502958663),(1460,8707921653169563066538),(1461,1558298803491758106),(1462,1098981125765111972),(1463,186922882998277),(1464,193137688850243785514731831302),(1465,136905573982392),(1466,3383639),(1467,136903627808951),(1468,3449175),(1469,14130629347210840129606),(1470,314467903397406381426747187262),(1471,1697905443735224388),(1472,17181909208),(1473,17181909207),(1474,14093884482798926389303),(1475,12986944727089064632352),(1476,8523224525002509672598),(1477,1013428674756788360),(1478,6789226075724801400982),(1479,73751411801025943633715363),(1480,6789190041979644567688),(1481,6789217066876279218312),(1482,1531290399598616581),(1483,1153025970829459625),(1484,127008761307337),(1485,9335151480773329436820),(1486,9445746397715199762592),(1487,140754602934455),(1488,140751381536944),(1489,140751381553328),(1490,1153024870512320663),(1491,8191322758109673889942),(1492,13423149159),(1493,15436677288),(1494,93090424327064095132254237),(1495,1153060609204125853),(1496,1139544860841345156),(1497,140754468937912),(1498,1720444884026662999),(1499,1693419986855043128),(1500,959367887847833757),(1501,126458199482454),(1502,71637488901824698408632452),(1503,127008761372879),(1504,855784546461098150),(1505,12282380447),(1506,8523224525002375504008),(1507,1040432131049070728),(1508,1153022671489073213),(1509,1121518367436062903),(1510,1121506819476553878),(1511,25703718972),(1512,25502392427),(1513,103366958029716727928602697),(1514,1153025970023956541),(1515,66498668621122410465992799),(1516,3088727),(1517,136354543116433),(1518,13422960761),(1519,15436226681),(1520,572025879535648862),(1521,7343049350197241128486661276581930),(1522,15436226633),(1523,999917878962176183),(1524,140204444467390),(1525,136354475606112),(1526,1121518367704539319),(1527,9298212969825319649452),(1528,119989245278008415965200388),(1529,101166076797049),(1530,1531272257656758292),(1531,140204444647640),(1532,1148557009576886460),(1533,208915598762044),(1534,127008760996003),(1535,579423041849166354041907200154),(1536,6937099128260968175037560423899218),(1537,9445872510600535040188),(1538,127006882062499),(1539,140751448432809),(1540,27985584253),(1541,126458064961609),(1542,140754602647727),(1543,981894675970039877),(1544,1040435979809480854),(1545,140754468700341),(1546,1531277205459083332),(1547,1157529020365422758),(1548,871613154393549479224541831200),(1549,8707827083075684679856),(1550,1720444882482815007),(1551,15495828025202067570717),(1552,16443564230),(1554,27203930129456923431575570),(1555,11585127268431583174682),(1556,8523251547150365376681),(1557,209465085984824),(1558,581900129783541974758851739780),(1559,126458065264724),(1560,38387010757986372278476850),(1561,129207784546506),(1562,129756131041456),(1563,4612231013361833705528),(1564,15101141168),(1565,981901272838471763),(1566,9150688572776543584436),(1567,136904298922168),(1568,140754200305848),(1569,8670825501939333480611),(1570,1720444883825385566),(1571,972891882211819689),(1572,127008761258179),(1573,129208120033446),(1574,581900129783541974758381977732),(1575,1004421478052601992),(1576,15503999047),(1577,855787295844130979),(1578,7416419872882147115156),(1579,1062978718233125037),(1580,12618469214426132832278),(1581,140754200109240),(1582,1153060609204256955),(1583,129208120172745),(1584,9445746380121671336093),(1585,140754200223928),(1586,3121495),(1587,17181548720),(1588,1720444883153960991),(1589,12618144953603694714950),(1590,1720444883153903647),(1591,11437481256048577101871),(1592,208915598319645),(1593,1153024871049330845),(1594,1153060608666992821),(1595,1067482314773233796),(1596,9445746397716005101728),(1597,963886874597425235),(1598,140754200305833),(1599,116561655308372),(1600,1153025970829394089),(1601,140754200109225),(1602,9445588753034933149851),(1603,140752455327920),(1604,25503309949),(1605,11437260581316170539046),(1606,1144037465285902431),(1607,819754099503210553),(1608,12617996334815991488534),(1609,1582156708752669828941468838002694),(1610,245135703529223352365711671300),(1611,1153058410180829367),(1612,119860189937705),(1613,8043744285420178628660),(1614,136354072313897),(1615,102265856663610),(1616,1747441190875791432),(1617,119858042708058),(1618,213307470626844),(1619,134705678311625),(1620,15532437765679690997798),(1621,139654621102206),(1622,126458199302230),(1623,117659019452502),(1624,98967321780276),(1626,1531272257522516045),(1628,102766074175569280813908020),(1629,1878054926186668085),(1630,136353669611561),(1631,1008922878186037335),(1633,252562438029986288850331385860),(1635,22971214034791723016781828),(1636,126455112474726),(1637,136352864600105),(1638,136351522816052),(1639,1153058410180812984),(1640,1153058410180812857),(1643,4683302148164747874172463977097869418901323780),(1644,10219838514597906743300),(1645,1153060609204248796),(1646,1932097572764844112),(1647,123875410563966681466545386598760192196612),(1648,855785096552529943),(1649,1153058410180837559),(1650,1697910392141578320),(1651,1589819052678332484),(1653,968378385838825650),(1654,118210252169394),(1655,12986944728738331992137),(1656,1878059874593038386),(1657,122060220833975),(1658,4665206772184756009858194104090628),(1659,14647160687173585387524),(1660,14351949740946371952644),(1662,345764107597655605203776659539195229126806),(1663,999917328870744262),(1665,136355146301539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457215,get4 s2457215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1834360c8230ef9 0x2fac0e48b83145a 0x67e0358421033e 0x2044036818d1831) (w 0x200a0e4c3b110b2 0x9a41aa812119ee 0x24dc285829b0392 0x2fd405d8c150802)) (q (w 0x59c31f41c98aea 0x15d40e481750843 0x18040b1863e8393 0x6ac3dd88030242) (w 0x2ec0e4835306a2 0x2fd449b881b0802 0x28dc2ba850b182a 0xc2c1888a5f1706))) (q (q (w 0x2de442388ab11c2 0x23bc47488f31572 0x25cc4d489c50f8a 0xdd40cf8a4d1272) (w 0x58e2d8829b00d6 0x180c59d818d0c85 0x726359896a833f 0x27e28b809f0ab9)) (q (w 0x2682200c6750d35 0x1b1c1aa48038d66 0x2fc04e80991036 0x1f6c53b87f3123a) (w 0x209e42b89548d8f 0x17dc2ff8cf31465 0x152c2058038910f 0xc1439382b70572)))) (q (q (q (w 0x223e074830115fe 0x23cc56a88ab09a9 0x1d5448ec7c511d2 0xc241d383a90746) (w 0x27bc44389a112d6 0x23841888a25074a 0x24a6035834102c6 0x9d414981fd0481)) (q (w 0x19d4388869b0daa 0x2942566c70314a2 0x295c22c8b2d8dfa 0xadc15c88d70072) (w 0x2bfc18283010e56 0x235e4998cf301d2 0x2fa59ec2930e31 0x1f6c36387f30006))) (q (q (w 0x295c3788acc8d8f 0xb62566c7790dfe 0x2b343638beb839a 0xa6c1a085db00be) (w 0x24cc1d383a90b62 0x20cc4d0896b1346 0xe944f788870ef2 0x129c0278311144a)) (q (w 0x2a2c5668a76809f 0x175c2ed805f0492 0x25ac4d189331262 0x4260cc8871342) (w 0x7f40fc89670ed6 0xbfc07088e7115a 0x106c2168bc30602 0x153c2a687230e4e))))) (q (q (q (q (w 0x28540e682d9016e 0x24cc4478a330af6 0x15cc29089ef1346 0xd040278c1883f3) (w 0x27bc51283a70752 0x1902027c311074a 0xb643b5c14709ea 0x2b343e18881039a)) (q (w 0x17c519804d0af6 0x175c2ed88d7009e 0x2b54455877903f2 0x23cc1af8833108e) (w 0x24a43e288ef11d2 0x25ac4d089ef110e 0xdd451289331346 0xe941d483a30536))) (q (q (w 0x23841888309074e 0x13e035834102c6 0x223e545834714ed 0x25e04b85170ab9) (w 0xe8c3aa83411239 0x209c473c3a70752 0x286c53185ff1312 0x247647083091706)) (q (w 0x1d4a494c73319a1 0x24a448e47538ae6 0x58c03588e1009e 0x24763e58742809f) (w 0x3a457f86810601 0x1a0658f857d136e 0x24241a08323123a 0xe944d783a3123b)))) (q (q (q (w 0x17fc67989b69253 0x28c06d49678bee 0x239a06dc5610ab2 0x26bc4b3894112ea) (w 0xc2434089b5074a 0x26d41d183411252 0x1a061d289af1212 0x239e47988ab0c7d)) (q (w 0x1a04566c5ed1381 0xe9402789b5135e 0x2fa027c16300d6 0x211c4a3468199b2) (w 0x31c447788e91066 0x286c4118b48928f 0x309257fccbd1706 0xd4c3be80990c0a))) (q (q (w 0x20cc4238ad505aa 0xdd43e288ef11d2 0x243a60cc5b10536 0xdd44a3490f8506) (w 0x306660c89478536 0x333a443c88713dd 0x22b2611c8870e66 0x308c36048ad8022)) (q (w 0x3064184830b0622 0x2643b14aff95fe 0xb541a983510ef6 0x23a4419884715aa) (w 0x181430187c511de 0x25044ba829b06ea 0x323a3b1c6c1128e 0x18644e0494792ce)))))) (q (q (q (q (q (w 0xc242ff89b7128e 0x259e008889a8c33 0x26d43b186190d81 0x16c4035804f15fe) (w 0x17b4524404f82c6 0xe944f48a1f0d66 0x8ac0b78b248c33 0x1df459481430132)) (q (w 0x2b5416a83530ef6 0x23bc4748833108e 0x258414d83750f8a 0x215c524416f932a) (w 0x287c30c816f0622 0x16c4035804f1376 0x10f4238404f82c6 0x215c514416f89e2))) (q (q (w 0x13c4e286b314be 0x17b452f404f82c6 0x58e185831113e6 0x8ae26d840714f1) (w 0x329230cc5fb0d81 0xd1c31f8549028e 0x23d43e247638dea 0x23840354aff8f9a)) (q (w 0x2edc48e89b4964b 0x68c115491d9376 0x143405c881b0b66 0x68c2f689b48347) (w 0xb543bc891d1382 0x2ccc42e8ad506c6 0x23bc47489af1066 0xe8c1d483a5074e)))) (q (q (q (w 0x26e42fd86190f8a 0x26ec4ba89071282 0xa6c0358375164a 0x12a432041a3809e) (w 0x21d4407848f031a 0x101c08c87c30fb6 0x16d43bc84db0d8a 0x217456a88ab0b66)) (q (w 0x23bc47488f31036 0x268428685fb0f8a 0xa6c5128a3f12d6 0x2caa115c3a70752) (w 0x323464b859901d2 0x1c9c67543638bee 0x15d46718a2b164b 0x279c1b184d50ae6))) (q (q (w 0x2cae4ae8991143a 0x18fc31e84af10e5 0x46453188738a76 0x16d426d86c5080e) (w 0xa6c286881b0b66 0x30662fd8ab90752 0x26244aa8a6309a9 0x2cac2fd87791832)) (q (w 0x23cc42e8ad51156 0x8ac3e288ef11d2 0xea41d183410eaa 0x33f415f4b2b874e) (w 0xc1418082b70572 0x158a15fc51f01d2 0x8843db88670cde 0x101c08e8a770fca))))) (q (q (q (q (w 0x206c2d985b509b6 0xafc51985130af6 0x22ac3bc84d50ae6 0x23cc5bc885d15aa) (w 0x27bc3e288ef11d2 0x24c4499896b1342 0xa6c1a08755147e 0x308c1d383a90746)) (q (w 0xc44035804f1656 0x19be0d183090616 0x1d541a086f509a9 0x2b541d383a90746) (w 0x1f1447988ab11d2 0x19bc39988270ea6 0x1ac59585331846 0xc441858309009e))) (q (q (w 0x47464a466f8346 0x16cc2da877909b6 0x23a440d885d15aa 0x287c28687c511de) (w 0x27a452485ed06c6 0x258449389951472 0x1ac1d483a70cde 0xc44185804f0536)) (q (w 0xd8c36045ed8346 0x18644f38a3f0cdf 0x27a43378a488d83 0xc2c18885ed0d82) (w 0x17b60d1804f00d6 0x135426d85831585 0x1de4184850d0b66 0xafc4db466f8bf6)))) (q (q (q (w 0xc2426a85730afa 0x17ec4a0890912ea 0x26d456689bb1372 0x217456a88ab0cde) (w 0xe9c47488f3135e 0x1f141d183a9074a 0x25d44a089b90c32 0x1d540d185ed1376)) (q (w 0x68e027834100d6 0x202443986730f65 0x18fc31e818d099e 0x2c9451b45ed880e) (w 0x17b42b9857519c6 0x16d408c811d0236 0x27cc52f83630b66 0xc2418583111036))) (q (q (w 0x293414d88e10a1a 0x2ae452189731272 0x22ac474885d11de 0x2712337c7c511e6) (w 0x58e514816311c2 0x19be4e283a30cde 0xd8c2d98a630bd9 0xc4440d89f314be)) (q (w 0x238428683090616 0x25cc49c8a4d0536 0x21744778ab91486 0x1f1447988ab11d2) (w 0x46408e811b02c6 0x23a4423866f06a6 0x68c4e28a430f8a 0x1ac1ba829b009e))))))) (q (q (q (q (q (q (w 0x29dc3748a8a809f 0x251448583a9074e 0x317c4ea416392f2 0x272c53b87050347) (w 0x1b7c35a8a8b13ae 0x25e44a2890b0dd2 0x1dec3be89cf0c0a 0xddc1bc81631692)) (q (w 0x22ac3ad8757068e 0x23644718b0915aa 0x274c5db858311b6 0x25c26e822082c7) (w 0x2fd42ae8559176a 0x229455c8b7915aa 0x15d4285863f1152 0x25145c189cf0bfe))) (q (q (w 0xfcc0c583a512f2 0xc941d1875b06de 0x1352110c3a5138e 0x2e0c4e785ff0aea) (w 0x22ac1928979128a 0x88447488f315aa 0xe941d389c70443 0x1d541a083a30752)) (q (w 0x203c0b2818c86c7 0x157431f84b30f82 0x2ae45bc88ab182a 0x142c5a488fd11fe) (w 0x242c5c189cf0bfe 0xddc3ab836312f2 0xcf4531875b06f2 0x4c00888a089ab)))) (q (q (q (w 0x27622f6c97b001e 0x274c4d6816309aa 0x271c15087de89ab 0x17dc2938bed0b32) (w 0x2b545a4877d139e 0xd8c26a88e91612 0x274c4d6816313b2 0xd8e25b80d282c7)) (q (w 0xe8c1d483a70441 0x2fb2110c7550682 0x2d243be89cf0bee 0x1ba4545884489ab) (w 0x1d5c1bb83790626 0x135447d8b090eb6 0x25e448582eb0442 0x318c4e7422193b2))) (q (q (w 0xe944ec83091692 0x274c6588221138e 0x364663431382c6 0x30542ae863f0966) (w 0x273c2ff85750a16 0x1d5c1bb837918c6 0x2de458488ab0eb6 0x23f447d88ff1572)) (q (w 0x242c11089c70626 0x58c18489d312f2 0x17b20b1ccb113b2 0xa340c88a77099a) (w 0xde41f983f11516 0x1d6c12686e906de 0x25e44a2890b0eae 0x325440d4221864a))))) (q (q (q (q (w 0x16cc08e834d09b6 0x23bc474885d0b6a 0xea41d382210627 0x1df43bc89c70746) (w 0x25e44a2890b1286 0x274428689d30bf6 0x123c26786868443 0x21d440784070d7e)) (q (w 0xd2402887c11036 0x93425683790236 0x1d5c3ad85b50b66 0x23fc58488791156) (w 0x276411088fd11f6 0x27442fd850d0d66 0x242c4e989ad02c6 0x1bac3ac416392f2))) (q (q (w 0xddc2588a8c8443 0x1d6c3ab863d068e 0x133e3be83a70752 0x24ea26ac04f1999) (w 0xe9c53b466f8542 0x215c26a46878752 0x1ac4ee8163139a 0x1e9c52e404f809e)) (q (w 0x58e2c1841c80d7 0x26bc1d183231015 0x22ac37a441d874a 0x1acc4dd44d591c6) (w 0x135626a87428d83 0x1d4e0c687db101d 0x1a6a15fc58d057d 0x60c2e5480b83fe)))) (q (q (q (w 0x219e3d3804e904f 0x219c439c6b31385 0x16d2035c04f00d6 0x19f439748678232) (w 0x24ee3e58bb69273 0x26f447786971951 0x2f9c56287c5135e 0x1f2c3a18573163e)) (q (w 0x1dec3be89b70bee 0x26d429089291692 0x2ccc48e47cb9276 0x250c1d188ef135e) (w 0x26e42fd86190f8a 0x1f2e03586b30f96 0x2c2455d868b0eb1 0x1f2c47e88fb1066))) (q (q (w 0x13d23e5c06b06ea 0x21ec0c6804d0d62 0x18f431f85491012 0x1df41d383a9068e) (w 0x23cc4558741123b 0x251c4a089750f8a 0x1f2c03588230622 0xd44135831e9253)) (q (w 0x26e420e877b06a6 0x2b54455891d0bf6 0x1f1447488f3108e 0x250449489b50b06) (w 0xa6c3e5831112ea 0xc7e360806b06ea 0x2faa20ec8e11381 0xea44b5829b0ec6)))))) (q (q (q (q (q (w 0x1b523e5c77d074e 0x19d463b83ef04a6 0x19045288a570316 0x24cc59d87030dfe) (w 0x1de43be83a31346 0x1343b5491d8526 0x24742a486c710f6 0x9242bd81cd05b2)) (q (w 0x176c46b89151466 0x22ac3e581f90bae 0x23cc1af8833108e 0xe9c3e288ef11d2) (w 0x1df43bc83a30752 0x26844b583750536 0x221c29989ef0612 0x1ac20e830b1492))) (q (q (w 0x208c2d8831f1382 0x144c18941f980d6 0xafc56a8a330ef2 0xe8c1d483a711d2) (w 0x7e451f86190f8a 0x24c45248341110e 0xc244d0896b1266 0x1ac20e830b13de)) (q (w 0x1a1a0fcc31f1382 0xd1c16c853d1636 0xe9c3dc81630ec6 0xa6c1a083a30752) (w 0x26844b589311492 0x181413582cc82c7 0xd4c1a88b290bee 0xa6c0b1877d0ef6)))) (q (q (q (w 0x23bc4198ab906ea 0x22ac4748ad5108e 0x58e52487c511e6 0x58c51f822b0c31) (w 0xc2c4f781f9144a 0x2704524841d0612 0x1712035c06b063e 0x1eb40354163904e)) (q (w 0x1ccc574406b809e 0xcf459141f98b4a 0x9ae19588dc8457 0x1d3a15fc50b0ab1) (w 0xcf4166c7330b4a 0x1f1456e863c8627 0x107628a8558863f 0x1a1e28f85211919))) (q (q (w 0x1072363ca7505a9 0x143429d443b8876 0x1dae28685b28ec7 0x271435987ad14bd) (w 0x27423dcc04f00d6 0x1ee466647cb8bf6 0x103425c84328f73 0x12e60f28c8a881b)) (q (w 0x1d6a413cadd0ead 0x1ad44d6437986f2 0x272a46ec9cb11af 0x1eb43dc49158d6a) (w 0x163c53f404f809e 0xa6c1b98bac8f73 0x24a60288880923b 0x24ee019802f0abd))))) (q (q (q (q (w 0x197a4a3c7250ad1 0x19824bdc08f0126 0x25ec04780930106 0x66c19183f28107) (w 0x298e333881a92f7 0x29fe53b80a91031 0x26d2561c7af1701 0x1e843a44acd8a16)) (q (w 0x196a56ec5ab0e62 0x2b7c4164ae98336 0x23d642788f49637 0x2c7e474885d0b65) (w 0x215a591c325187d 0x2f643a14b258f5e 0x2c0a595c50b0aba 0x14342da4bad8af2))) (q (q (w 0x2fae281866097b3 0x198408885050059 0x9641d0815f02b6 0xb60cd832307ee) (w 0x1e944bdc97b13dd 0x140c0cd866097db 0x1e945f68ae50bce 0x1acc49989a314ba)) (q (w 0x2fb61d283a3009e 0x306635985a91995 0x2c8a5f6c04f17da 0x2b744f88b238b56) (w 0x2fb61d2804f17da 0xe941d186b312f5 0x1c0a4bdc04f0f62 0xb44f74c238c12)))) (q (q (q (w 0xe941d180830d66 0x2fb43aa897b0f62 0xda016c04f0682 0xb24bdc0110026) (w 0x255a016c04f1832 0x10423f49578e56 0x7dc194821897db 0xbcc13682f49833)) (q (w 0x19ac14e8882984b 0x8861bd8220987f 0x17340af84bb00bd 0x230a631c7250b8e) (w 0x230e4cb8011001e 0xfa62ec72718b9 0x94c1b64c958956 0x54c1b54c9786ce))) (q (q (w 0x32a635489c4994b 0x1c82659c40b08c1 0x111453c4cb79082 0x16437d4cbd8886) (w 0x62c31f4cc180b6 0x332e40c88e8998b 0x3336213841f150d 0x1a8a5f4c3b917d1)) (q (w 0x1bb436942fb85f6 0x33462d58748999f 0x334e334866b0f65 0x2aa266ac2950439) (w 0xa466a4cd98c3a 0xefc3c14025804a 0x220c342853a8053 0x1acc44d468595b2)))))))) (q (q (q (q (q (q (q (w 0x2c24342875699ab 0x338e11e86d48d0b 0x33a61d58c6f0ef5 0xc12679c1cf05a5) (w 0x9fa67bc1f30776 0x33ee0fa827f8512 0x222a67ec14b17e9 0xea46344d01895e)) (q (w 0x34161c0836498d3 0xdfa683c81911b1 0x1d7a428c7c110a2 0x3642ae475f8dba) (w 0x108630084209a13 0x1232585cb0b176d 0x16ac561448d87fe 0x342e33283369587))) (q (q (w 0x2e5a686c5790e85 0xce40124b978f4e 0xe8c08983669a1f 0x34462fd877d0b6a) (w 0x1df2689c68305ad 0x5ce1d682f302e6 0x335268ac6ff0a91 0x3400580091a1e)) (q (w 0x2e100869a8013 0x1d42006c2790d35 0xcf42d68cd58f5a 0x1ad401289089a1f) (w 0x24cc19e8d0f1232 0xcf45d940098012 0x107c3dd40258f46 0x246611e86da9213)))) (q (q (q (w 0xdb2499c78d0f09 0x7d43504bb3847a 0x3466286853c9a2f 0x346e20f80bd0a81) (w 0x134e32284d309e9 0x347615285111105 0x2c5268fc79b0051 0x1df2690c32301d2)) (q (w 0x157a0b3c16702d2 0x127c36941698a16 0x20de39888368abf 0x348e28985f90ab9) (w 0x1c3a692c6070ef9 0x181c2ae4d2789fa 0x34ae37e877a9a53 0x1c0a694c5131a51))) (q (q (w 0x117c2b84d2d8c16 0x144c2fc85589a5f 0x1e343c14d31887e 0x34d633a8ce29a67) (w 0xc1257fcaff1575 0xa7416b4d378642 0xecc34e4d39838e 0x7145434d3b8642)) (q (w 0x17fc31e41c58396 0x2a1e0ec82e08397 0x178e2f187a50ed9 0x10ca69ec6070ef1) (w 0x54c1b44d3f898e 0x245484d4182be 0x17e004805e9523 0x2ec254ac0091529))))) (q (q (q (q (w 0x245724bb18012 0x2c360048b0c95cb 0x2ef25acc00916b1 0x2463b4bbd8012) (w 0x30b60048c2c98ef 0x23b22f4c0090bd1 0x2401d48ed8012 0x254e00489528077)) (q (w 0x1e201cc0090071 0x2401b40798012 0x1d60048074806f 0x1da4afc00912bd) (w 0x2462640778012 0x258e0048962989b 0x1d9a4a5c0091295 0x2428347678012))) (q (q (w 0x17ae00485ea8a0f 0x318a4bdc00912f5 0xff420e40098012 0x28bc25c89f887fb) (w 0x12e614c8d0a883b 0x1a6422681fd0075 0x1ec43304c638d36 0x1cec1714d0b8a0a)) (q (w 0x1c9c16f4d43819e 0x104c34c42df85d2 0xac447682af12ae 0x1c62174c2b30cea) (w 0x2c3a4abc7a7052a 0xf043c14d458f2e 0x1e126a4c7911a8f 0x35363168d4b8786)))) (q (q (q (w 0x16cc1a686c51035 0x23a442e88ef0b6a 0x13c40a48a8c9a9f 0x13c6677863d0c7e) (w 0xdec1d788550fa9 0x7d434d485586ea 0x47c15388829aa3 0x29dc40287bb0152)) (q (w 0x50c13887db0fca 0x1df426d816d0132 0x1f6e43c85b317b2 0x24fc07186790071) (w 0x114c5608b470d42 0x2fc628c8bf09aa7 0x3556264815f00bd 0x19f412f8a8f1859))) (q (q (w 0xe241c5805e951f 0xe2e11f86d88713 0x1d2a36cc2af06c9 0xa543884d578652) (w 0x120465984829ab3 0x1cec067854e9967 0x86c18889769ab7 0x33c04081fd0bda)) (q (w 0x43c08880a701e2 0x1c403780730612 0x3576048808f011a 0x17dc2ff8659132d) (w 0x25da6afc093011e 0x17b416b81cd0672 0x42408780b7019e 0x234038806f00e6)))))) (q (q (q (q (q (w 0x158438f80d5011e 0x23644188b750ab2 0x10d46ae874311b6 0x120424184390816) (w 0x155c049808d00ae 0x1a940298d5f1336 0x14c685406f97ba 0x15f42bf8997130e)) (q (w 0x14e04786a500de 0x802037c4391119 0x104469f407198a6 0x34fe20884328213) (w 0x2f5a6aec7230e91 0x104421a4bd78e52 0x15c33a8bee9abf 0x24c0488d6180aa))) (q (q (w 0x1e7c241898717ca 0x23402b85331abe 0x2fba5f2cd5d0126 0x15406180810cfa) (w 0x1e7c2a780930122 0x262c2a584111aba 0x15c39480b317ca 0x105c23e40818e46)) (q (w 0x22445f740b39562 0x24c048805500ae 0x165405944178cea 0x105c4cd86a7130e) (w 0x24c04680571abe 0x105c4cd40b38102 0x2cc2d089870d4e 0x21f427a40818102)))) (q (q (q (w 0x105e49484f48167 0x2044d1867517bd 0x21f619083008b43 0x2443528d611335) (w 0x1d5404089a30126 0x24a609a836a9123 0x402555c0811555 0x1ca42a9854b0b42)) (q (w 0x1c8c44889a70eca 0x152c2d18d3e8a97 0x14c3b445a180ae 0x2044d18891134e) (w 0x24f424040538b42 0x24c0468053131e 0x152c69f80811346 0x304a029c5a100ae))) (q (q (w 0x3844bf454b8f4e 0x2341848abf020e 0x269c04089a3011e 0x2aac4cd86471122) (w 0x38c595898e8b43 0x262c04089a301aa 0x2aac4cd864700a6 0x16bc2858c008c8f)) (q (w 0x262c049808d131e 0x2dd402b80531abe 0x16842b9874311b2 0x2aac4cd86750202) (w 0x2f723b4c0811346 0x268c39487691056 0x4042d086470102 0x15cc555899b0cea))))) (q (q (q (q (w 0x2443d287168203 0x168644889a70126 0x4042fb8bd70ca9 0x269c3b285a1132e) (w 0x19d433b84a51122 0x15c0398aab1336 0x268c02b8d5f153e 0x25da029c0530102)) (q (w 0x14bc55240579696 0x2dd456a8af680e7 0x40626f8aac8103 0x1b4a26fc3211851) (w 0x16cc3ab84850dba 0x20e3d880828b43 0x20e04185ab17b5 0x1df4323c1710ab9))) (q (q (w 0x144c3038bd28cab 0x2246209845e8ed3 0x87410d81af03b5 0x8740d7821a927b) (w 0x762046c091011a 0x15d4044498b835e 0x23604681da8113 0x15e02986b300ad)) (q (w 0x142c2ac8c650ead 0x1eb438b4a9f8bfe 0x152a048c0930122 0x2d1c4cd40938eca) (w 0x263c35886a5130e 0x260c0298b850ecb 0x20c4cb80911346 0x1a9402b899a9307)))) (q (q (q (w 0x260c4bf80911346 0xe8c5a4876480af 0x268c041899700a6 0x1fac23d40538122) (w 0x23c02b838100a6 0x23ea029c0911346 0x24c4d380531812 0xce40468bf280a7)) (q (w 0x268c02a86b312ee 0xbd2029c0530122 0xee43c140558532 0x1f8a041c79b00af) (w 0x23619985a3019e 0x26aa047c1ef05fd 0x14e2de80530f36 0x762048c23f0da9))) (q (q (w 0x1e5c42b40938362 0x6de0db820088f7 0xb922dec3750eb1 0x25de06787658666) (w 0x1d5a4bfc6030e05 0x5c09b49839616 0x3a418e8302930f 0x2b245a4498f855a)) (q (w 0xf2417f49978ac2 0x17ec31e499b856a 0x269e1d28c8a9347 0x26ae18c83bf05fd) (w 0x1dc2552c5fd0ab1 0x444a54aab870e 0x2ab60298b429297 0x2ac64f8873113dd))))))) (q (q (q (q (q (q (w 0x3c009801111d9 0x2bde5cc8abf80a6 0x2acc585c4eb0d31 0x4c44e4b2b8e46) (w 0x2d0e0298011001e 0x2f5e23f84e30905 0x22425edc41b08f1 0x9e40d2489189ce)) (q (w 0x2f761ff8c94834b 0xe2a5efc32119ed 0x19e44b8438b8cfa 0x100e2018cc292e3) (w 0x33d20b7c57b02dd 0x21c3a94be59256 0x1ae3ba806a8ea7 0x7125f7c0331979))) (q (q (w 0x82401640218042 0x7161be8854805b 0x1aa42ac2b91219 0xb04016406b8582) (w 0x2436029894a805b 0x11fa4a5c0410439 0x1d1c1814bf38836 0x4c007895312f6)) (q (w 0xf441e78aad0022 0x1d1e02987270e4a 0x11fc24084bf0869 0x2322604c4611803) (w 0x14c0088013001e 0x31963ca87829193 0x18740c483c11191 0x1a9c50b4c958e62)))) (q (q (q (w 0x319464a8780997b 0x320c4e14c658f2a 0x25bc49a8a7b0616 0x1e0249ac299134a) (w 0x24d450b4a7b8c56 0x12e446788410886 0x28d428585750e42 0xf0446484cd0c56)) (q (w 0xe8c33285f70312 0xf0c46444438532 0x289c22187809193 0x292c1df8ab10e66) (w 0x1cd439889db0e7e 0x1cc46328a530f06 0x1c8c11e8c2c8887 0x15aa49ac0530e4e))) (q (q (w 0x13142fa4ab181ce 0x23ac2e685c502a6 0x110e3c98442985b 0x3196029800f12f5) (w 0x1642fa4c9581ce 0x17140a981369987 0x26c267ac7250b9a 0x332c3ab4cf7839a)) (q (w 0x1f226afc50b1abb 0x114c4a347c98aea 0x358e25d84a49ac3 0x17fc6b2cab313b9) (w 0x217c21c85590bee 0x27344e785750a16 0x271a6b3c7350e66 0x35746b4c9c90542))))) (q (q (q (q (w 0x35b61508d5c9ad7 0x27526b7c6a71395 0xcf466a4d718d4e 0x6fa6bac5a71ae7) (w 0x35de393872303f6 0x16cc13884db1189 0x2b5442e877d0ef2 0xd9c12781a49af3)) (q (w 0x1b741b787110daa 0x35e447487570eb6 0x35ee39387230d72 0xbbc472c8e50ea1) (w 0x15642b1877d0ae6 0x23bc4748b7915aa 0x199c36f8bd11aba 0x6240c18d7b13ae))) (q (q (w 0x25144e8863902c2 0x2734285855712f2 0x276c3ba85f70e66 0x24526bdc7350e62) (w 0x9d44d687170a0a 0x35ec30a85ed1aa2 0x1a6c34c843909d6 0x1cd439186930f56)) (q (w 0x35ee2828d6e922b 0x35541a683671391 0x2174330877d0b6a 0x272c47485a715aa) (w 0x274446787571aba 0x1c9c0be86150306 0x96c36e86650a16 0x276c3d58d7b0e2e)))) (q (q (q (w 0x17dc48a89d50e62 0x14c39a8733139a 0x35fe35489ac9afb 0x169c24087510426) (w 0x1eac27588cf1396 0x35f2109c5f71af6 0x1c3c10985ed0312 0x27346bd8717051a)) (q (w 0x24544ea87ab0e66 0xf042f642138e6a 0x187430f8783122b 0x1cd410989dd0f2a) (w 0x1b7436a89d68427 0x23ec584875717a2 0x1c8c1d1827b0efa 0x35ee39a873113b6))) (q (q (w 0x275c36a82730e21 0x1c8c3ab8bd10dba 0x35f639a873113b6 0xd3408e80a91ab9) (w 0x24d436989c90dba 0x276c48589450e46 0xdb2054c7350e62 0x353c4ea89c9001a)) (q (w 0x29dc05489d70dfa 0x136c242811302da 0x1df43bc85b30b6a 0x35f44748ad510ba) (w 0x251439387231af6 0x2a6132873512f2 0x10e44e382ef0ac5 0x275434d869903fe)))))) (q (q (q (q (q (w 0x2b543be87790dfa 0x357447788e916f2 0x1c8c33386df17a2 0x276c39989cd0a16) (w 0x2a421a6c7350e62 0x9d41f883f702ae 0x271c19282ff04f2 0x272439387231286)) (q (w 0x2a460298735126a 0x1b746a7c28d0e21 0x2a4447d8b090eae 0x276c6bd834d13ae) (w 0x1da1a6c7350e62 0x4b409a805f151e 0x2a3e02984a10932 0x84c3c0834d13b9))) (q (q (w 0x1a646b8434d8e6a 0x141425289cb0826 0x1c8c13a871718ce 0x1d5a6bdc73500fe) (w 0x1b2445e8d8191e2 0x35ec34d89d50dfa 0x84c3c089dd0e46 0x1cc44ed89d70dbe)) (q (w 0x8a26bdc4850e6a 0x1b2c3bd81a90696 0x9841b28d688353 0x1a6c388827903fe) (w 0xa1c0d486fd13aa 0x23a412488bd15aa 0x2f446ae805f11e2 0x171441285d50ba2)))) (q (q (q (w 0x181c30689d114ee 0x1c8c132834d0c16 0x25e44a287270e4a 0x199c39989cd0a16) (w 0x277439889db0dbe 0x14c10987350f06 0x14ec2b988e48697 0xaa415387b7083e)) (q (w 0x142c48589450542 0x2fd42bb89ca8553 0x1c8c04a809b18c6 0x2563998735139a) (w 0x120c3a881030cbd 0x106c4e585a70a0a 0xaac0d086910d6a 0x271c5a589ad012a))) (q (q (w 0x2ae4154835f0e46 0x142c6ae8bd111de 0x1cc44ed86670dbe 0x1e044ee86fd13aa) (w 0x1cd439989cd0426 0x11440998010812b 0x8244e585cd0402 0x122c0e8857713a2)) (q (w 0x1b34348853b090a 0xa8c3db8229083e 0x272404a82eb054a 0x1c9440e88250552) (w 0x1a64380890b128a 0x277437e89d50d36 0x357439182130f02 0x1b7c39989cd0a16))))) (q (q (q (q (w 0x23bc55c835f0cce 0x276c5e888f1117a 0x68602987350e62 0x18343be81710ac5) (w 0x12c68d87b683a3 0x2540d082a50546 0x2de40e88a770fde 0x2f446ae88ef1572)) (q (w 0x142c4bc890b128a 0x1b7c3338733139a 0x1bfc380873113b6 0x275439186990872) (w 0x84c3c089dd0dfa 0x2ab434d404b8e6a 0x9f46bd834a812b 0x1bf402589d50d36))) (q (q (w 0x84c3c089dd0e46 0x17a025c6b90e6a 0x17542e881a90492 0x274453b85c5104a) (w 0x181c306848504d2 0x1dec36486cb0c16 0x23c445e804b0ef2 0x25143928bd11aba)) (q (w 0x1ccc4e6850b12f2 0x199c109878113ba 0x1cd439889db0dbe 0x2c243ab404b80a6) (w 0x12c0d4c8fb0343 0x1cd439889db0dbe 0x74634c89d48097 0x228411d8a8f0da9)))) (q (q (q (w 0x1c8c24f84a10bda 0x8a609a81330e4e 0x9a60d7827f03b9 0x35dc0f68d7f13a9) (w 0x1c9c3918269037e 0x3592134c2390e6a 0x1c8c0e889d70dfa 0x13ac55641d18e6a)) (q (w 0x624391869b0d32 0xaa62ba8a9e84ff 0x1cd4109861b139d 0xd2e5aa8bd08557) (w 0x182e44188fb0efd 0xd2c4ed47ef874a 0x20762fb87350e62 0xaac4e786170bd9))) (q (q (w 0x2742155c7350426 0x2d1c31289cb133e 0x23bc4798ab91ace 0xaac2f689d30eae) (w 0x276c36f8733139a 0x1c8c34c84eb0e62 0x1cd440e86fd13aa 0x22845b089c8904b)) (q (w 0x18dc31a8459009e 0x239627587350e4e 0x183c4e8850d0151 0x239410987ab139e) (w 0x1ec6a88ae704f2 0x1a6c34c827f104a 0x17dc40e86fd13aa 0x277439989cd0e46))))))))) (q (q (q (q (q (q (q (q (w 0x2d1c46e40a98e6a 0x207639a87231aa2 0x1c5c38782871779 0x272c282865700a6) (w 0x164440e89d50d4e 0x2a435c804b139e 0x9a240ec7350f56 0x17d467a803b00ba)) (q (w 0x17142e68153015e 0x251c2b589d10896 0xe8c24289cf0bf6 0x34ac3648bb50696) (w 0x1ec05487250dfa 0x23a456a88f1117a 0x1ccc40e89d30eae 0x277439889db0dbe))) (q (q (w 0x359c34c42698e6a 0x273a412c723168e 0x1bf41348bb50b2a 0x2b54479882513aa) (w 0x20744e9875711d2 0x1cc44ed86df13ba 0x35444d642698e6a 0x272c35389d50d6a)) (q (w 0x9a639a872304d2 0x1c9407581310169 0x7c410c481d8e4e 0x1c942cc856a91bb) (w 0x129420981d091cb 0x171c24284bb0d92 0x17b4472817f0b9a 0x273c2868bbf13a2)))) (q (q (q (w 0x2ae445e8c150a76 0x1d5c2c088ef11e2 0x1b7c35c87250e46 0x9a4054873113b6) (w 0x1ccc4e689cb084a 0x2ac42f648e58e6a 0x1c943918bbf0b22 0x2a3e39a82690152)) (q (w 0x12143648ab517a1 0x273a364c7250b9a 0x1cd43d58a8f0096 0x35c439a88e513a6) (w 0x1f2a025c7351396 0x1cc44ed834b0d92 0x27746b089d50dfa 0x251c22785ed02fe))) (q (q (w 0x16542b5873504d2 0x1b2639280a90096 0x274c3e5c7ab15e5 0x113c2f681790d92) (w 0x1c942ca856b128e 0x12c13480a90e6a 0x12e6ba804a82f3 0xd2c54f843903a1)) (q (w 0x12c4e985ff0aea 0x27740548179139e 0x1b7c35c8733139a 0x12e39a873113b6) (w 0x12a054c5951121 0x35b44e341799566 0x30343c189c90e8e 0x18b44e885ed0a1a))))) (q (q (q (q (w 0x1ccc4e686230c56 0x1cc44ed86df0cce 0x1cd402581790f26 0x9a64738bd083a3) (w 0x17c26385ad08f1 0x272c387825b1982 0x2cac4ea88cf0e2e 0x1ae439884eb09ca)) (q (w 0x1ccc4e685f70f26 0x14c39a804b02f2 0x30341e78d6a8d93 0x1e0c0c486c90bda) (w 0x1cc44ed86df0cce 0x142c02581790f26 0x1cd44e681d1139e 0x9fc6b8404b8e66))) (q (q (w 0x5e639a87930f06 0x1b54274827b0bd9 0x12c4eb87230da6 0x316a0e8c1890e6a) (w 0xf042f68c8707b6 0x272c0c487930e6a 0x1cd43c9878302f2 0x9c40a38c9282f3)) (q (w 0x2d2431f809702e2 0x22ac5fa8089176a 0x2ae45bc8ad50102 0x15d447788e911e6) (w 0x142c10989d30eae 0x25e439989cd128a 0x276c0bc89dd0bee 0x2a120b8c7350e62)))) (q (q (q (w 0x14ec2578167084a 0x251431e83470c7e 0x9c44bc8733139a 0x27742fb87790efa) (w 0x2a42109c73502f2 0xe8c02589d70f5a 0x502364c7350efa 0x27440278bd9014a)) (q (w 0x17dc0c38625179a 0x29408f41418316 0x10409f8bd9009e 0x1884627895f13a2) (w 0x20040a085ed09d2 0x27344a2816714ee 0x12c4eb89790e66 0x1b24381877d04e2))) (q (q (w 0x1de43918b4713aa 0x17dc39a817913ba 0x1046bf40a580a6 0x12a427a4141989e) (w 0x15244e8887b0b66 0x5042f681610c4a 0x357436480a50c82 0x2d1c4ea86650e06)) (q (w 0x84c2b985811396 0x1ccc4e689450e46 0x2ae40b889cf12f2 0x23cc455885d11de) (w 0x2b543bc877d04e2 0x1cc44ed875711d2 0x1cd40bc89dd0bee 0x7cc5e040a58c76)))))) (q (q (q (q (q (w 0x250c02789c70283 0x18942f689351392 0x29428689d10c42 0x1ccc4e687270c76) (w 0x5c44e7804b13ae 0x23a456a877d0746 0x5e44ee85f70eae 0x29639a873113b6)) (q (w 0x274c15587af1521 0x2b543be83a3014a 0x12c4eb875711d2 0x276c0bc89dd0bee) (w 0x35f2052c7350e62 0x1eac54888fb1612 0x27742fb804b13ae 0x29436e81d102f2))) (q (q (w 0x1d1410b41718e6a 0x27240b8804f0e22 0x5e413c8273047a 0x29436e86d50086) (w 0x1cd402589d70e46 0x12643b589d082e3 0x23a442e838500be 0xd9c11b836f0eb6)) (q (w 0x17dc39989cd0e4e 0x74436a873113b6 0x5c42f68183090a 0x29436e86d309d2) (w 0x1cd4391804b13ae 0x3564027418380a6 0x1b740bc81831392 0x5c41558735014a)))) (q (q (q (w 0x62418040a58f5a 0x27220b8c727030e 0x37c03a4179809e 0xe9415082f68307) (w 0x84e28689d083a3 0xd8a155c8fb1501 0x35bc4ea436389c2 0x8ec4a944a98e6a)) (q (w 0x275c07380e30bda 0x1c942b587350096 0x16544a3844b089e 0x85c02746c9814a) (w 0x1c8c36486d48e07 0x1b7439a804b13ae 0x17341098d5c8d93 0x276c39989cd0e4a))) (q (q (w 0x1cd405286650e62 0x2ca413787e48427 0x2b543dd82f70ef6 0x23a4288850f0ec2) (w 0xa843ab8d5d11de 0x67411f89c9074a 0x3bc07589c712a6 0x1ccc4e6894502c2)) (q (w 0x1cc44ed89791216 0x275c55989dd0cca 0x15ac06a87350096 0x1c0a137c725014a) (w 0x1b4438887450f56 0x2bc4e382a10426 0x9cc4e488a101da 0x17b411e823b04f2))))) (q (q (q (q (w 0x275c559804304de 0x2942b587350096 0xcfc3f142138e4a 0x5640ae804f0477) (w 0x1f2c027426f8baa 0x171c0a7814d0476 0x1ccc39a872504de 0x1bbc2518c771566)) (q (w 0x84c39186db0daa 0x251c227844b0d92 0x12c4eb8595014a 0xdaa11dc0530e6a) (w 0x8ec4e482290012 0x1b6c37886ef0946 0x275c39387230daa 0x112c36482130096))) (q (q (w 0x1cd40528947089e 0x275425480530b2a 0x1cd46b842138e6a 0x56463b870e8477) (w 0x169c28286570cbe 0x274c3d5823b1396 0x1cd4052804b13ae 0x209c31e423b80a6)) (q (w 0x1c5c38884ef0dba 0x1114375841684df 0x1d6c0e584270296 0x222c5fa85590eae) (w 0x2ae45bc8b091156 0x142c47e88fb11fe 0x105e2ff88cf0aea 0x1b4c4e4822906cd)))) (q (q (q (w 0x1b741b7834313a2 0x1d5c3ad841f0fb6 0x220c1a1c88b17ea 0x1c9c3918ad91612) (w 0x17fc2858665128a 0x2ed45a483a30aea 0x242c4bc89d5082e 0x1cc44ed8733139a)) (q (w 0x29455989dd0476 0x84c4e7804b13ae 0x2d443ab44a98e6a 0x13d43748d010d93) (w 0x72c21087c31102 0x34b438284a9114e 0x233c20b8b49176a 0x273c11d85ff0aea))) (q (q (w 0x27344a289d50426 0x27744bc890b0e66 0x1cc44ed80a51566 0xd0c34242138e6a) (w 0x242c4a287270e46 0x224c5848ad912f2 0x23f43be83a30ef2 0x2734285855916f2)) (q (w 0x84c44684390e66 0x2acc4ee873113b6 0x1cd402589d7014a 0x17b40c9865e8477) (w 0x1eac1a684510a0a 0x15d42bb89d31396 0x1ccc4e6823b0ae6 0x12c4eb888d014a))))))) (q (q (q (q (q (q (w 0x17b211dc7350426 0x38c073895303f6 0x29439285730ad6 0x223422c8bbf0d36) (w 0x12c4eb82130e46 0xc2464541fb8e6a 0x1eac2c887610ea2 0x250c02783a511fa)) (q (w 0x24d40ff89c9138e 0x277455685ed1aa2 0x1a6c0ef80a51566 0x273c5df804b13ae) (w 0x84c39a87230476 0x254c0f888d68687 0x294392856b01d6 0x272c44684590d36))) (q (q (w 0x275c1098723168e 0x1cd411d89cf0096 0x8ec4e785990686 0x61405a423b8e6a) (w 0x171c004815d06ce 0x17b403a805f0452 0x6d412781a50946 0x1c4420984b704f2)) (q (w 0x1c9c39286d30daa 0x138c391869b014a 0x84c02589d7111a 0x23ca114c0530e6a) (w 0x1d5c4e98ad3104a 0x138c39889db0baa 0x31dc36e8213111a 0x14c39a804b13ae)))) (q (q (q (w 0x17b457388a08687 0xd0c2e381270256 0x29439284130946 0x31dc109888d09c6) (w 0x1cd402589d70dde 0x7ec65c412b80a6 0x181c28689cf168e 0x49455c85cd13a2)) (q (w 0x9e40d288ef0bda 0x31dc09584470eae 0x138c11486dd0de2 0x276c39989cd0e4a) (w 0x29455989dd0e62 0x12c4eb869b111a 0x8ec39187350426 0x63c32f412b80a6))) (q (q (w 0x17ec4e789d30b22 0x7c4027418f8c0e 0x17fc4e7881d00ea 0x5741b589d31392) (w 0x2420986d10baa 0x274409385cd0b8e 0x27743938725031e 0x1a6c44680a51566)) (q (w 0x31dc378823b0e46 0x275c109812b0e1e 0x29602987350096 0x15dc4778ab91115) (w 0x273c4e58757084a 0x2942f68bbf08a2 0x1c3c38b86dd04ea 0x276c39989cd0256))))) (q (q (q (q (w 0x275c34d888d0e62 0x1c8c39a82130096 0x3ac03a404b8f5a 0x17a45728772814b) (w 0x1c4438782930a06 0x1ac44e540eb80a6 0x4ae35289d4824f 0xfd20c7c29307f1)) (q (w 0x24520fdc7850c9a 0x66c32f42138786 0x8ee14a8c868453 0xdaa1a1c7b11ab1) (w 0x139c34c434d825a 0x196c38486588953 0x13d6076830689cf 0x193600c849d0485))) (q (q (w 0x2cda32cc33b19a9 0x9ec120465b8096 0x1b4636986d70cfa 0x440078013112d) (w 0x15ec5e9470380a6 0x17842f2805e8e0b 0x1740ed45e580a6 0x5c00a84350e13)) (q (w 0x14c00989668ed7 0x19dc33c889a8f5f 0x32c197892c8f97 0xe260298388903b) (w 0x7964f481e51489 0x209626384c90aa5 0x14c31386291165 0x14c00988ac9103)))) (q (q (q (w 0x22861938cea912f 0x1542456c25d03b5 0x17a459c51f0b1a 0x235e02985db0bae) (w 0x44472c03b0d41 0x14c486800f0026 0x245622886a091cf 0x24b62858d071a19)) (q (w 0x285c4e185ad0cb1 0x93442849478e62 0x17e029805e92cf 0x2ec2542c0531529) (w 0x14c5724a8f80a6 0x2a560298b0c9523 0x2ef254fc05316b1 0x14c63b4ab180a6))) (q (q (w 0x17a602985e8956b 0x3a009c0530025 0x14c008400f80a6 0x257e029895e8023) (w 0x258a572c0531899 0x14c3b3496380a6 0x141e02985068ecf 0x25ea2f5c0530bd5)) (q (w 0x14c004497b80a6 0x14e0298d548013 0x2312579c6a51991 0xbfa586c77b1652) (w 0x3946324b2b8766 0x6c0f88cae96ab 0x1a9451785250a46 0x121c5464b598a3e)))))) (q (q (q (q (q (w 0xe441c7805e9763 0xe141c1805e8723 0x1ca45ac869a977b 0x2d6628f86a5145e) (w 0x2f062128ce70f91 0x17a626c8d30349 0x171c2e2812d0932 0xe541c9805e98c7)) (q (w 0x324e0fb830298ef 0x1e0a65cc0cb05c5 0xc8c58a4cc98786 0x33d63808d1499cf) (w 0x1b5c36981bd0481 0x9062858336837b 0x340619c819b0215 0xb7a1e4c3c90f11))) (q (q (w 0x34560658d0783b2 0x2e6a68dc921021d 0x138c22e4b9b8e72 0x1a6c0ff8af69a57) (w 0x19e433b80369a5b 0x3c008801a9aab 0x3c01d401b8026 0x30a26b0c45908b6)) (q (w 0x1b4a6b2c2ad0636 0x1e6c3c34d678942 0x35b60088d609ad7 0xc641dd8c650605) (w 0x35be1de8aad055a 0x35526b8c2770e29 0xd9a6bbcac101da 0xc846494d7b8766)))) (q (q (q (w 0x35fe22c86a29afb 0x116c1de83bb1ad9 0x360e33c86a29adb 0x35fe6aa8d7f006d) (w 0xea6c2c30709ea 0x11345354d8788b2 0x362e3ff811e9b13 0xdd42de88f506a5)) (q (w 0x3c0ff84f491eb 0x159c4b844f58572 0x36160ff83071b0a 0x1cac15b8d870d45) (w 0x18ac27a81ff1b0a 0x1acc16844f58c5a 0x361613e820085a3 0x15c266fc11919bd))) (q (q (w 0x33c4594d8d81c6 0x21641d848b38e76 0x116c64a43b180da 0xb7a64ac5690ad6) (w 0x16346ad4d8f83ae 0x15626c9cb591b23 0x365628985f90afa 0x31da5cec5051739)) (q (w 0x74c46e4d97898a 0x17c63b8cb891bb 0x14ec2868a2a9973 0x1be463a4d999116) (w 0xecc298439d873a 0xfda298ca850732 0x1ec45f54d9b8776 0x8a63d8822897d7))))) (q (q (q (q (w 0x36760bf80af01e1 0x1bbc55a83890699 0x257a1a6c2af0daa 0x2a321c4c05f0932) (w 0x17fc5244d9f849a 0x30545144da19466 0x1cba526ca37149a 0x17fc5174da38cf2)) (q (w 0x17fc5254da5948a 0x295a6d3ca61146a 0xcbc6a14b2d965a 0x36ae39d82e09b53) (w 0x27da6d6c8fd0ef9 0xb826d7c9f90a16 0x7944dd4db18632 0x43c0aa802683cb))) (q (q (w 0x15ec5244155821a 0x36ce5338a151466 0x1b526dac7b10e29 0x1aa44da4db784f6) (w 0xf2c1e680109b73 0x284c2c28a229b77 0x14b429780769b7b 0x37063d387149b7f)) (q (w 0x2e6a6e1c31911a9 0x16045164dc5855a 0xcce19982e29b8f 0x27726e4c6671401) (w 0x27226e5c9f3061a 0xab41724cf799ee 0x373e37e877e9b9b 0x280c4ec829b06a5)))) (q (q (q (w 0x374e63b82e69ba3 0x10764f2841d136d 0x15fe2bf85791411 0x23d26eac5990ad1) (w 0xa4c6e048f58536 0x292c2be8a349b83 0x376603f83d29baf 0x370a6edcc7705c5)) (q (w 0xc746e64dc3855a 0x376603e8dd89b9b 0xb9e0ae815f05cd 0x254e15882b312a5) (w 0x3776513850b1469 0x27626efc5d500bd 0xaa6f0ca030f8a 0x3c09b402b8b9e))) (q (q (w 0x27d42c389fc826f 0x25ec48683069bc7 0xe944f1497b801e 0x2b6e56d8d689bcb) (w 0x36aa6b4c0e1006d 0x5044bd4dab83ae 0x25ee3528a528283 0x2d0a6f3c13100e9)) (q (w 0x29c01b4de98d4a 0x2afc4b888ec814f 0x37ae15089ee92e3 0x32126f6c6f51329) (w 0x2b2c4854c8582a2 0xa1614282629597 0x297a133c2671451 0x2bc01b4da19b42)))))))) (q (q (q (q (q (q (q (w 0x37be56c888a815f 0x32fc5058dc71435 0x371e0ff82fe997f 0x36a2319c07f0c65) (w 0xdb26f8c2af0702 0x8cc0df4df3847e 0x37de27586a29beb 0xc2418683051195)) (q (w 0x37ca465c0370072 0xaec6214df38576 0x37e63c98c0c9887 0x29426fdc4e50e29) (w 0x2f4a6feca150d4e 0x16145074dff8a16 0xa1611782849c03 0x287a701c73d0e5d))) (q (q (w 0x28ca702ca090b0e 0x2802703ca250a16 0x199c52c4e098dbe 0x382e14683f494b3) (w 0xa165de828500bd 0x383650986b5137d 0x383e1b2827307e1 0x285c708c6b51385)) (q (w 0x184430a80129c27 0x188431280129c2b 0x38665de83689c2f 0x386e01d80370add) (w 0x14b400981330b99 0x387e0408be49c3b 0x380670285831c01 0x4a661c05d1985)))) (q (q (q (w 0x33c2a9449b8936 0x382e1da8e0a9c0b 0x34be0098c651a5d 0x377a710c5930451) (w 0x3c44b4ddf8ba2 0x32e61978cb8912f 0x388e393800906cd 0x37d61c18c531be9)) (q (w 0x388e3938c971c45 0x377c0af84bb0be9 0x325c1b385cd11ae 0x17a712c13500e6) (w 0x171c2e2812d092a 0xaf44944e278a5a 0xe3e1c78a849253 0x35ea714c6270f01))) (q (q (w 0x9541b24d7b856a 0xc3c4ef42558706 0xa6c1a84e2b9362 0xc344f14e2d86ea) (w 0xc344f04e2f939a 0x112c01d4e319396 0x38d61c387729c67 0x1ec471bc19b1739)) (q (w 0x33f667e875a9c73 0x17a049c2510125 0xd940968e3b846e 0xde44c94e3d86ce) (w 0x38fe02789fc86f3 0x38923d7c00f0f5d 0xaec5724e41857a 0x8f40074ae58cfa))))) (q (q (q (q (w 0x3894588836d0c4a 0x38962938135057a 0x14c654282930a61 0x1732721c1d704c5) (w 0x338c70e4e45825a 0x391e33d84a10abe 0x392619c819b07f1 0x392e4fe87c513a5)) (q (w 0x359a726c7b115e1 0xddc3ac4d678cf6 0x1ba43ab43778dd6 0xdde1bb83789c9f) (w 0x38121bccbbd1c79 0xadc0474e3d8e76 0x2a441908b96811f 0x22c0438644972f))) (q (q (w 0x282c2ff8a0e9ca3 0x27f414d89d29ca7 0xe945cb89ee9cab 0xed41fa4b978746) (w 0x2ad462b4e57977a 0x230e00988c298af 0x396637c83990ee5 0x172272dc50b13c5)) (q (w 0x20623e3c5c50f8e 0x9ec1b34e5d8536 0x25b60c4896c9cbf 0xdaa265c4e50995) (w 0x168c6ad4e618576 0xfe40cb8a9e9cc7 0x2fa732c7a70ee6 0x10c10a409d813a)))) (q (q (q (w 0x398c6cb8da8842b 0x10b44a94d979166 0x254e2cb88b31b2e 0x365e248849508c1) (w 0x22d2733c13500f1 0x6d410348b59976 0x38c01b4e6984f2 0x4c00788cc9cd7)) (q (w 0x392a6ddc3cd1b76 0xce41fb4e6d8c7a 0x39c60cc865c9cdf 0x2ffa739c3cf0f05) (w 0x157a5ffc1370026 0x12ec2e6455f956a 0x5dc0a681369ceb 0x5de2978e40826f))) (q (q (w 0x1f1a720c3c10f0d 0xfba3e3c05b0992 0xf044644e77851e 0x376e1968dda9193) (w 0x5ee0bd8185021d 0x225a73cc49f11a5 0x276273dc3c10786 0x1abc4e14e7d8616)) (q (w 0x1bf450c4e7f942e 0x37944fb4e819426 0x3a0e2ff88ce9bcb 0x27f2566cacd136d) (w 0x27e44fb89f51d06 0x3a1e0d780389d0b 0x2862744c85f1059 0x81a745ca29084a)))))) (q (q (q (q (q (w 0x22446ea4e8d84fa 0x3a3e29385c51123 0x27d2748c8e90eb9 0x1aa44dd4e938d4e) (w 0x3a5e35489b09d2b 0x14ea580c7a31601 0x1e8c2834e999636 0x13c4ff45078e62)) (q (w 0x286435a89c49d37 0x26c43548e9a9d3b 0x53c0834e9f809e 0x3a862608718829f) (w 0x3a8e0af815907f1 0x17d2750c4c91d41 0x2792751cea11d46 0x3a0e4f989e11d06))) (q (q (w 0x3a9633284251d31 0x13a5d4cba91d35 0xa5474d8e970e6a 0x3a7a74bc7351d46) (w 0x2cbc39a8e970676 0x369c4678a169d2f 0x2a9c1714ea7946a 0x2cda553c2970e3e)) (q (w 0x1eb474b4ea98b32 0x3a0c5e181409d2f 0x211c1a98c270746 0x1f1414a88e91746) (w 0x44c027829b06ea 0xa6c75241419d0a 0x50450382671432 0x1eb42d6883d1d4e)))) (q (q (q (w 0x1d4402587270ae6 0x171c2e287ad0e96 0x3a5c563874b0e4a 0x165474741418f5a) (w 0x9ba41ec7ad0ea2 0x295474d8da5052a 0x15cc563814114a6 0x3a5c41e87ad0ea2)) (q (w 0x206c4778e4a8283 0x28b472a86650a16 0x5045258a1f148a 0xcf474b8ac7107a) (w 0x9be3538a0e8283 0x27fa0a0cab30281 0x1eac620483d9d26 0x1a9c4f04c418282))) (q (q (w 0x1204205802a9c97 0x2e7432b81030906 0xcfc5d587ab0a0a 0xae0a08c410b56) (w 0x1d2a081c33f0ea1 0x10e45ed41418f2e 0x1a3628b868c8817 0xac3a8c731151d)) (q (w 0x15ac05485708057 0x2e762ff8c448153 0x29525edc6a51405 0xce44a54c418d4a) (w 0xa6c66587c49297 0x38a473d8932988b 0x98402949338f4e 0x1236255848c80a7))))) (q (q (q (q (w 0x3712255c07f0c99 0x1e6c720464d8632 0x37163d38e589997 0x1d9a4b1c67d12c5) (w 0x15ec69841ff83fe 0x34c62ab8d928ecf 0x37fa6c9c6f91b81 0x147c4a94dc18aee)) (q (w 0x315e02c8c5692a7 0x2072075c7b101d5 0x1e740fd481d80b2 0x37d615d8df483f7) (w 0x29a26ffc3b51c1d 0x1dd40164a69888a 0x2df62bd8b7c805b 0x13c25e0c50b1781))) (q (q (w 0x7c3ed44f18dea 0x133e37a84ce8fb7 0x1e941ce85e916bd 0x14342dc47a58e72) (w 0x20761ca881c8b73 0x2f021e7c3cf09e9 0x1c043eb44f58aea 0x1f6e28687da8faf)) (q (w 0x368445a86950481 0x297414d893314be 0x2944519850b188a 0x24ce0c883f6916b) (w 0x280a5afc0bb0a79 0xac5328a25116a 0x22d60158a510cca 0x2f062d48505188d)))) (q (q (q (w 0x1ec43538e371429 0xfa438c4c4794a2 0x22d40158c469c1f 0x311e2858c44916b) (w 0x9025fbc5ad17ed 0x444664e41887e 0x4c00888a2919b 0x5f45e64e59801e)) (q (w 0x1046278637030e 0x1e4c3c141878b5a 0x3c00988cc979b 0x3a4e1e08bcc919b) (w 0x3a5e27782950e2d 0x28b451a831f009e 0x18a474988cc9d4b 0x6244994ea78c4e))) (q (q (w 0x24ce14a8c870c6e 0xcf43d68ea7009e 0x16b421f8e589d4f 0x15d42858155066e) (w 0x230c00d8011006a 0x3a4c0078c650026 0xcf42fb86270c52 0x390450b401b9d4e)) (q (w 0x32fc752829b188e 0xa6c753801b1a1e 0xb043a887ad0bee 0x18a474987028037) (w 0x343c74241558c4e 0x22d400d8155140e 0x18a47498b428037 0x133c52941558c4e))))))) (q (q (q (q (w 0x23bc56f8b5f0ea2 0x206c41688a711f6 0xa6c0aa8a551976 0x28bc4ff85750a16) (w 0x25945228a211256 0x6e45a85f70036 0x1c0e38b8ad30e21 0x24ca283c5070ff5)) (q (w 0x1562461c7ad0676 0x2ae45bc8c1508ca 0x1f140c388ef1422 0x294c0aa8e9b063e) (w 0x27fc38d85f70582 0x28bc5108a450aea 0x22d400d85070cca 0x311452e401b9586))) (q (q (w 0x34cc519850b02ab 0x27ba0c3c6271cf6 0x27041d183a510fa 0x1c9c34a86a90efe) (w 0x2240aa80d5151e 0x32ec120889311f6 0x22d42fb818714be 0x2894519850b14a2)) (q (w 0x29945248a030536 0x6c52886650036 0x28541468c3882ab 0x142c65d88931b82) (w 0x185430888970bee 0x5543328a3314a2 0x6c5128a511406 0x3a4c2f6401b916a)))) (q (w 0x13a0aac6270c52 0xac4e481551186 0x1eb45674155958e 0x55600d8154830f) (w 0x87410c8275040d 0x63f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,9039904515644164767898),(5,8523413675636835025058),(6,127008761045163),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,69521315265632343302275125),(14,17717329929),(16,188186834760201105790816354310),(18,2072825),(19,954862087519248530),(20,17181958327),(21,9187514498682141180090),(22,9150157052351189786665),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,11953868503918762827842),(33,12080996517),(37,16712114228),(39,1144037462735388731),(40,15089778950057228369924),(41,15906611389),(42,11437233557519181594646),(43,17181958331),(47,13691617436),(53,1008898684031033397),(54,14942214005766452543494),(55,15772475463),(56,57430913249739798144680103),(57,999920078253678739),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,15237582610421116452943),(65,2089147),(66,139100771770522),(68,12618144956902162472982),(70,959377233696596128),(71,855785096552456355),(72,1062978719843836067),(73,11476992165),(74,1040455772562514078),(75,12617996333166656397331),(78,1243039682212888597),(79,12617996333166656446483),(82,968380583385489559),(83,106663500767381),(84,75264118773201901389963414),(87,106663500800151),(89,1765455589385273416),(94,1243022086335799314),(95,1243039678521843730),(105,1008921229322191048),(109,846835010684047575216701227038),(110,1252047977422446610),(117,16980476129),(120,963870386419851410),(122,11363577187812761837597),(128,12618072894360322195535),(129,140754200232105),(132,130307363242181),(147,109963243364404),(149,126455917781044),(155,927843789497966747),(160,140204444647608),(167,64079857652130375634436232),(170,616563661063874969079555506296),(177,990912328639266975),(179,210015244001311),(180,12617969311019002544150),(183,99135496268606495168954376),(184,1103504516601798815),(185,115463853326510728799469599),(187,9298158932676165722259),(188,9371954898027645567028),(189,972882535221813384),(193,106663500832919),(195,16712106167),(198,158331889238044),(199,1153024871049306272),(207,7748752065429939931806949448073244),(208,27985420396),(209,8670938099076372938804),(210,102266125508775),(211,14499523693536048365572),(212,25703719020),(214,128451984121095870547787811),(219,819753550150434983),(222,8707921659766498508972),(225,11400367093718708535338),(226,20770729053268071102268319071845089284),(228,16643334151),(229,12987079838376420630608),(232,11437553315291882373142),(236,94569275629730),(237,98967590576290),(238,98967590600869),(242,8486511180289757937703),(245,10847144907794660253730),(252,16711852215),(253,9408852909016816779440),(255,8523364145387386757278),(256,819750800968704162),(257,1035923583082487970),(258,1035927981531660455),(259,1035927981531652258),(265,1148531167496405044),(266,55617229322867031479206024),(272,208915598319661),(273,57491281268285435705404506314727538692),(276,123709958062288),(277,16711852233),(285,140752455327913),(288,29622150964808873845243954),(298,1067457577842262189),(307,1144031967324389459),(308,4612167956920139448352),(309,136905573867703),(311,123158724927584),(319,134705678377151),(321,544983937114873861),(322,8707782039930974535836),(340,38388006945224995593953350),(341,1873567271356948535),(351,12617996333166656921670),(358,16711852216),(360,13423149177),(365,2892119),(367,846777897163456660),(371,9003006503005659103389),(372,1058472918173245614),(380,73751227320066710067929236),(381,8523413684434069020851),(393,2040021),(399,69520023849408354581758088),(408,136901748498596),(409,9002857884217955917972),(410,140754199945385),(411,29622150964808873643917362),(417,15839535273),(419,14094897809208430493775),(421,572025879535640670),(422,8670987648568349073578),(429,188574767890526),(431,3449189),(433,123159329726664),(443,63140905975311754404091089074960515076),(444,8670956115124821647538),(452,1058470171944255644),(453,1062978718233223331),(455,1139532216457994427),(456,139101912670395),(462,140754468380845),(472,311984466277931287501548421126),(484,140202632241335),(487,9408879931715770310831),(494,116560783286356),(499,7969898764534040232086),(510,12617996333166656790595),(512,15772475558),(513,30830375736082308503060484),(516,128451984265228652957433923),(517,972891882210779205),(518,13624737989),(519,972895729294246024),(523,7768477352751300588094965812428804),(526,6288116494234483464275679225823288),(528,12986944725439729885215),(532,12027736546106405347394),(537,112163609419970),(538,116561924366530),(539,116561924391109),(541,12617996333166656823363),(545,1148554810620690556),(547,129208120066218),(558,963883583378350274),(559,1035941177416278210),(560,1035945575865442498),(571,1062968822561546416),(573,17114800341),(582,1486237360290619461),(589,986399931912011934),(596,127008761307339),(597,932356736383549611),(602,15680218895398507987012),(604,255044061096568095639962312757),(613,71334851596025727001641156),(615,4259959620605676836568078430245443832916262916),(617,871611341004851583027524468768),(618,4464548966684518973457),(623,1040435979809603753),(627,8744770122915042230432),(632,479133691420894650916708570637708539510788),(634,3579078225700204445769),(654,123313754401981196552126482),(664,9445872497955748405431),(671,1040449725517078711),(674,7969952807730373984392),(675,193134968324319695793813585926),(676,14351918195407746891782),(677,16980345013),(687,1058470171944542364),(703,954873080286224471),(720,940939010611273271232007200850),(732,1558295504554115098),(734,1711436585125765173),(748,116559507824724),(753,1139544861982859477),(754,123709890928812),(756,139103322218668),(757,140754468823253),(773,38387453497865138430525490),(777,4464508429339667660820),(780,38388006895682099480059957),(791,1144037465621479638),(793,1144037465621446831),(803,103366625961301253300936735),(805,71335294236809355748401306),(806,139100503318676),(810,945889557857503962288917987359),(812,16711876777),(813,136903694557236),(823,11437553315291949621270),(824,1896074272699867186),(832,207996897813956154959459385348),(834,15385147555811403907122),(835,1144037464950333535),(838,14351958748145626693636),(846,8523251548799699968169),(864,123156577591392),(867,14056689230934203318292),(868,22885146732),(872,8707921659766834151596),(876,855787295844245674),(890,1585320401457315857),(897,1153044663735222448),(898,103366958043230825345597513),(900,112712022794402),(912,237501088940082),(931,77078208582481437275971767),(934,229256563482677),(936,16980582619),(937,2877899259225504448518),(943,208923115102268),(944,3449143),(945,1531273906991308868),(946,9002826357370692862100),(947,12618036870511374032969),(948,103367843513966311968006217),(949,954871434978828435),(965,1544788004810981408),(967,28413003779760660815593492),(978,16980385973),(983,927837192025522216),(985,14351864145614343290884),(986,1008921229187940551),(987,14499438098204019703812),(988,8523409194030192017609),(989,14647012050793696116740),(990,14794586003383372529668),(991,13960085613),(992,14794631044877875544068),(993,15089787958356128956422),(994,208915598368821),(995,71637046152936537535758494),(996,12986944727088997507152),(997,1040456319767822376),(998,3547445),(999,140754200461525),(1001,8523368657784919367830),(1002,14315015698961427202052),(1003,63140905975321729185755990396451733508),(1004,14610163604140780027908),(1005,567654461237064957555437951453100645679110),(1006,14942204997467551956996),(1007,8438017250203577189429330403844146),(1008,138555109474428),(1009,7969898764534040232084),(1010,14610172612439680614406),(1011,130869835760325128897200163),(1012,127243058301481241373081635),(1013,855787295441494176),(1015,314470019054511214022663528498),(1016,3252501),(1018,3456766605433942619774236396823993001365864454),(1020,3252503),(1021,15705358435),(1022,3318039),(1023,3186971),(1024,3219739),(1025,16643334161),(1027,3350811),(1029,127008761110703),(1032,3318049),(1033,126034132481866612198375459),(1034,15827792847988184399940),(1035,233103042428978),(1036,227055728476210),(1037,231453774987314),(1038,134152566669469),(1041,210564865810485),(1042,9003078578194030895252),(1043,23690453100),(1045,1040449725517078678),(1046,235302065684530),(1048,3416373),(1049,3449141),(1050,103371680990678046988755026),(1051,16980582584),(1052,3383607),(1054,126457260490810),(1055,93997598262078939068661795),(1056,3547447),(1059,3383611),(1060,3416379),(1063,3547451),(1064,188185324230183448801647394820),(1066,968378385838825619),(1067,17181909205),(1069,981897980142665818),(1070,3383643),(1071,3514711),(1072,2711877),(1074,3187015),(1075,12765570287405265018909),(1078,3449161),(1079,3187019),(1080,3219787),(1081,138549740404857),(1083,3514715),(1084,3416411),(1088,9408956492909703970936),(1089,229254751731762),(1091,74961259701105538984828982),(1092,8191322758108935610527),(1093,1531272257656758340),(1094,15772475590),(1095,34897276695309809632111743123459251721102380023812),(1096,75264118773201901389963464),(1098,855787295105949856),(1099,1117005968963780728),(1101,873790697559441448),(1102,1035934577795940454),(1104,968378385771675817),(1105,900826588974825544),(1109,3514721),(1110,103915929772194),(1112,3416421),(1113,118211795779765),(1115,4605253625684767295239665535438140985753780228),(1116,3416427),(1118,3481963),(1121,9372067508911936815273),(1122,274854729019061305799199555590),(1124,1148556457270567036),(1125,58639912743720936706351157),(1126,954876382378442836),(1127,463922444504834121),(1128,15503909059),(1129,129207784521901),(1130,73751264213560905136619668),(1131,121510733455532),(1134,8523224523902394065032),(1135,11363757331797856657449),(1136,562982392772861993),(1138,1040438177691877522),(1139,127007418859678),(1141,14228742341),(1142,1040455771756970130),(1146,4612172441275964235802),(1147,70730351788226115544768659),(1148,9150593984536293089332),(1154,1062978719843754157),(1156,119989023854011543407607812),(1158,113261375971486),(1159,819721658540924933),(1160,9002984002601856041117),(1162,127007486189734),(1164,1058470170803527855),(1166,11363577187812560371741),(1168,13423149193),(1170,4685954936513512489010),(1172,986391685037899923),(1174,4464553466435654320178),(1178,1103511114074251439),(1179,1531272257522278419),(1180,1099007515788984483),(1181,1540279456911474695),(1182,6789212563826609037448),(1183,15503769795),(1185,1720444882952609847),(1187,1121531005711745064),(1189,110512731136164),(1191,1144042956669296749),(1193,118211795820725),(1195,139104060309673),(1197,103371680990678046988755029),(1199,129207784521884),(1201,129205166956700),(1203,269893900405549592242462785540),(1206,1153044112771252383),(1208,69823804938916539466498194),(1211,9002970474208640180388),(1213,138553901154425),(1215,1720444883556900943),(1217,4612231013362437890104),(1219,878304192523108507),(1221,94569275646117),(1223,118209782390950),(1225,21103076649220553042591711637287256068),(1227,314466089897996495039922421782),(1229,1148520721666203814),(1231,1531277205727518793),(1233,12987079838376621965392),(1235,11437553315291949621286),(1237,1148518522441580710),(1318,102768066622156902805520452),(1324,138554169589859),(1329,231454378967090),(1330,1117015867253227609),(1331,1008923977697927257),(1332,4685936913868196036687),(1333,1040440377856123049),(1334,972895731106496695),(1335,1040455772025462947),(1336,7969817691493806293128),(1337,129758144274627),(1338,3121461),(1339,14462598659850004201478),(1340,1582191371073917402547305542893572),(1341,140754602877135),(1342,1008922878186094661),(1343,68623058633117540774133881577303752708),(1344,1720444884026351671),(1345,104466155479194),(1346,139103053766828),(1347,604171565474004530247731839138),(1348,1099002567986733239),(1349,14499483139698522718212),(1350,1582216129875072045039775274549252),(1351,16980541659),(1352,16980213949),(1353,905324691983769766),(1354,2072789),(1355,13909268418326325510214),(1356,1099007517198532786),(1357,139649252049017),(1358,1544783056404627476),(1359,16980484252),(1360,3481957),(1361,846779546229530778),(1362,103366736641765695558377542),(1363,841872978125859612868997718067),(1364,17114833118),(1365,1153060609204125883),(1366,113262516822174),(1367,1630363545428901930),(1368,1067481769648562348),(1369,17114800350),(1370,15906726044),(1371,129206173786275),(1372,3449173),(1373,11363757331797856657444),(1374,140204713017525),(1375,1040455772562374814),(1376,1040449725718405270),(1377,2040033),(1378,1040453574143418569),(1379,2039989),(1380,3137879),(1381,1387207645035118597),(1382,963886879764799528),(1383,140754200461495),(1384,16980582583),(1386,3383679),(1387,3137913),(1388,3416405),(1389,102266796671027),(1390,16980582625),(1391,3514709),(1392,1040432131384615062),(1393,210564597612600),(1394,129205368479907),(1395,15503581347),(1396,1153045214564942040),(1397,101166412513416),(1398,136900540416136),(1399,8670969634171383210138),(1400,1153024870847946912),(1401,15436415097),(1402,104465887043734),(1403,1040455772226830494),(1404,1720444883154198590),(1405,140200283381914),(1406,1153058410180829385),(1407,562982392772861988),(1408,16980582581),(1409,12617996333166656921622),(1410,140754200223957),(1411,140204712902839),(1412,3416445),(1413,127008761438415),(1414,7748194937405214223364851924860934),(1415,140754200461481),(1416,1058466323385409690),(1417,1531272257656758277),(1418,102816686727318),(1419,1153025970560901280),(1420,227057674731582),(1421,187473309876274),(1422,4686017981960090533944),(1423,1715923141182242890),(1424,7139648369266013083201284318920708),(1425,16711950519),(1426,16711950549),(1427,855787295844245658),(1428,210015244378174),(1429,842274297670418598),(1430,9150639029325103300719),(1431,17181909236),(1432,227064117452862),(1433,3449209),(1434,8523395679932774949014),(1435,136905573990569),(1436,1153060609204248764),(1437,210015244394575),(1438,140753327751341),(1439,140754200461527),(1440,22885146684),(1441,1035941175671111782),(1442,14130642861308324216864),(1443,127008761372873),(1444,1720444883154165822),(1445,127008761110697),(1446,1053942376752324662),(1447,3137917),(1448,3121493),(1449,15502958631),(1450,113261980008599),(1451,140200014946454),(1452,117112149319766),(1453,20737663036),(1454,93694038668630720082337819),(1455,12544182333624451244061),(1456,8080529691030267969683),(1457,98959737905157),(1458,2892117),(1459,15502958663),(1460,8707921653169563066538),(1461,1558298803491758106),(1462,1098981125765111972),(1463,186922882998277),(1464,193137688850243785514731831302),(1465,136905573982392),(1466,3383639),(1467,136903627808951),(1468,3449175),(1469,14130629347210840129606),(1470,38387195238940658578825278),(1471,1697905443735224388),(1472,17181909208),(1473,17181909207),(1474,14093884482798926389303),(1475,12986944727089064632352),(1476,8523224525002509672598),(1477,1013428674756788360),(1478,6789226075724801400982),(1479,73751411801025943633715363),(1480,6789190041979644567688),(1481,6789217066876279218312),(1482,1531290399598616581),(1483,626472620806251286345353257019),(1484,127008761307337),(1485,1139511872942653588),(1486,14093884488297558581335),(1487,140754602934455),(1488,140751381536944),(1489,140751381553328),(1490,1153024870512320663),(1491,8191322758109673889942),(1492,76775276056719139165077672),(1493,15436677288),(1494,12618117933655130808342),(1495,1153060609204125853),(1496,145655974592827369775372087065332959723524),(1497,8670825501388973662362),(1498,1720444884026662999),(1499,1693419986855043128),(1500,959367887847833757),(1501,126458199482454),(1502,13691756731),(1503,127008761372879),(1504,123708548628649),(1505,12282380447),(1506,8523224525002375504008),(1507,1040432131049070728),(1508,1153022671489073213),(1509,1121518367436062903),(1510,17114800318),(1511,25703718972),(1512,25502392427),(1513,103366958029716727928602697),(1514,1153025970023956541),(1515,972891332455989384),(1516,1558297154224300058),(1517,136351924936762),(1518,1459212463790161989),(1519,100617059377302),(1520,572025879535648862),(1521,7343049350197241128486661276581930),(1522,569483248557709473859642834972),(1523,999917878962176183),(1524,140204444467387),(1525,1013430876934611104),(1526,972888033719779497),(1527,2089303612203088261587729672962052),(1528,14647124667723489001476),(1529,972888033719287877),(1530,1531272257656758292),(1531,140204444647625),(1532,1148557009576886460),(1533,208915598762044),(1534,127008760996003),(1535,38884422113922013366774196199052525724),(1536,7969948313477736579208),(1537,9445872510600535040188),(1538,127006882062499),(1539,140751448432809),(1540,569517707961695456360910045320),(1541,126458064961609),(1542,140754602647727),(1543,981894675970039877),(1544,1040435979809480854),(1545,140754468700341),(1546,1531277205459083332),(1547,1157529020365422758),(1548,9187518980837935972488),(1549,8707827083075684679856),(1550,1720444882482815007),(1551,15495828025202067570717),(1552,16443564230),(1553,1720444883556851791),(1554,11437233557518980341782),(1555,11585127268431583174682),(1556,8523251547150365376681),(1557,209465085984824),(1558,76170591776986187913904325),(1559,126458065264724),(1560,38387010757986372278476850),(1561,129207784546506),(1562,129756131041456),(1563,4612231013361833705528),(1564,15101141168),(1565,981901272838471763),(1566,9150688572776543584436),(1567,229253677752355),(1568,139653412798585),(1569,1058450378654703779),(1570,563003834994483253),(1572,127008761258179),(1573,129208120033446),(1574,8670987639222433046695),(1575,1004421478052601992),(1576,15503999047),(1577,855787295844130979),(1578,7416419872882147115156),(1579,129206173687981),(1580,12618469214426132832278),(1581,140754200109240),(1582,1153060608666984627),(1583,129208120172745),(1584,9445746380121671336093),(1585,71032583247640519694049452),(1586,113261375897751),(1587,17181548720),(1588,1720444883153936415),(1589,12618144953603694714950),(1590,1720444883153903647),(1591,11437481256048577101871),(1592,208915598319645),(1593,1153024871049330845),(1594,1153060608666992821),(1595,13691756725),(1596,9445746397716005101728),(1597,963886874597425235),(1598,140754200305833),(1599,116561655308372),(1600,1153025970829394089),(1601,140754200109225),(1602,1153025970560802971),(1603,140752455327920),(1604,25503309949),(1605,11437260581316170539046),(1606,1144037465285902431),(1607,819754099503210553),(1608,12617996334815991488534),(1609,8523224525002509721750),(1610,8523395679932775022766),(1611,855786745484386458),(1612,119860189937705),(1613,8043744285420178628660),(1614,136354072313897),(1615,102265856663610),(1616,1747441190875791432),(1617,119858042708058),(1618,8154307660125851435165),(1619,134705678311625),(1620,139649252048999),(1621,139654621102206),(1622,126458199302230),(1623,117659019452502),(1624,98967321780276),(1625,69521204585165703364550792),(1626,1531272257522516045),(1627,170980635459634),(1628,1098990471412596908),(1629,1878054926186668085),(1630,138551887888487),(1631,1008923978503880793),(1632,138554371817629),(1633,1135030266232471725),(1634,1585355586030780504),(1635,22971214034791723016781828),(1636,17181958303),(1637,17114579119),(1638,1724175665335251888982071854546948),(1639,139103993348298),(1640,140754200461537),(1641,1751954682080706564),(1642,16711876792),(1643,4683302148164747874172463977097869418901323780),(1644,140204712927439),(1645,1153060609204248796),(1646,1932097572764844112),(1647,15121510078609214046209153087049875460),(1648,855785096552529943),(1649,1062978719843836079),(1650,1697910392141578320),(1651,12550856854),(1652,115463853326510728799469615),(1653,968378385838825650),(1654,118210252169394),(1655,12986944728738331992137),(1656,1878059874593038386),(1657,11363464596172608782381),(1658,117572721930475793989894150),(1659,837768498012176421),(1660,14351949740946371952644),(1661,1040435979272667305),(1662,114860497212358231864287261),(1663,999917328870744262),(1664,1013428674756788372),(1665,136355146301539),(1666,855786745685754026),(1667,56826302738952798155849876),(1668,103366625961301253300871199),(1669,1013430876934578336),(1670,1693419986183954488),(1671,2040009),(1672,7748737179928536990979777939333202),(1673,11363640236558076231700),(1674,56826302738952798155849885),(1675,127006881996969),(1676,1531273906991308820),(1677,7969894260934345752726),(1678,1878054926387961875),(1679,2089143),(1680,14429937847),(1681,12618009845614873600022),(1682,1720444882751512638),(1683,140753327890639),(1684,12618144953603694714902),(1685,963885232645791938),(1686,1040455772226904222),(1687,569519521387309359252769194142),(1688,990910129817165945),(1689,17114833086),(1690,1062978720179380399),(1691,855784545857093782),(1692,1387139475112747028),(1693,127006143865001),(1694,1720444884026613847),(1695,124808261599429),(1696,995399983804268701),(1697,959370087072440498),(1698,140204444647593),(1699,17181958319),(1700,17114833071),(1701,140754602934431),(1702,140754602877087),(1703,17181802671),(1704,127008761045161),(1705,127008023158985),(1706,127008827957394),(1707,1153058410180567209),(1708,17181802665),(1709,990910679573217461),(1710,563009333626552370),(1711,4612172461069052846130),(1712,8523364145386782736542),(1713,1053963822665654466),(1714,1040435979809628329),(1715,129758144454851),(1716,106664910143639),(1717,17114579134),(1718,1040449724778799287),(1719,113262516953269),(1720,1153051260939133103),(1721,2040024),(1722,16711950537),(1723,8523418197381021769911),(1724,68623971410890065106101430615932010502),(1725,103366643867802),(1726,1040432131183288470),(1727,8523364127244035481746),(1728,28455182444),(1729,127006881923235),(1730,860287595661549730),(1731,1040449724778561682),(1732,8523301092793580413097),(1733,14351828114618972332050),(1734,999917328870719635),(1735,6936804533563641110676),(1736,990910129817403573),(1737,16980246701),(1738,12618117935304666701894),(1739,8486488679886291034311),(1740,12544767872494912315460),(1741,9445561728687853133984),(1742,117659959255191),(1743,18112313658703887385969942125837598724),(1744,9372063005311704694879),(1745,1099005316765728931),(1746,8486511197879192567903),(1747,9372081019710214209631),(1748,117110606307506),(1749,64382236699012567529791657),(1750,230905965428798),(1751,963886880972759098),(1752,9002857885317668946084),(1753,1117015867253129305),(1754,129757473276080),(1755,1062978719843868847),(1756,116559507677268),(1757,77076843347766401886961748),(1758,8634031099576356520025),(1759,120410684645538),(1760,12618036868861838139465),(1761,9002835366219147919508),(1762,16980345005),(1763,8523251547150365376687),(1764,128655343509562),(1765,9371765743541136859193),(1766,1098978926540390548),(1767,14093884488297558556734),(1768,777501304935034428973220593690),(1769,9002929941811993804948),(1770,1121518367436062918),(1771,9298167937122211668057),(1772,1144028117624897718),(1773,9002929941811993845908),(1774,1135024768069632083),(1775,123709890977964),(1776,14020642490993509113976),(1777,8265042167210055508026),(1778,7822257256847622438975),(1779,986394981894971547),(1780,1035941175671111801),(1781,1116992771199557683),(1782,1585390220445679633),(1783,1878049428964286532),(1784,14295720117),(1785,1058450378587398298),(1786,8338784108061866098851),(1787,1040455773703495846),(1788,140204444180655),(1789,1153051261945897136),(1790,136354878521464),(1791,9445579745285922767023),(1792,1008922878186299481),(1793,76171477238712276056703154),(1794,9003002017000365523125),(1795,1117010369560117331),(1796,1053944575775580218),(1797,1153024871250649248),(1798,128656283598954),(1799,1153051260939116705),(1800,138549740404809),(1801,138551888248956),(1802,1013432526403297454),(1803,1004423127856865454),(1804,918838790138970266),(1805,8191327264457073377426),(1806,67103463590368790980288686),(1807,4605416964377704398882368157083777097883959324),(1808,123709958054096),(1809,9039904515644231999642),(1810,76170997591842810142089363),(1811,8191345281054673428652),(1812,140754602909903),(1813,6863008542919232012345),(1814,11585118262331840045098),(1815,7822239241349198676025),(1816,7379517383580169338937),(1817,968384434159239314),(1818,1153060608667254971),(1819,140752589668553),(1820,15101313225),(1821,1058458075168858268),(1822,990909030104334517),(1823,9371954898027645567072),(1825,71333560148283137287602345),(1826,8191340772507713495197),(1827,8707921670763829551291),(1828,1153045212282880169),(1829,109963377434678),(1830,1013413282399461536),(1831,25502392397),(1832,193520556769297),(1833,8265105225301822791752),(1834,1008908583192756275),(1835,9445651802879423799456),(1836,927851486079336520),(1837,954863182399823926),(1838,1860040527677186101),(1839,6936818042713390014618),(1840,846779545692692634),(1841,990909030104375477),(1842,1139531664621764784),(1843,8080606256072827879579),(1844,126456052408487),(1845,118210520432791),(1846,7708187226882000566744796921266256),(1847,1153025970024030368),(1848,9445746397716005126301),(1849,140754602614959),(1850,8191349784655307579546),(1851,7010609525906256240800),(1852,1058470171944542381),(1853,1148554258247311480),(1854,9150395774467387613225),(1855,1135017068535447655),(1856,9371999941715869622344),(1857,628938224867839903556963049526),(1859,106663836426386),(1860,188572821504050),(1861,1144030867007455301),(1862,1035932929870848162),(1863,75264118773204650773110984),(1864,226507784814652),(1865,17114800303),(1866,123156577443936),(1867,17181253713),(1868,3615958201949028384818),(1870,139651399876734),(1871,9371981940516533469352),(1872,140752321093808),(1873,77380550623277243589656752),(1876,136905573982377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c7148e7b0f05 0x141e39c8a8e88cb 0x30c2232c15508c9 0x32d41bb45ed8542) (w 0x156243ecad91612 0x1df443e88930d2a 0x268449884170ef2 0x142c5348a4912d6)) (q (w 0x141c52e487d9466 0x28945328a5110fa 0x280c00d89d91b42 0x5560aa846514be) (w 0x27cc4a782991ab9 0x157a133c26714c2 0x12e2232c49f1c8a 0x17fc28585750d2a))) (q (q (w 0x1df41d18ae48d2b 0xe4454f876e90fb 0x1e7c55585dd0bbe 0x24ce1e58dba916b) (w 0x1dba569c4a11c39 0x1e121c7c76d071e 0x38a449988cd0c52 0x1e12466cdf90f26)) (q (w 0x90a499c629079a 0x142c3c74ae5992e 0x19f411f834c8f1f 0x30c63c98334869b) (w 0x14ec15282a31211 0xbda484cab91036 0x9c40e242f781ba 0x2ed45a4896702ce)))) (q (q (q (w 0x1d5c3ad8ded0c7e 0x22a447e8c1f1626 0x224c5bc8ad91612 0x2c4e2ba85ff0112) (w 0x1a5620b86951769 0xe22623c33d0281 0x16c02e81870e46 0x5541d982b506f2)) (q (w 0x343c65e4c978e7e 0x39063d68b0e9b77 0x28644c289170d29 0x233c6878e831396) (w 0x1a542ff8ca88d2b 0x1d446dd8e411953 0x390474a4e45992e 0xf746dc4e459c8a))) (q (q (w 0x1cfc0aa8e451d07 0xbb463788c49c8b 0xd1c5da8c6d1692 0x224c45388fb0112) (w 0x15d414c86851076 0x295452989eb0a16 0x26645108a4513aa 0x2a4c06948c592ca)) (q (w 0x4cc6718719121a 0x318c2e3805d0de2 0xcec4618ea308ca 0x31be3a887ad052a) (w 0x36ea34ac5ff0d29 0x1c8c3928c6f1952 0x1ae464b88c51c8a 0x3a5439f81550ea2))))) (q (q (q (q (w 0x3914391872518de 0x1d4435c8c97118a 0x31bc6dc873f02aa 0x231472287230e4a) (w 0x1cfc0aa86b9192e 0x1aa44a348c58ea2 0x251e3d68acf0d4e 0x2c4c4498ad91969)) (q (w 0x2b3e2ba850b0112 0x2c4e3538d0f1431 0xbac1a08947159e 0xecc192830101aa) (w 0x9bc39f8155056a 0xf745d5426f9a1e 0x1cfc0aa8d0f04de 0x36ec34a8b1284df))) (q (q (w 0x1a9c6878a0e8d2b 0x5541378e830d2a 0x3382137c7510e7e 0x27ac567833d0766) (w 0x1b7c6af82970532 0x275452a8a4f14a6 0x1fec1378a21148a 0x1cfc0aa8341118a)) (q (w 0x343c72c426f8ea2 0x24cc5a185f7119e 0x23347498e290f0a 0x1cfc0aa826f0772) (w 0x1d6a137cac70f5a 0x1c943a546958d8e 0x1a9c6878a0a8d8f 0xc0a137c26f145e)))) (q (q (q (w 0x131c21b4751955a 0x23160748b8c886f 0x104623f84111801 0x23362e68d630b8d) (w 0xd92499c32b16e5 0x24e24a3c27904fa 0x149c6ea49398576 0x2c4e36f89d6959f)) (q (w 0x294a5b9c6b5142d 0x246470b4b8d9cfe 0xdaa48cc67b0942 0x1a9c5294c6f9cbe) (w 0xa2c0f9821a992f 0xcac3a88cea8517 0xad4675475181d2 0x32a61d9826f064a))) (q (q (w 0x338e39887a3167d 0x173405484a1006d 0x34ba054c5f5025a 0x4d41db83b51622) (w 0x12ec70c4b119c4a 0x4cc03a8e1d0486 0x19626b1c07d00f6 0x36ee1378db98b32)) (q (w 0x3a3a671cce304dd 0x2a613785270152 0x1bbc5678e470075 0x2c42054c26f0152) (w 0x117c6ea4b118a4e 0x2a400c867d08ca 0x2a613785271622 0x119644d86b51145)))))) (q (q (q (q (q (w 0x188471283b5001d 0x24e42324b118c4a 0x441da89349273 0x2464588893908ca) (w 0x149c05486210c4a 0x343c6718dbb04de 0xec01b85708153 0x24d6264870e9233)) (q (w 0x24e63d68b3f04dd 0x1154009828d1d41 0x24640968dd50bea 0x149c0bb8d631c46) (w 0x1eb41378e8f1986 0x2c46054893919c6 0x2609a80091251 0x2448c8455159d))) (q (q (w 0xedc1da8d2f0486 0x330c05485271622 0x24e4671826f1d1e 0x25a44ce8a8c8013) (w 0x138c49a40a9925e 0x4b46ea85f508be 0x9bc74785271c46 0x6449c8ce30f5a)) (q (w 0x22442e6492f8012 0xed410281bf06c2 0x1cd40ee8009125e 0x330c49c87230e4e) (w 0x32a413785271d1e 0x2272004cce31b76 0x6fe451889b0d5e 0x3c0eec28d0e05)))) (q (q (q (w 0x77400842058f5a 0x6fe10281be86c3 0xd840df81dd1c2d 0x2431086250f5a) (w 0x266878dbb04de 0x6fe72c86b50f5d 0x9bc0048db91751 0x3a7a102c9390e6a)) (q (w 0x1cd410285950cb2 0x2613780091272 0xaa102c3b90f09 0x9bc004862317d2) (w 0xae2d586568013 0x300c1c783910986 0x2b4a137c7a10ba6 0x1d21b0c07b00fa))) (q (q (w 0xd8409981771be6 0xe3e6ef8c6286c3 0x1da261ce5b13c9 0x1cc11c822f1c4e) (w 0x165672589ea8473 0x76a311cddf1c4d 0x1eac63e47a184be 0x224665e8a528f5f)) (q (w 0x226e3be8b4f0eb1 0xa4c1ef8ddf0cb9 0x227627e86110e2e 0x2842451c2bd16c1) (w 0x2b0c004492f9d02 0x12e621f84b88013 0x24fa34ec3290d39 0xec4b84939889a))))) (q (q (q (q (w 0xd8469a80130022 0x126c2e2497182ee 0x126e03f807d0a5a 0x267633b86791231) (w 0x22d23d1c7a3161d 0x36fc57748b58e62 0x2ad455f88ed025a 0xd860bb836112e2)) (q (w 0x171434c84130075 0x4c22681dc92e3 0x25c46618d630d32 0x241b088ed0a5a) (w 0x7763d688b502ee 0x440998e23165d 0x243d681dd15ce 0x19e401c88e483bb))) (q (q (w 0x1b1c2e243618cee 0x1c3c38b84c907ca 0x1e462987ad177a 0x12a434c845709c6) (w 0x241b081dd0d36 0x23b20eec8b502ee 0x23da1f2c52d0a5e 0x57c49446c79cea)) (q (w 0x99a472c5f50486 0x99e4ee8a5b0cce 0x77400483b70129 0x173422b8e6691ef) (w 0xf9447b84a90d32 0x53c1b549298012 0x1c5c1ef83db07aa 0x248407883310f5a)))) (q (q (q (w 0x7f40d781b51a56 0x1a6c57b869903e2 0x2b9c47b807d177e 0x24a400a80190576) (w 0x1ca0a7c00903ba 0x23920eec1350d8e 0x1734661807f0922 0xd8409a807303ba)) (q (w 0x53c39486790cea 0x9ba039c009116a 0x169c22e414f8e62 0x1bc436a426f8e92) (w 0x149c1374331846e 0xcc41c786230e4a 0x1c42137c7ab111a 0x188c3d5825900a6))) (q (q (w 0x9bc0ee897111da 0xd8600483e500e6 0x1d221c7c6990011 0x25432983650e4e) (w 0x1ec1438717045e 0x104c1c742878f56 0x25c41b082871c3a 0xf940ee88ed0c46)) (q (w 0xa1e039800904de 0x4cc466872519a1 0xa1c00c8ae70022 0x1cc00487ab04de) (w 0x96c6ef802a84df 0x1eac27e87170e1e 0x5da015c07304de 0x6fa0bbc079113a))))))) (q (q (q (q (q (q (w 0x5dc0ee807700ea 0x1eac3a485a71c82 0x1ca433b86790cea 0x1cc0a7802b0e46) (w 0x9d434d402b8012 0x385400788ec80e7 0x2b941b6414f8c2a 0x18dc6b0869882ef)) (q (w 0x3600688a283bb 0x9be4f284c30ab1 0x2a22127c24f0485 0x1de2143c32502e2) (w 0x194472b4361979e 0xe3e146871718ce 0x2c2c1c78011029d 0x7740068464829f))) (q (q (w 0x114c6dc8459012a 0x2c2c34c814f0c6e 0x3600487ad0056 0x340a7cae70021) (w 0x36004802b1616 0x5da0eec0190015 0x5de03d8075057a 0x6d434f8d0f08b9)) (q (w 0x2c2c0bb82bb06da 0x624461828703ba 0xac30a86250266 0x776004800d00f6) (w 0xa1c0ee8df30015 0x230c0c4813300f6 0x3430a80090c4a 0x1c94597400d8056)))) (q (q (q (w 0x2cba006c7ad001a 0x34391802b8f5a 0x37e471488e6801b 0x77600680090f26) (w 0x340ee862917d1 0x103408486da83bb 0x1cba084c40d0dae 0x1b7c52e42878cee)) (q (w 0x34c389438f94ae 0x11960c8889487cb 0x98a248c79b1a8d 0x83e14783ef041e) (w 0x1e02131c6b11c61 0x4c446644c38f36 0x27541ba8a528263 0x87412f87128b4f))) (q (q (w 0x1ac450846238522 0x33c16f46518d4a 0x1b1e27787128ca7 0xa4614881d70439) (w 0x2ba23a4c6a71429 0x12bc31e47ab8b3e 0x2f74430848c912b 0x169e2d389fe891b)) (q (w 0x252a1f3c33907cd 0x1cec4bb4861851e 0xc9c020828a913b 0x1a944738b429147) (w 0x11ec24888819102 0x26ba45ac6290c4e 0x168c5f648cd8d66 0x23de3cd820491cb))))) (q (q (q (q (w 0x1c4a098c13117fd 0x22d4261492989f6 0x239c6f48896916b 0x25de35889f492e3) (w 0x1d4a52dc6671259 0x55c1d04a8d82ca 0xfdc5de8c7704c2 0x5942a34abf87e2)) (q (w 0x2b4e3528a44959f 0x18f431f84d11519 0x307c15f8bad1276 0x238c5998b751156) (w 0x354249dc50b11b2 0xbc2a34a8d8cea 0x189c314888095cb 0x239c00448818922))) (q (q (w 0x189c31484911102 0x199c19b4627916a 0x22060d981da8c53 0x1a12300c6011a11) (w 0x2fbc55248b58542 0x2de448486010fca 0x357c47782a50546 0x25ac498838f17a2)) (q (w 0x295c336850b1342 0x112c67f48e794ba 0x2ba62c18ad2954b 0x2ff2577c4251429) (w 0x17f415f4b0f8cf2 0xbc0b489588bfb 0xa6449641698066 0x111622285fc9623)))) (q (q (q (w 0x35522fec2510485 0x19e446a4b2f81c2 0xc3458848d58e46 0x130a5a1c6671623) (w 0x6bc10346278c4e 0x1e6c5cf4b4f9296 0x2ea60da820096c3 0x11725e7c3c30f11)) (q (w 0x644737445d8826 0x2fb636e8c3697d3 0x2d4e4418b5305e1 0x2fbe12d826107e9) (w 0x241637889050e21 0x1a82577caef1449 0x38c6bf4bff83be 0x31f60c283d29807))) (q (q (w 0x294451988e71491 0x3c2473ca2513de 0x11862308ca9802e 0x86265ec4c70e31) (w 0xdc07881d303de 0x81c03d80f099a3 0x1182671c2b3055a 0x1186103807f00f6)) (q (w 0x7cc632844919a1 0x338c2308bc301c2 0xa5410d894b035e 0x3192671c3390082) (w 0x112c07380371726 0x10467180e3089e 0x363c02f4b938672 0x65c25f8ce398ee)))))) (q (q (q (q (q (w 0x1043f1848108fe 0x2ab41f74d098672 0x1fc03d82890436 0xfbc17e82069a5f) (w 0x1c4a17ecd2f0436 0x11f42638d63852a 0x31dc02085011726 0x2a4c4a581af05fa)) (q (w 0x3ec19c8041052a 0x294c3528a5c9727 0x363e26387129aff 0xa5423b4dbb88fa) (w 0x13dc23e4477898e 0x1a7a6eac4511b7f 0x35541f7844d041a 0x319406f818500ea))) (q (q (w 0x237407d82df1a5e 0x3dc5c983390082 0x1134280847c81f7 0x86a6f4c0df00ea) (w 0x37526f9c1f50512 0x37e65c9804108ee 0x5c21a84fb08f9 0x31942288bc701e2)) (q (w 0x1cac6ed4e159be6 0xb7c106869f0e46 0x11446fc8c771c2a 0x3dc2cb85a318ca) (w 0x10419c8b931be6 0x31dc23b8de881ef 0x237407b807d01f6 0x3de19c80411726)))) (q (q (q (w 0x12fc63b8e7700bd 0x1134065848108fe 0x6140c880750fc6 0x10446e80f701be) (w 0x2d1c07840df8672 0x33c06084111696 0x37c63284511a12 0x3dc19c80411be6)) (q (w 0x17c14782fc81bf 0x3ee053842b18ee 0x44668844f1801 0xbf600c81d31722) (w 0x112c632828b01e1 0x29c07d847f0892 0x30406580f305fa 0x3dc19c8041019e))) (q (q (w 0x159c48c40f181be 0x1184071844b0aca 0x252c10d81d303e6 0x37c19c80410512) (w 0x2baa079c0f71a12 0x334400a80e1040e 0x3cc632844f0892 0xce402080f11a12)) (q (w 0x1faa078c0df01ee 0x39418f818505ba 0x6443f1804101be 0x3ce07880f70672) (w 0x23407980191811 0x3c403e80e70322 0x23606f80f70082 0x37e286850b1455))))) (q (q (q (q (w 0x65c3f140f18a7a 0x3de19c80cb01e7 0x218207dc4c90bdd 0x189c31b41f383ae) (w 0x14a42b642078c62 0x33c60042fd840e 0x10419c808d021a 0x74c5c880108823)) (q (w 0x2e2c17e8410889f 0x10404683e70322 0x2e2c103844f1c66 0x10419c810d0182) (w 0x313c04683e70322 0x112401c42fd8082 0x86c4a58481035e 0xce4020829509f6))) (q (q (w 0x10419c810d0182 0x112c70d4411811a 0x140402f44618ade 0x2f7c659831f03ae) (w 0x118401d844d0026 0xbf42088191089e 0xce408680c101ee 0xee04683e70082)) (q (w 0x11fc25f829100bd 0x4c600431f9966 0xce408680cf1be6 0x2341f381910082) (w 0xec18f803b0822 0xbf4208844f08c2 0x3dc1f380c10322 0x23419c8041021a)))) (q (q (q (w 0x11f421580388077 0x10414a85011526 0x104148805f0672 0xce422780f78672) (w 0x14046dd42fd8082 0x3040078ce30512 0xa2619c804105fa 0xce40208b4f0435)) (q (w 0xb741de846485fb 0x1ec14a894b05fa 0x10419c8191020e 0x65c62a42dd811a) (w 0xc7e04683390196 0x11f457a83e31979 0x315414a84f705fa 0x23419c804119c6))) (q (q (w 0xc7c16e828900fe 0x252c0d780f68513 0xce402082950436 0xa2614480c1063e) (w 0xafc35285ff14a9 0x30bc569850b153a 0x28946d0878e85bb 0x2eec51942dd85ba)) (q (w 0x301c17e42dd85ba 0xa5416e8b570f36 0x234144843908e6 0x168c2d485ad0ae6) (w 0x252a144c03b0b2e 0xce462a82df07d2 0xfb463342dd811a 0xce462a831f19c6)))))))) (q (q (q (q (q (q (q (w 0x2dc16e820d011a 0x81c3c443e78512 0x2d5c17e807f04fa 0xec2cb85a9011a) (w 0x22ac31f8ad284fb 0x32346bf875711e6 0x1bbc26485c511ce 0x1c4c20a84130dba)) (q (w 0x99431980f70a02 0x165c2b98af505fa 0x62c18f8ce30b46 0x64416e820d04fa) (w 0xce414480b718aa 0xec2d685a9011a 0x11246df420d8072 0xe4215820d155a))) (q (q (w 0x64418f8ce30082 0xce414480b718aa 0xb740e98aeb011a 0xce414480b70082) (w 0x28d45c38a408073 0xb7631f8a44841b 0x2b5404083771691 0x142c45388a51612)) (q (w 0x28bc52a89ff05ba 0x26644b28a21148a 0x1f1c38942dd8d4a 0x17dc616847d1b2e) (w 0x129c09a815505ba 0x251c17e41558a02 0x35fc0aa813b162a 0xb8c13e8725016a)))) (q (q (q (w 0xacc14a8a9307ce 0x31540c581910072 0xa2400f80b719c6 0x15cc04683390082) (w 0x165c18f85a30b52 0x17ba01cc03b0b5a 0x2a7c73289570982 0x16a419c8295151e)) (q (w 0xe5c18f803b0b46 0x375201cc0390e72 0x3a1a01dc5011b1e 0x41c06080f7089a) (w 0x252c01d890d0322 0x7cc02f829515d6 0xc7c01c8df311ba 0xe619c8041011a))) (q (q (w 0x2bac4a581f103b5 0x10401c82950672 0x37c7368a268077 0x23fc40d8b091156) (w 0x32343be88fd11f6 0x223433182670262 0xe8c23e84ef0d32 0x23600b8adb0312)) (q (w 0x1dac04684730c45 0x165c0838027015a 0x1e9c3d885730b46 0x5ec0c283b70786) (w 0x94412e820f07f2 0x1c2401d805904be 0x252c0f8890d0322 0xe414a8aeb178e))))) (q (q (q (q (w 0x9e02083391be6 0x86c10c828f03b5 0x151c00284288077 0x21a42858b030ab2) (w 0xb243ad408d8f86 0x3de3918b4a815b 0x220a098c43917e5 0x1ac452f41558ce6)) (q (w 0x83e32c8baa83e7 0x259a128cdab00bd 0x1d5c3ad84ad028a 0x1ce039871684cf) (w 0x285a13ec0df1875 0x1b7c51e4289884a 0x253c53042dd9482 0xdde5a689f0863f))) (q (q (w 0x37e13e80df1435 0x287a13ec607057d 0x23b21f3ca2d0a16 0x1ca4296852f17fa) (w 0x104622b893e87d3 0x319220ac2b11b45 0x17ec520442b922a 0x189c4f3444f94c2)) (q (w 0x115e2ff85f913e6 0x16e45ec84d9091d 0x1a12002c0050132 0x334c441409b8136) (w 0x1fcc04d80bd0592 0x52c25987d50f82 0x1d6c3ab853b049a 0x26e5848ad90a1a)))) (q (q (q (w 0x11864c886271351 0x1de223bc4e50935 0x308457e447d8fb6 0x159c34c447f88a6) (w 0x1ca46c6899c8937 0x53c01b44d98d32 0x2cd201bc0e701c6 0x1ccc59b45478b1e)) (q (w 0x1a9444b45598b4a 0x15be3d38b388acb 0x6fa29cc53905ad 0x3c01a8aed1a1e) (w 0x3e48680130022 0xd6a008c5f71285 0x30e2009cd290c0e 0x1d4c31f4035852a))) (q (q (w 0x15921adc347037f 0x225429d4565801e 0x16e600789708b1f 0x1d62318c6e50ead) (w 0x3a319c6e706f6 0x1e5c6a38a7b1a9a 0x19ce5b2899e801f 0x1b9e56a885d1a21)) (q (w 0x26121e8c3d10b71 0x1c264ba89a11906 0x2c5a3b5c57d0c7d 0xe5c1f947898672) (w 0x9c43be478f865e 0x1544a447c78ef2 0x16ca018c02f0062 0x52c34046bf8d7e)))))) (q (q (q (q (q (w 0x71c0018d3905a6 0x1a0646b8e628007 0x1f6e3038b7b1a49 0x1f8e6928ac91a51) (w 0x802430c50d1ab9 0x122c2d94895835e 0x225e15182a50f76 0x16e246bcae31285)) (q (w 0x18ac31684531a2e 0x239e33a895e91bb 0x101c256824b19bd 0xd442d9875d0356) (w 0x212c44f88ef06a6 0x37dc62684468357 0x1e6c3c0808309d2 0x1c942aa424b8cea))) (q (q (w 0x2a441f944078a9a 0x104c69544478f52 0x253c44686d30e1e 0x343c19e874b0e46) (w 0x7dc20044138dba 0x2ef41db83f48a9b 0x24363588a188aab 0x246637785030e1d)) (q (w 0x1bbc38984b711cd 0x2e6401348e780b6 0x3a2c52649478cea 0x297c4a3890c929f) (w 0x25c61748dda928f 0x148c3b281d311d9 0x1d9639d872d0a4a 0x1d946a8882512e1)))) (q (q (q (w 0x1d9606786750e76 0x1de03c80770b71 0xcb403cc0cf19c5 0x209654a87651982) (w 0x1cec41284c91c09 0x330403c48258e5a 0x1d9454a8825098e 0x31dc1284079865a)) (q (w 0xa1a128c32d1772 0xa1e03c873b0a46 0xa1c03ac07500ed 0xa1e6b78d6480ef) (w 0x1cec06485250aa5 0x1d9614a82168aa7 0x1dc412c1f103a6 0x131c2648553065a))) (q (q (w 0x1f6a03bc07904a2 0x62444440798a26 0x14bc2968074898f 0x1a8c2638aac8a5b) (w 0x56473244c79b0e 0xa543d38a9f15e2 0x16e2297c397065a 0xedc1b24553876e)) (q (w 0x22262fd8a1e8fb7 0xe041db812f164d 0x23b66c3845b0b72 0x15a24b8c50d0bd9) (w 0x19dc22c856d0936 0xf0c1e085648937 0x15a63d88e708acb 0x26764f4894313f9))))) (q (q (q (q (w 0xd924f9c23f1cc1 0x2ef41b34a4d870e 0x31e0638074953b 0x16e2564c5fb17c1) (w 0x29ac649462d8c5a 0xf161e28bb295d7 0x14ae295852900e9 0x2bc61508cb71915)) (q (w 0x1d5a58bc2af06d5 0x19e434d4b1f963e 0x324c597869a964f 0x2cd61938b2f83ee) (w 0x1d259bcd2b0e2d 0x187c2dc42bd857a 0x31403a461f8c3a 0xac41598074818b))) (q (q (w 0xace0c482068563 0x326c2ff862713b9 0x3ec3b74b39939e 0x1ea43b940fb8ee2) (w 0x2d3604289ee8ee3 0x2d3e0cd85a90cc1 0x1db25b2c28d1b35 0x140c37b865d02e2)) (q (w 0x66c1de84470bce 0x1dcc1ea8dfa82e3 0x63e1cc818e96f7 0xa6c531ca63137d) (w 0x1df44d886ed11fa 0x17dc1d183b316f6 0x111c37b80ea96f7 0x187456689c516f6)))) (q (q (q (w 0x198432e85930b3e 0x2d940b885b909fa 0x119c13e44478336 0x9f655c8b790a76) (w 0x1f1c256816d0389 0x16cc3ad87571a4a 0x227c47788fd0b6a 0x26d44dc89c504fa)) (q (w 0x184430e89b7159a 0x15cc2c9859f0bee 0x2d3c330865d1366 0x66c483897509fa) (w 0x342c68d427d9386 0x339c1d0461d8336 0x2484083815b16f7 0xfdc12c861d0b52))) (q (q (w 0x16e41de80e507e6 0x2d944d6844704fa 0x9645bd41078336 0xfcc1fb815f04b3) (w 0x66c1de80e502e2 0x9641fb4171820e 0x36d212cc15f0336 0x41c029825907aa)) (q (w 0x2d940b885b909fa 0x17dc71042598336 0x2b54692877d136e 0x377c3e289b911d2) (w 0xecc14989c51362 0xfcc1fc83a3077e 0x41c4d689c304b2 0x2d940b885b909fa))))))) (q (q (q (q (q (q (w 0x63c2f442598336 0xefc3f189c4831f 0x17dc1e4427d8746 0x2de46948bad138a) (w 0x57c3ad83a111de 0x26e413e83f306de 0x15e40c789c31bbe 0xfe40298b3c84fb)) (q (w 0x3a44db827d0526 0x16e427e825901aa 0x63c5b289b502e2 0x197a0b8c19b020e) (w 0xef42dc84fd1bf6 0xa4c1fc83f700a6 0x41c0b8859f0bca 0xc343d8819b16ca))) (q (q (w 0x41e4d68309191e 0x5c66218d671195 0x9a20c7c7a70a61 0xa4c4df83ef0316) (w 0x17fc2be805f06f2 0x27141848ceb136e 0x4b40c789c31376 0x26c41d982b51af6)) (q (w 0x323c0838627009e 0x2bcc3e58a8884b3 0x170c12c85d70e7a 0x323c0c7873f1af6) (w 0x41c313804f1362 0x1f1c567863e84b3 0x20445589371606 0x9a655c8b7915aa)))) (q (q (q (w 0x23a447989b5159a 0x2ef43ad85d711de 0x63c4e1825906de 0x15f418689751282) (w 0xad467589b70bfe 0x13c4d883b30612 0x189c4e28c8f135a 0x23ca0c7c1071376)) (q (w 0x1d6c47788e904d2 0x25d44a089b5159a 0x36a12cc9b70bfe 0x63426e8c1f16f2) (w 0x21643fe881100da 0x2d243e38167075e 0x18da036c5ff176a 0x1254713842f0996))) (q (q (w 0x1574346819d1196 0x203c0c6816102ca 0x1b7411087d50f82 0x2de4584875918e2) (w 0x250403688fd11f6 0x63c2ff890712ea 0x9645de84a70706 0x15f41b783871386)) (q (w 0xc2415a8ceb136e 0x323c02789b10766 0x41c4dd8627138a 0x26fa036c9ad061a) (w 0xd7436b80db8dbe 0x58636e85210b96 0x5860b0849901b5 0x67638983eb0e1d))))) (q (q (q (q (w 0x2bcc10387cb1615 0x67425e85c502c6 0x23cc455864309de 0x148403681610eb2) (w 0x2ef41c389c304b2 0x17fc2be830d06de 0xc2415a8ceb136e 0x26b402789b10766)) (q (w 0x26ec31389c5191e 0x90a036c18f020e 0x5866e382ff03fa 0x2ad40b086a51379) (w 0x58e1d982b504aa 0x16e446584770e25 0x371c0b082930466 0x4cc0b1817115e6))) (q (q (w 0x1b46bd8365025a 0xecc18482b5031e 0x323c4d6804f1362 0xc02036c1070c4e) (w 0xecc03680e181c2 0x189c02789b1056a 0x1b60838c8f0612 0x1bf4276849d137d)) (q (w 0x26cc27d84490026 0x271431786ab0b72 0xc144cd80d501ca 0x33ac4db857d0406) (w 0x26f44dd89b9056a 0x271437e801282c3 0xc144cd89bf01aa 0x58e13c823d0027)))) (q (q (q (w 0x26b418481611195 0x323c1d9806d020e 0x8fc0da801282c3 0x26e44de816302c2) (w 0x33ac4db857d00da 0xecc07081071376 0x4e1848c8f056a 0x16e40fe84111195)) (q (w 0x4c6e38bc305fe 0xc244d682b501c2 0xda2009cc8f0766 0x1d6c2da836f0226) (w 0x348a070cb0910f2 0x270c070889319c2 0x17e42898013149a 0xecc67589b70afa))) (q (q (w 0x26ec6478309056a 0x4e03689b9020e 0x4c4d88d1f009d 0xfda009c107191e) (w 0xfe2036c28d0782 0x1c42070c19b0f62 0xe946e7410784ea 0xd9c0dd824282c3)) (q (w 0x2aca0b1c1531a82 0x6e41004171840e 0x2ffa0c7c6a10d32 0x2d403a41b98872) (w 0x1e7c39887ce816b 0x34cc73983d08377 0x1ad44d7420399b2 0x90e6f28a288467)))))) (q (q (q (q (q (w 0x17402c85ef1b89 0x26e428689b484ab 0x9a64448a1c84b3 0x20b213ac5e71521) (w 0x12245d8427d8536 0xd763948b4a860b 0x94e149825312d9 0x26d21bcc3a50c31)) (q (w 0xf342dc43838d6a 0xca407b874e8743 0x2f1412b81da875f 0x6043c441db9832) (w 0x35445d181370b72 0xfa439185c50b8e 0x1eb414a8ea31186 0xcfc313800d1c82))) (q (q (w 0x94006c0091586 0xf262ac81379b72 0xf464f4845713c9 0x1c420edc32903b5) (w 0x159c60843d58f42 0xe541f743e99b0e 0xadc15c84c6872b 0x116c5f381890ea2)) (q (w 0xfa21f5c59914da 0x1cac3a843e990aa 0x116c1f4818907d6 0xcac2cc8be714da) (w 0x1cb45c4852a87d3 0xfa619580e907d2 0x35521f5cb5b05a5 0xee41f940e381c6)))) (q (q (q (w 0x30743e381be885f 0x2b5404088a7183e 0x17fc4428ad91572 0x1d6c21081c4837f) (w 0x23bc3be87c719de 0x2b6455c8ad5114e 0x15dc2ff8c15110a 0x111e28984b8838b)) (q (w 0x67a224c0cf1b99 0x1fb43f88549101a 0x51c3b540bf817e 0x1f1c2be8097017e) (w 0x2fe0a4876a812f 0x1f1a0a3c24d198d 0x15f446c893b15aa 0x20244328428833f))) (q (q (w 0x18f41fe818d09a2 0x15f415f8c150ed6 0xe5c2978c7487fb 0x56412d805e88af) (w 0x56626483f307e2 0x11de1c38aab0ede 0x125638f85830a79 0x343215dc2bb0579)) (q (w 0xaf62bc850b16fe 0x127628585790101 0x142c2bc8a971a19 0x55c0a689f28973) (w 0x292c2fc8a34829b 0x10453841579482 0xe561968394898f 0x4e200ac0150271))))) (q (q (q (q (w 0x5c09e4139802e 0x2c60588074802f 0x1d209ec2b900e9 0x2ac03a42b98a4a) (w 0x4d609a80748157 0x1d2060c0c100e9 0x3b403a40c38186 0x4be097807481db)) (q (w 0x1d2091c12300e9 0x32403a41298252 0x32615b813c80eb 0x32209ec5230571) (w 0xad41e242b99b12 0x132e2908680878b 0x5da24dc5290935 0xadc4624177825e))) (q (q (w 0x13462948aa4856f 0x2e5a222c5750889 0x1cfc01644dd804a 0x13b62ff8996805b) (w 0x29a091c1230169 0x27fa053c6770cf2 0x1c8c5a585258d4a 0x327c50287311406)) (q (w 0x277c50287311406 0x2b6404d8d188a53 0x14be01c89768137 0x14c630281670c7d) (w 0x327a0c6c1670319 0x1c8c35289ff1696 0x307c666456793be 0x30fc49b8c150442)))) (q (q (q (w 0x224c5bc8ad91612 0xcac18080d50112 0x15d42ff8b490746 0x244c4c0894d0a16) (w 0x1ccc4fb804b0e4e 0x62431a45c3940e 0x242b68be709d6 0xfa42cc80e919d6)) (q (w 0x1ccc39387250656 0x277c2e189f90c33 0x14a42b38a0313fa 0xc043a287828a53) (w 0x2f2a2e1c72701d2 0x1c942e187470c56 0x18763cb80288b87 0x159c50189df0a52))) (q (q (w 0x170e2e186188a53 0x30542128d0f13e9 0x23f455c85c313f2 0x280c39989f70a52) (w 0x14a64ef89fd0ace 0x14a62948b2313bd 0x2c2415e84b30ead 0x151a15ecd0d11b6)) (q (w 0x39222a3c61b01ce 0x38ac4e48295072e 0xfc22b3c9df061a 0x123a2e1c3bf0642) (w 0x16cc002811f00d2 0x1b7c002c50d0b6a 0x21bc3ff85b307fe 0x12cc4c0824d0faa))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c0a5853b0eae 0x1a6489850d0a7a 0xfda259cad51839 0x280a31bc19b0646) (w 0x1a450246818d62 0x1bf6687883c80d3 0x1d162fc878b0ecd 0x1d1e07680ef029d)) (q (w 0x1e0c3a7c27f1565 0x1d2c29481bf140e 0x109460a833d0f5a 0x1bf418989f7129a) (w 0x36bc4fe8025140a 0x27d42d5859913f2 0x35cc2d685730626 0xace27482b28a53))) (q (q (w 0x14143d8807315ed 0xeec6e346fd8e46 0x1c9c59a8c9e8ea3 0x1d9e4ef85291406) (w 0x1e6c2488cc915ed 0x14bc4e4478b8e46 0x1acc3a189b1061a 0xb5a297c5291406)) (q (w 0xc3404b802719ee 0x1cec4e48adb1732 0x2534502819f13ee 0x17fc17587231302) (w 0x2dd456a88db1062 0x238c45588d90966 0x15f43c58a070a5e 0x27f44fc85291406)))) (q (q (q (w 0x256c4fb40978ece 0x23645ba80970e6e 0x27f42be85ff0a5e 0x27e439185291406) (w 0x25e3c58a070ece 0x199c5008c3d01d5 0x159c56d89f7125a 0x14a450187390e6e)) (q (w 0x26c4fd452f8f62 0x26044a68e370c2a 0x159e50287b11226 0x6243ad829317a9) (w 0x166c685865f0bca 0x14bc502856713ee 0x1ec437e8505032a 0x25c3b382eb13f2))) (q (q (w 0x1c62297c8db1612 0x17940c4829317de 0x1bf42828d0b1c6e 0x15e44fb819b0f62) (w 0x280c29785678ae6 0x14be04b89f90a52 0xc3471580391391 0x166e17585291406)) (q (w 0x280c29785670e85 0x166c04b89f90a52 0x25e3918b470ece 0x25c4ff852917b5) (w 0x66c3d88788812f 0x159e56b8d248a5f 0x356438987b106c5 0x24140d2459b852a))))) (q (q (q (q (w 0x15920d2c7230802 0x1e0c3c086d309d2 0x1a022b2c7230f36 0x25e04b89f50a52) (w 0x4e2219c4c50865 0x5232fc0af02fe 0x1c3a0bfc65f02fe 0x1394261465f89f6)) (q (w 0x17a340c79b0e1e 0xfcc1f881990526 0x16e237ec7b118ee 0xe3a1dec3bb077a) (w 0x2dca3b3cac710e6 0x276c188838f1a1e 0x284a3b3c9c30ece 0x1b7c511479f8dbe))) (q (q (w 0xe3c6878baa8f43 0x1d9c06d8b130622 0x1a6427185b88f97 0x1c9c5e1870f1016) (w 0x1eb43e5874b0e46 0xc2c1888377071e 0x36c18486dd1626 0x1f3e56387cb8ece)) (q (w 0x19523f1c6df1461 0x16a4685460d8c1a 0x1fc636f8a468cab 0x1ff63e78af3071d) (w 0x36c3ffc6b70f3d 0x35bc36e83e11252 0xe3c18783770f96 0x20263b380db0f9e)))) (q (q (q (w 0x35bc404865f0ffd 0xc3c1bb87cb0dba 0x1d9c06d87cf071e 0x7f42088d688fff) (w 0x371c17f85b90823 0x1ff45e187ff15ea 0xe3c1878377055a 0x1d9c06d87cb0f9e)) (q (w 0x17fc3f847678612 0x1b7c37580a88f97 0x324c22c80c88153 0xda3e7c0e915d6) (w 0x14aa01bc45908b6 0x1a623fec72914de 0x38e3fe856d01c6 0x5523e7c3270f9d))) (q (q (w 0x116c3a341558546 0x353c2dc474788b2 0x3b646880ec8fff 0x20263d88d270ffd) (w 0x4dc407c04f0a51 0x20463138ac703ba 0x356241ec6df1c19 0x2e0a42ac6dd0f5a)) (q (w 0x1b7c52748598f5a 0x21be58287e290cb 0x21543b388e101b5 0x1ac43cf48558eaa) (w 0x1c563cd87149113 0x1c4a3dfc2950f7d 0x9dc1458d1708ea 0x30a464981850b72)))))) (q (q (q (q (q (w 0xc9c0fb89150572 0xf8438944758dba 0x3014295853e9187 0x24fc6b4453f88a6) (w 0x53c6b448c5980a 0x2314228844d01ca 0x232e359838e918b 0x232a470c6b301b5)) (q (w 0x36c1de83010656 0x2314064875508ea 0x23161e381768657 0x1e7c49c832b0f3d) (w 0x2e64391826a8657 0xe3a195c32b0f3e 0x1e7c23a832b11c2 0x1ebc41e432b8eaa))) (q (q (w 0x20f6395869888eb 0xc94465c6b7071d 0x20f46be830101b6 0xbea41ec7550656) (w 0x1eb438742fb8e56 0x35f406d86b7071e 0x20f41de84e505f6 0xcac36e87550ae2)) (q (w 0x2a217dcc050a56 0x3b417d483d8f8e 0x7dc35040ed980a 0x185c30d85b885f7) (w 0x23862c38b1c8c37 0x232a489cd6d01d9 0x1d1c183493b8eaa 0x3b422c80c903fe)))) (q (q (q (w 0xfa449d41ff9226 0xc1c0fb80db0656 0x32448981ff01de 0x306a076c0ed08b2) (w 0x2d2c14a82fb0cee 0x7fe5e185b881df 0x1c8c393869909c6 0x1b743d681870e1e)) (q (w 0x1d1c39387508e8f 0x36c4658325030e 0xcac23180ed01de 0x2c32076c6dd0eaa) (w 0x2a402286df12d2 0x2ca43be86e90c0a 0x1ba4636883c8153 0x1d1e0998a828657))) (q (q (w 0x19e43a8cbbf029d 0x17a41ec8d1026a 0x8bc11c87130982 0x8be2dc8207051a) (w 0x245427d8d6300e1 0x8bc03f86b10f3e 0x2a0c1b2812d107a 0x202407682af0702)) (q (w 0x1bac447422f8dba 0x307c3e380310dea 0x2b5441c84b31156 0x1d0c46c88e31666) (w 0x1ba43e5857d0506 0xddc186831f0fe2 0x13042e542398eaa 0x2ef40ce850106c6))))) (q (q (q (q (w 0x234441e82bb06ce 0x2c4c11c87e30a4e 0x1b7440480ed045e 0x230c32f422f8c4e) (w 0x16e4358879f09f6 0x8be36e822f076a 0x2c4c3cf80390ecd 0x15f411c86b111ae)) (q (w 0xc7c3f883770f96 0x13ec2dc42838eaa 0x1bd614a8d170e26 0x9943b088fd0151) (w 0x1bd43b382011916 0x2d1c350867903be 0xe943f8869308a6 0x1f8c3aa8377063e))) (q (q (w 0x189c1178e090506 0x8be07686dd1012 0x236441c8ce90151 0xe943f886930e86) (w 0x3b41bb8e090542 0x8bc44440a98eaa 0x13bc70089a2845f 0xa5438980391b52)) (q (w 0x1fc436e87550ece 0x35428487d28deb 0x19bc5a9879f0ae6 0xdbc37a88e111ae) (w 0x2c2445582b10eb6 0x23ec47f88d10ec2 0x250c58987e311fa 0x17ec1d283790506)))) (q (q (q (w 0x1fc411782dd0eea 0xddc15086dd1012 0x1ffa141c75501da 0x1e7a337c79b0d02) (w 0x161c3f187a11aa6 0x1e82340c57d0b06 0x2a4c6f8879f0ce6 0x1d9c18681f51626)) (q (w 0x22a459987430612 0xa3438984ef1346 0x8bc16e80ed06ee 0x19bc18f82831c12) (w 0x20243f886810eaa 0x139426c422f8dba 0x19e410087bf0ce7 0x3b422d8bbf0d42))) (q (q (w 0x1c237ac22f0b72 0x245438987bf07c2 0x1e7c1c084fb0cbe 0x1f8c11c86b11626) (w 0x382411785b90dea 0x2024337831f0506 0x1c607686dd0eaa 0x22ac60f83470655)) (q (w 0x23644718b3315aa 0x9c444422f8bf6 0x8bc3a182838ece 0x1f43aa80ed06ee) (w 0xa0a117c68100e2 0xa0e038807d0eaa 0xaec11c88d10fc5 0x4cc3a383671626))))))) (q (q (q (q (q (q (w 0x1d6c054836f076e 0x236c46c8b0915aa 0x1c407682830e86 0xb743ba86810c76) (w 0x1d0a054c755045e 0x17dc3b384ef19ca 0x1e6c5e78d590e1e 0x1d5434080a9063e)) (q (w 0x2222038c0710dba 0x1fc43d8870f0a0a 0x1e02038c6dd00e2 0x2a63cc8c0d0c3e) (w 0x1d540388ac3071d 0x1f8c27a879e81db 0x1c41c785990b5a 0x204416e8b810eaa))) (q (q (w 0x3b43f888570f42 0xe3c36e870f09de 0xe3c3d6875500e2 0x2042038c75500e2) (w 0x3b63d68ac310ae 0x1c52117c6a7149d 0x17943d5423989fa 0xcae03888648507)) (q (w 0x1ec414a85050e31 0xede352832a86ef 0x2843ea83491b15 0x394444185b502ca) (w 0x144c2ae80bf0ed6 0x18b205fc8790afa 0x93405f41658c56 0x2c245ba88ab0eb6)))) (q (q (q (w 0x17e446d88d911c6 0x2f9c62785b8817f 0x228c207852b0322 0xc842cb8041056e) (w 0x112c21688e4856f 0x103e061810c87c3 0x343c3cf86df045d 0x1d541db838f00e2)) (q (w 0x2bf46188baa845f 0x21543f18b130096 0x81429480710bf2 0xedc1c785f70f5a) (w 0x112e3aa862705ba 0x1fc46ba86a70f3d 0xedc1c7832b0896 0x17fc437444b8eaa))) (q (q (w 0xe3c225831f0f5a 0x36a27ac755076e 0x1fc42ce86590d52 0xedc1c7832b09ea) (w 0x35d423a40db8eaa 0x2416e85fb0fe2 0x1c4225831f01b6 0x1c63aa83b7071e)) (q (w 0x8ca06dc31d1a85 0x7e44f082cd067e 0xe843c241f99a1e 0x23f463687d68467) (w 0x9fc3c042cd91de 0xf0430f42dd8f06 0x1e5418fc7830f02 0x13c0ee85288657))))) (q (q (q (q (w 0xe860668406867f 0x34a2225c43918d5 0x2b1223ac88516ea 0x1d4429544f591ba) (w 0x13ac350459d8e52 0xafc6f788928c57 0x1e5c16e8d448c5b 0x15560ca85548cdf)) (q (w 0x3a72340c9390561 0xaec39746f59a1e 0x48e05281228e2b 0x8c636a82310711) (w 0x56e12e815b00bd 0xc021c4c0c30aa1 0xbd2180cdc716aa 0x4cc55142f583c2))) (q (q (w 0xfdc0298d708e33 0xa343d8819b01c2 0x1cbe313895c87ef 0x26123a3c6a517c9) (w 0x24c453c47518d62 0x1b430f476792d6 0x18de3d8863680db 0x381a3b5c4fd0e2d)) (q (w 0xf523c2c59f0b26 0x2bb419a821d035e 0xf5619d87ad052a 0xf543ae81051791) (w 0x2ae452a88ef0826 0x2984646894f119e 0x943d68295001a 0x1bd419d8a191452)))) (q (q (q (w 0x16942d68599146e 0x3432c86f4801b 0x7cc006c6f50f5e 0xcbc07041f39432) (w 0x104e269863e87ab 0x32aa269c2b104a1 0x10b42a845a5801a 0x1c9c55181a48deb)) (q (w 0x17c2b7877302a6 0x138425b85b91522 0x1c44387890504e6 0x19d437686d50da6) (w 0x9ce6878984834b 0x26320bfcc8502fd 0x26a46f685ff0b32 0x265225bc573132a))) (q (q (w 0x1ad413947119586 0xab44d542739006 0x112639d84488f2b 0xab439c83971b61) (w 0x1e8615a8b2a8f3f 0x74e44e81d30279 0x9cc4ba80390ea1 0x1045e287468f7f)) (q (w 0x11402386b1130a 0x19403180610092 0x9cc4ba82950612 0x1efc4bc830d12fa) (w 0x17e42ff84608e8f 0x13563a384d488c3 0x4a402f474788c2 0xa5419c8a928253)))))) (q (q (q (q (q (w 0x1f2e13989750f7f 0x1d423a3c57d0e8d 0x17845f547518f96 0x1c8c33c83888bc3) (w 0x1f2e1c3856e8713 0x2614139803512e9 0x162407147d38d62 0x2634229827312ea)) (q (w 0x26643e989950e8e 0x1f8e35889850d4a 0x160c26a85f719fd 0x14ac22987e31312) (w 0x1ac44c28747131a 0x25d4352899903e2 0x1f4c4ca875104e6 0x9cc337897489ab))) (q (q (w 0x1d1e4d484d51342 0x2684139855912e9 0x944d0475189aa 0x2d145a447d389aa) (w 0x1186043808b08c2 0x2684139865912e9 0x13544d0859909aa 0x206c5b38c6a8fc7)) (q (w 0x15d43e488a916f2 0x26840458ac3132a 0x142c14c874709aa 0x1c423f8c7e3131a) (w 0x26043a688fb170a 0x26243f8899103ba 0x26943a384d51342 0x15643f1898d0fa6)))) (q (q (q (w 0x9cc4ba84d51342 0x1d3434e89808e23 0x12dc23088a70746 0x1f4c4d28775132a) (w 0x15cc3f1898d0e8e 0x25d4388897d075e 0x16ac26a89a104e6 0x2684388897d075e)) (q (w 0x1186139897509aa 0x26842308ac712f1 0x15ec3a2446189aa 0x1d143c98708896f) (w 0x21c19589950aea 0x1245f287e3131a 0x18c0238065008a 0x244c8827300c2))) (q (q (w 0x262426a89a108c2 0x4c415f469d8ea2 0x2de42d68041182a 0x1d1445489851572) (w 0x21c04585750f92 0x1245f2827312ea 0x18c0238065008a 0x26a4303898900c2)) (q (w 0x1d4400489910d3a 0x263426a89a108c2 0x1ebc4ca40458fc6 0x26841398975008a) (w 0x59464a404589aa 0x1e4c16e8140808f 0x1861e8826e8093 0x86c10e81f11159))))) (q (q (q (q (w 0x1c0c271871680c7 0x1eb444682950f5e 0xa54239871680cb 0xcec66a87ad111a) (w 0x9451f406580ca 0x24dc06b8474810f 0x4c63d381a48117 0x27020a0c39718e9)) (q (w 0x4c452886a912ae 0x2a4437680250a02 0x1e9c59e8a84834b 0x9ce0128dfc84df) (w 0x2e9438c8ba70035 0x9bc2df82930b72 0x2a142ef855f0462 0x1c9439187730bd6))) (q (q (w 0x9cc0d2876f0e4e 0x940a089d90262 0x36d200dc7a70dda 0x17ac14982550a0a) (w 0x1e9c376813104e6 0xa645a68a028463 0x227c43b881b04fa 0x29240a985fb0b66)) (q (w 0x143411885e900be 0x2894242801b010e 0x297c3b986650bd6 0x9cc0d2876f0aca) (w 0x1bb43d3814113b2 0x1b4c098802514a2 0x9cc0d2876f0e46 0x6e3d386ed0262)))) (q (q (q (w 0x1c8c00d84bb0da5 0x9cc0d2876f0ee6 0x6e37687a70262 0x4bc092849700bd) (w 0x274a092c23f046e 0x161450d41319672 0x28120d2c57f1416 0x29c17142318eb6)) (q (w 0x7dc18d8ae10d36 0xbbc53f4255855a 0x2b5424e877d0f8e 0x1145ba8bad01ae) (w 0x1c5c13b878284df 0x9de352896a84e7 0x17e4006832b12c1 0x1ebc4a042ef8c0e))) (q (q (w 0x254464189408637 0x252219dc6a70d52 0x1eb413b43d1861a 0x11ce739816488c3) (w 0x36dc0b24475973e 0xcea26ac7830f02 0x250213bc27708c2 0x25442cc81030d6a)) (q (w 0x9dc4b287ad08fe 0x118639789728677 0xbbe2ad808905de 0xcc60a888516ea) (w 0x25642bb850b005e 0x11fe4aa84250676 0x11fc4b086b50635 0x17fc230431b8626)))))))) (q (q (q (q (q (q (w 0xbc01985611a46 0x18fc257814688c3 0x305415481cb0eb6 0x19c481803312de) (w 0x25cc2ff88a511d2 0x2564285857516be 0x1144aa88850676 0x2b44184803080cf)) (q (w 0x22644208067106e 0xc4c4aa8575057e 0x25844b985ff0066 0x2512018c33b12b2) (w 0x316a018c031158e 0x25440188797067a 0xbba018cac30636 0xc4c4aa850b0aea))) (q (q (w 0xc45ba8ac312c2 0xbc019833b12b2 0xc63588950805f 0x38a019c02f12d6) (w 0xcc033c4530b2e 0x114c3fe87b8828f 0xafe03389508397 0x25040e4c02f0391)) (q (w 0xc6e5e18d2c85df 0x25ac4ac857902d1 0x2f1c1e84169805e 0x343401c8295128a) (w 0x25ac033804112b2 0x7244a08955005e 0x25ac018827712ca 0x51c0b4433b805e)))) (q (q (q (w 0x9dc4b288d916ea 0xcec0e4894112aa 0x9dc17d8964828f 0x259415c8d7c82d3) (w 0x2c9c6b4433b84ee 0x7dc0b4844d0676 0x25ac018827712ca 0xafa018c2ef005e)) (q (w 0x51a0b4c9590b0e 0x15f40b44147952a 0xbc4b5827712ca 0xafe66585b882d3) (w 0xbc4b581690e85 0xca0b4c1c91282 0x5a44b0833b806a 0xbba0b4c1c91282))) (q (q (w 0x15f423041c98676 0x23645ba802f12d6 0x7260e4896102d2 0x5a4177c1a111b5) (w 0xeda0b4c14712de 0x25ac13b896518be 0x25640a3896f005e 0x51e0e481690066)) (q (w 0x1040fb8b270075 0xc4418689411292 0x25ac13b8965128a 0x51c1848033005e) (w 0xc3c01c89408077 0x51c01d80311292 0xbe017896b0066 0x1d6c3698a6311dd))))) (q (q (q (q (w 0x144c39484c90976 0x10c44dc8551080e 0x31dc4e182a10996 0xb944d8836f04ba) (w 0x37c46d489b71736 0x1cec4a985a3019e 0x2352018c039065e 0x2b345a3882b014e)) (q (w 0x23bc579881b0a12 0x2bca019cbfb0cce 0x1bbc0ce403b98be 0x66c32a41478a02) (w 0xcc0a389be82d3 0x270c63b836f065e 0x26c41508039072e 0xe44d780310702))) (q (q (w 0x26d412c853c8067 0x1a9449c89bc828f 0x26da0cec0c10072 0x1a645a384391b2a) (w 0xf5444989bb15e6 0x26d448389b90136 0x726022802f0072 0x17fc15486890c59)) (q (w 0x114c1ea89b71376 0xe44da86990872 0x95c0e48627138a 0xb8c39182df1a0e) (w 0xcbc0ce8b9b1386 0xe44d780310066 0x26e20cec03915e6 0xbc4da89070136)))) (q (q (q (w 0xe457941c9808a 0x2b3445a89b084b3 0x1d5c1db8b47069a 0x26d44d78b090392) (w 0x72612c86790072 0x2b344d882a11d31 0x1a2433f803b069a 0x26ea01dc9b5076e)) (q (w 0x9bc2fb85ff1c72 0x241c4db8acd0c1a 0x2d1c13bc02f136a 0x271401d875711d2) (w 0xe412c86790c4e 0x329c5c7869e8077 0x2212154c67908a6 0x1e2c68c89c504ee))) (q (q (w 0xcbc16f82e1016e 0x9de01c8031136a 0xc3e69482ed1a49 0x19e413b81af0d35) (w 0xec4dc832f0552 0x9640e4889311f6 0xe401989af0062 0x12cc137403b833a)) (q (w 0x51c64689c5110a 0x1bdc3d28a8f17f2 0x2bcc15489b7159a 0x2dc01889b5120e) (w 0xe440e805f1736 0xcbc39c82e103aa 0x67401d89c3005e 0xce01c89af0066)))))) (q (q (q (q (q (w 0x141411483f70c35 0xce3a080328077 0x1cb439380cf0de9 0x62431c41478562) (w 0xfcc01d861f1bb2 0x1ec4685822907ee 0x2bca0cec5a90336 0xce01c80330d02)) (q (w 0x1e740cd806d1c6d 0xce359803280db 0x6be28685830c25 0x36a20e4c0391199) (w 0xfdc68541d5828e 0x16e42d4819b0a0a 0x8a619786110c2a 0x42c0498d9d06d5))) (q (q (w 0x38e212cc2af05be 0x32c12c42298452 0x1414685819d0be6 0x8a40cd8039065e) (w 0x6762d48c7703aa 0x67427f8935169d 0x21ca0cec7b10f4a 0x8a647d8b090eb6)) (q (w 0x219c30086ad07f9 0x9de2d181d484b3 0x28142be822f186d 0x8a454d8943133a) (w 0x2d6426484bb0da6 0x10c42a884070e52 0x7545cd836f18ee 0x168c0678df1028e)))) (q (q (q (w 0xcc01c832f0e76 0x1a44fb42298392 0x307c1ad406993f6 0x26a154c02f0f8e) (w 0xb8650f8a39124e 0xcee022802f0552 0x6bc10681430ea5 0x289c5258bd90102)) (q (w 0xeb419d8a41146a 0x2b54455877d0f8e 0x23644718b3310f2 0x37c646874311b6) (w 0x836017873f14ca 0x11dc3c78cc513f9 0x2b54455877d0746 0x1d0c46b88d911c6))) (q (q (w 0x3ea19dc739065e 0x3ee3d38739103a 0x323410687a70675 0x2a6a106c73f14ca) (w 0x3234114820d0072 0x8360ce81c90066 0x832114c0390b49 0x17fc154433b8a0e)) (q (w 0x286c50f8a270966 0x17fc137435b95aa 0x236c56c850b172a 0x236456a883902e6) (w 0xbd21dbc02f0e86 0x1a1428881a701ba 0xedc48f89b7146a 0xd1c3f28a770ff2))))) (q (q (q (q (w 0x5cc47188ab11b6 0x236456a883919d2 0xbd6022802f0e86 0x1d6c3ab8cfd1b3d) (w 0x292c493849d057a 0x5cc67482f5145a 0x2b5446d8b0915b2 0x1143a188d91072)) (q (w 0x2b6455382bd805e 0x341a17ac74311b6 0x184c04b80b7069a 0xbd415e871f0542) (w 0x2ccc46c8cc306b6 0x29943a188e31156 0x39e4631434d8e7e 0xed43be85b90bee))) (q (q (w 0xb7c04986d90746 0x184c04b80b70e32 0x1c9c15e871f0542 0x2b5417a87230e4a) (w 0x29941a6874311b2 0x2364599835b0e7e 0x29943a188e31156 0xa84502434d8e7e)) (q (w 0xe041ad875b057a 0x2ccc46c834d06de 0x238c45588db1612 0xd3639f8a650e86) (w 0xede1b783810461 0x1df46d380710ead 0x25c04986d90746 0x2dc1db82f505be)))) (q (q (q (w 0xaf438f82a10c26 0x236c5848b3306b6 0x238c45588d915aa 0xd3439f8a650e86) (w 0xe419782290676 0x8340ce81c90066 0x132c1c981d480e3 0x1c610680710b46)) (q (w 0x168c0a386b30061 0x51e1c0842e8063 0x292a036c32f00d9 0x270c51a8a2704b2) (w 0x1cfc53280df1482 0x2dd446d887915b2 0x67647188ab11b2 0x2c24118875b02ae))) (w 0x15791b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51176981748309780735544665969199808516),(2,3858478138927570461853956096910640642932310037),(3,15089733908562725355524),(4,136904634491092),(5,8523413675636835025058),(6,17047691390),(7,17114800343),(8,1720497661725335607),(9,810740300024061992),(10,981874339568910491),(11,981891933634003099),(13,16980467832),(14,17717329929),(16,188186834760201105790816354310),(18,2072825),(19,127007419080873),(20,17181958327),(21,2040052),(22,4686017964915714072617),(23,7),(24,959377233696202807),(25,905323592807292985),(26,15101141161),(27,127008023044247),(28,13490364585),(29,8302030247448632959160),(31,11953868503918762827842),(33,12080996517),(34,17),(35,9408879927867479834798),(36,140204444541112),(37,16712114228),(39,1144037462735388731),(40,15089778950057228369924),(41,15906611389),(42,11437233557519181594646),(43,17181958331),(47,13691617436),(48,846818694613259853994939433014),(49,69822439780765996345008264),(50,136904970133673),(51,127008023060649),(52,63145348355381764525327111200929677370),(53,1008898684031033397),(54,140202833682613),(55,15772475463),(56,9371909870277843394681),(57,1153048513368162479),(58,959373385405841557),(59,1067480119575486633),(60,4685882870672667492414),(64,15237582610421116452943),(65,2089147),(66,139100771770522),(67,139102851629146),(68,12618144956902162472982),(69,314464276287901639511500038163),(70,31240734963913968173390586858857147265287748452358),(71,855785096552456355),(72,1062978719843836067),(73,11476992165),(74,1040455772562514078),(75,16443195450),(77,1032479775053573891340244140036),(78,1243039682212888597),(79,12617996333166656446483),(82,968380583385489559),(83,127008827957397),(84,17114603707),(85,106664641708181),(86,1711436581434712085),(87,106663500800151),(88,116011497177239),(89,1765455589385273416),(90,63475763668198435427893396),(94,1243022086335799314),(95,62642404902179053321040163937266008068),(96,106664775925909),(97,117111008805013),(98,873797844385112213),(99,959373384130732181),(100,13020618931),(105,1008921229322191048),(109,959370087005331634),(110,1252047977422446610),(111,119861130461267),(112,123707676098736),(113,1040450275608412329),(117,16980476129),(118,2040027),(119,8707903651965998391465),(120,12544767872494912315412),(121,7969898764534040207508),(122,11363577187812761837597),(123,134705678049449),(125,76472823213871596796551336),(128,12618072894360322195535),(129,140754200232105),(131,140753327480999),(132,129206039650474),(145,532377692656381716642386911380),(146,8670884048183659585691),(147,109963243364404),(148,7527145383217088184475),(149,126455917781044),(151,873801142920011931),(152,1008923976355536948),(154,986394983572717723),(155,136903896236201),(156,981891931754954907),(158,14295916706),(160,140754468831413),(163,9445881486460956614816),(166,1058448727709327517),(167,127007418769566),(170,1878059873988960291),(171,4204033511771684745324311226985325240586305591),(172,9445800440359764328632),(173,112162870960277),(176,115457101728133599696740407),(177,579422738547701204470283468957),(178,140202699579566),(179,210015244001311),(180,15101296841),(183,99135496268606495168954376),(184,9408960997058751873182),(185,115463853326510728799469599),(187,8633950029289935356063),(188,9371954898027645567028),(189,972882535221813384),(191,9445714854924011135127),(193,106663500832919),(195,16712106167),(198,1720533395853025308),(199,1040440377788973224),(206,34439442528433641433696752129674282638660721926199),(207,933445177628180499065159213141),(208,27985420396),(209,8670938099076372938804),(210,963886881912594521),(211,14499523693536048365572),(212,25703719020),(213,38365811911278547342337491973506324064248415698948),(214,128451984121095870547787811),(215,4464548965035050205204),(219,819753550150434983),(220,15502729255),(221,16980582613),(222,8707921659766498508972),(223,6916616149397709028827899896455174),(225,11400367093718708535338),(226,172884213550880037563323307571467543248900),(228,905323592807292982),(229,8523409194030191943849),(232,11437553315291882373142),(233,959382731254808745),(236,94569275629730),(237,75264155491030419136331912),(238,136903896236219),(242,8486511180289757937703),(245,10847144907794660253730),(249,17047289982),(252,16711852086),(253,9408852909016816779440),(255,113261980041390),(256,819750800968704162),(257,1153061709319774391),(258,140754602934459),(259,1008928926440472734),(263,136904634466504),(265,1148531167496405044),(266,55617229322867031479206024),(272,208915598319661),(273,57491281268285435705404506314727538692),(277,16711852233),(279,15704498285),(281,9445881505703886545070),(284,1148547662452744368),(285,140752455327913),(288,29622150964808873845243954),(289,9371900854832250650687),(293,140203505017039),(295,1053939631262097570),(296,959378882964111529),(297,1153044111764578463),(298,9003051542850559189161),(305,900819993112813625),(307,940872211556024814508978601988),(308,8265123246297402040404),(309,136905573867703),(311,562167574102227748247487864639784677851140),(313,140754602819759),(314,139103322218685),(315,117111478780085),(318,1927594522087743541),(319,134705678377151),(321,1153045214564884652),(322,8707782039930974535836),(323,1040444775902650537),(324,1135017065582338117),(325,828762948495548552),(328,828761848849703048),(340,8519557926113873770673244115501086),(341,1873567271356948535),(344,13020602547),(345,1008928926440448191),(347,118210990366889),(348,1040442027123564713),(349,13020651699),(351,140202632396958),(358,571695480457185759645476436605634275753988),(360,13423149177),(365,2892119),(366,140754603122919),(367,846777897163456660),(368,8458319467754625568636437350449158),(371,9003006503005659103389),(372,1058472918173245614),(375,25301065836),(379,6288235297788053268561628898770962),(380,73751227320066710067929236),(381,127006882062505),(382,8486407597498865926313),(384,8523323608043005337778),(386,17780270328602092265278209970992627716),(391,945889557857490451490035671095),(393,2040021),(397,1040455772226904242),(399,17181958369),(405,17114800353),(408,129207784399021),(409,9002857884217955917972),(410,140754199945385),(411,29622150964808873643917362),(415,76775977033004387233333416),(417,15839535273),(419,14094897809208430493775),(421,572025879535640670),(430,127007754477737),(431,3449189),(432,572025879535534140),(433,123159329726664),(443,129757473218729),(444,38388006895682099278700597),(449,116559507521609),(452,69823841877448930570567874),(453,1062978718233223331),(455,1135043461243666541),(456,139101912670395),(458,7010577996310549627037),(462,140754468380845),(464,990910679573102749),(471,1121523315305275561),(472,311984466277931287501548421126),(478,13825990839),(482,1058448729051619482),(484,16711901353),(487,9408879931715770310831),(494,116560783286356),(496,968391031363494057),(498,8707872122370828861616),(499,1008923978503028819),(500,136904701567159),(501,4611956265194912890916),(507,1013431426153382063),(512,15772475558),(513,30830375736082308503060484),(515,990910679573102740),(516,128451984265228652957433923),(517,972891882210779205),(518,13624737989),(519,65289853445964869355618440),(520,1040445325658349719),(521,106397868775002447660253216),(522,1099005316765753507),(523,7768477352751300588094965812428804),(526,6288116494234483464275679225823288),(528,12986944725439729885215),(532,12027736546106405347394),(533,8523301081247567298711),(537,121509458256066),(538,116561924366530),(539,130306356609221),(541,12617996333166656823363),(545,1148554810620690556),(546,12618036870511105581135),(547,255044061207253066430827388981),(548,117110270763172),(549,12618469232568276025431),(551,9372081016405639307359),(555,140754468380841),(558,963883583579685063),(559,1035941177416278210),(562,855787295105949855),(569,1153061707306426551),(570,140754602877111),(573,17114800341),(574,69293757475222517906150688145845387270),(582,3320792278522405650501),(584,2089135),(586,12544330959009425547284),(589,127008090284227),(590,15237582628563058335823),(596,127008761307339),(597,932356736383549611),(601,1860056470931300383),(602,15680218895398507987012),(603,3800466178381640704032),(604,4464535452037144952888),(609,2089182),(611,7969898763984284418198),(615,4259959620605676836568078430245443832916262916),(616,122060220735683),(617,959378883836551337),(618,9445881513402414416087),(620,127008492937414),(622,76472085123385532864782395),(623,1040435979809603753),(627,8744770122915042230432),(630,38386973837479376612474902),(632,479133691420894650916708570637708539510788),(634,9408879927317589729449),(654,123313754401981196552126482),(658,126456320434234),(660,16711630906),(661,14430134434),(662,14698569890),(663,15101051049),(664,14094897809208430493727),(668,762597965935537946531792830500),(671,127008023060663),(674,7969952807730373984392),(675,1040455223410761887),(676,14351918195407746891782),(677,16980345013),(678,129208119910569),(681,113262516986030),(682,9445746387818185621663),(684,16711852201),(691,1697926884614660158),(692,1013431976714698909),(695,139104597401788),(711,871612549930666694057675866189),(714,126457260458038),(717,129755996815529),(718,127008023142558),(720,940939010611273271232007200850),(722,17047027838),(723,9298194943330571042877),(732,13825851550),(734,1711436585125765173),(737,9445881487010645278889),(748,116559507824724),(752,1013428677710028960),(753,1139544861982859477),(754,123709890928812),(756,139103322218668),(758,4685914399168258334775),(766,1053937981793280162),(768,103366736641765695558180895),(773,38387453497865138430525490),(774,115465033918149040544563231),(777,4464508429339667660820),(780,9372067520456876023991),(781,123710025162926),(782,17114800311),(783,140202833862830),(785,936849889174036616),(787,2089179),(788,32342234058941789287006258),(789,127008559980710),(790,3468384250459064942660),(791,1144037465621479638),(792,208915598762061),(793,1711436585058607149),(795,123707810308272),(803,103366625961301253300936735),(805,71335294236809355748401306),(806,139100503318676),(808,15436677241),(809,959370087072440484),(812,16711876777),(813,136903694557236),(815,140753327743177),(823,140204444541097),(824,1896074272699867186),(825,1040449725450019014),(832,127007083372723),(834,15385147555811403907122),(835,1144037464950333535),(838,14351958748145626693636),(842,4611956265194912890900),(863,104576105268813084557533266),(864,123156577591392),(867,15839133777),(868,22885146732),(872,8707921659766834151596),(883,1022595298863129988764430721106),(894,1013422079096586421),(897,1153044663735222448),(898,103366958043230825345597513),(906,1099002567986790587),(912,237501088940082),(932,136352864600167),(934,229256563482677),(935,1148554810620698815),(937,2877899259225504448518),(943,208923115102268),(944,3449143),(945,1531273906991308868),(946,101166412513444),(947,5030334710891531416292169246457872),(948,103367843513966311968006217),(949,140752589545648),(952,1139540463198109884),(962,1117016417209614419),(964,140750240424096),(970,140200014946470),(975,139100503318692),(976,102816686727334),(977,139104933019817),(978,16980385973),(981,1153045214564942037),(983,16711950505),(985,14351864145614343290884),(986,1008921229187940551),(987,14499438098204019703812),(989,14647012050793696116740),(990,14794586003383372529668),(991,13490266278),(992,14794631044877875544068),(993,15089787958356128956422),(994,208915598368821),(995,210015244501039),(997,139104597401787),(998,3547445),(999,127008022913193),(1002,14315015698961427202052),(1003,63140905975321729185755990396451733508),(1004,14610163604140780027908),(1005,846779546229620895),(1006,14942204997467551956996),(1007,8438017250203577189429330403844146),(1008,138555109474428),(1010,14610172612439680614406),(1011,130869835760325128897200163),(1012,127243058301481241373081635),(1013,855787295441494176),(1015,314470019054511214022663528498),(1018,3456766605433942619774236396823993001365864454),(1021,15705358435),(1024,3219739),(1027,3350811),(1029,127008761110703),(1031,9372067508909453508776),(1032,136904231837908),(1033,126034132481866612198375459),(1034,15827792847988184399940),(1035,233103042428978),(1036,227055728476210),(1037,231453774987314),(1038,134152566669469),(1041,210564865810485),(1042,1040432681140428963),(1043,23690453100),(1046,235302065684530),(1048,3416373),(1049,3449141),(1050,103371680990678046988755026),(1052,3383607),(1055,93997598262078939068661795),(1056,3547447),(1059,3383611),(1060,3416379),(1063,3547451),(1064,188185324230183448801647394820),(1067,17181909205),(1068,2040023),(1069,981897980142665818),(1070,3383643),(1071,3514711),(1072,4612172461069321281586),(1075,12765570287405265018909),(1078,3449161),(1080,3219787),(1083,3514715),(1084,3416411),(1086,14094370921041806483550),(1088,124806650757285),(1089,229254751731762),(1091,74961259701105538984828982),(1093,1531272257656758340),(1094,15772475590),(1095,34897276695309809632111743123459251721102380023812),(1096,138553901777020),(1098,819750800968704165),(1099,65969957269496895192327180553950380036),(1101,4686036004055584063548),(1104,968378385771675817),(1109,3514721),(1110,103915929772194),(1112,3416421),(1113,118211795779765),(1115,4605253625684767295239665535438140985753780228),(1116,3416427),(1118,3481963),(1122,8633950027640399478943),(1124,1148556457270567036),(1127,463922444504834121),(1128,15503909059),(1129,129207784521901),(1130,69823841733316148160954516),(1131,38387859308217061452742711),(1135,11363757331797856657449),(1139,129208120090800),(1141,14228742341),(1142,69823399079015672278532258),(1146,4612172441275964235802),(1147,17114579131),(1148,9150593984536293089332),(1154,140753260789933),(1156,8539877397150475430786502351699972),(1158,139651399532665),(1159,819721658540924933),(1160,9002984002601856041117),(1162,127007486189734),(1164,140753260781773),(1166,11363577187812560371741),(1168,13423149193),(1170,4685954936513512489010),(1172,129756265259184),(1174,4464553466435654320178),(1175,9371999958214516793416),(1177,136905573982391),(1179,1531272257522278419),(1182,6789212563826609037448),(1183,15503769795),(1185,1720444882952609847),(1187,9372063011360159899774),(1189,110512731136164),(1193,118211795820725),(1199,129207784521884),(1201,129205166956700),(1203,269893900405549592242462785540),(1208,38387010757991321825665079),(1211,109963646017594),(1213,138553901154425),(1215,1720444883556900943),(1217,4612231013362437890104),(1219,878304192523108507),(1221,94569275646117),(1223,118209782390950),(1225,21103076649220553042591711637287256068),(1231,1531277205727518793),(1233,12987079838376621965392),(1235,11437553315291949621286),(1273,1058449279075770522),(1318,1139515171880190122),(1324,138554169589859),(1325,4464593998832300654642),(1330,1117015867253227609),(1331,1008923977697927257),(1332,4685936913868196036687),(1333,1040440377856123049),(1337,129758144274627),(1338,3121461),(1339,14462598659850004201478),(1341,140754602877135),(1342,1008922878186094661),(1344,1720444884026351671),(1347,604171565474004530247731839138),(1349,14499483139698522718212),(1350,129208119845033),(1352,16980213949),(1354,2072789),(1356,1099007517198532786),(1358,918838790139035802),(1359,16980484252),(1360,3481957),(1364,17114833118),(1366,113262516822174),(1367,1630363545428901930),(1368,1067481769648562348),(1369,17114800350),(1370,15906726044),(1371,129206173786275),(1372,3449173),(1373,11363757331797856657444),(1374,140204713017525),(1375,77380550681814691420242096),(1376,1040449725718405270),(1377,2040033),(1378,1040453574143418569),(1379,2039989),(1380,4686036005156035502171),(1381,1387207645035118597),(1385,126458870571104),(1386,3383679),(1388,3416405),(1389,102266796671027),(1390,16980582625),(1391,3514709),(1393,210564597612600),(1394,23576045938027306615455760),(1395,15503581347),(1396,1035951067718426709),(1399,1117009269243183173),(1400,29621708125842119395303462),(1401,15436415097),(1402,104465887043734),(1403,1040455772226830494),(1404,1720444883154198590),(1405,140200283381914),(1407,562982392772861988),(1408,16980582581),(1409,12617996333166656921622),(1410,140754200223957),(1411,140204712902839),(1412,3416445),(1413,127008761438415),(1414,7748194937405214223364851924860934),(1415,15503532195),(1416,4464553466435654311989),(1418,102816686727318),(1419,846779546430947482),(1420,227057674731582),(1421,187473309876274),(1423,4612172458870298001482),(1424,7139648369266013083201284318920708),(1426,16711950549),(1430,9150639029325103300719),(1431,1040432681274720425),(1432,227064117452862),(1433,3449209),(1435,9445696846024066744496),(1437,210015244394575),(1438,140753327751341),(1439,140754200461527),(1440,22885146684),(1441,4464593998832300646453),(1443,127008761372873),(1444,1720444883154165822),(1445,127008761110697),(1447,1153045214430625993),(1448,3121493),(1451,140200014946454),(1454,93694038668630720082337819),(1455,12544182333624451244061),(1456,17114579127),(1457,98959737905157),(1458,1153022671958958240),(1460,8707921653169563066538),(1461,1558298803491758106),(1462,1098981125765111972),(1463,186922882998277),(1464,193137688850243785514731831302),(1465,138551887888425),(1466,3383639),(1467,136903627808951),(1468,3449175),(1470,38387195238940658578825278),(1473,17181909207),(1474,14093884482798926389303),(1478,1135033563357708412),(1484,127008761307337),(1486,14093884488297558581335),(1488,140751381536944),(1491,8191322758109673889942),(1492,819750801170038951),(1495,1153060609204125853),(1498,1720444884026662999),(1499,1693419986855043128),(1501,126458199482454),(1502,13691756731),(1503,127008761372879),(1504,123708548628649),(1510,17114800318),(1512,25502392427),(1513,103366958029716727928602697),(1515,972891332455989384),(1516,1558297154224300058),(1518,1459212463790161989),(1520,572025879535648862),(1521,7343049350197241128486661276581930),(1524,1153025970024030367),(1525,1013430876934611104),(1526,8744319707418108330040),(1528,14647124667723489001476),(1530,1531272257656758292),(1531,140204444647625),(1532,1148557009576886460),(1533,208915598762044),(1537,1040449722563969175),(1538,127006882062499),(1541,126458064961609),(1542,140754602647727),(1543,981894675970039877),(1545,140754468700341),(1546,1531277205459083332),(1547,1157529020365422758),(1550,1720444882482815007),(1551,15495828025202067570717),(1552,16443564230),(1553,1720444883556851791),(1554,11437233557518980341782),(1555,11585127268431583174682),(1557,209465085984824),(1559,126458065264724),(1561,129207784546506),(1562,129756131041456),(1563,4612231013361833705528),(1564,15101141168),(1568,139653412798585),(1570,563003834994483253),(1571,17114800372),(1572,127008761258179),(1573,129208120033446),(1576,15503999047),(1577,855787295844130979),(1579,129206173687981),(1580,12618469214426132832278),(1582,1153060608666984627),(1583,129208120172745),(1584,9445746380121671336093),(1587,17181548720),(1588,1720444883153936415),(1589,12618144953603694714950),(1590,1720444883153903647),(1591,846779546229661850),(1592,208915598319645),(1593,1153024871049330845),(1594,1153060608666992821),(1595,13691756725),(1596,9445746397716005101728),(1597,963886874597425235),(1598,9371806279240076607639),(1599,116561655308372),(1600,1153025970829394089),(1601,140754200109225),(1602,1153025970560802971),(1603,140752455327920),(1604,25503309949),(1605,11437260581316170539046),(1606,1144037465285902431),(1607,819754099503210553),(1608,12617996334815991488534),(1609,8523224525002509721750),(1611,138553901154377),(1612,119860189937705),(1614,136354072313897),(1615,102265856663610),(1616,1747441190875791432),(1617,119858042708058),(1618,8154307660125851435165),(1619,134705678311625),(1620,963877534856102039),(1622,126458199302230),(1623,117659019452502),(1624,98967321780276),(1626,1531272257522516045),(1628,1098990471412596908),(1629,1878054926186668085),(1631,1008923978503880793),(1632,138554371817629),(1635,22971214034791723016781828),(1636,17181958303),(1637,17114579119),(1638,1724175665335251888982071854546948),(1639,139103993348298),(1641,1751954682080706564),(1643,4683302148164747874172463977097869418901323780),(1645,1153060609204248796),(1646,1932097572764844112),(1649,7527100343922078220436),(1651,12550856854),(1652,115463853326510728799469615),(1654,118210252169394),(1656,1878059874593038386),(1657,11363464596172608782381),(1658,117572721930475793989894150),(1660,14351949740946371952644),(1661,1040435979272667305),(1664,1013428674756788372),(1665,136355146301539),(1666,855786745685754026),(1667,56826302738952798155849876),(1669,1013430876934578336),(1670,1693419986183954488),(1671,2040009),(1673,11363640236558076231700),(1674,56826302738952798155849885),(1675,127006881996969),(1676,1531273906991308820),(1678,1878054926387961875),(1679,2089143),(1680,14429937847),(1681,12618009845614873600022),(1682,1720444882751512638),(1685,963885232645791938),(1687,6936804530264837718152),(1688,990910129817165945),(1689,17114833086),(1690,1062978720179380399),(1691,855784545857093782),(1692,1387139475112747028),(1693,127006143865001),(1694,1720444884026613847),(1695,124808261599429),(1699,17181958319),(1700,17114833071),(1701,140754602934431),(1704,127008761045161),(1705,127008023158985),(1707,1153058410180567209),(1708,17181802665),(1709,990910679573217461),(1710,563009333626552370),(1711,4612172461069052846130),(1712,8523364145386782736542),(1714,1040435979809628329),(1716,106664910143639),(1717,17114579134),(1723,8523418197381021769911),(1724,68623971410890065106101430615932010502),(1725,103366643867802),(1726,1040432131183288470),(1728,28455182444),(1729,127006881923235),(1730,860287595661549730),(1736,990910129817403573),(1737,16980246701),(1740,12544767872494912315460),(1742,117659959255191),(1744,9372063005311704694879),(1745,1099005316765728931),(1746,8486511197879192567903),(1747,9372081019710214209631),(1748,117110606307506),(1750,230905965428798),(1753,1117015867253129305),(1754,129757473276080),(1758,8634031099576356520025),(1760,12618036868861838139465),(1761,9002835366219147919508),(1764,128655343509562),(1765,9371765743541136859193),(1768,777501304935034428973220593690),(1769,9002929941811993804948),(1771,9298167937122211668057),(1772,1144028117624897718),(1774,1135024768069632083),(1776,14020642490993509113976),(1777,8265042167210055508026),(1779,986394981894971547),(1781,1116992771199557683),(1784,14295720117),(1786,8338784108061866098851),(1787,1040455773703495846),(1791,9445579745285922767023),(1792,1008922878186299481),(1793,76171477238712276056703154),(1797,1153024871250649248),(1799,1153051260939116705),(1800,138549740404809),(1801,138551888248956),(1804,918838790138970266),(1807,4605416964377704398882368157083777097883959324),(1808,123709958054096),(1814,11585118262331840045098),(1815,7822239241349198676025),(1816,7379517383580169338937),(1818,1153060608667254971),(1820,15101313225),(1821,1058458075168858268),(1822,990909030104334517),(1823,9371954898027645567072),(1824,16712106153),(1825,71333560148283137287602345),(1828,1153045212282880169),(1830,1013413282399461536),(1831,25502392397),(1833,8265105225301822791752),(1834,1008908583192756275),(1838,1860040527677186101),(1844,126456052408487),(1845,118210520432791),(1851,7010609525906256240800),(1853,1148554258247311480),(1854,9150395774467387613225),(1860,188572821504050),(1862,1035932929870848162),(1864,226507784814652),(1867,17181253713),(1868,3615958201949028384818),(1872,140752321093808),(1876,136905573982377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75650e85f9143d 0x4e400a80c11a0d 0x32141f881910526 0xe0457d83b9028e) (w 0x563cd8627065e 0x1a40ce863f05c1 0xfcc0c587870bee 0x2c2456c873f14ca)) (q (w 0x238c45588db10f2 0x189c0ab836f0f36 0x26f209cc045005e 0x7520a3c1e303d2) (w 0x1d4c05e863f0c26 0x1fb43a188e31156 0x676022802f0a92 0x67402681490825))) (q (q (w 0x35c0a3854910f6 0x24540f2841d0c02 0xa8464582f303be 0x2dd441c80df08c6) (w 0x1d0c47188ab11b2 0x114266873f14ca 0x17e40344147805e 0x51c4fd89fd13f2)) (q (w 0xe8c1e083c30b72 0x21e400a81570272 0x1d0c46d8ad91612 0x118c39f806d14ca) (w 0x189c01c832f0582 0xcc0e480710062 0xe5c3d280fa802b 0x1c43138031002a)))) (q (q (q (w 0x39aa00ac1c90072 0x114c468856d0cf2 0x17a018c597168e 0x29ec15f40339a2a) (w 0x39c08540698f36 0x1ca45a3406d8322 0xe4579803100e3 0xec6854015802a)) (q (w 0x29201dc19b0b2e 0x250a073c6770cf2 0x3ee4f189f704d2 0x197209ccdeb1405) (w 0x1ac450b41479562 0x183416d84208293 0xbc022822282af 0x11401787d6833b))) (q (q (w 0x75602287d48393 0x1f620f1c0451515 0x11402841e5808a 0x7a602287dc80a3) (w 0x1f0a106c0450f81 0x1522111c02f008a 0x1f92114c045005e 0x29da118c02f008a)) (q (w 0x1eca12cc02f008a 0xbc3dd4269805e 0x1140178cd6857b 0xb6e01787b6857f) (w 0x1a170c02f0f79 0x1143fa4007805e 0xbc26742f5805e 0xd3601787528677))))) (q (q (q (q (w 0xd6e0178045111d 0xede022802f1325 0x69a1e8c02f19f1 0x11401041a7805e) (w 0xbc2784021805e 0xff60178bf087ab 0x10760178045116d 0x108601780451af1)) (q (w 0x105a217c04512cd 0x11467a4417808a 0xbc6694461805e 0x1140178b0c88ef) (w 0x11401783b088ff 0x12be02288508763 0x1a32265c02f1211 0x11457244cf805e))) (q (q (w 0x99e022826689e3 0x13fe01780451999 0x23601780450119 0x11f6017804508f9) (w 0x6ae01780450355 0x225a001c0450005 0x1140e24507805e 0x6fe01781be838b)) (q (w 0x1526017804516e1 0xc16022802f0609 0xb3601780450599 0x26e01780450135) (w 0x1d9a2adc045198d 0xbc1374045808a 0x9be13481d4805f 0x16d42d9894304cd)))) (q (q (q (w 0x99e44f88ef11fa 0x157e4e7851313a1 0x159651d8bd31419 0x1b522b6c2bd0461) (w 0x22a4154457f8126 0x8d611a805e8553 0x27ba2cbce6b0ad5 0x16b664789c11cfa)) (q (w 0x28fa2dfc8670609 0x28cc6d085f90c4e 0x2fec52e45eb9492 0x18e611787568c27) (w 0x295c4eb830d13d9 0x1a363958c488cab 0x1a7650786af1489 0x962356cb0f0279))) (q (q (w 0x1cb40e946af90e2 0x36e15680da83a7 0x3232357c6af091d 0x1dc236cc5f70b92) (w 0xe7c17146f59522 0x81a1cfc73902ba 0x3412384c07f00f6 0x1a9451d4711855e)) (q (w 0x1e0c15986d28e33 0x1cbe21c84ec8567 0x7123a0c73f010d 0x28ac06f8d99037e) (w 0x14cc49181030b32 0x28e42c087411482 0x320c50684250f5e 0x17dc2b241038f5a)))))) (q (q (q (q (q (w 0x1f1429482050cde 0x221455c8b7511de 0x216451580df1b32 0x16043a08a410a66) (w 0x283421287af1472 0x40c00687ad1906 0x40c19a89d08207 0x156450e41038f5a)) (q (w 0x2b407841038206 0x224c56c8b090d0a 0xc9458a80d50112 0x1cc4520804f0a52) (w 0x40c13587350096 0x15d431d853301be 0x26e464c800d1456 0x186449940ad8206))) (q (q (w 0x3052056c63b015a 0x279c0df8d0f181e 0x37c520800d015a 0x216451585750a66) (w 0x2832043c73f010e 0x40c4dc86b51a1e 0xecc0bf8d7a815b 0x16e2078c325162a)) (q (w 0x36d427e85030aaa 0x5fe0568c9c8207 0x13dc24141c59372 0x95c10d42058862) (w 0x35a420742198432 0x2f5c216821903de 0x104193820500be 0x81607284c683df)))) (q (q (q (w 0xc9c0f7828b0b71 0x13ec24041ef8082 0x866020802708a2 0x299c2b98caf1776) (w 0x299c10c8ad28437 0x86c2be89bb0ae6 0x95e73486d48437 0x153a079c33901e5)) (q (w 0x86a135c7230e52 0x334079421b8d66 0x30c735810c81e7 0xcd61978652864b) (w 0x2b2207c3c317d1 0x17fc2fc800d0c4e 0x394a216c9bb136e 0x2ec13744318d6a))) (q (q (w 0x8ac21844518172 0xf24313800d085a 0x8ac23d8c8c8457 0x342fb8ab28457) (w 0x1dd44088c8c885b 0x321a115c22b085a 0x1e0c02488c907b6 0x1e4c5c680499566)) (q (w 0xf6e50b8c970cde 0x12213cc2791751 0x2fdc1ed40498f26 0x3282024c0490886) (w 0x7521edcb3b0452 0x19644e1442d88c2 0x296474c443196e6 0xa640328313144e))))) (q (q (q (q (w 0x37744f88ac713b6 0x15cc51382890626 0x110e21885990626 0x369c22188cf14a5) (w 0x1242d58599146a 0x10c450b8313144e 0x3842218ca171c22 0x110e50b8313026e)) (q (w 0x10c450b83e9192d 0x276c14d8e9887d3 0x2964056850d0512 0xfa451a85770886) (w 0x2b1c50b8313144e 0x368c07e81da8513 0x3dc1d7835d1926 0xad41948ac71122))) (q (q (w 0x38442188289140a 0x186475440fd942e 0x292c22788cf146a 0xc4c51380490f5e) (w 0x294c2218431142e 0x3f42188e130a9a 0x3f609783668093 0x222c29e841f08f9)) (q (w 0x224c5bc8ad911fa 0x1266878048825f 0x8ac46741db95ba 0x34ec4f44289945a) (w 0x1ad414c8e551376 0x199c29983e71d32 0x283c3a58ac70096 0x14cc53e8cbf067a)))) (q (q (q (w 0xca642c87ad148e 0xca4144c2891489 0x18b2194c859141e 0x28b4115828900de) (w 0x29f41948a0f197e 0x343c3d68b830a66 0xf24299833e8513 0x6d436b4329958e)) (q (w 0x1c3c08383630402 0x18e436e80650802 0x203a083c7ad0eae 0x1ed40398201156e) (w 0x223420086d30dde 0x1963d6867500ca 0x141a039c99f13c1 0x1b14118881b16c6))) (q (q (w 0x2b243e3842109b6 0x194117807318da 0x2b5442e85b3090a 0x41c47788e91572) (w 0x14346878693158e 0x3419480ad0bf6 0x267c49740658512 0x12c59f8cbe80e7)) (q (w 0x206c11882990996 0x245c508866512fe 0x1f1c2868533133e 0x343d68c6d0bf6) (w 0xdbc32541078512 0x1d6c24281130dba 0x16cc2da8757036b 0x1cc083889f11de))))))) (q (q (q (q (q (q (w 0x1de43be83a30a1a 0xa242fd89430a52 0x6d431c4073801a 0x23bc2d985b50eae) (w 0x1cc4428ab910ba 0x1df44a183a30a52 0xa2400685fb0a1a 0x17b414c837e80e7)) (q (w 0x7a433288531036 0x9344cf89171422 0x16cc2da84ad028a 0x2c2443c87570eb6) (w 0x1cc47e88fb1572 0xa2400685fb0a1a 0xca405680650b2a 0x50c08f40659a1e))) (q (q (w 0x4dc04340738132 0x1cd4299850d009e 0x17ec3328420810f 0x4dc3fd80ad0d72) (w 0x13c634881901ee 0x12c14d8735001a 0x23ec4748087020f 0xa24299874d0f8a)) (q (w 0x1522043c04b00ca 0x16cc2da816d09b6 0x2b5442e877d0f8e 0xdbc3ad836111d2) (w 0x143417587ad01e2 0x14cc29481dd015a 0x16d40b6854881e3 0x21743be87c712fe)))) (q (q (q (w 0x3c209bc5fb15aa 0x14a40ee80ad0bf6 0xa240068533010e 0x61c032408780ca) (w 0x21e30e8065810e 0x192078c3cf02c9 0x1d3c0324187988e 0x1ec04a41b5830e)) (q (w 0x2f34032407b80fe 0x233c4e54095836a 0x12e02589d517ee 0x103c3c08c8702e1) (w 0x1e4c35489b3052a 0x343c50841719a1e 0x169c3af417182e2 0x16cc04184850da6))) (q (q (w 0x217447786630ff6 0x10944428ab91d32 0x1d544f58299133e 0x12c0b888cf0a1a) (w 0x189c05682890aea 0x21c04a822b00ca 0x22144cf8a0a8097 0x32b414c88191a1e)) (q (w 0xa2402589e5139e 0x19431380ad0a1a 0x192025c087012a 0x594119400f801e) (w 0x12a032cc0d14f6 0x1cd40c3400f801e 0xb843f9400f801e 0x2b0c007404b817a))))) (q (q (q (q (w 0x13f430b8e20801f 0x39408740878b72 0x6a469240958326 0x19dc06088d4817b) (w 0x12a422e40e58cf2 0xfbc38583f282e3 0x64e14a8e48830f 0x342c0dacd930bd1)) (q (w 0x2b5429841dd8a0a 0x8ae47188ab11b2 0x16ca119c33918e5 0xa646124289890e) (w 0x2b43588a3e8653 0x1bb41598780867f 0x1b5c1ac876e86bb 0x2aa41ae84e90e46))) (q (q (w 0xf2c2dc80650dda 0x21e42d0435d879a 0xd8638d86631612 0x1d6c19d84b1085d) (w 0x23f460f863d0eae 0x278a19dc8a911de 0x944f8800f03f2 0x7e435289ee83f3)) (q (w 0x1ac44f7437f93d6 0x1ac44f043af83f2 0x1d5c35f80be8793 0xf2e46d88791612) (w 0x134a1e6cb090c71 0xaa2128c2510d1a 0x15221e7cb330456 0x238c455822b068e)))) (q (q (q (w 0xfa600a8a0c87cf 0x5fc4dc80670e31 0x28fa0bfc0ad147e 0x28ec207c0ad0d4a) (w 0x10c63588a0c885f 0x3820a5c14b095d 0x198c5a54443852a 0x28ec69d89fb188a)) (q (w 0xc444dc80df081e 0x2b451f830d13ce 0x1aac15b8a0c889f 0x2b451f87cf1476) (w 0x279c18889b9089e 0x113e0568a3f061a 0x28fa22ec3a30a5d 0x81223ec0ad0862))) (q (q (w 0x168c07981ef0322 0x113c4f3847d01e7 0x2744188830d1372 0x28320f7c0ad147e) (w 0x2b451f86b10072 0x2b451f8ca303de 0x81600a843083df 0x31dc72682771241)) (q (w 0x66c2cf85e10a8a 0x248c19d8a3884ef 0x28fc0f787431666 0x1e7418f444f815a) (w 0x11f637481e2863f 0x4a2240c3b50aa5 0x4942dc84930956 0x2a7a092c23d046e)))))) (q (q (q (q (q (w 0x1ec40da87730ad2 0x2a7c3868c608253 0x4a63d8812901d6 0x140c37b8e0f0cb9) (w 0x1ec40948a910bce 0x283401a89b88253 0x2b451f86b10d66 0x12a614c8ce88927)) (q (w 0x12ae3d88c790de9 0xc02256c18907a5 0x2832180c323056a 0x7120bfc33f02fe) (w 0xefc699433f83ee 0xefc26f81c4895f 0x236c3a689d1055a 0x12bc52081ef0e86))) (q (q (w 0x124c5b080f10436 0x712078c0ad147e 0x20c4fd44af9aca 0x11fa078c0f10963) (w 0x236456a883919d2 0x28e446b87430c0a 0x7bc0568a3f0926 0x2832150c2a1074a)) (q (w 0x28fc2c3821b158a 0x11fe2498a39015a 0x26e44e8802d13f5 0xc1c69b8af5056a) (w 0xb61d180ad147e 0xc1e18c82ad05fd 0x131e1cb87390add 0xef4217845b0d41)))) (q (q (q (w 0x279a265c9e7060e 0xcfe21784cb067e 0x28fc21784530861 0x115c10044cb815a) (w 0x115e35086990cf2 0x1a8422b81f51945 0x1e9c21780ad147e 0x161c1f4445785d6)) (q (w 0x124c51c80ad147e 0x2b41028a3e87d3 0x134e1e688da840b 0x7bc1f484f78e86) (w 0x115c52080ad147e 0xcfc17586b90996 0x1e6c6a58068867f 0x1a46a3816480d3))) (q (q (w 0x118454040698f36 0x2d241d184ae88af 0x2b5410280f11486 0x29040f7874311b2) (w 0xcfc10d8a2b1472 0x10bc0568a3f0926 0x28fc12a8ca2867f 0x10bc39c8397015a)) (q (w 0xcfe19f8205840a 0xcfc51e854d0389 0x23b435144af885e 0x1b4c11f859b0402) (w 0x317c33a8d350daa 0x1d0c46d8b091912 0x27ec0568a3f03de 0x290c34983e90542))))) (q (q (q (q (w 0x12bc4f382051482 0x113a150c33f147a 0x124c52182a1191a 0x290425783e90582) (w 0x332442d4205840a 0x814248879b0496 0x816217833f147a 0x328a02bc7a700ad)) (q (w 0x2872150c9e71a76 0x2b451f858308fe 0x283219fc4931472 0x1acc4dc86b100ce) (w 0x2aa40bf8c8c87d3 0xba217c5f70926 0x248c54a8a1d01be 0x1d0c46c84b3085e))) (q (q (w 0x28fc10289d1061a 0xcfc0bf8a2b015a 0x103c51d8aa91486 0x11fe2ad8642889f) (w 0x212227c44f13cd 0x301436a89fb024a 0x15343768ccf009e 0x2aa410284930cea)) (q (w 0x1246227840f1476 0x10e42488a5b1479 0x5fc515842f0972 0x2872248c0ad147e) (w 0x1522248c491152a 0x2d243e3860d0102 0x2dd4248871f0536 0x28e43a188d915aa)))) (q (q (q (w 0x28fc10289d10926 0x290c19f842f015a 0x28ac2078a3b1552 0x124622782eb02fe) (w 0xe8c26f82b90861 0x28e40568a3f1692 0x12be2078a3b0926 0x137c06a8c5914d5)) (q (w 0x28ec0fb83a3005a 0x12bc47e8b79081e 0x29ac06a872e805b 0x12be0fb84df1a6e) (w 0x12bc1de89150861 0xc444dc81f7005a 0x5fc515844f0922 0x28e419f8aa91486))) (q (q (w 0x28fc10289d10926 0x10bc2078a3b015a 0xf0c3158206805b 0x20e414c82f103be) (w 0x15f4186874311b2 0x28fc10289d11472 0x18bc07889e7015a 0x103c51d84930aae)) (q (w 0x155c31787910f06 0x1e0a078c493005a 0x18bc3c880f10746 0x3c601684930aae) (w 0x7120b2cd4902c9 0xb40c4817d0f12 0x8ec651417d8f4e 0x124c3d3817d0c6a)))))))) (q (q (q (q (q (q (q (w 0x28ac0b280ad147e 0x12c2016c02d01e2 0x18bc3a188db0e9a 0x28fc10289d10436) (w 0x124c0168a4103de 0x28ec51f83e9015a 0x1de2078c0ad081e 0x23645848ad50392)) (q (w 0x2c24727416591b6 0x7bc19f874311b6 0xb452080ad147e 0x5f62078a3b01e2) (w 0x4946bd84a913cd 0x1b540f1823f04b2 0x1b74126836f0da6 0x8ac3ab875b068e))) (q (q (w 0x236441c8ad51246 0x290c33a88e31156 0x23dc51c8b0918e2 0x1d0c46d874d13f6) (w 0x124c51f81ef067e 0x27440168a41015a 0x103c51d80f1040a 0x180c12c417d82fa)) (q (w 0x31b4150416582ca 0x27ec46c8ad502ca 0x18c431981e30e9a 0x5f46388923147a) (w 0x236c584820513a2 0x28ec078833f0e86 0x290451f81ef081e 0x124c51c80ad005a)))) (q (q (q (w 0x59425482a082cb 0x27ec46c883915aa 0xcfc3a188db0e9a 0x7bc2078a3b01e2) (w 0x8144e880ad147e 0x290a016c02d1482 0xb6078802d0986 0x1e0a056c29f0579)) (q (w 0x1472078c78d06ba 0x19f40484165800e 0x2ce0f180b28123 0x95c746872b06c9) (w 0x86c0338a1882fb 0x9ba0bfc7430d62 0x297a0e2c48b090e 0x14a450141c9801a))) (q (q (w 0x3c012804883df 0x144c744855c840b 0x125c488805e8477 0xda2126c6d314e6) (w 0xe0a137c2791b0a 0x8146878a0907ba 0x1e5c58242a18626 0x6c60d885fc867f)) (q (w 0x2ed21aecb251399 0x2882166c8fd059a 0x1cac072438390ae 0xfa6313802c81cb) (w 0x103e21f8513066d 0x3c0248731188d 0x10be1898d0f1412 0x28240078b010091))))) (q (q (q (q (w 0x13a218c3131a1e 0x12421787310f46 0xc4c504800f03b6 0xa842948d0f0862) (w 0x10c642b8a1a885f 0xcf408787af1241 0x15cc2b180d50336 0x10bc231843f0ed2)) (q (w 0x14a40ed874d1126 0x10c430385130542 0xb4195800d040a 0x26ea087c2050706) (w 0x10bc231869d1c82 0x8140edca1f0e66 0xcac087835c8657 0x83a087c2050f5a))) (q (q (w 0x76c2c8842f08c6 0x5e2087c205021e 0x6ec02483790cb6 0xb4150852903f2) (w 0x18ec19f800d0b16 0x13a0edcb77021e 0xa8429487ad1aae 0x1dd4399810f0c76)) (q (w 0x27542af8b7c841f 0x6ec0248379139e 0x14a410781f9074a 0x43c016842f0542) (w 0x11ec0e4410f83b6 0x10ba087c73f021e 0x43e102810f1816 0x2608783130011)))) (q (q (q (w 0x2e0c47480df020d 0xb74006875b01f6 0x3b45618a1f0056 0x27343a6837511f6) (w 0x943d68049001e 0xc4c00482a10a52 0x4640e24009958e 0x24c45018a57023a)) (q (w 0x88c463400d8012 0x9600487e0801f 0xae36a81250da5 0x16ca024c2bb01f9) (w 0xb451985130bd6 0x276206fc0090c4e 0x245198a15088e 0x3ee004874881db))) (q (q (w 0x130c1258cc9040d 0x3f6034879b063e 0xd843ad83491105 0x41e43c85b51612) (w 0x229c5798e970c79 0x1e6c313802d020e 0x3f418f80690436 0x41c2fc8bba820f)) (q (w 0x1a4313802d12f6 0x144c5dd410781fa 0x1a4313802d020e 0x2b4c07e852501fa) (w 0x41e041831f01fa 0x43e3c184bb0da1 0x1c8c55484d50565 0x6ee376878d063e)))))) (q (q (q (q (q (w 0x2fe41cc810f1521 0x1e3437681bb19b6 0x6f2078c31f01e2 0x37c24287810e12) (w 0xc7c09c882d10ee 0x28cc2898d1f0f36 0x1994313802d00d2 0x3c408380fd14a2)) (q (w 0x94c2dc410f8012 0x13ec62b87810dae 0x1c1406f8a15090a 0x20b459e889310ee) (w 0x20c09c810f1106 0x17ac68f879b1492 0x1a45198513063e 0x29443328627005a))) (q (q (w 0x24078810701fa 0x2409c8d5c821f 0x199408786dd0106 0x3f45198a510a26) (w 0x41c52e8d1f00d2 0x240788627005a 0x31c0628e0281e3 0x3572055c0090156)) (q (w 0x5c434c40c78a26 0x20b443b85b481fb 0x324428980a1013e 0x2860048a50813f) (w 0x2892083c00913b1 0x24532410f8012 0x6ee0048a3282e3 0x29720dec0091429)))) (q (q (q (w 0x2439e41db8012 0x81600489ee83f3 0x24c2107c00914ad 0x2452442238012) (w 0x94e00489c08497 0x23e2150c0090b5d 0x2444342b38012 0xc4e0048db285bb)) (q (w 0x3742195c0091bc1 0x2473d433d8012 0xd26004838e867f 0x251a1aec00915dd) (w 0x2468143618012 0xe3e00487848707 0x4e2022c0090089 0x2430941398012))) (q (q (w 0x10be00485ea8733 0x1952218c0090b59 0x24596443f8012 0x111e41189428013) (w 0x113e07483270605 0x15c42718ba708bd 0x2d2c3958b2e88bf 0x121e2e6802c88f7)) (q (w 0xae4649828b0855 0x10ae2e4802c8517 0x2540fb80410515 0x94a145c0410b52) (w 0x378c0f740138026 0x124e6de820e8923 0x43a24bcdcb0391 0x38c40de44af9c5e))))) (q (q (q (q (w 0x12e66eb81da8963 0x80a1b0c0f106c1 0x243c11142038f1a 0x49611f81248987) (w 0x562265c32d19c5 0x1cdc2f1415980a6 0x11d63cd847489ab 0xc0213bc32f04ed)) (q (w 0x8c27f4301877a 0xef62d484788047 0x11421c4c7290711 0x1434144401f803e) (w 0x57e0af81628513 0x12a20b1c7b10ed5 0x40014451861a 0xe291824c8003))) (q (q (w 0xb2097c513025d 0x149c016424d8a42 0x12a6296802c88f3 0xb224cc4990059) (w 0x188401644a18942 0x127e24f802c89c7 0xb227fc5cf0059 0x174c01645078ba2)) (q (w 0x14862ea802c8a3b 0xb2291c60f0059 0x185401645258c22 0x14a6312802c8a4f) (w 0xb2296c5dd0059 0x4b401641338266 0x14c62e0802c825b 0xb22a2c5df0059)))) (q (q (q (w 0x175c016454f8bb6 0x4d609a802c8aa7 0xb22aacde70059 0x171401645598b8e) (w 0xb62e5802c8abb 0x128a09dc5b10275 0x16c400b44a38b62 0x157e2d885ee802f)) (q (w 0x18d22b1c5b10be5 0x16c42f845658b62 0x161e39588d48afb 0xaa1c4c6770711) (w 0x1640af402b8122 0x67e2ff819e82bf 0xa000c29d0001 0x181c09740038cf6))) (q (q (w 0x6ae38e81aa825f 0x6822c5c52b0061 0x144c46d83cb0dca 0xf7c14981468797) (w 0x3c427e87170e1e 0xf0430f82130f3a 0x9cc30f8d6a828f 0x1e7435b89cb0a0a)) (q (w 0x49a0a3c107028e 0x41c0a389ad006a 0x273c09883ca828f 0xf064e981071216) (w 0x2fd44338cf10095 0x15c4e689c915b6 0xf040aa89db152a 0x2b6448580f113ae))))))) (q (q (q (q (q (q (w 0x144c09888db10f2 0x23645ba8d2301ae 0x274c083821b07d2 0x347c4e389cf028e) (w 0x49c083404b80d2 0x84c12e83f081af 0x1045d0894b127a 0x347c1848431052a)) (q (w 0x2752109c0d70f36 0xacc35289ad00ce 0x35c10987430d66 0x12e0258147020e) (w 0x35e3c68473160d 0x6437984e90945 0x9e410086d50db6 0x35a464980e4828f))) (q (q (w 0x19e433b82ad063a 0x7bc153800c8403 0x21742d98bd900ae 0x1a244458e99110a) (w 0x1b8c3338557085e 0x15d4289820f0692 0x94a006c24b07d2 0x1a2474c40578d52)) (q (w 0x35c03281390427 0x1e34333800d0376 0xfa4286820f0692 0x340348170801b) (w 0x2a54087400d8a66 0x361a4800d00cb 0x6f406bc6a70141 0xace09c87ee854f)))) (q (q (q (w 0xc761aa86c30b75 0xeda1e0c6b504a5 0xd561aa83510232 0xd221e5c84f06ad) (w 0x2240dd406580ca 0x11ce3d3814087bf 0xf7a2bac29b020e 0x16ca074c0d501d2)) (q (w 0x227c1d383a90b7e 0xe9e286881b0c16 0xdbc3b78727089d 0x1c9c45043a986a2) (w 0xe8c26e852d0eda 0x77c1d443df8f4e 0x23f447d87e91092 0x89c3d383df0efe))) (q (q (w 0xea633381c700ae 0x23f4419831501e9 0x1aa412983df0efe 0x69c1e8884503aa) (w 0x1b7428581bb0752 0x199c37183a70dc2 0xeda18ac2eb0446 0x6ec0b8844516be)) (q (w 0xea6299824b0446 0x217c1d483df00ad 0xc5413e860b15be 0xe9c0508473020e) (w 0x1b7437085750012 0x1b8c00681c900ca 0xd24111820f0cce 0x71c0f387e6862b))))) (q (q (q (q (w 0x24721d4c667044e 0xea41e881d50d16 0x1b8c3708223020e 0x20cc1d2860b1202) (w 0x814333816111fa 0x284004831508e6 0x3403285750392 0x58636e820f0692)) (q (w 0x322a18ac6dd08e5 0x94c21881e1107e 0x1e9c6ac43a9840a 0x89c0e383a907bf) (w 0x41c10283a50cce 0xd441b981d48753 0x19c44248d1d04d2 0xd5a134c8fd11f6))) (q (q (w 0x1c84425884116ba 0x75412c83d11036 0x70c48e444583c6 0x10c40e6844506e6) (w 0x1bfc38083df04a6 0x199c11182690efe 0xea40838205074a 0x4540f582f68387)) (q (w 0xdcc07a8c270616 0x75441987611092 0x23f447d87f7103e 0x144428581a707a2) (w 0x89435e860b0efe 0xc5408383a90386 0x88c36e8205074a 0x72437186e10cce)))) (q (q (q (w 0x1f3c12940f58d26 0x754419891d039a 0x142c1e888fd0376 0x456111860b0efe) (w 0x20cc2a0868f1239 0x6f20e1c0bb1572 0x9a612981eb8d6a 0x94c35a853f0379)) (q (w 0x199c08a42f78f9e 0x3d40e486e30dc2 0x2a4208ac2270d7a 0xc2e3b7876d0a5a) (w 0xc2c39383a319d9 0xea636e83158f4e 0xb641db8441003d 0x1c8456f87cd16be))) (q (q (w 0x142c31481cd04fa 0x137c0dd817104a6 0xe9c18587270752 0x4541d183450f4e) (w 0x88c36e86bd044e 0x72437186e10cce 0xeda08ac0f50a66 0x2b7c5578b5f09ae)) (q (w 0x206c13e860b1176 0x6ec0b8850b0c52 0x14cc0e486670446 0x3d437186e105ee) (w 0x5ac1ab42d9822a 0x2c0c0f183b704b2 0x212c56f885f16be 0x5c4285881b04fa)))))) (q (q (q (q (q (w 0x1bfc38082f70376 0x199c111811505b2 0x14cc0e486e30dc2 0x206c6d6411581ea) (w 0xb641d18af485b3 0x20b442f8b0301aa 0x7240dd81710a16 0x262c4c742d98a66)) (q (w 0x1dcc0ae855f00ba 0x1e7c326830b1ab2 0x57639c87a7072e 0xd1629484e30b71) (w 0x454083815d05b1 0x14cc333816101ea 0xd2400680650aea 0x247207ac6dd041e))) (q (q (w 0x96402281e3038e 0x121424341158446 0x5761ab86cf0226 0x5861d283150409) (w 0x17c25284e11b25 0x121c022852d07f6 0xcf408981170ab2 0x9640f1813f06e6)) (q (w 0x83c1118225044e 0x45e08384790682 0xd440ae83730859 0x88c42588bb022e) (w 0x45e0838479041e 0x206c33885110229 0x45641986670e02 0x70c48e81c7034d)))) (q (q (q (w 0x2f8a0aec83303c6 0x213400388bd10ea 0xdcc48e8351038e 0x69e28785110cce) (w 0x2f8c09083cb117d 0x1441068875100a 0x199c288850f034e 0x57412c82251036)) (q (w 0x58408b8833022a 0x18143018473020e 0x3d42fb842f0bf6 0x92c11186dd0aea) (w 0xd2437186e10cce 0x194107800d0392 0x160401881bc81eb 0xf7c12941158496))) (q (q (w 0x4860de86b5022f 0x4820aec7a71c69 0xd2423c86dd0062 0x1e9c610830a8243) (w 0x5c428583370872 0x1b7409081bb085e 0x14cc10783490cce 0x9b4182412180ca)) (q (w 0x5ac0a1877f0fce 0x14f435d86c30806 0x10942d98bd9013e 0x23f444988850d1e) (w 0x20643908e99113e 0xcdc11d881b1106 0x199c11181bb02e2 0x7242fd85330dc6))))) (q (q (q (q (w 0x1dfa04fc24b0a1a 0x1aec04c811f02da 0x227c47e85b317b2 0x834402850d1036) (w 0x206c44f8bd90286 0x1b8433382230a7a 0x14340e485fb0dc6 0x92c28686671636)) (q (w 0x9e41c387da823f 0x2e6434f814f0a7e 0x1cb4295845300ce 0x160408a81bd0e52) (w 0x1a4c090809f023e 0x194107800d0496 0x361a480f503de 0xd2436e86a9022d))) (q (q (w 0x812006c00d0142 0x3e42b840659a42 0x4d41f883f508aa 0xa146fa82930b72) (w 0x10c099853100be 0xd9c2a2852d0e46 0xe1c0ae830b149a 0x27e3d3814118ba)) (q (w 0xbdc07cc6a90141 0x31bc0d8411784a6 0x14b402f411f962e 0xfc4629824e8243) (w 0xecc1b287a11bfe 0xa6410283230287 0x1e9c0a08387020e 0x3d40f7800d052e)))) (q (q (q (w 0xcea006c6dd0692 0x20c0f740f58bf6 0x58609a836c8283 0x4820b5c1350169) (w 0xce43b241218a8a 0x6ec189840e834f 0xd220d8c42f037a 0x70e00686dd09aa)) (q (w 0x7543bf86090451 0x46c08c86bd044a 0x212c47e835306a2 0x23f435e8a808233) (w 0xc7c0e442259036 0x7ea112c225044f 0x17a41498239067e 0x7220fdc7b10ee6))) (q (q (w 0xdbc0ea81fb08ae 0xd5c1a881450236 0x1b8411186dd044a 0x23f4390884f0dc6) (w 0x34cc0e441459036 0x5120fdc3a3074a 0x15620a2c1fb0a1a 0x1af4089860b0bee)) (q (w 0x1c844278351184e 0x12ac1eb8128844b 0x89428581bb0a46 0x724392877306de) (w 0x5141f4830b0a3a 0x83c36e838303f6 0x7bc0e1810f040a 0x4a600687b10272))))))))) (q (q (q (q (q (q (q (q (w 0x51663b85031c41 0x70e2a08409003d 0x40a094c1290691 0x17a4149819b1c16) (w 0x1b741c387a90ee6 0x4a411781db001a 0x13f4292865c8207 0xeec14686368253)) (q (w 0x6d2112c61b03f7 0x6d63d887730c92 0xd5408c834f0639 0x7fc2fb84cd0a4a) (w 0x21dc393884f03f6 0x9f43b687211036 0x2a440f785e70536 0x142c0da836f070e))) (q (q (w 0x43c08382250376 0x1b8c0e48a950f4a 0xd241c182030dc2 0x40c10782230dba) (w 0xd2208cc00d0f62 0x140c70741b584ea 0x1b741a48a910956 0x6d408c800d0f62)) (q (w 0x148402f4119801a 0xc8c1fc41b58a0e 0xa4c08181190f62 0x66c00683490bd2) (w 0x1dcc1a44103801a 0x1b7400687b10206 0x1642b1400d8232 0x181c6e0405980ba)))) (q (q (q (w 0x466282870e8207 0x4a0fdc0831409 0xb20ffc2c10622 0xa544944203825a) (w 0x13ec013837e844b 0xa5449e80410c46 0x8e621883090082 0x236456a85fb079d)) (q (w 0x8e41d784b08477 0x93e2c9849a8473 0x3562136c49f0da5 0x6a43be42758f36) (w 0xa1631d842f04f3 0xe941f78bbd03dd 0xe6c11942978746 0xa3c1308e4885b3))) (q (q (w 0xa3e23c855884c3 0xb2c431803f0d21 0x393c638851500a2 0x2c2444182210eb2) (w 0x6f201fcd5f1162 0x97c10e42f788da 0xbdc12fc041127a 0xbde1848431052a)) (q (w 0xa5454f87a705b1 0xc16233856085b3 0x226c47782ed16f2 0x76c36e836f0eb2) (w 0x97c17b81bd05b2 0xc242188239052a 0xc4621781bb092e 0x1b740c383a30509))))) (q (q (q (q (w 0x76c12584970622 0xc4621882d90612 0xc440c5846b0c85 0x97c17b824b037a) (w 0x10bc1848431052a 0x96421e85608623 0x2d243e381e305da 0x2b54259822118e2)) (q (w 0x229c4528b791612 0x6ec21783111152 0x108c16c81db0446 0x97c17b824b037a) (w 0x10c411c8107052a 0x209a188c4970612 0x10c416c81db0dba 0x38c01b856a862b))) (q (q (w 0xe246a88345063b 0x1a9c23580a11346 0xc542c6851f0836 0x92c0de84970622) (w 0xa5412f835d05ee 0x6ea17bc3090862 0xc4603480c7818e 0xbdc1f480f10706)) (q (w 0x8e408382990dba 0xbde21882d903b6 0x178402983a100bd 0x66c070859f04c2) (w 0x106c1ae82f70f62 0xc24218829504be 0x101c13d810885ef 0x624066831f07a6)))) (q (q (q (w 0xa0c02f86fb177a 0x66c3d8859f0bc2 0x1ec06b410980a6 0x2ab410b88ad0366) (w 0x62427e831f07a6 0x2fac2738661177a 0x14bc0cd825f037a 0xa5407080530f62)) (q (w 0x6ce327871680f7 0xf4050806f08e1 0x1974277893d0d4e 0x7bc3a6886b0366) (w 0x76c0de8cc1070a 0x1ec2b980530336 0xb6407087b104c2 0x41c17b829504be))) (q (q (w 0x3a62037c3090862 0xe3c0378ab50706 0x424257807b0ae6 0x1ec429780e104c2) (w 0xa64184829504be 0x10c416c8239020e 0xb3c2a1406f85ee 0x23bc1af8ab90d22)) (q (w 0x2d2424b407b97a2 0x31c47483e915aa 0x41c14c86dd0eae 0x10c416c81db0472) (w 0x16340dd806f0496 0x1b741d1807b021e 0x10c416c81db020e 0xe0c21f857305ee)))))) (q (q (q (q (q (w 0x41402e893c8213 0x4243c48abf020b 0x10c416c8309052a 0x17dc147842e8213) (w 0x14c0f7889b06f2 0xe140a8829706de 0x2ad424b81970466 0xc2408480f10dde)) (q (w 0x41c14a86dd0472 0x92c21882d903b6 0xb3c348410980de 0x2ae429d85430e36) (w 0x5463ab88ef06be 0x2ad40cb82970509 0x6ce36e83090dde 0xeac1d6816f04b1))) (q (q (w 0x87444d82db007a 0x5be0e082cb038e 0x21b428a85170d22 0xe0c166881b06be) (w 0x6ec21781b3087e 0x125c0a8810f0b1a 0x1b742b981090f36 0x8e408382990446)) (q (w 0xc2414a825f037a 0xbdc21882d903b6 0x5ba084c06f0496 0x206c348843b0a2e) (w 0xb341af886d16f2 0xc240dd842f0626 0x92c0de82990446 0x6ce061806c82df)))) (q (q (q (w 0x7c40fa84591ac2 0x704050821701c6 0xd6a119c6910d4e 0x3602130c3ab075a) (w 0xe0c0b782331542 0x41c36e8239087e 0xc2414a825f037a 0x125c08482f703b6)) (q (w 0x9ee21882d900de 0x153c2ae840d080d 0x9e42fb85fb0d0e 0x2ad40cb80cd052e) (w 0x1b7411c827b0dde 0x76c184829504be 0x1bc24b81090496 0x54213dc43105b2))) (q (q (w 0x1b7413d84af0b02 0xa5412f81bd020e 0x10c416c81db0612 0x546037824b05ee) (w 0x41c36e858100f5 0xc2414a825f037a 0x10c416c81db05ee 0xe0c21f806f0496)) (q (w 0x8ca037c15101e2 0x1d5c06388ef06be 0x3c41c1806f021e 0xbdc084815107d2) (w 0x41c14c81bd03b6 0xa5412f86dd0472 0x98c21882d90612 0x10c4184829504be))))) (q (q (q (q (w 0x1ee363863c80df 0x2b5424e8c1d04b1 0x8e4186812a818f 0x9e11280268213) (w 0x10c4084806f04c6 0x54633a826c8213 0x16e4024cbbd0091 0x127c25084990902)) (q (w 0x34d433a80910da6 0x14ac12785968123 0x1b4a112c5930c36 0x39a410a42338932) (w 0xfe01f88fa842b 0x39ac47d801108bd 0x7bc1bc84a10e9a 0x4629586d716d2))) (q (q (w 0x2f82127c74d0555 0xda409a84d10bee 0x24564824f03de 0x76c4568011001a) (w 0x3a343cd87a7092e 0x252c3898e6903da 0x1efc6ac824b05fa 0x8e4184803b004e)) (q (w 0xa54084810700de 0x28407d803b8862 0x13043da42638212 0x1c4c2cd84d90856) (w 0xde444d81130bee 0x1e9c0ed837511ea 0xe941258295020e 0xec11c81ef1ab2)))) (q (q (q (w 0xd0c084800d092e 0x9b6218806f04c6 0x136418e81050f69 0xd9a082c7130b3a) (w 0x13940a78565026a 0xfb41f182bb020a 0x6446ac871311a2 0x1d92082c343052a)) (q (w 0x16e41f788ad03ea 0x53e14a8481029e 0x5da13dc45b0ce5 0x9ec240814f161e) (w 0x41414a871311a2 0x1bc01d826304da 0x1c4a082c3090862 0x53e44688e70f6a))) (q (q (w 0x85a0bbc2950686 0xd8c36b8e690086 0x10e14a8713052a 0x206c1fe81e71025) (w 0x8b463688fd11f6 0x7940f1882904b2 0x19ec36941e383d2 0x5dc15341e58942)) (q (w 0x10c4084806f020a 0x10c403782750076 0x125c30384468077 0x1bc11c810704ea) (w 0x42401d81bb0862 0x43c2f08bbc820b 0x40c0cd84430ae6 0x181c0de81b101da))))))) (q (q (q (q (q (q (w 0x41c14c88831126 0x78a076c1bb0a26 0xb346388e4f12fe 0x92c13281c10492) (w 0xddc17e821d127a 0x88c18480ed0082 0x1bc13a8497052a 0x23bc08281ef0862)) (q (w 0x6ec289881b11fa 0x41c11c82990076 0xaa2076c6930212 0x181c125831318da) (w 0x1202081c8fd0376 0x9c081852f02c6 0xa5440d80ed0142 0x9d424b81bb0a26))) (q (q (w 0x8e408382990076 0x4140f7843100de 0x1b541c140ed8212 0xc24221852f06b2) (w 0x198c084806f0862 0x8843748b208363 0x2c240d088ab18e2 0x180418788fb11fe)) (q (w 0x88c189810316f2 0x92c0dd86070a26 0x83c5de817c8207 0x39a40f6866d0a02) (w 0x1efc17e80a10e26 0x3b40d88103004e 0x9d424b810503de 0x8e4084810700de)))) (q (q (q (w 0x3b601d8431052a 0x1bc07683df03b5 0xd0a076c1090862 0x3052081c43100de) (w 0x166c3694105837e 0x1bc21883830363 0x83a0f1c6630212 0x28473489250daa)) (q (w 0x1c6c33180270f7e 0xa64037843103c6 0xfa424b8239020e 0xec081842f01da) (w 0x1a4c02141e38212 0x40c03784310612 0x10c0bb80a08087 0x10e084806f0862))) (q (q (w 0xdec1be88ab08fd 0x3645a4889b11fe 0x5bc211830505da 0xb3421781bd16f2) (w 0x13bc0dd824b0446 0x41c1ef871303b6 0x10c21f800d052a 0x125c03782390862)) (q (w 0xec08180ed07d2 0x34ba021c10903c6 0x22ac5de86430316 0x1de412788ff03de) (w 0x190c3a688a681b3 0x39dc5b4818b03de 0x2412b8881115a 0x13bc28081db01b2))))) (q (q (q (q (w 0x39a40f68e8d0f4e 0xbf44a58d590e26 0x10c02080270f7e 0x41c03782390612) (w 0xfa424b8431052a 0x40c217824b01da 0x2e72021c1090076 0x5f421f800d007e)) (q (w 0x9740ed844703de 0x85405081ed0f4e 0xbf44a58d59127a 0xc4c02080270f7e) (w 0x10bc0f180430af6 0xfa424b81030496 0xa5401d81bb01da 0x42411181070532))) (q (q (w 0xc24218823900de 0x7944b181348077 0x1b2468c403f825a 0x1c8c33e8a868087) (w 0x2adc02d84a280df 0x197206cc01912c6 0x5341c284e9194a 0xaec4b18ab7047e)) (q (w 0xbfa076c4fd0032 0xaec1d981fd0646 0x1be407540198032 0xacc0f740eb8bd2) (w 0x6743654103840a 0x205c40d88bd113e 0x143435c800d0446 0x5d43234109821e)))) (q (q (q (w 0x66c2cf85e0829b 0x5d628f8d9082df 0x28b20bec6b1141d 0x28b20f1caf91a4a) (w 0x79e69e87790bf6 0xb20f4c6b11ca5 0x68a10bc499007e 0xa6419b41a38d4a)) (q (w 0x2b210ec1bb040a 0x3c38340ad853a 0x8b629385b8801f 0x114c68b861b0395) (w 0x8e62b38d0c8397 0x1a6457b844d1189 0x72c504423f9016 0x95e35986b1136a))) (q (q (w 0x31d212ec677166d 0x130c4854263871a 0x304c1ce812084cb 0x14f40398bd884db) (w 0x1f3c134428390f2 0x143456c8282850b 0x15142968e3a8507 0x127c2a28202851f)) (q (w 0xf1c11b85b900be 0x27cc1b3836b0952 0x80e1e282b50722 0x126410b838b0951) (w 0x1bb401f82030a5a 0x308c1ff86ae8407 0x163c29d85b30f8e 0x21e456a84211156)))))) (q (q (q (q (q (w 0x2364471822b15b2 0xa9e2fd850d11b6 0x2a7c1738153023d 0x1ce41c682af04c6) (w 0x19c2ec42639826 0xaae21c83bc8553 0xca200fc01f1a25 0xb6c3fb825901ba)) (q (w 0xace2868c7a81bb 0x27f44fb899f13e9 0x2b54636802e8597 0xecc526402f8a16) (w 0xf6c026834c859b 0x1361a3863d0c7e 0x33240a38df70b71 0x35243c883e90cea))) (q (q (w 0x4845d741479552 0x48618586f9153e 0x50a167c2d907bd 0x1e9c0904143870e) (w 0xf9c40080c68243 0x236c46c87c70506 0x343411c822b15c6 0x5c429e40c78c0e)) (q (w 0x8e60dd8513021e 0x1ad4050831b0379 0x1c8c16782530d52 0x50a141c1210e4e) (w 0x46c27841438646 0x1c0437f80b916d6 0x43c08482390112 0x224c4428877152a)))) (q (q (q (w 0xa6c65d8e5d04fa 0x17ec00d820f05d6 0xa0c0dd85130496 0x50e15a81428213) (w 0x6c3d3810903de 0x42416781168213 0x42401481c88213 0x1e9c00d81070706)) (q (w 0x45e02780968213 0x3c416782030242 0x27dc0ff80c68407 0xb3c02789c913f2) (w 0xb3c71f80c78436 0x333a11cc2cf0b4a 0xb343e581250e46 0x80c11c8085056a))) (q (q (w 0x2160848a9501e2 0xa4167804f193d 0x50c014c1090f4e 0xa2042c7a7010a) (w 0x36a2014c0851a42 0x13242af4085872e 0x9b42a58473073e 0xab418c80850f4e)) (q (w 0xb3c36040298052 0x4261678af2810b 0x55404c848b0ad9 0xf9c5ec85b30456) (w 0x236c43c850d035e 0x1de437f87c715f2 0x17ec3a188d915aa 0xec13282cf0bb2))))) (q (q (q (q (w 0x2641538a228133 0xd9a04cc03b0e86 0xb2c092838718ba 0x19d462f8ccf0daa) (w 0x2be41d180990dda 0x236c46c8ad915aa 0xec167804f0e86 0x21403487a70052)) (q (w 0x1a416785a50212 0x4942c185d8824b 0x1b9a092c2cf010a 0x2642b788d90e4e) (w 0x31c1a083870e86 0xacc10d80290076 0xb3c2d28085024a 0x81c275818e810b))) (q (q (w 0x35245548d330786 0xb3c092808515e6 0x4b454f40858052 0x1c9c392809f06ce) (w 0x120204cc3870242 0x42404cc099177e 0x484391804f012e 0x25e167808507d2)) (q (w 0x26bc4d68b43136d 0x25c16786b3137e 0x25e16785d90052 0xfc0ae828f06d5) (w 0x1bb40908727070e 0xfa40908097022e 0x21654a82cf010a 0x162c2298ae7031d)))) (q (q (q (w 0x201c4344097859e 0x874300842900e6 0x16d424480970376 0x217c43b853d0b66) (w 0x20b40de841f15be 0x14342fd86b51d32 0x94c35480a10532 0x8140878107059e)) (q (w 0x1c8c04c40738682 0x314419b40978242 0x2660dd842f0a16 0x1cc0908723012e) (w 0x2841c182990496 0xb3c129820f0d52 0xa4102810f020e 0x24dc0114073810a))) (q (q (w 0x2b7c0f0837306e2 0x20b440d8af1057e 0xa6428685fb1d32 0x2d1c0de4097874a) (w 0x1c8c04c86b5013f 0x1cc0f780970242 0x83c1c186a90142 0xb3c12982230076)) (q (w 0xa410282990496 0x2140e4810f020e 0x63a039c0850036 0x10bc6a486290872) (w 0x1aa403480a10376 0xa641678253041e 0x2140838029040a 0x25c0a380f8812f)))))))) (q (q (q (q (q (q (w 0xa403983e90a1a 0x21408782cf04a6 0x284038811480e7 0x5c416782530d52) (w 0x43c0398581037a 0x1c654a80850496 0x1ce26387a704c5 0x25c2042c0151c01)) (q (w 0x26d44d885fb0cce 0x26ec4e289bf135e 0x1ce409082cf0d66 0xa40388073098e) (w 0x2af440e8a9e812f 0x1ce416780970133 0x7840d6409780e2 0x47408d80450042))) (q (q (w 0x6742d985b50916 0x1bfc44f828910ce 0x40c40d88170e02 0x14342fd813903de) (w 0x1c439c812100e6 0x94c01482050446 0x25c087824b059e 0x25c1c1820f0392)) (q (w 0x1c439c82cf0132 0x28200dc0970036 0x8635486b5013e 0xb4200dca950035) (w 0x66c0ee402982d2 0x6541f940718b52 0x26ca039c4810b72 0xb3c35986b100e2)))) (q (q (q (w 0x5a40de40718036 0x94c00d80eb0d6a 0x11ea00dc071059e 0x4a411640718642) (w 0x17c0da81990ad2 0x30e448c8905051a 0x25e3d886750a0a 0x1d344fb83dd0bb1)) (q (w 0x6c0a4409991b6 0x6f42a683c0818f 0x6c26989da81d7 0x272c145803a81f3) (w 0x1acc3588309135a 0x3e607c81038e86 0x4262a3859d0061 0x15e42c289cf1396))) (q (q (w 0x9207cc0f9022f 0xc9c145411d8036 0x52400d8b1113e2 0x7fa090c01b023a) (w 0x482092c03b00e2 0x6c07c8a3514b2 0x4a619c84428243 0x15aa090c4f70241)) (q (w 0x5220a1c52308f2 0x51e00d811d00ce 0x1d0c132809b11b5 0x48427b814682ab) (w 0x26da090c0f9024a 0x15cc0d286b30432 0x21840a141478af2 0x278401b82990287))))) (q (q (q (q (w 0x1acc4d987cf01c6 0x285c249822f0cce 0x15cc2c281470212 0x3e600d80f90242) (w 0x7f406484a91531 0x19d434c8401089a 0x26c04b81268243 0x236c00d890b13b6)) (q (w 0x26e08b80f90206 0x19d4090844b0d31 0x23ac61984348207 0x1045e08483089a) (w 0x16a4282811d022f 0x6c0a480f90cea 0x1134064831a828f 0x25a064c6750d32))) (q (q (w 0x3e4064812502aa 0x2fb20aac1470136 0xb440c98d5906de 0x51c04d81250f62) (w 0x2c3c112409b82aa 0xd44db4147951a 0x26c2bc81a50d66 0x51c35989b282ab)) (q (w 0x26c2c281550212 0x2643a1409b81f2 0x289c4e681250133 0x26d207cc01b0136) (w 0x6942b986b30432 0x26c12b80f90136 0x96c55886568137 0x9cc38b870f0c3e)))) (q (q (q (w 0x1e6407885a90a0a 0x1d346e4888281f3 0x397441788de824b 0xecc0ac865e82ab) (w 0x1ec40b483230602 0x94c0aa81ef02b3 0x6c0ed81bb0a16 0x106c155833682ab)) (q (w 0x2a8471c86910bee 0x5541028299102e 0x6ec2858253039a 0x5562d482190a0a) (w 0x1c410282991d31 0x5541ae81eb04a6 0x43c0dd850b020e 0x55604d8383001a))) (q (q (w 0x7bc1ba8e5d1d21 0x56600d81db02b2 0x6f40aec0710781 0x55401d8159031f) (w 0x142c083800d0706 0x55604d810f0376 0x484081c12f0205 0x9042058e98832b)) (q (w 0x145fa41998a16 0x2b6443c874d196a 0x6e463540058a16 0x1441088930416) (w 0x1f4443a8805003a 0x19a423b800705c2 0x158c09f81990cd6 0x24642fb808b0502)))))) (q (q (q (q (w 0x5a471c80971872 0x16a423186b90f62 0x6c0e682990a0a 0x72408781db0446) (w 0x1600d82050376 0x14142d48675022d 0xec0028252800f 0x41c0fc8195000e)) (q (w 0x26c0dd81c9021e 0x312a002c01b02aa 0xbc423881df0872 0xf43a6883b10d6) (w 0x120403184ef03de 0x24640b182970e2e 0xa5419c852f0326 0xa640ed87b10336))) (q (q (w 0x7ac129801b020e 0xd74075803b040a 0x7240aa8005037a 0xe0c0ac40058136) (w 0x32404d8107001a 0x142bb81bd0a16 0x1e04d810f0376 0x73400ec5390d21)) (q (w 0x1d741b7819304a6 0x22bc474882f0f62 0x76c00683831032 0x7201ec01b0532) (w 0x7640c88af105e 0x237c1d288330355 0x27cc005406386ea 0x54c00e806303de)))) (q (q (w 0xa342b186dd00a6 0x30e448c870f0bee 0x1ec40b48e39012e 0x141408781db0446) (w 0x73433a82050532 0x142c0e4801b04a6 0x43c0dd8577037a 0x81401e8675022e)) (w 0x6f428280070076 0x142c00285730aee 0x26c08781070376 0x1e0848268800b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,93090387505635191219912739),(1,73753182918159844549091500),(2,9371986444667795964084),(3,1040455223410491512),(4,1053968765165699183),(6,15704457325),(7,4095654622004349616158),(8,1446851659465886387777601076473050125935329468884072194101),(9,98967321255976),(10,110513133887609),(11,878304192388882523),(12,127006143864995),(13,253),(14,2190742900343816142564172455362596),(15,51177286006742801326478315735048618018),(16,124259243327529),(17,3136257265096450080786),(18,16912810108),(19,129757875871913),(20,123709823451257),(21,1062978719843836059),(22,990907380299677786),(23,8376949639651703506759070779891716),(24,127008023134409),(25,61662153604879651484008610),(26,15101141161),(27,127008023044247),(28,13490364585),(29,12215287865),(31,1062978717226328154),(33,4612172457220829257748),(34,36270652577777240387076114),(35,9408879927867479834798),(36,7527145384867362259103),(37,17114234932),(38,7748752016769568874162903241310238),(39,1144037462735388731),(40,1842014031989407748),(41,15906611389),(42,11437233557519181594646),(43,11275272295),(44,1135028616360730715),(47,13691617436),(48,846818694613259853994939433014),(50,118210050326582),(51,127008023060649),(52,2089175),(53,1008898684031033397),(54,972895729361346708),(55,581900431941196392972229640360),(56,15503646889),(57,77379554418014326361620654),(58,959373385405841557),(59,1067480119575486633),(60,4685882870672667492414),(61,12987570774167117348952),(64,15237582610421116452943),(65,2089147),(66,8265096208210587492441),(67,123709487956126),(68,12618144956902162472982),(70,465523227511554482182720107717173505802270),(71,855785096552456355),(72,1062978720179380314),(73,11476992165),(74,8302007711856162234504),(76,64077680670577712708386869),(77,1040455223209263225),(78,1243039682212888597),(79,1040455773165912136),(80,15436021862),(82,968380583385489559),(83,127008827957397),(84,17114603707),(85,76170665509905539972440213),(86,1787965339506991108),(87,106663500800151),(88,116011497177239),(89,24483625881584896529629188),(90,63475763668198435427893396),(94,4686036004055382941758),(95,62642404902179053321040163937266008068),(96,106664775925909),(97,117111008805013),(98,873797844385112213),(99,13422788729),(105,1008921229322191048),(107,15436021833),(108,1058459174680420443),(109,117110606323893),(110,421964425765109756637225047567853338902532),(111,12766295440071653785674),(112,123707676098736),(113,1040450275608412329),(114,1040456320841851048),(115,1040456322922045591),(116,103369909765495142908436565),(118,9445791435360673685667),(119,8707903651965998391465),(120,2089195),(121,117111478739113),(122,1039908021006615113016489181188),(123,134705678049449),(124,17114603721),(125,13422755943),(126,1040455773099483336),(128,12618072894360322195535),(129,40546220809685845690477403226084401237),(130,2576175533993281633381658390986807),(131,12080578612),(132,127008694264009),(135,14228062292),(138,69823731192479233377771605),(140,140753327890633),(142,1376380),(143,70729097265500169579045018),(144,9003069580889776644186),(145,532377692656381716642386911380),(146,126039150608789843204284466),(147,109963243364404),(148,15101034665),(149,126455917781044),(150,102814874558554),(151,12655038441751113818197),(152,1008923976355536948),(153,102815008776282),(154,873801142919979098),(155,1022576859644963049924278566966),(156,102266796179507),(157,837756402579759195),(158,14295916706),(160,17113743418),(161,4564077015903894520184652593537074),(162,1013431976378998965),(163,1058472921126330537),(164,138551887888505),(165,22971841336692315527487492),(166,12617969311018801160223),(167,8707921675711967461552),(168,1062978720179544154),(171,945824576987868009400348696607),(173,112162870960277),(174,127005874913353),(175,8634071626479874457757),(176,58639912856328522865852506),(177,15101190320),(178,222855202075917003447540531204),(179,210015244001311),(180,15101296841),(181,519993456301995038344159068250),(183,15101239501),(184,123159665344601),(185,115463853326510728799469599),(186,120960709206197),(187,1062978720179486889),(188,9371954898027645567028),(189,972882535221813384),(190,123158725075040),(191,931007684855556156964268351544),(193,106663500832919),(195,1067457577909420192),(198,1720533395853025308),(199,127007016280184),(201,140752589389993),(204,4381515518197241950627276738175026),(206,856686849419555600068040286212),(207,113945944534690002327232597),(208,27985420396),(209,8670938099076373094452),(210,963886881912594521),(211,11342758052),(212,25703719020),(215,4464548965035050205204),(216,1062978719843942569),(217,65289927318515056148496543),(219,819753550150434983),(221,14362280022),(222,13422755912),(223,844313494799525027933093249079),(225,4739371154991537050113318921270011337239789602),(226,264946674236677399775751061508),(228,17046683768),(229,1040455223410761897),(232,11437553315291882373142),(233,117112149811369),(234,1747438439814627332),(236,94569275629730),(237,16912449656),(241,14094321396286896169022),(242,129758144258138),(243,14094321396286896324699),(244,8265105225301823004767),(245,13422755881),(247,12483231802),(249,17047289982),(252,138554908508340),(253,140204644991034),(255,92367097372725),(256,127008828219573),(258,12214796342),(262,1805985234970443780),(263,15704457322),(265,4021831609216381108274),(266,569508035374402786927337349256),(267,71335294317885145298198618),(269,123159664599129),(272,208915598319661),(273,983045),(275,15100526712),(276,213860246470686),(277,1697926885017321503),(278,1013432525530710106),(279,15704498285),(280,217708537167902),(281,1062978719843983450),(282,1058458074095050908),(285,13909417057455665012824),(287,70730683861141889788338338),(289,9371900854832250650687),(293,15033368672),(294,14295916634),(295,4686036005152746823733),(296,8523355140938119159977),(297,11275272232),(298,9003051542850559189161),(300,215509513912350),(302,77379775873533097574719664),(303,8744662015630579728553),(304,520009945263114715100999895659087248195588),(306,100067638444037),(307,8518926508086080325363338781818884),(308,13423149176),(309,1022438076189417620),(311,56826413423918640950165658),(314,17114693801),(315,15101239477),(316,572025879401316414),(317,127008023126223),(319,134705678377151),(322,1040449724845842552),(323,1040444775902650537),(328,828761848849703048),(336,1008925627905638600),(339,113945944449108414865014869),(340,8523364152535419920468),(344,13020602547),(347,118210990366889),(348,1040442027123564713),(349,13020651699),(350,1787965338231652356),(357,102766959763461586377465914),(360,13423149177),(366,7858884998530153046070),(367,846777897163456660),(372,1058472918173245614),(375,25301065836),(378,51509836397080758508655971241354838034),(380,73751227320066710067929236),(381,127006882062505),(382,8486407597498865926313),(384,127007418966199),(387,104465887043750),(392,77073633226942372765196338),(393,123159665246297),(397,1040455772226904242),(398,8523395679932775022761),(399,2089185),(402,65289927318515056148496520),(405,1711470125062791288),(408,129207784399021),(409,9002857884217955917972),(410,117110606307492),(413,1039908021006615114665756622852),(417,15839535273),(418,122609976328282),(419,14094897809208430493775),(421,572025879535640670),(429,520009945263114715100999819091845329420292),(430,116561655300165),(431,3449189),(432,129208119795838),(443,129757473218729),(449,15704457315),(452,1040456322989596868),(458,7010577996310549627037),(460,1711506404919828540),(472,4648930821983982436382),(480,11275272265),(484,109963377582134),(486,27986313341),(490,58487999441027179066981026689173405700),(494,116560783286356),(496,968391031363494057),(498,8707872122370828861616),(500,2089050),(501,4611956265194912890916),(507,1013431426153382063),(512,15772475558),(518,13624737989),(520,1040445325658349719),(521,106397868775002447660253216),(522,1099005316765753507),(523,948300458099523997570186256388),(526,68623626614880074489707731238575890436),(528,1022576859755666034014544347166),(533,999920077112557658),(535,123159664590943),(537,121509458256066),(539,130306356609221),(545,123707676098729),(547,4686035996356653801525),(548,117110270763172),(552,115463853326546462927396911),(558,15100878911),(560,1751970081485447198),(562,855787295105949855),(570,17114521783),(572,14430134362),(573,127005942538409),(574,14499703851815465615364),(576,13825990843),(579,999914579554418778),(582,3320792278522405650501),(584,1008916280176746554),(586,12544330959009425547284),(590,15237582628563058335823),(591,129206509461594),(592,129206240960602),(596,14161297498),(598,9371950397177200033966),(602,15680218895398507987012),(603,3800466178381640704032),(604,1135030265761988697),(613,918833841128571028),(615,1751948089373245444),(620,127008492937414),(625,122609976598618),(630,38386973837479376612474902),(634,9408879927317589729449),(639,123709890928730),(658,123710025097306),(661,14430134434),(663,15101051049),(671,127008023060663),(676,2877975834164675854366),(679,121510330343514),(681,121510330736730),(682,873787398823305306),(684,999920077649428570),(685,2804103275731411501060),(690,9371954918370355429467),(702,9298167940975871361115),(703,1062978719843680421),(707,8523418180336443785364),(717,129755996815529),(718,127008023142558),(722,17047027838),(732,13825851550),(734,1711436585125765173),(737,9445881487010645278889),(754,123709890928812),(774,115465033918149040544563231),(796,25503285373),(808,15436677241),(815,140753327743177),(832,127007083372723),(834,15385147555811403907122),(842,4611956265194912890900),(854,127007888924841),(864,123156577591392),(876,76775054677783553795899487),(883,1022595298863129988764430721106),(894,1013422079096586421),(897,1153044663735222448),(900,123160269340847),(904,104466155479210),(906,1099002567986790587),(934,229256563482677),(944,3449143),(945,1531273906991308868),(946,101166412513444),(970,140200014946470),(976,102816686727334),(981,1153045214564942037),(991,13490266278),(995,210015244501039),(999,127008022913193),(1007,8438017250203577189429330403844146),(1013,855787295441494176),(1021,15705358435),(1034,15827792847988184399940),(1037,231453774987314),(1038,134152566669469),(1042,1040432681140428963),(1048,3416373),(1049,3449141),(1050,103371680990678046988755026),(1052,3383607),(1059,3383611),(1070,3383643),(1072,4612172461069321281586),(1083,3514715),(1084,3416411),(1086,14094370921041806483550),(1089,229254751731762),(1094,15772475590),(1098,819750800968704165),(1101,4686036004055584063548),(1109,3514721),(1110,103915929772194),(1113,118211795779765),(1116,3416427),(1118,3481963),(1128,15503909059),(1129,129207784521901),(1135,11363757331797856657449),(1139,129208120090800),(1158,139651399532665),(1162,127007486189734),(1164,140753260781773),(1168,13423149193),(1174,4464553466435654320178),(1182,6789212563826609037448),(1183,15503769795),(1185,1720444882952609847),(1189,110512731136164),(1193,118211795820725),(1199,129207784521884),(1211,109963646017594),(1213,138553901154425),(1215,1720444883556900943),(1217,4612231013362437890104),(1219,878304192523108507),(1221,94569275646117),(1223,118209782390950),(1231,1531277205727518793),(1235,11437553315291949621286),(1324,138554169589859),(1332,4685936913868196036687),(1338,3121461),(1344,1720444884026351671),(1350,129208119845033),(1358,918838790139035802),(1368,1067481769648562348),(1370,15906726044),(1372,3449173),(1373,11363757331797856657444),(1376,1040449725718405270),(1378,1040453574143418569),(1380,4686036005156035502171),(1381,1387207645035118597),(1385,126458870571104),(1386,3383679),(1388,3416405),(1395,15503581347),(1396,1035951067718426709),(1401,15436415097),(1407,562982392772861988),(1412,3416445),(1413,127008761438415),(1415,15503532195),(1418,102816686727318),(1420,227057674731582),(1423,4612172458870298001482),(1432,227064117452862),(1433,3449209),(1438,140753327751341),(1440,22885146684),(1443,127008761372873),(1445,127008761110697),(1447,1153045214430625993),(1448,3121493),(1451,140200014946454),(1455,12544182333624451244061),(1458,1153022671958958240),(1460,8707921653169563066538),(1461,1558298803491758106),(1462,1098981125765111972),(1463,186922882998277),(1466,3383639),(1468,3449175),(1474,14093884482798926389303),(1499,1693419986855043128),(1502,13691756731),(1503,127008761372879),(1512,25502392427),(1518,1459212463790161989),(1525,1013430876934611104),(1537,1040449722563969175),(1547,1157529020365422758),(1550,1720444882482815007),(1551,15495828025202067570717),(1555,11585127268431583174682),(1557,209465085984824),(1559,126458065264724),(1562,129756131041456),(1563,4612231013361833705528),(1564,15101141168),(1568,139653412798585),(1570,563003834994483253),(1583,129208120172745),(1587,17181548720),(1590,1720444883153903647),(1591,846779546229661850),(1592,208915598319645),(1595,13691756725),(1598,9371806279240076607639),(1599,116561655308372),(1600,1153025970829394089),(1615,102265856663610),(1619,134705678311625),(1620,963877534856102039),(1624,98967321780276),(1626,1531272257522516045),(1628,1098990471412596908),(1632,138554371817629),(1637,17114579119),(1646,1932097572764844112),(1651,12550856854),(1657,11363464596172608782381),(1661,1040435979272667305),(1664,1013428674756788372),(1669,1013430876934578336),(1675,127006881996969),(1676,1531273906991308820),(1679,2089143),(1680,14429937847),(1681,12618009845614873600022),(1682,1720444882751512638),(1685,963885232645791938),(1688,990910129817165945),(1692,1387139475112747028),(1693,127006143865001),(1694,1720444884026613847),(1695,124808261599429),(1704,127008761045161),(1705,127008023158985),(1708,17181802665),(1709,990910679573217461),(1710,563009333626552370),(1711,4612172461069052846130),(1712,8523364145386782736542),(1716,106664910143639),(1723,8523418197381021769911),(1725,103366643867802),(1726,1040432131183288470),(1729,127006881923235),(1742,117659959255191),(1746,8486511197879192567903),(1747,9372081019710214209631),(1761,9002835366219147919508),(1769,9002929941811993804948),(1772,1144028117624897718),(1774,1135024768069632083),(1784,14295720117),(1792,1008922878186299481),(1804,918838790138970266),(1807,4605416964377704398882368157083777097883959324),(1814,11585118262331840045098),(1820,15101313225),(1822,990909030104334517),(1825,71333560148283137287602345),(1828,1153045212282880169),(1831,25502392397),(1833,8265105225301822791752),(1834,1008908583192756275),(1838,1860040527677186101),(1845,118210520432791),(1851,7010609525906256240800),(1862,1035932929870848162),(1868,3615958201949028384818),(1872,140752321093808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xdc00683830285 0xa6400380e3028e 0x164c0848285040a 0x43c08381db000a) (w 0x70a002c01b0136 0x2ec05c81c5096a 0x71c0e7846f08d2 0x2ae434885410a76)) (q (w 0x1d7447788f106be 0x7bc0de835d06ea 0x1434006820f0706 0xfa407880a901f2) (w 0x76c083810f000a 0x1600d809b0446 0x2bca003c01b12f5 0x143288005006a))) (q (q (w 0x4b455a803e8017 0xdbc01f8d7a807b 0x2ec34a403f8dba 0xce412f406386fa) (w 0xa6c0a0408b852a 0x26e0458376812f 0x2a616a8a750eb9 0x2e6354809b04a5)) (q (w 0x2ee00580050142 0xa6c14c806503dd 0x28405d80fa80cb 0x273a002c00b000a) (w 0x2774117819f0346 0x2edc00d89db0096 0x6c4ed89d31306 0x26ec0cf89b68017)))) (q (q (q (w 0x1d0c01286b30b4a 0x260c4dd40bb8036 0x317c01286b3045e 0x27c205dc01b0176) (w 0x32600d8a051a76 0x31c4075c0230a75 0xa7c05d80c90442 0x1c7c14d8299053a)) (q (w 0x236c5848ad90016 0x7a064c0050e86 0x2ea00fc669196a 0x183404640bb800a) (w 0x28d43e3802f093a 0x2dd456a8da71bba 0x292c530874311b2 0x1a4c23180670036))) (q (q (w 0x1d0c46d88311596 0x23606480bb000a 0x18e405dc6dd0121 0x220c4fc850d0eae) (w 0x7a08bcb09125a 0x18e200fc71b0cd6 0x7c08b812d98be 0x324046874d0442)) (q (w 0x236c56c8b091062 0x7e002800b0e86 0x6bc11782c9186d 0x6c14d8e55140a) (w 0x3260458d58811b 0x45e00d86b31386 0x1acc5db80c91375 0x23408b812511b6))))) (q (q (q (q (w 0x3c43cd80830a1a 0x14005801f07d2 0x160c03386c0803f 0x7e002801f02e2) (w 0x1c7c14e829f01d5 0x2c24638822115b2 0x1912033c74311b6 0x8ac1a380b30ab6)) (q (w 0x1a945228a551c9e 0x88463880671596 0x20c456a88ab000e 0x236c46c88e31612) (w 0x19c003408d8e86 0x1fec003822f10c2 0x2ba404683e901e2 0x140058463003e))) (q (q (w 0x289c04c89cc8017 0x5c200fc00b0036 0x2c00f8c2f0552 0x3546be400b800a) (w 0x2de43598089135a 0xec09889cf0676 0x274c2c189db1216 0x14fc01d401f8036)) (q (w 0xad415c817880cf 0x277401d8067003e 0x125200fc12b0096 0x19e16282c31682) (w 0x142c34288a700f5 0xa545178da50116 0x11ec56980670d4a 0x7c01d81ff0612)))) (q (q (q (w 0x7fc15b800b000a 0x2c002803b003e 0x7fc23d80071882 0x2c184803b003e) (w 0xadc0b84007800a 0x23c456894a80cf 0x1c3cd83bf0b86 0x7c0ff829500ce)) (q (w 0x14005803b0612 0x7fc23d8c2e800f 0xc2401d8007139a 0x6c0a480078016) (w 0x1d5c15380ba8017 0x2f4450c89f50c72 0x2c3a6817d0d62 0x1d0c46d8b09024e))) (q (q (w 0x194400280071c02 0x13943c0400b800e 0x1e6c14a87030e2e 0x1c00582d1003f) (w 0x11ec328400b800a 0xc24003812703fe 0x31fa005c00b0076 0x6ea003c00b000e)) (q (w 0x2e62f81210206 0x203443f818d0825 0x23638f80ad16be 0x23416b85371ab9) (w 0x22ac348841f084e 0xd7c55c883315aa 0x18e447788e911e6 0x88c005800d0706)))))) (q (q (q (q (q (w 0x72423181db0496 0x9843be408d8036 0x1a1465a88a711f6 0x10bc0dd850b037e) (w 0x7240ed824b0446 0xc2047c01b0532 0x341c1886108f2 0xfac1bd808f18be)) (q (w 0x234102829900c6 0x18e00d81db039a 0x94c013c08b004d 0x94a031c10700c6) (w 0x23bc013883311be 0x340f783750eba 0x41c03180f10106 0x1d5a031c01b03b6))) (q (q (w 0x23bc31c875b007e 0xbac4428ab9026e 0x104124893c807f 0xfc29d8b5f0046) (w 0xa6c14e829f03de 0xa540ed81070e3e 0x357a011c01b0642 0xadc0dd850b0426)) (q (w 0x1aa412986650046 0x92c03180a10392 0x229a011c01b03b6 0x7bc3228b69079a) (w 0x13bc73b8aff0316 0x7b474681c1115a 0x252c389893d042a 0x1043df833905fa)))) (q (q (q (w 0x94c14a80230116 0x76c12581070d52 0x8e00d80630142 0x1e6c35480c904a5) (w 0x8e03180a10046 0x142400683831ab9 0x6c0ed811518be 0x348403581ee807f)) (q (w 0x19e0b8806700c7 0x23bc29a883305ad 0x440068639003a 0x7b474681c1115a) (w 0xbf44a58713042a 0x22c02087bf0672 0x8143548253052a 0xfc050866500ce))) (q (q (w 0x1940ed824b0392 0x7e4087802302e2 0x6c0038107000a 0x7e4011817100d2) (w 0x6c003810f000a 0x6ec28581048023 0x6c0ed824b003b 0xcac29587148047)) (q (w 0x198c4778b0f11a2 0x76c29d8e991572 0x71c06e403f8036 0x22ac3488c6d068e) (w 0x23cc1af876115aa 0x3431c88ef11d2 0x19600d81db0446 0x7bc4778761134d))))) (q (q (q (q (w 0x77c36e87150eae 0x19d4200817711a2 0x1c6c288850f00ca 0x8c2ab803f0a12) (w 0x63c102829904d2 0xd740ed810703f2 0x43c00881bd0b02 0x1400381c90496)) (q (w 0x440de80d70036 0x7c1294023800e 0x440de80230d6a 0x3a2008c007000a) (w 0x7bc4778b1516f2 0x5c4005806b0c72 0x41c0fc80710a7e 0xc240ed810f0496))) (q (q (w 0xec00280070392 0x1c0c7801b0022 0x1522005c0110076 0x31143be87c702ae) (w 0x6ec285841714d2 0x76c1258223085e 0x18a011c01b0cca 0x41c0338023056e)) (q (w 0x4401d82eb021e 0x1c05080050392 0x2c05080fb0016 0x9c41d8400b800e) (w 0x16d426d8e2d0236 0x10bc06f819d083a 0x23a4423885d08ea 0xe0c0f783750eba)))) (q (q (q (w 0x20c286800d041e 0x2c3ba83e901e2 0x43c00281070446 0xec175800703b6) (w 0x1d0a002c01b0022 0x9c4e54007817e 0x1792005ccb10d62 0x1ec40b48505167a)) (q (w 0x26dc00389ba8023 0x241c62f80110436 0xb4433f822f0dd2 0x6c36e80250d66) (w 0xa4c61c4007800a 0x86a011c1690bca 0x23bc59987431aa6 0xb440118757004b))) (q (q (w 0x1e0028007023a 0x8e3588027142d 0xd0a01fc01b000e 0x1f1c00740638dba) (w 0x181c69e80810c1a 0x3e5ba8ad50a26 0x2c24032c0630ead 0x1b7403d406791b6)) (q (w 0x22ac46d8b090eae 0x53c117406b91c6 0x9c507407b8dba 0x86c0f1877700d6) (w 0xa5446c8ad503ce 0x4b403d875680d7 0x2c2414a86b100d6 0xfc003806711b6))))))) (q (q (q (q (q (q (w 0x1d641b7819280cf 0x1174692406b8f62 0x23a456a80351416 0x11743ef408180d6) (w 0x278414c80651612 0x140e5851f00e2 0x1ac42b980630102 0x330438940658e86)) (q (w 0x159426284fb0afa 0x39c053826b0aa2 0x2d1c5628ac1194e 0x20600d851f18be) (w 0x116458781b30ac9 0xce418e80e309d6 0x19410d851f0ae6 0xfc003800b000a))) (q (q (w 0x7ca01fc0670e86 0xbbc0bf4065806a 0x8bc032801b14c2 0x1c01f8a6106c2) (w 0x162404040078036 0x1427f8028807f 0x24464f4029800e 0x220a032c6dd045e)) (q (w 0x71c34182c7099e 0x206177874280cf 0x1c08e80650436 0xb42014c029009e) (w 0x1c12680290062 0x2441174029800a 0xd40a440318dba 0xe8c59840358036)))) (q (q (q (w 0x1ac29787ab11d2 0x1403184ff0f62 0x6c0114035806a 0x114c68b83448047) (w 0x8c0144065958a 0x1c4c01380d28047 0x1b7411788e702a2 0x9c0be406b852a)) (q (w 0x11441ad408b806a 0x393c01383c918da 0x1ac3ac837d0116 0x2b5441c88ab0442) (w 0x236c46c88e31612 0xd410d874304ca 0x22b4637406b80e2 0x12440d3872b026a))) (q (q (w 0x111c0fa8d5115ce 0x38c2fb834508b2 0x1ac42b989e1063a 0x19403d82ef0e86) (w 0x93414a807100d6 0x2c0118035000a 0xa2003c029000e 0x28c02a400b804e)) (q (w 0x2c486402383be 0x3e450b4007800e 0x7ea005c01b0d62 0x144c3a188d91cba) (w 0x285c27a8a350972 0x296408e800b0d62 0x12c1f4800501e2 0x1a005c01b000e))))) (q (q (q (q (w 0x3c431c4027863e 0x9c16880250053 0x960058007000a 0x35441c4843304d5) (w 0x234427a80470186 0x2ccc3a185730436 0xa458788ef027a 0x940138007000a)) (q (w 0x96c38b40078016 0x14140b480110bca 0x460ef81a68017 0x25ea012c00715e5) (w 0x1942013c01b000e 0x9601280070136 0x1ec40c9816f1779 0x2b543068e1e8053))) (q (q (w 0x4267403596ea 0x8843e381d5006a 0x20c456a8c1f1c9e 0x236c46c8b331612) (w 0x369410d8a2f0e86 0xc92000c92b148a 0xf8402082fd03da 0x162415b83390f7e)) (q (w 0x2bcc3288035852a 0x14cc4ea8a550002 0x9c0128007000a 0x9624f84868003) (w 0x9e2a986ef042d 0x10628c848f0b6d 0x322000c6a50001 0x457986510f36)))) (q (q (q (w 0x153c0164001800e 0x8dc15d805f0942 0xf45de8e1906ce 0x1bac23e4007804e) (w 0x12042718024804f 0x9628f8007007a 0x31b40b68041026d 0x144013887504b2)) (q (w 0x1df442e86e90dd6 0x1bea01ec5fb15aa 0x6c2fa40418036 0x15600d81da808f) (w 0xe62035c01b1981 0x6c055408b8036 0x6e00d8058811b 0x16d202cc29500f5))) (q (q (w 0x23e42e842102da 0x69a048cab50b35 0x155c29981650046 0x22940b386408047) (w 0x1f1c059803d04b2 0x17ec37486eb12fe 0x1a5c4d3403d804e 0x2663a6883b049e)) (q (w 0x1aa40de803504a5 0x94a01ac6930d4e 0x19d462f802100b2 0x269a04dc055001a) (w 0x94c03882050022 0x20cc55d88df0382 0x1d3441d85bd11de 0x46000810700aa)))))) (q (q (q (q (q (w 0x2a3447380491ac1 0x120406c8253052a 0x945df802111a2 0x192012c675111a) (w 0x2f4402a403f807e 0x4d42538a9c8093 0x234458781d50576 0x1df43bc83a308c2)) (q (w 0x8a41d5877a80cb 0x101401140a388c2 0x1a4440a81c1038e 0x28a011c42309e6) (w 0x19603281d50c06 0x38c0fa81f11ac1 0xce42c681a700da 0x2a41f580b70382))) (q (q (w 0x33ca053c05506fa 0x8c053806506f6 0x1d8440d8ad502e6 0x23a4479835f1066) (w 0x154111804911de 0xf52011c1bd0532 0xb4c348837b08da 0x20cc0b98045038e)) (q (w 0x20ec45388fb06be 0x1c0437f851b0a32 0x2b246ae81a111de 0x6f401185fb0eae) (w 0x1c41028299007e 0x41c02a8223052a 0x7bc0128383041e 0x92c0e4809b0022)))) (q (q (q (w 0x400280350142 0x9bc1b783ea8047 0x81405786a10532 0x19dc6bb8ac108a6) (w 0x1ad401081bd0cf2 0x7bc0118253039a 0xd4050809b0022 0x7240838055000a)) (q (w 0x12dc01e40118002 0x8a409e8167000e 0xd044bf87c710fa 0x1ba437581d50dbe) (w 0x8e14c81368043 0x4f400385131aba 0x2b543be887d0746 0x961a0875711d2))) (q (q (w 0x111c02780710409 0xd60e4810700aa 0xaec08085730005 0x23041b387070e4e) (w 0x1d6c1d1802706de 0x1df43e3877918e2 0x21dc5bc88fb11e6 0x12142d9889f10f2)) (q (w 0x144c198802b0da6 0x3436f80310cea 0x1a4c02a82230dba 0x1c289808e8007) (w 0x1df443e83a3027a 0x1ae43ab88e915aa 0x2640798204804f 0x1a9c0de81c900aa))))) (q (q (q (q (w 0xfaa015c6a904a6 0xdf428988e90046 0x4f4010800718e2 0x1e3be887d0746) (w 0xb5a010c0f30379 0x81414c8883013a 0x8343f980210047 0x23ec4198b0918e2)) (q (w 0x1ba4345800711fa 0x88c29980250dd6 0x10bc0e4824b00aa 0x94c35386650376) (w 0x1e01581ef0d52 0x1c10780090695 0x10bc0e480550142 0x9c5e8820e800f))) (q (q (w 0xd40f781070006 0x1402a81bb0d26 0x582004c1c9085e 0x8fc3668677043e) (w 0x6f45b582b5091a 0x73435a80190d22 0x1c42a4825302da 0x41c002853305d6)) (q (w 0xe0c10781ef0376 0xdf404e40198746 0xaf40e38d3905a6 0x8c428a85170fda) (w 0xa6460e881b0146 0x22f442e8019040a 0x23c4474835f1066 0x1de437f800911de)))) (q (q (q (w 0x88c299877d0f8e 0xc0138383041e 0x1c349803503de 0x4421781bb020e) (w 0x1402a824b0392 0x2f7436640098002 0x94c1b286b5043e 0x14cc03883b3056a)) (q (w 0x19c3488023000a 0x8340ea88630fe6 0x393c638836f00a2 0x2c2445c808b0442) (w 0x23f447d835f1066 0x9c10783830012 0x1a4c01a81ef0006 0x88c0028533000e))) (q (q (w 0x10bc0e4810700aa 0xe00080110376 0x341c180970621 0xc1f4810701e2) (w 0x3402001c00100aa 0x167c0b78e4902b6 0xbcc0ef80d5034e 0x1d341d2883b05e2)) (q (w 0x1414c829500aa 0x1e00081070006 0xc35380b90379 0x7aa004c0010142) (w 0x463d882530016 0x81400187b1000d 0x7ba003c00100e2 0x1400880070052)))))))) (q (q (q (q (q (q (q (w 0x40e480030002 0xc7c00140018012 0x12ec02340018002 0x4cc243855902be) (w 0x2efc23c84810b72 0x1942001cd51068a 0x7fc01d800501e6 0x4a003c12b0002)) (q (w 0x401d80f30d52 0x1c05080fb000a 0x19dc18d82d0800f 0x1e8467381fd1ad2) (w 0xc2402789c9056a 0x1c01d807103fe 0x1c40ff804b0002 0x2600380010076))) (q (q (w 0xc043d0841119cd 0x1416e803503de 0xec12582eb0612 0x240e48001000e) (w 0x26000803b1a3e 0x2cf4330805301c1 0x16e402f84fd0526 0x24840888095019a)) (q (w 0x2d94005859f02de 0x1ec4184819b000a 0xec003800900e2 0x2dbc48d40018002) (w 0x1e1608000800b 0x5d42a785530995 0x1942004c001019e 0x2e57980010072)))) (q (q (q (w 0x1c3ad814b1a31 0x4e00380f48023 0x1cec06782f91b85 0x663ca8b570002) (w 0x415682010635 0x400580150043 0x407b82548047 0x9e33a8232804b)) (q (w 0x2d4243808d0121 0x358415880a50aaa 0x2c3c44688d1068a 0x423c86751aa2) (w 0x19d403b81b08053 0x8d403a402b8002 0x24c1588dd301a2 0x19d401386d503ca))) (q (q (w 0xf92013c0010e76 0xa545df834311ce 0x2c01182d10cea 0x14ac0628122806b) (w 0x2c3c46882e90b72 0x2ad433a8d51177e 0x8c01a82d10002 0xac16840358016)) (q (w 0xb42015c0230016 0xee005802302ee 0x1b7401581a50101 0xae01180350076) (w 0xd6011800905a1 0x86a01dc02b0c71 0xea01ec00104ee 0xd601a803d1856))))) (q (q (q (q (w 0x159201dc02305a1 0xc740368d3f1616 0x16341a180cf098a 0x1dc19688b31a62) (w 0x8c01fc0010d5a 0x5f2024c00b006a 0x24343a1823b0686 0x1dc01a8049007a)) (q (w 0xb44000800b0046 0x3a8433040358046 0x2143d8819b0a06 0xdbc63b8c370ae6) (w 0x3804040403d8002 0xcb401e84428093 0xa1a01ec001052a 0xa54024803d02c6))) (q (q (w 0xac11780230016 0x8c1688001006a 0x403b82748057 0x7e18f801e806b) (w 0xae015802305a2 0x31a01ec7cf01dd 0x18e2015c02b0046 0x103469f805f11a6)) (q (w 0x356c459881d0aa6 0x423c873b0b1a 0x40a284428093 0x140c1fb8bea8097) (w 0x12c0c483d318ee 0x164c0cd852f0886 0x1494116404b8002 0x403b803c809f)))) (q (q (q (w 0x14601082d0807b 0xf2029c00b0f9e 0x40fb8287122a 0x245460b825c807b) (w 0xa5414382fb004a 0x415681f71696 0x96005805300a2 0x401c803f0011)) (q (w 0x138c035813a8013 0x1c4c73580c1016a 0x234444684d90e56 0x2efc13d8b0f0b3a) (w 0xfe000807d08b6 0x211c1658c270791 0xdbc47788e91572 0x6042aa84650eae))) (q (q (w 0xe406080b50226 0x14629588d10002 0x75c1ec824519f5 0x304391876505c6) (w 0x1c0c6a88a8d03ea 0xc2402885b911a2 0xe403d803f0056 0x201fc001052a)) (q (w 0xfc0634051904a 0xe4015830900a2 0x24fc735403f8002 0x23441584037806e) (w 0xc240288037007e 0x2448680010056 0xac18480390096 0x26000800b004a)))))) (q (q (q (q (q (w 0xb4201fc4f90e25 0x940048015802a 0x30d412840098002 0x14e000829500ee) (w 0x426084bf1c79 0x65c6ec839480cb 0x33c03284cb01a6 0x196389800103a6)) (q (w 0x2c011829500ee 0x31f2033c001004a 0x65c1ca810b151a 0xa540bb8ab50196) (w 0x390c02f40718002 0x376412387eb032e 0xa5438980d300fe 0x243202fc00118ee))) (q (q (w 0x10ac0218a1b00f2 0x10e41d181890302 0x24fc0c383d301fa 0x69c07f867703ea) (w 0x75c14880b70182 0x1ac02084cb008e 0x86c0288c7700be 0x19c1508071045e)) (q (w 0x8c063802b0612 0x400580250012 0x261c36c82788083 0x33ec35083a31a56) (w 0x42a023c5b903ea 0x17e00080c10306 0x25dc03081e91285 0x23bc4748b7915aa)))) (q (q (q (w 0x106421c86390436 0x2c62030c0c70952 0x10c47486d90486 0x2dc0308757002e) (w 0x5e063822f0436 0x1d5c4798cdd02f9 0x5c0858d9d0db2 0x11c0c8805f0cee)) (q (w 0x16c063822f0436 0xa84038805d048a 0x144012800900ce 0x8c2cd802b0612) (w 0x12fc26084ef007e 0x10414a800b0e26 0x10e108869a807f 0xfb419982df0e46))) (q (q (w 0x11e000810b021a 0x2b54691894313c9 0x23a40be897716f2 0x1b64016875711de) (w 0x11c06a8d9d0162 0x86c02882b10182 0x132425e829518ce 0x31c117890d007e)) (q (w 0x9400482a100e2 0x8c033802b0612 0xb600080410016 0x4341f6804305bd) (w 0x19dc65480170216 0x319c02d8051005a 0x132425e8437052a 0xa84038890d007e))))) (q (q (q (q (w 0xac18480250012 0x104005802300ce 0x2244f2402d8002 0x25dc12183a516f2) (w 0x1d5c44d88ef02fa 0x61436c846506de 0x5c08580d51b3a 0xb40c8805f0cee)) (q (w 0xfc21b84bd0992 0x14414a804100b6 0x1c4063822f121a 0xc2401280090542) (w 0x2c01180670056 0x110c6338c768013 0x2e00087b1052a 0x2601583090012))) (q (q (w 0x2400ac0250029 0x401c801f0002 0x5e00c80008013 0x2600080090029) (w 0xe041dc879b1901 0x5aa00ac001052a 0xabc46880370182 0x282a00cc0010952)) (q (w 0x1ac44f08e53005e 0x2ae4002890d0032 0xc43ab88ef11d2 0x1440be8e0107ba) (w 0x110c00a86511a76 0xe0401c8df1065e 0x1d5a002c0010012 0x5dc37386dd11d2)))) (q (q (q (w 0x241c082af06c2 0x23a200cc0010a1a 0x6431c890d0dce 0x5f432880050a1a) (w 0x37c401c83dd055e 0xe041978443002a 0xe406380010012 0x2002c03b0002)) (q (w 0xcbc00040098e76 0x661968000802b 0x200fc3930001 0xabc00040238702) (w 0xae1728000804b 0x2016c007062d 0x33c000402f855a 0xde5b680008063))) (q (q (w 0x201dc98f0001 0x370c000403f9972 0x10e6f880008083 0x2023c9530001) (w 0xe4000405d8b0e 0x17e03b80008073 0x2030c4490001 0x1a0400040678dfa)) (q (w 0x1c606d800080d7 0x2019c0330001 0x1c440004075866a 0x1e620a800080ef) (w 0x203dc00704cd 0x1c19d407d84ee 0x1fe1838000800f 0x2040c0e50001))))))) (q (q (q (q (q (q (w 0x1bc0004085823e 0x1f3c0fe81d88003 0x1da01dc0610076 0x362037c3b5047a) (w 0x4d4042407781da 0x1443918677006e 0x8c01280190006 0x6600280548007)) (q (w 0x3ea01bc0050445 0x15c00280a10072 0x742028c0050142 0x43447780d50ec2) (w 0x11c2c680491242 0x64018801503de 0x2ae40094047800a 0x6401b899f0b02))) (q (q (w 0x257c02d80328027 0x6c274800100ee 0x545a78e3900e6 0x141401180250f62) (w 0x1c24665400180de 0xe8c06a84ec804b 0x7240dd83130872 0xec6c1807f0606)) (q (w 0x10400f898b002e 0x1c4030803d0042 0xc40048051005e 0x1403e824b002a) (w 0x14c14a8064802f 0x14402f807d0086 0x9c006401f802e 0x9e00280510dba)))) (q (q (q (w 0x43403c81df1805 0x2d1c2c680471242 0x5402e80430012 0xbe126803100a2) (w 0xbc0dd81a91709 0x72403e824b004e 0x5c102804303de 0x9e0028019003e)) (q (w 0x1b741b7857f00e9 0x2c240d0875b0c72 0x9c2fd894311f6 0x1440e4801f00ba) (w 0x1f412580150062 0x5c102804303de 0xaa00fc0050032 0x9434d81b7112a))) (q (q (w 0x7c01a806900ba 0x14403e8015002e 0x142004c0310012 0x57402840178042) (w 0x5e0028017037a 0x4e45c2868511f5 0x64285820503de 0x2de441a401f800a)) (q (w 0x10bc0b8850b000e 0xe40408b470376 0x92c1f481c9002a 0x640288009021e) (w 0xbd2003c005006e 0x11842888843005a 0x2a046ae8c6d068e 0x1d8456a88ab074a))))) (q (q (q (q (w 0x23a447981ef0272 0x83c1c1800311de 0x82402c80290eae 0x5c10281c900a2) (w 0x1c0de858107d2 0x155c1258009021e 0x6f41e08019000a 0x72400e8005000e)) (q (w 0xd741f48017040a 0x43c00381bd0b02 0x1400c824b0012 0x5a41fb804e8007) (w 0x7ac00a85051c72 0xc00a800b04a6 0x2d444cf4003800a 0x23a400840078eae))) (q (q (w 0x5c400f800f0682 0x6f455c8c5f0376 0x92c2fd801300f6 0xc28680510d26) (w 0x1b7c1028009021e 0x3c40e486e90dd6 0x6401b8017001a 0x18c1e0400d800a)) (q (w 0x343d88119037a 0x27a006c0050dba 0x92c08a85810e52 0x14004810f00a2) (w 0x14bc1da804a801f 0x4440368921010e 0x66c0288109002a 0x24840bd80868023)))) (q (q (q (w 0x3841f98443051a 0x2ae4477875d06de 0xd7400880b70a82 0x1ec408480690336) (w 0x1442b98015001e 0x2408780030a1a 0x1400c800d002e 0x122c6368044801f)) (q (w 0x2c7c38086ff15aa 0x2b2447482a50546 0x7245e888610bf6 0x317c034820f0706) (w 0x43c001850d00a2 0x3400b82050012 0x4600c80050496 0x92c00880070379))) (q (q (w 0x340018009021e 0xf02003c019000a 0x23bc3ae836f0252 0x340de80119572) (w 0x1c084835d0ec6 0x24087800300a2 0x1e00c8005001e 0xeac45388fb0099)) (q (w 0x4c09781a1029a 0xc28681c9017a 0x6ec0068205021e 0x5c4217824b002e) (w 0x1400c80070012 0xe0c09c8860801f 0xc00780f10106 0x5c0068009021e)))))) (q (q (q (w 0x19a007c019000a 0xc0008919095a 0x38e400587b1002e 0x66c68583f701f2) (w 0x15dc0de85050ae6 0x3c00381bb021e 0x60028009002a 0x6c0008ab10231)) (q (w 0x15dc0cd81bd1a16 0x2408780030ae6 0x3c3d880070376 0x9fc0334001800a) (w 0x246400a8e39007e 0x14408c86f100d6 0x1ca005c00f0f62 0x2ac409c865f0046))) (q (q (w 0x16a400d83f70332 0x24087801502d2 0x181c00087b1002e 0x141400180070376) (w 0x140058383001e 0xd740088762800f 0x43c0018007037a 0x4007800d0012)) (w 0x3c1138019000a 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h46 h50 h52 h58 h59 h61 h64 h76 h96 h114 h119 h120 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457215 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z4085,Z945,Z945⟩,(R u1 Z1650 1),Z2389⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3696,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,(R Z1850 u116 116),(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨(R u76 Z569 76),Z3886,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1371 u123 123),(R u120 Z2049 120),Z2821⟩,⟨⟨(R u71 Z726 71),Z3987,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1508 96),Z2234,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3509,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1009,Z4117,Z1009,Z1009⟩,Z1704,Z2419⟩,⟨⟨(R u1 Z382 1),Z3739,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1229 57),Z1895,(R (R (R Z2645 u116 116) u119 119) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3920,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1406 96),(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z800 1),Z4009,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1532,Z2263,Z3302⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3579,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1757,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u76 Z450 76),Z3820,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1269,(R u70 Z1946 70),Z2707⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R (R Z2142 u46 46) u58 58),(R u52 Z3072 52)⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,(R u96 Z1569 96),Z2306,Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3632,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,Z2487⟩,⟨⟨(R u76 Z503 76),Z3862,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1317,(R u71 Z1988 71),(R u50 Z2759 50)⟩,⟨⟨Z686,Z3963,Z686,Z686⟩,Z1468,(R Z2195 u59 59),Z3196⟩,⟨⟨Z900,Z4065,Z900,Z900⟩,(R u96 Z1622 96),Z2366,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z4102,Z951,Z951⟩,Z1661,Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3710,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1194 96),Z1866,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u76 Z575 76),Z3906,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1375,Z2064,(R u120 Z2899 120)⟩,⟨⟨(R u71 Z732 71),Z3993,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2251,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1025 u5 5),Z4122,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,Z2424⟩,⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),(R u6 Z1909 6),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z612,Z3924,Z612,Z612⟩,Z1410,(R u121 Z2104 121),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z809 1),Z4013,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1550,(R u76 Z2267 76),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3591,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,Z1773,Z2463⟩,⟨⟨Z457,Z3830,Z457,Z457⟩,Z1275,(R u70 Z1951 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3949,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,Z2161,(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z856,Z4049,Z856,Z856⟩,Z1573,(R Z2326 u125 125),Z3335⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3651,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),(R u52 Z1807 52),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u76 Z510 76),Z3873,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1321,(R u71 Z1999 71),(R u50 Z2770 50)⟩,⟨⟨(R u7 Z695 7),Z3969,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R Z2217 u123 123),Z3202⟩,⟨⟨Z916,Z4069,Z916,Z916⟩,(R u96 Z1627 96),Z2371,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3473,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z4107,Z980,Z980⟩,(R u65 Z1676 65),Z2410⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3716,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 Z1202 120),Z1880,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u76 Z579 76),Z3910,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1390,(R u57 Z2074 57),(R u120 (R (R Z2907 u116 116) u119 119) 120)⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3997,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,Z1517,Z2255,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z4127,Z1034,Z1034⟩,Z1730,Z2430⟩,⟨⟨(R u65 Z409 65),Z3776,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1251 121),(R u6 Z1921 6),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z619,Z3933,Z619,Z619⟩,(R u96 Z1414 96),Z2112,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z824 65),Z4034,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1559 u32 32),Z2276,(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3602,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z4155,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2470⟩,⟨⟨Z466,Z3839,Z466,Z466⟩,Z1286,(R u7 Z1965 7),Z2736⟩,⟨⟨(R u70 Z667 70),Z3955,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2167,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z866,Z4054,Z866,Z866⟩,Z1579,Z2357,Z3351⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3663,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),Z1821,(R u57 Z2505 57)⟩,⟨⟨Z526,Z3877,Z526,Z526⟩,(R Z1344 u59 59),Z2016,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z703 7),Z3976,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,(R Z2222 u123 123),(R Z3207 u125 125)⟩,⟨⟨Z928,Z4075,Z928,Z928⟩,(R u96 Z1635 96),Z2379,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3483,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1001 u116 116),Z4112,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1687,Z2414⟩,⟨⟨(R u1 Z373 1),Z3724,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1220 57),Z1886,(R (R (R Z2641 u116 116) u119 119) u123 123)⟩,⟨⟨Z590,Z3916,Z590,Z590⟩,(R u96 Z1402 96),(R u57 Z2081 57),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u96 Z781 96),Z4003,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1522 96),(R u76 Z2259 76),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3572,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z4132,Z1041,Z1041⟩,Z1746,Z2434⟩,⟨⟨Z431,Z3803,Z431,Z431⟩,(R u121 Z1258 121),(R u70 Z1938 70),Z2700⟩,⟨⟨(R Z628 u69 69),Z3937,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 (R u76 Z1418 76) 96),Z2132,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z834 65),Z4039,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1564 96),(R (R Z2301 u46 46) u61 61),Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3611,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4160,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2483⟩,⟨⟨Z493,Z3858,Z493,Z493⟩,(R Z1294 u58 58),(R u7 Z1973 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3959,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,(R Z2191 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4060,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1617 96),Z2361,Z3375⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3677,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R Z1846 u116 116),(R u121 Z2529 121)⟩,⟨⟨(R u76 Z559 76),Z3881,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1356,(R u120 Z2040 120),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2226,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z935,Z4080,Z935,Z935⟩,(R u96 Z1639 96),Z2383,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4087,Z947,Z947⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z315,Z3706,Z315,Z315⟩,(R (R Z1187 u32 32) u56 56),(R Z1851 u116 116),(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u76 Z570 76),Z3895,(R u76 Z570 76),(R u76 Z570 76)⟩,(R Z1372 u123 123),(R u120 Z2051 120),Z2823⟩,⟨⟨(R u71 Z727 71),Z3988,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1509 96),Z2235,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3512,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1013,Z4118,Z1013,Z1013⟩,(R u50 Z1705 50),Z2420⟩,⟨⟨(R u1 Z383 1),Z3756,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1231 57),(R Z1900 u69 69),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z607,Z3921,Z607,Z607⟩,(R u96 (R u76 Z1407 76) 96),(R u121 Z2098 121),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z802 1),Z4010,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,(R u76 Z2264 76),(R u96 Z3303 96)⟩⟩,⟨⟨⟨Z190,Z3581,Z190,Z190⟩,⟨(R Z1053 u69 69),Z4139,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,(R Z2460 u64 64)⟩,⟨⟨(R u76 Z451 76),Z3823,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1270,(R u70 Z1947 70),Z2710⟩,⟨⟨(R u6 Z638 6),Z3946,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1429,(R (R Z2143 u46 46) u58 58),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z847,Z4046,Z847,Z847⟩,(R u96 Z1570 96),Z2309,Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,Z1799,Z2488⟩,⟨⟨(R u76 Z504 76),Z3863,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1318,(R u71 Z1991 71),(R u50 Z2760 50)⟩,⟨⟨(R u7 Z688 7),Z3964,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,(R Z2196 u59 59),Z3197⟩,⟨⟨Z903,Z4066,Z903,Z903⟩,(R u96 Z1623 96),Z2367,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z4103,Z972,Z972⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3712,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1196 120),Z1869,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨(R u76 Z576 76),Z3907,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1377,(R u57 Z2067 57),(R u120 Z2900 120)⟩,⟨⟨Z739,Z3994,Z739,Z739⟩,Z1513,Z2252,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1027 u5 5),Z4123,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2425⟩,⟨⟨(R u65 Z402 65),Z3762,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1237,(R u6 Z1912 6),(R u52 Z2655 52)⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,(R u76 Z1411 76),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z811 1),Z4014,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1552,(R u76 Z2268 76),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3593,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z4145,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,Z2464⟩,⟨⟨(R u76 Z459 76),Z3833,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1280,Z1952,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3950,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1439,Z2164,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u50 Z858 50),Z4051,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1575,(R Z2327 u125 125),Z3337⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3653,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),(R u52 Z1811 52),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z513,Z3874,Z513,Z513⟩,Z1322,(R u71 Z2002 71),(R u50 Z2771 50)⟩,⟨⟨(R u7 Z697 7),Z3973,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),(R Z2219 u123 123),Z3204⟩,⟨⟨Z921,Z4071,Z921,Z921⟩,(R u96 Z1628 96),Z2372,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3477,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,Z4108,Z994,Z994⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3718,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u120 (R u96 Z1204 96) 120),Z1881,Z2594⟩,⟨⟨Z580,Z3911,Z580,Z580⟩,(R (R Z1398 u12 12) u32 32),(R u57 Z2076 57),(R u120 (R (R Z2908 u116 116) u119 119) 120)⟩,⟨⟨(R u76 Z772 76),Z3998,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u96 Z1518 96),(R u76 Z2256 76),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z4129,Z1035,Z1035⟩,(R Z1742 u114 114),Z2431⟩,⟨⟨(R u65 Z411 65),Z3778,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1252 121),(R u6 Z1924 6),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,(R u76 Z1415 76),Z2117,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z828 65),Z4036,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1561 96),(R (R Z2297 u46 46) u61 61),Z3317⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3603,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,Z2472⟩,⟨⟨Z472,Z3840,Z472,Z472⟩,(R Z1291 u58 58),(R u7 Z1967 7),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3956,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2168,(R Z3104 u116 116)⟩,⟨⟨Z873,Z4055,Z873,Z873⟩,Z1586,Z2358,Z3353⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3666,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),Z1830,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z554 76),Z3878,(R u76 Z554 76),(R u76 Z554 76)⟩,(R Z1345 u59 59),Z2022,Z2787⟩,⟨⟨(R u7 Z704 7),Z3977,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2223,(R Z3208 u125 125)⟩,⟨⟨Z929,Z4076,Z929,Z929⟩,(R u96 Z1636 96),Z2380,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3486,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1002 u116 116),Z4113,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1693,Z2415⟩,⟨⟨(R u1 Z376 1),Z3733,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),Z1889,(R (R (R Z2642 u116 116) u119 119) u123 123)⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,Z1403,(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z4004,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,(R u96 Z1523 96),Z2260,(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3574,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z4134,Z1043,Z1043⟩,Z1748,Z2435⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,(R u121 Z1260 121),(R u70 Z1940 70),Z2703⟩,⟨⟨(R Z630 u69 69),Z3938,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1419 96),(R (R Z2138 u46 46) u58 58),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z835 65),Z4040,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1565 96),(R Z2302 u61 61),Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),Z4161,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,Z2484⟩,⟨⟨(R Z495 u12 12),Z3859,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1301,(R u7 Z1974 7),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2192,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z896 u114 114),Z4061,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1618 96),Z2362,Z3376⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1847,(R u121 Z2531 121)⟩,⟨⟨(R u76 Z560 76),Z3882,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1359,(R u120 Z2043 120),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,Z2228,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z937,Z4081,Z937,Z937⟩,Z1640,Z2385,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z949,Z4088,Z949,Z949⟩,(R u1 Z1658 1),Z2392⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3707,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1191 96),Z1852,(R u50 Z2547 50)⟩,⟨⟨(R u76 Z571 76),Z3902,(R u76 Z571 76),(R u76 Z571 76)⟩,(R Z1373 u123 123),(R u120 Z2054 120),Z2824⟩,⟨⟨(R u71 Z729 71),Z3991,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1510 96),Z2237,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3519,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1019,Z4120,Z1019,Z1019⟩,(R u50 Z1707 50),Z2421⟩,⟨⟨(R u1 Z385 1),Z3758,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1232 57),(R Z1901 u69 69),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,(R u96 Z1408 96),(R u121 Z2100 121),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z804 1),Z4011,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1547,(R u76 Z2265 76),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3582,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1055 u69 69),Z4141,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1763,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z453,Z3824,Z453,Z453⟩,Z1272,(R u70 Z1949 70),Z2712⟩,⟨⟨(R u6 Z641 6),Z3947,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,Z2155,Z3091⟩,⟨⟨(R u50 Z849 50),Z4047,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1571,(R Z2323 u125 125),Z3331⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,Z1800,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u76 Z506 76),Z3866,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1319,(R u71 Z1993 71),Z2761⟩,⟨⟨(R u7 Z691 7),Z3967,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1476 u125 125),Z2211,Z3198⟩,⟨⟨Z907,Z4067,Z907,Z907⟩,(R u96 Z1624 96),Z2368,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z4104,Z978,Z978⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3713,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 (R u96 Z1198 96) 120),(R Z1874 u5 5),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u76 Z577 76),Z3908,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1379,(R u57 Z2070 57),(R u120 Z2901 120)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3995,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1514,(R u76 Z2253 76),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3555,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1028 u5 5),Z4124,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1721,Z2427⟩,⟨⟨(R u65 Z403 65),Z3763,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1246 121),(R u6 Z1915 6),(R u52 Z2656 52)⟩,⟨⟨Z616,Z3928,Z616,Z616⟩,(R u96 Z1412 96),(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨⟨Z814,Z4032,Z814,Z814⟩,Z1553,(R u76 Z2269 76),(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3594,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1077 6),Z4146,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1775,Z2465⟩,⟨⟨(R u76 Z460 76),Z3835,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1281,Z1958,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3951,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1440,Z2165,(R Z3101 u123 123)⟩,⟨⟨(R u50 Z860 50),Z4052,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1576,(R Z2328 u125 125),Z3339⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3654,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u52 Z1813 52),(R u57 Z2499 57)⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,Z1328,(R Z2005 u119 119),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z700 7),Z3974,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),(R Z2220 u123 123),(R Z3205 u125 125)⟩,⟨⟨Z925,Z4072,Z925,Z925⟩,(R u96 Z1629 96),Z2374,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3479,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4110,Z998,Z998⟩,(R u65 Z1681 65),Z2412⟩,⟨⟨Z368,Z3719,Z368,Z368⟩,(R u120 (R u96 Z1207 96) 120),Z1883,(R u52 Z2600 52)⟩,⟨⟨Z583,Z3912,Z583,Z583⟩,(R (R Z1400 u12 12) u32 32),(R u57 Z2078 57),(R u120 (R Z2909 u119 119) 120)⟩,⟨⟨(R u96 Z775 96),Z3999,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1519 96),Z2257,Z3296⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,Z4130,Z1037,Z1037⟩,(R Z1744 u114 114),Z2432⟩,⟨⟨Z417,Z3780,Z417,Z417⟩,(R u121 Z1255 121),(R Z1926 u46 46),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z625,Z3935,Z625,Z625⟩,Z1416,Z2121,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1562 96),(R (R Z2299 u46 46) u61 61),Z3318⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3606,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,Z2473⟩,⟨⟨Z474,Z3841,Z474,Z474⟩,(R Z1292 u58 58),(R u7 Z1968 7),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),Z2169,Z3158⟩,⟨⟨Z876,Z4057,Z876,Z876⟩,(R u96 Z1615 96),Z2359,Z3372⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3670,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),Z1832,(R u121 Z2525 121)⟩,⟨⟨(R u76 Z556 76),Z3879,(R u76 Z556 76),(R u76 Z556 76)⟩,(R Z1346 u59 59),(R Z2034 u56 56),Z2788⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2224,Z3211⟩,⟨⟨Z931,Z4078,Z931,Z931⟩,(R u96 Z1637 96),Z2381,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3489,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1003 u116 116),Z4114,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1698,Z2416⟩,⟨⟨(R u1 Z377 1),Z3735,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1225 57),Z1890,(R (R Z2643 u116 116) u119 119)⟩,⟨⟨Z599,Z3918,Z599,Z599⟩,(R u76 Z1404 76),Z2086,(R u57 Z2927 57)⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,Z1525,Z2261,(R u96 Z3300 96)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z1045,Z4135,Z1045,Z1045⟩,Z1751,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R Z442 u12 12),Z3806,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u121 Z1261 121),(R u70 Z1941 70),Z2704⟩,⟨⟨(R Z631 u69 69),Z3940,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u96 (R u76 Z1420 76) 96),(R (R Z2140 u46 46) u58 58),(R Z2998 u114 114)⟩,⟨⟨(R u65 Z837 65),Z4042,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1566 96),Z2303,Z3323⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,Z2485⟩,⟨⟨(R Z496 u12 12),Z3860,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1312,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u70 Z677 70),Z3961,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,(R Z2193 u59 59),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z897 u114 114),Z4062,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1620 96),Z2363,Z3378⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R Z1848 u116 116),(R u121 Z2532 121)⟩,⟨⟨(R u76 Z562 76),Z3883,(R u76 Z562 76),(R u76 Z562 76)⟩,Z1365,(R u120 Z2045 120),Z2817⟩,⟨⟨(R u71 Z721 71),Z3985,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,Z2229,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z939,Z4082,Z939,Z939⟩,(R u1 Z1644 1),Z2387,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3449,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z4089,Z950,Z950⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3708,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 Z1193 120),Z1860,(R u50 Z2551 50)⟩,⟨⟨(R u76 Z574 76),Z3905,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1374 u123 123),Z2059,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3992,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1511 96),Z2240,(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3522,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,(R u50 Z1710 50),Z2422⟩,⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),Z1905,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z610,Z3923,Z610,Z610⟩,(R u76 Z1409 76),(R u121 Z2102 121),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z808 1),Z4012,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,Z2266,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3589,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1056 u69 69),Z4142,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,Z2462⟩,⟨⟨Z454,Z3825,Z454,Z454⟩,Z1274,(R u70 Z1950 70),Z2713⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,Z2160,Z3094⟩,⟨⟨(R u50 Z854 50),Z4048,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1572,(R Z2325 u125 125),Z3333⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3645,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1120 7),(R u52 Z1802 52),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u76 Z507 76),Z3868,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1320,(R u71 Z1997 71),Z2762⟩,⟨⟨(R u7 Z694 7),Z3968,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),Z2214,Z3201⟩,⟨⟨Z913,Z4068,Z913,Z913⟩,(R u96 Z1626 96),Z2369,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z4105,Z979,Z979⟩,(R u65 Z1675 65),Z2409⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3715,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1200 96),(R Z1875 u5 5),(R u50 Z2560 50)⟩,⟨⟨(R u76 Z578 76),Z3909,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1384,(R u57 Z2072 57),(R u120 (R (R Z2906 u116 116) u119 119) 120)⟩,⟨⟨Z769,Z3996,Z769,Z769⟩,Z1516,Z2254,Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4126,Z1032,Z1032⟩,Z1724,Z2429⟩,⟨⟨(R u65 Z405 65),Z3775,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1249 121),(R u6 Z1918 6),(R u52 Z2657 52)⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,(R u96 (R u76 Z1413 76) 96),(R u121 Z2109 121),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4033,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1555 u32 32),Z2270,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3596,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1086 70),Z4153,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,Z2466⟩,⟨⟨(R u76 Z463 76),Z3837,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1283,(R u7 Z1962 7),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3952,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1442,Z2166,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u50 Z863 50),Z4053,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1578,Z2356,Z3341⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3661,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u52 Z1816 52),(R u57 Z2503 57)⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,Z1334,Z2011,(R u120 Z2782 120)⟩,⟨⟨(R u7 Z701 7),Z3975,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R Z2221 u123 123),(R Z3206 u125 125)⟩,⟨⟨Z926,Z4074,Z926,Z926⟩,(R u96 Z1634 96),Z2377,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3481,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z999 u116 116),Z4111,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1682 65),Z2413⟩,⟨⟨(R u1 Z370 1),Z3722,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1216,Z1884,(R u52 Z2601 52)⟩,⟨⟨Z586,Z3915,Z586,Z586⟩,(R (R Z1401 u12 12) u32 32),(R u57 Z2080 57),(R u120 (R (R Z2910 u116 116) u119 119) 120)⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z4000,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,(R u96 Z1520 96),(R u76 Z2258 76),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1039,Z4131,Z1039,Z1039⟩,(R Z1745 u114 114),Z2433⟩,⟨⟨Z421,Z3801,Z421,Z421⟩,(R u121 Z1257 121),(R u70 Z1935 70),(R u52 Z2667 52)⟩,⟨⟨(R Z627 u69 69),Z3936,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u76 Z1417 76),Z2126,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z832 65),Z4038,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1563 96),(R (R Z2300 u46 46) u61 61),Z3319⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3610,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1095 70),Z4159,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2482⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,(R Z1293 u58 58),(R u7 Z1971 7),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3958,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1454 u61 61),Z2170,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z882,Z4058,Z882,Z882⟩,(R u96 Z1616 96),Z2360,Z3373⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3675,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),Z1836,(R u121 Z2528 121)⟩,⟨⟨(R u76 Z557 76),Z3880,(R u76 Z557 76),(R u76 Z557 76)⟩,(R Z1348 u59 59),Z2038,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2225,Z3231⟩,⟨⟨Z933,Z4079,Z933,Z933⟩,(R u96 Z1638 96),Z2382,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3500,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z4115,Z1004,Z1004⟩,(R u50 Z1701 50),Z2418⟩,⟨⟨(R u1 Z379 1),Z3737,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),Z1892,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3919,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z798 1),Z4006,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R u76 Z2262 76),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3577,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1048,Z4137,Z1048,Z1048⟩,Z1754,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R Z443 u12 12),Z3809,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1263,(R u70 Z1944 70),Z2706⟩,⟨⟨Z633,Z3942,Z633,Z633⟩,(R u76 Z1421 76),(R Z2141 u58 58),Z3052⟩,⟨⟨Z840,Z4043,Z840,Z840⟩,(R u96 Z1567 96),Z2304,Z3324⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3627,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1102 70),Z4166,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2486⟩,⟨⟨(R u76 Z501 76),Z3861,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1316,(R u7 Z1978 7),(R u50 Z2758 50)⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,(R Z2194 u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,(R u96 Z1621 96),Z2365,Z3380⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3691,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1158 u119 119),(R Z1849 u116 116),(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R u76 Z564 76),Z3885,(R u76 Z564 76),(R u76 Z564 76)⟩,(R Z1370 u123 123),Z2048,Z2820⟩,⟨⟨(R u71 Z723 71),Z3986,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1502 u32 32),Z2231,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z942,Z4084,Z942,Z942⟩,(R u1 Z1647 1),Z2388,Z3441⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
