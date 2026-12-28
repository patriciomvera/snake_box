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
private def s2457215 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (node (lf 89462576903014139050622984) (lf 119860995244116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5704884293) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 3408225) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 7315529805) (lf 565285)) (node (node (lf 10805747849) (lf 14630469637) (lf 10805747849) (lf 10805747849)) (lf 12416639157) (lf 51132995624981) (lf 1941681)) (node (node (lf 12819095707) (lf 15704342545) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 16711885001) (lf 141304358969569))) (node (node (node (lf 172037) (lf 3178809) (lf 172037) (lf 172037)) (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (lf 12550824099) (lf 5436465223) (lf 991273)) (node (node (lf 10404224882845128286226) (lf 11274616839) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515689) (lf 9002984002601856041108) (lf 1728691)) (node (node (lf 2886000675) (lf 126455112319016) (lf 2886000675) (lf 2886000675)) (lf 17114325151) (lf 999920078253801626) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 5436416071) (lf 123710025212121)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995733) (lf 12396576851988690042896) (lf 7315742797)) (node (node (lf 6241361947) (lf 15033171975) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 999917878962077846) (lf 140754200461496)) (node (node (lf 3020234789) (lf 139650057355316) (lf 3020234789) (lf 3020234789)) (lf 17248526513) (lf 68725718556749) (lf 3195149))) (node (node (node (lf 385041) (lf 3424597) (lf 385041) (lf 385041)) (lf 12819226795) (lf 58829979607107) (lf 811043)) (node (node (lf 14429708439) (lf 139269) (lf 14429708439) (lf 14429708439)) (lf 11437260579666835947542) (lf 5839151123) (lf 1925327)) (node (node (lf 8117414157133615939732) (lf 12214255633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107381) (lf 14564384981) (lf 1153060609204256956)) (node (node (lf 56628540203047) (lf 123157785346106) (lf 56628540203047) (lf 56628540203047)) (lf 6644392003) (lf 139103322218653) (lf 3211543)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 792726454291169416) (lf 136353669906516) (lf 792726454291169416) (lf 792726454291169416)) (lf 117111747289283) (lf 123710025195727)) (node (node (lf 1187977) (lf 3375461) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 14027432139) (lf 1612345298024710182)) (node (node (lf 828750302433935496) (lf 15435874309) (lf 828750302433935496) (lf 828750302433935496)) (lf 12416639145) (lf 51132995510293) (lf 17248919761)) (node (node (lf 14966841503) (lf 16912449553) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 51133398278171) (lf 17249067233))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 126458870415456) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 10403111059) (lf 3424627) (lf 10403111059) (lf 10403111059)) (lf 33538930286643) (lf 14027448523) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 12214255623) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 12617996333166656897094) (lf 16712114357)) (node (node (lf 11208532131) (lf 139649252048936) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 53332555817045) (lf 3260675))) (node (node (node (lf 368657) (lf 3260747) (lf 368657) (lf 368657)) (lf 12685025453) (lf 110514274869385) (lf 141302345474265)) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 6936804533563976614036) (lf 123709085556937) (lf 8389501005)) (node (node (lf 6241361941) (lf 15704342535) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 48934106603593) (lf 1153058410180837560)) (node (node (lf 99517145063587) (lf 117659958689846) (lf 99517145063587) (lf 99517145063587)) (lf 1153025970829459616) (lf 123709890977997) (lf 3326221))) (node (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (lf 1564847) (lf 120410282221763) (lf 15772475619)) (node (node (lf 118209782145171) (lf 12080021509) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530086) (lf 14430150867) (lf 1892527)) (node (node (lf 4228128799) (lf 13422362641) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 136903762043081) (lf 2089087)) (node (node (lf 100616656707747) (lf 138550948364346) (lf 100616656707747) (lf 100616656707747)) (lf 15235326147) (lf 9298167940976811278492) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (lf 954875284611965060) (lf 140202833862871)) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 14027432133) (lf 127008761233574)) (node (node (lf 972878685320429704) (lf 16643981317) (lf 972878685320429704) (lf 972878685320429704)) (lf 136901614297257) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 1319071) (lf 98967321215016) (lf 1319071) (lf 1319071)) (lf 12819325111) (lf 12765570287405265141786) (lf 17249050849))) (node (node (node (lf 188423) (lf 3277117) (lf 188423) (lf 188423)) (node (lf 1053944579064430763) (lf 139653010145376) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 13893198023) (lf 1630362445917470762)) (node (node (lf 120409073868947) (lf 13422362631) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 12617996333166656798742) (lf 1135043461982617780)) (node (node (lf 12013854883) (lf 116560312827956) (lf 12013854883) (lf 12013854883)) (lf 9371806279240076607646) (lf 51133398294557) (lf 3416479))) (node (node (node (lf 1286289) (lf 3211601) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 7969930299079227113608) (lf 9445746397716005191840)) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (lf 9002857884217955877012) (lf 8265082710607389065360) (lf 15906726061)) (node (node (lf 12684861595) (lf 16912449543) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 66526426882121) (lf 208915598639164)) (node (node (lf 810742502000967812) (lf 128655075131446) (lf 810742502000967812) (lf 810742502000967812)) (lf 1597507) (lf 139103053766869) (lf 3260687))) (node (node (node (lf 1433745) (lf 3539287) (lf 1433745) (lf 1433745)) (lf 11879702697) (lf 1053955576194228418) (lf 15772442787)) (node (node (lf 10134659209) (lf 12482723845) (lf 10134659209) (lf 10134659209)) (lf 855784546461073558) (lf 14698602707) (lf 15772475599)) (node (node (lf 4228112407) (lf 14362001425) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 136904298930389) (lf 210015244501054)) (node (node (lf 127005875314855) (lf 119860189937736) (lf 127005875314855) (lf 127005875314855)) (lf 8338874188302428700867) (lf 53332690034775) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 138552827412566) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 5570207763) (lf 3391851) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 15906611405) (lf 8121016393)) (node (node (lf 32437539397651) (lf 17046683653) (lf 32437539397651) (lf 32437539397651)) (lf 16711622837) (lf 121510330671253) (lf 2007251)) (node (node (lf 15100813469) (lf 116559507521576) (lf 15100813469) (lf 15100813469)) (lf 12819292335) (lf 121510733439131) (lf 2105593))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 7315234853) (lf 139653412798566) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 12986944728738600517664)) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11363464596172608782372) (lf 1695943) (lf 15772246187)) (node (node (lf 1286173) (lf 14362001415) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 122609976533143) (lf 141303956283609)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (lf 17248542881) (lf 68725987057749) (lf 3547567))) (node (node (node (lf 1679517) (lf 3162451) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 972891882211803272) (lf 1859683)) (node (node (lf 10671546515) (lf 3473791) (lf 10671546515) (lf 10671546515)) (lf 31339772698647) (lf 5704933443) (lf 16980484269)) (node (node (lf 14832378013) (lf 11274616849) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 66526963769417) (lf 139104664527069)) (node (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (lf 6644342851) (lf 123709890928845) (lf 3195157))) (node (node (node (lf 1695879) (lf 3490139) (lf 1695879) (lf 1695879)) (lf 11879686313) (lf 5436448843) (lf 7315677221)) (node (node (lf 12416458903) (lf 14227767301) (lf 12416458903) (lf 12416458903)) (lf 66524279136297) (lf 14698569875) (lf 17114652847)) (node (node (lf 10805829783) (lf 15033171985) (lf 10805829783) (lf 10805829783)) (lf 16980091053) (lf 16711885013) (lf 17249067261)) (node (node (lf 8486285992611741450374) (lf 136352864600136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5704818755) (lf 53332690001951) (lf 3359011))))) (node (node (node (node (node (lf 286727) (lf 3309863) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 123159530176596) (lf 97318121824421) (lf 97318121824421)) (lf 97926090784102505085681668) (lf 69825364418639)) (node (node (lf 139273) (lf 3440993) (lf 139273) (lf 139273)) (lf 3959857203) (lf 7315497029) (lf 7315431461)) (node (node (lf 14564139157) (lf 14630821978) (lf 14564139157) (lf 14564139157)) (lf 101717107974313) (lf 46734814781461) (lf 2105553)) (node (node (lf 14966579355) (lf 15704662122) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 9150593986187843240136) (lf 17249067257))) (node (node (node (lf 303109) (lf 3211577) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 136354072559706) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 6376005711) (lf 598057)) (node (node (lf 10404368998033204142098) (lf 11275395112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 9003002017000365523092) (lf 134155586912434)) (node (node (lf 6644097059) (lf 128654135607336) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 990912328639266970) (lf 3195139))) (node (node (node (lf 13490266249) (lf 3424585) (lf 13490266249) (lf 13490266249)) (node (lf 12684992683) (lf 139654620758136) (lf 12684992683) (lf 12684992683)) (lf 5436416069) (lf 141302345490653)) (node (node (lf 12147990677) (lf 3375485) (lf 12147990677) (lf 12147990677)) (lf 103915996881045) (lf 114912858317001) (lf 7315742765)) (node (node (lf 2214830101) (lf 15033491552) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 999917328870719638) (lf 1153058410180837560)) (node (node (lf 3557105701) (lf 102266795671606) (lf 3557105701) (lf 3557105701)) (lf 17248526497) (lf 68725718556701) (lf 3244301))) (node (node (node (lf 647185) (lf 3473749) (lf 647185) (lf 647185)) (lf 1433771) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 14429905047) (lf 1187973) (lf 14429905047) (lf 14429905047)) (lf 11437233557518980268054) (lf 6107586627) (lf 1925295)) (node (node (lf 1302559) (lf 12215001142) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 123709622509769) (lf 1153060609204125884)) (node (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13356277955) (lf 139103053717709) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 138552693194836) (lf 828755251310133384) (lf 828755251310133384)) (lf 117111747322053) (lf 140202833862875)) (node (node (lf 1319057) (lf 3391845) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 13758980293) (lf 15504007367)) (node (node (lf 972865490509791368) (lf 15436128358) (lf 972865490509791368) (lf 972865490509791368)) (lf 1515703) (lf 12544200349672429731908) (lf 17248919729)) (node (node (lf 8191210140627843104918) (lf 16912621692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672815) (lf 12765570287955625001034) (lf 17249050873))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 129205167022243) (lf 128657893703776) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 9371954918371161194654)) (node (node (lf 14161207443) (lf 3473779) (lf 14161207443) (lf 14161207443)) (lf 31339638579221) (lf 14027448519) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 12214919222) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 103366625961301253300994070) (lf 16980549845)) (node (node (lf 11476967587) (lf 100067638165556) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 68725987057755) (lf 3293443))) (node (node (node (lf 630801) (lf 3342667) (lf 630801) (lf 630801)) (lf 15906250925) (lf 119311039013063) (lf 123709890896033)) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9002857885867424759972) (lf 14027432137) (lf 8389500973)) (node (node (lf 6241624093) (lf 15704580202) (lf 6241624093) (lf 6241624093)) (lf 846779546229620890) (lf 66526426882133) (lf 2072701)) (node (node (lf 99517413499043) (lf 119858981978166) (lf 99517413499043) (lf 99517413499043)) (lf 1153025970829394080) (lf 139103322218715) (lf 3162383))) (node (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (lf 1450033) (lf 129207314784459) (lf 15504007363)) (node (node (lf 118209782210711) (lf 12080685108) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530070) (lf 14698586323) (lf 2089167)) (node (node (lf 6375612447) (lf 13422960712) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 14564384969) (lf 25636626526)) (node (node (lf 127004935774371) (lf 139650460008506) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 9298154428528259072156) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 126458199326806) (lf 32438747504683) (lf 32438747504683)) (lf 1630279) (lf 123710025162911)) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 14832771277) (lf 991335)) (node (node (lf 972878685320413320) (lf 16644087928) (lf 972878685320413320) (lf 972878685320413320)) (lf 16711622839) (lf 12544200349672429617172) (lf 679987)) (node (node (lf 15100813471) (lf 100066832859176) (lf 15100813471) (lf 15100813471)) (lf 12819325103) (lf 122610379350227) (lf 2105597))) (node (node (node (lf 319495) (lf 3309885) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 1843297)) (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286629) (lf 14966972619) (lf 13355929156955920744490)) (node (node (lf 837756402579759250) (lf 13422878792) (lf 837756402579759250) (lf 837756402579759250)) (lf 32439015923739) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (lf 12819341497) (lf 68725718605901) (lf 3449251))) (node (node (node (lf 1417361) (lf 3244369) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 936859236700815496) (lf 9445746397716005126304)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 9002857885867424645268) (lf 1728595) (lf 139104127639757)) (node (node (lf 14832345243) (lf 16912539772) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 53332287332425) (lf 1711436585126035516)) (node (node (lf 810742502202318980) (lf 136351656640566) (lf 810742502202318980) (lf 810742502202318980)) (lf 4765294659) (lf 121510733455517) (lf 3293455))) (node (node (node (lf 1695889) (lf 3359067) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 1053962173398221003) (lf 811077)) (node (node (lf 12416376981) (lf 12483338298) (lf 12416376981) (lf 12416376981)) (lf 1515577) (lf 14430134467) (lf 15772475567)) (node (node (lf 6375596055) (lf 14362484822) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 15101272277) (lf 17114587327)) (node (node (lf 127005875298467) (lf 123158724870216) (lf 127005875298467) (lf 127005875298467)) (lf 1613893) (lf 69825498701915) (lf 3244321)))) (node (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 139652339056726) (lf 58827831861283) (lf 58827831861283)) (lf 47834057990211) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3441003) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 8707854109071898132676) (lf 8121016361)) (node (node (lf 50031738724379) (lf 17046741118) (lf 50031738724379) (lf 50031738724379)) (lf 12416622761) (lf 9003002018649834406084) (lf 2007219)) (node (node (lf 1843361) (lf 117659019165736) (lf 1843361) (lf 1843361)) (lf 12819292319) (lf 121510733373595) (lf 17249018081))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (node (lf 7315365933) (lf 136355146301546) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 12986944728738600452128)) (node (node (lf 10537312403) (lf 3473785) (lf 10537312403) (lf 10537312403)) (lf 11363464596172608782356) (lf 1827023) (lf 1062978719843958954)) (node (node (lf 2214830107) (lf 14362402902) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 999917878962176198) (lf 136905641107641)) (node (node (lf 29139809902627) (lf 128654940913716) (lf 29139809902627) (lf 29139809902627)) (lf 12685090993) (lf 53332555767837) (lf 3383707))) (node (node (node (lf 1679533) (lf 3342675) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 1663051) (lf 843875)) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (lf 34638307680295) (lf 5704933395) (lf 1135037413930401964)) (node (node (lf 12684861589) (lf 11275477032) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 123709622509781) (lf 139104664527037)) (node (node (lf 56628540153895) (lf 116560715481146) (lf 56628540153895) (lf 56628540153895)) (lf 5033746499) (lf 139103322218709) (lf 3227925))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 1450157) (lf 5167996997) (lf 6644342821)) (node (node (lf 14563942551) (lf 14228168788) (lf 14563942551) (lf 14563942551)) (lf 66524279119913) (lf 8043744303020015894674) (lf 1144042963649282222)) (node (node (lf 12819112095) (lf 15033573472) (lf 12819112095) (lf 12819112095)) (lf 16980091037) (lf 136904298930377) (lf 141304359002337)) (node (node (lf 8486322024707295297670) (lf 138551887888456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412161093) (lf 69825498701903) (lf 3424547))))) (node (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 101716168335525) (lf 126458065109076) (lf 101716168335525) (lf 101716168335525)) (lf 112713432342723) (lf 69825364418591)) (node (node (lf 270353) (lf 3490145) (lf 270353) (lf 270353)) (lf 3557187619) (lf 7315628109) (lf 1603340847549022244)) (node (node (lf 12416458889) (lf 15033171973) (lf 12416458889) (lf 12416458889)) (lf 12416639157) (lf 51133264076821) (lf 2105521)) (node (node (lf 12819095703) (lf 16643981329) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 1794139) (lf 17249067233))) (node (node (node (lf 565253) (lf 3277113) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 138553095848026) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 5302214727) (lf 8120770601)) (node (node (lf 102815008792731) (lf 12080021511) (lf 102815008792731) (lf 102815008792731)) (lf 2039993) (lf 9003002018649834291348) (lf 16980582645)) (node (node (lf 6644129827) (lf 136350717116456) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 999919527894007962) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 3162443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 139654889193596) (lf 15906218155) (lf 15906218155)) (lf 5973286981) (lf 123710025212065)) (node (node (lf 14295474325) (lf 3391869) (lf 14295474325) (lf 14295474325)) (lf 134702859460773) (lf 14027448521) (lf 68726792478797)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 855787295844221098) (lf 1777753) (lf 136905573990584)) (node (node (lf 3557138469) (lf 109963377180726) (lf 3557138469) (lf 3557138469)) (lf 855787295642878112) (lf 105180088500219139439820828) (lf 3260685))) (node (node (node (lf 253959) (lf 3490133) (lf 253959) (lf 253959)) (lf 12819226791) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 100615985488019) (lf 11274616837) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579116744491030) (lf 6107586579) (lf 2089191)) (node (node (lf 2214846491) (lf 12482723857) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 136904298930391) (lf 1153060608667254972)) (node (node (lf 88859811084653856798556166) (lf 128655343566906) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 139103053717661) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 828759099802173576) (lf 139652204838996) (lf 828759099802173576) (lf 828759099802173576)) (lf 918844288368394372) (lf 123710025195679)) (node (node (lf 1450129) (lf 3424613) (lf 1450129) (lf 1450129)) (lf 3691405331) (lf 14832738507) (lf 15504007335)) (node (node (lf 972878685320429716) (lf 15704342533) (lf 972878685320429716) (lf 972878685320429716)) (lf 16711622839) (lf 12544200349672429731860) (lf 140753327751344)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 12765570287955625000986) (lf 141304224751841))) (node (node (node (lf 1613957) (lf 3473723) (lf 1613957) (lf 1613957)) (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 9371954918371161129118)) (node (node (lf 12013756563) (lf 3506547) (lf 12013756563) (lf 12013756563)) (lf 33538661834789) (lf 14966989007) (lf 59930564976683)) (node (node (lf 120407194820755) (lf 12482723847) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487963) (lf 12617996333166656897046) (lf 16980549813)) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (lf 140200551833775) (lf 53332555816989) (lf 3326211))) (node (node (node (lf 630813) (lf 3490125) (lf 630813) (lf 630813)) (lf 12684992677) (lf 114912455614601) (lf 9445746397716005191888)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 9002857885867424759956) (lf 15101206733) (lf 16980484331)) (node (node (lf 10805813403) (lf 16643981319) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 53332287348809) (lf 208915598770268)) (node (node (lf 99517413531813) (lf 123157516910646) (lf 99517413531813) (lf 99517413531813)) (lf 1153025970560958624) (lf 123709890977949) (lf 3211535))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941189365801) (lf 129207314800843) (lf 15504007331)) (node (node (lf 7896026205551422750854) (lf 12214255621) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828762948696850582) (lf 14295916739) (lf 2089135)) (node (node (lf 2080595991) (lf 14227767313) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 16711885015) (lf 25636626494)) (node (node (lf 100617059377319) (lf 116561655005256) (lf 100617059377319) (lf 100617059377319)) (lf 14161600707) (lf 9298167940976408625308) (lf 3326235)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 128657222615126) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 140202833862863)) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 14832738501) (lf 843849)) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (lf 12416622761) (lf 134705007239381) (lf 203416228479026)) (node (node (lf 15100813471) (lf 102265856147496) (lf 15100813471) (lf 15100813471)) (lf 12819325087) (lf 122610379350219) (lf 17249050849))) (node (node (node (lf 581639) (lf 3309887) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 136354877866086) (lf 3020251173) (lf 3020251173)) (lf 7896134315035445444742) (lf 53332690051161)) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (lf 33538930286613) (lf 1695947) (lf 1630361895557480490)) (node (node (lf 981871590655615122) (lf 14227767303) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 122609976631495) (lf 8120901689)) (node (node (lf 15235113123) (lf 119858847760436) (lf 15235113123) (lf 15235113123)) (lf 12819341473) (lf 68725718605853) (lf 3482023))) (node (node (node (lf 1679505) (lf 3260753) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 972888033719779464) (lf 9445746397715736690848)) (node (node (lf 10256632915856606773254) (lf 3408255) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1499191) (lf 5839167571) (lf 139104127639725)) (node (node (lf 10805813397) (lf 17046683655) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 66526963769429) (lf 141304224719069)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 139103053766861) (lf 3326223))) (node (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (lf 1450159) (lf 1053962173398212802) (lf 811045)) (node (node (lf 14563860629) (lf 13422362629) (lf 14563860629) (lf 14563860629)) (lf 31339772813353) (lf 14430134419) (lf 17114685615)) (node (node (lf 6375858207) (lf 14630469649) (lf 6375858207) (lf 6375858207)) (lf 12685058205) (lf 136903762026697) (lf 140754602934462)) (node (node (lf 127005875364007) (lf 126457259802696) (lf 127005875364007) (lf 127005875364007)) (lf 4899512387) (lf 53332690001999) (lf 3277089)))) (node (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736874783114616866) (lf 123159932829786) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687883331) (lf 122610245099679)) (node (node (lf 3422740499) (lf 3457387) (lf 3422740499) (lf 3422740499)) (lf 12282388643) (lf 1695823) (lf 6912811049)) (node (node (lf 50031738740763) (lf 139271) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280873) (lf 8117540287063797563540) (lf 1859795)) (node (node (lf 1335331) (lf 119858042454056) (lf 1335331) (lf 1335331)) (lf 17114325175) (lf 999920078253867210) (lf 2105569))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 138554169589866) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 44535120453701) (lf 12986944728738332016672)) (node (node (lf 12147925139) (lf 3506553) (lf 12147925139) (lf 12147925139)) (lf 11363446580124630417428) (lf 53331750412361) (lf 1941613)) (node (node (lf 1946378261) (lf 14630469639) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 999917878962176150) (lf 141303956054201)) (node (node (lf 3557072931) (lf 136351522422836) (lf 3557072931) (lf 3557072931)) (lf 17248526521) (lf 68725987057741) (lf 3178761))) (node (node (node (lf 918828892453732484) (lf 3375445) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 58829979623499) (lf 876643)) (node (node (lf 14429642899) (lf 3539327) (lf 14429642899) (lf 14429642899)) (lf 34638307680279) (lf 6107619411) (lf 1925351)) (node (node (lf 14832345237) (lf 12080021521) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 119311441764553) (lf 139104127525053)) (node (node (lf 30239724199971) (lf 117660227125306) (lf 30239724199971) (lf 30239724199971)) (lf 5570617411) (lf 123709890928797) (lf 3277077))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 1450153) (lf 7315497035) (lf 892997)) (node (node (lf 14563860617) (lf 14362001413) (lf 14563860617) (lf 14563860617)) (lf 1405189058262908980) (lf 1744981) (lf 2105581)) (node (node (lf 14966595743) (lf 15435874321) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 15101272265) (lf 17249067261)) (node (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (lf 5167980613) (lf 69825498701855) (lf 3522851))))) (node (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 128657088397396) (lf 828759099802173604) (lf 828759099802173604)) (lf 117111478853827) (lf 123710025195735)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (lf 3557187603) (lf 100344827939109294114947140) (lf 1892455)) (node (node (lf 14563942537) (lf 15033475168) (lf 14563942537) (lf 14563942537)) (lf 136901614297269) (lf 48933972254741) (lf 1712305)) (node (node (lf 14966579351) (lf 16644186232) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 52233044189211) (lf 2105599))) (node (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 139652607492186) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 9371954918371161194702)) (node (node (lf 14161191059) (lf 3391859) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 6375989323) (lf 1925227)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 16711622825) (lf 1761367) (lf 16712114389)) (node (node (lf 87650737709102135901454371) (lf 138549740404776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866551) (lf 1810525) (lf 3227907))) (node (node (node (lf 237585) (lf 3244363) (lf 237585) (lf 237585)) (lf 11879686309) (lf 99135164195684672269221896) (lf 123709890961617)) (node (node (lf 14295670933) (lf 3416479) (lf 14295670933) (lf 14295670933)) (lf 134702322458773) (lf 15101206735) (lf 68726792478765)) (node (node (lf 4093878293) (lf 15436144742) (lf 4093878293) (lf 4093878293)) (lf 855787295844221082) (lf 53332287348821) (lf 140754200232120)) (node (node (lf 95119098552483) (lf 116560447045686) (lf 95119098552483) (lf 95119098552483)) (lf 1153025970829459632) (lf 123709890978005) (lf 3293453))) (node (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (lf 1433767) (lf 120410416455883) (lf 7181459491)) (node (node (lf 118208171532435) (lf 11275378728) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 102157552558725185994768402) (lf 1892559)) (node (node (lf 2214846487) (lf 12483436602) (lf 2214846487) (lf 2214846487)) (lf 16980091067) (lf 15101272279) (lf 1139544861982818492)) (node (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (lf 14161584323) (lf 8265136760400524181660) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 828759099802157192) (lf 119861129461846) (lf 828759099802157192) (lf 828759099802157192)) (lf 954875284410613892) (lf 123710025162959)) (node (node (lf 1712273) (lf 3457381) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 15906480331) (lf 15503777959)) (node (node (lf 972878684649324680) (lf 15704563818) (lf 972878684649324680) (lf 972878684649324680)) (lf 12416639145) (lf 12544182333624451366932) (lf 811091)) (node (node (lf 1297054836638056464) (lf 17046839422) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 11732696719070564040734) (lf 12765561280206010400794) (lf 17249050873))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 138553498501216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834773) (lf 1712335) (lf 1630362445917470794)) (node (node (lf 120409073901723) (lf 12483354682) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 12617969311018801217558) (lf 16443416757)) (node (node (lf 11476983971) (lf 109963242962996) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 68725718605909) (lf 3350935))) (node (node (node (lf 9887797121271134814212) (lf 3178833) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 972891882211819716) (lf 8302034753247350751392)) (node (node (lf 47830836371475) (lf 3539325) (lf 47830836371475) (lf 47830836371475)) (lf 9002839869819446395028) (lf 15101206729) (lf 15906726093)) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 66526963769431) (lf 208915598770236)) (node (node (lf 774711505958748292) (lf 126456051843126) (lf 774711505958748292) (lf 774711505958748292)) (lf 1153024871049330848) (lf 121510733455565) (lf 3244303))) (node (node (node (lf 1302673) (lf 3490135) (lf 1302673) (lf 1302673)) (lf 11879702701) (lf 129207314768067) (lf 15772442819)) (node (node (lf 10805764245) (lf 12214902838) (lf 10805764245) (lf 10805764245)) (lf 855785096552431766) (lf 14295916691) (lf 17114685671)) (node (node (lf 4228112411) (lf 14228267092) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 123709622493385) (lf 210015244501054)) (node (node (lf 127005338443943) (lf 117661166649416) (lf 127005338443943) (lf 127005338443943)) (lf 15235342531) (lf 1826911) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 58827026554915) (lf 136353804124246) (lf 58827026554915) (lf 58827026554915)) (lf 47834058006599) (lf 140202833862815)) (node (node (lf 3422724115) (lf 3359083) (lf 3422724115) (lf 3422724115)) (lf 12148170915) (lf 15906480325) (lf 843817)) (node (node (lf 32437673631771) (lf 16912523388) (lf 32437673631771) (lf 32437673631771)) (lf 1515701) (lf 134705007206597) (lf 2007267)) (node (node (lf 1319069) (lf 109962437656616) (lf 1319069) (lf 1319069)) (lf 17114325179) (lf 122610379350171) (lf 17249018081))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 7315234859) (lf 138553901154406) (lf 7315234859) (lf 7315234859)) (lf 8486430125394151096454) (lf 12986944728738600517712)) (node (node (lf 10182836931262867980292) (lf 3424633) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 31339638464533) (lf 14966972615) (lf 15906726091)) (node (node (lf 981886983952629915) (lf 14228185172) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455804051482) (lf 118211661586583) (lf 206716306915384)) (node (node (lf 8338730055520019054755) (lf 123157382692916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819308705) (lf 53332555767885) (lf 3514795))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 972891882211819656) (lf 9445746396616225063072)) (node (node (lf 10256777031044682629126) (lf 3441023) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638441930775) (lf 6107603027) (lf 16980484301)) (node (node (lf 12684894365) (lf 17046757502) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 66526426865737) (lf 141304224719037)) (node (node (lf 30239321546787) (lf 139650191573046) (lf 30239321546787) (lf 30239321546787)) (lf 5570601027) (lf 139103053766813) (lf 3178773))) (node (node (node (lf 1433735) (lf 3440987) (lf 1433735) (lf 1433735)) (lf 11879686313) (lf 1679437) (lf 7315677253)) (node (node (lf 10805764233) (lf 13422862408) (lf 10805764233) (lf 10805764233)) (lf 66524279136309) (lf 14698569923) (lf 17114652879)) (node (node (lf 10805829787) (lf 14630920282) (lf 10805829787) (lf 10805829787)) (lf 16980091061) (lf 14564368585) (lf 141304359002361)) (node (node (lf 6715398561535624495238) (lf 128656283091016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734412128323) (lf 69825498701911) (lf 3293473)))) (node (node (node (node (lf 73733) (lf 3522871) (lf 73733) (lf 73733)) (node (lf 102816082665643) (lf 126458467762266) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 140202699612367)) (node (node (lf 5570224147) (lf 3539307) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 5436465227) (lf 991305)) (node (node (lf 50031738707987) (lf 1187975) (lf 50031738707987) (lf 50031738707987)) (lf 16711622837) (lf 9003002018649834406036) (lf 1859763)) (node (node (lf 2885984291) (lf 123156577386536) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 999920078253867162) (lf 3162371))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 139653681234026) (lf 11879686315) (lf 11879686315)) (lf 4899528773) (lf 12986944727638820388896)) (node (node (lf 14295408787) (lf 3187075) (lf 14295408787) (lf 14295408787)) (lf 11363464594523139899412) (lf 53331750395977) (lf 8389501035)) (node (node (lf 4093878299) (lf 14630838362) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 972895731106496662) (lf 140754200461528)) (node (node (lf 29140078370853) (lf 138550545711156) (lf 29140078370853) (lf 29140078370853)) (lf 12685025441) (lf 68725987057693) (lf 3178765))) (node (node (node (lf 253969) (lf 3391829) (lf 253969) (lf 253969)) (lf 11745452199) (lf 58829979639883) (lf 811075)) (node (node (lf 12282224791) (lf 57349) (lf 12282224791) (lf 12282224791)) (lf 11437260579666835947558) (lf 5839151171) (lf 2089195)) (node (node (lf 14832607389) (lf 12080783412) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 136903762043093) (lf 1153060609204256988)) (node (node (lf 56628540137507) (lf 119859250413626) (lf 56628540137507) (lf 56628540137507)) (lf 5570650179) (lf 139103322218701) (lf 3162391))) (node (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 1466419) (lf 5436448837) (lf 892965)) (node (node (lf 14564139159) (lf 14362386518) (lf 14564139159) (lf 14564139159)) (lf 1405189058262908968) (lf 48933972369429) (lf 1941713)) (node (node (lf 10671579287) (lf 15436226662) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 16711950553) (lf 17249067257)) (node (node (lf 2751782949) (lf 117661971955796) (lf 2751782949) (lf 2751782949)) (lf 5704851525) (lf 69825364451415) (lf 3211559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c099806f00b9 0x28b2523c029014a 0x29265048a170a8e 0x292e2aa854b1421) (w 0x292c4ff854f1405 0x15444f94a499492 0x15644f74a4b8a9e 0x1cda525ca4b1422)) (q (w 0x7c43484a4d9492 0x14fa528c42d149f 0x7ac3484a5381c6 0x13cc27a801c94ab) (w 0x2966187811094af 0x232252dc8d31165 0x1f340364a5d8f66 0x1e8c46087cc94bf))) (q (q (w 0x27ca530c00900da 0x10b429d4a6387fe 0x299e1c2876c94cb 0xd1a527c71f149d) (w 0x172534c29506c2 0x2062369c6d50da6 0x22fc3df46d591a6 0x2440cc04f0f3e)) (q (w 0x19bc338801c94d7 0x19bc23786ba94db 0x1e7e3cf800894df 0x1f0602787a50f81) (w 0xa8c00e47cd8f9a 0x175402e4a718542 0x13e427b801c94e7 0x240e2881894eb)))) (q (q (q (w 0x29de3dd885c9033 0x29e63d888110575 0x280a53dc41913e5 0x29dc4344a6394c6) (w 0x29fe296850d14fb 0xd1a540c7b5111d 0x4c42cf4a83872a 0x2a1e058850c950b)) (q (w 0x142c20983f307e1 0x2a2e247875e9513 0x72546c65d0d69 0x9a40404a8f8cda) (w 0x225e46988969523 0x1afc3574a939186 0x1b9c0404a958cba 0x1be425c8080952f))) (q (q (w 0x2a4625c8a909533 0x2a6e274855f0a79 0x1e943d1865f0011 0x2a2e2468a8a8f4b) (w 0x2a7614183550571 0x1cb43be83770ec1 0x2a861bb83ce953f 0x2a8e274855d0a7d)) (q (w 0x1c52552c4d70a1d 0x10b43484aa78cc6 0x2aae3cc87409553 0x2ab643688b911ad) (w 0xaf2551c42d1545 0x209a557c0230042 0x2ac619a88278f76 0x1e3c559c30d0e81))))) (q (q (q (q (w 0x22c44004ab58e4a 0xa7c14e801c9003 0x2ae62d58750956f 0x234255dc61b0a85) (w 0x2afe4598abd91a6 0x2b06394831d0e89 0x218a561c8c710bd 0x143c562c88f1146)) (q (w 0x2b263db8864958f 0x2b2e149830305d9 0x17255fcabf0e6d 0x22d439b4acd86f2) (w 0x217c568c7b1159f 0x2b5613e820c95a7 0x1ee440b4ad78646 0x205e3c787408f73))) (q (q (w 0xaf4568cad11021 0x1eec468876c95b3 0x2b7613e83ce95b7 0xbaa56fc4cf0ca9) (w 0x14f2570c2930602 0xe5c5344ae38bde 0x2b9e36a880e95cb 0x14fa574c5690e7d)) (q (w 0xc643a04aeb89d2 0x2bbe2af873e95db 0x845524af18e4e 0x157c3a14aa5804a) (w 0x2bd646388c495e7 0x178c3af4af7916a 0x2bee2dc851295f3 0x169257ec3230e81)))) (q (q (q (w 0x201257fc61908da 0x135428748058f6a 0xbaa580c0250042 0x9f41e64b038536) (w 0x1eec468876e960b 0x2c261b38346960f 0x1d12585cb07101d 0xa6c5844b0d8aea)) (q (w 0x2c3e14a83469613 0x1cfa588c7190a79 0x1ca439f4b138e4a 0x2c1e2f78b06962b) (w 0x22da3f3c8bf0fcd 0x10b42a04b178f66 0x2c6e19187449633 0x222a58ec6d900b9))) (q (q (w 0x181c29e488b918e 0x20464638810963f 0x1d0a590c5fb0ed5 0x2342591c3070e52) (w 0x1edc4664a7794ee 0x202592c8650ea2 0x2af443f4b2784ca 0x2b2a595c76b1653)) (q (w 0x17dc3b74acb83e2 0x2c0e1c88b02965b 0x2c32597cb0111f1 0x2c945804b0d8e4e) (w 0x29744094b318b72 0x2cce1ce8ae094bb 0x1c3259ac6d71639 0x29743a84b378dae)))))) (q (q (q (q (q (w 0x2cee2a2873e9673 0x1daa59ec3770ec5 0xd3259fc7bb11a2 0xbcc3a04b418262) (w 0x2c7e2788b1e9687 0x1f525a2c355066d 0xf123d7c06d0f5e 0xb2a3eac31504fa)) (q (w 0x2bea5a3c29506c2 0x2b7257dc0250042 0x128c3b54add862a 0x1f7c45f87ee9693) (w 0x841408ad88fbf 0x15b43a24ad98046 0x2c0453b8b2c9697 0x15e42bf88f9120a))) (q (q (w 0x2d3e4698868969b 0x2aaa5a8ca7d0a51 0x21b2555c31f0e52 0x2ab42944b539172) (w 0x10642fb8b2d16ab 0x2d663cc891096af 0x15b45adc3250e8d 0x15142bc8b2e96bb)) (q (w 0x23c458188ec965f 0x205415e8a9d0502 0x2cbc48a88650f6e 0x843a087470e4a) (w 0x23f419280cd0046 0x2d6455588e916ba 0x151c59848159222 0x2cc655e88c2965f)))) (q (q (q (w 0x246413e8397078d 0xb5c17a8b4d11ca 0xd544788b0311da 0xbcc0668b2f069e) (w 0x23f42a2857f120a 0x23e447489150ada 0x1d1c39387290e4a 0x14a2597c2f30e82)) (q (w 0x2cba5a6c7bb10d2 0x2056488881516b2 0x2242576c72915d9 0x1ede43286850f6e) (w 0x2cb2432cac31169 0x7cc1764b2f870a 0x2d7e0cd811096b3 0xb2a5b0c1e905d9))) (q (q (w 0x79c1054b638352 0x2c025b3c1c916cb 0x9f41e34b698a96 0x56424c8b1c96d7) (w 0x2a5e3748a96963b 0xb32575c56115d5 0x15f432a4b6d86ee 0x2d7e1908b5e96df)) (q (w 0x29ca5b8c39d0ee9 0x6141e54a738bae 0x112c2a14b7382f2 0x1a5c4cb444b8a7a) (w 0x1a8c4d04b758d2a 0x29ca5bbcb7513ea 0x2de63af876106f2 0x1745bdc37b0ec5))))) (q (q (q (q (w 0x2de436c86d714e6 0x2dfe35188f696fb 0x2df45c0c6a312d5 0x1b6c3864b7f96fe) (w 0x2e0e0298055011e 0x25cc4bd85650ca9 0x103a5c2c08b011e 0x178436d4b87892a)) (q (w 0xba25c4c49900ba 0x13a42f54b8b8612 0xdec5664b8d89e2 0x2e3e0f8820c959b) (w 0xd3c1e74b918612 0x28d436e8a3a9727 0x2cd25cac65b0cba 0x1cac3b187610bca))) (q (q (w 0x2b3436b8af8972f 0x2be63958793172e 0x103a5ccc4eb0b3d 0x21125cdc3e50916) (w 0x11745354845917e 0x162c08d811f08c2 0x2e7610a821b0b1a 0x25aa57fc4f115fd)) (q (w 0xe741e64b9f88a6 0x2e8e0468b829743 0x1d325d0cba112c5 0x10642944ba58d7e) (w 0x2ea61a783ca974f 0x114a3cfc7a10f3d 0x25da3d0c41307e6 0x15f44b54bab8b3a)))) (q (q (q (w 0x2ebe4c38bad8d3e 0x25aa5d8cba30e72 0xb143ea4bb38d3e 0x1db418a8383041e) (w 0x256c4bf86e5131e 0x1eec46886a10d26 0x1ccc398874d1186 0x13f4046808b0112)) (q (w 0x1afc5d8897b0b72 0x1c32162c98b1306 0x1b6c16289870e72 0x23c046805500a6) (w 0x1a7c2bb896a858b 0x25bc3938bb1930e 0x17cc5d542c5858a 0x1e4c1e54bab8bde))) (q (q (w 0x25aa5dac08d0116 0x2ede4b9869f0ad6 0x259c141871509aa 0x261c32e88a512be) (w 0x2eee35e870c9773 0x2ee25dec08f011a 0xe0c3b6898f072e 0xbdc39b4bb991a2)) (q (w 0x256c4bf8b9112c6 0x23404486a10d26 0x2efc52d8bb8977f 0x1cb44af8725130e) (w 0x15145da872b12de 0x1c3252dc983058a 0x13a5dac08f011a 0x17bc2cf47bf8f7e))))))) (q (q (q (q (q (q (w 0x1d5c3ad8bb49773 0x25fa162c2c514b6 0xbdc5d047578d26 0x118a52dc08d0116) (w 0x2e8635a86b108fa 0x1e8a3e6c7cd00d9 0xc8410747a39182 0x2efe0dc808d0112)) (q (w 0x157c4b583ff12dd 0x9fc38a4bc18ad2 0x2f1614487149787 0x1d3a5e3c78b0e19) (w 0xdb44c58bc98d7e 0xb441a78bc512ce 0x15142878bc30162 0x13544c1865d058a))) (q (q (w 0x15d42b4896f12e6 0xc1c4b186a312d6 0x143c05882ce978b 0x2f0e32e84d51786) (w 0x2f0c4b785751701 0x2f0e16285451306 0x2f0c4b985691701 0x217c0dc8681178a)) (q (w 0x70c4af88c5114e 0x261a340cbbf12b6 0x2efc4ad86810d42 0x2efe26f879e8d03) (w 0x83c5e1c2f30e6d 0x23404486a112b6 0xd9c4b34bc58372 0x2f2e1c183850796)))) (q (q (q (w 0x1a043d888b51789 0xc441074bc58a8a 0x83a5e6c08d0112 0x256a5e7c08d0112) (w 0x2f4e0e18bd1864e 0x261c5e9831f12bd 0x1ddc3a04bd3978a 0x256c2c08b8097ab)) (q (w 0x261c5e981b9179e 0x2b1c3424bc5978a 0x25ac4b784d507fe 0x2b1e2a2857b0ae2) (w 0x262a5e7c5f70ed5 0x23435e86bf178e 0x83c4ad4bc7811e 0x2f4e04680890d42))) (q (q (w 0x16925ebc7790ec1 0x2b1c4b94bd988e2 0x2b142894ac78aca 0x2f6e5d98986958b) (w 0x23c04486a3173d 0x2f760f98690973f 0x25bc34285b91589 0x25ec2a2855f1782)) (q (w 0x13542864ac5958e 0xc7618e874097bf 0x16e41ff87b717bd 0x16044bd897312d6) (w 0x1ede2a28ac7158a 0x1ecc4308bdf176d 0x15142dc874d1192 0x2b165d6897a8f67))))) (q (q (q (q (w 0x1ece3db89870f66 0x25bc3dbc5791761 0x1ece32e86bf0f66 0x14b459682d70e6d) (w 0x1ec443488d1116a 0x143c42e885f0f76 0x74213845307e6 0x7444b185f7017a)) (q (w 0x1b940d481f1131e 0x2f4c4ad897f041a 0x14c47186a10d26 0x23c0468089123e) (w 0x135405881030a8a 0x149c2c187b712de 0x2edc31989870f6e 0x2b164c38ac5130e))) (q (q (w 0x223c342878b1779 0xffc28788630f6a 0x16044b9896b09aa 0x1edc4b78ac50ada) (w 0x151405887b31316 0x1ece5e289830cba 0x2e3a3dac30d12c5 0x1ede04680890622)) (q (w 0x18da447cae705c1 0x13542854ac58be2 0x2b9e1ff850a958f 0x1442f3861109f5) (w 0x6c00b859300aa 0x238c05380ca89f7 0x115c5d94bad80a2 0x2ece5698bde9763)))) (q (q (q (w 0x2ede04580890221 0x256c22886a512d5 0xc6c1f683e7130e 0x29c5d6801d162a) (w 0x22448f88e30216 0x29e5db808f0116 0xc4c4ad86a5130d 0x2245d68113061e)) (q (w 0x2c453f4b158116 0x152458a83050226 0xfb41f3845112d6 0x33405580ed003a) (w 0x13ec3bd8641014e 0x164c2f586310bce 0x247c02a805111c6 0x22c044807300de))) (q (q (w 0x13542f785a7011e 0x29fa053c96f12e6 0x261c2a580ab89aa 0x2c405180ed1646) (w 0x3344b9806f123e 0xfb622c896a87cf 0x13ee047808908b1 0x13ec2c9c3ff12d5)) (q (w 0x1eec42e850b07e6 0x13542a5852d10d2 0x44a27dc0cd12e6 0xf9c27d8987063e) (w 0x44a1f3c08b0112 0x247c07680a3064a 0x1dee045808900de 0x36c18980cb0225)))))) (q (q (q (q (q (w 0x22402888e30ef6 0x190c1f3c3e70116 0x1dee4b785a70bde 0x1eec4598bc30225) (w 0x14b405588690162 0x2243bd89870a96 0x13542f785a70116 0x2ae066896f12e6)) (q (w 0x13ec4c3877707cd 0x144055862f0bda 0x169c039806f00aa 0x18e2055c96f0bde) (w 0xf9e43487bb10fe 0x44227dcb5117bd 0x224055808b064a 0xbcc0588bb28ef7))) (q (q (w 0x22c04481110216 0x261c2a580ab0b4e 0x29fe4b789730ef6 0x44258ac6e50ead) (w 0x2c8e045808905e6 0x104c1f984510b25 0x21a442f85290a16 0x22cc45a87bb0f62)) (q (w 0x261c2a58b230e6e 0x22432080ab0ef6 0x13542f785a7011e 0x2a3a055c96f12e6) (w 0x164e48f88e30cd6 0x190629487a10a15 0x1eec3d8886910be 0x23c04488b3116a)))) (q (q (q (w 0x1d023bdc54709aa 0x1ddc3d0c69717a2 0x10e420784528eef 0x1cc48f805511c6) (w 0x114a547c08f0112 0x22454783ef07d2 0x29f42854b23811e 0x135420c83ff0a52)) (q (w 0x29f4591896a94fb 0x2d4619287409647 0x2eb643588c7114d 0x151c2f785a71645) (w 0x25bc4b980ab12f6 0x29c39186e512fe 0x1a4453e897e9647 0x247c00d81b1086a))) (q (q (w 0x1c7c4b9896f00e6 0x104c5a64bb392d6 0x25fc285869110ba 0x7dc26a8a7d07fe) (w 0xc4c193896b1766 0x151c038891f0b02 0x1c7c4b7897312f6 0x2ece2d38bd5169b)) (q (w 0xbdc3bdc77b0e6d 0xa5c14e895f12c6 0x25ec2a385ef0b4e 0x25bc4c3858312e6) (w 0x1dea5dbc0ab14fe 0xbdc2a385ef0b4e 0x14a23bdc98712be 0x1ec4434885f1512))))) (q (q (q (q (w 0x135445988b50f76 0xbcc3be8a5a90d3 0xa7c00e88690e6e 0x238c4af877b12c6) (w 0x151c2f785a7123e 0xf3a3bdc9870e3e 0xbcc08482c10efa 0x1cdc046808b0112)) (q (w 0xa6400e80ed10d2 0x160c5db877b0526 0x2c8c38f8bb3130e 0x17bc2d3891f11c6) (w 0x25ec2a38a7f014e 0x18a42ca896f12e6 0x29e03780730156 0x160e3aa87591769))) (q (q (w 0x182c2f540a7814e 0x15402880a70bda 0x29c055862e814f 0x17aa053c07300de) (w 0x15402885ed0c0e 0xc2c08840ab814e 0x22c044875581c6 0x1dee569850c8eb3)) (q (w 0x2072434c8b91129 0x15a422b48959172 0x296e0478089085a 0x23c044856b08ad) (w 0x1ec442f8ae694ff 0x10b453f485f9102 0x1a7c349896b12fe 0x1a045e0868494ff)))) (q (q (q (w 0x19743538bc70e7e 0x29fc4c387250f16 0x23543dd87b11112 0x260c4c7876b11a2) (w 0x29fe34989868d03 0x1b74386897f0f16 0x1a04366808f011a 0x2ae05580a70bde)) (q (w 0x2ac308861b0bcd 0x29e02a8051014e 0x1de4053872b15dd 0x154308861b0bd2) (w 0x2c544c340ab80a2 0x1142055c0ab0d03 0x44408985390a32 0x1574047808b0112))) (q (q (w 0x176c3164a89814e 0x29c039806f0ba2 0x38c189811095a7 0x2202591c08b0112) (w 0xc343a24bb395ea 0x2ede393855f176b 0x1a7c1f64bbd814e 0x145c1f6c08f0112)) (q (w 0x2ef44c380a70a2a 0x145e59f88b28a2b 0x2f06055898f0bde 0x1daa3acc5450eb1) (w 0x2f163a68bc39662 0x1cda5eac70d0d7a 0x2f045de89870eb2 0x2ef659887508eb3)))))))) (q (q (q (q (q (q (q (w 0x3042c98a6d0df5 0x257c14982cd0e46 0xf141c8896706aa 0xbcc5e18751069e) (w 0x247c47185150eb2 0x234045807300e2 0x29c27485ef0b4e 0x2ac4c78ad31316)) (q (w 0x1d6606381128a2b 0xbcc17b895f0ac2 0xf125e0c08b0112 0x1dbc3a88383069e) (w 0x1eec3d888d1118a 0x23404588b3116a 0x1564544896a8f63 0x17bc2d387b10e6e))) (q (q (w 0x2ac569898b131e 0x29c28a89631782 0x1ec6350895a8a2b 0x190c4bd85150642) (w 0x14543cc89868a2b 0x233c3dc82b88a2b 0x2f52321c7510386 0x17bc2d3808f011a)) (q (w 0x2ac569898b131e 0x1c9c57940ab8a2a 0x18bc2e386308a2b 0x2ac053807300de) (w 0x17442ed86288f77 0x2ac053807300de 0x2ae36f8ba2814f 0x1eec3c387bb014e)))) (q (q (q (w 0x1eee1aa8750814f 0x2a2606383170225 0x1c9c569c5790e7d 0xc7c2bc875895e7) (w 0x1a0218fc08b0112 0x2a4c35846818efe 0x640988bd897ab 0x2f8e2748a6497c3)) (q (w 0x2dc2442c8871109 0x1b944bf4be58efa 0x2fa64b58be78d32 0x256a5f5c69512fd) (w 0x110431b4bed8d46 0x234c436887f0a52 0x1dac46b88d11172 0x169c2a284dd0be2))) (q (q (w 0x15844b9857712d6 0x11045f3898e8883 0x15dc2bc896b130e 0x14402a897b0bce) (w 0x15cc2f5444192ee 0x2f9e220805100aa 0x2fa6220857d17d1 0x21b4285843f0a51)) (q (w 0xe0c1e64bef90c2 0x2fbc45c88d70ede 0xbcc26e808d0116 0x176c4b7857d12d6) (w 0x15144bb85a717ce 0x2fa44c784410c92 0x2fbe46b876a97cf 0x2f9c5f8c5170e6d))))) (q (q (q (q (w 0x2f9e2a28be9131e 0x263a3e7c7cf00d9 0x2f9c2ff8be9962a 0x1ddc4bf4be792ee) (w 0x1daa5f9c7250dca 0x2fcc4c78bf58bfe 0x142c42e88d311a2 0x25bc2f5896b07fe)) (q (w 0x2f9c4c385710af6 0x14402a85a709ba 0x2f9e220854512ee 0x25cc5c2856317b5) (w 0x1104319864917ce 0x13a429d4441814e 0x2f6e3c88654970b 0x260a432c8650a15))) (q (q (w 0x42a5f3c6bf0dba 0x22e44368533019a 0x13745f3874d1192 0x10b44c789730bfe) (w 0x25fc22b87850826 0x1a7c349851912d6 0x262c04485a707da 0x1542f4865512ee)) (q (w 0x23c220808b00a2 0x19543cb8987014e 0x22c02880550bd2 0x42e053808f0882) (w 0x42a28cc0f30a41 0x22c5e545e98f16 0x1b3437d4bcb811a 0x234386807100e6)))) (q (q (q (w 0x1ed41e64bf3811e 0x23404583831796 0x1cac2f4873e8f6b 0x261a2f4c4410216) (w 0x2ec25e5c5e90eae 0x22e443685290826 0x1b944c7876b11ae 0x2f2c220808f0112)) (q (w 0x153c4bb85f109ba 0x261c08585db12f6 0x10341f6410b8bd2 0x25cc5c28431085a) (w 0x238c02a8bcb0216 0x17a44c38441014e 0x179c5ed85ea8217 0x14402a84410216))) (q (q (w 0x42e053808f0116 0x2ada1f6c3210789 0x4ca220c8e3123e 0x1bc02880ad815a) (w 0xd9c07f83c48bd3 0x234045838512ce 0xf2a55bc38312c6 0x2f8c4b54b858706)) (q (w 0x2f625d8c5450ab2 0x25ca5e5c0190152 0x1b741624bdb81c6 0x10c4220868b0e46) (w 0x2f6c2a1853d0eae 0x42c4b984f1014e 0x169436e847097b7 0x160c3918a710bd2)))))) (q (q (q (q (q (w 0x1cc02a84310d16 0x13c405388e3123e 0x207a2c1c7570216 0x235c3b645e99072) (w 0x1cdc40fc8b71172 0x257c3c98aa097ef 0x2adc5fb82f305ee 0x258c2c1853b0a86)) (q (w 0x29c046808b17b6 0x25cc58a898f09e2 0x25ec2e8896f0aaa 0xb322c1c10b0b96) (w 0x1e742f640c18182 0x14402a8bc11543 0x23145f3874c956f 0x2c562d388b5118e))) (q (q (w 0x2c545d8cbb10e6d 0x42c05385c712f6 0x15455b87571542 0x2a864b1898b00a2) (w 0x231c4628bbb0e99 0x19542a28737116a 0x14402a85a70bda 0x29c047808d0116)) (q (w 0x25ea55bcaa11316 0x29c55b85c71762 0x232445c88b70216 0x262c2d38be70e9a) (w 0x2ade2b38654916f 0x14402a8bc10bda 0x258c053808f0116 0x22dc3ab4aa19542)))) (q (q (q (w 0x38c29e47579542 0x13c40538649116f 0x23c0458ab70216 0x15745f14aa1814e) (w 0x256c352896b156f 0x17b4349897f1722 0x1542c187571542 0x29c046808900a2)) (q (w 0x22e4421458392e6 0x164c22087228d4b 0x256a220c4f10862 0x25fc18887578d2e) (w 0x157c39384410e8a 0x157c54d853b01d2 0x29c02880550bda 0x160c4c3810b09e2))) (q (q (w 0x1594591444192e6 0x25cc2c189870882 0x17b43cb86548883 0x23c045805100aa) (w 0x210e0538583130e 0x210c2c1831f130d 0x2a6e3cc873e863f 0x160c4c386810e7d)) (q (w 0x1c8c2c98a6d0df6 0x238c48f807301ba 0x14f4421872700e2 0x261c053897309e2) (w 0xf12340c10b0b06 0x148419f834301e6 0x29c41f583e30b4a 0x23404588e3123e))))) (q (q (q (q (w 0x13c429e87270a76 0x160c4c380a712e6 0xbcc1e240f38216 0x1da41c283b105c2) (w 0x234045807100de 0x22e440e89630502 0xcfe4b387bb1192 0xb8417987830e85)) (q (w 0x1e0c3ba43438502 0x263c1a1838314db 0x232445c881d067e 0x3cc4b383810f76) (w 0x1c9c18f895f0d02 0x169c29e80cd1086 0x13c4053805300a2 0x25cc2c189870216))) (q (q (w 0x3ce22089631316 0x1542af85650bd9 0x160c4c3897300a2 0x261c58980f381e6) (w 0x261c079878b0b06 0x19a45e540f38b06 0xc7e03980550b26 0x3ca19fc69512d5)) (q (w 0x25cc2c189870ada 0x1dac2098b5481e7 0x221c46d876a8687 0x15141a1444190de) (w 0x17dc2e8896f09aa 0x42c2e5897b01e6 0x2e7c52a895a8687 0x13dc53a840f0686)))) (q (q (q (w 0x263c2fb8b4d0e46 0x25ec3c586e50e82 0x1542d385cb0ba2 0x149c08588e3123e) (w 0x22321a1c2c501e6 0xd0c5d145839172 0x19242bc85ec8d03 0xd0c02880550d02)) (q (w 0x1a34106895a8687 0x25ac5c1873d0d46 0x1a0604680890aea 0x1a042f686491745) (w 0x192602a834300a2 0x22c044873d0211 0x1a2c5cf8bd08d03 0x174420786810e82))) (q (q (w 0xc7c33587b30c92 0x15416283430e3a 0xb1608580a711c6 0xc7e392878b0e7d) (w 0x195439f87270bd9 0x23c045805100aa 0xa6c3914343814e 0xd0e3cc83428c93)) (q (w 0x2182162c2c5063e 0x1b74162431f9172 0x19542bd833e858b 0x1e5c047808b067f) (w 0x15439287270bda 0xb144bf80a700a2 0x17b43cb833e8d03 0x23c045805100aa))))))) (q (q (q (q (q (q (w 0x146162897f014e 0x14602885790685 0x1443c582c517e5 0x1a04162897f0eee) (w 0xa0c15c405180a2 0x1f4445087e4858b 0x29fa19fc06d01aa 0x21b4320434380a2)) (q (w 0x1dac46b88b910c2 0x25ac372898f0bee 0x13541a1897f0d3e 0x17444bd8a4912de) (w 0x23c04485a70b96 0x261c07985270216 0xb429140f380a2 0x2eb4294410b8052))) (q (q (w 0xf9423843438e2a 0x1a0645f87ca8c83 0x28ca3bbc1510b45 0x27b23d9c65b0cba) (w 0x6142a147cb8d2a 0x20764a780808fcb 0x210e274855f0a3d 0x218614182811385)) (q (w 0x2bf2436c56d0e7d 0x1c94436488d8e4a 0x154c26b8ae694e3 0x27644f089df14eb) (w 0xb42904a7f93b6 0x1dfc39f4aa18052 0x2c5634a8a0495cf 0x27c2591c03b164d)))) (q (q (q (w 0x229c38a4b2787fe 0xe6c06f82ea914f 0x2e0e2a38ac6969b 0x17d431e84a10a51) (w 0x177c2f0805c9747 0x17942f1805c975b 0x2eee1d28a909763 0x1dba5e0c66d17b9)) (q (w 0x18e25e5c38d0c0a 0x220c2df8751028a 0x2a2c02e4bd19192 0x2f6e2ce825102a2) (w 0x13ac2e887631732 0x2f8e0f982f097bb 0x2fce1448385066d 0x20f25fcc1f105d1))) (q (q (w 0xd841e2483d917e 0x2fee17982f71362 0x7c45fec6931409 0x2ffe184829b05d2) (w 0x32a600c4dd1401 0x1d1a601c36106ca 0x1e645044c058f36 0x27b2604cbff180f)) (q (w 0x30243a386950b02 0x7c45028bff1412 0x2ffe184829b05d2 0x10c0cd857d0221) (w 0x302e5fe8a089813 0x1d1a606c22b0689 0x12b40404c0f8ad2 0x295c29f853b01c2))))) (q (q (q (q (w 0x83422b81a903de 0x10b42b58043041e 0x934120834494af 0x1d140d481d10e36) (w 0x1604107820d1582 0x28c6014ac18086 0x231c462874e9807 0x304e02184589823)) (q (w 0x1d32560c8fb1581 0x16040884c158b56 0x6bc1a24c178086 0x10c0844c198362) (w 0x30760d581d09837 0x1d1a60fc4130a61 0x300c1e44c218b02 0x300e2be819b0226))) (q (q (w 0x1d823a4c5810e91 0x300c6044c2386ce 0xd3c1a24c038086 0x309611483449813) (w 0x1d1a3d1c7a30011 0x2bd44354c278ada 0x30ae0be83cc9853 0x1f1a616c5ab1401)) (q (w 0xaea3e3c04f10fa 0x17f43b74c2f8292 0xd743a84c31871a 0x1dd261ac5bf1867) (w 0x1a0403646118c22 0x30de39687608d03 0x30e636786d100b9 0x2c763b08b1d0ec5)))) (q (q (q (w 0x27fa61dc4cd0ca5 0x60c1a34c3d89ba 0x31060bb8346987f 0x2822608cc111169) (w 0x10c1064c438d26 0x311e34f89ec988b 0x3082624c321078d 0x5341e44c4b8646)) (q (w 0x22664638898989b 0x204a627c7991815 0x2afc5e748139172 0x28244ff8a4918a3) (w 0x1a7c5044c539406 0x310c1918b6a98ab 0x283262bcc4f140a 0x5f43b580810dda))) (q (q (w 0x28042ce85ef0976 0x234455384d309ba 0x230c45c88d31152 0x1b3c5038bc91192) (w 0xf34386848f0932 0x303c4ff827d0996 0xa0449b896f0646 0x26c4505805d1886)) (q (w 0xd841b3836506c6 0x28146278c57069e 0x2ffc4e3896f11f6 0x2a9e021811291a3) (w 0x303e4648b170e6d 0x2a5c13e81910789 0xc844b7893711a2 0xf041de8ac098af)))))) (q (q (q (q (q (w 0x295c6294ac198ae 0x1e1c3ce8a0d14af 0x2fec49b896f11f6 0xf0c1e08ac11412) (w 0x2ffc4e38c57077a 0x5642f343c191a2 0x2b0660887368787 0x295a5fdc6e511a1)) (q (w 0xbdc49b896f11f6 0x26c45ff89c71412 0x2fec5068c5706c2 0x23461e088d11896) (w 0x234447d83c11805 0x228c44e43c18642 0xf0613e83c0913b 0x18f2468c69f180d))) (q (q (w 0x23444f64a579652 0x64454b48d18782 0x24dc4b78323079a 0xf044f68695140a) (w 0xf044f68c5511a2 0x10c22b43c184fa 0x24dc1ca8a9691a3 0x2ca61e08c4f12de)) (q (w 0x16725fdc4af0e19 0x16ac5008bff8976 0x2fec35e874d0b4e 0x1db446a88c7118a) (w 0xe0c3a084b50e32 0x25bc1c983950102 0x283413e8b29126e 0xf3a462c3c1072e)))) (q (q (q (w 0x23146214c03832e 0x1c9462148c5940a 0x282c1b383cf163a 0x2ca44b788fb118a) (w 0x1d82462c27d140a 0xc8c6054c078d9a 0x15fc3a348c5918a 0x310c608c3231817)) (q (w 0x281459488c51406 0x2ca60cd8652918b 0x25bc1ca8a971189 0xf3a1e0c3c1126e) (w 0x1672462c367163a 0x10c0884a9788da 0x313e14d8bf89887 0x19025cdc02d1735))) (q (q (w 0xac0e746418916 0x74601581d0839f 0x1032208c02d0821 0xb4207440d805a) (w 0x7e601d81f8881f 0x74a0fdc03b03f5 0xe407641d38056 0x7de01d81f681db)) (q (w 0x32a548c03d1521 0x23c26840298052 0x11601b80448197 0x10d221bc03d086d) (w 0xf421c4435807a 0xb60168b868873 0x3072268c7271085 0x8405b48438482))))) (q (q (q (q (w 0x130604384c0816f 0x100a00fc01f0081 0xd42104041804a 0x78e01981e28807) (w 0x3520f2c03303c9 0x8405c40d58062 0x63e042818e8173 0x2a6206bc03101ad)) (q (w 0xbdc56c4421807a 0xc76394831c9533 0x305a56cc30b1699 0xa745f14b4d864e) (w 0x2eee01e8bba970f 0x1a225f1c72d1679 0x1e4c5be4c178cc6 0x2f8627c8be096fb))) (q (q (w 0x28b258ec08b1639 0x1e4c5bf4a4d949a 0x1e9e3d3800896ff 0x223d4c7a90011) (w 0x1eb400447ab8f56 0x1eb63e2804e8013 0x13a3e1c7c3009d 0x1f44036404f8f92)) (q (w 0x1b63e9806c8f8b 0x69a3e4c7f9034d 0x1fec0d347d18ffa 0x8f6406823c834f) (w 0x139a243c84d090d 0x216427347d390b6 0x1fe6455871489cf 0x1c523fdc8a50e29)))) (q (q (q (w 0x22b438a47fd9152 0x1c564578714901b 0x21ba11ec8a30479 0x221c43c484d910e) (w 0x121e443848690b3 0x1f42417c839105d 0x234c43947d19072 0x1f2646987c89073)) (q (w 0x20a23fdc8d30ff5 0x231c43a4829918e 0x21be46388a690b7 0x1ff20d3c8b9034d) (w 0x22fc40347fd9172 0x139e45f84e6900f 0x1f6a3ecc8c10fb1 0x22c43f147db9162))) (q (q (w 0x1e9e45887a68fc7 0x2152424c8a11091 0x22843d448559142 0x1eb645087ac8f53) (w 0x1fda3e2c8a10f89 0x21f43d547f790fa 0x1b643e806c8f57 0x223f6c8370fd9)) (q (w 0x20dc0274009906e 0xe601c801c809f 0x7203cc0790039 0xec00e4037806e) (w 0xf601e801c8077 0x7203ac0750039 0x247c00e407780ee 0x21ce49f801c906f))))))))) (q (q (q (q (q (q (q (q (w 0x7243ac92f0039 0x251c00e48799246 0x221e493801c90fb 0x72450c9330039) (w 0x255c00e48a39296 0x229e4a7801c914b 0x72454c9430039 0x24ac00e48ab92a6)) (q (w 0x22be49b801c915b 0x20200ec93b0039 0x4c04040118022 0x5600a80808027) (w 0x7e041802f003d 0x210a017c0270089 0x9c01b40458056 0x2064718836806f))) (q (q (w 0x21ca041c3911611 0x23cc43a48379206 0x21ce47388789087 0x221a43ac90b10f9) (w 0x23dc450487991d6 0x221e48788a290fb 0x229a450c91b1149 0x241c45448a39226)) (q (w 0x229e48b88aa914b 0x22ba454c8ef1159 0x23fc00e48ab91f6 0x22b62a48a7c803b) (w 0x277a457c7931189 0x22c63a689e10b56 0xb3c166824d039d 0x22fe0e18a9c9173)))) (q (q (q (w 0xa9401c803b05dd 0x26cc2a789bc854b 0x16ac4da48c1936e 0x23163a78355136e) (w 0x1d32463c0e905d5 0xba458c8b1118a 0xa5c0e748c58112 0x189a469c2cd05a6)) (q (w 0x1dba313c62b00fa 0x1bc317462b870a 0x60c09948e380e6 0x23be35f8a3e91d7) (w 0x14fa479c4b70871 0x290a47fc03d0072 0x242e4e989e70c56 0x243e1318267036d))) (q (q (w 0x289a48fc6a11351 0x265a491ca310b56 0x2742493c99f0ab2 0x1a4c509492b8d7e) (w 0x24ce2a7899a925f 0x24de39b86a1133e 0x24ee25684b708ad 0x24fe51685ab1445)) (q (w 0x289a4a1c28905bd 0x251e5188a1b0be2 0x252e2f985f7141d 0x252c50e85ff1421) (w 0xbdc4c94947928e 0xbec4d5494b9322 0x1f324a5c94b05f2 0x253e31c8b210b6e))))) (q (q (q (q (w 0x142a4a9c4dd0a59 0x235c18f87fd0ce6 0xa0c26e85a90ed6 0x26644c8899b133a) (w 0x2652339c6a1133e 0x19ce33989578d42 0x1634286831f10ed 0x1fd40c7813b0286)) (q (w 0x18dc31c8b490f8a 0x63a53ec4d70b52 0x1e7c08e8b098fde 0x163431c8095027a) (w 0x2214286865f0cc2 0x236c18f87fd10b6 0x1dac590c8d711aa 0x26f42d484d70506))) (q (q (w 0x28b44a68a2313ce 0x29243398a091222 0x30761a88a6a8ce7 0x19ca629c91f1485) (w 0x284a339cc53128e 0x28aa62aca150dde 0x17c462bca290dde 0x316632d865d18aa)) (q (w 0x280c50085f113fd 0x26d42f889b298b7 0x267262fc9b718bb 0x196c5094c618d42) (w 0x3196350899a98c7 0x19ca633c6a11321 0x1a5c51a46738eea 0x31ae200850a98d3)))) (q (q (q (w 0xd443cf87bf0b6e 0x197c33080b50166 0x204443782bd058a 0x272a636c2831586) (w 0x31c63158c6f9566 0x24f44808c6d11aa 0x1c940e1854712ea 0x283c3928b4309aa)) (q (w 0x289c50e899d144a 0x2d0c6364c73928e 0x24e44b888fd18eb 0xe241c38a7c98ef) (w 0x31dc44088d50ede 0x25c449c8a110e4a 0x70c26b8a1b1432 0x100c004884098f3))) (q (q (w 0x31f601a84a518f7 0x63c23288490fe9 0x18dc31c849f1093 0x31f42948b4f10fe) (w 0x100405a80b3023a 0x197c330865d07fe 0x2f7c2c6858b0cb6 0x216c4378aa50a16)) (q (w 0x16a426b82831586 0x63c3d687f498ff 0x46c23c83511903 0x1ee42c6858b058a) (w 0xa0c3fe871510ee 0x320e04381c309ae 0x2f7c1ff80b318f5 0x197c32d80350a16)))))) (q (q (q (q (q (w 0x11e460e4c7b8cc2 0x162c162811b023e 0x219c41c87b90b1a 0x197c3308c7b10ba) (w 0xd40e184d71906 0x352433c0870942 0x46c08f818f0fbe 0x31ec3fe47df82ce)) (q (w 0x1f7c2c68877063e 0x20540b3886705ea 0x14b431b86390942 0x31fc43588810a52) (w 0x219e26b82830b52 0x1d8c3e185a718d5 0x2cc1a783510f4e 0xa0c15e82c5016a))) (q (q (w 0x197c3308b43183b 0xa0c561881110de 0x1c944bc89051282 0x125c24a875e9687) (w 0xf2263fca8b07e2 0x31fc56687630786 0x1c8414e829f054a 0xf0e18682eb0e3e)) (q (w 0x18ac20980cd139a 0x21ac46a85290a5a 0x241c4bd87251686 0x31e44338a31145e) (w 0x70c26b89470e66 0x18ac43788d498f3 0x151c5898a2e98ff 0x2c4c50c4c838a8a)))) (q (q (q (w 0x31e4642c5451906 0x321e14e81f898f3 0x23543158ab31325 0x142c33d8c749913) (w 0x151c6448ac310de 0x24844cd85a90e4a 0x26a44d3895911ca 0x31cc26b8c79133e)) (q (w 0xcfa33dc283128e 0xf0c4e3433f870e 0x14b43158413019a 0x25bc43588d50a52) (w 0x1c9450084dd11f6 0x1d8c1bd86d28787 0x1a8c63e4c738ebe 0x31e6220852898eb))) (q (q (w 0x16342c5811f18ea 0x19745038c730b4e 0x21bc32d865f0cc2 0x23ec4b783c310b6) (w 0x1c9450084dd11f2 0x27fc50587251676 0x251c33d8a0d1332 0x2acc4d543c38506)) (q (w 0x31f233dc8d50c56 0x31f2644c65b0cc2 0x3224437828f0d2e 0xfe408f8c791917) (w 0x142c2c6858b07fe 0x151c33d8ac310b6 0x26cc2d4872509ae 0x26dc47489bf136a))))) (q (q (q (q (w 0xf0c4e089b11322 0x1b0c11e43c3928e 0x26c09d8120847b 0x23543b5413b82ce) (w 0xa143d387e88cf7 0x32240b6886f0242 0x110463cc5290a5a 0x10ec1fc80b50166)) (q (w 0x142c5ef858d0b16 0x19ec561885b14fe 0x27742d484d70a8e 0x23c449689ad13be) (w 0xf0c4f089db13d6 0x2e7435843c3928e 0xf0a44bc839112e 0x2d0a1e1c6730eea))) (q (q (w 0x19ce517899f0386 0x16a42c584a518f5 0x216c55285290ce6 0x235418f8b530ffa) (w 0x2d0e14184d511ae 0x1dbc51888671351 0x322a5a1c7331686 0x162c1ff83f90126)) (q (w 0x142c5ef85290a5a 0x235418f8b5310b6 0x23a43b785a911ae 0x2d0c4e08991136e) (w 0x142a5a1cc8309aa 0x1d0c2d38581164e 0xbcc32e8a2118e6 0x2354636831f0ffa)))) (q (q (q (w 0x70c141872511ae 0x26d4512876f0a8e 0x25d4481899d12ee 0x289c50e8901127a) (w 0x31da481c4d51686 0x70c26b88d51676 0x26cc508876f0e4a 0x286c50c899b141e)) (q (w 0x14a2481c9471206 0x162c08f8c751676 0x281c63985a70b1a 0x196c32f86610cba) (w 0x23545a987fd10b6 0x1374141872511ae 0x27fc4d88a0b0ede 0x23ec4cc88f91402))) (q (q (w 0x251c481896f141a 0x2d40598c789207 0x16342c5843b07f2 0x2d4c53f8b8317be) (w 0x135c46b8ac310b6 0x16a42a3876f0cf6 0x24b44d689df13ba 0x27844ed89eb11e2)) (q (w 0x1a845164b27928e 0x288a63ac99f1687 0x31e64ce8c778d42 0x2644641c28310dd) (w 0x285a644cc8b1912 0xffc6444c8b98ca 0x162c285809307b6 0x216c55285a90a1a))))))) (q (q (q (q (q (q (w 0x32263508a08954b 0x14b45528c8d9332 0x31e464584dd0a52 0x235418f8b5318ea) (w 0x2924629876f11ae 0x240e4a38b271206 0x2a9632d865d18ad 0xd3c3428509057d)) (q (w 0x169c3af87630d7a 0xb7c0eb8c1c8a13 0xf6c593c9cd05ea 0x1ee4284858b073a) (w 0x1c5456488591502 0x14a4552880d0ff2 0xa0c339881b10d6 0x267c4db87250386))) (q (q (w 0x2504517890512f2 0x1cfa62bc4d50706 0xffc4cb8c8f8b02 0x268a648c4d50a16) (w 0x196c32e89a10dde 0x20345648c909927 0x219c4d387251926 0x16a426a87330506)) (q (w 0x325664789ae9923 0x26ea64bc50b07fe 0x196c32e89b90dde 0x9b40e0823c9933) (w 0x297c42387c308ca 0xcb419987a30f4e 0xf6c23c880d051e 0x16342c5811b023e)))) (q (q (q (w 0x21744318ac91072 0x18e42508167192e 0x2204294852d0c6e 0x23a42d484d510d6) (w 0x2da0e0c95d124a 0x46c3cf823d8fae 0x1634147829107f2 0x216c437850d0a16)) (q (w 0x1c9464c81c11586 0x26444748925137e 0x135462b85a91922 0x287c3778a208383) (w 0xb7a136c65b0cba 0xbd460e81d70bd2 0x142c1ce83f91396 0x222442e880f0a12))) (q (q (w 0x1c9413687fb0e2a 0x28940e1828304db 0x24f44ba899d136a 0xe0c26a81c11202) (w 0xffc64789ee8383 0x197462a43338a16 0xccc42e87fb0cb6 0x1c9426b82830b52)) (q (w 0x286450789b31422 0x1bbc50341c18382 0x211e32d865d140a 0xb7c0ed86e51409) (w 0x206c1ce89c705ea 0x1374141884710de 0x266450089ff1362 0x282a0e0c3830382))))) (q (q (q (q (w 0x7042a28c851626 0x22d4552886e8383 0x26dc17d82830e6e 0x2682431c99f145a) (w 0x307651a8b138d42 0x324c433c6a110cd 0x163417b87de98ab 0x216431c89370a5a)) (q (w 0x203443f88b3109a 0x219c4d28c550ff6 0x219e14184d50b52 0x315639b8c6d1169) (w 0x288c62bc1c305f6 0x240449e8975133a 0x219e26a88671923 0x2644649c6a11379))) (q (q (w 0x13544318867192f 0x70c26b8c5490cf 0x283c4d98a1105f6 0x266c47e89711272) (w 0x21ba433c867142e 0xbec39b88b5108e 0x26c450484dd0506 0x219c4cc8a0113fe)) (q (w 0x20da0e0c1c11492 0x25dc00a80110026 0xe741fc8b26906f 0x217440785090a16) (w 0x206c55287fb1112 0x267c33987250386 0x2504517890512f2 0x9b2284c2830706)))) (q (q (q (w 0x25d44ce8a250386 0x14242f88901127a 0x9b6141838309aa 0x31643fd885d0665) (w 0x284439284d70b52 0x32141368a19141e 0x315a136cc5f0506 0x266c47e89711272)) (q (w 0x135c43185f1142e 0x283c26a8c908667 0x292462f8333143a 0x7060e08c5b04da) (w 0x19744f186ef13c9 0x2154260426d8cb6 0x10ec200813b0fd6 0x216453f850b0b1a))) (q (q (w 0x16a43fd880d10ba 0x276c4ef84d713c2 0x2acc430413b8942 0x14b431b86390276) (w 0x16a443588810a52 0x17c44ed854709ae 0x1c944ef89e113ba 0xc4c3a4413b84da)) (q (w 0x2b0c4378a7f10c2 0x277c26b85a90276 0x9b439289e113b6 0x4ec35089e68277) (w 0x7044ca89ad13d2 0x4ee1e183831206 0x7063698acd0ec1 0xcce63985e50bc6)))))) (q (q (q (q (q (w 0x18f21e1c7271565 0x1d0a284c087010a 0x179617985e38af2 0x246c4c78333147d) (w 0x1d2655989d48ce7 0x1f6c3e14847870a 0x218e1a887c290ab 0xbaa433c3331345)) (q (w 0xc4c3a14903819a 0x261c1998a3a9237 0x24da4bbc72b1226 0x25dc53fc2fb0a2e) (w 0x239c43349778cba 0x1974395897712b6 0x219c395867290cf 0x24da339c9470cba))) (q (q (w 0x21bc33d486785f6 0x26a249bc28309ba 0x22cc49b8a4310ce 0x219e14184dd0ff6) (w 0x24de1c483870f99 0x251c339886718f1 0x2912339cc8b192e 0x26fc52089a714fe)) (q (w 0x4ec4a38af30ce6 0x10d209dc6270652 0x1f6c3f446738972 0x1432433c1230172) (w 0x15344f649778b52 0x15244f94a7f8a8e 0xcd253fca7f1406 0x2a964158877173a)))) (q (q (q (w 0x6fe1a881bf0571 0xc2c593c0e305d5 0x12ec0c3862c98ab 0x146a62bcab71546) (w 0x138c4374c598ac2 0x158445b4c5b8cca 0x25143e64c5f89d2 0x261c57c4c7992fa)) (q (w 0x13a4395855d1542 0x1cac57786a313f2 0x2bc45204aa18d42 0x2a8609d8aa10d42) (w 0x1a4c4cb8c571341 0x1cac57789a50d3e 0x2a8609d8aa1134e 0x1e9a199c72b0665))) (q (q (w 0x19843d344e589ca 0x15ac071810c95df 0xbcc4a5818d132e 0x18dc31c80b10886) (w 0x2214286850b0e6e 0x235c46d831f162e 0x17cc3b54c858aaa 0x29c44d28c851917)) (q (w 0x267426b85a90be6 0x1d0a642c9a71332 0x136c3cf4c918ada 0x127c2324c9989b2) (w 0x212c0c7863b08f2 0x19843d180090fe2 0x47c08e83e10cba 0x11e62c6858b0236))))) (q (q (q (q (w 0x135c2d485f30ffa 0x2824488894d1446 0x235c141886d1937 0x236c44288d510b6) (w 0x32743928c9a993b 0x235446d885b110a 0x7e264dc28311ae 0x10c4217862d00f6)) (q (w 0x27e264ec53f0a7a 0x15142b58a7d10be 0xa7414f803b193a 0xc2c17582ef0e42) (w 0x242c26b85a901c6 0x2824489894d130a 0xe241c1832914e2 0x31c242fc76f070e))) (q (q (w 0x217e42f8a230e4a 0x217c2f98a711445 0x221423c485f9936 0x235446d87fd10b6) (w 0x24544a8828311ae 0x11e62f985a909ae 0x15b43a1871b05d5 0xe0c4ea830d01c6)) (q (w 0x17cc23c876f0c56 0x217c5058a251482 0x217e3508c8488f3 0xbec0dfc283037d) (w 0x16ec2db87c09217 0x4ec42f847894fb 0x70c63644799542 0x155439b88b510bf)))) (q (q (q (w 0x135c5388a4305f6 0x26a45228a0d144e 0x11e448c8955131a 0x237223ccaa10276) (w 0x29c409d4c71905e 0x267c5a18479145e 0x135c590447988f2 0xc346484a718b52)) (q (w 0x29c431589ab1643 0x29c62f9892511d2 0x1e7c642c84f0981 0xfe420083ff093e) (w 0x2214285858b0c6e 0x235446d831f10b6 0xa3c2d484d711ae 0xffc4d74c918522))) (q (q (w 0x1d0c18f85690a16 0xcbc2c6830d10ee 0xa244d58c910ede 0x17cc49288e914e2) (w 0x26dc4da85a909ae 0x1c9459d87251362 0x27044c889bf1926 0x4ee09d8aa108f2)) (q (w 0x17415d87b51615 0x2c40ad849705e6 0x157c268851b0e86 0x9441a787250216) (w 0x1741f28776865f 0x148c2ba8497081a 0x1c942e8810b0a3e 0x23aa23cc25109d6)))))))) (q (q (q (q (q (q (q (w 0x17454585a3014a 0x42c5ee847902b6 0x1d8c3af825109d6 0xcda23cc7250ba2) (w 0x1ed408a8b2d18e2 0xd3c4b988e31732 0x1d0e39285d10ec6 0x2ee2259c4b30c81)) (q (w 0x1d0c268832f148e 0x1d7c128847900aa 0xca427585d10ec6 0x702197c7250506) (w 0x70663985d50bae 0x1d0e47d896f16f9 0x1d8c3af8bdb0b3d 0xcbc39287428eef))) (q (q (w 0x263c23c8a0c865f 0x282a197c329065e 0xcbe09d832f15e6 0x42c23cc95b16f9) (w 0x1d0e39585d109d6 0x1744085898716f9 0x1d0c35084eb0e56 0x174635089988217)) (q (w 0x32323a1c18f0c75 0x1a84520410b8216 0x4f419b47b5934e 0x4401d48e38576) (w 0x5f41e548eb802a 0xcbc08587b491f7 0x2d415d410b8276 0x1ff2197c28306a6)))) (q (q (q (w 0x1c945be4a4789aa 0x2a2e473895b14e3 0x11e2550c4d50a59 0x19943fe447991ce) (w 0x320431c4b0b89b2 0x323c5bf4b3b8a12 0x197450a4b7f8e4a 0x2a2e5bf8a8a9773)) (q (w 0xf1a5edc7250e81 0x1d763ae8a730496 0x18da5eec5550e6d 0x1a0453e8c719692) (w 0x253c0c787ef0fe2 0x13641fb850a929f 0x136c059877a87ef 0x1efc53e83f70f4e))) (q (q (w 0x323634087cf14be 0x1db42fe85fb070e 0x22cc55e8ac30ed6 0x1cdc45a8811065e) (w 0x25640e281bd0aaa 0x23aa647c92111ca 0x1b9c374861d0026 0x10b438b86910a76)) (q (w 0x265c648cb790ad6 0x1a4c34f86bd1342 0x1354281899b0d0a 0xaf463684d30e1e) (w 0x22d44458811191e 0x24844d285550e6e 0x25644ad88e511ce 0xf644374c6d8506))))) (q (q (q (q (w 0x22d45618c8c991f 0x28d2646c5550e6e 0x1a5c35e89f91922 0x140c50b86850d46) (w 0xaf4269870f09aa 0x23542c1881310be 0x244c488828311ae 0x32464c2894d130e)) (q (w 0x15ac649c6a313f1 0x14ea64dc0e30a7a 0x28d42168c9f8ad6 0x27e450b84f10d2e) (w 0x1dbc59685ef0d46 0x274a650c1c31922 0x14fc06680e305c2 0x21bc32d8a35085a))) (q (q (w 0x204c44a82bd09fe 0x13fe2a288d711aa 0x17bc29d842d18d1 0x13c44fc84ff0ede) (w 0x32842a28a490aa6 0x13fe0e184fd0506 0x17dc50b84f11935 0x32864e98c9b8bde)) (q (w 0xf1a651c65d1475 0x32843b54ca58616 0xa92648c1c31922 0x328614e829f084a) (w 0x38c653c2eb0a7e 0x154c27889f90616 0x274c64885451492 0x244c27f8383070a)))) (q (q (q (w 0x2fda27fc4fd0652 0x15544a74bf78aaa 0x31b435084fe929f 0x1d745bc44ff9516) (w 0x38c175871b0eee 0x17bc2fb8a1709e2 0x2df23aec9871226 0x244c07182eb0e36)) (q (w 0xffc2874777930e 0x1f8c06a80b30806 0x2de63d787cf1082 0x18dc38d85a718e5) (w 0x28ec5bc84a105d6 0x33432e865b0cbe 0x1354296852910de 0x261c4898777142e))) (q (q (w 0x274c3ae8985129a 0x235c5a9831f11aa 0x27e23bbc8db110a 0x154c27880e3194e) (w 0x244c27e85451492 0x31b43bb876a98db 0xe0c1c483870eba 0x1d764e982830652)) (q (w 0x32462b5842d0a7d 0x13c40718c9318d2 0x32a600888a2994f 0xe641cd849d1039) (w 0x261c4e9877716f2 0x196c18f8985129a 0x1dde46b87fd0cbe 0xbb40f986f111d5)))))) (q (q (q (q (q (w 0x169c639871b15b2 0x135412a806b18f6 0x16ec2db886280d7 0x33c63d83370f4e) (w 0x1ac3bb806902da 0x196c32f8a3b146a 0x14a4066865d0cc2 0xa0c26a852d0ffa)) (q (w 0x261c489891113a6 0x2d4c18f8985129a 0x1dbc46a882911ae 0x1ac6538a1680d7) (w 0x32a2035c9d31936 0x14fc30c84250026 0x27e41cc839b0a7a 0x154c63684f101c6))) (q (q (w 0x1d7403585451492 0xbd417d89d3130e 0xbcc54584fd0652 0x1104296406b89fe) (w 0x266c2fb84d5019f 0x1c6c17580cd01c6 0x1554179838308f2 0x16de34f899688f3)) (q (w 0x13c4071853d0ad6 0x1bc62f785f71336 0x268a3aec0e31921 0x1354437865d0dba) (w 0x2df438c875d1336 0x1a4c34f89a1132e 0x11e4378876f11aa 0x256c47389a51296)))) (q (q (q (w 0xa0c54584ff00d6 0xa7414f88a080d7 0x290c5bf89a888f3 0x286a27fc9a90d42) (w 0x1ac27f46f189aa 0x1f22035c10b0276 0x38c64682ef03aa 0x253c4ea85fb0616)) (q (w 0xe241c283870656 0x25441418bf70706 0x22cc55e89151312 0x6fc19788bd110a) (w 0x155439b88b51022 0x13fe26a8a190e1e 0x80428583fb003d 0x21bc1e381a304d6))) (q (q (w 0x2b0c141834f09fe 0xc2c1c188bb100a 0x1ef4646838513aa 0x297c53e86810f7e) (w 0x2214197894f0bf6 0xe244598abd117a 0x25440e18bf7070e 0x1cdc45a8811037e)) (q (w 0xb1448a89890aaa 0x1cdc45a88110386 0x217c46a401f8aaa 0x1354423876f0347) (w 0x21b450c85f70a8e 0x80648a898912a2 0xe0c1c28b2713a9 0x309c50c426b8e36))))) (q (q (q (q (w 0x290419284d507f7 0x14b227fc9a7003e 0x151c066885f10d6 0x275450c82eb0bee) (w 0x25441c1838504d6 0x9ae38d89151312 0x68e2a381a31659 0xb843b780cd15c5)) (q (w 0xfea3bbc81b11aa 0x80427f826b0346 0xc9448a898912a2 0x7e4d3801f1482) (w 0xe0c17580cd019d 0x33e26a85470bee 0x7d40f9849d11d5 0x20fc20182ed0347))) (q (q (w 0x29f41ff80cd146e 0x14a4296865b0cbe 0x2d4c3fe8bdf0a1e 0x33c59688d7063e) (w 0x28642fb854709aa 0x2acc38d8b5d15b2 0x26241418351056a 0xbcc4c58915122e)) (q (w 0xbec52082f513aa 0xcfa067c9a7003e 0x68c52f42018712 0x197c05987a3146e) (w 0x21bc15f86610cb6 0x334296886b1022 0xe241c382e905d6 0x26244a882830706)))) (q (q (q (w 0x13544c58915122e 0x5b43f481228347 0xcdc05a80b30f4e 0xafc29686610cbe) (w 0x204c5a987fd1052 0x68c59688d711aa 0x70c2fb854709aa 0x1c6c5ae8ad91432)) (q (w 0x275452080cf0e92 0x7c17982f505f6 0x24544a882830b0a 0x136c3d1401f934e) (w 0x7c52240cf89b2 0x7e09d810b00d6 0x25ec4838a711685 0x4ec00f8a2f133e))) (q (q (w 0x1ae2fb8aa0803f 0x1e8a085c6610f49 0x325209dc7bf07ee 0x319c4de87250d46) (w 0x7e00f89bf1322 0x4ee340813b14bd 0x4ec0d1c5fb18e1 0x9ae1858c6c8277)) (q (w 0x25344c289d30276 0xaec0dd80b317ba 0xb1419781bf155e 0xe0c14183550652) (w 0xc7c1c383850712 0x2af44648b171026 0x1eec46688851186 0x1a7451a433f8b72))))))) (q (q (q (q (w 0xa7c15289f90862 0xbac2a1856b053a 0x285c27880e30a7a 0x244c1c185ef0bee) (w 0xbec4e9876b07ef 0x230c55e833f05e6 0xe1419485b90f76 0x13fe10e833887f7)) (q (w 0x1f9c40386650246 0x1efc3e187a70ff6 0x12140dd80b30a02 0x242c162832f0576) (w 0x204441487bb0e9e 0xd5445a88b315ea 0x28a23a4c2fb0506 0x1a6c27889f30eba))) (q (q (w 0x1d2439b8a4d0aae 0x25e44e68a2d05f6 0x16141fd8941120a 0xe1c1c2838909fa) (w 0x10c434c89a087f7 0xa7c2b58873132e 0xbac2a1853d053a 0x17dc4cd84f101c6)) (q (w 0xbcc3b587498bde 0x230c58b8abd0e6e 0x16e42aa87bb1192 0xfec4cf89a51326) (w 0x22fa1fdc3850706 0x1ef646487a59026 0x20162dc87c98f76 0x20fe6138c2113dd)))) (q (q (q (w 0x14b428480310401 0x2cc41f85f709aa 0xa0c0e186a3057e 0x23245a98813070a) (w 0x2af446688850346 0x16e43dd83551186 0x1d1a100c80505e6 0xbcc100883f8a8a)) (q (w 0x71409d4201900a 0x266a423cabd037a 0x211c42fc54716ba 0xb1419782bb0166) (w 0x25641c383890506 0xbfa423c92111ca 0x1ccc0d186811042 0x211c42f892112b2))) (q (w 0x204c55e88850402 0x232446188cd063e 0xe241aa85b90f76 0x1daa100c387070a) (w 0x30844f946038c06 0x267c4e6830d0d46 0x7c1c283fb0402 0x403)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,963876983758012502),(15,77380624410230995486212155),(20,954862087519248530),(22,121510263562434),(23,109962438246537),(27,106663500726409),(28,873787398286360708),(29,873790147803627652),(30,896322989347455108),(32,11953868503918762827842),(34,12080996517),(39,15089778950057228369924),(40,16711917713),(53,103367843486943064869216278),(54,14942214005766452543494),(58,873787398823231620),(59,873794545850138756),(60,932351786366419076),(64,106663500726417),(65,139100771770522),(83,14967087249),(85,140754603180177),(86,837767947586076827),(91,1243022086335799314),(92,1243039678521843730),(96,73752334156245677089636499),(101,1008921229322191048),(103,14499523693536048365572),(106,1252030385236402194),(107,1252047977422446610),(118,963870386419851410),(121,16980353169),(133,1769969080590188548),(157,157163363626951003040284800907196446341156632760316643711094145028),(199,158331889238044),(209,115465402853035462873514063),(211,127243058301481241373081635),(223,11363460092572981370921),(224,77380587606845080606998660),(231,94569275629730),(232,98967590576290),(233,98967590600869),(241,10846928735012546469922),(242,10847144907794660253730),(251,819750800968704162),(252,1035923583082487970),(253,1035927981531652258),(256,348491351259709181028502026079850073645109),(286,1747425244601294866),(309,337597330811771110036556115644056068628565),(310,140200215601210),(338,3935257936545192331395960245731460),(354,11363464597822077575204),(398,140754199945385),(399,3449173),(407,11363577187812761837597),(409,9445872505651926794372),(415,22655773360208494290771755501776260006770565881897),(417,29622150964808873643917362),(480,116560783286356),(481,140754200207543),(499,12654903335411828588576),(502,855787295105949856),(507,2765590522879503330151249660681346437591064617),(513,12027736546106405347394),(518,112163609419970),(519,116561924366530),(520,116561924391109),(528,1148544911928443024),(538,963883583378350274),(539,1035941177416278210),(540,1035945575865442498),(544,23019380830),(549,8191322758109673889942),(572,1144020970262388862),(579,129661279064764051601571908),(601,128657827389637),(608,1513254010252525640),(616,1121517267924459668),(626,119989245278008415965200388),(627,117571356758811707972272146),(637,232760535926521445027263594516),(639,52178243255081260601996607083937808410),(644,1585320401457315857),(650,1153058408234655928),(651,25301082206),(652,73752444949314404689059991),(705,3449189),(713,127008827916433),(731,109962438058024),(744,116559507824724),(753,1153058410180812984),(754,1153058410180812857),(756,3547447),(769,210015244443727),(776,1153061707440644286),(787,1144037465621479638),(789,1720444882952609847),(800,128656686538949),(801,37782326334113491792052265),(804,1099002567986733239),(825,117661167575234),(829,27918327902),(832,14351918195407746891782),(850,3449161),(873,9335119983611806351492),(874,3383607),(888,1144031961552691283),(906,237501088940082),(929,871596833895011706077091971100),(932,36391470498054014850067611146588512296),(938,972895729294246024),(939,11275477095),(940,7969952807730373984392),(942,1040449725517078711),(955,8438017250203577189429330403844146),(957,36573400640615597048528916),(975,14351864145614343290884),(976,1153058410180255847),(977,14499438098204019703812),(978,15532721492456215322665),(979,14647012050793696116740),(980,14794586003383372529668),(981,14942159955973048942596),(982,14794631044877875544068),(983,15089787958356128956422),(984,11275477113),(985,15705358435),(986,138555109474428),(987,1121523313090568337),(988,3547445),(989,1711436584052023349),(990,14056981966559451193385),(991,14315015698961427202052),(992,14499483139698522718212),(993,14610163604140780027908),(994,14794640053176776130566),(995,14942204997467551956996),(996,4612100382032457539625),(997,116561655160916),(998,1582216129875072045039775274549252),(999,14610172612439680614406),(1000,130869835760325128897200163),(1001,123313754401981196552126482),(1002,855787295441494176),(1004,3219733),(1005,3252501),(1007,3357573163482182017047),(1009,3252503),(1010,8191322758108935610527),(1011,3186971),(1014,3350811),(1019,3318049),(1020,233103042428978),(1021,227055728476210),(1022,231453774987314),(1024,3252519),(1026,37782510914145869040623657),(1027,3186987),(1030,235302065684530),(1032,3416373),(1033,3449141),(1034,8053252101),(1035,139104933019832),(1036,12629004730223369785420599748915675140),(1038,9150512897751291920504),(1039,25301082174),(1043,3383611),(1044,3416379),(1047,3547451),(1051,981897980142665818),(1052,3383643),(1054,3187015),(1055,140754199969881),(1057,873800593164091450),(1058,3187019),(1060,262466865186226009009524293660),(1062,3514711),(1066,10219838514597906743300),(1068,3514715),(1069,3416411),(1072,102266795630643),(1074,13909259411126936551492),(1075,27203930129456923431575570),(1076,3449191),(1078,140754200461527),(1079,229254751731762),(1081,873790697559441448),(1082,1035934577795940454),(1084,873797294629208116),(1086,900826588974825544),(1090,3514721),(1091,1053948976305422442),(1093,3416421),(1094,140754468937897),(1095,11400367091519416844310),(1098,3449143),(1099,4605250903259495876668285702101640610031124484),(1100,3416427),(1102,3481963),(1104,1144020968852832382),(1105,1116999371088609400),(1106,1008912980031717472),(1107,1135013769598091388),(1108,873798394140835894),(1109,954869784503271508),(1110,3800452668132514504777),(1111,76473560944007562761732228),(1112,114856217986621778904981612),(1115,999917878962176183),(1116,73751264213560905136619668),(1119,11363757331797856657449),(1120,9150593984536293089332),(1122,13423149193),(1123,7932955736791659724947),(1128,972891882211819689),(1129,73751411801025943231070356),(1137,6369439205351388386427540016087069),(1141,62266099929281262238433412),(1143,1144042956669296749),(1145,1035950524204638402),(1149,9445737372922416595103),(1151,65289927305004255789858948),(1153,855785096552529943),(1157,11363739317399145783337),(1159,1017911384065999011),(1165,1153058410180837559),(1167,139649252049017),(1169,9371954915616207380573),(1171,8265042157314450858024),(1173,1053942376752324662),(1175,126458199482454),(1177,7895963134812050104360),(1179,21103076649220553042591711637287256068),(1181,1004421478052601992),(1183,9150593986731625611357),(1185,11437260581316170539046),(1187,1144037465285902431),(1189,819754099503210553),(1193,12617996334815991488534),(1195,102265856663610),(1211,102762273745469729810300948),(1315,1896069325031907378),(1316,1117015867253227609),(1317,1008923977697927257),(1319,1040440377856123049),(1320,8523413693780588945577),(1321,972895731106496695),(1322,1040455772025462947),(1323,14130642861308324216864),(1324,7969817691493806293128),(1325,1121523315238314129),(1326,3121461),(1327,14462598659850004201478),(1328,1582191371073917402547305542893572),(1329,1008922878186094661),(1330,8523395679932775022793),(1331,210015244214327),(1332,104466155479194),(1333,1541626551262151142884897198227460),(1334,140204444467390),(1335,1062978719374139562),(1337,9335047917222749143172),(1338,12544222869869992517705),(1339,3137877),(1340,15384854804241291034644),(1341,8265042121578645217351),(1342,118780540864369113610452996),(1343,1008922878186037335),(1344,3481957),(1345,846779546229530778),(1346,8191345281055680061587),(1347,12544457057050414456914),(1348,972894629648400520),(1350,199018785882154),(1351,8486466160788374044817),(1352,109414226051216),(1353,3121515),(1354,199019994112074),(1355,8670969634721743126735),(1356,544983937114873861),(1357,16712106200),(1358,11363757331797856657444),(1359,140204713017525),(1360,12617996333166656921622),(1361,1040449725718405270),(1362,38365611197765780921311502653806152128594427559940),(1363,7969898764534040232084),(1364,1040455773166575782),(1365,2039989),(1366,3137879),(1367,1387139475112869893),(1368,15237289861050295271466),(1369,140754200461495),(1370,16980582583),(1371,1040453574143418569),(1372,1711436584387829820),(1373,9408825884121859932310),(1374,3383679),(1375,210564597612600),(1376,4612231013361833705528),(1377,3416405),(1378,106389051208818866430599248),(1379,12544200349672563974212),(1380,3514709),(1381,1040432131384615062),(1382,1139522868595523716),(1383,228706539470904),(1384,169882667384888),(1385,140754200461525),(1386,101166412513416),(1387,136900540416136),(1388,12282380447),(1389,27717001278),(1390,1153024870847946912),(1391,9445746397715736633504),(1392,104465887043734),(1394,140200283381914),(1395,140204444647640),(1396,1153058410180829385),(1397,118211795796118),(1398,17181909173),(1399,14647160687173585387524),(1400,140754200223957),(1401,17181909205),(1402,3416445),(1403,3121529),(1404,139102516281476),(1405,12544348973408136634373),(1406,140754200461481),(1407,1058466323385409690),(1408,1531272257656758277),(1409,102816686727318),(1410,1153025970560901280),(1411,227064117452862),(1412,213307470626844),(1413,1896074272699867186),(1414,136903493492920),(1415,855787295844245658),(1416,1103503968993730710),(1417,126455112474726),(1418,126458064961609),(1419,3449209),(1420,8523395679932774949014),(1421,136905573990569),(1422,9445872510598051537028),(1423,1013430327178879126),(1424,1153058410180829367),(1425,927846537807249552),(1426,187475121897532),(1427,968378385838825650),(1428,1153045214564942032),(1429,23690469470),(1430,1720444883154165822),(1431,14093884482798926389303),(1432,3137917),(1433,140200014946454),(1434,1139541008322789508),(1435,1153060606788083888),(1436,169882935853116),(1437,58487999441028388546270516423594049540),(1438,1153060609204125877),(1439,27717001310),(1440,8080529691030267969683),(1441,136354475016233),(1442,94905288805022433649508378),(1443,1098981125765111972),(1444,210015244394575),(1445,136905573982392),(1446,1121506819476553878),(1447,3383639),(1448,17181909236),(1449,3449175),(1450,14130629347210840129606),(1451,314467903397406381426747187262),(1452,8523224525002509672598),(1453,17181909208),(1454,17181909207),(1455,1013428674756788360),(1456,6789226075724801400982),(1457,73751411801025943633715363),(1458,6789190041979644567688),(1459,6789217066876279218312),(1460,1531290399598616581),(1461,1153025970829459625),(1462,9335151480773329436820),(1463,9445746397715199762592),(1464,140754602934455),(1465,1153024870512320663),(1466,13423149159),(1467,15436677288),(1469,1153060609204125853),(1470,1139544860841345156),(1472,13422960681),(1473,12544222869869724082244),(1474,1153024870512328767),(1475,1040435979809480854),(1476,71637488901824698408632452),(1477,855784546461098150),(1478,9298154426878924521628),(1479,8523224525002375504008),(1480,1040432131049070728),(1481,1153022671489073213),(1482,16643981411),(1483,9445872493555621167236),(1484,999920078253891738),(1485,14228742341),(1486,470968576149796767899684002923542193684484),(1487,108864805675049),(1488,896368328770778159954463834154),(1489,871613154393549479224541831200),(1490,208915598762076),(1491,103366958029716727928602697),(1492,1153025970023956541),(1493,66498668621122410465992799),(1494,9335065932720770252932),(1495,136354543116433),(1496,9335047913924214259844),(1497,3121505),(1498,136905573990583),(1499,136903627808951),(1500,128657222557782),(1501,896321341758038160),(1502,210564866080828),(1503,117571246064808974679588868),(1504,127006882062499),(1505,25569517662),(1506,572025879401316444),(1507,136898929336427),(1508,208915598762044),(1509,1720444882482815007),(1510,1121496923871936657),(1511,210015244525655),(1512,15495828025202067570717),(1513,101166076797049),(1514,1715930838837510186),(1515,1148557009576886460),(1516,579423041849166354041907200154),(1517,140754468937912),(1518,1693419986855043128),(1519,12544200349672563974164),(1520,70730351788226115544768659),(1521,140754468700341),(1522,140204712902839),(1523,127003324817517),(1524,9731817593),(1525,15436226633),(1526,11275477065),(1527,28186763358),(1528,572023679438487608),(1529,11585127268431583174682),(1530,210015244476503),(1532,8523251547150365376681),(1533,140753327743152),(1534,126458065264724),(1535,990912328639307978),(1536,981901272838471763),(1537,1153024871049330845),(1538,136904298922168),(1539,1153060609204248764),(1540,855786745484361789),(1541,140754200305848),(1542,8670825501939333480611),(1543,209465085984824),(1544,140754200305833),(1545,972891882211803305),(1546,1711436585126076507),(1547,1612347497383510054),(1548,855787295844130979),(1549,7416419872882147115156),(1550,136354878259302),(1551,12618469214426132832278),(1552,140754200109240),(1553,1153060609204256955),(1554,8670825501939333480623),(1555,140754200223928),(1556,3121495),(1557,9445737372922148159647),(1558,8043735247984354107476),(1559,93090719474970923953963037),(1560,1720444883153903647),(1561,1711436584051974173),(1562,1711436584387518493),(1563,1153060608666992821),(1564,1067482314773233796),(1565,9445746397716005101728),(1566,963886874597425235),(1567,8228103644170304241823),(1568,7010609527555859161247),(1569,7969898764534040232086),(1570,905324691983769766),(1571,116561655308372),(1572,1153025970829394089),(1573,140754200109225),(1574,9445588753034933149851),(1575,8523251548799699968169),(1576,4686017983609358180408),(1577,139654621102206),(1578,118210252169394),(1579,76775312950217184135258313),(1580,9003002018100078592196),(1581,1878059874593038386),(1582,8043744285420178628660),(1583,122060220833975),(1584,119858042708058),(1585,126458199302230),(1586,117659019452502),(1587,98967321780276),(1588,136354877866025),(1589,12544200349672429731917),(1591,9445854496201554739254),(1594,136354475606112),(1595,136354072313897),(1596,4665206772184756009858194104090628),(1598,252562438029986288850331385860),(1599,38387010757986372278476850),(1600,22971214034791723016781828),(1601,1878054926186668085),(1602,1747441190875791432),(1603,8486326531056171548839),(1604,136353669611561),(1605,210015244525659),(1607,1878046129221296178),(1608,1040449725517078678),(1609,136352864600105),(1611,136351522816052),(1612,14351949740946371952644),(1614,345764107597655605203776659539195229126806),(1615,999917328870744262),(1616,35727079643807514545075630806977110148),(1617,136355146301539),(1618,1153025970829451440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457215,get4 s2457215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26140dd80b30275 0xcbc0df82bb129a 0xa0c1aa8bdd058a 0x230c55e8b171026) (w 0xc7c57d88cd110a 0x4ee2dc87bb1192 0xfee26d80b30a19 0x48a410c1bb019d)) (q (w 0xa0c19782bb0166 0x217e2b688b6908f 0x2d415f486389e2 0x241e56d88c29177) (w 0x203a48ac5b90f76 0x245e0df82371562 0x170442387e70f7d 0xcbc0df87bb066e))) (q (q (w 0x23544098af51052 0x202c10e484791ae 0x1aac0d282370f8e 0x1d3c19a85c10b86) (w 0x1ff457a88290f76 0x1db44a7c8d711aa 0xd545ae8a1109aa 0x31d44bc89050506)) (q (w 0xd54423876c949b 0x211e4bc89050506 0x229414e8ad90025 0x48c35d8091096a) (w 0x1eb45158a6f0fd6 0x1af435582110426 0xcdc19a85c10b86 0x20a432c87bb0e9e)))) (q (q (q (w 0x235c46a87fd15ea 0x2d7450884d50eda 0x95442382f5139a 0x16141418355149a) (w 0x267c4bd8979120a 0x1e9446b409198ea 0x1dba423c76f0427 0x284426a8605129e)) (q (w 0x31d4048806716ba 0x80448a890512f2 0x246141801f06aa 0x1fdc036818f1745) (w 0x1fa2036c38f106a 0x95c19c812315de 0xfec26a828300da 0x2f7c05a8b8307b2))) (q (q (w 0x5a431c406d8a8e 0x1b62a3806d02ea 0x48c2fc81650c71 0xcd40d287a70fd2) (w 0xf6405a806d066e 0x2e0c5ef83fb0ffa 0x2d7450d854709aa 0x201417a82fb1486)) (q (w 0xc7c5a98827110a 0x1eec46488c3119a 0x25544c689a90b72 0xd540488a311232) (w 0x1b62c28283003e 0x2465a4818f0c79 0x1f9c3e287ef0bf6 0x59646b88830fd6))))) (q (q (q (q (w 0x28243e08ad11215 0x17bc2fd8c5f14be 0x297a100c3870712 0x235c44187f10122) (w 0xe3e31a876a8123 0x274a1ecc8d70f76 0x1b2c3e046058d42 0x1eec2de82010122)) (q (w 0xe1c61a83550e9e 0x8061c286050712 0x1eb404a87eb0245 0x181614181bf0576) (w 0x235c3dd838f0401 0xe3e35089108403 0x8043fbc6a11299 0x1a8450b4201871e))) (q (q (w 0x26c29642018402 0x2d3c091809b89c2 0x6fc11b880f0672 0xa0c0b280910f82) (w 0x17dc41583870712 0x6fe46b8bce82cb 0x1a844c242018402 0xe3c3d28200871f)) (q (w 0x2d744ff42018f7a 0x161447c8165106b 0xd543a78c3515e6 0x59646487bb0b7a) (w 0x594485caf31269 0x1aae355821c82cb 0x2d242de8c810c79 0x5924a7c5fb0346)))) (q (q (q (w 0xf0c4b041658f4a 0x5961c2816512da 0x5943d288c907b1 0x317c50b41658402) (w 0xea1ecc5ef0bee 0xa7414f851b07c6 0xbac57582ef0e36 0x12f431e47a581c6)) (q (w 0x1404a84fe949b 0x204c41482bf0172 0x201c3b588d711aa 0x1b2c3d687bf0fba) (w 0x1d3c2de81c31792 0xa0c1aa87bb186a 0xf644c28911070e 0x13fe504838513a6))) (q (q (w 0x13fa403c27b0e19 0x28244e983d91786 0x1b40b282fb070a 0x35429844ff803e) (w 0x18f45d184a109c2 0x1dac46d888514e3 0x24452f818f16a6 0x1b2c3e087e10fe2)) (q (w 0x1eec61a874f0b7a 0x242c1c3838906aa 0x17dc1c2896d11f2 0x1f044a78a5e8123) (w 0x24c270852c9217 0x17dc5e180908127 0xbcc5ae89ff107e 0x24c05c409182ca)))))) (q (q (q (q (q (w 0x1c9c2f2494f857e 0x7c0b284ff0122 0x8e4485409180da 0x30d43a782c50b7a) (w 0x204455e88850f76 0x22d445988bd15ea 0xbaa0b2c3550e6e 0x266c0718aeb1942)) (q (w 0x59427fc9270a9e 0x23944ac83290616 0xe241c1892111ce 0x5961c28993070e) (w 0x17bc2fb8c5f1335 0x1e962b087a48bcb 0x1fc452f818f14e1 0x8e44a747f18fc2))) (q (q (w 0x266c3f887d90f82 0x204c5a988850f4a 0x16f43b588d711b6 0x1eec61a874f0b4e) (w 0x23944ac828306aa 0x1794275892111ce 0x2f0c3ecc9991326 0x17941c383890706)) (q (w 0x13fc4cc83851326 0xe0c194816505e6 0xe144c988e71332 0x2334442863889ff) (w 0x13fc1e189a48fe3 0xe1404889991326 0x2e2048c06d003e 0xa0c48b44ff90aa)))) (q (q (q (w 0x20a4302833690ab 0x1db446b88d51026 0xa0c1aa87bb0b7a 0x2cb441a46058bfa) (w 0x209c47142138426 0x30d446488c31026 0x14b41ee87a6906b 0xafc0b681bb0a62)) (q (w 0x20fc04d80b90246 0x1eb43e187e70fba 0xcdc2de86cb0f7e 0x20a43dd8c350e9e) (w 0x23544098b5315ea 0x27fc2fb8b2d11ae 0x322410982f316ba 0xd5447c896d126a))) (q (q (w 0x23f20ddc5850506 0x17dc302821398be 0x16141c788470bde 0x211e3ed80b887bb) (w 0x1dbc04a85fd10cd 0x209c55e82bb066e 0x219e46488c31026 0x1614141835507ba)) (q (w 0x238e54c88ec87bb 0x1eec30286351222 0x1f0c04a884691f3 0x20a455782bb066e) (w 0x1dbc46b88d51026 0x16f442a838f11f2 0xa0c1aa87bb0e9e 0xd541ee88670b0a))))) (q (q (q (q (w 0x20d21eec5850506 0x181441ac28306aa 0x219c62f897090cf 0x84e2fb85ef0426) (w 0x2054557888f11d9 0x1ddc0588a78902b 0x25844b8855f09a2 0x17dc109881510ce)) (q (w 0x169c399828306aa 0x142427f42138f76 0x2c404a851f0a8a 0x221455782bb066e) (w 0x235446d88131052 0x2154109876f11ae 0x1eec3a785a70b7a 0x1c9c41a828306aa))) (q (q (w 0x161441a83dd0f7a 0x274a109c1bb09d6 0x1c9c2f143d987b2 0x228a27fc3d909a3) (w 0x25405c45e38026 0x1f0c3ed81c3057e 0x8dc2688911130a 0x1eec61a874f0b7a)) (q (w 0xcd457a828306aa 0x23544098829066e 0xbec27f876f11ae 0x6ec10982f305ea) (w 0x26920ddc28306aa 0x18d440f873715e2 0x241c2fb899b0f76 0x2f24033821c8427)))) (q (q (q (w 0x1eb440587eb0246 0x67c04a85bd0f8e 0x1eec19b8335046a 0x2bd441482c50576) (w 0x1dbc46b88d51026 0xa0c1aa88350426 0x252a109c8e512b2 0x14544d242c58bca)) (q (w 0xbcc2fb899b058a 0x145633f82be89a3 0x2e428a45e5812a 0x4c43945158bca) (w 0x1f0c3ed85148bcb 0xcd42de82370a2b 0x1eec61a874f066e 0x23544098af51052))) (q (q (w 0x84c268876f11ae 0x6ec4cc895911ca 0xa0c00f83550122 0x21ea048c06d0b0a) (w 0x28b20ddc5c50f5a 0x273450186a10786 0x204c4154213870a 0x5040a483370576)) (q (w 0x1d3c24288550376 0x241c14183550f76 0x28b2268c979120a 0x84c26882fb15e6) (w 0x7c048899f1406 0x111a048c06d0b0a 0x2832109c4bd082e 0x26a43508a4315e6))))))) (q (q (q (q (q (q (w 0x290a036c06d0122 0xbd417d89d70786 0x105e55e8c8a8123 0x1eec2aa88c31446) (w 0xe1c1c485b90276 0x16ac3e4413b9912 0x12f64028a01088f 0x17cc3dd8b310edd)) (q (w 0x111c63b44d18b56 0x1a040a18b08888f 0x50e28481a30c72 0x233c3dd85ab18dd) (w 0x111c39388bf0f72 0x1dba223c4bd070a 0x1ee455e88cf0c0a 0x24044ba88bf101e))) (q (q (w 0x7c223883509a2 0x16bc3e4444780da 0x12f41e18a02897b 0x28741c289cd1686) (w 0x1dbc2c387ba897b 0x209c55e88cf066e 0x12f445f880f0f72 0x7c1aa8447143a)) (q (w 0x1eea223c06d0506 0x161e2f984bd9786 0x17164cf899d0b56 0x111e036801f088e) (w 0x161e511893f0b0d 0x2c42302c5b91859 0x251c590856d01c6 0x1c6c59347bd8bde)))) (q (q (q (w 0x272c3de876a8fb7 0x18dc23f8848902b 0x205240fc50b0c72 0x1eec4618abd1916) (w 0xa9240ac5870c0a 0xbac14e829f193a 0xa9627480e305de 0x205427f893f0979)) (q (w 0xbd417d801f00da 0x272a424c44705e6 0x16ac25e48558786 0x205427f884910aa) (w 0xbd4179806d003e 0x12f227fc44705f6 0xf0c3de8a030b5e 0x13fc50e89cd145a))) (q (q (w 0xbec17a806d003e 0x1b400f85c5088e 0x207c333879e8787 0x18dc0c7849f0fde) (w 0x286a223c3e10c72 0x15142a3891b0fb6 0x46c08f811d088e 0x290c3de858b0b1a)) (q (w 0xbd417d87fd13ae 0xa0c40284d705e6 0x289c4aa89191462 0x230c41c88c9063e) (w 0x248c3dd88cd110a 0x26a449187c889ff 0x13fc048ca0d0122 0x111a27fc9a90706))))) (q (q (q (q (w 0x290c3de858b107e 0xbd417d87fd13ae 0xa0c40284d705e6 0x289c4aa89191462) (w 0x230c41c88c9063e 0x248c3dd88cd110a 0x46c08f811d0122 0x230c41384ff066e)) (q (w 0x26a451389230f76 0xd54141806d0786 0x1b243e0406d803e 0x23a41c4838714be) (w 0xd643b6895d124a 0x1d443a681a306ae 0x22f457a8abd110a 0x2f742aa88b51166))) (q (q (w 0x2f3a048c9b70b72 0x18e443f83c3957a 0x2d744d985f70a8e 0xd3c1e4818d0b72) (w 0xc341c185b90ea2 0x26ca223c3851356 0x230c55e8b5d179e 0x59c0c74447888e)) (q (w 0x18e424187ad0fea 0x2d4c4428b830a5a 0x2cb446b88db063e 0x2d744d985f709aa) (w 0x1d34223895d11d2 0x16e43a8835906ae 0x21e227fc325107e 0x257c00880150026)))) (q (q (q (w 0x24427f89bc8b8b 0xa243bb44ff936e 0x13c4431856d1356 0x2cb43b789b30bde) (w 0x13fc4618af5157a 0x26dc04889bd088e 0x13fe24480ca8123 0x1dbc4d985ef10c5)) (q (w 0x1f0441147bd965a 0xd5c1ac82fd0d92 0x235457a87510e9a 0x23a416a84470f7a) (w 0xbf64de85b912ba 0xbcc5968c271365 0xbf44d58385137a 0x111e04889b718ce))) (q (q (w 0x18e424180d31901 0x151c26a8b830a5a 0xd6461389b30bee 0x22143a8874d06ae) (w 0x236c18f8b5315ea 0x26ac22388d711aa 0x16e44ae88e905fa 0x26f404882f3136e)) (q (w 0x322c4db409198ce 0x127c3a142fd936a 0x1fd41f086a908ca 0x13c3d687fd1096) (w 0x11f41ac811d065a 0x1d442c6858b0476 0x2bd442d88851162 0xbf446b88d511b6)))))) (q (q (q (q (q (w 0x2444da85f309ae 0x23a44db83290b72 0x1b2c3a7409192ba 0xd5c24087cc85fb) (w 0x1d443a686370346 0xf863b783870712 0x297a223c06d192d 0xcd224fc389070e)) (q (w 0x1d0e1ab874f046e 0x2444d88af3088d 0x7e036801f1382 0x9aa036c7931481) (w 0xc2c3a440918aaa 0x9ae1c289930706 0x1422223c353185d 0x267a3a4c8bd110a))) (q (q (w 0xa0c22347bd8d42 0x1d263a48736888f 0x1f160c787c50fe9 0x168a152c5610549) (w 0x1e4c00f47db8306 0x201635089a68feb 0x1b600f806d0fea 0x1c8a3fac11b0b19)) (q (w 0x1fd240ac29d0ce2 0xa7c39145ad8b5a 0x8041ee47f589f2 0x13f4100883509fa) (w 0x4ec19f820087bb 0x2f7457b87ba8277 0x5943b642018b72 0x1b435082011332)))) (q (q (q (w 0x2a7433f874e82cb 0x235c46a881315ea 0x596036835502ca 0x63c026869f0981) (w 0x18e434087ef109e 0xe1c1c481a30c6e 0xb143b542018ede 0x24cc3ec433f85f6)) (q (w 0xe0c1c483870f4a 0x169c27584fd11ce 0x145419b47d98f76 0x1d3c2de87d90e86) (w 0x2bd441487bb186a 0xcfc46b88d51026 0x252c17983550506 0xbec472895905ee))) (q (q (w 0x153c100433f89fa 0xa9455e88851336 0x1eec1c188c3119a 0xcfc4ce85ab09a2) (w 0xbcc0368329058a 0x248447389591296 0x1db2152c16505f6 0x8042f9899d04d6)) (q (w 0x230c4668abd110a 0x26642dc85550f76 0xbec4ac8921054a 0x5963de806d02ca) (w 0x26941ee893f0f91 0x24545044201945a 0x28b44d282010276 0x28b41ec876a8277))))) (q (q (q (q (w 0x2694036813b05ea 0x264423420182ca 0x1b2c15f886f0f86 0x244414181c3172a) (w 0x235c40984fd130a 0x16f41aa874f186a 0x235457a87bb145a 0x59403689a50402)) (q (w 0x1434410849e8403 0x2440a181a3057e 0xe0c1c4838707ee 0x244451682830652) (w 0xd543b68985129a 0x2af44648813063e 0x1eec46688851186 0x28242c38a2d0b72))) (q (q (w 0xbcc17a89d30402 0x5944d28a2d0276 0x1f6c2ce406d80da 0x7c3cc806c8123) (w 0x15e43938bb480db 0x50e1928b0c8277 0x1d120b2c4d50a51 0xc94100c7270af2)) (q (w 0x1eec5d9863684d7 0xb1626f8528854b 0xcfe27484eb128d 0x1aaa1eeca5d0575) (w 0x105416241a5834a 0x105626b850a87ef 0x290a24fc7f10f75 0x1b44d486a10f32)))) (q (q (q (w 0x17cc4da4515803e 0x145628a8c968b0f 0x122e1f2848b0819 0x14b2355c1db1285) (w 0xd643a840d581aa 0x1a8c4c843598b7e 0x7c3cc85148e87 0x14562b18a64803f)) (q (w 0x1f2614183531175 0x14ea3ecc04f10ad 0x23c32a47db8e32 0x13a428f481f8116) (w 0x23c05386569043 0xf22053c81f0116 0x1ff240fc19b0616 0x20fe46b88358cba))) (q (q (w 0x2662423c79b16b5 0x1e3439f484989aa 0x19423c6c57f0e4a 0x2b2440648558336) (w 0x2cc28280d490af 0x169c3dd40d589aa 0x218e1868c048a0b 0x14ba3cdc79b15e5)) (q (w 0x8d410e48678806 0x135c2c64235833e 0x21ee266865690f3 0x195c08984cf005d) (w 0x9241c0815f02b6 0xbe0cd830b079a 0x1e4440fc81f13a5 0x13340cd8656911f)))))))) (q (q (q (q (q (q (q (w 0x1e444478acd0bbe 0x1a8448989871482 0x223e1c28383003e 0x228e350857d1925) (w 0x218a447c01f111e 0x1e344ea88b18afe 0x223e1c2801f111e 0xe141c186a1103d)) (q (w 0x1daa40fc01f0f3a 0xbc4e948bb8c02 0xe141c180a70d42 0x223c3a5881f0f3a) (w 0xe2017c01f0652 0xba40fc013002a 0x1152017c01f1146 0xc44105488f8086))) (q (q (w 0x96417148a383e2 0x19b444348cf85c2 0xa1443748ed8cd6 0xd6c17e48f98cc2) (w 0x20660de881885fb 0x16940af848d00b9 0x229248ac7190b3e 0x245e4bd80130022)) (q (w 0x10248cc71b1845 0x90c1a6404188f6 0x54c1a5491b868e 0x249e34b89a89247) (w 0x1c52499c3e30871 0x15c36d493f8bd2 0x156c410494f80b2 0x257e3fd88c29043)))) (q (q (q (w 0x299620083f914d5 0x1cfa535c39714d9 0x19843cf4a6d8afe 0x1ba40fb4a718cbe) (w 0x9f41074a798d22 0x6240c183489517 0x9c0158a8a9533 0x21bc33b850a804f)) (q (w 0x1a84439402b9586 0x2bd4015874c8cef 0x2ac61c5876c9517 0xbba0e2c1c50571) (w 0x14f2568c1ed0732 0x51c5ef4adb8ad6 0x1fec4594ae38296 0x169435c834c95d7))) (q (q (w 0x20c41af46b9825e 0x34c29648318f5a 0x2bee57b8bdc95df 0x211a231c3d508c5) (w 0x196c1a148478afe 0x2c362a587369613 0x9a588c79316d5 0x13ac2914b218642)) (q (w 0x2d6e33a82bc9687 0xe3417081730edd 0x2c590867682e7 0x1d1a005c00f001a) (w 0xc942c0800d8f32 0x1a8c01388e6801f 0x244c192800f11ee 0xc945ed400b8016))))) (q (q (q (q (w 0xfe43d340278f1e 0x239e2ab87368cef 0xd3247bc7790ee9 0x16e43dd49138452) (w 0x135c2d7850c9643 0x2de62d7875096d7 0x128e31f84a30981 0x2dfe14684db10dd)) (q (w 0x2c7e0718567163d 0x2e8e18580e31605 0x5a60b4816b0edd 0x205a0b5c4d50a5d) (w 0x17c429648178e4a 0x17fc3b74bb389ba 0x13742ff852c97b7 0x2fde13381f897bb))) (q (q (w 0x14a2602c4370a85 0x1064613c4dd0be2 0x30be37f8652985b 0xbba62fc17f0269) (w 0x31be1ce8c6d8612 0x31c60de82850579 0x31ce1848391189d 0x206620083f91031)) (q (w 0xec263ac5f70c6d 0x5643b14c7b852a 0x8b2644c72d06ee 0x1e443af4c8d8482) (w 0x54c1a44c938bb6 0x2c3694c9582be 0x176005805c8da7 0x2df2539c00b14e5)))) (q (q (q (w 0x2c5664b7d8016 0x2be60058af8959b 0x2e2259ac00b1669 0x2c5cb4b898016) (w 0x30e60058c38972f 0x2ec25d6c00b1759 0x2c4574bb18016 0x2c760058b1c915f)) (q (w 0x23fa01ec00b0079 0x2c01d48ff8016 0x1e600580788077 0x1d201cc00b0071) (w 0x2c03b40758016 0x23ae00588ea80ef 0x1e920e0c00b0381 0x2c19947a58016))) (q (q (w 0x207e005881e8667 0xb12005c00b1229 0x22410442c587a6 0x1aac4ee4915811a) (w 0xa0458446ab9426 0x133c3ce86569613 0x31c39782cc992f 0xb4c38d82c89937)) (q (w 0x1e4c13e870c8593 0x4400a88a885a7 0x1dd2454c9630026 0x32863128c9d8742) (w 0x1d8c3af83711669 0x2cd41b78760994f 0x329e65385e1175a 0x1392654c2951935)))))) (q (q (q (q (q (w 0x57c02e44e389c6 0x19e443744e58932 0xda41b5805c9957 0x32b611586ba86d3) (w 0x1d02657c2950689 0x24cc22c4cb18622 0x31c28f493388ae 0x193c4bd4cb38e5e)) (q (w 0x23c04585ef0bee 0xc740e88914996b 0xfa4206491580a6 0x32de38b873e881b) (w 0x2025d5c71d1755 0x11c42cf86710152 0x17cc5d583ef106e 0x25cc4bd853b0a7a))) (q (q (w 0x1542f78cb50c9e 0x22c038806f00e6 0x103a5d5c71d011e 0x2f1c5e24cb587d2) (w 0x2fac4c586691306 0x25ec4b585b91756 0x1e5c22c898b131e 0x13f465a878b0efe)) (q (w 0x144047808900aa 0x19c437d4bab996e 0x1c403980bf0102 0xfa465b877f0a3e) (w 0x1445d5896f0a36 0x164a040c7170e3a 0x25bc28f8081017e 0x1c7438b80511756)))) (q (q (q (w 0x2a3c1f7845280a3 0x245439e820c8103 0x1a343458b9f12b6 0x14404680890cda) (w 0x25ac2b4808087d3 0x32d41f4897f0d2a 0x144047808900aa 0x1a541f4897e8103)) (q (w 0x2042ba896b081a 0x1302028c05100aa 0x1f64260405590a2 0x23e18482ea8103) (w 0x834104831503a1 0x25fc4ad866d0d1a 0x22402986930d42 0x1460288987011a))) (q (q (w 0x10e2104c1310695 0x1e4c5f143e987de 0x10365f3897e87df 0x180a260c4f91509) (w 0xc245fc4575957a 0xbac64382ee8b27 0x1a362e187508c07 0x2eba053c79d014d)) (q (w 0x14b2053c0a70afe 0x17fc5d3417182e2 0xfac21b473d89ba 0x8340d481d08fb3) (w 0x6a41064851841e 0x24560468089041e 0x1aa542c1a9039d 0x1edc4ad406b8a8e))))) (q (q (q (q (w 0x25ac34a86a312fe 0x1ca418387450ad2 0x25fc1818b8e860f 0x261c350869312b6) (w 0xc1e0468089060e 0x256c4bf8a5112d5 0x14435086930d3e 0x296c5c0895a951f)) (q (w 0x1ede54789870f6e 0x2f3448ac91503a1 0x25fc34b895b0622 0xc1c54789870f6e) (w 0x17ec526430780a6 0x14a4614874c8f6f 0x29362fb84d50b72 0x25ca547c5b90e99))) (q (q (w 0x2ef43b64307860e 0xf3c1c1834f1703 0x2e7e046808b079a 0x1e645cf83230ead) (w 0x2e7e053897b0b72 0x262c3c787250f41 0xc8c10747a1973e 0x1a140dc86a312b6)) (q (w 0x154c1ff850b0e1e 0x29c4bd808d0112 0x296c5e78972811b 0xc7c55e808d12d6) (w 0x1d3446488c30b06 0x9c4c58be70b72 0x29c4bd87a112fe 0x1e863938a9a811b)))) (q (q (q (w 0x25ce046814312dd 0x25ac3938afd17d9 0x1e64046896f12e6 0x25ce40782b8811b) (w 0x31ea079c0f307dd 0x296e038806f0526 0xc1a4b3ca6712cd 0x25ec4b38963179e)) (q (w 0xe0c3b64307814e 0x258c3ea87b092c7 0x261c045830706c2 0x10343a64307811a) (w 0xc1c46a8af50d26 0x261c053897b0b72 0xc1e079898b011a 0x2344c386930819))) (q (q (w 0x2242a28a88881b 0x10343a647b18116 0x103657a80f31316 0x261c34986dd12fd) (w 0x296c3914967811a 0xd3c350895b0faa 0x22c4b389831792 0x2344c3876900a2)) (q (w 0x20dc2758af50e5e 0x29c4bd840d0b56 0x1c403980f31316 0x146183896f00de) (w 0xbcc06385770225 0x22d434f873712d6 0xc1c4b787b100a2 0x2344c3808b0112))))))) (q (q (q (q (q (q (w 0xc8448a8bd280a3 0x261c02986a112b6 0xb8a028c051011a 0x6c20740538502) (w 0x144055898e80df 0x15dc0638aa680e3 0x7a417440738636 0x22e2788aba8113)) (q (w 0x2364c3805117d1 0x29e396836d0ecd 0x232055c1ab039d 0x1b944bf8757111a) (w 0x1dfc0388051131e 0x146028898f011a 0x7da038c78315e5 0xd543a7408d8362))) (q (q (w 0x31c18d82ce81e7 0x16e457d874c860f 0x38c18586028637 0x38c18282ec881b) (w 0x2ab459643058526 0xe9c17447578a62 0x16ac31b47b18536 0x16e45c148378be6)) (q (w 0x24561c28942911b 0x23aa4adc3670ec5 0x14459148eb8026 0x26940f88a3492cf) (w 0x4400a887492d7 0x11624b7c0510026 0x113a255c4550956 0x19a4476497b87e6)))) (q (q (q (w 0x25fe0d58c8c91db 0x6923ecc4b10fb1 0xf5402041a5846e 0x8de1848ad08083) (w 0x31f2338c6711959 0x153410943db87b6 0x1e9627487a48427 0x1f124c1c90918f1)) (q (w 0x1da403647c5810a 0x2066011881880db 0x231a017c1fd005d 0xa9c03648c7853e) (w 0xbe153802e80db 0x28524c3c1150699 0x23aa4c5c6bf0dbe 0x3ac29e48eb80a2))) (q (q (w 0x296e13388ea931f 0x1152544c043041d 0x12e43ed4a9b87e6 0x1ce631187750e72) (w 0x23fc40f873b05d9 0x259c00980150022 0x1c6c38c83af075a 0x61454843ad80a2)) (q (w 0x115c248840e9577 0x2bee21c8ad188aa 0xc44591c697134d 0x1c9451b871b05d2) (w 0x5400888a6973f 0x1bb45d5c0510026 0x1e043ba86150c2e 0xe7c5d54baf8e4a))))) (q (q (q (q (w 0x2f1e39286150312 0x133c5e6c69513f5 0x1c940bd857f0caa 0x2eaa5e3c781178e) (w 0x2ebc1348bc70dd6 0x2eaa5d7c725146e 0x1c943ba87390c4a 0x2f4e1d08baa978f)) (q (w 0x2f9e39282690dd6 0x2fa61a783250791 0xc441a681af03f1 0x27a45cf82eb17d7) (w 0x1c6c140828313aa 0x60c0c38729137e 0x4325cfc7251756 0x20642c082b905e6))) (q (q (w 0x2e0c1fd80b1016a 0x20343dc8ac917be 0x27ec5f48b9f0e2a 0x151c51285a9115a) (w 0x61c0be862109aa 0x17bc5e38bab1432 0x2f9c3ba84bb0dda 0x1ca44df87271416)) (q (w 0x28dc32d898912a2 0x20663928baf145e 0x17b25cfc0e10a79 0x16942ce8153092a) (w 0x1dfc40c4b9b9736 0x1124226849a9033 0x280c2d78a1c8893 0x4440f444d8c0a)))) (q (q (q (w 0x2a4099449b80a2 0x2ebe02b85ec8c0b 0x16942ce81530265 0x257c3a64bc78e32) (w 0x2b125f4c4d517cf 0x10b43ed4ac58a8e 0x30a6246847097db 0x31e64d682891355)) (q (w 0x171263dc5a51369 0x9a439486eb0742 0x341db865498fb 0x1a544d743b78af6) (w 0x12bc4dc83b7190f 0x16bc63d4c8d8dce 0x217454a850b08b6 0x19743fc87fb113a))) (q (q (w 0x26fc39389b10e32 0x26e263dc7290e4a 0x26ec36e8cad8d2a 0x13542a483ff18f6) (w 0x31ee39387291362 0x31ec4d784cf076d 0xe544d589ad0512 0x32342e281810736)) (q (w 0x321dbc72904d2 0x32362bd8c7b864a 0x32b265ac6e91959 0x32d42e28cb78dce) (w 0x26bc2bf8655032a 0x1d0a65ac729191a 0x17140ca83cd0646 0x1ca464689af0dd2)))))) (q (q (q (q (q (w 0x32dc65a8707195a 0x1ca464689af076e 0x26443cb8c4a876f 0x1d0e34a8697135e) (w 0x26e24c3c9871359 0x32d639487438e86 0x12ec30b86f90b89 0x32e636e89ba996f)) (q (w 0x1ba42e24cbb974a 0x32ec2d789b50c1a 0x27043b588d515ea 0x26fc25d8cb5196e) (w 0x1c9c39489b10e4a 0xe7c2e24cb58bde 0x32ee65a89b6996f 0x2e92526c5471499))) (q (q (w 0x16e465d4cbd9786 0x1c944df87271362 0x261c43c4cbb8e52 0x249438d8839112e) (w 0x1afc32e895d11d2 0x32ec2f78725137e 0x1c9c39489b109ae 0x21bc46a8770930f)) (q (w 0x1c9465e89be997f 0x270465d85ef0e52 0x1ba43a14cc18e52 0xb6c5f347438e52) (w 0x1a5c0d081e3019e 0x1f6c4008413182e 0x17ec2b48a5f0f9e 0x1db465e89af02ea)))) (q (q (q (w 0x2f3c4dc89b30d2a 0x23a449286e90d62 0x954660865d12ba 0x232c44e88c910d2) (w 0x16e43a688c3157a 0x1c9c4d88743136e 0x1c944df86bf1382 0x7ac10541a18e52)) (q (w 0x1c642b6853c85b7 0x169422d8a948e87 0x26d42e2874302fe 0x142c4d984d70dce) (w 0x232c18f889d1706 0x16e43a685531192 0x1c944df86bf0e32 0x26bc1ff81a11982))) (q (q (w 0x1d0e39487271362 0x1b9c2b28b9f0b89 0x1ca40d08cc10e32 0x2a545498ba4982f) (w 0x16942cf845b0b4e 0xedc4d94a938e32 0x1ca43cb8cc1182e 0x32b43948743136e)) (q (w 0x161a1dbc729135e 0x26c42dc8cbd1526 0x270439289bf0e4e 0x1f6c21485c502fe) (w 0x15a429e87290342 0x161e38c8cc1076e 0x161c4db879715bd 0x1f6c21485c502f2))))) (q (q (q (q (w 0x1ca438c85690a7a 0x5e61db81a11982 0x32f20d0cc8d076d 0x26dc1dbc5b90bee) (w 0x27040bc89b30342 0x1c944df87271362 0x31f43ba41798e52 0x2e920d0c1790efe)) (q (w 0x84435845878fe2 0x232c461889d130e 0x1c944df86bf0cba 0x171431089b50ee6) (w 0x6840bc84bb0dda 0x18844da8c150e52 0x1afc25d86ed0b8a 0x32d44db8725137e))) (q (q (w 0x5e639481790342 0xbaa0d0c1ed1715 0x1d0e38d81870312 0x9f43b9c01f1359) (w 0x1d441a783cb068e 0x27043b588d515ea 0x17bc38d86df0f32 0x5f40c48cb51976)) (q (w 0x26ec37185c50306 0x12ec39289bf02f2 0xc343a147f18e52 0x2a4e06c8074930f) (w 0x1ae638d87190d71 0x13fa56fc8d514cd 0x321c4dc44a98952 0x3842e244ff8e52)))) (q (q (q (w 0x1ca40bc89bb0dc6 0x1f6c21487190a7a 0x1d3260bc7f10ad2 0x305c27f4c7d920e) (w 0x305e3948cac89ff 0x1b8c37081930b89 0x26bc2bd84cf0caa 0x26ec4db8797182e)) (q (w 0x1fc639487f102f2 0x51c20f86cb0101 0x1d343a88c750802 0x22145638bdf0a52) (w 0x236c18f8b5315ea 0x151c26a88d711aa 0x2062dc85f7115a 0x26cc3f88c17979e))) (q (q (w 0x1c9c4d889b909fe 0x1b7c4e0895d11d2 0x1c944df81791376 0x5e465c44ff8e52) (w 0x1d20bcc72909fe 0x1a7c4d740e781ce 0x1fc634989b889ff 0x32da643c27b079d)) (q (w 0x66c32a4cad8742 0x32de214853a996b 0x193a65cc5af0e99 0x1812327c6510e12) (w 0xc8c006460582fe 0x1c260bc8b1a801b 0x4c00880151085 0x98c116484380a2))))))))) (q (q (q (q (q (q (q (q (w 0x173c2d1422d8d76 0x33062a68ba69977 0x1442ec85dd00b9 0x103c02d81d08bbb) (w 0x29e2661c019002e 0x62461f4cc58e3e 0x331e0a98604987f 0x1441768abb0d21)) (q (w 0x14400a85e49577 0x30be37e8c2e8bcb 0x3326335866d10e5 0x234a665c5b91749) (w 0xda2469c0c3062e 0x76c514436980a2 0x296c17841db939a 0x187c310881c999b))) (q (q (w 0x542f1481d80a2 0xc3c59345e380a2 0x334612681d0999f 0x334e27485610a41) (w 0x1442e985cf00b9 0x13545758b0c99ab 0x20c611d883099af 0x172369c0510da5)) (q (w 0x144548405d80a2 0x108602884209523 0x2df2539c05114e5 0x1445664b7d80a2) (w 0x2be60288af8959b 0x2e2259ac0511669 0x1445cb4b8980a2 0x30e60288c38972f)))) (q (q (q (w 0x2eea5d6c0511759 0x1445d84bbb80a2 0x22be02888ae9763 0x4200ac0510029) (w 0x144009401180a2 0x70602881c08027 0x207a199c0510665 0x144005481f80a2)) (q (w 0x329e0288ca68017 0x2c4a028c05109c9 0xd8465444e58d26 0x6a45a34b1385e6) (w 0xe441744b4785e6 0x1c8438c8b471953 0x13a427784ed003a 0x7a46544b4785e6))) (q (q (w 0x2d1c4d982fb1336 0x13bc276801d0e42 0x26ca5a3c2f309d2 0x2d1c4e482f71626) (w 0x37c24d4b1389d2 0x1c8438e890f168f 0xd340a88c5e99b3 0x2e1c66c81ab068a)) (q (w 0x2f0425c84eb0e42 0x13b400e86931426 0x2f045dd84e909de 0x284c27784ed003a) (w 0x2a425ddc4e90d26 0x284c38e8691072a 0x319262fc4e90d26 0x13bc276801d03d6))))) (q (q (q (q (w 0x336627486931426 0xd3c14087fb12e5 0x6ac0e483451366 0x1afc5ea49738372) (w 0x11625eac65d1792 0x17422487030816 0xdc459a8bb10ebe 0x1c641a78bd51432)) (q (w 0x13b427484b9086a 0x102c2658c128893 0x11241a3812500ba 0x25cc0db82110442) (w 0x4c50a84750cba 0x1a844cd86e90dba 0x1a4462f84b9086a 0x272439b854519b2))) (q (q (w 0x1c743498a131776 0x74275872109a6 0x2c4c27484ef09da 0x28643c88ca6824b) (w 0x1ac43b586bf067e 0x285432e82110e32 0x13bc276801d0456 0x22d444c876909d2)) (q (w 0x112609288b3157a 0x2ec423ac77912b5 0x13b400e82210e32 0x13a42248a1b09de) (w 0x286435f86b08893 0x8ac50a865d0892 0x13bc276801d0422 0x49445a889909d2)))) (q (q (q (w 0x1d3c1d58c088893 0x1bac376898b0026 0x13bc276801d0e42 0x49445a8af509d2) (w 0xdbc5d849738892 0x28643bc8475172e 0x11d6274871912e6 0x2f2450a86dd125d)) (q (w 0xd3c4b1834492e7 0x1c8457c8a1912e6 0x22cc55e88b515ea 0x11d450d8449024a) (w 0x11743e6412589d2 0xdc41b7805c8893 0xd941b1805c86df 0x1a4c3728a1286e3))) (q (q (w 0x20fc533447589d2 0x4944ee84d30512 0x1b7450a84751436 0x49627486931426) (w 0x1a844cd839b1715 0x336437380130e42 0x743498a130dd2 0x4944e484ef09da)) (q (w 0x19cc348412589d2 0x8c6121823088eb 0x2e2c06f8421149d 0x10860f8839d18de) (w 0x1674094846b00b9 0xdcc02e46738b3e 0x16bc2c7483f86ea 0x25ce0f882ec8b1f)))))) (q (q (q (q (q (w 0x126a4c5c0c30599 0x2c0a589c6ed0dd6 0x13541a14b8b8616 0x18ee595863a972f) (w 0x2ec6190819b0219 0x4425ddc1cf0591 0x1cb45b64c09918a 0x1bdc37c849a96db)) (q (w 0x317e57a8c149827 0x31be336866b0071 0x5400880130039 0x10cc008803c994f) (w 0xc0c5fc4cd98862 0x11bc1164cdb8526 0x1b9c374849a99bb 0xe6424d82ec99bf))) (q (q (w 0xe6c4b382930602 0x338e55d859299c3 0x338a672cacd0ec9 0xd1a673c1f10612) (w 0xc244b94ce98722 0x3ac1cd82f099d7 0x33b6374801281d7 0x296c3484cef8dce)) (q (w 0x33ce218803c99e3 0x293a67ac0df05dd 0x157465b4cf7884e 0x33e63f38120996f) (w 0x8ba2dbc6a10b6d 0xa6c1a68c3f0486 0x31c6694cfb8306 0x7341644cd38e5e)))) (q (q (q (w 0x33fe2b08cb299fb 0x14a2148c2910ff5 0x340626e85f10a9e 0x20fa5b7c4cf16dd) (w 0x72416d4d03892a 0x17441f898a85b7 0x142c26b8a0e9317 0x1b8c24d4d05958e)) (q (w 0x1b6461b4d078dc2 0xe446524d0986fa 0xf32652ca7306f2 0x125432b4d0b8732) (w 0x1e7443d4d0d8922 0x32d63ce8cb490f7 0x343e02c805b0701 0x34460bf80a901d9))) (q (q (w 0x28b2689c23b0f99 0x283268aca170bee 0x345e50d8a31111a 0x284a68cc66d0e45) (w 0x28ba68dca290bee 0x34765228a190bee 0x326a591cb23146d 0x13544ed4c9b862e)) (q (w 0xc041654d1f93ba 0x76e0ed899e9a43 0x43c08881550051 0x2d161418b4482ab) (w 0x27e450b854d1459 0x53c0994d239496 0x6240c085a0829f 0x349e34b89989a4b))))) (q (q (q (q (w 0x34a61d483ab0025 0x34ae4fb8557140d 0x34b64fe86951471 0x22e2052c0a5029d) (w 0xa4c5b6414f8602 0x34c62a98a109a5f 0x34ce4eb82f71381 0xf9632083e500f1)) (q (w 0x279c4de8283066d 0x2724355899a9a6b 0x15442a589ec8d57 0x34e62b6853a9a6f) (w 0xf9626083e50b39 0x1f40c086410b49 0x28bc2a78a189a77 0x34fe03f83b09a7b))) (q (q (w 0x53a6a0c83f0599 0x1f469f414f8526 0x5740af82d09a7f 0xa5c14c88fe85a3) (w 0x282c26a8a1891ff 0x17362e6805c9a87 0x34ea6a2c1850935 0x89435d4d3b8312)) (q (w 0x35262e3802c9a8f 0x26926a5c0110265 0x274a6a6c9f90d46 0x23ac1784d4f870a) (w 0x31e240fc011103e 0x2e9c4fd486190c2 0xe263cca19146e 0xd5419c4d5181b6)))) (q (q (q (w 0x35560ca8c969aa7 0x207a6abc4b50c81 0x1a4c51b481f8342 0x4b609680749ab3) (w 0x1aea6adc0f31379 0x16e45144d5d84c6 0x28e05180389abf 0x27fa6b0c28913a5)) (q (w 0x25e26b1ca110b72 0x33044f64d658a12 0x330650289ff1406 0x23a2626c1511899) (w 0x358c3dd4aaf955e 0x49c02e4d6793ba 0xcdc12b821c9ad3 0x9241c0421d8672))) (q (q (w 0x35ae137825284af 0x28325ffc46d17fd 0x345452146f18de2 0x35b612181b69a2b) (w 0x27a44f085b913b5 0x2a605480389adf 0x2b1a6b8c0f31371 0xc4c1754d739586)) (q (w 0x357e6af8a369aeb 0x28126b1cd631431 0x34c44ff4d779abe 0xba253fca7f13de) (w 0x1ac50941f583ea 0x35e62dc8a069a63 0x35ee14a83611935 0x2ca26bec22b0699))))))) (q (q (q (q (q (q (w 0x8840db4b298f3a 0x35f61508d7c8443 0xd062d183410d75 0x52606c2a11819) (w 0x13dc0488bff1aba 0x27e434a8a3497ff 0x360626a8ba69aff 0x35aa6c1c55713e5)) (q (w 0x1564501421f843e 0x135450b4d6b93da 0x1afc4f24d859412 0x362632e8a3c9b0f) (w 0x1726c5c2750795 0x268a10fc371043e 0xf1a6c6c9f70d46 0x28aa12dc34504b6))) (q (q (w 0x16e44e34d799af2 0x1a8c4d34d8f939a 0x526c9c9fb1b23 0x526cac6090c1a) (w 0xd226cbc6190c3a 0x12542084d9986e2 0xf401c85408823 0x36765d28a329b37)) (q (w 0x16926cfc5670a75 0x368627b8015025e 0x2c3c1a58261045d 0x35ac2aa8d82961f) (w 0x2ebe02d8bae9ad7 0x148a6c1c91b19a9 0xd6c3a84da3818e 0x362e1c98d8a9b4b)))) (q (q (q (w 0x301600a849b1809 0x32d26d3c7d90a85 0x17242e64da98ace 0x30961348c248b9b) (w 0x262a2f1c0110bc5 0x2c1a3498b862e 0x30641104dab8e36 0x246c6d5422186c6)) (q (w 0x12342f64dab8e36 0x169466a85cd02be 0x4c4260891b068e 0x4a4234805c9b5b) (w 0x36be27b859f0b3a 0x27ca104c2a30411 0x27ec6d8c9ed0b72 0x36d666a8b989b67))) (q (q (w 0x270a674c29b19d1 0xcd26dbc99505f2 0x271a6dcc3550506 0x27126ddc9b105ee) (w 0x23626dec9af05ee 0x109401e48d9913a 0x37061b387649b7f 0x1e746e1c19b16dd)) (q (w 0x118e25384629b8b 0x2b8e2e18ae30ea1 0x1a32055c2410155 0x89402e468d86ba) (w 0xd1c1a281291b8f 0xd661ac89369b93 0x178a6e5c0110bc9 0x36b26e6c393072a))))) (q (q (q (q (w 0x8a40084dcf8546 0x36b457f834d0c3a 0x8a627881310546 0x3296539827b1949) (w 0x11bc37086e31b41 0x374623586709b5b 0x374e190819b079d 0x71e0e3822304a5)) (q (w 0x88e4f087bb136d 0x33726eac79d15b9 0x1d3a66ec01b0cde 0x1d321abc6cb06ae) (w 0xb2a6ebc5bd0d92 0xd5c1ac4dd98e2e 0xac6158850e86af 0x368a1acc3711b91))) (q (q (w 0xa740444da38e5e 0x2b341848b108113 0x21c042863e9b93 0x27bc2fb89f29bb7) (w 0x278414189b69bbb 0xe146e489d29bbf 0x5448b4dc98706 0x1b641bc8764922f)) (q (w 0x378e26a89c69bc3 0x3396366846b19c9 0xd046ae837b1a95 0x33943b285a30122) (w 0x1c6438b86cd0dc2 0xa0c3fd434196fa 0x986130834699cb 0x32fa47dc18911f5)))) (q (q (q (w 0x285c1e584d50706 0x37962f786070332 0x37426f3c2a10695 0xa443cf4de98d9e) (w 0x15dc65942919932 0xf3c0cb8b349967 0x2e26f5c7930eca 0xe4c6244ded8132)) (q (w 0x340c64d4def86ce 0x23fa681ccd31966 0x15ac6698d03080e 0x334e641867a91ff) (w 0x22aa681c0dd0071 0xeac69480150022 0x19bc2378bfe9a53 0x4435085e497ff))) (q (q (w 0x37ce19083cc9be3 0x2f626fac1990ca5 0x28f25eccd4b002a 0x165c6c14a3d9af2) (w 0xe9c5898ccc9af3 0x360e17d88be9627 0x2d0a589c29b1625 0x1692052cb99014a)) (q (w 0x5346a54b43891a 0x13e46e7414d82ee 0x373e13b83c482ef 0x35025e9c39f17a5) (w 0x6140884d41862a 0x196c3fd4df782f6 0x22a4455828909aa 0x540098ca70022)))))) (q (q (q (q (q (w 0x9a41d0884312de 0x29be1208a6e9bf3 0x11c26fdc7891939 0x291c50b4dfd896a) (w 0x2fa62dc8be8948f 0x37fe1cf83a10bc5 0x331e2ce8cc70b49 0x22b2700c2f51379)) (q (w 0x21244cd4e038bee 0x27846b78e029093 0x38164ee89db13b2 0x2032703c1a90075) (w 0x1e0c5b84e09909a 0x28341ff89fc9c17 0x16743ec8d389c1b 0x230c3a947d989e2))) (q (q (w 0x384634b899e9c1f 0x2bb2709c6971329 0x215c2854aed8f1e 0x1c943c781c09c2b) (w 0x385e00f89e28383 0x38664fe86a31351 0x7c4ca86971c2d 0x3876249870c9c37)) (q (w 0x387e0af8159079d 0x17b270ec4991c39 0x272270fce1d1c3e 0x380e4eb89c51c06) (w 0x3852710c28912bd 0x385a711c65b07fe 0x1ca400f4b7596ea 0x387c13e8e171c26)))) (q (q (q (w 0xc8c70d4e258e52 0x38965a887291c4a 0x286468e88ad13f5 0x1c4c54382cc9c4f) (w 0x15b458d4a8784fe 0x38963cc8e249c53 0xe0c7018ad9103d 0x12d4413833717e6)) (q (w 0xa0c1aa87bb1186 0x207e7028115003e 0x1bc44fe82831c45 0x1f2c713881f13d6) (w 0x5e438d85450b02 0x1bc63cc87410e8e 0x1f2e2c086951b65 0x1c642cf859d0de2))) (q (q (w 0x1d1c7128aab0e82 0x15a43ec46f18f32 0x2f3a40fc7990e8e 0x13546d9ca8b11aa) (w 0x35dc4dc8a130506 0x278c51b8a051472 0x1d1c2a28aab0de2 0x1bc6712881f0f32)) (q (w 0x1ff446487cb0445 0x28446ef865b09aa 0x1bc45178a031452 0x2aac3cc8747103e) (w 0x167a111c3251c4a 0x37f402c848d0266 0x1c640088015178e 0x1bac3ba83a100b3))))) (q (q (q (q (w 0x1bb436f877f0267 0x369c2d246f18446 0x15a46028181030a 0x22fc2f247cb89e2) (w 0x37e40088843101e 0xc8c5e983a1195a 0xbcc3e58e0b0632 0x1bb4378874115ce)) (q (w 0x88c3bf87750dd6 0x88c3cb8c0a8447 0x1bc634a89c48bcb 0x116422b83e31a91) (w 0x133c5b7864d020a 0x15fc1938b770f2e 0x1aea082c2230bca 0x1d1a111cd5d12fe))) (q (q (w 0x15fc5da43e3864e 0x19363c187408bcb 0x2efa3e5c41312f5 0x1f9c091481f89c2) (w 0x1c345fd80ca92f7 0x2ed63928b7c92ff 0x25410e4105820a 0x2f1e34989e6977f)) (q (w 0x2a225e9c6931471 0x257c3dd4a898642 0x23da4afc2830b72 0x142605c6eb1bfe) (w 0xc04697405184a2 0x118e23d84629a5f 0x322223dc7931bc1 0x13ac65d4c898772)))) (q (q (q (w 0x30b62a68c2c9977 0x354a65bc4e9196d 0x185c6fd4d498506 0x35762a48d809aa7) (w 0x23fa1a0c7930681 0x16a456248ff89d2 0x331600d8cc4958b 0x33ea469c05711a5)) (q (w 0xa841104cfb80f6 0x2c3e14a8b0e8443 0xba12dc39304b5 0x15345ab402f8ed2) (w 0x36061388dee96af 0x2cf21f0c50907c1 0x1cb43c88d09175a 0x163e26b858e8a13))) (q (q (w 0x33ea469c37511a5 0x34546694b3d8312 0x257c5208c0b1486 0x302e5168a1709aa) (w 0x1432669c1910799 0x2cda2ddc0b50b76 0x302c4f34b378996 0x28d432d81051412)) (q (w 0x133c4684c0b820a 0x370c4fc48d18afa 0x33ee51a879d0d2a 0x33ea6d3c3bf0e19) (w 0xd0a605cc0b020a 0xa0c26a895f14f6 0x2b9e2c08ae694f7 0x22aa67dc419172d)))))))) (q (q (q (q (q (q (q (w 0x4c43e4de18026 0x2d326f7c011002a 0x24ec317818702fa 0x37825a6c5810086) (w 0x359a6f0c011002a 0x359e50d8a191786 0x187c31086ed1bc1 0x18bc0c48cd29bf3)) (q (w 0x7c669c27d0976 0x37e619287991bf2 0xd0c2c084191bdd 0xdc2a384d502aa) (w 0x5448b8ca70026 0x188437680110936 0x37e419285ef0c3e 0x29ec67d89fa82ab))) (q (q (w 0x3c53f8d670506 0x17bc1418df902aa 0x210a0aac2a7176a 0x29ee30f86210dda) (w 0x29ec4f5800f1c09 0x5566058bb502aa 0x187c31086ed12dd 0x357c1f08a3694f7)) (q (w 0x232456485bb176a 0x1ff4406888111aa 0xa0c53d8a391906 0x284c4f1854709aa) (w 0x25145148a051212 0x55660585ef02aa 0x1eca37ac6f50f65 0xc8c66941c18382)))) (q (q (q (w 0x1bd44b749098f32 0x14a237ac61f0c42 0xc7c5a9888d087a 0x1eec5a688c913ea) (w 0x28dc37a8e17054a 0x1c3c2f782a71abe 0x2814514854713c6 0x5540e0865b1426)) (q (w 0x29020aac8471816 0x1bb440e41c192be 0x7060e08a2c854b 0xe0c1c2808f13a5) (w 0x1c6c34b8771134a 0x1ac0e080cd16fa 0x290c641886b11aa 0x28d460585ef054a))) (q (q (w 0x279c5048a1709aa 0x28d432d8155145a 0x7fc0f141c182aa 0x107c06a8689057e) (w 0x1f0c49b88030fc6 0x170c10a821b0f8e 0x1ac41c283890b82 0x1af43b88a3b0ea6)) (q (w 0x9d4267870d0dc6 0x25344c289110f3a 0x203c46a889304aa 0x35744fc82830ff6) (w 0xd5426a8c8310d6 0x18242f185ef1482 0x3563058a430c1a 0x1c3459a875b1bc9))))) (q (q (q (q (w 0x178c5be8275099e 0x182c521860d0c12 0x35744fc80d50f2a 0x291c435889b1192) (w 0x135451a85ef1906 0x70432d8283142e 0x5545048a3513ce 0x1bb42e240d59816)) (q (w 0x7a0aac61f0c42 0x4144d681551212 0x1e6455941559556 0x55606a81548383) (w 0x83c105825d03f5 0x1dd43758dfe83c7 0x2df20ffc2a50f0e 0x5540ff425d8e5a))) (q (q (w 0x10f61448c7e854b 0x261448880810ed5 0x29022e2ca17145a 0x282451a85c504ba) (w 0x290c06a89bd1a2a 0xbc20aac155054a 0xa9614d82eb17d6 0x175c1b78b350ec1)) (q (w 0x17163c5895b0baa 0x36821d4c3a91a51 0x18843ba46f588de 0x1dfc37583a91bc2) (w 0xeac3ba43a98dda 0xa6c174475b8c42 0x200e48d822e85d3 0xda227dc4d509f5)))) (q (q (q (w 0x4c097834b1bd2 0xa5411586e30dc2 0x29ee3bf831c86d3 0x19da559c0410d09) (w 0xb9233bc28d0516 0x29dc5ef42e581ae 0x29de2dc85f70ede 0x2d360358b53037d)) (q (w 0x1ae2326c3250c99 0x7045fb8d071212 0xbac1ac86cf1ba2 0xe4414d830d05d2) (w 0x2f32174c73302aa 0x1e6457e46b9801e 0x25a447a8c1697d7 0x302e456800f13fa))) (q (q (w 0x17dc4934c178b72 0x1ae45f58c17982e 0x2fac7084cd3976a 0xf046934cd399a6) (w 0x1ccc0aa8cd319f7 0x151c1408db299a7 0x28dc6bb89cf09aa 0x281451489b91472)) (q (w 0x23ac62280ca9a0f 0x1b4409786e30e1a 0x1b84339859f00b6 0x9f419189091c3e) (w 0x302a339cbb50f32 0x1ae2368c5b90bee 0x334c38c8673182e 0x5545da82e91a0e)))))) (q (q (q (q (q (w 0x1c643398e110e66 0x2ed41748d0719a6 0x19cc693873302aa 0xba46838cd30e32) (w 0xba65da873302aa 0x1b4434a800f13f9 0x3c4f946738d72 0x55467d86730d2a)) (q (w 0x240a339cbb50e66 0x273c5a683250722 0x1afc5f4827f0502 0x26e451c8a33146e) (w 0x1ecc3398a051452 0x2ed4399815505d2 0x22b40078dee85d3 0x2eac2f789170b72))) (q (q (w 0x1bac3ba875b12de 0xba41cb83a90dda 0x2ed43cc873302aa 0xf743a842e99556) (w 0x1a5400789ee8753 0x2d82174c2e91426 0x30a42cf43dd81c6 0xc4c5a546738b4a)) (q (w 0x1b4618987468d73 0x99612f82650689 0x28f248bc4f11a71 0x2d2e3a8874f0d7e) (w 0x27ea5a6c6bf1375 0x1b8c6cb4b618d46 0x986130834a9757 0x28da5dacb311695)))) (q (q (q (w 0x7b41064c0b8d2a 0x1e3c436427384e6 0x2bfc6024c178e4a 0x8a409883950726) (w 0x8bc2468d9895ff 0x1ec09780751b42 0x15b40064c2980fa 0xba267dc2e919a7)) (q (w 0x36b401e4c17982e 0x2bfa683c2e9122e 0x10dc69c4aff89e2 0x2bfc683801b0dc2) (w 0x21f257fc2e909e2 0x42683c8730d46 0x187430c82290726 0x341c37180128453))) (q (q (w 0x186430e8bab0452 0x305c67d82e915fe 0xe42a14229801e 0x21b41744aff807a) (w 0x9d470e486d8f32 0x34e42f6842f002a 0x30a46d58aff0252 0x1f645d784f102ee)) (q (w 0x21b460b879905d2 0x2c1044bab8452 0x10bc48b400b8262 0x3014117800b15fe) (w 0x13c45d583950726 0xba43ec8baf0452 0x1f32005c86d182e 0x1f3648689491302))))) (q (q (q (q (w 0x13c469c84b9086d 0x2e005801b05d2 0x21f4439869d10e9 0x34b45da876a8fb3) (w 0x98c1a64873869e 0x1c6c09880110726 0xd8c0e9890e90eb 0x4c1c98227068a)) (q (w 0x89e43a87d883a7 0xe4c13188730689 0x2c8c0e982271b2e 0x21b438b871b0e52) (w 0x2c2f786190c3a 0x8a460b8cfb05d2 0x1a8c6e5400b801e 0x334c5ba41d39bde))) (q (q (w 0x21b439482e90016 0x15a40068e1a844f 0x2c4368729044e 0xe5c3ba400b85d2) (w 0x186c5358104844f 0x1bd2005c2e90016 0x1d2082c07b00fa 0x41409781771afa)) (q (w 0x8a66f189c8820b 0x36ba174c6f1139d 0x93c0e8461b8b9a 0x1bd63cb8c108de3) (w 0x1d3a3eccbcd146d 0x2d02436c76f1662 0x211c00548738546 0x21f620c8b0890eb)))) (q (q (q (w 0x243609781851b55 0x3312487c311189d 0xf46784917884e 0x41437980150026) (w 0x19b457f410582ee 0x4c57f46f38cd6 0xf43484949802a 0x1e3c57e49818076)) (q (w 0x171639285c48f1f 0x4bc67883eb0079 0x52535c59d0b3e 0x29ac5d78c290dd2) (w 0x21d4082898109ee 0x2d42082c5c502ee 0x1ba4009812f1b56 0x2bf643a8799020a))) (q (q (w 0x22ac00e83b7114d 0x19b447688a1114a 0x1b9c57e401d8cd6 0x17140bb8875003a) (w 0x4c0978daa876f 0x41415086e91a32 0xedc27886f30dce 0x41643a85c502ee)) (q (w 0x26020bbca9119e1 0x2f821dbc4f709f2 0x57c10448a19686 0x5da104c5ed045e) (w 0x1b9c0828875072a 0x2284260410590ea 0x1bcc00e48a18262 0x119c104401d8e3a))))))) (q (q (q (q (q (q (w 0x22842d28baf00fe 0x19a400e81310982 0x1714082871d0cda 0x1bd40fb401d90ea) (w 0x36ac3488105874a 0x368439f812f07d6 0x1c343748647002a 0x186c3cb824900a2)) (q (w 0x1b744508a6b1302 0x82643a83b7003a 0x232082c105068d 0x4bc082829b0dea) (w 0x7467886910dd2 0x36841f5820910ea 0xedc45089810dd2 0x29b2082c8750dba))) (q (q (w 0x4c09786730e32 0x1b74082801b0dd2 0x1b9c00e88750f2e 0x1d40e9410590ea) (w 0x2fac37388a100ee 0x19a43cb873f0af6 0x1c5c38e866b0cda 0x7643a801d020a)) (q (w 0x18346ca80111301 0x826401834c820b 0xede3178cd919e1 0x8ba131c26310e5) (w 0x2ef43b544c1847e 0x1ba400981048af7 0x98c68341058976 0x334c2188177076e)))) (q (q (q (w 0x33c4082862f085a 0x33b443a801d0976 0x41643a801d0976 0x1b74104871b16a1) (w 0x822131c7990036 0xede03d80750546 0x6bc348800f0869 0x12ec1db82a1069a)) (q (w 0x1874097818904c6 0x21d4082807b003a 0x1ad200ec8750dba 0x1e645a8410591b2) (w 0x7600e871704c7 0x7421ac6e510e9 0x12d41f58cf08b8b 0x7c41888ce28c37))) (q (q (w 0xe7418686028de7 0x4400a80368e7f 0x28ec35f8a409007 0xfb60c883ec90e7) (w 0x3532450c69f0bc5 0x16405248a58b6e 0xf14102825280b3 0x1a7c6de40a584ee)) (q (w 0x94e34f89f6840b 0x95e1e482570799 0x229e349869f13e9 0x1c46bf88ab8dca) (w 0x1e1c3ba48d98dca 0x9e40e6820e91db 0x29b634a89f894d7 0x215257ec07103fd))))) (q (q (q (q (w 0xc8462148558ae6 0x12c41f586729613 0x2c8e6b48db487d7 0x9ca183c72f060d) (w 0x26925a0c30f0086 0x25ba5a1c4e518d2 0x20745a8c6930dca 0x187c03886ed103b)) (q (w 0x1a844c94b758c42 0x223e2bb888e9757 0x2dd45dac787044d 0xfae1f585a4977b) (w 0x167c476818100b1 0x2f6202cc6eb09d6 0x1642e985cf193a 0x1bb45de87870dd6))) (q (q (w 0x139202ccb7509d6 0x167466a827b1892 0x2bf41cb86e51aae 0x236420584eb06e2) (w 0x34ec3ba48d98f0e 0x16942e986eb1a96 0x1e1c46c8d570b3a 0x2dd427580590dda)) (q (w 0x357450840598dbe 0x23665148a0313e6 0x367257ec69f13b1 0x55c1c04b759abe) (w 0xf341b8883f04a2 0x1a4c5144157878e 0x187c310881c977b 0x187e02c84350dda)))) (q (q (q (w 0x2bba310c65d0685 0x1645fe45f98bf2 0x2bbe5ba8a36903b 0x27e25bac5551779) (w 0x17d40b24bcd87fe 0xc40b589388beb 0xa0466b416b806a 0x107e20f85f497b3)) (q (w 0x89a2fac241045d 0x4cc5be4be18efa 0x1bb430f877d17c2 0x1df606d8c6e8267) (w 0x22e638b866d1171 0x19745ecc2f717b1 0x2ed630f8bb497c3 0x273c4f18e2115dd))) (q (q (w 0x7ea577c6930f66 0x2bba602ca890352 0x2ed4099881d09aa 0x4ce372892f0dca) (w 0x187c40ec78716e1 0x1b7c0ff813315df 0x7fe0d781f68267 0x22a4a4c0111291)) (q (w 0x13c40c2818107d6 0x13c44a488ed0117 0x4ce30f81330dda 0x4ca1f5c0e115b5) (w 0x19ca099c6eb0dbe 0x2134297461f825e 0x16421a81328ce7 0x23b60c88df28267)))))) (q (q (q (w 0x221a56dc7850265 0x221e00a80110026 0x2d425dac3a70ee9 0x1bac56d86ed0eb6) (w 0x2d466a98de08eb7 0x372a608cd53194d 0x335c34d82f315aa 0x22a414488030cc6)) (q (w 0x210c475801312de 0x4cc5778b511aa6 0x1d6c37286ed00b2 0x1d6e37681331822) (w 0x4cc3ad8d53110d 0x22c4a4475b8dda 0x182c3ad84f10c22 0x1bac56d86ed0266))) (q (q (w 0x64c5b78a6c8117 0x1b9451a81330c16 0x22c37685e315b6 0x48c10e408b8dd6) (w 0x92c12883ca8267 0x22e36f808a8c17 0x16604580590869 0x3372045cbcd1411)) (q (w 0x12ec32a443594de 0x64460d4611895e 0x64076475b81b2 0x125c38648038872) (w 0x92f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,15089733908562725355524),(5,1121522766086627540),(6,16711876777),(7,2040009),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1144051209248342203),(15,1144037462735388731),(19,2072825),(20,954862087519248530),(21,126034538499412710080004146),(22,121510263562434),(23,9150157052351189786665),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,1459212463790161989),(34,12080996517),(39,15089778950057228369924),(40,15906611389),(41,11437233557519181594646),(42,1765455589385273416),(44,2089179),(46,13691617436),(53,12618144956902162472982),(54,1008898684031033397),(55,116561924366499),(56,17114800341),(57,959377233696596128),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,7768477352751300588094965812428804),(65,139100771770522),(68,855785096552456355),(69,1117009269243183173),(70,819753550150434983),(71,855784546461098134),(72,990912328639266975),(73,12617996333166656397331),(77,12617996333166656446483),(81,106663500767381),(82,584365129455886172558342807712),(83,1139540462862295221),(84,106663500800151),(85,11476992165),(86,837767947586076827),(91,1243022086335799314),(92,1243039678521843730),(96,73752334156245677089636499),(101,1008921229322191048),(103,14499523693536048365572),(106,69521315265632343302275125),(107,1252047977422446610),(115,968380583385489559),(117,968374537145335967),(118,963870386419851410),(121,1711436585125765173),(130,1724937487732260906),(133,1769969080590188548),(146,117112149319766),(150,986394981894971547),(153,28685292827509674815923575552947507181664432521234),(157,16711852215),(161,16711852233),(166,927843789497966747),(167,9002835366219147919508),(170,69521499755592179791642744),(171,77380550681814691420242096),(178,12617996333166656921670),(180,210015244001311),(181,1540348726211158023),(184,103366625961301253300936735),(185,115463853326510728799469599),(187,1040455772562514078),(188,16712114228),(199,158331889238044),(208,855784546461147305),(209,115465402853035462873514063),(210,1342132618984276011),(211,127243058301481241373081635),(221,1947341606001797778061369811271684),(223,230905965453399),(224,16712106167),(226,11363464596172608782381),(227,71335294173751263377039523),(231,94569275629730),(232,98967590576290),(233,927851486079418526),(237,8486511180289757937703),(241,69520023849408354581758088),(242,10847144907794660253730),(250,8523251547150365376687),(251,819750800968704162),(252,1035923583082487970),(253,1035927981531652258),(255,819750801170038951),(256,16711852216),(258,900819993112813625),(260,70729171052474814881349786),(265,99135496268606495168954376),(270,6369414459848786694579663816376346),(271,8707782039930974535836),(272,8338784108061866098851),(273,8707921672961711882405),(275,140754602934459),(276,963886880704323638),(278,71335294344902343740719266),(280,1053946229137195179),(282,1342130966160039973),(283,100617059377302),(286,1747425244601294866),(297,128656283213930),(299,633901469451350941093829279900),(301,9445579745285922767023),(302,16980336821),(304,846779546229661850),(305,2040052),(306,846779546229661863),(309,2040021),(310,140200215601210),(313,828762948495548552),(328,8377598313280522735265044985069572),(338,616563659809352239834249511062),(344,841825826218405933860268695589),(354,12617996333166656790595),(356,846777897163456660),(360,9003006503005659103389),(361,139104060309673),(365,8523224523902394065032),(370,6288235297788053268561628898770962),(372,126457260458038),(382,208915598319661),(386,118209782390950),(387,959366238378991780),(397,4612231013362437890104),(398,140754199945385),(399,3449173),(407,11363577187812761837597),(409,140754468823253),(415,1144037464950333535),(416,139103993299163),(417,29622150964808873643917362),(427,517250301749800934404749589343792422502404),(428,8670956115124821647538),(436,1058466321506148515),(439,139101912670395),(440,13691756731),(455,16643334161),(468,37782326334113491792052244),(470,77078208582481437275971767),(475,70729318639943150436868250),(480,116560783286356),(481,227057674756183),(492,74961259701105538984828982),(493,30830375736082308503060484),(494,7932928714643804070051),(496,34897589212001704645165698500718380453272802607108),(497,140754200232105),(498,579423041886100376784526074018),(499,12654903335411828588576),(500,1035952723227951303),(501,999917328870744223),(502,855787295105949855),(503,16980345013),(507,12617996333166656823363),(509,12544200349672429494291),(513,12027736546106405347394),(518,8486470652292165386408),(519,116561924366530),(520,121510263587013),(522,12544200351321898524740),(523,227057674756187),(527,103366958043227526810738767),(528,140203236188329),(538,8707921669112951423141),(539,1035941177416278210),(540,1035945575865442498),(542,4685914399168258334775),(544,23019380830),(547,11363613216609780801565),(548,145655974592827369775372087065332959723524),(549,8191322758109673889942),(550,1008926177526521949),(561,1486240109874995269),(570,8523413693230766112934),(572,1144020970262388862),(573,16980345005),(579,129661279064764051601571908),(581,13624737989),(587,1153035867575066800),(589,113261375897751),(591,309514329740872988887852949536),(593,7140240105511744186182476296159264),(596,123159329726664),(597,972891332455989384),(601,128657827389637),(606,4686035996358868426805),(608,1053939631262097570),(616,38388006895682099480059957),(625,14647124667723489001476),(626,15436415097),(627,117571356758811707972272146),(637,28413151358217949832331284),(639,109963243364404),(642,1711489362824749109),(644,16980385973),(650,8523409194030192017609),(651,25301082206),(652,73752444949314404689059991),(698,227057674674255),(701,572025878461775932),(705,3449189),(707,37782879903089782629793824),(711,12765709898993914953754),(713,1040435979809603753),(726,104575662488404121520398365),(731,13423149177),(733,102762273731957281459183645),(738,136903896236219),(742,123709890977964),(744,116559507824724),(750,123709890928812),(753,1117005968963780728),(754,136905574064311),(756,3547447),(762,1053937981793280162),(764,103366736641765695558180895),(769,69520245219352135603650710),(770,102265051635863),(773,1153051809486839968),(776,1153045214162182304),(781,1040455772361220254),(783,579423041849166354041236054175),(784,32342234058941789287006258),(787,1144037465621479638),(789,1720444882952609847),(797,4685909895569302224928),(800,128656686538949),(801,37782326334113491792052265),(804,1099002567986733239),(806,17114800372),(807,8744770122915042230432),(824,1062978718233223331),(825,15827702779844263198742),(827,119989023854023090494291972),(829,27918327902),(832,14351918195407746891782),(838,1711436583582212125),(850,3449161),(853,6288116494234483464275679225823288),(860,136905573982391),(872,140754200232119),(873,139104127639708),(874,3383607),(888,130304208838818),(889,9187519004478375608489),(890,16711950505),(900,136903694557236),(906,237501088940082),(924,9408961008603691081918),(926,103367843513966311968006217),(927,77078208514909848531697814),(929,1103504516601798815),(932,4464548966684518973457),(938,972895729294246024),(939,314466089897996495039922421782),(940,7969952807730373984392),(941,7416419872882079989907),(942,1040449725517078711),(953,9371954898027645567028),(955,8438017250203577189429330403844146),(957,36573400640615597048528916),(958,127008828219543),(966,16980582625),(967,139104933019817),(973,16711950549),(975,14351864145614343290884),(976,16711876821),(977,14499438098204019703812),(978,8117535783462827917495),(979,14647012050793696116740),(980,14794586003383372529668),(981,14942159955973048942596),(982,14794631044877875544068),(983,15089787958356128956422),(984,1148520721666203814),(985,15705358435),(986,138555109474428),(987,106390158035979637269012512),(988,3547445),(989,1711436584052023349),(990,123156577591392),(991,14315015698961427202052),(992,14499483139698522718212),(993,14610163604140780027908),(994,2877899259225504448518),(995,14942204997467551956996),(996,11363577187812560371741),(997,972891882210779205),(998,579387977797812130688010534940),(999,14610172612439680614406),(1000,130869835760325128897200163),(1001,123313754401981196552126482),(1002,855787295441494176),(1004,138553901777020),(1005,1103503968993730758),(1007,3357573163482182017047),(1009,3252503),(1010,8191322758108935610527),(1011,3186971),(1014,3350811),(1016,126455917781044),(1018,1099002568590680211),(1019,16643334151),(1020,233103042428978),(1021,227055728476210),(1022,231453774987314),(1024,3252519),(1025,69521130762155662094090391),(1026,138549740404857),(1027,140753327751341),(1030,235302065684530),(1032,3416373),(1033,3449141),(1034,1099007515789025443),(1035,16980582584),(1036,1148554810620690556),(1038,17114579127),(1039,14351958748145626693636),(1040,9003024538847128756372),(1043,3383611),(1044,3416379),(1047,3547451),(1048,269893900405549592242462785540),(1050,231454378967090),(1051,106390158162085375443140688),(1052,3383643),(1054,3187015),(1055,13691756725),(1058,3187019),(1059,2040033),(1060,963886879764799528),(1062,3514711),(1064,6789212563826609037448),(1066,1153045214564942037),(1067,187473309876274),(1068,3514715),(1069,3416411),(1071,1121518367436062903),(1072,102266796671027),(1073,136904298922167),(1074,13909259411126936551492),(1075,56831109137902311603547863432861073430),(1076,3449191),(1078,4686036004055584063548),(1079,229254751731762),(1081,1135043461243666541),(1082,136904634491092),(1084,12765570287955625025562),(1085,1013430876934611104),(1086,255044061096568095640163639349),(1090,3514721),(1093,3416421),(1094,12544348973408069525572),(1095,959377234837668009),(1098,3449143),(1099,4605250903259495876668285702101640610031124484),(1100,3416427),(1102,3481963),(1104,1117005968963780681),(1105,9187518980837935972488),(1106,16644636840),(1107,15436677241),(1109,17114398841),(1110,3800452668132514504777),(1111,1139544858694189232),(1112,16711950519),(1115,999917878962176183),(1116,69823841733316148160954516),(1117,210015244476495),(1119,11363757331797856657449),(1120,9150593984536293089332),(1122,13423149193),(1123,968378385838825619),(1127,11437233557518980341782),(1128,123708548628649),(1129,134152566669469),(1132,846820508370933181112338088030),(1137,819721658540924933),(1139,1693419986049638456),(1141,113261375971486),(1142,1153025970024030367),(1143,1144042956669296749),(1145,1035950524204638402),(1147,140204712902846),(1148,229253677752355),(1149,1153044112771252383),(1151,118211795820725),(1153,855785096552529943),(1155,25569517630),(1156,9372067508911936815273),(1157,285878490688016073626979503225567601667645034423435268),(1158,9039904515644030443671),(1159,9187518984687434784937),(1161,8670825501388973662362),(1162,11437553315291949621286),(1163,8523301092793513304232),(1164,1153060608666984627),(1165,855786745484386458),(1167,139649252049017),(1169,8154307660125851435165),(1171,139649252048999),(1173,1053942376752324662),(1175,126458199482454),(1177,69521204585165703364550792),(1179,21103076649220553042591711637287256068),(1181,1004421478052601992),(1183,170980635459634),(1185,11437260581316170539046),(1187,1144037465285902431),(1189,819754099503210553),(1191,138554371817629),(1193,12617996334815991488534),(1195,102265856663610),(1197,1153060609204125883),(1199,37782547861691507384213557),(1201,25637150847),(1203,113262516822174),(1205,9150409311109021220904),(1209,8523224525002509721750),(1211,102762273745469729810300948),(1213,14351972229807048187922),(1215,9445795938410344022192),(1216,1040455771756970130),(1217,569483248557709473859642834972),(1219,1121531012356432031),(1221,1098990471412596908),(1223,8191327264458147291295),(1310,9298212978621948969053),(1315,127248593063336578107744306),(1316,1117015867253227609),(1317,1008923977697927257),(1318,38388006945224995593953350),(1319,1040440377856123049),(1320,8523413693780588945577),(1321,972895731106496695),(1322,1040455772025462947),(1323,14130642861308324216864),(1324,7969817691493806293128),(1325,13825794206),(1326,3121461),(1327,14462598659850004201478),(1328,1582191371073917402547305542893572),(1329,1008922878186094661),(1330,1724175665335251888982071854546948),(1331,210015244214327),(1332,104466155479194),(1333,828761848849703048),(1334,136352864600167),(1336,1751954682080706564),(1337,139103053766828),(1338,12544222869869992517705),(1339,314474552489414261887409307668),(1340,8523413684433464918178),(1341,140204444131497),(1342,118780540864369113610452996),(1343,1008923978503880793),(1344,3481957),(1345,846779546229530778),(1346,94569275646117),(1347,6896623436807041948625028531265587),(1348,110512731136164),(1349,126035128795223068785655858),(1350,199018785882154),(1351,1711436585126076501),(1352,13356228766),(1353,106663500832919),(1354,199019994112074),(1355,8670969634721743126735),(1356,1004406083547381919),(1357,972888033719287877),(1358,11363757331797856657444),(1359,140204713017525),(1360,12617996333166656921622),(1361,1040449725718405270),(1362,38365611197765780921311502653806152128594427559940),(1363,7969898764534040232084),(1364,1040455773166575782),(1365,2039989),(1366,3137879),(1367,1387207645035118597),(1368,210015244181551),(1369,881511234947517659560595226660),(1370,16980582583),(1371,1040453574143418569),(1372,1711436584387829820),(1373,69823804871354847736512678),(1374,3383679),(1375,210564597612600),(1376,4612231013361833705528),(1377,3416405),(1378,12986944727088997507152),(1379,12544200349672563974212),(1380,3514709),(1381,1040432131384615062),(1382,16980213949),(1383,228706539470904),(1384,7969948313477736579208),(1385,140754200461525),(1386,101166412513416),(1387,136900540416136),(1388,12282380447),(1390,1153024870847946912),(1391,228706941886519),(1392,104465887043734),(1393,114860497212358231864287261),(1394,140200283381914),(1395,140204444647625),(1396,1153058410180829385),(1397,207264519176242),(1398,16980582581),(1400,140754200223957),(1401,17181909205),(1402,3416445),(1403,3121529),(1404,2072789),(1405,569517707961695456360910045320),(1406,109963646017594),(1407,8191322758108666937490),(1408,1531272257656758277),(1409,102816686727318),(1410,1153025970560901280),(1411,227064117452862),(1412,972888031773327510),(1413,1896074272699867186),(1414,1693419986183954488),(1415,70729097265500169176367258),(1416,1139515171947348137),(1417,1148531167227994270),(1418,126458064961609),(1419,3449209),(1420,8523395679932774949014),(1421,136905573990569),(1422,1153060609203863713),(1423,123709756727479),(1424,14020088499304699224117),(1425,8191340774157115031711),(1426,187475121897532),(1427,968378385838825650),(1428,123709958095056),(1429,23690469470),(1430,1720444883154165822),(1431,14093884482798926389303),(1432,3137917),(1433,140200014946454),(1434,16980484252),(1435,1153060606586724528),(1436,169882935853116),(1437,58487999441028388546270516423594049540),(1438,8634080632029593223327),(1439,27717001310),(1440,110513200947369),(1441,16644882600),(1442,11585118262331840045082),(1443,113261980008599),(1444,210015244394575),(1445,114857251076368393546211388),(1446,1053941277240696884),(1447,3383639),(1449,3449175),(1450,14130629347210840129606),(1451,38387195238940658578825278),(1452,8523224525002509672598),(1453,11363640236558076231700),(1454,17181909207),(1455,1013428674756788360),(1456,138551887888425),(1457,73751411801025943633715363),(1458,6789190041979644567688),(1459,6789217066876279218312),(1460,1531290399598616581),(1461,12544348970109601751060),(1462,1139511872942653588),(1463,1153045214564786336),(1464,140754602934455),(1465,1153024870512320663),(1466,1035951067718426709),(1467,15436677288),(1468,1711436583985127484),(1469,1153060609204125853),(1470,16980541659),(1471,1878054926387961875),(1472,572025878327312444),(1473,12544222869869724082244),(1474,1153024870512328767),(1475,1040435979809480854),(1476,1067481769648562348),(1477,12550856854),(1478,9298154426878924521628),(1479,8523224525002375504008),(1480,1040432131049070728),(1481,1153022671489073213),(1482,16643981411),(1483,29622150964808873845243954),(1484,999920078253891738),(1485,76170591776986187913904325),(1486,470968576149796767899684002923542193684484),(1487,999917878962176159),(1488,896368328770778159954463834154),(1489,14429937847),(1490,208915598762076),(1491,103366958029716727928602697),(1492,1153025970023956541),(1493,100066833408054),(1494,139103322218668),(1495,1135030266232471725),(1496,1013428674756788372),(1497,12618009845614873600022),(1498,1153061707239088311),(1499,136903627808951),(1500,128657222557782),(1501,56826302738952798155849876),(1502,126458870571104),(1503,52178243255081260601996605983754985491),(1504,127006882062499),(1505,25569517662),(1506,572025879401316444),(1507,136351924936762),(1508,208915598762044),(1509,1720444882482815007),(1510,1117002666804420677),(1511,210015244525655),(1512,15495828025202067570717),(1513,139653412798585),(1514,68726657876010),(1515,1148557009576886460),(1516,4464553466435654311989),(1517,1720444882751512638),(1518,12618144953603694714902),(1519,12544200349672563974164),(1520,4464593998832300646453),(1521,140754468700341),(1522,140204712902839),(1523,4612172461069388365874),(1524,37782916801083178608140338),(1525,16712106153),(1526,9039945049691890835657),(1527,28186763358),(1528,572023679438487608),(1529,11585127268431583174682),(1530,210015244476503),(1531,126455112851618),(1532,8523251547150365376681),(1533,140753327743152),(1534,126458065264724),(1535,1062978719441445059),(1536,981901272838471763),(1537,1153024871049330845),(1538,69520651038710709668356263),(1539,1153060609204248764),(1540,7969894260934345752726),(1541,138553901154377),(1542,1058450378654703779),(1543,209465085984824),(1545,140203235983511),(1546,1711436585126076507),(1548,855787295844130979),(1549,7416419872882147115156),(1550,136354878259302),(1551,12618469214426132832278),(1552,140754200109240),(1553,1153060609204256955),(1554,1058449279075893423),(1555,12618009845614873600070),(1557,9445737372922148159647),(1558,12618036870511374032969),(1559,1067476821644902560),(1560,1720444883153903647),(1561,1711436584051974173),(1562,1711436584387518493),(1563,1153060608666992821),(1564,15906726044),(1565,9445746397716005101728),(1566,963886874597425235),(1567,1004406083547447455),(1568,7010609527555859161247),(1570,905324691983769766),(1571,116561655308372),(1573,140754200109225),(1574,1153025970560802971),(1576,4686017983609358180408),(1577,139654621102206),(1578,118210252169394),(1579,76775312950217184135258313),(1580,9003002018100078592196),(1581,1878059874593038386),(1582,8043744285420178628660),(1583,1878069771338784859),(1584,119858042708058),(1585,126458199302230),(1586,117659019452502),(1587,98967321780276),(1589,12544200349672429731917),(1590,855784545857093782),(1591,127008827957394),(1592,1387139475112747028),(1593,127006143865001),(1594,106390158035981836896362576),(1595,136354072313897),(1596,6937208075749801851741335836098642),(1597,2040024),(1598,572025879401300030),(1599,38387010757986372278476850),(1600,22971214034791723016781828),(1601,1878054926186668085),(1602,1747441190875791432),(1603,1153024871049306272),(1604,1139515721233211549),(1605,210015244525659),(1606,16711950537),(1607,1878046129221296178),(1608,1040449725517078678),(1609,1139544861982859477),(1610,995399983804268701),(1611,1013430876934578336),(1612,14351949740946371952644),(1613,117110606307506),(1615,999917328870744262),(1616,140754602877087),(1617,136355146301539),(1618,9445872497955748405431),(1620,842274297670418598),(1621,1878060973500547109),(1622,1148531167496405044),(1623,855787295844245674),(1624,1153058410180567209),(1625,990909030104375477),(1626,123709958062288),(1627,999917329072120009),(1628,1711436585126027349),(1629,986405430141468826),(1630,572025879334207580),(1631,4685914399168258359346),(1632,6937153604574684619672273482842194),(1633,954871434978828435),(1635,8191340772507713486999),(1636,1040456319767822376),(1637,1711436585058967637),(1638,7600914342914796273814),(1639,968378385771675817),(1640,103915929772194),(1641,16711868585),(1642,121510733455532),(1643,4464553466435654320178),(1644,8523364145386782736542),(1645,1040435979809628329),(1647,15503442071),(1648,113262516953269),(1650,1860040527677186101),(1651,1040455771018903721),(1652,103366643867802),(1653,1040432131183288470),(1654,127007418769566),(1655,15503483038),(1656,1040455772562571422),(1657,1040449724778561682),(1658,855785096552431775),(1659,8523301092793580413097),(1660,14351828114618972332050),(1662,6936804533563641110676),(1663,990910129817403573),(1664,12618117935304666701894),(1665,118210520432791),(1666,102766738411480520912969796),(1668,140754468380845),(1669,9445561728687853133984),(1670,9445746394416463519904),(1671,1135019818724311220),(1672,117659959255191),(1673,18112313658703887385969942125837598724),(1674,9372063005311704694879),(1675,841876001768709347782824009796),(1676,1099005316765728931),(1677,8486511197879192567903),(1678,9372081019710214209631),(1679,963886880972759098),(1680,9002857885317668946084),(1681,1117015867253129305),(1682,990912328102305951),(1685,8634031099576356520025),(1687,139100503318676),(1688,846820508001606425990513991702),(1689,9371765743541136859193),(1690,777501304935034428973220593690),(1691,954873080286224471),(1694,9298167937122211668057),(1695,1144028117624897718),(1696,9002929941811993845908),(1697,1135024768069632083),(1698,113262516879511),(1699,8707921672961711890605),(1700,11585118260682169860122),(1703,9150404785519160975419),(1704,106664910143639),(1705,17114603679),(1706,1013430876934578335),(1708,138553901154425),(1709,114857103259166991992062011),(1711,9298194964216057405525),(1712,1116992771199557683),(1713,9298167937128117018710),(1714,1585390220445679633),(1717,1008922878186299481),(1718,68311282479222263150575779),(1719,9298167936026860560442),(1720,114856439176380337642848315),(1721,15384998937023834923076),(1722,1121500773102272662),(1723,9298194964223439454301),(1724,67405768890801585246396594),(1725,14295720117),(1726,1058450378587398298),(1727,136354878521464),(1728,1153060605378551977),(1729,11363757365882918445097),(1730,1117010369560117331),(1731,1053944575775580218),(1732,138554169589859),(1733,1153024871250649248),(1734,128656283598954),(1735,8265096208206829166646),(1736,138549740404809),(1737,138551888248956),(1740,918838790138970266),(1741,8191327264457073377426),(1743,1013431976379171014),(1745,990909030104334517),(1746,1711436584051974189),(1747,1153051260939116705),(1748,123709958054096),(1749,9039904515644231999642),(1752,8265096218102433816648),(1754,999919528095088794),(1755,6863008542919232012345),(1756,11585118262331840045098),(1757,7822239241349198676025),(1758,7379517383580169338937),(1759,968384434159239314),(1760,1153060608667254971),(1761,140752589668553),(1762,15101313225),(1763,1058458075168858268),(1764,626472620806251286345353257019),(1766,1117005970104868984),(1767,7010609525906256240800),(1769,1153045212282880169),(1770,1013413282399461536),(1771,208915598680141),(1772,8375668587361300005028),(1773,1585320401323098129),(1774,8265105225301822791752),(1775,1008908583192756275),(1779,846779545692692634),(1781,1139531664621764784),(1782,1243039682212888597),(1783,927851486079336520),(1784,927837192025522297),(1786,9445746397716005126301),(1787,972882535221813384),(1790,128656552321218),(1792,9150395774467387613225),(1795,106663836426386),(1796,188572821504050),(1797,140204444467383),(1798,1144030867007455301),(1799,1855551773201891388),(1801,102265856516154),(1802,29622077177831479294066738),(1804,139651399876734),(1806,140752321093808),(1807,77380550623277243589656752),(1812,136905573982377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b40e481e90415 0x1ec07648438072 0x221e14c829303f6 0x7ec03f807b1005) (w 0x126c21188429007 0x200c56c80db03da 0x83454481a9110e 0x221e190804304fa)) (q (w 0x38401c8b670935 0x221c06e8429084a 0x172443c3210086 0x1244454c83f19fa) (w 0x2a9c22b8455032e 0xf124a4c3210086 0x1ec138820d12ce 0xb9c0fd496f80fe))) (q (q (w 0xb9e4b7820d078a 0x29be22685a91449 0x9f4106826703f5 0xc8402180db0392) (w 0x132c443845295b7 0x2b6c01c84050086 0x6a4173883f0392 0x10c13e8c451512)) (q (w 0x2902443c0fb0642 0x2a2256dca370d26 0x1d6c66f4aef84fa 0x10c16d84050072) (w 0x1d6e07a88870642 0x10ac5a8c4c308a5 0x109c101869096cf 0x61403a8c6f078a)))) (q (q (q (w 0xb244b7849b01b2 0xc8402182db01f6 0x114a4b7c0f5110e 0x36403a84270996) (w 0x7bc138820c9823 0x10c3ad8b66982f 0x13142294b67910e 0x2e440768019081e)) (q (w 0x103e60b849b0856 0x1a4438b871f1a81 0x20fc20782c90406 0x15dc24d842b16ce) (w 0x221c60b80f50ad6 0x304207ac0430642 0x1f44b7883f0eb6 0x10c44382db01ea))) (q (q (w 0x373c02e40f58642 0x115c22a8491107e 0x1d455384270186 0x3d406c81850322) (w 0x366190804305b6 0x103e21584af08ad 0x10c60b80d90936 0xb9a06cc0f50642)) (q (w 0x101441f805d04ee 0x10a456842e78146 0x7245b280131086 0x9cc07644af8036) (w 0x115421184250936 0x3bc25780a305ce 0x10c06380bd0186 0x3b606c80f50642))))) (q (q (q (q (w 0x109429b853915fd 0x7240f6880301ba 0x10c1388a89041a 0x3d44a480d90642) (w 0x36c0fd8ad481df 0x10a42118843002e 0x3b44a480ef0936 0x36407a83210086)) (q (w 0x61416187d481db 0x10c06c80df03c6 0x3d41908191154e 0x6c57d40ef81da) (w 0x3840c8807301de 0x3d402180ed00fa 0x1354507407381b2 0x29bc28640d989ae))) (q (q (w 0x65c55340ed81b2 0x3d619080c301df 0x18ba0f6c4990bcd 0x14fa0fdc62900b2) (w 0x2b42173c1fb09e6 0xc84039810f018e 0x2d9400944af8086 0xb9c25745378392)) (q (w 0x1cc584819116be 0x7ec29b8dbf0086 0xc8408780bd16be 0x1cc58481910086) (w 0xea173c0431276 0x2a2422b81a90846 0x10c13e84c5041a 0xc8408780bd0642)))) (q (q (q (w 0x366a257c0730086 0x172262c541084a 0x24cc0f181cd0996 0xf42138015046e) (w 0x12bc0c88537098a 0x43c05e80f505ce 0x1cc58480430642 0x1244535805c807b)) (q (w 0x2b420e6c93308aa 0x43c0638c17002a 0x2c240c880430642 0x73401e84af00e6) (w 0x12bc29b84c5007a 0x2c2405e819105ce 0xc84021810f01ea 0x101401d403d80e6))) (q (q (w 0x9f42658c4508a6 0x29ac02e83210086 0x14dc07ac3210086 0x8320e6c0430642) (w 0x734008827114b6 0x8320e6c3210086 0x78e1908043180a 0x78c161839b07d9)) (q (w 0x42403d827d1512 0x1cc02183210322 0x30c0cb8c1a84e3 0x125a173c0730642) (w 0x78c2298ae10772 0x22a460d827d0986 0x1fc03983210086 0x7361738271039a)))))) (q (q (q (q (q (w 0x83454481a901e9 0xb9c190804304fa 0x35da0e6c1cd017a 0x9c6561850d0d26) (w 0x59434985f71471 0xee4138886a8773 0x9c65fe8bbd09aa 0x28b468a85b909f5)) (q (w 0x9c61388a091482 0x9c6138892f142d 0x9c459986ed03c5 0x1cc0e6841304fa) (w 0x15dc2be85810a8a 0x2a220e6c03d0ad6 0xc8460d82c9077e 0x99c0f1427180e6))) (q (q (w 0xed41dfcae10773 0x80c03983211836 0xed60e680b104e2 0xee60398b330771) (w 0x2c41388203077d 0x2d42101c073039a 0x101410189670846 0xb9c45480430076)) (q (w 0x7340588c1b0322 0x72456a80730642 0x734058804304e2 0x18e4514403b8642) (w 0xd5c59642039aee 0x21fc57a8abd0aea 0x28e44f182031102 0x25f44a28a291426)))) (q (q (q (w 0x12e421c42038d26 0x80c2f78b9b08a6 0x6423b813102aa 0x9940f141558996) (w 0x2b6c0aa81371606 0xb341dc8719015e 0xa6413e8c45076a 0x306c0c681910076)) (q (w 0x73401080b11152 0x151403983210086 0x15ac17385770afa 0x179a01dc03d0b02) (w 0x2cd46f582d30926 0x15f4190827d16fa 0xddc173803d0aee 0xfc201dc03b0e5a))) (q (q (w 0x381a01ec71f0e42 0x42405e80f5084e 0x2a2437388eb0322 0x305c16d827d15aa) (w 0x10c03982e70076 0x7ac0e8403b8642 0x9f41908ad51512 0x114a039c0430076)) (q (w 0xa4661868f0e06 0x37dc0c285770212 0x90412680a5079e 0x6440398057049e) (w 0x9f456a8a8911d6 0x10c1908c170076 0x82c13b81d08053 0x61c0fd4073841a))))) (q (q (q (q (w 0x1c6c38b86f2814b 0x4de2098a9a81eb 0x282a0aac66710dd 0x11345128a2f0b52) (w 0x73634f8a42830b 0x38a2101c00d16ed 0x36460042658e4e 0xb6e1ff89fa84e3)) (q (w 0xb9e51286bf1441 0x27521abc8ef1489 0x3644ff43b59256 0x17fc0b2427184e2) (w 0x284426a8a028773 0x26040f58474877f 0x108e38e84f709f2 0x289221cc6e70935))) (q (q (w 0x272a229ca450be6 0x17dc2f889d700b2 0x21e4253846488ab 0x11de00380950b1e) (w 0x21ba04bc0971515 0x25c05b82af14e2 0x120c3df87ad0fba 0x1d34285823b028e)) (q (w 0x2bd456184d716f2 0x25d402c898c812f 0x125e092851e855f 0x324424dc0e119bd) (w 0x33c40c3853e894f 0x1c5c38c84af8976 0x15a42168ae90fb6 0x14e40c38cf0898b)))) (q (q (q (w 0x374676803889f7 0x16e4522451f81c2 0x158c58c4537941a 0x15e43938b1a8ad3) (w 0x18a634985e28b1f 0x199626f866510dd 0xaf2381c793180d 0x3c0e945078a0e)) (q (w 0x4c008803715ae 0x11020e9c8eb002a 0x1d6e5ee84418bfe 0x1f566f781d31141) (w 0x1ca3edc6d30ecd 0x44190803711d6 0xd02008c013002a 0xec3ea40138baa))) (q (q (w 0x74c31440118022 0xde4378ace802b 0x74c2f180111be1 0x178e362874c8683) (w 0xd6c3a746298b82 0xdf461b46c78d8e 0x74e65081d286fb 0x16c12285e7014d)) (q (w 0xdb41a58b0f00ae 0x12ec3ba40a7852a 0x1f561d78340848b 0x25a213cc2790e19) (w 0x200e4ac89851896 0x210e4eb8bf51391 0x2c12443c54f0c71 0x14c49448a18642))))))) (q (q (q (q (q (q (w 0x162a019c0310066 0x38455146a98d52 0x33c1e9850e91d7 0x335465943d38f46) (w 0x17fc5aa8bda9257 0x2f6c5568bdc9293 0x260626b8be692df 0x149252dcabf0c55)) (q (w 0xf2228ec51d0e32 0x2892292c795159a 0x1b9c1a04a6b8bfe 0x1b744774a6f8dd2) (w 0xdc41ca83ca91df 0x2a6e34f89fc94e3 0x345a556c1270b45 0x1dc1a04abf9c1a))) (q (q (w 0x336a03ac07500f2 0x9f4103407799c2 0x2b3e0f581c900f3 0x1f924a4c4dd1291) (w 0x13dc03a47e58312 0x2aec66d44f789f2 0x2b740ac8dea89f3 0xc5413e8793166a)) (q (w 0xe541a0415986ee 0x2bee1ca834495ab 0x2bfe4f985f313f9 0x73a582c4bb19e1) (w 0x135c21e4b0f849e 0x14fc27d853a9633 0x19ac218853b0c1e 0x109c203844e9637)))) (q (q (q (w 0xe841cf80149667 0x2d463ce8df4802b 0x2d564e6862b13c1 0x33025afc22b1bcd) (w 0x9c453f88d901da 0xd12076cb53063e 0x17cc5e248d986ce 0x2d9e312834096cb)) (q (w 0x25ca5cdc8f90f4d 0xe8c4894bc5949e 0x244e0c483408747 0x13d627a84f300e9) (w 0x2602600c4b50d75 0x289c506865b0502 0x2e044e08a3913ae 0x1db45e98a42980b))) (q (q (w 0x1d3c603c8c3157a 0x2b6e1a7838315b6 0x135c50c8af11415 0xdac4df4c1189ba) (w 0x21bc144828113d2 0x1dc432d88d51822 0x28bc51b89d50be6 0x30121b5ca45144a)) (q (w 0xecc3a38579030a 0xe0c56d836b06ea 0x3494617839b069e 0x62437e86bd00a2) (w 0x1af46b8436b82f6 0xc6460e437593c6 0xf3c483837515ba 0x1c0437e8383072a))))) (q (q (q (q (w 0x3240c2431982f6 0x169c0b08d25185e 0x3260bd81890302 0xdd6144893f1285) (w 0x1af41c180c918f9 0x279c1918e128193 0x3cc4c843b38d26 0x356a3a3c6970d7a)) (q (w 0x1af434987470646 0xf3c06483b3120e 0x1c0437e8383072a 0xd041b5831902f6) (w 0x30e435b86e30dc2 0x32636f86dd0d9a 0xc6637186e115a9 0x26a41918c0701e5))) (q (q (w 0x28e41c189c10d2e 0x2b7449343b393d6 0x28e41e783190766 0x1c0437e86bd0192) (w 0x1b841a0836b02f6 0x1b3461c86b70dc6 0xd2a064c6df0dba 0xc8c5204319852a)) (q (w 0xf3c34b89a71ab2 0xdac0648a3702f6 0x1c0435b86df0682 0x1b8c37086dd0dfa) (w 0x792064cc390d9a 0xd021b5c65b0cc2 0x11d21d9c6e10dc6 0xfb223ac01b0cda)))) (q (q (q (w 0xc241cd807919a2 0x33d235bc1f104fa 0x6c35b46fd861e 0xa4c27c46b794de) (w 0x7c433586b70606 0x25cc3be8aba89f3 0x203235bc1f117f2 0xc3c35b46738ce6)) (q (w 0x11e627c84790e8f 0x13e625b81870681 0xd02151c2a300e9 0x12ec0fd46178c2e) (w 0x185e30a86168efb 0xa6614b829900e9 0x31742fb80591381 0x7b43b049079366))) (q (q (w 0x1e543b241ed8ec6 0x274a493c3770ec7 0x15f432b493f8106 0x2943014adb8336) (w 0x342a301c6e50dd6 0x1d0c3af4bf984ea 0x177c26686d70ca6 0x14960cd839b0a4a)) (q (w 0x268a1bcc379190d 0x12ec3294743906a 0x2fe42928341098e 0x10fc1dc48358336) (w 0x2fbc18f8b530a16 0x26644ce89a90b5e 0x182430a899b1092 0x15142b385730bde)))))) (q (q (q (q (q (w 0x2b6c32b8653132e 0xee64d3819b098e 0x18560cd8c971811 0x56c5c5cb8b0701) (w 0x18542be88c50212 0x37c1e483cd0492 0x20d41dc83410736 0x2e2a084c19b17f2)) (q (w 0xf340af82498492 0xe6c06f85250792 0xf321dcc1090336 0x9260af819b0492) (w 0xe74292cb811351 0x169c1a782490706 0x36a2124c9a70212 0x2f6c3b7899b0bde))) (q (q (w 0x1eec4ce88c3157a 0x9ec4d489950b9a 0xf3c1c1839d0722 0x26444d382490792) (w 0xd0426381090b4e 0x9260cd8bf90772 0x26a21bcc3791759 0x18561c1839d12de)) (q (w 0x2d4c5ee86eb1351 0xf241a78b791192 0x269c2e6899d0c2a 0x149230ac54b06f2) (w 0xf3402c834f0706 0x15c13d85eb079e 0x38c4cd861500b6 0xee41a08249019a)))) (q (q (q (w 0x269c2d38bf91332 0x9260cd810906f2 0xf341cd86110681 0x9242b985dd04f6) (w 0x1e740cd8bf90212 0x3292084c2f31296 0x6342c342498f26 0xd6413d89a3078a)) (q (w 0x266c2fb854f00ba 0x267c4d482f3164e 0x4a412489a70b4e 0x26541c8829b19d2) (w 0x252c0848059003e 0x1394664864886b3 0x16641ac85cf0e62 0x252c124873319d2))) (q (q (w 0x42402c801f132a 0xde61a7857a86b3 0x169c12489a706b2 0xa6c593899b0bee) (w 0x7c4ca839105e6 0x267c02c89a91296 0x16e42bd42498212 0xd664cd85f71332)) (q (w 0x18ba1dcc6bf1345 0x1642ce80910976 0x11ac1dc452589d6 0xf0c46145258a4a) (w 0x269c1ac85250e9e 0x266c1a7837106ce 0xe44179829b164e 0x26a44a5801f132a))))) (q (q (q (q (w 0x924084899f00b2 0x4bc53784e48493 0x7c4ca824919d2 0x92608480591296) (w 0xe4412480db05d5 0x16400f89950536 0x36e084894b05e6 0x1ec4066875b1351)) (q (w 0x153c0fc824985de 0x267414d8b271336 0x97c1244359933e 0x42417983588a4b) (w 0xd664a5839101b6 0x14941ac81af0491 0x266c2a780db133a 0xe44084899f164e))) (q (q (w 0x926179894b0536 0x9241accad914dd 0xd22124c94b0536 0x1d442c6834f022a) (w 0x2eca1a4caf510b6 0x16ac1a4886b1206 0x137412488d9134e 0x2c9c4cd854f0be2)) (q (w 0x252c179829b0722 0x36c4ce8109133e 0x2ecc3ef858c8493 0x23244618b531072) (w 0x17c42d5849f0f76 0x1bb4301434989ba 0x153c1a489a717ca 0xd261ce899f0a4e)))) (q (q (q (w 0x266c37686e50819 0x265400f839d0692 0xbcc06d899d0492 0x4244c882f71296) (w 0x9d41cf83cc81b7 0x66c3ce83ce8213 0xe607280388493 0x32541a381b3045d)) (q (w 0xe841e540e582a6 0xd2637683408367 0x1036376861711ed 0x2b4a057c0af00e9) (w 0x186a24fc78b0e4a 0x1bb43ea45258cd6 0x1bea2bdc6eb081a 0x264a2c3c07d00f6))) (q (q (w 0x179c23d45998d46 0x266223dc05b00ae 0xf3a301c99d09ae 0x177c5664615963a) (w 0x18be141880c8c37 0x29d2224c45f0891 0x7ac55446498b52 0x1c8438e86f28e63)) (q (w 0x9ec12188fa8de7 0x13461c284d08487 0x26623adc6a3133d 0xeac1a0478b8d46) (w 0x19ac33680748757 0xc4407a87448f63 0x2e3c12381d08e8b 0x60445047d59146)))))))) (q (q (q (q (q (q (q (w 0x1ba425a814d0682 0x2424211859d0b3e 0x3c3cc827d1c3e 0x211c1938059003a) (w 0x334c013801d90ea 0x272225ac58f0847 0x1f5222ac9cd08aa 0x16c4bf47d58622)) (q (w 0x1ec20e8c6f103a2 0x5da060c71f0182 0x14e45c346f18312 0x624548453999e6) (w 0x1ec62b68a53116e 0x294c3d888c70a71 0x14e6189856d116e 0x14e43908b5909e9))) (q (q (w 0xae229cc31301c6 0x37463742b99672 0x1ec61cb83c881bb 0x17dc3efcb3f10b9) (w 0x17dc3ef888c906b 0x231e2d58b649147 0x221a43ec4dd10f9 0x32020a5c1450296)) (q (w 0x20f420149038476 0xb140c784a10fde 0x5945c188870c6e 0x56461b42c58a9e) (w 0x1554286415986ee 0xa8415144a18e26 0x13544328b0c8543 0x158c21b42a38a96)))) (q (q (q (w 0x1d221bc53d0a86 0x28c23f7c7f5102a 0x17c450c45378a6e 0x29623faca25145e) (w 0xebc4b348158086 0x5e00b8134875f 0x1d200cc0190269 0x13bc03a4135853e)) (q (w 0x4c60988074853f 0x1d205ec0bd00e9 0x2ec03a40bf817e 0x3a607480748177) (w 0x4d203ac12b00e9 0x13b414f412b853a 0xa7e67b812a826b 0xe8a276c1871219))) (q (q (w 0x13ac49543a38536 0x20f62798b1a89df 0xeda1f2c4f707c9 0xa741ee43b780ea) (w 0xf762a3841e853b 0xba20fc0271b91 0x17dc3ab402f8e66 0x19ac33680a28eaf)) (q (w 0xa1c05982bc8147 0x339c34989e290cb 0x1c944f3871b0e2e 0x1c944f3895713d2) (w 0x2daa484c9c313d2 0x2bf204bcac3012e 0x5a431c490d8076 0x5a40c7492b8bfa))))) (q (q (q (q (w 0x278c673895682d3 0x270c38d87170d26 0x25be34b8402831f 0x223417e8bd114c9) (w 0x2b0c57a88f907f6 0x334035886b16a6 0x2cb41c1831305d6 0x24b426a85470bee)) (q (w 0x5e438d88f112ca 0x294e4f5872713b6 0x22dc25b81890c59 0x38c59388750a7e) (w 0x1c6418985390ada 0x277452cc7270e36 0x35bc4f089c314a6 0x1d2c0c789e70e4e))) (q (q (w 0x18946664a539212 0x38c175873b0a7a 0x189638d87190e72 0x18941d6862310bd) (w 0x261c3be43ad8e32 0x270c52983ad1c16 0x2962312c18f13ce 0x3c4ec43ad875a)) (q (w 0xeb44ee888d07fe 0x276c31288d7063e 0x24240c789e70e4e 0x270a0c7c9c313c2) (w 0x1d320c7c18f1162 0x2bd42e082a30906 0x15a21d6cb0d116a 0x374a2b4c61301c2)))) (q (q (q (w 0x36dc4d6827d06ee 0x42312c9c305ee 0x12ec47d83cb04d2 0x2cd45c48b510332) (w 0x133c38686cd0db2 0xc241e3401184fa 0x1a42324739873a 0x16342c584770242)) (q (w 0x162c1ea86bf09ae 0x8ec3df88450fce 0x142c3a6848312ca 0x16a42868751028e) (w 0xf32034c8f109ae 0x279a1eac19b0616 0x1a44f444658d3e 0x17c41f38c2c80d3))) (q (q (w 0x11de42389e087cf 0x11dc31980271add 0x1e844ed447789fa 0x11dc4ed857908ee) (w 0x120e33487ee88ef 0x20d470a826d13d5 0x1d044d6818f0502 0x22341928aab0f32)) (q (w 0x9ac4ed847707fe 0x347c4f0802713d2 0x27642bf856d13ba 0x31ec2c0854504d6) (w 0x9b607a85e4831f 0x11de38d871719cd 0x279c38d874712ad 0x25a2f2c9c3031e)))))) (q (q (q (q (q (w 0x24344d646698b5e 0x1a8439b899505ee 0x22ca39dc18f13ce 0x1b944f5873b0786) (w 0x27740c789e70a9e 0x27921e1c5e513c2 0x276c66b865d0dba 0x1cb4395862510c2)) (q (w 0x18963ce818f13ce 0x18342d3809713bd 0x25944968dc315b6 0x27a4267879d11e2) (w 0x1d4413d8ba88e77 0x19542d385dd0312 0x1cec4ed856f192e 0x133c0ca862513d2))) (q (q (w 0xb544ee879d14de 0x22d457a83c30bca 0x9ec305870c8c4b 0x325c6e185dd0312) (w 0x66c3ce8a6f099e 0x182e2a2854b13b6 0x27740c789e70c4a 0xec4d646258786)) (q (w 0x63c4f382f71b6e 0x182c39b473b85aa 0x27740c789e70c4a 0xf0e2f2873b0786) (w 0xf0e1e18719094d 0x10b438c84af17d9 0x63c5e345e58e2e 0x22821e1c3c313c6)))) (q (q (q (w 0x5ca305c19b0f3a 0x1192312c2f70502 0xf0e1e189d9031e 0x32d4232c6ed0c2d) (w 0x6ce0ca81b28e77 0x156e2ad84330a75 0x2a6054817f0031 0x2a6054817f002d)) (q (w 0xd023a3c1851159 0x21ca3d0c3990736 0x2d823f3caab100a 0x26fc17d8873001e) (w 0x27da3f3c9a70fce 0x1afc50347ef8d7e 0x21cc0078b76908b 0x1f9c1dc8b4d05f6))) (q (q (w 0x1d0438d835890bf 0xed4439879910be 0xbcc5a682f505f6 0x2aac42fc7e70772) (w 0x23c635f8a149163 0x28aa484c57d192d 0x1394439490d8d7e 0xed414983591162)) (q (w 0x217c458887305f2 0x24323f3c7e70772 0x1b2c3e6485f8bee 0x10c409547cd8d7e) (w 0x22c60718bc512e6 0x10ce21884330a3d 0x13d2065c4930195 0x2c1228fc71d14aa))))) (q (q (q (q (w 0x14fc29d80e101ba 0xc3c458492d8a3e 0x55614581549163 0x1714211801f031d) (w 0x29624c3c0591556 0x1bd471483e30efe 0x279635f8d8c9387 0xed43bf84d106ad)) (q (w 0x1d2c2b689c307c6 0x16ac25a82e69387 0x18cc3a5885f097a 0x1ecc26b895e897b) (w 0x2fac39386e5108a 0x257e3a5805905ce 0x108a4f5c79916b9 0x23c44e182e704ca))) (q (q (w 0x1d2c4af8357097a 0x12f635f8a3284cb 0xa9c3198059003d 0x2bc4478495f84ca) (w 0xb9c2d586429387 0xee41aa828312be 0x9963a582650fce 0x1fba321cbfb0df5)) (q (w 0x18641a046fb8d3e 0xa7c35b495f8c3a 0x1d72503c30f13ef 0x1d762168bc109ea) (w 0x21ca529c0df14dd 0xc4c6104a558d42 0x1a841dc4aa98f2e 0xbac1898a5495a7)))) (q (q (q (w 0x1d2c50383b90f42 0x29563f78a530256 0x211415185a71aa9 0x15f42278b3307e6) (w 0x23c450387e7099e 0xa8e3a584270eba 0x243258dc54f18a1 0x1f9c4398b1b0546)) (q (w 0x33c43ae88f1140e 0x109c37283570cd6 0xe946ba42a38e96 0x2aa400f818f0536) (w 0x33c437282a31556 0x281c52a866b084e 0xa8e37387ef14a6 0x21ca529c6a30771))) (q (q (w 0x1d2c52ac2a30d3e 0x279637a89e49553 0x294c18880f50e81 0x1e5e55482a30f2e) (w 0x2c040b5809705cd 0x1d2c42289870b72 0x359409d890d0a4e 0x236c18f8b53110a)) (q (w 0x2f3c2a688d711aa 0xd5c151890d10be 0x1e5c554874b0dca 0x25c29c88f0812f) (w 0xd0204bc74b14aa 0x1672151c60f0c26 0xd02258c4b70962 0x4bc53444b795b2))))))) (q (q (q (q (q (q (w 0x1e5e2f985168a9b 0x1cdc3f380290df5 0x1c1c2668a708df7 0x1f32383c1950f3a) (w 0xb9c5b58601028e 0x1d442ee85cd108a 0x1c342d3854504f6 0xe2c38386530caa)) (q (w 0x1dac3b68d870bde 0x2b0c57a8abd14ce 0x1af43a588b51166 0x6543ce81630d92) (w 0x184c0928b9e828f 0x15442ab88f1108a 0x20fc5a645518a8a 0x1cdc17982f7079e))) (q (q (w 0x133c26687ef0aa2 0x51c569827d0e1a 0xed435e879d032a 0x1b941ab8a6f012e) (w 0x30d45a641478e96 0xe0c1c5854d0f9a 0x1dac3b68d870bf6 0x2bd455e82e714ce)) (q (w 0x1d2c45a88b30f2e 0xed437d81630d92 0xd5c537807d012e 0x51c486874b0dca) (w 0x211447587ee8a9b 0x153c2aa855911e2 0x29bc0a3890d0a9a 0xac46a8bf4828f)))) (q (q (q (w 0x6144788a7f01b2 0x2bcc0078b5d108a 0x1e643728357108e 0xb9c5558b4d0502) (w 0x25c1da814710e6 0x2bcc4c3402b8e96 0xac04bc799108e 0xae3a5814710e6)) (q (w 0x36637686eb03a5 0x12f20a3c6951465 0x16d461941d38056 0x9f4267870c876b) (w 0x1a4c0e944bd8f3a 0x1efc1968cf88a9b 0x21bc2c68167013a 0x14b40a588871bb6))) (q (q (w 0x52e42d854f09ba 0x52a0b3c62316cd 0x2d3c44287510476 0x22d445988bd15ea) (w 0xd020a5c5f10b56 0x13d40c888b71276 0x10c14e8b410eaa 0x223a14ec3090ad6)) (q (w 0x43a2a8c425080e 0x1afc0a345cd817e 0x21cc015800f0fde 0x2dda0a3c74b0a9a) (w 0x2d340bc8ae914f6 0xac2f8826511e2 0x17bc3cc8227031e 0x164173854d10e6))))) (q (q (q (q (w 0x1a543f742658e96 0x74c132890d191a 0x9963a5854d10e6 0xd5c3cc85f71385) (w 0x1d2c2a6887304ca 0x3434b83b88d7f 0x74c35f890d0ae2 0x74e3a5854d10e6)) (q (w 0x17cc4868c8d13c9 0xd5c0e9887505ce 0x1534439802b04ca 0x184c4c7402b8e96) (w 0x32dc1f5834083a7 0xc9c2cc426582ce 0x3c09d89c50402 0x8061d587748277))) (q (q (w 0xd02173c66b01d1 0xd5e1d083278dd6 0x9a46a243ab873e 0xeae1d587748773) (w 0x63a2b8c4650f02 0x8022ccc01f0b8a 0x16ac6d246bf8c2e 0x1d5639387228df7)) (q (w 0x1e0605c8005177d 0x21aa3e6c0c50a39 0xa623f3c1651ae6 0x38623f7c293122e) (w 0x109c53c4845801e 0x221e5988cb890bf 0x257c3d084b10a85 0x12c6184823705d6)))) (q (q (q (w 0x223e126815b00b9 0x171c097860d1731 0x7d45a382ea91d7 0x2ab423780ae83eb) (w 0x23c627b815f02b6 0x2436330828f0ff5 0x2a0a48bc1d705c5 0x12cc2d1498f825e)) (q (w 0xf321f2c4f707ca 0x9d43ce819b04d2 0xf5e1eb8c8e9387 0x2e6a4f2c0591279) (w 0x21bc48e88e10cbe 0x6946a44a338506 0x28cc3f488090246 0x18402f80471052))) (q (q (w 0xa0c4378af501e6 0x2cc33c82be8fd3 0x3cc408886f0fd2 0xa0c1aa85af15ea) (w 0x2c7c17b89608fd3 0x135428089710576 0x20441aa82830fd2 0x16bc4ba85b912f2)) (q (w 0xbd443189608fd3 0x204437a8959117e 0x25e43f489850afe 0x1fa657a87bb0b72) (w 0x260a431c67f1539 0x25842418a338d26 0x12c023804905ee 0x13ac031806100be)))))) (q (q (q (q (q (w 0x15342d38bff10c6 0x2bd41aa80f30ea2 0x120e3f4896d1022 0x2082431c67901e5) (w 0x21bc26e89710a0a 0x25b41418a9d10c6 0x2ae44bc88110fd2 0xd5457a848312ea)) (q (w 0x208634f89688a0b 0xbcc0cd8573154e 0x25d455c89790a0a 0x25b457a83550906) (w 0x20446c189590fd2 0x120c35e80f28907 0x12f4410448395ea 0x153c52b8bce8a0b))) (q (q (w 0x218e04280870bee 0x18145f984b112c1 0x2c8c2cf8057022a 0x12c603d832912be) (w 0x11ac258886312e1 0xecc4bc83550122 0x25e42d58975055e 0x360c4ac88290a0a)) (q (w 0x1af438d87191022 0xd543a885a70a9a 0x2bd43f4896d01e6 0x2fc0f482068963) (w 0x202410e450597fe 0x14144ba858909c6 0x19e42d3886f04fa 0x1d445e486bd0a9a)))) (q (q (q (w 0x23844148af501e6 0x25643f4896d123a 0x6f40dc82f31b06 0xbdc4b08049057e) (w 0x12c424180b10576 0x120e40883550506 0x2634423858f00d9 0x25b4241898500e2)) (q (w 0x1a9c0a344838fd2 0x1d2c0c287ba8963 0x2d2a282caf5108e 0x211c1aa874b0dba) (w 0x1416282887515ea 0x14123f4c0670245 0x12ec378450584d6 0x3cc36f81468de3))) (q (q (w 0x67c6a4480995ea 0x2982271c58909c6 0x185a431c94d1222 0x12c407948e18212) (w 0x8d46dc44b195ea 0xa0c2718caa846b 0xd543a880f31052 0x1fa40d244e395ea)) (q (w 0x48c0b78db9168a 0xa0c28080b310de 0xd543a880f31052 0x8742d78af50d1a) (w 0x1fac3ee880b0f02 0xbf447c87ad0f8e 0x8424188290506 0x1d440a480f3090a))))) (q (q (q (q (w 0xd5415f8af506aa 0x3cc0a386a71022 0x1eb20d2c28315ea 0x121424187dd05fa) (w 0x2bd41aa875101e6 0x69428080990172 0x2bd43a881490042 0x20441418355057e)) (q (w 0x6963ce83d48173 0x182c4e643d584fa 0xa9c17d80db05ee 0x12ec0288c2e8f03) (w 0x1fa60cd824917f6 0x120c2da84e30f85 0xd543a884850046 0x2e457a80f30472))) (q (q (w 0x23e64088d828b6b 0x162400184b10439 0xaec28081bb0b6a 0x202c31988291022) (w 0x19e443782390f8e 0xd543a880f3090a 0x120c05c802315ea 0x137c3d544b18506)) (q (w 0x874437880b09c2 0x20a457a8bc90cf2 0x32623d5c2390046 0x16240dd812300ca) (w 0x36e45a2819f0142 0x21bc06d88a10706 0x66c47c86790962 0xa0c15386330f3a)))) (q (q (q (w 0x1eb43f587bf1052 0x1d4424282390906 0x8c57a80f306aa 0x2f2409941bb8172) (w 0x19400189411572 0x5bc11a40018002 0x874050812300ce 0x1fac41482831792)) (q (w 0x8c3e3880b0f5a 0xd543a884850906 0x2e457a80f30472 0xce41c481228007) (w 0xc002819f066a 0x19e443780010b6a 0x1f1c3f5880b0376 0x120c41482830f5a))) (q (q (w 0x121405c82390046 0x2bd407983550ea2 0x1e943d58a108003 0x1e040d289411406) (w 0x36c1c1819f04fa 0x23e419b8d4905e6 0x16fc3468141088e 0x3cc3a885a70002)) (q (w 0x2bd41aa8283054e 0x605c88291022 0x1e740cd838304ad 0x111c516833705e6) (w 0xca409c85bf0282 0xd543a58283054e 0x19e28288291022 0xaec43785011bd9))))))))) (q (q (q (q (q (q (q (q (w 0xe140e1867905fe 0x20943ee88110506 0x120c00080670f5a 0xd543a884850472) (w 0x2e40118af501e6 0x138c001886e8143 0x14144a682830cf2 0x8e401184830f86)) (q (w 0xd543a884850172 0x36e40cf8af501e6 0xd543a880670142 0x405c882915ea) (w 0x15cc2b38d848003 0x8e2b78c968007 0x2a6a033c4bd00a2 0x6e42828a4315de))) (q (q (w 0x28640480010172 0x2e61ea87e90f41 0x290c0508d831351 0x204428288090002) (w 0x83c0d481d08143 0x1e6413e8ad7063a 0x41c5c941338646 0x232447781330ea6)) (q (w 0x2afc456831f1472 0x745228537128e 0x2834013879904fa 0x286c422832313fa) (w 0x762bc85810ada 0x1bd400e800d1089 0x27f40e6801d908a 0x4e618b82488267)))) (q (q (q (w 0x18e20a0c1950765 0x74629419f8946 0x73620385208377 0x2a20e8c00f12d1) (w 0x15b44b8421d989a 0x25e44c68d650bee 0x211c4bc42358a8a 0xe3c35181d08473)) (q (w 0x1cb41bb8d2083a3 0xa6c65442578526 0xc1c0e481348647 0x9f43ce80b88393) (w 0x1e7408483568173 0x256401d88208213 0x2e3c519430783a2 0x12434f89690086))) (q (q (w 0x18402f804b008e 0x256413e82f300c6 0x257417b896103a2 0x17dc1574307860e) (w 0xc1c3a442af8be2 0x31121abc2af060f 0x1b5c566438f8642 0xe3a008c4bd0022)) (q (w 0x1bac35f438f84fa 0x194a1eac7850dda 0xd040ca81b300a2 0x185c25e827d0dd6) (w 0x25620d9c4cf0dda 0xd5a223c1d1071e 0x111c41043578a9e 0x120e2ec887a888f))))) (q (q (q (q (w 0x195c2f7854517e1 0x2342242c6ff185e 0x111c0e889590d1e 0x1a4c4be869f12d2) (w 0x25642ae892c8947 0xd5c4b8842d03a2 0x1a4c4be84a312f2 0x327a258c69f12d2)) (q (w 0x25b42aa83070bde 0x25c427a842d0962 0x7ac34f896906ae 0x7444ac869312fa) (w 0xc1e2518979088e 0x25621abc6e51319 0xc1c4c281d10b1e 0xc1c0138984888f))) (q (q (w 0xabc52b8b2c8947 0x2562157c085010e 0xc1c4c281d1001a 0x12c618389850ada) (w 0x17fc423863b12f1 0x261404280870b5e 0x128c4c48357060e 0x8e2271c4b112e2)) (q (w 0x259428288d5165e 0x25b427189750b8a 0x26241ab8307130a 0x163c25889710946) (w 0x7444ac8307130a 0x141448789648473 0x8d415788810706 0x128c4c4876912f2)))) (q (q (q (w 0x1514258897106ae 0x256411c89610e8a 0x15fc183898503a2 0x261411c89610e8a) (w 0x8d60e88959060e 0x261411a8aab12b9 0x1dfc4014235860e 0x15c44bc854707ce)) (q (w 0x260c2588971010a 0x12403180470096 0x16bc0e8805f00c2 0x261411a887512ea) (w 0x25b42518989060e 0x4dc0b24239888e 0x2d4c2c08043111a 0xf9c4418969063e))) (q (q (w 0x2140438547158a 0x12c4c181d112b2 0x1840248063008e 0x128c4c485af00be) (w 0x8e44c685ff12da 0x8d4223887512ea 0x12c44b88307130a 0x11c37a8978808f)) (q (w 0xc1c4c281d112b2 0x1262e08c6a808f 0x12e53384550ed5 0x288a02fca6b1431) (w 0x9c5ca4061804e 0x2161bb8c3680c7 0x28d434b82d31349 0x1b3401384cb0dba)))))) (q (q (q (q (q (w 0x201c5394087959a 0x9c6bf41378f26 0x263c22580d483a3 0x165413d834116e6) (w 0x29cc37086e3026e 0x1c6c38c87650666 0x1b740e880870ec2 0x1b340138085137a)) (q (w 0x6245b742358f26 0x11ec0a083cb0766 0x744043833304f6 0x279a11cc7930dba) (w 0x1ff43178281127e 0x17cc2c5887710b2 0x2eb402e8a2d02a6 0x8d403084d70472))) (q (q (w 0x196c1998a0908b6 0x1b7c52187650b4e 0x2144de81d1010e 0x9c51a86cd0f26) (w 0xd1c4f342358dba 0xa0465f8383070a 0x54c2f98ad913a6 0x135c5d6805d145a)) (q (w 0x90c0a08b6e8473 0x2824030823908f6 0x1c6c3b2865b0666 0x1aec51a86df1486) (w 0x1d8438b82350766 0x26f436e81d1010e 0x1e4c3668027010a 0x354663844a8283)))) (q (q (q (w 0x29cc09b898f0486 0x8d435d83b30282 0x1c6438b87650666 0x74404387610e36) (w 0x9c04289bd0dba 0x353a06ac7930d9a 0x279c1418cbf15b2 0x29245a98c26826f)) (q (w 0x109443b8413142e 0x45403a887907e2 0x4dc1158dcd068e 0x135c37083b30be6) (w 0x125403086bb145a 0x354009848d0bbe 0x1c6c36f85a71486 0x1d843b287170e32))) (q (q (w 0x28d40e8865b010e 0x21450489bd0dba 0x1b3401387930666 0x1d648389b68027) (w 0x34dc4f7855713fd 0x27a45bc89de810f 0x28c16640d593b6 0x336c1818acb1576)) (q (w 0x253209bc29303e2 0x15c44a041418d26 0x7462ff85f1003a 0x2482115c6f51241) (w 0x1a5434b89311896 0x8e617b8928846b 0x59a121c7990281 0xc0e5b882af8dda))))) (q (q (q (q (w 0x5060a082430469 0x15b41f186a31241 0x25143cc84c51262 0x27944aa42358282) (w 0x14ac03581d10487 0x223442e8b4f03a3 0xc401a802712a2 0x8d449c854909aa)) (q (w 0x8aa183c93507fe 0x9ac18389410d46 0x2ecc2fb82428457 0x90e01880350a62) (w 0x1d4431c847f1205 0x16e44468a4d18ea 0x19446f803512a2 0x25542fb887f1186))) (q (q (w 0x24e426a85470b76 0x11c49a885d046a 0x2ad4179803280cb 0x21c42f48065102e) (w 0x9ac49a854702ca 0x25044aa85f7006a 0x2492019c2351272 0x3082019c0331556)) (q (w 0x24c40198783064a 0x742019c8470456 0x9ac49a84d50a8e 0xcc5a788471282) (w 0xc401a82351272 0xce34f89308063 0x24b201ac031129a 0xd4032c42d0ad6)))) (q (q (q (w 0x10b428f851483a3 0x8d603289308457 0x2484183c0310fed 0x24e42a5816a8667) (w 0x8e20b5c031129a 0xec13e89251722 0x1940218939161a 0x248449a8031129a)) (q (w 0xcc0a08945060e 0x5aa11cc031129a 0x25144598b4f03a2 0xc1c49089350282) (w 0x184c537416b8472 0x2f145e082e683a3 0x8e6216830914a2 0x5044a2803914dd))) (q (q (w 0xe41878bc48073 0x7c43488bc10cd6 0x33aa01cc141128a 0xb9e0a08945053e) (w 0x35441abc66d1575 0x109c173830f03ea 0x7c414f80390856 0x25340198141128a)) (q (w 0x8d2019c3330062 0x5aa01cc9390ab2 0x153c01c423595f2 0xc44a68141128a) (w 0x2484018894d0e6e 0x23ec32a4039860e 0x29bc0ca806705cf 0x251413e879d099e))))))) (q (q (q (q (q (q (w 0xd40b5856f0282 0x248401c894100cf 0x19c1994039860e 0x25342a7824280cf) (w 0xe44598b4f0062 0x2552121c0671282 0x305449e80590ed6 0x22cc55e88b515ea)) (q (w 0x254403389410072 0x24e455b85ef046a 0x5044a280350486 0x1b742a6403982d6) (w 0x25340a0894500cf 0xe411a89510062 0x164c1ab80728073 0x24a4021829f03e2))) (q (q (w 0x249417d82f71242 0xc44a68141128a 0x1ce01c82f3006a 0x24a417c803b1241) (w 0xd401c80730066 0x2322018c031129a 0x12343a882230e86 0x137438e85a70932)) (q (w 0x102c4ce85210a3a 0x20fc4d3828909de 0xb3c4ca834f049a 0x35ec64d899b16da) (w 0x1cbc47f8577018e 0x2122019c03b062e 0x13943fe84d3094e 0xd65e4865d1192)))) (q (q (q (w 0x242201cc6dd09c9 0x16e44cf80738336 0xe44d141418b4e 0xddc4d3834f006a) (w 0xd844ca82890076 0xd601d89930066 0x26644ce860312ed 0x269c2d3892682d7)) (q (w 0x5ac5b5850d133e 0x5ae301899d1332 0x1a4c4d0866b10bd 0x266a11ac0bd0076) (w 0x29e425384131a02 0x4e4435899f09ca 0x2664472899d0cd2 0x90e02380310076))) (q (q (w 0x16e4526867d0fcd 0x4e44cd899f0bee 0x266453c8413085a 0x90c02c89a90076) (w 0x1c641648bbb048e 0x2db44d382cd0e2e 0xcc01a8317046a 0xec272803b1326)) (q (w 0x8d601d84e48273 0x1d32121c1411331 0xec57a824300ce 0xe42a64067846a) (w 0x17dc6e2899e8487 0xc1e4cd8b3f0bde 0x230c18384f1094d 0x1644d482430e9a))))) (q (q (q (q (w 0x1a42121c03b046a 0x15ac21685e516c6 0xb5c5ed43078cda 0x1b944d4833397ba) (w 0xec18b83071336 0x26640a0824286af 0xd5c4ce41418076 0x19c43588d50282)) (q (w 0xd44c98033046a 0x26a2033c1390076 0x2f5c0b589470fbe 0xc1c36b850916fa) (w 0x2db4058803309ca 0x72c01d88d300ba 0x269c18b872d0596 0x264c01a813900ce))) (q (q (w 0x270c15140358076 0xd2033c4cf196a 0x31c0e640358e6a 0x4e614c87210e36) (w 0x185c69f81890c61 0x32d44e183c900ce 0x5062be819b0f3a 0xd40b5c7ef09c9)) (q (w 0x23846e140358076 0xd20e6c7890336 0xec5d540358d42 0xc1e09c8c9a8487) (w 0x182430689c30681 0x34441a54357862e 0xa54164810d0156 0xd5e1ab8dc487cf)))) (q (q (q (w 0x5042f580c307cd 0xec18b84cf192e 0x20fc18383570336 0x12ec1a040c38afa) (w 0xd841e4839507cf 0x13240cd857d0caa 0xc5c4e185090186 0x1a3c0db80bc8857)) (q (w 0x8c42c384270d16 0x8b20dbc2c10586 0x1b741f488f30036 0x13e4318810d036e) (w 0x195402d844f0c22 0x12642be819b1a1a 0x5044e18adb091a 0x142406184c90856))) (q (q (w 0x30e3ce831706ae 0x235457a87511009 0x17e434d82c48283 0x15dc18341b78b5a) (w 0x153c0a38ac0845b 0x247c3158b5513d2 0x126424682230282 0x147438e81250b4e)) (q (w 0xd3c41f840b0a42 0x4e418382cf16da 0x1cbc2bb80c71af6 0x90c01a803b062e) (w 0x276c03489e0824b 0x251c5f8406993be 0x7b2111c7331492 0x8c63c9872d11a6)))))) (q (q (q (q (q (w 0x494111803b123d 0x4960618035128e 0xa5c14c8b0f0869 0x6ea111c2c9052a) (w 0x97409242c18076 0x27fc5e78a028587 0x35c48b42c5957a 0x286454584db019e)) (q (w 0x1f8c62888fd1336 0x22d40d187cf14be 0x2ac40b988bd110a 0x1cdc4598abd0daa) (w 0x344a167c0470062 0xeb43a8874d15c6 0x284451789050aea 0x2b0c0b98ab1059e))) (q (q (w 0x1b5455e88b515ea 0xc402387371166 0x22d45618a87059f 0xda45dd43578e6e) (w 0xa243bd83c30162 0xb141ab82cf0e26 0x1cdc45985a7175e 0x32ba1b4c7331492)) (q (w 0xb2405583ad92c6 0xa243bd83c30162 0x2af41ab82cf0e26 0x35ba1f4c7371166) (w 0xdaa1d6c289075a 0x34429782e312de 0x210440080b7000e 0x1a043d787cf0fae)))) (q (q (q (w 0x2ac1d68ab119ae 0xa9c05881490592 0x2f2c26a8b4f0daa 0x1cdc4598575157a) (w 0xc46b187331492 0x3444334007808e 0x2104085865b0293 0x335c1eb87af14be)) (q (w 0x2da426a8b4f1562 0x2af45e588b51586 0xc439b88b30aea 0x19dc3e7410b808e) (w 0x2a5a171c0470062 0x9543b583410bde 0xa246b7898f05c6 0x1c6c003850f0216))) (q (q (w 0x2b0c5b484d50e32 0x15d455e8bcb116a 0xfa46b187371166 0x1e3998a4906d2) (w 0x143c0858ab105c5 0x2b0c5b484d50876 0x15d455e8bcb116a 0x358c52487371166)) (q (w 0x88c166410b8e66 0xfa4003810b0162 0xb1421d87331492 0x1ccc52487371166) (w 0x17bc08a85a0800f 0xa241c28a5b066e 0x22d441485a71ade 0xa244f4410b8e6e))))) (q (q (q (q (w 0x42c1628751059e 0xd3c41f836108d6 0x22d457a88b3000e 0x1e3998a490e6e) (w 0xd3c1b0875113d1 0x3474015874c8217 0x2ac65783830ede 0x42c1ab82c90786)) (q (w 0x1c4c144877b0162 0x22d457a82c5059e 0x292439b88b3157a 0x2dc1e9402b8e66) (w 0x1a0452f852f0fae 0x170c3b6838b05ba 0x1ccc52482a716d2 0xa3414587131796))) (q (q (w 0x14b2055c0470062 0x1c4c2fb8b2d05ba 0x280c0558a2e8217 0x1ccc52485750216) (w 0x2ae6b18b4f157a 0x1f3c42081490f4d 0x2da433386630f5e 0x2d3c66b857509aa)) (q (w 0xc455e8ab11796 0x2c6c501410b808e 0x28f405586650216 0x2b0c003802b1ac6) (w 0xb0c39b88b51166 0x10ec3998a490582 0x90c01a803b062e 0xc1a003c1250186)))) (q (q (q (w 0x1c2bb84ef06e6 0x1a840194007824a 0x1ec2015c5770272 0xc5c0e6403386c2) (w 0x282c0db8a2e8157 0x9c451289a71432 0x2b0c0c287331492 0x22cc5a788b510b6)) (q (w 0x1d443fa88bd110a 0x22d457a818501aa 0x28042f88a028187 0x5c05e8bba81ab) (w 0xf1c0c8827b0032 0x2b941cb8033189a 0x1e1c02c831706c2 0x64413a8326802f))) (q (q (w 0xd3c3c383c9078e 0x268200cc0590186 0x352019c1d903c2 0x1f1405b86390ef6) (w 0x1f5c39b88bd110a 0x35602380310d02 0x3540268145033d 0x3440198681109e)) (q (w 0x1b9c0ed86ab0bf2 0x10ec144894305c2 0x22cc5a786d504e2 0x292439b88bd110a) (w 0xc4023849d0e66 0x27742f880688067 0xd0401989df13c2 0x641c1839f0742)))))))) (q (q (q (q (q (q (w 0x2bd442d80170186 0x61439b88b51586 0x10ec39980ab1492 0x16401d8317054e) (w 0xd412180070056 0xddc2848230802f 0x1c02c802b002e 0x1392003c2430076)) (q (w 0x662a08017885a 0x1c47f803b0461 0x3244272402b86ee 0xae12e802a8067) (w 0xd6003803b002d 0x8d2034c0f70a7d 0x2ae00384f1094e 0x14ec1f584290691))) (q (q (w 0x1bc0e740c38ad6 0xc5c3c383c880df 0xf1a06ac167073e 0x65c02e826f0f0e) (w 0x30c0b3839f01aa 0x327c00340c3862e 0xd2c69f40d5806a 0x90405483c502d6)) (q (w 0x2ac01d8057048e 0xb2403783170592 0x24ec25680f1089e 0xec18b80e10c5a) (w 0x2ac06188ff0ad6 0x14fc06a8035000e 0x1be01a80070ad6 0x64431680691275)))) (q (q (q (w 0x30c01a80d500de 0xd605580070ad6 0x13d416581cb1315 0xc5c01a87190e42) (w 0x12ec3164035800e 0x15ac0808ad080d3 0xf12037c53509e6 0x1a40c483c90e0a)) (q (w 0x62037c06f055e 0x139200cc56b01c2 0xb34037801919de 0xc5c38c872109ea) (w 0x2ac00388ff0076 0x432037c0d50033 0x1392054c19101c2 0x2a403480331826))) (q (q (w 0x1c2b5803b062e 0x1c8a019c0190156 0x6b40378033058e 0xec0e78019052e) (w 0x3762019c03500b6 0x114424483f1007a 0x14fc0788ad1080a 0xd400388ff0ad6)) (q (w 0xc5c01982c90032 0x5e003803b002e 0x17bc00cc76b123d 0x50453780e10a82) (w 0x15ac272842d0dca 0x2ac00b834f030a 0x1c47f803b0056 0xc5c2b58066802f))))) (q (q (q (q (w 0x279a003c007002e 0x248c0f640179ac2 0x27ea015c72d06da 0x11c5ce40338d3e) (w 0x11c3df40358062 0x19e02387c0807b 0x13a037c0470f85 0x11c3e3404f808e)) (q (w 0x30e02387ac8157 0x35602380310d01 0x3c6018804714bd 0x1e9a07bc0310f3d) (w 0xc455241018062 0xc43d1410b808e 0x4e601887a8824b 0xf82004c0310011))) (q (q (w 0xc43e241418062 0xc4023890a828b 0x11c01889368293 0x6de0238a7c82d7) (w 0x33a0e5c0311931 0x11c44b40cf8062 0x11c41841cd8062 0x2060238080839f)) (q (w 0x207a0ecc0310521 0x11c53241db8062 0xc422441e18062 0x11c3344223808e) (w 0x11c64040318062 0x11e02388628463 0x26d211ac0f70079 0x27c2120c9b309ba)))) (q (q (q (w 0xf2121ca1f174e 0x38044e9425592f6 0x88a12ec94b134a 0x164511426f8b5a) (w 0x28b450b8d150be2 0x2a6423483708513 0x13ac66a822f0122 0x172117c01b00f6)) (q (w 0x246c2358d7d11e2 0x2902145c12f068e 0x4143b5428d9792 0x4165218a3b1946) (w 0xd341db81b50e45 0x1f430f8189025e 0x62148c4eb0542 0x97439b88b3157a))) (q (q (w 0x116c2f7810500f2 0x1c3200cc72f00b2 0x123c00c83bd0776 0x6603e84710912) (w 0x34f43508bd51345 0x15146918b09020a 0xa4439582f10032 0x18742f788eb00b2)) (q (w 0x30fc1a7818702fa 0xedc0d581af0422 0x24422d812f069a 0x1f430f81891af2) (w 0x6d43aa84eb0542 0x187c0c4834d076e 0xa84097807d09d6 0x35e414580908033)))))) (q (q (q (q (w 0x13ac0c48187020b 0x246a00cc0190542 0xa8400c8db5072a 0x51c3a64019825e) (w 0x36ac0828208835f 0x13ac38d84ed072a 0x6400d812f00f6 0x33541128d98820b)) (q (w 0x13ac23780911976 0x6d61ca8019025e 0x2292145c0590b0d 0x1e6434884270642) (w 0xa2e0be83c50516 0x29c414583ed0119 0x173c1b18d99047e 0x1ec104871f19aa))) (q (q (w 0x2cf40be8395025e 0x23600c801b036a 0x366411f81030789 0x148c28d822f06e2) (w 0x23404883e508d2 0x6c09784eb02fa 0x6d41ca81050032 0xf1407f85188033)) (q (w 0x19041b181050316 0x6d403e84eb0b4a 0x173c6cc8db5047e 0xe5409780191732) (w 0x26ec17b89d08033 0x64400c408d9476 0x26bc07989d88033 0x3fe06281608123)))) (q (q (q (w 0x28a2081c1eb08e9 0x4d2082c9f30d3a 0x1c840e441038206 0x86410a8222826b) (w 0x2a8c37384fa836b 0x2b343b141c9956e 0x5741bf82cc8413 0x1ec0fd42158e5a)) (q (w 0x1a4c50f422f80fe 0x61c0c182a4847f 0xe9c25d86ed1626 0xa2e2098756830f) (w 0x283a148c73300c1 0x28941f1856d1146 0xffc37a8a1d0522 0xa5e3cc8c4b13e2))) (q (q (w 0x89c37785ef0485 0x1eec5d2818f1442 0x217418f8b4f1192 0x27ac50782711a0a) (w 0x154c1488a2509fa 0x27c41ff86f5143a 0xa5c00e87991896 0x90c18e89b48487)) (w 0x163c50042438f32 0x1bd40c242438486 0x1ccc030858f0486 0xc3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1878070871990951989),(1,1117016417209614419),(3,110513133887609),(4,1842008533760098308),(5,1121522766086627540),(6,16711876777),(7,2040009),(8,1153060607928901801),(9,16980467832),(10,140201558532199),(11,1116994974384062515),(12,120410818961567),(14,17047691390),(15,1144037462735388731),(17,1013430876733251744),(19,2072825),(20,127007419080873),(21,42540427869410970600658438075108966570),(22,121510263562434),(23,4686017964915714072617),(24,15385147557460872699908),(25,138551887888505),(26,7017978670445036409790575547867140),(27,4464553466985208807474),(28,15771959417),(29,13490364585),(30,1747438439814627332),(32,1459212463790161989),(34,12080996517),(35,614054530138126393590352691218),(36,12544348968460132958285),(37,14094321396290587451451),(39,1842014031989407748),(40,15906611389),(41,11437233557519181594646),(42,1765455589385273416),(44,2089179),(46,13691617436),(47,9298140915524648796255),(48,136903828775002),(49,16979525731),(50,127008023060649),(51,1769956437951479812),(52,1144037465621479582),(53,12618144956902162472982),(54,1008898684031033397),(55,1783467236833591300),(56,17114800341),(57,15101296841),(58,1008923976355536948),(59,1040444775902650537),(60,101166412513444),(64,948300458099523997570186256388),(65,139100771770522),(66,140754468831413),(67,963886881912594521),(68,855785096552456355),(69,1117009269243183173),(70,9150639002940380889145),(71,855784546461098134),(72,114855332398787750544638024),(73,12617996333166656397331),(75,2040027),(77,12617996333166656446483),(80,229256563482677),(81,127008827957397),(82,1008928926440472727),(83,5132029053370147808928616001323162),(84,972895729361346708),(85,1823999633479925764),(86,837767947586076827),(87,63475763668198435427893396),(91,1243022086335799314),(92,123707407655081),(93,106663500816533),(94,106664775925909),(95,117111008805013),(96,73752998414688659489358005),(97,1805985234970443780),(100,15906726079),(101,1008927826593300680),(103,1769961388371099652),(106,213860246470686),(107,1252047977422446610),(108,140754603155671),(109,810740300024061992),(110,127008828481687),(114,579422738547701204470283468957),(115,968380583385489559),(116,968380584794800279),(117,968374537145335967),(118,69955735014921443993427329961234776084),(119,7969898764534040207508),(120,215509513912350),(121,1711436585125765173),(122,1121531012893302953),(123,1751936541212688388),(127,8117526762517664342170),(128,1787965338231652356),(129,8523359649486220099753),(130,1035951073020084265),(132,1148541612856901792),(133,571692156758394553084842900243493201264644),(146,1769950939722170372),(149,13020618931),(150,986394981894971547),(152,986394983572717723),(153,17047289982),(154,117112149811369),(155,9003051542850559189161),(156,1805979736741134340),(157,16711852086),(160,4259959620605676836568078430263474176424902660),(161,16711852233),(162,351306061917175836),(163,15704498285),(164,4259921471596003675862841356181615615899041796),(165,62642404902179053321040163937266008068),(166,927843789497966747),(167,9002835366219147919508),(170,1878059873988960291),(171,77380550681814691420242096),(172,140754468380841),(178,12617996333166656921670),(179,140202699579566),(180,1720533395853025308),(181,314460346836157933512206548996),(184,103366625961301253300936735),(185,115463853326510728799469599),(187,1040455772562514078),(188,16712114228),(194,1135030266031145053),(195,9408961000357890580663),(199,16711630906),(207,871611341004838072228642357280),(208,855784546461147305),(209,115465402853035462873514063),(210,123707810308272),(211,127243058301481241373081635),(215,208922913775708),(217,1153061707440529577),(218,264946674236744958718098243588),(219,14499577742232557813764),(221,17047027838),(223,230905965453399),(224,16712106167),(226,11363464596172608782381),(227,71335294173751263377039523),(228,1040455773166674121),(229,1751946989861617668),(230,68623586047582266877119030089700827140),(231,32946032764349315459284996),(232,127008694329559),(233,8302007728900404600991),(236,1022656044101626310457158811652),(237,1751948089373245444),(240,25692219515670119061798916),(241,8486407597498865926313),(242,10847144907794660253730),(246,633901773675225360191439995036),(250,8523323608043005337778),(251,819750800968704162),(252,1035923583082487970),(253,1008928926440472734),(255,819750801170038951),(256,9445881505703886545070),(257,136904634466504),(258,900819993112813625),(260,1139540463198109900),(265,99135496268606495168954376),(266,9335047897981899915421),(270,9445714854924011135127),(271,8707782039930974535836),(272,8338784108061866098851),(273,264946674236686412472698241028),(275,140754602934459),(276,963886880704323638),(277,8523409194030191943849),(278,117111478780085),(279,123160269340847),(280,2804103275731411501060),(282,22972025741072761161400324),(283,100617059377302),(284,1040449724912951465),(286,1747425244601294866),(287,126458467917914),(288,981902378591215668),(290,140754602811582),(292,123707676098736),(297,128656283213930),(298,222852178285389729306398310404),(299,139100503318692),(301,9445579745285922767023),(302,1116992775226982457),(304,846779546229661850),(305,2040052),(306,9408807868623838847150),(309,2040021),(310,1121523315909255337),(311,3858174576317636185872762697997317640739340292),(312,119861130461267),(313,828762948495548552),(316,1153051260938985641),(324,1117015867252473951),(325,60148745435720071873282070),(326,14020660539472852377660),(332,13020602547),(334,118210990366889),(335,1040442027123564713),(336,13020651699),(337,123710025162926),(343,17114587351),(344,841825826218405933860268695589),(348,37782326334113491792052260),(356,846777897163456660),(360,9003006503005659103389),(361,139104060309673),(365,1135017065582338117),(370,6288235297788053268561628898770962),(371,633893310161398315570353668255),(372,126457260458038),(382,208915598319661),(385,140754602877111),(386,118209782390950),(387,972894630990807221),(396,846779546430947482),(397,4612231013362437890104),(399,3449173),(401,102816686727334),(407,11363577187812761837597),(409,945889557857490451490035671095),(415,1144037464950333535),(416,13825851550),(417,29622150964808873643917362),(420,17114448030),(428,15503646898),(439,139101912670395),(440,13691756731),(442,29621708125842119395303462),(444,851250156950765660),(446,1153060608666935469),(455,13490266278),(465,1058448729051619482),(468,37782326334113491792052244),(469,17181958366),(471,1148531167496429735),(473,1925278),(474,1711436583984865309),(476,13825990807),(479,1008923978503028819),(480,116560783286356),(481,16443195450),(490,17114603707),(491,229252805451826),(492,74961259701105538984828982),(493,30830375736082308503060484),(494,12618036870511105581135),(499,14966702238),(502,855787295105949855),(503,16980345013),(507,12617996333166656823363),(509,12544200349672429494291),(513,12027736546106405347394),(518,140204712927422),(519,1040450275071565960),(520,121510263587013),(522,12544200351321898524740),(523,227057674756187),(527,76472085123385532864782395),(528,140203236188329),(529,136903896236201),(537,127008023044247),(539,569520428339951007454146871446),(540,127005271244951),(542,4685914399168258334775),(544,188574767734871),(550,1008926177526521949),(553,9372081016405639307359),(561,1486240109874995269),(562,17114603743),(571,134705678049449),(572,1144041311227420798),(577,1013428677710028960),(578,633896937270952580583726719032),(579,129661279064764051601571908),(581,13624737989),(587,73752592536779439293276246),(589,15503909015),(591,16980582613),(592,102763159216209064656003092),(595,127008023134409),(596,123159329726664),(597,972891332455989384),(599,69823805015487630146158790),(601,128657827389637),(602,16711901353),(603,113261980041390),(606,129757473218729),(608,1053939631262097570),(616,38388006895682099278700597),(626,15436415097),(627,117571356758811707972272146),(634,14430134434),(635,14698569890),(639,109963243364404),(643,762597965935537946531792830500),(644,16980385973),(651,25301082206),(654,990910679573102740),(658,127007217705118),(668,136904701567159),(680,968391031363494057),(685,69823768117495333209653455),(692,1040455223410761887),(696,17114800353),(701,140204712927415),(705,3449189),(713,1040435979809603753),(716,76775977033004387233333416),(726,104575662488404121520398365),(731,13423149177),(733,102762273731957281459183645),(738,136903896236219),(742,65289853445964869355618440),(744,116559507824724),(750,123709890928812),(753,1711436585058926669),(754,1103508916796055753),(762,1053937981793280162),(764,103366736641765695558180895),(770,102265051635863),(773,15101051049),(776,1153045214162182304),(778,9445872510598051725488),(781,139103322218685),(784,32342234058941789287006258),(786,115463853326546462927396895),(787,1144037465621479638),(788,1711436585058869325),(789,1720444882952609847),(791,1927594522087743541),(801,77380624464303881989783726),(804,1531277205727518793),(806,17114800372),(807,8744770122915042230432),(824,1062978718233223331),(825,29621929599373639917387798),(829,27918327902),(838,1711436583582212125),(850,3449161),(852,856687454362116788695379697746),(859,1040432681274720425),(860,136905573982391),(867,1711436585058607149),(872,140754200232119),(873,139104127639708),(874,3383607),(888,127008761438399),(889,1121523314969731241),(890,16711950505),(893,14020088499305101828141),(894,855784545857093791),(897,139104597401788),(899,123709085409439),(900,136903694557236),(906,237501088940082),(920,8523413693780588830883),(924,9445881487010645278889),(925,140202833805520),(926,103367843513966311968006217),(927,77078208514909848531697814),(930,1121523315305275561),(931,5111721883152099849604849507934281),(939,38386973837479376612474902),(940,7969952807730373984392),(941,123156577386569),(942,127008023060663),(953,9371954898027645567028),(955,8438017250203577189429330403844146),(958,123160269340830),(965,116559507521609),(966,16980582625),(967,139104933019817),(971,207266465456219),(973,16711950549),(976,13825990839),(985,15705358435),(986,138555109474428),(987,106390158035979637269012512),(988,3547445),(990,123156577591392),(996,11363577187812560371741),(997,972891882210779205),(998,990910679573102749),(1000,130869835760325128897200163),(1001,123313754401981196552126482),(1002,75264155491030419136331912),(1004,138553901777020),(1005,9335151508813493272732),(1010,968389381894693023),(1012,1153045213558014128),(1014,3350811),(1016,126455917781044),(1020,233103042428978),(1021,227055728476210),(1022,231453774987314),(1027,140753327751341),(1030,235302065684530),(1032,3416373),(1033,3449141),(1034,7969898763984284418198),(1036,1148554810620690556),(1038,17114579127),(1043,3383611),(1044,3416379),(1047,3547451),(1050,187475256156247),(1051,106390158162085375443140688),(1052,3383643),(1054,1040455223477985475),(1055,13691756725),(1057,14094456504279408271414),(1059,2040033),(1062,3514711),(1064,6789212563826609037448),(1066,1153045214564942037),(1067,187473309876274),(1068,3514715),(1069,3416411),(1072,102266796671027),(1074,11363577186163292930067),(1076,3449191),(1078,4686036004055584063548),(1079,229254751731762),(1081,1135043461243666541),(1082,136904634491092),(1084,12765570287955625025562),(1085,1013430876934611104),(1086,255044061207253066430827388981),(1090,3514721),(1091,1724947384008138837),(1093,3416421),(1095,112162870960277),(1098,3449143),(1100,3416427),(1102,3481963),(1104,140750240424096),(1105,4686035998007800537156),(1107,15436677241),(1108,7527100343922078220436),(1109,17114398841),(1110,3800452668132514504777),(1111,1139544858694189232),(1112,127008022913193),(1115,999917878962176183),(1116,69823841733316148160954516),(1117,210015244476495),(1119,11363757331797856657449),(1120,9150593984536293089332),(1122,13423149193),(1123,572025879401341019),(1127,11437233557518980341782),(1128,123708548628649),(1129,134152566669469),(1132,1139515171880190122),(1137,819721658540924933),(1139,1693419986049638456),(1142,1153025970024030367),(1147,140204712902846),(1149,1153044112771252383),(1158,227054654545955),(1161,122609372487854),(1162,11437553315291949621286),(1164,1153060608666984627),(1167,139649252049017),(1173,115465402853035462873514015),(1174,1040450275608412329),(1175,126458199482454),(1177,69521204585165703364550792),(1187,1144037465285902431),(1188,4685882870672667492414),(1191,138554371817629),(1193,12617996334815991488534),(1195,102265856663610),(1197,1153060609204125883),(1201,25637150847),(1203,113262516822174),(1205,9150409311109021220904),(1209,8523224525002509721750),(1215,9445795938410344022192),(1216,37782916801080430097506354),(1219,136904231837908),(1249,15101001903),(1269,2040023),(1275,1040442027190706345),(1283,127007083389097),(1310,9298212978621948969053),(1315,127248593063336578107744306),(1316,1117015867253227609),(1317,1008923977697927257),(1319,1040440377856123049),(1324,9372067520456876023991),(1325,38387859308217061452742711),(1326,3121461),(1329,1008922878186094661),(1331,210015244214327),(1334,136352864600167),(1335,1892510),(1336,9445651802879423676575),(1338,12544222869869992517705),(1339,314474552489414261887409307668),(1340,8523413684433464918178),(1343,1008923978503880793),(1344,3481957),(1346,94569275646117),(1348,110512731136164),(1349,126035128795223068785655858),(1350,199018785882154),(1351,1711436585126076501),(1352,13356228766),(1353,106663500832919),(1354,199019994112074),(1357,139651399532665),(1358,11363757331797856657444),(1359,140204713017525),(1360,12617996333166656921622),(1361,1040449725718405270),(1365,2039989),(1367,1387207645035118597),(1368,210015244181551),(1369,881511234947517659560595226660),(1371,1040453574143418569),(1372,1711436584387829820),(1374,3383679),(1376,4612231013361833705528),(1377,3416405),(1379,12544200349672563974212),(1380,3514709),(1382,16980213949),(1383,1040432681140428963),(1386,113262516986030),(1388,12282380447),(1390,1153024870847946912),(1391,228706941886519),(1392,104465887043734),(1395,140204444647625),(1397,207264519176242),(1398,16980582581),(1400,140754200223957),(1401,17181909205),(1402,3416445),(1403,3121529),(1404,2072789),(1405,846779546229620895),(1406,109963646017594),(1407,9371954905718522077256),(1409,102816686727318),(1410,1040455773703422110),(1411,227064117452862),(1413,1896074272699867186),(1414,1693419986183954488),(1416,1139515171947348137),(1418,126458064961609),(1419,3449209),(1420,38387010757991321825665079),(1424,14020088499304699224117),(1426,187475121897532),(1427,968378385838825650),(1428,123709958095056),(1429,23690469470),(1430,1720444883154165822),(1431,14093884482798926389303),(1432,3137917),(1433,8523368656685273522371),(1434,16980484252),(1435,1153060606586724528),(1437,58487999441028388546270516423594049540),(1439,27717001310),(1441,16644882600),(1443,113261980008599),(1444,210015244394575),(1445,114857251076368393546211388),(1447,3383639),(1449,3449175),(1451,38387195238940658578825278),(1453,11363640236558076231700),(1454,17181909207),(1455,1058449279075770522),(1456,138551887888425),(1464,140754602934455),(1465,1153024870512320663),(1466,1035951067718426709),(1469,1153060609204125853),(1471,1878054926387961875),(1473,12544222869869724082244),(1474,1153024870512328767),(1478,9298154426878924521628),(1482,16643981411),(1483,29622150964808873845243954),(1488,896368328770778159954463834154),(1489,14429937847),(1490,208915598762076),(1494,139103322218668),(1496,1013428674756788372),(1497,12618009845614873600022),(1498,1153061707239088311),(1499,136903627808951),(1500,128657222557782),(1502,126458870571104),(1504,127006882062499),(1505,25569517662),(1508,208915598762044),(1510,1117002666804420677),(1511,210015244525655),(1512,15495828025202067570717),(1513,139653412798585),(1516,4464553466435654311989),(1517,1720444882751512638),(1519,12544200349672563974164),(1520,4464593998832300646453),(1521,140754468700341),(1522,140204712902839),(1523,4612172461069388365874),(1524,37782916801083178608140338),(1525,16712106153),(1527,28186763358),(1528,572023679438487608),(1529,11585127268431583174682),(1530,210015244476503),(1531,126455112851618),(1533,140753327743152),(1534,126458065264724),(1536,1062978719843999914),(1537,1153024871049330845),(1541,138553901154377),(1542,1058450378654703779),(1543,209465085984824),(1546,1711436585126076507),(1548,855787295844130979),(1551,12618469214426132832278),(1553,1153060609204256955),(1554,1058449279075893423),(1557,9445737372922148159647),(1560,1720444883153903647),(1562,1711436584387518493),(1563,1153060608666992821),(1564,15906726044),(1565,9445746397716005101728),(1566,963886874597425235),(1567,1004406083547447455),(1568,7010609527555859161247),(1571,116561655308372),(1578,118210252169394),(1579,76775312950217184135258313),(1580,9003002018100078592196),(1581,1878059874593038386),(1583,1878069771338784859),(1584,119858042708058),(1585,126458199302230),(1586,117659019452502),(1587,98967321780276),(1590,855784545857093782),(1592,1387139475112747028),(1593,127006143865001),(1595,136354072313897),(1596,6937208075749801851741335836098642),(1598,572025879401300030),(1599,38387010757986372278476850),(1601,1878054926186668085),(1602,1747441190875791432),(1604,1139515721233211549),(1605,210015244525659),(1609,1139544861982859477),(1613,117110606307506),(1617,136355146301539),(1622,1148531167496405044),(1624,1153058410180567209),(1630,572025879334207580),(1631,4685914399168258359346),(1637,1711436585058967637),(1639,968378385771675817),(1640,103915929772194),(1643,4464553466435654320178),(1644,8523364145386782736542),(1645,1040435979809628329),(1650,1860040527677186101),(1651,1040455771018903721),(1652,103366643867802),(1653,1040432131183288470),(1654,127007418769566),(1655,15503483038),(1663,990910129817403573),(1665,118210520432791),(1668,140754468380845),(1671,1135019818724311220),(1676,1099005316765728931),(1677,8486511197879192567903),(1678,9372081019710214209631),(1681,1117015867253129305),(1685,8634031099576356520025),(1687,139100503318676),(1688,846820508001606425990513991702),(1689,9371765743541136859193),(1690,777501304935034428973220593690),(1695,1144028117624897718),(1697,1135024768069632083),(1699,8707921672961711890605),(1704,106664910143639),(1705,17114603679),(1708,138553901154425),(1711,9298194964216057405525),(1713,9298167937128117018710),(1717,1008922878186299481),(1718,68311282479222263150575779),(1725,14295720117),(1728,1153060605378551977),(1732,138554169589859),(1733,1153024871250649248),(1735,8265096208206829166646),(1736,138549740404809),(1737,138551888248956),(1740,918838790138970266),(1743,1013431976379171014),(1745,990909030104334517),(1747,1153051260939116705),(1748,123709958054096),(1752,8265096218102433816648),(1757,7822239241349198676025),(1758,7379517383580169338937),(1760,1153060608667254971),(1762,15101313225),(1763,1058458075168858268),(1769,1153045212282880169),(1770,1013413282399461536),(1771,208915598680141),(1774,8265105225301822791752),(1775,1008908583192756275),(1782,1243039682212888597),(1787,972882535221813384),(1790,128656552321218),(1796,188572821504050),(1799,1855551773201891388),(1802,29622077177831479294066738),(1806,140752321093808),(1812,136905573982377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2674351800f13e1 0x874674406180c2 0x8761868b030722 0x2674121c06118ed) (w 0x102c26184588523 0x82c123820c852f 0x7a46a885cc8417 0x17425584070416)) (q (w 0x7a6021830f052e 0xd02105c0df1029 0x10c18781e904e6 0x10c207802883d3) (w 0x1514632892f041b 0x8345de42479496 0x153c4cf85451496 0xc840774247848e))) (q (q (w 0x91e350824681df 0x2adc216861d1609 0x3be06280ee852f 0x43e05f8d03021d) (w 0x52152c3a111d9 0xeca00ac7750dd6 0x16403040198032 0xb062fb85f1003a)) (q (w 0x266a161ca2b142a 0x284a162c99f0582 0x2f9a160ca290582 0x9c422681470f66) (w 0xa0c35387270dca 0x1a8c6ee427182f2 0x2cc05a8234858f 0x251c00c85c48167)))) (q (q (q (w 0x2fac00f40198ed2 0x1c9c0c787691556 0x1b7400540198032 0x7400c86df128e) (w 0x50c163400b8dbe 0x12d402c801d058a 0x6403889468033 0x1b9434b82c08033)) (q (w 0x63c1388beb058a 0x2c1618799044e 0x2e00e80590bde 0x2c3b48987128d) (w 0x1b94605400b8032 0x97c0ff401993f6 0x206457380188287 0x35464240198dca))) (q (q (w 0x344d341ff9692 0x61470a400d96c2 0x9ac50584b51b12 0x2aac4df82810dba) (w 0xb6c1358d4313aa 0x15b413585451416 0x1d1a113c00d0afe 0x34741138a3710ea)) (q (w 0x642bf856d1432 0x344fd826b1416 0x3642006c9fb1b22 0x89e4fd826b0846) (w 0x282c517818514e9 0x27ec29c8c0a84bf 0x9b463c4271801a 0x320c70a886b030a))))) (q (q (q (q (w 0x3416d89bf0506 0x269c6c4806109ae 0x2914113805f16c2 0x9c450c85490032) (w 0x2aac4fd826b1416 0x346407e87d480bf 0x3d43a286f312e6 0xa6c1888aab0fb2)) (q (w 0x3644006805f13d2 0x2964714405f93f6 0x61422988ad1432 0x282c00c86f5145e) (w 0x89c00689fb04d6 0x17c6c986dd146e 0x663c6800d801e 0x17e508800b1159))) (q (q (w 0x377c4cf8c731399 0x113470a86a30502 0x3d632e84fd077e 0x5e407a84230eb5) (w 0xc944f987411556 0x28ac27e8a6314fe 0x17a07ac9eb0f32 0x13f443a8a29089a)) (q (w 0x27ac4f980f500bf 0x27cc36e805e81eb 0x3c3cc8b5d01ea 0x12d427e859880bf) (w 0x1b740d740f59556 0x1b740a388c681fb 0x7407a8061044f 0x322c00e426d80be)))) (q (q (q (w 0xa041af427180be 0x196c41987fd087a 0x29d447a89f50156 0x163423e813f0476) (w 0x216c3a687510b16 0x235c46a831f15ea 0x17cc26b85b904e2 0x9b4174805f003a)) (q (w 0x2ae00780f500c2 0x3d604a813d0241 0x7c211841700c1 0x4fe4618729003a) (w 0x5e402f84fd1642 0x1e641bc821c8477 0x17cc27e818f0b8a 0x8ec0c785c500c2))) (q (q (w 0x17c00e84fd0b72 0x704055421d8156 0x61c5da40ab843a 0x188c1d741878efe) (w 0x1c6c45b8b2705da 0x15b407186b90e32 0x1b420e0c0ab0626 0x1eca10ec0ab0efe)) (q (w 0xcb43fd823b8dbe 0x16340c3818f0ea2 0x217418f88391192 0x135c02f85b914ea) (w 0x2c055805900c2 0x2bd43a8426d8382 0x16b40ec823c84e3 0x20e448680930506)))))) (q (q (q (q (q (w 0x232446180ed0ffa 0x21ac0b2841d0ea2 0x61c0c7865b04e2 0x17c2dc84fd0e96) (w 0x2ac02c806109ae 0x27bc4fa85450016 0x160413688f50382 0x3ec39f4093843a)) (q (w 0xf1c1e4827d04ea 0x24c1a7839d0f06 0x24e10e80ab0626 0x2aa076c6f902cd) (w 0x24e04980fb8dca 0x5da0b2c64d0155 0x26ba03dc07f00f6 0x5e44dc8ae7115a))) (q (q (w 0x5425d834882ef 0x1a5c4cb827d054a 0x27d200ac00f0efe 0x385200ac015001e) (w 0x273c14083ff0476 0x5445684d70b72 0x17c2dc854702ee 0x2c055805900c2)) (q (w 0x27ba005c09301f6 0x1fec007885d14ea 0x27244d98c630502 0x135c02f85b90016) (w 0x3ec055805900c2 0x1dfc06c400b8126 0x59c10040158156 0x2a02fc6ed0dd6)))) (q (q (q (w 0x1ca40b2400b802a 0x4e43ee400b8016 0x211c0054015816e 0x131c3078da88017) (w 0x37c08840938682 0x221c5ed40ab8326 0x19ac05e88b8816f 0x16f42f140d98cda)) (q (w 0xf1438583c881bf 0x4e613e8dd281f7 0x22144598abd1255 0xc846014165917a) (w 0x5de14088ce82cf 0x20f427a80e90a7d 0x3a62b1842d1782 0x5e6030869f1445))) (q (q (w 0xb440a981ab014d 0xdb414a81ed0056 0x1df45b8402b8e5a 0x50424081ce814f) (w 0x2f4431b874d0ea2 0x50644188c911ae 0x2754005813b138d 0x1a7c4e9413b804e)) (q (w 0x1a7c4e241878276 0x3054354814a8327 0x22d442d8af50b56 0x2b740bd8a6e8297) (w 0x27c20e0c27d078e 0x19411f41cf800e 0x1845118243133a 0x1843498a2283b3))))) (q (q (q (q (w 0x27c2100ca1f03db 0xc1c500421d8d3e 0x15142ac855513e2 0x92211dc0611446) (w 0xbcc05c423d84fa 0xbdc4e582fb133a 0x289a05cc0611446 0x28446a8421179e)) (q (w 0x7b450f8c7313be 0x267450780b9143a 0x288c17b89cb05f6 0xa744f840b980c2) (w 0x288c4588a1f0d32 0xbec4ce80b900c2 0x18451182f71396 0x90e1c1860a8173))) (q (q (w 0x9b6030821d1445 0x3bc0f481910415 0x2e44da40ef8aee 0x1a7c01d89f08173) (w 0x318405c80611446 0x87205cc0611446 0x8b446241e9800e 0x120c3ac883f1baa)) (q (w 0xd02105c19b0ae6 0x9c637c8d530dee 0xb0613e8315078d 0x822161c39315a9) (w 0x3182162c79d1876 0x288c0bc89f1097a 0x29bc11f42c780c2 0x8fe0308a23032a)))) (q (q (q (w 0x23ec1e582690681 0x195c308865500a2 0x2c5c39b8545047e 0x184511874d1192) (w 0x1bfc38086bd0f3a 0xf9a165c0b9058e 0xf2c32982690312 0x2cd456685e10332)) (q (w 0x1bfc380879d0dae 0x288c11f84848333 0x169c05c879d00c2 0xb1c0cc8a250596) (w 0xb342328a26859b 0xb3411f8652859b 0x66451282cb0b4e 0x8fe3ce82c70dfe))) (q (q (w 0x7d6185829b03e9 0x5e60bc81d913e1 0xa420ecc1f10521 0x2adc4f842c799b6) (w 0x1845118559048e 0x277a165c23f143a 0xa6c4ce89b5005e 0x288c1788c6d15c2)) (q (w 0x1c0a017c38300c2 0x802166c3770e5a 0x272c14980eb14de 0x3ac0ec89ca81d7) (w 0x2be401540eb8402 0xae3c9872d12b6 0xbe44ce819115b9 0x1db446b8b170e6e))))))) (q (q (q (q (q (q (w 0x1e4c1bb823b14de 0x184511823f143a 0x277c3728a27070a 0xae100823f0056) (w 0x1845118559039d 0x288a0e7c23f143a 0x7220ecc06103d2 0x6141a7872f0182)) (q (w 0x2bd418a81af1792 0x2e40e78737116a 0x2894030823f1446 0x9b435382010056) (w 0x288c63080eb05aa 0x1e1c1d5402b80c2 0xe0c16340eb855e 0x7643728a27165a))) (q (q (w 0x2e439b88b3157a 0x91c5078a1d144a 0x184511823f0056 0x4dc630402b8402) (w 0x1cb41bb80611446 0xae01581d90402 0x80401586dd1441 0x23ec38089188057)) (q (w 0xe5c47b877d187e 0x318209bc79306ce 0x28020c2c9cb18e6 0x18451185550596) (w 0x27c20e7c23f143a 0x1a844ce869f00ca 0x1b940bc894683b3 0x7a60f68a1f047e)))) (q (q (q (w 0xbdc39b88b3167e 0x184511802b136a 0x287c3728a27039e 0x287a100c9cb03da) (w 0x288a11dc1ed0dba 0x73c0f4806117e2 0x7b450f86e5144e 0x164c14f821c84db)) (q (w 0x1845118b2d0706 0x7b450f823f143a 0x33460f8a4e843b 0x7c41c1802f0b26) (w 0x235c5a981ed143e 0x334145402f843a 0x7c42c98c6d149e 0x87437387a0843b))) (q (q (w 0x9b417d899d005e 0x289c0bc8a0f0402 0x8fc50e81cf0dca 0x184511802b136a) (w 0xbe0f481ed143e 0x149c0bcc6e50c4d 0x7b450f823f005e 0x5f4450829083d3)) (q (w 0x1a43c9802f0312 0x7a450780ed047e 0xbe0f68a1f005e 0x8fc0f68179143d) (w 0x7b450f8a2303b2 0x17ec078406980c2 0x30c40c240ed8a2e 0x277c4598abd01da))))) (q (q (q (q (w 0x37c36380670142 0x8ec61a89011442 0x22d457a802b136a 0x287c03481cf0e6e) (w 0x289451180b903da 0x8fc50e8061005e 0x37c558818481bf 0x2844ef88b3157a)) (q (w 0x1a40e78737116a 0x288c05c81ed143e 0x289401589b500c2 0x1b94513402b805e) (w 0xae0f68a1f0056 0x1f4a017c2870201 0x19c02a40618012 0x91c03289fc80ab))) (q (q (w 0x8d2034c7370d3e 0x290a05cc46108ba 0x63c4f340df803a 0x2c013800c82f3) (w 0x28a46988a04830b 0x1374704852c839f 0x7a662f88d483b3 0x3c4f683c10f15)) (q (w 0x2bc20f6c26b030a 0x6ac2fa42018f06 0x8763cd89b08357 0x36211dcaf31409) (w 0x6d435740d98e3e 0x16401541b58d62 0x34392864c80b3 0x9ac00789ed0016)))) (q (q (q (w 0x2c576800c847f 0x9b6135800f13da 0x8fc392878f003d 0x27b40058019001a) (w 0x63c007826d04d6 0x2bcc4ff400f83da 0x44437a88c4847f 0x14cc066819b064a)) (q (w 0x10ec20c873d0a8a 0x64050886b001e 0x17fc26e81ed031e 0x15c400e8185047e) (w 0x660c2823b0056 0x10ec0828beb133d 0x4165018727001e 0x6410e4111830a))) (q (q (w 0x660c287990222 0x1594007843b0405 0x660c28019020a 0x3426887090ee5) (w 0x7b40c7813b093e 0x80400e855f0056 0x765db80190c66 0x63c3cc8cb1003d)) (q (w 0x1c9c00c863303da 0x9045ab41058ed2 0x3426889b31372 0x41409d8385093e) (w 0xac00781ed031e 0x37a00cc01d0032 0x66399801900e2 0x61400c8b15001d)))))) (q (q (q (q (q (w 0x3c1358874801f 0x1b9409f8ab8801f 0xac4238a0304c6 0x2c4d88355012e) (w 0x7b40c78027001a 0x2e555826b001e 0x28ec08f811b0171 0x36005891113ce)) (q (w 0x2d0a007c00b0f69 0x7e200cc00b0dca 0xe9c047401d8dca 0x2d1a00cc0190536) (w 0x6600c86ed0dd6 0x285c4fc887d1379 0x2c53640278016 0x23e1408aea80e3))) (q (q (w 0x163204bc4dd17cd 0x27404d880d10b2 0x26da04dc95309ba 0x28d204ec9bf0b56) (w 0x2c4de40b98016 0x4460058a08820b 0x285a08fc00b1491 0x2c4fc413b8016)) (q (w 0x6160058a40827f 0x28ea0c7c00b13a5 0x2c48841ed8016 0x8060058a2c83f3) (w 0x2e52101c00b1349 0x2c460421d8016 0x8fe00583d88477 0x348a120c00b12d5)))) (q (q (q (w 0x2c69a42638016 0x9b60058a4684d7 0x2f32145c00b10e5 0x2c04542918016) (w 0xb1e0058ca28117 0x11a001c00b0005 0x2c00b40478016 0xa36005828c802f)) (q (w 0x972144c00b0511 0x2c046425d8016 0x18ac00088d48017 0x38c18782ec8003) (w 0xb2e2d2802a811b 0xa7c4b982730871 0xb3e2d0802a84e7 0x15f4055804304e5))) (q (q (w 0x36c10142738086 0xb6e69581ec81b7 0x44216ecd3301bd 0x36f409f42e39b76) (w 0xbb6336873085d3 0x22a217cc8e303f1 0x1c5c0604307862a 0x463ca80108183)) (q (w 0x992186c4e90ab5 0x1cac649426589d2 0x6ce3c381b28623 0x40a181c7870605) (w 0xc5c105410389d2 0x7d63d081f48417 0x68209bc3d5026d 0x940f041a18732))))) (q (q (q (q (w 0x7862be844e804b 0x29da010c0210165 0x4ac35b40b38a8e 0x3960af80e48627) (w 0x315a0afc79d0fd1 0x161412f4297852e 0xc763a58b4a84bf 0xaa0e0c3150381)) (q (w 0x13c4015432589d6 0xcb627b802a864f 0xaa1a6c46b0055 0x119c015435788de) (w 0xd8e30c802a86bf 0xaa1b4c46d0055 0x1724015436b8b8e 0xde62e5802a86e7))) (q (q (w 0xaa1bfc6070055 0x183401543978c12 0xe8630e802a873f 0xaa1d3c5d50055) (w 0x4bc01543ab88d2 0x4a6094802a825f 0xaa1d6c5970055 0x166c0154127824e)) (q (w 0xede2eb802a875f 0xaa1ddc5d30055 0x4c401543bd8b9e 0x4b6096802a8263) (w 0xaa1dfc59f0055 0x168c01543d38b3a 0xf562c284728057 0x18b21ecc5850bcd)))) (q (q (q (w 0x183c18643e18b0a 0x4de0758136861b 0x43202bc05701c9 0x39619083cf02b6) (w 0x22d40a586c518bd 0x1e1c122410d89ba 0x9f400e414b873a 0xbbc17583cd0362)) (q (w 0x52c0fd80a502fa 0x763c3822f073a 0x97413e82a507cd 0x8bc1798787003a) (w 0x1a6c37289b8814b 0x6cc27f414b820a 0x52e082814b1322 0x2f94075830b0039))) (q (q (w 0x1d4086401d8296 0x26dc08288e91366 0x26fc04e81ae821b 0x1b7c45a8af5003a) (w 0x207200ec0590296 0x3ac1238737014a 0x760a58105003a 0x2f7c2d68c5b0029)) (q (w 0x26c44d688610b52 0x5544df8af9026e 0x23a436f89bb021a 0x1d445a885b1586) (w 0x2d3c5d980d109ba 0x41412380591166 0x26ac4d9814b136e 0x41200ac0eb003a)))))))) (q (q (q (q (q (q (q (w 0x9341e3409d89fe 0x1bac5448851195a 0xbcc12e827d0086 0x7604e8787003a) (w 0x1a4c4c880651371 0x7439b86a10476 0x540a58105013a 0x761578be4802b)) (q (w 0x4dc0bc828f0019 0x217441c858b10f2 0xa2433e8ac71c2a 0xa2c361865d0a4e) (w 0x16a42a384dd03da 0x80a006c20100b2 0x19f470a409d8d2e 0x7402f8017014b))) (q (q (w 0x1de432e800d0276 0x16a426b81ed0516 0x47a006c20100b2 0x3627e800d01d6) (w 0x3400ecaf90221 0x1a5405c400d8516 0x31fa086c13f00bf 0x1ab42c8414b802e)) (q (w 0x1a8c10141558672 0xcd408d816a82b7 0x20bc19d417d8672 0x7600e828a8363) (w 0x2120d9c06b0275 0xa0c08281fb8f26 0x33407181b2845f 0xe24137858a81c7)))) (q (q (q (w 0x1ff465f8877070e 0x2320d9c4d70b52 0xcd41a787610e36 0x1d7c38d8cce811b) (w 0x1e4c1c1841f074e 0x20a40ea808c8477 0x1dc446b88d5034e 0x27410d87930476)) (q (w 0xcba046c65d037a 0x1dc446b881305fe 0xf434b82030476 0x23406781cb1046) (w 0x1b0435e84d50276 0x80432e86c30366 0x5aa046c2d503f2 0x4ec08f83dd0b76))) (q (q (w 0x91627e820103f2 0x2134122823b0139 0x2343178cbf1592 0x6cc05c81fb020a) (w 0x7435e86c1045e 0x1974361800d01be 0xa2c0fc81ed0402 0x6f40ef87d0811b)) (q (w 0x1f220efc65d0436 0x77c0e5803d0cfe 0x1b0c36081f9020a 0x204c1c28cbf11ba) (w 0x63c32e862b11ae 0x37c05c808d03f6 0xa2c006801d045e 0x7ea046c6bd03da))))) (q (q (q (q (w 0x95419d41df8d7a 0x235440988290f92 0x29bc3b8816311ae 0x86c0de843d09ae) (w 0xe1432e81f9000a 0xf2002c105031e 0x2dfc07b833506a6 0x235c46a8b0b1052)) (q (w 0xe1432e81f90ee2 0x3de0028105031e 0xbd408b81e505c9 0x20a41a9832f17e6) (w 0x1ffc01e8813112a 0x72c46b88d50fc2 0x1dc426d84d5019e 0x1407b8219197e))) (q (q (w 0x63c1c281df020a 0x1b0c360865d03f2 0x80a002c68701be 0x204c3e481c31162) (w 0x72c46b813b007a 0x7e465f877109aa 0x144434187c881ef 0x45e05a831f1026)) (q (w 0x80c0e5c6a3027d 0x1a8c3ae813e83bf 0x3da0f2c8b10406 0x37c36186c10cba) (w 0x2b3207bc21b000a 0x8ee3b0875f074e 0x8ec38d838318a9 0x95635e82458f26)))) (q (q (q (w 0xafc0b5841b0041 0x1c5456487b90b76 0x135431081c30c5e 0x164c09d811f0406) (w 0x6cc11d871b04aa 0x3dc1c1832b0f26 0x8040fc86bd0436 0x37c36186c10cba)) (q (w 0x5aa07bc00509fa 0x2b2454685bb094a 0x1ff43178cbf1136 0x4ec08f84d50c42) (w 0x37c32e820103f2 0x197465f416b89fa 0x1b040f2816a8367 0x3de07b80050d86))) (q (q (w 0x33465f838315c1 0x1354406884d1542 0x13f406f813b023e 0x16c542830482d7) (w 0x7043b2815d07b2 0xddc12b8d2f0476 0xd020aec72d0f26 0x5aa0f2c3a106c6)) (q (w 0x1407b810502ba 0x8bc27e865d011a 0x7b4145800d003a 0x116c16540058d7a) (w 0x23619d86b5022a 0x3de1c28245031d 0x11c1d383d11bf9 0x45408c83bf0596)))))) (q (q (q (q (q (w 0x3c4033835304d6 0x7b40fc82190436 0x23408283270652 0xc9c0f6882b1136) (w 0x1f240de80ce808f 0x204c0db8067022e 0x22744258ba0811b 0xcd40de882d0012)) (q (w 0x136c32e83530f92 0x6c444f400989b2 0x212c3f58ba10246 0x1364004804f0186) (w 0x8643fe865d09b6 0x11c409808d01e2 0x17ec0fd810501ee 0x17bc14485f30bfa))) (q (q (w 0x7e435e822f000a 0x1b0c360865d0402 0x7b400680df0516 0x7740d34005803a) (w 0x2632e8217037a 0x154c023c4a7027d 0x1b9c065408d8402 0x1e4c1b382d30eca)) (q (w 0x4fc35182030197 0x3de3c98dc0819f 0xc9c35e84a7019d 0x33e145800502f2) (w 0x1a44374802903ed 0x94373819d06b2 0x16ec5c183fb0522 0x8ec08285a70e2e)))) (q (q (q (w 0x1e4c042891901ee 0x1fec209885d09aa 0xa2408f84d50686 0x80435e80cf0276) (w 0x7b414586c30cba 0x140bc801d09fa 0x1f4412c8222819f 0xf6c0b6813d0ee2)) (q (w 0x21e404d850d0d5a 0x217434183ff0b16 0x385443b88d710d6 0x1ff443787fb0e2a) (w 0x4ec08f834303b2 0x13f4361865d03f2 0x16a426b80df0be6 0x5bc3b8409b8402))) (q (q (w 0x235c43c80950242 0x1fac26b87fd10ee 0x21dc43c813d0186 0x19740fc850d0ffa) (w 0x37c2f986c30d82 0x197442b85a909ae 0x2bea04ac20109ae 0x33b43ae814306ce)) (q (w 0x10b403286e70d22 0x4fc38e872109ea 0x26c04a8553011a 0x341008687019e) (w 0x140bc801d03da 0x3604321401d8516 0x80c04ac79304fa 0x5e414586bd0d2e))))) (q (q (q (q (w 0x3400e80b9000a 0x765d1818e801b 0xf2c21780f90a85 0x9ec1a08131078e) (w 0xeb402e821f0442 0xe9c38b8045025e 0x8ec46c8347076e 0x21448c836701ee)) (q (w 0x1a5c05c40458f26 0xc6413081aa8137 0x3e61d3805c819f 0x96c1e38c190981) (w 0x45e1c883450646 0x414140818f0616 0x9fc3c9808506ce 0xa2c0028179001a))) (q (q (w 0x116c1e940058d7a 0x4662f98140801b 0xa040bc8019031d 0x3e61db80f88243) (w 0x1e2091c4e918b1 0xc44145413d8642 0x3520a1c0050d7a 0x86401e87710c02)) (q (w 0xcdc19a811d0236 0x299a08dc82b11ae 0x1cea08ec7fd11ae 0x1a5409f84cf0afa) (w 0x47406f82710172 0xe1420680de823b 0x135c08e415d8706 0x32fc2f783be823b)))) (q (q (q (w 0x1c544178bf3022a 0x534374843682d7 0xefc1d5835f0c0a 0x4ec1bf82c507a6) (w 0xd3c1bd816b09aa 0x37c38c87650412 0x47402c823b06f2 0x63c35e82c702ba)) (q (w 0x5c0bc81430222 0x36a208ec0050f3a 0xa2a0a6c83f099a 0xe2c06a411d823a) (w 0x192c6c5834082bb 0x9ec3868bfb0e0e 0x1e541b38765175a 0x367c2ff813a82d7))) (q (q (w 0xe0c54884bb197e 0x362c1e58a710682 0x9ec06f819b0502 0x2eb42ef8719026e) (w 0x1d943b082c7020a 0x1af41b38795010a 0x44426b818f000a 0x4740a381850286)) (q (w 0xa2c1bc80f6810b 0x21408e80050d7a 0x131c1cb8652810b 0xe6413a81a4823b) (w 0xf2a0a1c2a3026f 0x191413d84bb0f42 0x5b63ce8765175a 0x5f408d833102a9))))))) (q (q (q (q (q (q (w 0x12dc2f7849d072e 0x216438d882f026e 0x18bc3af87150ffa 0x2b340bc85df0506) (w 0x13540b6834f06ce 0x44408281430276 0x1b0c06f8af90a12 0xa2c163857b0d82)) (q (w 0x2140f681f90d7a 0x29ba08dc0050f3a 0x186c1454137832a 0xb142668da68287) (w 0x1e7435e828b159a 0x140a1811b000a 0x115c25c89328237 0x1e7418583ce8287))) (q (q (w 0x2eb413d80850236 0x140cd80050516 0x2143b2828a810b 0x46c35e80050f3a) (w 0x10c427a83f0800b 0x80a042c01b0cd6 0x74c32386a304f2 0x35b208dc0e9027e)) (q (w 0x13d43b081f3049a 0x29ba0aac71d0e32 0x21409581550236 0x2eb43c880e90822) (w 0x3a60bf82f0810b 0x36a08dc131077d 0xaa095c2a705f6 0x2b340b341558252)))) (q (q (q (w 0x9f416986d7166a 0x644537416d8f26 0x1fc53781e282df 0x1b9c014407f84fa) (w 0x9f413381e302fb 0x69612e817f871e 0x19440728acd1719 0x36a42b384cd0a7a)) (q (w 0x1cac09140e584fa 0x9a448982c48247 0xd9c59a861b1a7e 0x61c17441a786f6) (w 0x2fec1a44187834a 0x3fa0d5c78704fa 0x1d3408881290b4e 0xd5457a80b302f2))) (q (q (w 0x21b446a834f056a 0x18cc144813b0ede 0xf141b881788167 0x59a07fc383070a) (w 0x9446e941b186f6 0xc9c1df41b784ee 0x2ec1ab802a83a7 0x4a45af8161065a)) (q (w 0x766222813e8177 0x10c428824f041d 0x97413e81d903bb 0x1e4c0d841d985e6) (w 0x14c20d8c27d166a 0x232416b8b53087e 0x1af41a7874f10da 0x76409f81b1030a))))) (q (q (q (q (w 0x9740c3827d03ba 0xa2409d82dd05e6 0x1edc00480d483e7 0x30e411881010016) (w 0x34c068806f007a 0xd6c1ae88d70166 0x21b459689490eae 0x7e435e80fb0706)) (q (w 0x10fc09d83f507fa 0xa0416e828903e6 0x61410081d9030e 0xbcc13e81dd027e) (w 0x2612e81b1020a 0x240c684430c79 0x7740ec8201027e 0xa24179825d04fa))) (q (q (w 0x2616e82891656 0xb1c3b584630d5d 0x14740628c390016 0x305402785a71096) (w 0x2af417e874d186a 0x220443f8af51132 0x6c40c281f90d7a 0x80409f83fd07e6)) (q (w 0x242b082dd020a 0x97413e81dd0116 0x10cc29e406f85e6 0x1ba40f280d1925a) (w 0x110c05c883701a7 0x1bc2b084e90d2a 0x6c40c282dd0012 0x22c0ec8201027e)))) (q (q (q (w 0xbcc12e827d03ba 0x1be04b813a8013 0x16ac163809781d6 0x80400480590dbe) (w 0x61c08282810d7a 0x2612e81b1030a 0x120c02887cd00b9 0x66c1248573036e)) (q (w 0xfcc04580090f3a 0xbcc12e827d03ba 0x15cc37f86568013 0x356028819b0f3a) (w 0x33440d6807b00bd 0x1b7c1d88967040e 0x1b6c1b88189098e 0x6c443d864f0cae))) (q (q (w 0x182c0cd81dd027e 0x924028879d036e 0x3244a7407b84fa 0x32612e81b10c16) (w 0xb0c70a85af0239 0x32461c8381058e 0xb8c03d85450006 0x9240db805101aa)) (q (w 0x9f43ce819b0c16 0x61c082828105e6 0x2412e81b1030a 0x1a1415b851280f7) (w 0x332c4648583063e 0x2cb416e40c98b72 0x1bc4618059157a 0x41414086bd0e9a)))))) (q (q (q (q (q (w 0x9740d88185030e 0x35609d807b0402 0x21b42c182b30d09 0x16ac02c82dd037e) (w 0x158409d828901aa 0x1af41c180c90222 0x9740d88185020a 0x151403d82010012)) (q (w 0x214206ac2c70016 0x22840ab810700b6 0x6c4179827d01aa 0x74c144405b84ba) (w 0x5e443684d10bde 0x54407f834f00a2 0xb740cb816706ca 0x16c36f86cf1872))) (q (q (w 0x9f435e818705e6 0x9740d88185020a 0x1a1202dc07b0402 0x142c289870f056e) (w 0x2a3c4648583063e 0x7a459640d58b72 0x30e40cb80ff0166 0x4ec35e82f30d9e)) (q (w 0xe3410980f08167 0x21b4092803f0716 0x6e415981bd041e 0x137c2708685007f) (w 0x6fc3fe85830d4a 0x4ec14480b3058e 0xb7406a81110ac2 0x1af42a2805b0f0e)))) (q (q (q (w 0x61c082828103f2 0xbcc13e81dd027e 0x2412e81b1030a 0xfa02dc07b0402) (w 0x1ff434283f709c2 0x6fc2c186a516a6 0xbcc09d828904c6 0x80409f828103f2)) (q (w 0x336405f80a8807f 0x24b40f581ef0862 0x1a540dc80b9040e 0xe340a440b38d0a) (w 0x18d405fc76d0716 0xbf43a68dd7186a 0x2af444288cb0ed6 0x2cc44488911502))) (q (q (w 0x1af40c382c7007e 0x77409f810503f2 0x240c282f304fa 0x1ec16e805b0402) (w 0x147201fc25d0362 0xcfc1dd83d30916 0x2ea07dc5ef0be6 0x23540bc8c5f0776)) (q (w 0x21b43b7834f06aa 0x65c06280ff01f6 0x61c01f86cf1872 0xbcc13e81dd0d7a) (w 0x16c1008185020a 0x9740d8807b05ba 0xb8c2a980d4807f 0x4fc08286bd007e))))) (q (q (q (q (w 0x614179827d03ba 0x804004825d0362 0x154c064403f80f6 0x77409f81050d7a) (w 0x61400482f304fa 0x1ec100825d0362 0xfc36f82c70016 0x23242c180b28177)) (q (w 0x2ec0888c1500de 0x16436f85ab058e 0x1ec100805b007e 0xa0409f81850012) (w 0x77435e8187020a 0x9740d882f304fa 0xbcc13e81dd040a 0xbdc3f8400984ba))) (q (q (w 0x1f403f403f830e 0xfc10280298052 0x4bc0c5403f84ba 0x1be1b482c280b7) (w 0x351c16183af1b31 0x4c41a5407b844a 0x1ea03ec71f0cde 0x2b7a03dc07d1802)) (q (w 0x694038407d8142 0xec203fc03f0172 0x69c30540b384d2 0xee430980e48177) (w 0x1e74305815f14de 0x31613e819b047a 0xb8c2f984d70365 0x6240c08123059e)))) (q (q (q (w 0x12a42488d0f0926 0x25fc45083cf14de 0x9f408282810e1a 0x314100800b034a) (w 0xbcc12e800900fe 0xb7401f8179070a 0x1f40c240c9830e 0x32206ac1050f26)) (q (w 0x61c0bc80d502de 0x32603f803f05ba 0x3841ca81e500b5 0x5bc53786e9118e) (w 0x80406480cb030a 0xbcc002807f018a 0x69401f800904ba 0xe541f6405b85ba))) (q (q (w 0x16c36e810c80ff 0x6aa02dc1a5007e 0x16c064c787054a 0x16e12e827d0012) (w 0x2064c27d0191 0x41406482dd0bfe 0x4ec12e8009030e 0x4ea06ac03f00b6)) (q (w 0x1ff4070c8d717ea 0x32416e813b09ba 0x61c082828100b6 0x39601f825d0012) (w 0xcf41618c01058d 0x974179823d0c16 0x3ee32c803f0012 0x30d437d86c91675))))))))) (q (q (q (q (q (q (q (q (w 0x236c57a8c5f110a 0x2d4c2fc833311aa 0x13740fc826301c2 0x8042d5813b0bfe) (w 0x5e407280fb02fe 0x2406482dd01aa 0x9740c3803f020a 0x18c0c240d580b6)) (q (w 0x5e463f82dc80c7 0x41414080cb0dca 0x18c09d84dd030e 0x97400480d5030a) (w 0x18e01f805b0512 0x98c03180270171 0xfc02d8289030e 0x182c08481a6804f))) (q (q (w 0x5fc013819b047a 0xfc17980d5030a 0x474161402784ba 0x18e3ce83731a1e) (w 0x19cc06ac2d90d11 0x1435740e18832 0x38405c86dd0016 0x61c14087fd1136)) (q (w 0x12f409f805b0276 0x5e405088930012 0x614082806306e2 0x9c02c860b034e) (w 0xbcc12e823d0336 0xc22d821d007e 0x60432882cf0a8a 0x9a43b883410bde)))) (q (q (q (w 0x34fc1c1879d05ba 0xdc40bc80a111aa 0x69c0c2810500c6 0x66c01380590c16) (w 0xfc179825d047a 0x38610e8e148007 0xb8c2a484d50116 0x4fc00185a706d6)) (q (w 0xa04004825d097a 0xfc09d8187020a 0x872001c02700b6 0x35429840e5807e) (w 0x10645f78b5310d2 0xa2409d818701ab 0x4fc072805b0006 0x9c02c82dd007e))) (q (q (w 0x6240c082ce81f7 0x1c344bf88a10926 0x1fa080c19104fa 0x1f43a78179069e) (w 0x116c0808793030a 0x235457a88990d5e 0x3ec05c8a6f0ed6 0x240c3800b000a)) (q (w 0xb7412e827d020a 0xc144802700b2 0x26072803f00b6 0x2436e80d50171) (w 0xb7409d8187027e 0xc144802700b2 0x5fc072803f00b6 0x5fc131400984ba))))) (q (q (q (q (w 0x97402d80030012 0x262d789808007 0xac1e981830159 0x9e257853a8017) (w 0x1cda01fc36907a5 0x4404e405b848e 0x2b605c80710172 0x1e4426782790139)) (q (w 0x3560388bad0db2 0x3965d686d902d5 0xcbc53781630369 0x140fc82a70006) (w 0x203c3fe889b02f2 0x5c35382c70ff6 0x41207dc11109ae 0x1b643c880fb06fa))) (q (q (w 0x2e41bc85db175a 0x201a07dc0e501aa 0x41e5d686d90f22 0x15240e6885d0a15) (w 0xf54042813b0bfe 0x133c263813f0116 0x169c00281f9020e 0x135c5d686d90bbe)) (q (w 0x2e41bc85db0222 0x3ec072817901aa 0x5e2042c6a7058e 0xd206ac18f0296) (w 0xe2435881b50b62 0x1ff465f889d10ee 0x1a9c00281f90ff2 0x5c201ac11109ae)))) (q (q (q (w 0x15cc24140e582ea 0x13a467f40fb8336 0x42634f89f2820f 0x47601584b3077d) (w 0x2fd43b585f31421 0x4c609783b28247 0xdbc0a4c34d0056 0x26e20a5c6cd0ece)) (q (w 0xd0a0a8c6930dba 0x55e09d818f0502 0x46a017c285005d 0x4a45af411b865a) (w 0x59e1cf834082c7 0x26644f681d10455 0x1a120b5c6a10d3e 0x222c561886f0562))) (q (q (w 0x5c61b68c3682df 0x3e20bac2f911d1 0x77a0c1cbe31a12 0xe9c6e341879162) (w 0xedc0aa418b876e 0x8941a0805d06d2 0xd1c1a5832d074a 0xe8c14d836f16be)) (q (w 0x524338832c82ab 0x4c40aa83a7069a 0x54c06741558d9a 0xa540b88b3505a2) (w 0x33e5f1872d06da 0x7820a9c0650ba1 0x845ad41718826 0x3c406b81768043)))))) (q (q (q (q (q (w 0x30f206bc1250fc2 0x71c03d412589ae 0x1b4c02e822504ee 0x1ee1b383b7074e) (w 0x52c3ed81630659 0x19244ec414b86ce 0xd020b1c9e113b6 0xfe01f83bf025e)) (q (w 0xfc0f28c3f0ef9 0x52c38c871b184a 0x14ea01fc36700f6 0x1ee2f785f3064e) (w 0x18e40ff804d0289 0x4f2026c1a30c6e 0x2a040ea86850372 0xf2a0a2c7f906ea))) (q (q (w 0x3120a5c3670586 0x3e45bd41778642 0x3e611d86d9166a 0xe140a284d70201) (w 0x32c254817914de 0x63c14081b102da 0x4440458005058e 0x1b943c9810501be)) (q (w 0x22c400181770dba 0x22d44738afe831b 0x94c32e886f197e 0x23b41c18a9b09ae) (w 0x12a44308a6f0202 0x1e4c0d8816d0196 0x22c400186dd0dca 0x311c0bb818d04fa)))) (q (q (q (w 0x40657c8065031a 0x5b60ca839b0799 0x43208bc367022d 0xa740bf4177914e) (w 0x229c080810d031b 0x562080c18d0202 0x412080c1010f26 0x2fec1418b351912)) (q (w 0xe443d08cbf02f2 0x2b3458883cf0706 0x2b409f8289166e 0x9f43c986870d2a) (w 0xc24080813b09aa 0xe6c66883c6821b 0x5641898a6f0036 0x43405c824100f2))) (q (q (w 0x9f43c981fd0612 0x2be40888013058e 0x3540d880948037 0x1da434380ad0512) (w 0x4ec08884d50026 0xa406540798202 0x44426a80d50362 0xa2403c80b90276)) (q (w 0x2ec09c40298202 0x6c01480798336 0x1e4c00982c715f2 0x44453401b8ed2) (w 0x2b3426588a68053 0x2fec16987a1078e 0x1b74184827d0f26 0x3e204ac01b0d9a))))) (q (q (q (q (w 0x6c432140ad8f26 0x68413e87930177 0x1852065c0ad0e36 0x38743af40f98f26) (w 0x1e4c07c8acd0dae 0x436349801a81f3 0x1c5c38d8ce70195 0x3e2065c769015a)) (q (w 0x3e6184827d08ee 0x73c06682370175 0x32c0868a130882 0x1da413e87930202) (w 0xa407c809515f2 0x296a04ac01b01f2 0x1e5c01f40bb8bee 0x346c52d8b0d13c6))) (q (q (w 0x2be4502854b1452 0xa408086dd1426 0x1b74001810d139e 0xa604a801b059a) (w 0xb04457817b0165 0x1cb41bb831515ba 0x299a01fc27d0f26 0x16c45980b3957a)) (q (w 0x28aa02dc0030452 0xdc32e89d10176 0xda05dc8610006 0xf0c02d80bb1772) (w 0xde001824710c2 0x16e2fb85171619 0x25400d817f0211 0xdc1e0800300b6)))) (q (q (q (w 0xfc57c8101015a 0x6c04a80290ed2 0xb0c620834080b7 0x1b9c05dc3670296) (w 0xdc6c0805b1426 0x4040568af90e36 0xa400d827d0f26 0x1da404a803f021a)) (q (w 0x16e2ff8bf0806f 0x27245dc808f1365 0x2be4092805b0e6e 0x91c01f8003006e) (w 0x25400d87690202 0x1e4c03c401b8052 0x6e3b480950036 0x2f941ce8c2b014d))) (q (q (w 0x3e45e940298f26 0x9f4184802901be 0x322014c01b0202 0xde00d80df0362) (w 0xa400d817f1535 0xa40bf403f806e 0xa601b803f1156 0x6c099827102ed)) (q (w 0x2e2008c0290022 0x44101869706b2 0x45a00dc0ad0e36 0x2be401a40298616) (w 0x17cc00981ed0506 0xa200dc01b0402 0x6c0bc80298536 0x26a00dc0130f26))))))) (q (q (q (q (q (q (w 0x6c06f80358dca 0x80c0098105058e 0x7c1e1401b8022 0x440aa80ad006f) (w 0x4ac02d403f8dbe 0x4400f89ad13ba 0x16e00881bb048e 0x1b741d98bf701d1)) (q (w 0xe44041829b181a 0x1b7c01f805b06ce 0x255a01fc01b0022 0x139202dc011003e) (w 0x4402d80798dca 0xfc014801b8036 0x2e8c00d40298f26 0xddc64d401b8052))) (q (q (w 0x85424c83d88053 0x1e4c0c183ef03f6 0x6c14983010052 0xa600887bc8037) (w 0x2fc201fc01109c9 0x16e00d80030be6 0x3ac00881bb0052 0x20c2aa85d08107)) (q (w 0x16a041c0110052 0x6ec0148083048e 0xa600880790022 0x1141a381291669) (w 0xd9c056871b0e32 0x11437382c2808b 0x7c1e1803f008b 0x440148059015a)))) (q (q (q (w 0x26445f0899a807f 0x4435089a31326 0x442e8801b007e 0x3dc0c5834a807f) (w 0x2b438d83670262 0x2b401f80370d9a 0x2be4008802900b2 0x1b9c38080ba8053)) (q (w 0x179439086e91846 0xde3c984a70ad6 0x100c07a87ed1081 0xdc09d81570bf2) (w 0x14342c5858d08be 0xfe4564884d10b2 0x1a8c70a880d027e 0xa042d484d70be6))) (q (q (w 0x4410186970172 0xca40c78111020a 0x6741ed86ae807f 0x1ee43518a7910ca) (w 0x1ff438a84131136 0x4ec14484d50686 0xfc0568717008a 0xa0410081f90006)) (q (w 0x2e416380050386 0x4410181ed0d2e 0x6c0c78111020a 0xfec012403f8052) (w 0x2b240eb835306a2 0x20343fe83750216 0x16a426b85f31c2a 0x11a022c3850502))))) (q (q (q (q (w 0x135465f40478d46 0x1c64023813b0512 0x5e41c28045015a 0xb1c34b80b9007e) (w 0x80c0fc800303da 0x63c14082010022 0x37c08881050036 0xfe01480130052)) (q (w 0x80a022c6e50171 0xa401ac011006a 0x1ec06a403f807e 0x23421684d3006e) (w 0x6c16386970172 0x47c2a280110406 0x44401f8553027e 0x4c01480df0402))) (q (q (w 0xfc08f80eb0052 0x1e4c067402995f2 0x1c6b54037859a 0x17cc32e8b18807f) (w 0x268c4c98999132a 0x44350899f1352 0xdc166872d015a 0x2cd2023c01b0052)) (q (w 0x11c02dca9f11a6 0x11e014872d0022 0xdc26b85f301a9 0x6c014872d015a) (w 0x37c02381110402 0x4402d8047058e 0x11c00980290e5a 0x2e40e4813e8037)))) (q (q (q (w 0x6a014c6970d46 0x1cc2db401b95f2 0x2eb40cc8806806f 0x11e3ca8073099e) (w 0xb0c1a081950791 0x1a7c023899680b7 0x11e00d80110d42 0x2143518073027d)) (q (w 0x7b400882030036 0x6e023803501be 0x6c00980110071 0xc240b68a6e8023) (w 0x1742009c79d04fa 0x22d405089db0782 0xd600880328037 0x18a463884d90469))) (q (q (w 0x2bd44088b7f10de 0x169c03940398502 0x1a7c0d789af008f 0x444df88b515ea) (w 0x26bc139800280f3 0x1a8434f82f31322 0x29ba03cc0790e6e 0x26cc4d7807b8ad2)) (q (w 0x1e603c854b0aae 0x9ca041c011001d 0x445ec89d5061e 0x21600880830066) (w 0x23e00180130255 0x1e450c8d890109 0x11c0d740858022 0x11e39b88b515ea)))))) (q (q (q (q (q (w 0xd3c04ac3210479 0x11c2db81471582 0xc9c29e4085810a 0x194019409b86fe) (w 0x16da053c0110106 0xc445a4047808e 0x10cc04d873702ea 0x159c02388b1125a)) (q (w 0x1e40478085014e 0x1a84106899a8063 0x11e2a58545010e 0xa04042c0090135) (w 0x22c449689c50866 0x51c32e86a1132e 0x11c03d89fb05b6 0x1e401885450aae))) (q (q (w 0x1cda018c6dd0022 0x26c4047801b8036 0x11e00880311416 0x1514350820d1331) (w 0x5ac0238031010e 0x203c45f40318062 0x1b9c0fa404799ca 0x11c047c17900f3)) (q (w 0x61409d84d50406 0x5c41a140478022 0x371434285ef07e6 0x63c14087f91502) (w 0x135410181c3008e 0x15f410684cf0276 0x29bc4b186fc808f 0x5140bc409b83e2)))) (q (q (q (w 0x4e403180ff06e2 0x66c13e83210c16 0xa0470a85af0f3a 0x72c101809b031e) (w 0x11c045816f11aa 0x135406f8105030a 0xb1c00281110276 0x383a023c0110062)) (q (w 0x169c0bc835519ca 0x440c2807300f2 0x235404d815a80c7 0x18c09f808b02de) (w 0x1416380470006 0x4ec26a80df020a 0x3852023c0310222 0x26e26a8b970f96))) (q (q (w 0x18a023c6dd008d 0xc40828005058e 0x152409f84d50dba 0xc4088813b008e) (w 0x70c283868480c7 0x1d4c1a781390406 0x203c3ce80730b4e 0xb1c3fd88891186)) (q (w 0x441408185000a 0x18c001818f0dba 0x13540238549027e 0xc408881050276) (w 0x18e03d81de808f 0x10cc00282c70109 0xa04031892d0dba 0x159c03d8187031e))))) (q (q (q (q (w 0x4440828185008e 0xc637280110062 0x50a023c0111ab1 0x133c01884e50086) (w 0xb403940638afa 0x10c4688459084a 0x1a842be84cf1342 0x229c01880630d26)) (q (w 0x4c4674402d8062 0x2d41d44063869e 0x772042c35d0b86 0x482053c27d0642) (w 0x29c25e40ad8506 0xaec52e8752814f 0x1a5c0538202816b 0xb401880b90177))) (q (q (w 0xa0400e81788193 0x324038401d8506 0xb601680310172 0x444df8151028d) (w 0x444df89b70636 0x51c18d899e8063 0x4436e800f0d42 0x27a463989d48193)) (q (w 0x1b740a340cb8022 0x1a34012816f019f 0xa1c06480cb05fa 0x1c4c1418281050a) (w 0x22d457a80310e22 0x82065c02d0e6e 0x322010c65f0092 0x347459f4049805a)))) (q (q (q (w 0x4452287371166 0x326024802d00ca 0x2bd466b8d6301f9 0x198401040e98022) (w 0x140401c40218e1e 0x8e40d78d8f147a 0x8443780e90dba 0x124064808505fa)) (q (w 0x2bd440880cb155e 0xc439b88b51586 0x863728011005a 0x47c2aa80650f79) (w 0x142a010c02d0042 0xa1c01286931abe 0xbf45618713050a 0x1cdc45a8af50d1a))) (q (q (w 0x8c431f40398022 0x375c0b281a300aa 0x1a4c5148d5f1472 0xbf43468039155e) (w 0x204455e8885008e 0x22d445988bd15ea 0x11a024c0110e6e 0x11c0a380090072)) (q (w 0x12402c86df0f66 0xc421d802116ea 0x6c4d84009805a 0x6e00480111416) (w 0x6c5fe8153023d 0x33aa004c02d0012 0x1a840358991019a 0x1d44d9814116a6)))))))) (q (q (q (q (q (q (w 0x26fc2dc88e90006 0x6e00889b70aaa 0x1dca010c75d0005 0x8400d829b053e) (w 0x1fc400a89c10006 0xaa459284a08037 0x19ea010c5b90556 0x284c68d84d51516)) (q (w 0x2ef401086930b72 0xc09582f313ee 0xa74004802d0036 0xb4001801b0256) (w 0x27dc0238bd30012 0xbcc001801b0256 0x47a010c02d0012 0x33445444031853a))) (q (q (w 0x1e1c1ce87390112 0x4ac13e80310042 0x2400182f30036 0x27dc5fe401b805a) (w 0xc00d89b10256 0xcc004c00905e6 0x16e407e401b8022 0x22d457a801b0212)) (q (w 0xb40048d6b0e6e 0x1bf200dc009114e 0x860f88a6f0736 0x2427f812b114e) (w 0x311a00dc01b0006 0x67a004c01b0012 0x16ec3f9885302d2 0x2f9a00dc713005e)))) (q (q (q (w 0x16e400d82bd0a06 0x221434283f90802 0x160c18f8813157a 0x6bc46488c3119a) (w 0x7e436e8005058e 0x10ec0c282010b72 0x129a00dc01101be 0x70c00d402f864e)) (q (w 0x6c0be82028037 0x1d4200dc6e5020a 0x105c46481af00c6 0x214201cc85d063e) (w 0x16ec01280430466 0xa1c0bc80390a16 0x4143898283050a 0xc2413e81850b72))) (q (q (w 0x2945f440258022 0x9414e813b09aa 0x1a5c101865b0b72 0x80400d80b901be) (w 0x80c0bf8011030a 0x9600d80b90d2e 0x1d4c464830304d9 0x61400c817906aa)) (q (w 0x4436f80ad000a 0x1a5c0bf82028073 0x196c0128039008f 0x16e4082801b0172) (w 0x6e00881850402 0x134c00282c717cd 0x8042dc808d0dba 0x5e2012c011030a))))) (q (q (q (q (w 0xc401ccba300da 0x9405c8047023e 0x6c08f801d01be 0x24082802d0222) (w 0xb400d811f01d6 0x56a00dc0090222 0x4ea00ec13f0042 0x61410080259146)) (q (w 0x6f406b40318022 0x22143428c310346 0x23342c18895157a 0x140d788c91186) (w 0x1b74008818503f2 0x38438784db09b2 0x63c14080310a4e 0x6142dc8105003a))) (q (q (w 0x6c09f85530116 0x2406f82010222 0x4fc02f8011005a 0x112018c0090036) (w 0x6c09f80310d2a 0x2d4c071401b8012 0x6bc0bc88c91606 0x41450386dd00da)) (q (w 0x61408882010b72 0xb400480df05e6 0x74008801b0006 0x7600d80030012) (w 0xa2409d80810ed5 0x440c2820103f2 0xc414e80388063 0x6c0018111020a)))) (q (q (q (w 0x2405c802d01be 0x7405c8071003a 0xa240e6401d8012 0xd543a988c30606) (w 0x140f682c702f2 0x16436f801909ae 0x16e408281f9003a 0x614088802d0402)) (q (w 0x4400d80030012 0x6609b80228013 0x6e55180e714dd 0x319c34f817d135d) (w 0x133c40385dc803b 0x3a011c79d00e6 0x266a007c011019e 0x29bc5fa8b731546))) (q (q (w 0x1d3413d88c3157a 0x8c2d385dd00a2 0x267a016c79d00e6 0x1a842db802d118e) (w 0x6ec004800f0106 0x2ccc176801a801f 0x27ea00dc56f099e 0x3c016c69f02fa)) (q (w 0x22ec07840318022 0x27140338ab10c4a 0x169c2d9801911ea 0x2401080cf0e9a) (w 0x2af434f8039876a 0x2bd417e88b30daa 0x2af40914045916a 0x169c24b40479166)))))) (q (q (w 0x2a8c2f281af0146 0x149c36e81c90aba 0x4240678c148093 0x2bd400480470092) (w 0x740078045116a 0xd3c09c40458062 0x2e12023c79d0e9e 0x29bc028876d032a)) (w 0x1e7413e84bd0032 0x93 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4686035996356653801525),(1,12215287865),(2,15704457325),(3,110513133887609),(4,1736884),(5,66498668621144953944506458),(6,999920077648904267),(7,9371986419925696585819),(8,253),(9,127008694001833),(10,17114234932),(11,102266796179507),(12,1040455223746404553),(13,8523409190181767028905),(14,127005673594932),(15,1144037462735388731),(16,15503646889),(17,129757473317065),(18,64682217385393313702125636),(19,8523413694331284504774),(20,1017931727580889129),(21,990907380299677786),(22,1135034111032787065),(23,127008023060570),(24,9371986419922743795803),(25,138551887888505),(26,13422788729),(27,123709823451257),(28,285881050356543889365726999556572511794051208865816620),(29,13490364585),(30,1747438439814627332),(31,8265096208210587492441),(32,1459212463790161989),(34,113950630485098722661179483),(35,1711491564801335404),(36,115460939182386167634272383),(37,14094321396290587451451),(38,63477776521376308217160526549160935454),(39,1842014031989407748),(41,11437233557519181594646),(43,8634071626479874457757),(44,2089050),(45,77379554418014326361620654),(46,13691617436),(48,222855202075917003447540531204),(51,1769956437951479812),(52,931007684855556156964268351544),(55,1058457525681610842),(56,13422755943),(57,15101296841),(59,1040444775902650537),(60,15503679671),(61,127008694264009),(62,572025876112662581),(63,846779546095394975),(67,963886881912594521),(69,116561655300165),(71,127005874913338),(72,114855332398787750544638024),(73,123709487956126),(74,15101034665),(75,631387203395111917692555845682),(77,35893375125071806059556665987529613362),(78,11275272295),(80,229256563482677),(83,123708548481193),(84,972895729361346708),(85,8302007711856162234504),(86,140195786039347),(87,63475763668198435427893396),(89,227057674444855),(90,309517654212945820042580606996),(91,38388006945221697059070014),(92,15436021862),(93,1013420429157531751),(94,106664775925909),(95,520009945263184042463725751491961427296260),(96,8523418196279832281269),(97,1805985234970443780),(98,1040455223410622633),(103,15503171693),(104,8523395679932775022761),(105,8523368657784919105626),(106,56221765798946216851783762),(108,1040456320841851048),(109,98967321255976),(110,127008828481687),(111,17046683768),(114,12617969311018801160223),(117,2089175),(118,14463945280673305444382),(119,117111478739113),(121,1711436585125765173),(125,15101239501),(126,208922712449116),(129,1040448626072551593),(130,12080578612),(131,120960709206197),(132,123158725075040),(135,65289927318515056148496520),(136,14228062292),(140,8518926508086191010336330683416580),(141,8191345267310241005658),(142,8634067133876034289754),(143,123159665344601),(147,87421711769690),(149,92367097372725),(150,873787398823305306),(151,102815008776282),(152,129205166891098),(153,17047289982),(154,117112149811369),(155,15503990945),(156,140752589389993),(157,14362280022),(158,11342758052),(159,13422755912),(160,8518926508086191019344079693971460),(163,15704498285),(164,8670960622023990534234),(166,1013431976378998965),(167,9002835366219147919508),(173,11275272265),(174,14352138889383889002526),(175,123708951167152),(177,102766959763461586377465914),(179,1013432525530710106),(185,115463853326510728799469599),(186,100067638444037),(188,12483231802),(190,15503794345),(194,16912449656),(199,12214796342),(201,109963377582134),(215,208922913775708),(224,1153048510817804457),(226,11363464596172608782381),(228,1040455773166674121),(229,13422755881),(237,1751948089373245444),(241,8486407597498865926313),(242,122609976328282),(246,15704457322),(252,983045),(256,15033368672),(257,11275272232),(261,15101239477),(275,1040401341300351067),(278,117111478780085),(286,123707676098729),(287,7858884998530153046070),(289,15100878911),(291,123159664599129),(292,123707676098736),(303,102767992835179502549819465),(306,1148536116775297198),(312,17114652897),(324,123159664590943),(326,1711506404919828540),(331,76775312959227681924882633),(332,13020602547),(334,118210990366889),(336,13020651699),(348,37782326334113491792052260),(353,13825990843),(355,15704457315),(356,846777897163456660),(357,999914579554418778),(371,633893310161398315570353668255),(382,208915598319661),(387,918833841128571028),(390,1040455223410860239),(398,14020579461491594338364),(399,3449173),(402,14295916634),(403,14430134362),(416,13825851550),(427,129206240960602),(428,15503646898),(437,123709890928730),(440,13691756731),(447,123710025162842),(455,13490266278),(459,123710025097306),(464,122609976205402),(477,121510330343514),(478,121510330736730),(479,999920077649428570),(489,999920077649821786),(491,229252805451826),(496,9371954918370355429467),(502,855787295105949855),(522,12544200351321898524740),(544,188574767734871),(572,1144041311227420798),(579,129661279064764051601571908),(581,13624737989),(589,15503909015),(595,127008023134409),(626,15436415097),(627,117571356758811707972272146),(634,14430134434),(658,127007217705118),(680,968391031363494057),(705,3449189),(731,13423149177),(750,123709890928812),(773,15101051049),(789,1720444882952609847),(804,1531277205727518793),(874,3383607),(888,127008761438399),(955,8438017250203577189429330403844146),(958,123160269340830),(971,207266465456219),(1010,968389381894693023),(1016,126455917781044),(1022,231453774987314),(1032,3416373),(1033,3449141),(1043,3383611),(1050,187475256156247),(1055,13691756725),(1057,14094456504279408271414),(1066,1153045214564942037),(1078,4686036004055584063548),(1079,229254751731762),(1090,3514721),(1091,1724947384008138837),(1095,112162870960277),(1098,3449143),(1100,3416427),(1107,15436677241),(1109,17114398841),(1119,11363757331797856657449),(1122,13423149193),(1123,572025879401341019),(1129,134152566669469),(1162,11437553315291949621286),(1167,139649252049017),(1174,1040450275608412329),(1249,15101001903),(1331,210015244214327),(1335,1892510),(1340,8523413684433464918178),(1349,126035128795223068785655858),(1351,1711436585126076501),(1353,106663500832919),(1354,199019994112074),(1357,139651399532665),(1358,11363757331797856657444),(1361,1040449725718405270),(1367,1387207645035118597),(1368,210015244181551),(1369,881511234947517659560595226660),(1374,3383679),(1376,4612231013361833705528),(1383,1040432681140428963),(1388,12282380447),(1402,3416445),(1403,3121529),(1406,109963646017594),(1411,227064117452862),(1419,3449209),(1428,123709958095056),(1431,14093884482798926389303),(1432,3137917),(1449,3449175),(1490,208915598762076),(1496,1013428674756788372),(1505,25569517662),(1511,210015244525655),(1517,1720444882751512638),(1519,12544200349672563974164),(1523,4612172461069388365874),(1528,572023679438487608),(1529,11585127268431583174682),(1530,210015244476503),(1543,209465085984824),(1546,1711436585126076507),(1560,1720444883153903647),(1562,1711436584387518493),(1583,1878069771338784859),(1598,572025879401300030),(1613,117110606307506),(1630,572025879334207580),(1644,8523364145386782736542),(1655,15503483038),(1677,8486511197879192567903),(1717,1008922878186299481),(1725,14295720117),(1740,918838790138970266),(1745,990909030104334517),(1752,8265096218102433816648),(1762,15101313225),(1769,1153045212282880169),(1771,208915598680141),(1782,1243039682212888597),(1787,972882535221813384),(1806,140752321093808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1244f7824317b5 0x12602388c3157a 0x1b5455e82fd0071 0x2bd412187768073) (w 0x844e282810072 0xe6004801b09d2 0xd3c16181370795 0xe4461874f0122)) (q (w 0x33c024801b061a 0x1514004827d0f3a 0x2a8a01cc7370d3e 0x14614b804981ba) (w 0x91c028822713e5 0x3c00e80090072 0x11434f87370062 0x642d38be68063))) (q (q (w 0x51c004813309ba 0xe60088a450dba 0xe450d801b1535 0x1b7451f865d0012) (w 0x7423c89d70502 0x1a457b8c148037 0x6c0088a451462 0xc452286dd028e)) (q (w 0xda007c011001e 0x6e007800906d6 0x19d415681db10dd 0x2f3c4cf4031837a) (w 0x22cc55e86a11336 0x6e00d82470e6e 0xc9400d84a70b6d 0xca00dc009001e)))) (q (q (q (w 0x44004836b0032 0x230c1c18b068033 0x1e74023860b10aa 0x6400480cf06d6) (w 0xb6008802c8033 0x6a019c0490391 0x5f4084402d805a 0x2fc0c940378032)) (q (w 0xd7401b8dd702fa 0x221417e80cf0e9e 0x22cc45e8af5157a 0x91c39b8175116a) (w 0x3b201bc0210032 0x30c45588aaf00ce 0x375c61a81930502 0x2bd44088abd05fa))) (q (q (w 0xcc01088b51166 0x151406940398012 0xcc08480390e6e 0x640048325006e) (w 0x6c007801d005a 0x660be891f001f 0x6e0ea809f00a5 0x1b9400780191535)) (q (w 0x29bc0ca82e6801f 0x8c2ee82510496 0x662b784cf00e6 0x139200ec1d50279) (w 0x29c4534023801e 0xdc2011c023001e 0xb63ce813901f6 0xde68d824717e1))))) (q (q (q (q (w 0x10c0f181e7021d 0xa74190838f0aa2 0x229c01cc27d0aba 0x2451c803709ca) (w 0x52201bc023001e 0x1a4c01b4043877a 0x91c3768264806f 0x232458b88a70e6e)) (q (w 0x28a42d586df035e 0xdc02c8693146e 0x4400780090046 0xd5c1dd802a801f) (w 0xd1c11282a100ba 0x10c09883711b32 0x8c037802a8047 0x17b2011c3250262))) (q (q (w 0x444fd402b8022 0x10e0088184806f 0x97a022c0110519 0x4bc29240118022) (w 0x7941df83d30236 0x80c09e81ef03d6 0x11e27481b90386 0x13f4030801b0279)) (q (w 0xe4101401b8a4e 0x1a1c34a8697027e 0x14606780428073 0x840c7801d1229) (w 0x2a7445f81b90406 0x206c07988c91026 0x3c08280430142 0x1db42fd815c803b)))) (q (q (q (w 0x156618876b00a7 0xaf404c83d709cd 0x160c40987fd0d0a 0x11c02a88d711aa) (w 0x2e9461a85a7007a 0x7e427e82fd1bae 0x11e14085270086 0x6e40de83df0035)) (q (w 0xff425f8685090e 0x14c01e401b8b7a 0x7ac66c40538ed6 0x4f4054892d03de) (w 0x2c40dc83210ac2 0xd742df80b50572 0xd6c0e240558086 0x5cc00d805500a6))) (q (q (w 0x204c44a87fd157a 0x232446188cd0b06 0xa0402181f9008e 0x63c01988c7027e) (w 0x7b408280430042 0x740bc86dd058e 0x2e410080df00a2 0x6e00780090072)) (q (w 0x1a8c0148049027d 0xe405c801b0406 0x8a00dc00f0012 0x2f0c3a68c150b4e) (w 0x7c010818e803b 0x37c08280430002 0x1f4077818e8003 0x1a5409f80df0086)))))) (q (q (q (q (q (w 0x4fa011c6970406 0x37b415e402981de 0xce0c7828110de 0x30d406187dd0052) (w 0x235c46a881315ea 0x1b2c364867f0ed6 0x10c0fc84fd003a 0x196c14480df0402)) (q (w 0x5e434b82030d2a 0x20ec55940238046 0x2a5401e804f0062 0x2bd444c804505fa) (w 0x23542de85bf0b06 0x7b45e78cbd11ae 0x196c34a8023000a 0x10c0fc84fd0172))) (q (q (w 0x4ec14480df0402 0x6c144876a8047 0x1aca014c00f01be 0xd1435182110082) (w 0x841c8829b0406 0x1a14019800909fa 0xf441d87dd0062 0x30d41a7804f0186)) (q (w 0x226402282fd1bae 0x23542c1881315ea 0x7b4163802911ae 0x40bc8051003a) (w 0x7e400484fd0046 0x37c10081050086 0x3c00d813b0512 0xb1c05680968037)))) (q (q (q (w 0x16ac08286df000a 0x804021801b00b2 0x223c5d8401b801e 0x4f42b980fb1ba6) (w 0xb7c17081d5019a 0x10c05083851036 0x6c004828104fa 0x4fa00ec00f020a)) (q (w 0x8e00d86950176 0x72a014c00f0172 0xc63ce82030032 0x63c00d879d0039) (w 0x5e200ec00f0042 0x24018801d005a 0x3c06f801b001e 0x3c011401d8052))) (q (q (w 0x8c13880b88047 0x3e007801d0036 0xefc02b848d0055 0xb0c1a0812f0596) (w 0x35aa00dc6e7064e 0x6a00ec11f005e 0x3200dc6e903ca 0x22643a686af0b4e)) (q (w 0x221c3b5400d95ea 0x2fd453389dc8047 0x3bc45340299086 0x3c09580030012) (w 0x1a5c06d402b8fe2 0x24007800301de 0xae01580b900e2 0x4ac00f80791359))))) (q (q (q (q (w 0x3c01580030042 0xc010812b002a 0x23a00ac02b001e 0xb54004823f0002) (w 0x3c01580030402 0xac372801501be 0x23140558a6e8003 0xbcc00480190ae6)) (q (w 0xac00080130f3a 0x280a000c00f0006 0xe60a874d0b5e 0x462004c2a70001) (w 0xef4183400f8b56 0x406381070776 0x401d88a68027 0x24007401589ca))) (q (q (w 0x22d457a8002801f 0x4600880368033 0x7e000829306b1 0xae0008015000e) (w 0x5200cc0190e6d 0x4c2db402d8dba 0x49c3be402f8056 0x122c08e800b07a6)) (q (w 0x31c1058c9b0a46 0x6bc3a785a7069e 0x1cbc01681470056 0xc6000802f064a) (w 0xce000820b048d 0xbc0198c0f0061 0x148c245800a805f 0x1cbc06388d31936)))) (q (q (q (w 0x16da005c001064a 0x12ec1f040318056 0x31406380d10152 0x408183150ac2) (w 0x54017802b006f 0x4243ce81c08073 0x1cdc5608797069e 0x51c01c80331536)) (q (w 0x54015802f005a 0xbe01585b70002 0x151400e837f01a1 0x1a7c6d8401d864e) (w 0x2bd40d7823d0067 0x1cdc56088b5069e 0x51c015801d0073 0x5418a802f005a))) (q (q (w 0x21c01c401d8002 0xb40a3802b003a 0x760008315005e 0x66c2668e1d0cad) (w 0x2b042a2803f0f3a 0xe6000834f107e 0x8f200ccd6b0031 0x413e83150072)) (q (w 0xe40af80768073 0xc5413e801d0032 0xb40a3802b002a 0xac2db8001005e) (w 0x6437280148033 0x6401580348033 0x40a6823c8033 0x6244e183b0803b))))))) (q (q (q (q (q (q (w 0x59a00ec60b003a 0x7c00a402d872e 0xec01b8012805f 0x2fcc0c940378002) (w 0x230c18f882702c6 0xfb4001834f1192 0x2bc08a8181025a 0xe000803b017a)) (q (w 0xe8446380231405 0xc21885430bde 0x9f40678a6f09ea 0x8e56780008007) (w 0xbcc01180030069 0xe000803b0032 0xc7c57a831d0021 0xd3c3b588d711aa))) (q (q (w 0x150c1f685ef0742 0x10c41a086dd0fca 0x13d400182990dd2 0x126c13e86e70076) (w 0x400c82f30046 0xec00e80371536 0x54017801905e6 0x1c2db40038002)) (q (w 0x40178003000f 0x169c63e8a9a8007 0xfb41c1818102c2 0x644063883f060e) (w 0xa2008c001028e 0x4b43a780299662 0x2a4c64d80af069e 0xde00080c70532)))) (q (q (q (w 0x169c1de8029035d 0x51c01b84091b46 0x4d40088a9b0002 0x9f436e8a6f0002) (w 0xd400c82f30046 0xbc00180150056 0x8e0198c7c8023 0x230c55e804b15f9)) (q (w 0xe0c1f6834f063a 0x51c54d8a6f0046 0xd413e80110dba 0xbc00180150056) (w 0x29bc0c48b288007 0x8f441f84cd1c3a 0x43ce827d0c16 0x6417980030023))) (q (q (w 0xbc0034003802a 0x22ac0008003000f 0x400380010076 0xec53788a68007) (w 0xc1b0827d00fe 0x2001c0310002 0xc5c00040078e5e 0x661b08000802b)) (q (w 0x2011c2c90001 0x31c00040298526 0xbe0a780008057 0x2018cd7b0001) (w 0x30400040338076 0xde09a8000806b 0x201cc22d0001 0x240a0403b8416))))) (q (q (q (q (w 0x606c80008013 0x7e201ec0030085 0xcc038403f8006 0x2e404e80030172) (w 0xc7c00740418006 0xf401f86490aa6 0xbc56c8cee801f 0x1c02080290042)) (q (w 0x1bc400640078056 0xd3c537803507da 0xa24597886d11aa 0x5e41c280130276) (w 0x54018827d031e 0xdc01d820101be 0x10436e800503da 0xb1c4638003007a))) (q (q (w 0x1c10086dd000a 0xf401d804101be 0x14402040058006 0x2a4537400d8006) (w 0xac02080150ac2 0x1d342d3800a8027 0x23541a78af50072 0x4ec1448b2f10da)) (q (w 0xec100800d0026 0xc40bc80df070a 0xf40028007031e 0x2bd407e40058006) (w 0x16ac2f9862b11aa 0x80402080df000a 0x63c01881790076 0x1b94001803d000e)))) (q (q (q (w 0x7c02040058082 0xc9c2168026800f 0x2a2c46a400b8ad6 0x63c0bc8017165e) (w 0xc01e84d50b72 0x1a440d48a788027 0x104c00980190046 0x2d4c5ef85290162)) (q (w 0x47c26a8009106a 0x4005813b0512 0x16406f80150066 0x1408882010b72) (w 0xc01f803d0082 0x2cc0bc4001800e 0x1b74547801b1186 0x63c06f8041019e))) (q (q (w 0x140888059000e 0x9401e80030402 0x4045805901be 0xf410080050222) (w 0x270c01640018006 0x80c0e580151b8a 0x402080150022 0x231c06f40018006)) (q (w 0x10410086e50013 0x2e001803d0002 0x24c30583930039 0x5408980a9118a) (w 0x460cd804100f6 0x9d44628df70125 0xd3c12483c9047a 0x144418f88c90ea6)))))) (q (q (q (q (w 0x66c04580110162 0x2c3ce807b01d6 0x135c0208545002a 0x1408880010b5e) (w 0xc01e800d000e 0x407580088017 0xf40018201001a 0xd3c04a815a8013)) (q (w 0x4618f88c90ea6 0x22c20a800d027e 0x16bc020800900f6 0x2c00281110002) (w 0x132004c03d0006 0x3941c5888111aa 0x2dc007844118be 0x42d784d701be))) (q (q (w 0x4ec006818f0222 0x47c1448201000e 0xc01e8009000a 0x102005c0410dca) (w 0x6406a400f8dba 0xb1c53781890792 0x1b942f780df001e 0x540cd813f1b8a)) (q (w 0x426b80410a92 0x4ec00380050222 0xc005879d0012 0x1b9c00c805a8027) (w 0x15f44e1809b002e 0x1408885af002a 0x17fc009879d000e 0x10400080090276)))) (q (w 0x3c163800b099e 0x1052003c03d0006 0x1c09f808b0022 0x1408880010b5e) (w 0xc009800b001a 0x9c406f4001807a 0xc020800b0002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  intro h32 h50 h52 h58 h59 h61 h64 h76 h96 h114 h119 h120 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457215 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,Z4114,Z972,Z972⟩,(R u50 Z1710 50),Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3759,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1220 57),(R u6 Z1921 6),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u76 Z564 76),Z3921,(R u76 Z564 76),(R u76 Z564 76)⟩,(R u96 Z1402 96),Z2124,(R u120 (R u119 Z2889 119) 120)⟩,⟨⟨(R u71 Z726 71),Z4005,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,(R u76 Z2269 76),Z3296⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3581,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1035,Z4135,Z1035,Z1035⟩,Z1769,Z2424⟩,⟨⟨(R u1 Z386 1),Z3823,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1260 121),(R u7 Z1965 7),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R Z601 u5 5),Z3945,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 (R u76 Z1418 76) 96),Z2167,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z804 1),Z4042,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1570 96),(R Z2326 u125 125),Z3318⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3651,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u52 Z1805 52),Z2462⟩,⟨⟨Z457,Z3868,Z457,Z457⟩,Z1301,(R Z2034 u56 56),(R u50 Z2759 50)⟩,⟨⟨(R u6 Z642 6),Z3963,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,(R Z2221 u123 123),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u50 Z858 50),Z4062,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1628 96),Z2346,Z3373⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3710,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1150 71),Z1869,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u76 Z507 76),Z3899,(R u76 Z507 76),(R u76 Z507 76)⟩,(R Z1345 u59 59),(R u57 Z2080 57),(R u120 (R u119 Z2835 119) 120)⟩,⟨⟨Z682,Z3985,Z682,Z682⟩,(R u96 Z1508 96),(R u76 Z2253 76),(R Z3206 u125 125)⟩,⟨⟨Z916,Z4082,Z916,Z916⟩,(R u1 Z1659 1),Z2371,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1000 u116 116),Z4120,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1724,Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3775,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),(R u70 Z1935 70),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u76 Z574 76),Z3927,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u96 Z1406 96),Z2135,(R u120 Z2899 120)⟩,⟨⟨(R u71 Z732 71),Z4011,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2283,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1045,Z4141,Z1045,Z1045⟩,Z1777,Z2430⟩,⟨⟨(R u65 Z405 65),Z3837,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1270,(R u71 Z1988 71),Z2706⟩,⟨⟨Z616,Z3949,Z616,Z616⟩,Z1428,(R Z2191 u59 59),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z821 65),Z4047,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,Z2330,Z3323⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3666,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1097 70),Z1829,Z2473⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,Z1316,Z2048,(R u50 Z2770 50)⟩,⟨⟨(R u6 Z651 6),Z3969,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),Z2225,(R Z3104 u116 116)⟩,⟨⟨Z873,Z4067,Z873,Z873⟩,(R u96 Z1636 96),Z2357,Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u119 (R u71 Z1156 71) 119),Z1883,(R u121 Z2525 121)⟩,⟨⟨Z516,Z3907,Z516,Z516⟩,(R Z1370 u123 123),(R u121 Z2093 121),(R u120 (R u119 Z2839 119) 120)⟩,⟨⟨(R u7 Z694 7),Z3991,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1512,Z2257,Z3211⟩,⟨⟨Z926,Z4088,Z926,Z926⟩,(R u65 Z1676 65),Z2379,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z4124,Z1004,Z1004⟩,(R Z1745 u114 114),Z2414⟩,⟨⟨Z368,Z3782,Z368,Z368⟩,(R u57 Z1235 57),(R u70 Z1944 70),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u76 Z578 76),Z3933,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1410,(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z4032,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,(R u96 Z1561 96),(R Z2302 u61 61),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3602,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1054 u69 69),Z4146,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1786,Z2434⟩,⟨⟨Z421,Z3854,Z421,Z421⟩,Z1277,(R u71 Z1997 71),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z625,Z3955,Z625,Z625⟩,Z1442,(R Z2195 u59 59),(R Z2998 u114 114)⟩,⟨⟨(R u65 Z832 65),Z4052,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1586,Z2336,Z3331⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3690,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),Z1847,Z2484⟩,⟨⟨Z490,Z3880,Z490,Z490⟩,Z1320,Z2059,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z667 70),Z3975,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2231,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z896 u114 114),Z4072,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1640,Z2361,Z3386⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3724,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1194 96),(R Z1901 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u76 Z555 76),Z3911,(R u76 Z555 76),(R u76 Z555 76)⟩,(R Z1374 u123 123),(R u121 Z2102 121),(R u119 Z2844 119)⟩,⟨⟨(R u7 Z703 7),Z3995,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2261,(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z933,Z4104,Z933,Z933⟩,Z1687,Z2383,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z4130,Z1019,Z1019⟩,Z1754,Z2419⟩,⟨⟨(R u1 Z377 1),Z3803,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1252 121),(R u70 Z1951 70),(R u52 Z2655 52)⟩,⟨⟨Z586,Z3937,Z586,Z586⟩,(R u96 Z1414 96),Z2161,(R u121 Z2933 121)⟩,⟨⟨(R u96 Z781 96),Z4037,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1565 96),Z2309,(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1076 6),Z4157,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,(R Z2458 u64 64)⟩,⟨⟨(R Z443 u12 12),Z3861,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1291 u58 58),(R u119 (R u71 Z2003 71) 119),(R u119 Z2742 119)⟩,⟨⟨Z633,Z3959,Z633,Z633⟩,(R Z1453 u61 61),Z2214,Z3090⟩,⟨⟨Z845,Z4057,Z845,Z845⟩,(R u96 Z1623 96),Z2341,Z3339⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3697,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R Z1851 u116 116),Z2488⟩,⟨⟨(R u76 Z501 76),Z3884,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1330,(R u57 Z2072 57),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z674 70),Z3981,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2240,Z3201⟩,⟨⟨Z903,Z4078,Z903,Z903⟩,(R u1 Z1650 1),Z2366,Z3413⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3739,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1202 120),(R u6 Z1909 6),(R u50 Z2548 50)⟩,⟨⟨(R u76 Z559 76),Z3917,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1384,(R u121 Z2109 121),(R u119 Z2850 119)⟩,⟨⟨(R u71 Z717 71),Z3999,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1522 96),(R u76 Z2265 76),(R u120 Z3292 120)⟩,⟨⟨Z947,Z4110,Z947,Z947⟩,(R u50 Z1701 50),Z2389,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z978,Z4115,Z978,Z978⟩,Z1715,Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3760,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1223 57),(R u6 Z1924 6),(R u50 Z2560 50)⟩,⟨⟨(R u76 Z569 76),Z3922,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1403,Z2126,(R u120 (R u119 Z2893 119) 120)⟩,⟨⟨(R u71 Z727 71),Z4006,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2270,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3582,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1037,Z4137,Z1037,Z1037⟩,Z1773,Z2425⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1261 121),(R u7 Z1967 7),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R Z602 u5 5),Z3946,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1419 96),Z2168,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4043,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1571,(R Z2327 u125 125),Z3319⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3654,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u70 Z1091 70),Z4166,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u52 Z1811 52),Z2464⟩,⟨⟨(R u76 Z459 76),Z3873,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1312,Z2038,(R u50 Z2760 50)⟩,⟨⟨(R u6 Z644 6),Z3964,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,(R Z2222 u123 123),(R Z3101 u123 123)⟩,⟨⟨(R u50 Z860 50),Z4063,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1629 96),Z2348,Z3375⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3712,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u119 (R u71 Z1152 71) 119),(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨(R u76 Z510 76),Z3902,(R u76 Z510 76),(R u76 Z510 76)⟩,(R Z1346 u59 59),(R u57 Z2081 57),(R u120 (R u119 Z2836 119) 120)⟩,⟨⟨Z686,Z3986,Z686,Z686⟩,(R u96 Z1509 96),Z2254,(R Z3207 u125 125)⟩,⟨⟨Z919,Z4084,Z919,Z919⟩,(R u65 Z1670 65),Z2372,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1001 u116 116),Z4121,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1730,Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3776,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),(R u70 Z1938 70),(R u119 Z2632 119)⟩,⟨⟨(R u76 Z575 76),Z3928,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u96 (R u76 Z1407 76) 96),(R Z2138 u58 58),(R u120 Z2900 120)⟩,⟨⟨Z735,Z4012,Z735,Z735⟩,Z1552,(R Z2297 u61 61),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3593,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1048,Z4142,Z1048,Z1048⟩,Z1778,Z2431⟩,⟨⟨(R u65 Z409 65),Z3839,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1272,(R u71 Z1991 71),Z2707⟩,⟨⟨Z618,Z3950,Z618,Z618⟩,Z1430,Z2192,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z824 65),Z4048,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2332,Z3325⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3670,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),Z1830,Z2476⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,Z1317,(R u120 Z2049 120),(R u50 Z2771 50)⟩,⟨⟨(R u6 Z653 6),Z3970,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1479 u125 125),Z2226,Z3158⟩,⟨⟨Z876,Z4068,Z876,Z876⟩,(R u96 Z1637 96),Z2358,Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3718,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,Z1886,(R u121 Z2528 121)⟩,⟨⟨Z519,Z3908,Z519,Z519⟩,(R Z1371 u123 123),(R u121 Z2096 121),(R u120 (R u119 Z2840 119) 120)⟩,⟨⟨(R u7 Z695 7),Z3992,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1513,(R u76 Z2258 76),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨Z928,Z4089,Z928,Z928⟩,(R u65 Z1679 65),Z2380,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,Z4126,Z1006,Z1006⟩,Z1746,Z2415⟩,⟨⟨(R u1 Z370 1),Z3786,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),(R u70 Z1946 70),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u76 Z579 76),Z3934,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u76 Z1411 76),(R Z2143 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z772 76),Z4033,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u96 Z1562 96),Z2303,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3603,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1057,Z4153,Z1057,Z1057⟩,Z1789,Z2435⟩,⟨⟨Z431,Z3858,Z431,Z431⟩,Z1280,(R u71 Z1999 71),(R Z2725 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3956,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1445,(R Z2196 u59 59),Z3052⟩,⟨⟨(R u65 Z835 65),Z4053,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1614 96),Z2337,Z3333⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3691,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R Z1848 u116 116),Z2485⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,Z1321,Z2064,Z2787⟩,⟨⟨(R u70 Z668 70),Z3976,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2234,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z897 u114 114),Z4074,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1644 1),Z2362,Z3388⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3733,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u120 Z1196 120),(R Z1902 u69 69),(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨(R u76 Z556 76),Z3912,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1375,(R u121 Z2104 121),(R u119 Z2845 119)⟩,⟨⟨(R u7 Z704 7),Z3996,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1518 96),(R u76 Z2262 76),(R u119 Z3257 119)⟩,⟨⟨Z939,Z4105,Z939,Z939⟩,Z1693,Z2385,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,Z4131,Z1022,Z1022⟩,Z1757,Z2420⟩,⟨⟨(R u1 Z379 1),Z3805,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1255 121),Z1952,(R u52 Z2656 52)⟩,⟨⟨Z590,Z3938,Z590,Z590⟩,(R u76 Z1415 76),Z2164,(R u121 Z2934 121)⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z4038,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,(R u96 Z1566 96),Z2311,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1077 6),Z4159,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z448 76),Z3862,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1292 u58 58),(R u119 (R u71 Z2004 71) 119),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3960,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),(R Z2217 u123 123),Z3094⟩,⟨⟨Z847,Z4058,Z847,Z847⟩,(R u96 Z1624 96),Z2342,Z3341⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3706,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),Z1852,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u76 Z503 76),Z3885,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1333,(R u57 Z2074 57),(R Z2804 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3982,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2250,Z3202⟩,⟨⟨Z907,Z4079,Z907,Z907⟩,(R u1 Z1653 1),Z2367,Z3415⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1912 6),(R u50 Z2551 50)⟩,⟨⟨(R u76 Z560 76),Z3918,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1390,Z2112,(R u119 Z2858 119)⟩,⟨⟨(R u71 Z720 71),Z4000,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1523 96),Z2266,Z3293⟩,⟨⟨Z950,Z4111,Z950,Z950⟩,Z1704,Z2390,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,Z4117,Z979,Z979⟩,Z1720,Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3762,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u76 Z570 76),Z3923,(R u76 Z570 76),(R u76 Z570 76)⟩,(R u76 Z1404 76),Z2130,(R u120 (R u119 Z2894 119) 120)⟩,⟨⟨(R u71 Z729 71),Z4009,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2276,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3585,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,Z4138,Z1039,Z1039⟩,Z1774,Z2427⟩,⟨⟨(R u65 Z399 65),Z3833,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1263,(R u7 Z1971 7),(R u52 Z2667 52)⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,(R u96 (R u76 Z1420 76) 96),Z2169,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z811 1),Z4045,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,(R Z2328 u125 125),Z3320⟩⟩,⟨⟨⟨Z190,Z3661,Z190,Z190⟩,⟨(R u70 Z1093 70),Z4167,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u52 Z1813 52),Z2465⟩,⟨⟨(R u76 Z460 76),Z3874,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1313,(R u120 Z2043 120),Z2761⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1476 u125 125),Z2223,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u50 Z863 50),Z4065,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1634 96),Z2351,Z3376⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3713,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1153 71),(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z512,Z3905,Z512,Z512⟩,(R Z1348 u59 59),(R u57 Z2083 57),(R u120 (R u119 Z2837 119) 120)⟩,⟨⟨(R u7 Z688 7),Z3987,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1510 96),Z2255,(R Z3208 u125 125)⟩,⟨⟨Z921,Z4085,Z921,Z921⟩,(R u65 Z1673 65),Z2374,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1002 u116 116),Z4122,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1742 u114 114),Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3778,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1232 57),(R u70 Z1940 70),(R u119 Z2633 119)⟩,⟨⟨(R u76 Z576 76),Z3929,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u96 Z1408 96),(R Z2140 u58 58),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,Z1553,(R Z2299 u61 61),Z3302⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3594,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1051 u69 69),Z4144,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2432⟩,⟨⟨(R u65 Z411 65),Z3840,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1274,(R u71 Z1993 71),Z2710⟩,⟨⟨Z619,Z3951,Z619,Z619⟩,Z1434,(R Z2193 u59 59),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z828 65),Z4049,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1578,Z2333,Z3327⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3677,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),Z1832,Z2482⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,Z1318,(R u120 Z2051 120),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z661 70),Z3973,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),Z2228,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z882,Z4069,Z882,Z882⟩,(R u96 Z1638 96),Z2359,Z3384⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1164,Z1892,(R u121 Z2529 121)⟩,⟨⟨Z526,Z3909,Z526,Z526⟩,(R Z1372 u123 123),(R u121 Z2098 121),(R u120 (R u119 Z2841 119) 120)⟩,⟨⟨(R u7 Z697 7),Z3993,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1514,(R u76 Z2259 76),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨Z929,Z4102,Z929,Z929⟩,(R u65 Z1681 65),Z2381,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1013,Z4127,Z1013,Z1013⟩,Z1748,Z2416⟩,⟨⟨(R u1 Z373 1),Z3787,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1249 121),(R u70 Z1949 70),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z580,Z3935,Z580,Z580⟩,(R u96 Z1412 96),Z2155,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u96 Z775 96),Z4034,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1563 96),Z2304,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1063 6),Z4155,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1794,Z2436⟩,⟨⟨Z440,Z3859,Z440,Z440⟩,Z1281,(R u119 (R u71 Z2000 71) 119),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z628 u69 69),Z3957,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),Z2207,(R u52 Z3072 52)⟩,⟨⟨(R u65 Z837 65),Z4054,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1616 96),Z2339,Z3335⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3692,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R Z1849 u116 116),Z2486⟩,⟨⟨(R Z495 u12 12),Z3882,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1322,(R u57 Z2067 57),Z2788⟩,⟨⟨(R u70 Z670 70),Z3977,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2235,Z3196⟩,⟨⟨Z898,Z4075,Z898,Z898⟩,(R u1 Z1647 1),Z2363,Z3390⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3735,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u120 (R u96 Z1198 96) 120),(R Z1904 u69 69),(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u76 Z557 76),Z3915,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1377,(R u121 Z2106 121),(R u119 Z2847 119)⟩,⟨⟨(R u7 Z706 7),Z3997,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1519 96),Z2263,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z942,Z4107,Z942,Z942⟩,(R u50 Z1696 50),Z2387,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1027 u5 5),Z4132,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1760,Z2421⟩,⟨⟨(R u1 Z382 1),Z3806,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1257 121),Z1958,(R u52 Z2657 52)⟩,⟨⟨Z596,Z3939,Z596,Z596⟩,Z1416,Z2165,(R u121 Z2942 121)⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,(R u96 Z1567 96),(R Z2323 u125 125),(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z4160,Z1079,Z1079⟩,Z1800,(R Z2460 u64 64)⟩,⟨⟨(R u76 Z450 76),Z3863,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1293 u58 58),Z2016,Z2753⟩,⟨⟨(R u6 Z638 6),Z3961,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R Z2219 u123 123),Z3097⟩,⟨⟨(R u50 Z854 50),Z4060,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1626 96),Z2343,Z3351⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3707,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),Z1860,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u76 Z504 76),Z3886,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1334,(R u57 Z2076 57),(R u120 (R u119 Z2833 119) 120)⟩,⟨⟨(R u70 Z677 70),Z3983,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2251,Z3204⟩,⟨⟨Z909,Z4080,Z909,Z909⟩,(R u1 Z1655 1),Z2368,Z3417⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 (R u96 Z1207 96) 120),(R u6 Z1915 6),(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u76 Z562 76),Z3919,(R u76 Z562 76),(R u76 Z562 76)⟩,(R (R Z1398 u12 12) u32 32),Z2117,(R u120 (R u119 Z2887 119) 120)⟩,⟨⟨(R u71 Z721 71),Z4003,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,(R u76 Z2267 76),(R u96 Z3294 96)⟩,⟨⟨Z951,Z4112,Z951,Z951⟩,(R u50 Z1705 50),Z2392,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z999 u116 116),Z4118,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1721,Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3763,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),Z1926,Z2594⟩,⟨⟨(R u76 Z571 76),Z3924,(R u76 Z571 76),(R u76 Z571 76)⟩,Z1405,Z2132,(R u120 (R u119 Z2895 119) 120)⟩,⟨⟨(R u71 Z730 71),Z4010,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2280,(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,Z4139,Z1041,Z1041⟩,Z1775,Z2429⟩,⟨⟨(R u65 Z403 65),Z3835,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1269,(R u7 Z1973 7),Z2700⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,(R u76 Z1421 76),Z2170,(R u121 Z2975 121)⟩,⟨⟨Z814,Z4046,Z814,Z814⟩,Z1573,Z2329,Z3321⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3665,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1095 70),Z1821,Z2472⟩,⟨⟨(R u76 Z463 76),Z3875,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1315,(R u120 Z2045 120),Z2762⟩,⟨⟨(R u6 Z650 6),Z3968,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1477 u125 125),Z2224,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z872,Z4066,Z872,Z872⟩,(R u96 Z1635 96),Z2356,Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3715,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u119 (R u71 Z1155 71) 119),Z1880,(R u57 Z2506 57)⟩,⟨⟨Z513,Z3906,Z513,Z513⟩,Z1365,Z2086,(R u120 (R u119 Z2838 119) 120)⟩,⟨⟨(R u7 Z691 7),Z3988,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1511 96),(R u76 Z2256 76),(R Z3209 u125 125)⟩,⟨⟨Z925,Z4087,Z925,Z925⟩,(R u65 Z1675 65),Z2377,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1003 u116 116),Z4123,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1744 u114 114),Z2413⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3780,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),(R u70 Z1941 70),(R u119 Z2639 119)⟩,⟨⟨(R u76 Z577 76),Z3930,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u76 Z1409 76),(R Z2141 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z4014,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,(R Z1559 u32 32),(R Z2301 u61 61),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),Z4145,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2433⟩,⟨⟨Z417,Z3841,Z417,Z417⟩,Z1275,(R u119 (R u71 Z1994 71) 119),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z622,Z3952,Z622,Z622⟩,Z1440,(R Z2194 u59 59),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z830 65),Z4051,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,Z2335,Z3328⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3689,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R Z1846 u116 116),Z2483⟩,⟨⟨Z487,Z3879,Z487,Z487⟩,Z1319,(R u120 Z2054 120),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z664 70),Z3974,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2229,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4071,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1639 96),Z2360,Z3385⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3722,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 Z1191 96),Z1895,(R u121 Z2531 121)⟩,⟨⟨(R u76 Z554 76),Z3910,(R u76 Z554 76),(R u76 Z554 76)⟩,(R Z1373 u123 123),(R u121 Z2100 121),(R u119 Z2843 119)⟩,⟨⟨(R u7 Z700 7),Z3994,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1516,Z2260,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z931,Z4103,Z931,Z931⟩,(R u65 Z1682 65),Z2382,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z4129,Z1017,Z1017⟩,Z1751,Z2418⟩,⟨⟨(R u1 Z376 1),Z3801,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1251 121),(R u70 Z1950 70),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z583,Z3936,Z583,Z583⟩,(R u96 (R u76 Z1413 76) 96),Z2160,(R u121 Z2932 121)⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z4036,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,(R u96 Z1564 96),Z2306,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1067 6),Z4156,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1795,(R Z2456 u64 64)⟩,⟨⟨(R Z442 u12 12),Z3860,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1283,(R u71 Z2002 71),(R u119 Z2729 119)⟩,⟨⟨(R Z630 u69 69),Z3958,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1451 u61 61),Z2211,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z840,Z4055,Z840,Z840⟩,(R u96 Z1619 96),Z2340,Z3337⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R Z1850 u116 116),Z2487⟩,⟨⟨(R Z496 u12 12),Z3883,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1328,(R u57 Z2070 57),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z673 70),Z3978,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2237,Z3197⟩,⟨⟨Z900,Z4076,Z900,Z900⟩,(R u1 Z1649 1),Z2365,Z3412⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3737,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1200 96),Z1905,(R u50 Z2547 50)⟩,⟨⟨(R u76 Z558 76),Z3916,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1379,(R u121 Z2107 121),(R u119 Z2849 119)⟩,⟨⟨(R u71 Z714 71),Z3998,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1520 96),(R u76 Z2264 76),Z3291⟩,⟨⟨Z945,Z4108,Z945,Z945⟩,Z1698,Z2388,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3579,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,Z4134,Z1032,Z1032⟩,Z1763,Z2422⟩,⟨⟨(R u1 Z383 1),Z3809,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1258 121),(R u7 Z1962 7),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z599,Z3942,Z599,Z599⟩,(R u76 Z1417 76),Z2166,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z798 1),Z4040,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1569 96),(R Z2325 u125 125),Z3317⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R u70 Z1086 70),Z4161,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u52 Z1802 52),(R Z2461 u64 64)⟩,⟨⟨(R u76 Z451 76),Z3866,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1294 u58 58),Z2022,(R u50 Z2758 50)⟩,⟨⟨(R u6 Z641 6),Z3962,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,(R Z2220 u123 123),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z856,Z4061,Z856,Z856⟩,(R u96 Z1627 96),Z2345,Z3372⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3708,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1148 71),Z1866,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u76 Z506 76),Z3895,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1344 u59 59),(R u57 Z2078 57),(R u120 (R u119 Z2834 119) 120)⟩,⟨⟨(R u70 Z679 70),Z3984,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),Z2252,(R Z3205 u125 125)⟩,⟨⟨Z913,Z4081,Z913,Z913⟩,(R u1 Z1658 1),Z2369,Z3422⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3758,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1216,(R u6 Z1918 6),(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨(R u76 Z563 76),Z3920,(R u76 Z563 76),(R u76 Z563 76)⟩,(R (R Z1400 u12 12) u32 32),Z2121,(R u120 (R u119 Z2888 119) 120)⟩,⟨⟨(R u71 Z723 71),Z4004,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,(R u76 Z2268 76),(R u120 Z3295 120)⟩,⟨⟨(R u52 Z955 52),Z4113,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u50 Z1707 50),Z2394,Z3500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
