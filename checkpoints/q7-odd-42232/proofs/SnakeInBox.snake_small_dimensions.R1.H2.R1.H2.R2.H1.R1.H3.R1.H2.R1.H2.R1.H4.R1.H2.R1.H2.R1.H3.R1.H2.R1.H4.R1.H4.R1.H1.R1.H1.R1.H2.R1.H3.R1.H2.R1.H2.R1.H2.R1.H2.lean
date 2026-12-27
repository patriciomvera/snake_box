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
private def s2454326 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12482723857) (lf 286725) (lf 286725)) (lf 15906349229) (lf 6376005711) (lf 16980549845)) (node (node (lf 1695919) (lf 136351925076026) (lf 1695919) (lf 1695919)) (lf 105015642841255) (lf 1777753) (lf 3178765)) (node (lf 972878685320413320) (lf 9298010295745849426076) (lf 69825364418639) (lf 3162439)) (node (lf 3557072931) (lf 117111747289283) (lf 6912811049) (lf 3359103))) (node (node (node (lf 873787397950718084) (lf 16643981329) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702697) (lf 14027448521) (lf 140754468897004)) (node (node (lf 10134659219) (lf 128657088397396) (lf 10134659219) (lf 10134659219)) (lf 136901614297269) (lf 136904298930391) (lf 3162391)) (node (lf 237595) (lf 17114325151) (lf 8265145767599913156766) (lf 3490133)) (node (lf 127004935774371) (lf 127008023060679) (lf 129758144315562) (lf 13422862408))) (node (node (node (lf 1368199) (lf 136350717116456) (lf 1368199) (lf 1368199)) (lf 12148170915) (lf 102157552558725185994768402) (lf 17249067261)) (node (node (lf 117110136283283) (lf 139652607492186) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 6376087579) (lf 3211559)) (node (lf 6375596059) (lf 17248542881) (lf 843875) (lf 3424613)) (node (lf 828759099802173604) (lf 119311039013061) (lf 16980484301) (lf 17046741118))) (node (node (node (lf 918828892453732484) (lf 109963377180726) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464594523139899412) (lf 1098997070630109332) (lf 3162371)) (node (lf 14429708439) (lf 68723570860085) (lf 8389402709) (lf 3473719)) (node (lf 15100813471) (lf 5570617411) (lf 565285) (lf 3252619)) (node (lf 129205167055019) (lf 981897982156300482) (lf 17181573296) (lf 14630469639)))) (node (node (node (node (lf 548883) (lf 14227767313) (lf 548883) (lf 548883)) (lf 4228243499) (lf 7449862223) (lf 2039929)) (node (node (lf 401425) (lf 117661166649416) (lf 401425) (lf 401425)) (lf 828762948696850582) (lf 53332287348809) (lf 3293453)) (node (lf 50031738740763) (lf 69823216705567) (lf 123710025195679) (lf 3408201)) (node (lf 99517145063587) (lf 1630279) (lf 8120770601) (lf 3506559))) (node (node (node (lf 303109) (lf 17046683665) (lf 303109) (lf 303109)) (lf 11879686313) (lf 15101206729) (lf 2089087)) (node (node (lf 10403111059) (lf 119861129461846) (lf 10403111059) (lf 10403111059)) (lf 12416639145) (lf 16711885015) (lf 3162395)) (node (lf 10805813403) (lf 140200551866543) (lf 1843297) (lf 3490135)) (node (lf 100617059360931) (lf 7896134315035445444742) (lf 8389501035) (lf 14362386518))) (node (node (node (lf 13490266249) (lf 102266661453876) (lf 13490266249) (lf 13490266249)) (lf 12282388627) (lf 14295916691) (lf 2105599)) (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 11584834534455804051482) (lf 122060489244826) (lf 3244331)) (node (lf 12819112095) (lf 17248526513) (lf 7181492323) (lf 3441003)) (node (lf 1400875) (lf 972891882211819656) (lf 69826438324303) (lf 11275395112))) (node (node (node (lf 253959) (lf 126456051843126) (lf 253959) (lf 253959)) (lf 9002857885867424759956) (lf 1761367) (lf 3227907)) (node (lf 118209782210711) (lf 12685107381) (lf 8389304397) (lf 3359035)) (node (lf 1335331) (lf 13624729795) (lf 7449927719) (lf 3449251)) (node (lf 3020251173) (lf 7315497035) (lf 679987) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 14630469649) (lf 1335429) (lf 1335429)) (lf 11879702699) (lf 13893198023) (lf 1153058410180837560)) (node (node (lf 1450129) (lf 128656283091016) (lf 1450129) (lf 1450129)) (lf 31339772813353) (lf 66526963769429) (lf 3244303)) (node (lf 120409073885339) (lf 12819325111) (lf 140202833862815) (lf 3342673)) (node (lf 1368103) (lf 47834057990211) (lf 59930564976683) (lf 11274616837))) (node (node (node (lf 1351813) (lf 102265856147496) (lf 1351813) (lf 1351813)) (lf 3691421747) (lf 6107603027) (lf 210015244501054)) (node (node (lf 46732801122323) (lf 136353804124246) (lf 46732801122323) (lf 46732801122323)) (lf 1515701) (lf 14564368585) (lf 3178785)) (node (lf 12684861589) (lf 9371806279240076607646) (lf 123710025113761) (lf 3318163)) (node (lf 6715398561535624495238) (lf 4899528773) (lf 68726792478765) (lf 15033475168))) (node (node (node (lf 630801) (lf 119858847760436) (lf 630801) (lf 630801)) (lf 1482805) (lf 14698569923) (lf 17249050873)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 855787295844221098) (lf 6510305365) (lf 3391797)) (node (lf 12819095703) (lf 1153025970829459616) (lf 15504007331) (lf 3309935)) (node (lf 58827831861283) (lf 129206509478091) (lf 13503516619794991923246) (lf 12214919222))) (node (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 12617996333166656798742) (lf 3416479)) (node (lf 14563942551) (lf 139100906021045) (lf 53332690034775) (lf 3522875)) (node (lf 11208532131) (lf 4899512387) (lf 127008761233574) (lf 3219847)) (node (lf 11879686315) (lf 13758980293) (lf 2007219) (lf 16912449543)))) (node (node (node (node (lf 1597575) (lf 15435874321) (lf 1597575) (lf 1597575)) (lf 12819226795) (lf 1712209) (lf 8389500989)) (node (node (lf 5570207763) (lf 117661971955796) (lf 5570207763) (lf 5570207763)) (lf 1405189058262908968) (lf 119311441764553) (lf 3178773)) (node (lf 120409073868947) (lf 12819292335) (lf 140202699612319) (lf 3375445)) (node (lf 88859811084653856798556166) (lf 118210990497987) (lf 13355929156955920744490) (lf 12214255621))) (node (node (node (lf 319495) (lf 119858042454056) (lf 319495) (lf 319495)) (lf 3959873587) (lf 5839151171) (lf 140754602934462)) (node (node (lf 12147925139) (lf 126458467762266) (lf 12147925139) (lf 12147925139)) (lf 1515689) (lf 16711950553) (lf 3293473)) (node (lf 4228128799) (lf 12819308721) (lf 1153045214564843680) (lf 3490145)) (node (lf 89462576903014139050622984) (lf 5973286921) (lf 15906726093) (lf 16643981317))) (node (node (node (lf 1679505) (lf 136351522422836) (lf 1679505) (lf 1679505)) (lf 33538930286613) (lf 46734814781461) (lf 17249018081)) (node (node (lf 10671546515) (lf 139653681234026) (lf 10671546515) (lf 10671546515)) (lf 855786745484361882) (lf 8389353557) (lf 3522869)) (node (lf 1318945) (lf 4765294659) (lf 811077) (lf 3424627)) (node (lf 129204227498147) (lf 120410416439491) (lf 17181802704) (lf 14227767303))) (node (node (node (lf 1433735) (lf 119859250413626) (lf 1433735) (lf 1433735)) (lf 11437260579666835947542) (lf 999917878962176150) (lf 3547567)) (node (lf 972865490509791368) (lf 12685058205) (lf 69825498701903) (lf 3547567)) (node (lf 12013854883) (lf 5704884293) (lf 843849) (lf 3441021)) (node (lf 11879686309) (lf 15906480325) (lf 134155586912434) (lf 12080021521))))) (node (node (node (node (node (lf 155655) (lf 12483436602) (lf 155655) (lf 155655)) (lf 8707709976289488486564) (lf 7449747535) (lf 16980549813)) (node (node (lf 927837191354318982) (lf 138550948364346) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642742935) (lf 53332287348821) (lf 3195149)) (node (lf 1269787) (lf 1564735) (lf 69825364418591) (lf 3211591)) (node (lf 29140078370853) (lf 117111747322053) (lf 991305) (lf 3383707))) (node (node (node (lf 1089541) (lf 16644186232) (lf 1089541) (lf 1089541)) (lf 11879702697) (lf 15101206735) (lf 1153060609204256956)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 12416639145) (lf 15101272279) (lf 3211543)) (node (lf 4093878293) (lf 105015911309487) (lf 9371954918371161194654) (lf 3359063)) (node (lf 100617059377319) (lf 127007486173379) (lf 1062978719843958954) (lf 14227767301))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 14430150867) (lf 17249067257)) (node (node (lf 12147990677) (lf 126458870415456) (lf 12147990677) (lf 12147990677)) (lf 34638710399019) (lf 6107586587) (lf 3227943)) (node (lf 4228112407) (lf 12685090993) (lf 876643) (lf 3457381)) (node (lf 828755251310133384) (lf 972891882211819716) (lf 16980484269) (lf 139271))) (node (node (node (lf 253969) (lf 116560447045686) (lf 253969) (lf 253969)) (lf 103915996881045) (lf 9002984002601856041108) (lf 3187075)) (node (lf 14429905047) (lf 68723570860077) (lf 6510256157) (lf 3522871)) (node (lf 1319069) (lf 13356277955) (lf 1603340847549022244) (lf 3375481)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 140753327751344) (lf 14630838362)))) (node (node (node (node (lf 548899) (lf 14228267092) (lf 548899) (lf 548899)) (lf 7449468971) (lf 14027448523) (lf 206716306915384)) (node (node (lf 663569) (lf 119860189937736) (lf 663569) (lf 663569)) (lf 855785096552431766) (lf 66526963769431) (lf 3326221)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 123710025162959) (lf 3424585)) (node (lf 99517413531813) (lf 47833655337027) (lf 1925227) (lf 3539327))) (node (node (node (lf 565253) (lf 17046839422) (lf 565253) (lf 565253)) (lf 1450157) (lf 8265082710607389065360) (lf 69826438225983)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 136901614297257) (lf 136904298930389) (lf 3195163)) (node (lf 10537361557) (lf 140200551866527) (lf 6510338137) (lf 3539287)) (node (lf 127005338427555) (lf 8486430125394151096454) (lf 7315742797) (lf 14630469637))) (node (node (node (lf 7379454313395251101828) (lf 109963242962996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550824099) (lf 14698602707) (lf 17249067233)) (node (node (lf 7822230220957683957892) (lf 139653010145376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584825526706189451290) (lf 122060489179290) (lf 3309867)) (node (lf 14966595743) (lf 17248526497) (lf 7181459523) (lf 3457387)) (node (lf 32438613270563) (lf 972891882211803272) (lf 69826438324271) (lf 12080021511))) (node (node (node (lf 385055) (lf 128655075131446) (lf 385055) (lf 385055)) (lf 9002839869819446395028) (lf 12617996333166656897094) (lf 3293443)) (node (lf 7896026205551422750854) (lf 12685107373) (lf 8389304349) (lf 3391803)) (node (lf 2885984291) (lf 15235342531) (lf 15503999174) (lf 3473785)) (node (lf 7315234859) (lf 630853) (lf 203416228479026) (lf 15704342535)))) (node (node (node (node (lf 1597573) (lf 14630920282) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 14966972619) (lf 136905573990584)) (node (node (lf 1712273) (lf 136352864600136) (lf 1712273) (lf 1712273)) (lf 66524279136309) (lf 66526426865737) (lf 3260687)) (node (lf 102815008776339) (lf 12819325103) (lf 122610245099727) (lf 3162451)) (node (lf 30239321546787) (lf 56630687948871) (lf 61030076801067) (lf 11275378728))) (node (node (node (lf 1613957) (lf 109962437656616) (lf 1613957) (lf 1613957)) (lf 3959857203) (lf 5704933443) (lf 1720444884026638398)) (node (node (lf 46732801187861) (lf 138552827412566) (lf 46732801187861) (lf 46732801187861)) (lf 16711622837) (lf 16711885013) (lf 3211553)) (node (lf 846764701413228692) (lf 12819341489) (lf 1153045214564909264) (lf 3375457)) (node (lf 8486285992611741450374) (lf 5436416071) (lf 8389501005) (lf 15435874309))) (node (node (node (lf 368669) (lf 123157382692916) (lf 368669) (lf 368669)) (lf 33538661834789) (lf 14698569875) (lf 17249050849)) (node (node (lf 47832447049751) (lf 139653412798566) (lf 47832447049751) (lf 47832447049751)) (lf 855787295844221082) (lf 6510305357) (lf 3424565)) (node (lf 14966579351) (lf 1153025970829394080) (lf 15772442819) (lf 3482023)) (node (lf 10994736874783114616866) (lf 120410282221763) (lf 17248919761) (lf 12482723847))) (node (node (node (lf 1433745) (lf 109963645616186) (lf 1433745) (lf 1433745)) (lf 34638441930775) (lf 118211661586583) (lf 3449251)) (node (lf 14564139157) (lf 139100906021037) (lf 69825498701915) (lf 3277119)) (node (lf 11476967587) (lf 5704818755) (lf 15503769766) (lf 3375485)) (node (lf 11611234469) (lf 15906480331) (lf 1859795) (lf 17046683655)))) (node (node (node (node (lf 1335443) (lf 15436226662) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 53331750412361) (lf 208915598770236)) (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 136903762043093) (lf 3195157)) (node (lf 837756402579759250) (lf 12819292319) (lf 140202699579599) (lf 3391829)) (node (lf 88859811120685952352403462) (lf 127007083520195) (lf 13355938164155175485482) (lf 12214902838))) (node (node (node (lf 581639) (lf 123156577386536) (lf 581639) (lf 581639)) (lf 3691405331) (lf 5839151123) (lf 140754602934462)) (node (node (lf 14295408787) (lf 128657491050586) (lf 14295408787) (lf 14295408787)) (lf 16711622825) (lf 16711885001) (lf 3424547)) (node (lf 6375612447) (lf 17248542905) (lf 9445746397715736690848) (lf 3514795)) (node (lf 97318121824421) (lf 99135164195684672269221896) (lf 15906726061) (lf 16644087928))) (node (node (node (lf 1417373) (lf 138550545711156) (lf 1417373) (lf 1417373)) (lf 11363464596172608782372) (lf 12544182333624451366932) (lf 2105593)) (node (node (lf 12282159251) (lf 138555109113976) (lf 12282159251) (lf 12282159251)) (lf 1548349) (lf 8389353549) (lf 3359031)) (node (lf 1297054836638056464) (lf 5033730115) (lf 811045) (lf 3473779)) (node (lf 129205167038635) (lf 129206509461699) (lf 17181802672) (lf 14228185172))) (node (node (node (lf 1695879) (lf 123157785346106) (lf 1695879) (lf 1695879)) (lf 11437233557518980268054) (lf 972895731106496662) (lf 3383707)) (node (lf 972878685320429716) (lf 16980091061) (lf 69825498701855) (lf 3178821)) (node (lf 12013887651) (lf 97926090784102505085681668) (lf 843817) (lf 3473789)) (node (lf 12685025453) (lf 1062963875027697860) (lf 16980582645) (lf 12080783412))))) (node (node (node (node (node (lf 286727) (lf 13422362641) (lf 286727) (lf 286727)) (lf 1433647) (lf 5302214727) (lf 16443416757)) (node (node (lf 139273) (lf 139650460008506) (lf 139273) (lf 139273)) (lf 855785096552530086) (lf 48934106603593) (lf 3244301)) (node (lf 32437673631771) (lf 69823216705591) (lf 123710025195735) (lf 3227975)) (node (lf 3557105701) (lf 918844288368394372) (lf 991273) (lf 3408255))) (node (node (node (lf 73733) (lf 16912449553) (lf 73733) (lf 73733)) (lf 1450159) (lf 14027432137) (lf 140754468896956)) (node (node (lf 12013707411) (lf 138552693194836) (lf 12013707411) (lf 12013707411)) (lf 1515703) (lf 136903762043081) (lf 3227927)) (node (lf 237589) (lf 105015911309471) (lf 9371954918371161129118) (lf 3408215)) (node (lf 127005338443943) (lf 127008023044291) (lf 129207784521898) (lf 14228168788))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 14698586323) (lf 17249067257)) (node (node (lf 14295474325) (lf 128657893703776) (lf 14295474325) (lf 14295474325)) (lf 34638576050203) (lf 12765570287405265141786) (lf 3457321)) (node (lf 6375596055) (lf 17248526521) (lf 811075) (lf 3506533)) (node (lf 828759099802173576) (lf 936859236700815496) (lf 1135037413930401964) (lf 1187975))) (node (node (node (lf 385041) (lf 119858981978166) (lf 385041) (lf 385041)) (lf 6936804533563976614036) (lf 1098995421161226388) (lf 3195139)) (node (lf 118208171532435) (lf 68723570810925) (lf 8389402701) (lf 3211577)) (node (lf 15100813469) (lf 13624713411) (lf 1892455) (lf 3408249)) (node (lf 837765199746654370) (lf 1679437) (lf 811091) (lf 15033171975)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001425) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 14027448519) (lf 140754200461528)) (node (node (lf 1187977) (lf 123158724870216) (lf 1187977) (lf 1187977)) (lf 855784546461073558) (lf 66526426882121) (lf 3162383)) (node (lf 102815008792731) (lf 69823216672799) (lf 123710025162911) (lf 3162443)) (node (lf 774711505958748292) (lf 47834058006599) (lf 61030211084331) (lf 139269))) (node (node (node (lf 1122437) (lf 98967321215016) (lf 1122437) (lf 1122437)) (lf 1450153) (lf 1728595) (lf 210015244632158)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622839) (lf 15101272277) (lf 3244315)) (node (lf 12684861595) (lf 140200551833775) (lf 12986944728738332016672) (lf 3490139)) (node (lf 127005875298467) (lf 8486466157489704943750) (lf 7315742765) (lf 14630821978))) (node (node (node (lf 237585) (lf 116560312827956) (lf 237585) (lf 237585)) (lf 12550824083) (lf 14430134467) (lf 17249050873)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 11584834533905444192282) (lf 120410617757850) (lf 3211569)) (node (lf 12819095707) (lf 855787295642878112) (lf 15772475619) (lf 3539307)) (node (lf 58827026554915) (lf 1663051) (lf 69826438291535) (lf 12080701492))) (node (node (node (lf 647199) (lf 136351656640566) (lf 647199) (lf 647199)) (lf 9002857884217955877012) (lf 12617996333166656897046) (lf 3326211)) (node (lf 10805764245) (lf 12685107357) (lf 12839366270349736509468) (lf 3440955)) (node (lf 6644129827) (lf 8338874188302428700867) (lf 15503999142) (lf 3506553)) (node (lf 7315267629) (lf 893005) (lf 2007267) (lf 16643981319)))) (node (node (node (node (lf 1204359) (lf 15033171985) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 14966972615) (lf 140754200232120)) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 66524279136297) (lf 66526963769417) (lf 3293455)) (node (lf 120407194820755) (lf 12819325087) (lf 122610245099679) (lf 3227987)) (node (lf 30239724199971) (lf 98531217785703672605851654) (lf 13355938164705535475786) (lf 12080021509))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 3557187619) (lf 5704933395) (lf 17181958366)) (node (node (lf 10182981046450943836164) (lf 139652339056726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12416622761) (lf 136904298930377) (lf 3244321)) (node (lf 1302559) (lf 12819341473) (lf 1013431976446263456) (lf 3408225)) (node (lf 8486322024707295297670) (lf 5436416069) (lf 8389500973) (lf 15436128358))) (node (node (node (lf 9887797121271134814212) (lf 126455917625396) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 29140480991253) (lf 1744981) (lf 2105597)) (node (node (lf 10256632915856606773254) (lf 136355146301546) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 855787295844155546) (lf 8389402715) (lf 3473717)) (node (lf 14966841503) (lf 1153025970560958624) (lf 15772442787) (lf 3359091)) (node (lf 102816082665643) (lf 129206375243971) (lf 17248919729) (lf 13422362631))) (node (node (node (lf 1695889) (lf 116560715481146) (lf 1695889) (lf 1695889)) (lf 34638307680279) (lf 122609976533143) (lf 3482023)) (node (lf 14563942537) (lf 139100906021021) (lf 53332690001999) (lf 3309887)) (node (lf 15235063971) (lf 5167980613) (lf 127008761233574) (lf 3391869)) (node (lf 12684992683) (lf 14027432133) (lf 1859763) (lf 11274616849)))) (node (node (node (node (lf 1597587) (lf 15704342545) (lf 1597587) (lf 1597587)) (lf 855780697969082534) (lf 12396576851988690042896) (lf 141304224719037)) (node (node (lf 5570224147) (lf 123159530176596) (lf 5570224147) (lf 5570224147)) (lf 101717107974313) (lf 14564384981) (lf 3227925)) (node (lf 1286173) (lf 17114325175) (lf 140202699579551) (lf 3424597)) (node (lf 96218610196643) (lf 118211393167559) (lf 129758144512202) (lf 12482723845))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 12282405043) (lf 6107586627) (lf 17114579134)) (node (node (lf 99516339626131) (lf 136354072559706) (lf 99516339626131) (lf 99516339626131)) (lf 2039993) (lf 9150593986187843240136) (lf 3457315)) (node (lf 2080595991) (lf 12819243169) (lf 1153045214162190496) (lf 3375461)) (node (lf 101716168335525) (lf 119311039013063) (lf 139104127639757) (lf 16912449541))) (node (node (node (lf 1679517) (lf 139650057355316) (lf 1679517) (lf 1679517)) (lf 11363464596172608782356) (lf 1098997070630109380) (lf 17249018081)) (node (node (lf 14429642899) (lf 139654620758136) (lf 14429642899) (lf 14429642899)) (lf 33539064504365) (lf 8389353501) (lf 3408183)) (node (lf 1319071) (lf 5570601027) (lf 7315677221) (lf 3506547)) (node (lf 102816082649251) (lf 129207314800843) (lf 15839396016) (lf 14362001415))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 11437260579116744491030) (lf 999917878962077846) (lf 3211529)) (node (lf 972878684649324680) (lf 16980091053) (lf 69825364451415) (lf 3227973)) (node (lf 1351717) (lf 112713432342723) (lf 8121016393) (lf 3506557)) (node (lf 12684992677) (lf 1695823) (lf 16712114389) (lf 12214255633))))) (node (node (node (node (node (lf 286739) (lf 13422960712) (lf 286739) (lf 286739)) (lf 7449485359) (lf 7449731143) (lf 1135043461982617780)) (node (node (lf 270353) (lf 116561655005256) (lf 270353) (lf 270353)) (lf 855785096552530070) (lf 66526426882133) (lf 3260685)) (node (lf 50031738724379) (lf 69823216705583) (lf 123710025195727) (lf 3342663)) (node (lf 3557138469) (lf 954875284410613892) (lf 598057) (lf 3441023))) (node (node (node (lf 172037) (lf 16912621692) (lf 172037) (lf 172037)) (lf 11879686313) (lf 15101206733) (lf 140754468831420)) (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 16711622839) (lf 14564384969) (lf 3277079)) (node (lf 499741) (lf 140200551866551) (lf 9371954918370892693662) (lf 3424599)) (node (lf 127005875314855) (lf 127008023109831) (lf 1941613) (lf 14362001413))) (node (node (node (lf 9740205138888510980100) (lf 100067638165556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282388643) (lf 14295916739) (lf 17249067233)) (node (node (lf 14295670933) (lf 136354475212896) (lf 14295670933) (lf 14295670933)) (lf 11584834534455804051498) (lf 122060489244874) (lf 3162411)) (node (lf 10805829787) (lf 12685025441) (lf 811043) (lf 3391851)) (node (lf 828759099802157192) (lf 972888033719779464) (lf 69826438324327) (lf 11274616839))) (node (node (node (lf 647185) (lf 123157516910646) (lf 647185) (lf 647185)) (lf 9002857885867424759972) (lf 1098997070629994644) (lf 3219847)) (node (lf 118209782145171) (lf 68723570810909) (lf 8389402653) (lf 3277113)) (node (lf 1843361) (lf 15235326147) (lf 7449927751) (lf 3424633)) (node (lf 1053937981860438178) (lf 5167996997) (lf 811059) (lf 15435874311)))) (node (node (node (node (lf 1204357) (lf 14362484822) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 14966989007) (lf 140754200461496)) (node (node (lf 1319057) (lf 126457259802696) (lf 1319057) (lf 1319057)) (lf 1515577) (lf 53332287332425) (lf 3211535)) (node (lf 102814874558611) (lf 11732412989545260630046) (lf 140202833862863) (lf 3342667)) (node (lf 810742502000967812) (lf 56630687899719) (lf 59930565173291) (lf 1187973))) (node (node (node (lf 1220741) (lf 100066832859176) (lf 1220741) (lf 1220741)) (lf 1466419) (lf 5839167571) (lf 210015244632126)) (node (node (lf 1220629) (lf 128657222615126) (lf 1220629) (lf 1220629)) (lf 12416622761) (lf 136903762026697) (lf 3277083)) (node (lf 12684894365) (lf 140200551833759) (lf 123710025179345) (lf 3277149)) (node (lf 127005875364007) (lf 1646665) (lf 68726792478797) (lf 15033171973))) (node (node (node (lf 368657) (lf 117659824472116) (lf 368657) (lf 368657)) (lf 6863008549520194945170) (lf 14430134419) (lf 141304224751841)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 103916399583387) (lf 999919527894007962) (lf 3375413)) (node (lf 14966579355) (lf 1153025970829459632) (lf 15504007363) (lf 3285391)) (node (lf 58827831894059) (lf 12175256455500821782594) (lf 69826438291503) (lf 12214255623))) (node (node (node (lf 9961593105864873607174) (lf 138550679928886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9002857885867424645268) (lf 12617969311018801217558) (lf 3350935)) (node (lf 14563860629) (lf 16980091067) (lf 1826911) (lf 3473723)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 127008761233574) (lf 3187075)) (node (lf 7315234853) (lf 14027432139) (lf 2007251) (lf 16644104312)))) (node (node (node (node (lf 1335431) (lf 15033573472) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 999913480378728646) (lf 2072701)) (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 66524279119913) (lf 123709622509781) (lf 3326223)) (node (lf 120409073901723) (lf 17114325179) (lf 140202699612367) (lf 3277139)) (node (lf 56628540137507) (lf 113812943986883) (lf 13355938164705535475754) (lf 12080685108))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 3557187603) (lf 6107619411) (lf 17181958334)) (node (node (lf 10537312403) (lf 123159932829786) (lf 10537312403) (lf 10537312403)) (lf 16711622837) (lf 15101272265) (lf 3277089)) (node (lf 2214846487) (lf 17248542909) (lf 1153045214564909216) (lf 3440993)) (node (lf 1384489) (lf 5973286981) (lf 16980484331) (lf 15704342533))) (node (node (node (lf 1417361) (lf 128654940913716) (lf 1417361) (lf 1417361)) (lf 33538930286629) (lf 5704933397) (lf 17249050849)) (node (node (lf 10256777031044682629126) (lf 138554169589866) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 846779546229620890) (lf 6510305309) (lf 3506485)) (node (lf 8191210140627843104918) (lf 1153024871049330848) (lf 893027) (lf 3391859)) (node (lf 102815948431523) (lf 129207314784459) (lf 15906513073) (lf 13422878792))) (node (node (node (lf 1302663) (lf 117660227125306) (lf 1302663) (lf 1302663)) (lf 11437260579666835947558) (lf 999917878962176198) (lf 3514795)) (node (lf 828750302433935496) (lf 12685058221) (lf 69825498701911) (lf 3350935)) (node (lf 11476983971) (lf 5704851525) (lf 991335) (lf 3416479)) (node (lf 15906218155) (lf 15906513101) (lf 1728691) (lf 11275477032)))) (node (node (node (node (lf 1597603) (lf 15704662122) (lf 1597603) (lf 1597603)) (lf 1369121227842879504) (lf 114912858317001) (lf 139104664527037)) (node (node (lf 5570256915) (lf 126458065109076) (lf 5570256915) (lf 5570256915)) (lf 12416639157) (lf 123709622509769) (lf 3277077)) (node (lf 1946378261) (lf 17114325167) (lf 9371954918371161194702) (lf 3473749)) (node (lf 100616656707747) (lf 127007486189767) (lf 129758144512170) (lf 13422362629))) (node (node (node (lf 1237127) (lf 128654135607336) (lf 1237127) (lf 1237127)) (lf 12550840499) (lf 6107586579) (lf 17249067261)) (node (node (lf 117108525670547) (lf 138553095848026) (lf 117108525670547) (lf 117108525670547)) (lf 16711622825) (lf 1794139) (lf 3522851)) (node (lf 4228112411) (lf 17248542897) (lf 1859683) (lf 3391845)) (node (lf 6789194545579406164104) (lf 114912455614601) (lf 139104127639725) (lf 16912523388))) (node (node (node (lf 1679533) (lf 102266795671606) (lf 1679533) (lf 1679533)) (lf 11363446580124630417428) (lf 972894631594852500) (lf 2105569)) (node (node (lf 12282224791) (lf 139654889193596) (lf 12282224791) (lf 12282224791)) (lf 33539064504349) (lf 6510256205) (lf 3424567)) (node (lf 15100813471) (lf 6644342851) (lf 892965) (lf 3539315)) (node (lf 129204361715875) (lf 129207314768067) (lf 140753327751344) (lf 14362402902))) (node (node (node (lf 1695903) (lf 128655343566906) (lf 1695903) (lf 1695903)) (lf 101717107859607) (lf 999917328870719638) (lf 3227913)) (node (lf 972878685320429704) (lf 16980091037) (lf 69825364451407) (lf 3342661)) (node (lf 29139809902627) (lf 117111478853827) (lf 8121016361) (lf 3539325)) (node (lf 15906218149) (lf 5436465223) (lf 16712114357) (lf 12215001142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac08d807100c1 0x231a470c02f0146 0x238e45188b10906 0x239624884871155) (w 0x239444c848b1139 0x123444648e391c6 0x125444448e58916 0x182a472c8e51156)) (q (w 0x69c2b848e791c6 0x11ea475c3a111d3 0x6842b848ed81c6 0x23c615480fe91df) (w 0x1a3a479c68f00dd 0x3403786650ee2 0x23de1d0847691eb 0x23a247cc3050c5d))) (q (q (w 0xba416948e98bea 0x16f403048fb847e 0x1e0c36d45bd8b7e 0x19843b786808b7f) (w 0x3236dc00d00aa 0x199c34146618cc2 0x23fe34788fd80aa 0x169410083f300c1)) (q (w 0x93401049018b3e 0x15342fc49038496 0x19c4368825c920b 0x24261c7888c920f) (w 0x1322485c6750e85 0x18fc31a490d8232 0x24461f98620921f 0x82489c5430b35)))) (q (q (q (w 0x16a42ca49158aa2 0x78c2d245958a86 0x1c343b786fa922f 0x19942a2800c8df7) (w 0xb8412d46678cce 0xbec1ab470d8466 0x110c24c847a9233 0x1a443b087049237)) (q (w 0x247632d860e8e0b 0x247e39387690f0d 0x97a48dc3a11235 0x1ba2490c029004e) (w 0x248e16386e98cf6 0x1944492c2a70c1d 0x1d8436149278bf6 0x24a63c187808d87))) (q (q (w 0x1ddc38d492b8ec6 0x1d0c3a9871e925b 0x19dc390492f88b6 0x8f414e82889263) (w 0x24d6495860a9267 0x182a17ec2fd00c1 0x71249bc6710eca 0x24ee15d8939845a)) (q (w 0x183a33cc6790db1 0x24dc36846d98ca2 0xd5a49ec25f126f 0xa6c143493f845a) (w 0x13bc23c4941847a 0x25162df86ce9287 0x11ea4a3c4a50c19 0x126c30649498886))))) (q (q (q (q (w 0x18324a6c5fd1297 0x126c308494f8bfa 0x254e3bb877492a3 0x1d524aac2bb0c1d) (w 0x255e2f586cf0f06 0x116a362c6750d89 0x25660158027085e 0xd524adc245050d)) (q (w 0x1e04318495d845a 0x101c316495f8cf6 0xbbc169496188d6 0x25964af86ce92c7) (w 0x1aaa4b1c24512c5 0x42c34786ab8ee2 0x1024317496780de 0x17ec30644098c62))) (q (q (w 0x257e277895e92d3 0x1d9a354c76f0d51 0xe8423e46738ce6 0x25b615d861292d7) (w 0x1cfa4b7c5c300c1 0x141423c473f8eee 0x1b463bb86d092e3 0x14b4201c4030c59)) (q (w 0x20a4bac4f912e7 0x24a439949778436 0x24ce0d3893292f3 0x18c24bdc3a10ad5) (w 0x69c2b6497d89ee 0x256e188895a92ff 0x1e8a4c0c5a90ac5 0xc744a0495992b2)))) (q (q (q (w 0x25be2e0896e9307 0x18b24c2c4810c19 0xbec31245cd8b9a 0x262608c82d8930f) (w 0x25c24c5c28f0c1d 0x17d42cf49718896 0x263e17082c8931b 0x19be037866f0d2d)) (q (w 0x1a5e157822d0699 0x264611f82e904cd 0x100a49fc2af127d 0x8c449e44018802) (w 0x1bca201c029004e 0x1bc18786930e9e 0x24f63c187228de7 0x247615b85ff1239))) (q (q (w 0x11aa393c7690e4d 0x196c3dc4993923e 0x265e15e8614932b 0x12cc4ac49998952) (w 0x256c3cc49598902 0x97c38682310f3a 0x1ef439086770dae 0x183c30a85fb12b2)) (q (w 0xaf40668029004e 0x24743ca89990f4e 0x1dca33bc7b9132a 0x13843d747219252) (w 0x17ec3d187bd0972 0xa3c30786150bfa 0x19ec391846a8f3b 0x19dc4ca879c92b3)))))) (q (q (q (q (q (w 0x15342b546778f72 0x2656182897c8f3b 0x15d24cdc1ad0511 0x59c07f499d8322) (w 0x26860cf8288933f 0x6244d1c19d0385 0x252624e8948934b 0x14ea4d3c39f0ad5)) (q (w 0xae44cf453b896e 0x26a618e8638933f 0x11fa4d5c40b0bc1 0x20ca4d6c479077a) (w 0x20f24d7c5790af6 0x26be4d7888f0b0e 0x170403082ff0c49 0x1e822e1c6210b86))) (q (q (w 0x161c40349b18b0e 0x26c64d885c31367 0x15aa4dac3a50ad5 0xa8c14249b7874e) (w 0x26ee0d5856c9373 0x71217ec2ff05f9 0x26fe15189bd834e 0x18824e0c6010c49)) (q (w 0x19544e082fd0b82 0x111426449c18c02 0x5c413f826a9387 0xd941f8838684ff) (w 0x271e04f810a938b 0x174434a87310ea1 0xe3c23549c980de 0x198633186609397)))) (q (q (q (w 0x201a331c4c71025 0x208c4e6c583096e 0x27462c18806939f 0x171404980910bb9) (w 0x201a4e9c05900ae 0x275641185830962 0x198e27784f30cc5 0x244047865506a5)) (q (w 0x160c253880693af 0x169c2f149d9901e 0x17824edc0930122 0x277604980910676) (w 0x23c4ee865506ad 0x275e4e989d70122 0x277604980910bc5 0x1322340c68100a9))) (q (q (w 0x187c4ee49df89de 0x18764e989d70c3a 0x24c048863f0bc1 0x274e2bb881a8c3f) (w 0x166c2cb83e9079d 0x165e2e285dc87d3 0x24402c80570c3e 0x23fc03749d78126)) (q (w 0x19963b8866491ff 0x24404682b9038d 0x8bc2f549dd82fa 0x278e11c85ea93c3) (w 0x209c4f2c5a90c35 0xb6c4f1880305e2 0x116c4f080af04da 0x207c2a1861d0902))))) (q (q (q (q (w 0x1294405880f085e 0x1ffc2c38807095e 0x2bc13542a18542 0x150c21789e108b6) (w 0x202c25789b285e3 0x1874240881f05e2 0x203c25289b285e3 0x5f42b082a105e2)) (q (w 0x1fec3ba87570e36 0xa864ee87f7030a 0x1fdc15085851045 0x10e433042a193ba) (w 0x71c147860a85e3 0x24404685850fee 0xbbc401456182fa 0x1876181830506a6))) (q (q (w 0xa8433887650ac1 0x2340e342a18902 0xafc3fb45618122 0xadc3fd4803830a) (w 0xade15088231006 0x15843fb84bb1365 0xa8441182b702fa 0xddc49785628543)) (q (w 0x12ac403880b085e 0x18b215bc481096a 0x71c3fb44ab89ee 0x12d6048808d0b0a) (w 0x203a2b0c3e3099d 0xf1215bc4a1056e 0x15c2250c46b0712 0x138440b4803835a)))) (q (q (q (w 0x205a15bc2b7125f 0x208c27089b3939a 0x12cc4ea42b7856e 0x16a415b880b139b) (w 0x9cc30542b78a86 0x1e043b2846d12fa 0x1c6c33d86710e46 0xf141b7845b0e32)) (q (w 0x13dc05c80210736 0x69c415818f0ffe 0x206c0e289d702e2 0x16142bb84b50fee) (w 0x2343e280570f1e 0x3cc24080930122 0x2734405842f015e 0x208c4e68469097a))) (q (q (w 0x26cc41189d90a52 0x19344ed40f39046 0x1c7c33a87430ac6 0x201c217837708b6) (w 0x3cc25484bb101e 0xadc41389cd1016 0x207c2a18481015e 0xa9c3ff40f38542)) (q (w 0xade4a282788543 0x1d8a338c2db04b5 0xf2c4034675927a 0x1e3c2a789148cf7) (w 0xe1c1e247198f8a 0x1f1402c878f075a 0x1c6e049808d00ea 0x1d5a38fc2bd0c1d))))))) (q (q (q (q (q (q (w 0x3fa391c7250eee 0x1b7a3a1c0e3054a 0x1c1403746df8ed2 0x24432685e08e0b) (w 0x15dc41147818126 0x25161538612922b 0x24c04685830cf5 0x26ce06381008cf7)) (q (w 0x273604980910bc1 0x4024a8c5fd12a1 0x18324eac0c70562 0x274a4ebc5fd0966) (w 0x110c47b49d98742 0x1ce639d873893b7 0x20aa4eec5791035 0x1a44037461f8c3e))) (q (q (w 0x27860d0856c8d23 0x1876048808f0c39 0xc0c30e82a106a9 0x46a150c091011e) (w 0x1be437140ab8156 0x1fec32a89188c3b 0x244047828f0526 0x246606082688dc7)) (q (w 0x276a4f1c0e308f1 0x1da438549db8932 0x279e32d860c8e17 0x18b24f4c6450c71) (w 0x27ae394873b0f12 0x17e23a0c7690e81 0x1da438e49ed848a 0x27be119825a8e3b)))) (q (q (q (w 0x354349874f0d4d 0x243c41546a780de 0xbc019846493e3 0x17ac391846a93e7) (w 0x1a363b7868c8e47 0x23324fac12d0999 0x11fa4fbc5410a86 0x1fbc04149f982a2)) (q (w 0x110c24d846093f7 0x8cc118885e93fb 0x2806254860c93ff 0xcc2314a038bf6) (w 0xca431b4a05805e 0x25de0208976940f 0x10aa3abc7570bd5 0x37c1434a0987ee))) (q (q (w 0xcdc1424a0b8636 0xffc2354a0d868a 0x1772507c4f50a5a 0x200a508c3a9081a) (w 0x140c31848038aa2 0x19d42384a13861a 0x24440304a158c16 0x285e2638201025a)) (q (w 0x286622286251386 0xb2250dc1ad0519 0xa1250ec239060a 0x1dbc3804a1f834e) (w 0x2134174834c8e03 0x2402510c28f0526 0x240616c82d1025a 0x69c511c577113d))))) (q (q (q (q (w 0x28961518245050a 0x1772513c5b90b39 0x1842d38a29884a 0xbb417588a50c36) (w 0xd541a6865505b6 0x1782515c80b0f4a 0x226a516c65f0852 0x197430a4a2f886e)) (q (w 0x289432d88a29463 0x15e425d88869467 0x28944518a330c2a 0x91414281a7113e) (w 0x288c4514a258546 0x28d60f182d09467 0x186a51bc5c70c59 0x15aa3bac7770eea))) (q (q (w 0x28ee4818a398736 0x15aa2ffc5ff1321 0x5dc16849918712 0x12407b4a3d82f2) (w 0x29060b9818e947f 0x4ae051812b0195 0x1852521c38908e1 0xe843ce4a458976)) (q (w 0x1bf63b086fc948f 0x324c6c98d05a1 0x5941a946658cca 0x292e25486149493) (w 0xfde2ed83f70bc1 0x82526c4d51135 0x1cc43444a4f8226 0x293c169468980aa)))) (q (q (q (w 0x972481c0831206 0x13ec3184a4f824a 0x83413b4a51861a 0x139402a4a53841e) (w 0x295630d82e705ca 0x1ba52bc1f703cd 0x180c311468d8d1a 0x16e42dd806094b3)) (q (w 0x2976213853894b7 0x240a3bac7750ec9 0x15ac51e839f0736 0x15dc45149038ada) (w 0x15bc1df81c494bf 0x7122b7c903034a 0x51c0248083034a 0xd342b785f505a6))) (q (q (w 0x7122b7c22d0842 0x16bc02a49038092 0x1dc43418a550b62 0x139c2e4806f0d1e) (w 0xf0e1d083c28b5f 0x28ea341c583110d 0xae41a7468f8bea 0x295615d8a449477)) (q (w 0x28ca3a3c7770e8d 0x296c52b4a618cb6 0x4a40d281a10bba 0xb4c1a689030ade) (w 0x1e9415c868f05a2 0x15be53087db1016 0x182c24083c311c5 0x1de41fc87690ece)))))) (q (q (q (q (q (w 0x197c2128a2b0bba 0x1da436943c39146 0x1841e18a228d1f 0xd141a582eb1442) (w 0x202c3d2856f05da 0x2894431865b1146 0x8b432d88a30d06 0xf0e1168a3b068b)) (q (w 0xbb4030834507ed 0xf0c175880b0f4a 0x160c4514345845a 0x15be02481008787) (w 0x182a369c4bb0c25 0x182a3b3c7790ce6 0x1d4c3a547758eea 0x25e64bc852c8e97))) (q (q (w 0x15d2510c0490791 0x2a451f4a258a9a 0x177452b82d70146 0xc4c18a80830842) (w 0x1a0c1a287db1016 0x15342a8854f0042 0x2a63ed87a50bea 0x2a42b5839f0d05)) (q (w 0xcdc19f83130106 0xcec32d88a30682 0x298440587db062a 0x103c2f040a9868a) (w 0x135444d84c7066f 0x20c30789ab0bde 0x1f6c4058313062a 0xcee1a2822d0152)))) (q (q (q (w 0x297a515c16306ad 0x297a19dc89f0676 0x229417786250bf6 0xcee44f80a90676) (w 0x28ca51dc5b70c45 0x185219dc33b0576 0x295e15d8a338972 0x2a419d889d14be)) (q (w 0xe9c2ba433b913e 0x17b44aa83c294bf 0x108420688870ad6 0x2a419d822d0bc2) (w 0x202c18983150106 0x131a054c3450fb6 0x12407f433b87ba 0xf0e1228a1e868b))) (q (q (w 0x4aa4e2c0331389 0xc40c6412b805e 0x63e018818e831b 0xe1a1c2c0330709) (w 0x1040d940338066 0x6d602081b48367 0x6c2075c03f01d5 0xbc06541b18082)) (q (w 0x32e049842a805f 0xeaa025c03d0095 0x10c1d443878086 0xeae02183ac8753) (w 0x28221d6c5fd13f9 0xacc2ff442b8126 0x17fe0f98a408567 0x11a20ec08b0839))))) (q (q (q (q (w 0xac1bd4025804a 0xdee01d8394808f 0x6620cdc0390335 0xdc06a41998072) (w 0x2d601380b481ab 0x16920adc08702b5 0x22410f43958a9a 0x35e01b80d68113)) (q (w 0x26ea10fc2930805 0xa9450544038aa2 0x27f61238a1a9377 0x9fa504c603130d) (w 0x19542e1427f848e 0x282e0218a108b87 0x26c2473c8e7118d 0x155448b49b18caa))) (q (q (w 0x19a6334800c922f 0x32335c66b0019 0x1a1c02a400d8cda 0x1a1634280548cdb) (w 0x1ba02ac68b00a9 0x1a5403746878d26 0x1a2e35f816e80df 0x5ba349c6bb02dd)) (q (w 0x1c54220416f8d7a 0x1aee38984408d2b 0x17aa220c7170881 0x1d542f546bd8eb6) (w 0x1c4e3ac85ea8d7f 0x17aa38ac75d0bd5 0x1d4c0b745eb8ebe 0x1c5e39d872882df)))) (q (q (q (w 0x1bc2394c73b0e59 0x1be434546f18df2 0x1afe3c186be8d17 0x1d5a375c7770dd5) (w 0x1da434946f98eee 0x1c4e3b487128d27 0x1b1a350c76f0d41 0x1dbc35d46c78ede)) (q (w 0x1a6e3b8869a8d77 0x1a7233fc7610cfd 0x1d84352469d8ec2 0x19a63b086688d4b) (w 0x19b234ac7610d29 0x1d3c343466d8e9e 0x1ae639886b88d0f 0x1ba335c7310cd5))) (q (q (w 0x1bdc006406f8e62 0x15637b8054801b 0x8201fc03f0041 0xf4010407b80f6) (w 0x1060208020807b 0x82021c0430041 0x1e4010407780ee 0x1bde3e2802080f3)) (q (w 0x82396c7e30041 0x1fa401047318f92 0x1d3e3e680208e77 0x823a9c7d70041) (w 0x1f4401047558fde 0x1d663ed80208eaf 0x20a010c7df0041 0x5c0414015802a)))))))) (q (q (q (q (q (q (q (w 0x6600c8082802f 0x9604280350049 0x17fa01ac02d0095 0xb401e404b8062) (w 0x20e3c786f6807b 0x1cb2042c31112c5 0x1e4c39845ff8f5a 0x1cb63da873a8def)) (q (w 0x1d4a398c7970e9d 0x1eec3aa473b8f42 0x1d4e3cd87568e9f 0x823aac7a50eb1) (w 0x153c4da40218f52 0x16740fb85a48eaf 0x9a40fe818c8eb3 0x614386475b84d6))) (q (q (w 0x1d3c0bb82848ebb 0x1042ba475f90da 0x10414547618086 0x167a127c24f007e) (w 0x39c143476983e2 0x5ec1f085a48edf 0x5bc3704771803e 0x1b86046803482df)) (q (w 0x9a413782410319 0x1e0e2a7856a8eef 0x147e291807f0a3d 0x149a291c3050c61) (w 0x46a3c7c07500e2 0x16a446c4797829e 0x16943ac81e48f37 0x1ed604084130f53)))) (q (q (q (w 0x167a3e2ca5b0b39 0x23523e4c1e314b6 0x27dc4c047cd93ca 0x6ac2ba47d191aa) (w 0x1f5e2c288448357 0x1f6e46584d51181 0x1f7e41d84951065 0x9a23f1c5a910d5)) (q (w 0x1fa630280c905f2 0x22b21e0c3c10bb9 0x122c41b47ef8aee 0x182c2c2883b12c7) (w 0x24060f189009303 0x26d620784150791 0x284646384d51179 0x230250dc23904ed))) (q (q (w 0x290646588b509e2 0x298627984f71151 0x298445b84fd1155 0xa4c4174a419482) (w 0xa5c4234a63905a 0x23fa531ca63052a 0x20e2532c97509be 0x20ec533c83509a2)) (q (w 0x16144184a698b0a 0x29b626888bc94d7 0x29a653488a3118e 0x20da537c5851071) (w 0x16144164a718b0a 0x29d62bd88ce94e7 0xb7433084df0d01 0x15142a380b30162))))) (q (q (q (q (w 0x1b4437c825f13de 0x24944324a778466 0x29dc3c2852314f3 0x61440887e10f56) (w 0x17ec4c5842f0bf6 0x22dc41c88bf1152 0x29da53dca411182 0x1f7440687a71316)) (q (w 0x29fe26888aa94fb 0x2a060ad866d0d6d 0x262c4f782db0c49 0x18824c5c5fb0da2) (w 0xdb6488836d07f2 0x93c1b682fd0c49 0x17d42fb82470492 0x219c1b6c2a7050e))) (q (q (w 0x11b42918389019a 0x262c392878508d6 0x23243d888170bf6 0x290453f84d11196) (w 0x232253fc1850862 0x2a0e240848312d2 0x120454189691165 0x134441d496994fe)) (q (w 0x1a9a4b4ca7b12d2 0xdb44314a7b860e 0x11b42918389019a 0x202c392878508d6) (w 0x17ec44d84370f4a 0x189417f85bc86db 0x150c45085bd8c42 0x202c1b686f914ff)))) (q (q (q (w 0x17ec44d84370f4a 0x226445285fb130a 0x8cc5208969114e 0x214c268885086db) (w 0x21e21b6c36d109a 0x25a643d887509a2 0xdb6534863906da 0x232441d81851315)) (q (w 0x232a4c2c78509a2 0x26164c2863109a2 0x26164c284d110a5 0x150c4c5c5bd1175) (w 0x8cc2fd87870e26 0x204c42888bf0c62 0x10bc4c288c10f5a 0x10c453e8784930b))) (q (q (w 0x22ac31885fb030a 0x22cc41b88a9109e 0x213e5208985116a 0x17ec3c38a7f0e25) (w 0x229431884370466 0x1e9444d8899109a 0x2904427880b114e 0x22d62c288c6909f)) (q (w 0x161445e49859076 0x1be253fc83914fb 0x29c44584a838466 0x2a1e2c288a2950b) (w 0x213c5344a89906a 0x12ec306484f92d2 0x20f2534c84b12d3 0x161442c4a8b8b0a)))))) (q (q (q (q (q (w 0x5c2ff4a8d905a 0x17fe4098019002a 0xdb41818635109d 0x213e2fe892486db) (w 0x2a3e04580870a59 0x18b4203870506f5 0x1842382c03b060e 0x2a4e1478a918966)) (q (w 0x1f0441585bd11b1 0x2366492886e8f83 0x25405a4a95860a 0x134c34082dd04c2) (w 0x1a3434f823309ae 0xc1c31684070d0e 0x134e0a18a8f0076 0x188226bc69d0d09))) (q (q (w 0xb743424a978b6e 0x2a6e2de883e9533 0x1d9446285430df1 0x10dc14b89810b7a) (w 0x205c41d88b7118e 0x2a7611986010f62 0x1ce423584d308d9 0x1db43688a9f927a)) (q (w 0xa5c4c087650ec6 0x2a8631888d50f6e 0x11ac54785870e09 0x15042f287250e6a) (w 0x1c1631883090a8a 0x26043b18a9f0ed9 0x18c401187bb052e 0xd4c14b86708047)))) (q (q (q (w 0x16f404780911046 0x2a8438286d10046 0x1794119860108aa 0x18c418181850a86) (w 0x208c2de88d48047 0x8a338c6010f76 0xa5c24589811256 0x18c2011c5430ce2)) (q (w 0x1ce4235846d09a6 0x1db4368893d1252 0x2a6a269c7650ec6 0x180401187f70f26) (w 0x18043e040238a86 0x1eb4409898a8ce3 0x29042a186710046 0x2602011ca9d0c02))) (q (q (w 0x1eec4e04671852e 0x1afc3b186711046 0xa1a382c233086e 0xe24066856b0bea) (w 0x1c8c236883d051e 0x20bc24585771302 0x148c18187051082 0x1c5c35f87630c62)) (q (w 0x10dc37c87850e2a 0x19c442247058466 0x1afc3b1870511ba 0x23fa382c233086e) (w 0x29fa3d6c309060e 0x290454e80230e0a 0x134a011ca85151a 0x10dc2458671030a))))) (q (q (q (q (w 0x1ef4459884311be 0x22fc464885b11b6 0x115452089d70046 0x8e28f82c106da) (w 0x18b21b6c40d0195 0x171c37c84d38f0a 0x1a7435645498a92 0x221a338c10b016a)) (q (w 0x2232382c4830912 0x1c16382889d090a 0x96a3e0c9590ec5 0xa1a409c2dd0306) (w 0x2566152892b81c6 0x2606221849d13c5 0x262e40c87e711fd 0x126450288231381))) (q (q (w 0x161c44984430c02 0x28162c286011296 0x28142c2894d11b5 0x37437b4a058046) (w 0x246c4bd854f0aa2 0x160c2bb8833107a 0x210c300894b1082 0x19a24a5c023140a)) (q (w 0x10d4330443f887e 0x29b44514a058866 0x29b253fca0114db 0x22fa536ca7f0bf6) (w 0x29b653688a509a2 0x204a533c58514cd 0x29fe14b88138466 0x2a1627184df11f9)))) (q (q (q (w 0x252c0118a6714d9 0x299e0c28a769297 0x8a536c6f10f15 0x22d44a588c91406) (w 0x2592011c94b1076 0xa3c030825d0542 0x1844057813107f2 0x27cc24d83ad08ba)) (q (w 0x252e10082db0bf6 0xe14030836513e9 0x118423284af07f2 0x80422285fb13e6) (w 0x1334051879692cb 0x259409880611222 0x80422289f31432 0x28e2fd86250c42))) (q (q (w 0x40c4be8a6d0591 0x203c3c789c30542 0xa862fd862505b6 0xeb44a588e113bd) (w 0x80405180590542 0xb0422286250c42 0x170a150c5fb0466 0x13223c7c7a51016)) (q (w 0x18963128621142e 0x259a3c7c5fb0f1d 0xa843c747978416 0x20ac05188a68543) (w 0x2292051c2c10542 0x28e01180a313ae 0x27cc150c7f70b85 0x170a3c7c601088a))))))) (q (q (q (q (q (q (w 0x111430089f31046 0x20d23c7c78f0b0a 0x1e3c54447a58b0a 0x210c2c288da8f1f) (w 0x6400a804091c3 0x28c3c788e09223 0x2cc12e40a38046 0x170a3c7c23305be)) (q (w 0x1e4c3fb894b8bf6 0x270e217846c92cb 0x1c4a150c7930541 0x26c24efc4330a96) (w 0x9e24b4c5fb12d2 0x25a44b249b1827a 0x27ce2fd860e92cb 0x1aca4fac4910c15))) (q (q (w 0x280e532815b150a 0xc1c50bca8511e5 0x18b431784fb09f2 0x124430587631252) (w 0xc241838a029433 0x1ce43b189290c62 0x61c368878f0eda 0x1f1c248860b0eca)) (q (w 0xb32532c7f50f22 0x132447981030416 0x13ec27c862b150a 0xa842f78a6509de) (w 0x1fd411981871432 0x1d9437587c70f22 0x15aa315c4910c16 0x18841d08a198bda)))) (q (q (q (w 0x169c41e883314cb 0x20dc2b185770b06 0x29dc2f2842f08b2 0x1cfc368862b04be) (w 0x2104248860b0eca 0x8cc3fa87910f8e 0xd7e1af86f88c57 0x169c4498a65119d)) (q (w 0x22c42b185870af6 0x97c2f2842f08b2 0x1e143a0868f14ce 0x1fb43dc82330f0e) (w 0x16dc46a44599042 0xb6c47986270b96 0x1ee440989ef150a 0x23fa532c8210fda))) (q (q (w 0x161c4494a6d8416 0x38c23c84a714ef 0x2a6e25384769513 0x112c2bd88cf0742) (w 0x13bc2c388931162 0x61422c863112fa 0x22c42258a88953b 0x21b4544c4ef09ee)) (q (w 0x2a862a188d4953f 0x115c2f886bf0b7a 0x1eec15280e3050e 0x156435f4aa39046) (w 0x72c165455988b6 0x10cc21a810b0cd2 0x285c02982dd0ab2 0x1ee411988b11546))))) (q (q (q (q (w 0x23cc355869110da 0x72e37488210fda 0x151433480b10ab1 0x72c21786bf0a8e) (w 0x299436786d71262 0x1ee411984bf0d22 0x2a7c31688210fda 0x189a0e5c18508b2)) (q (w 0x15342ce83d705fa 0x172446788d50b6e 0x2a7c31681cb0b9a 0x208c3dd818508b2) (w 0x9241cc824e8397 0xa1c23d824f848e 0x224c15280e308b3 0x1204471848f0896))) (q (q (w 0xc14183886d0396 0x1eec54e83030612 0x920e5c4550582 0x42c2c486ad0cfe) (w 0x82c10681b9059a 0x13ec27c8a17040e 0x1b14375862f0c62 0x24843b189290ed6)) (q (w 0x97c05888130f1e 0x124430587650da2 0x124450142078466 0x18ac2c281ca841b) (w 0x17c431241cb92ca 0x22c422580e3050e 0x208c3dd84ef09ee 0xa1c2f885c28ab3)))) (q (q (q (w 0x189641187bb01c6 0x2c41bd837708b5 0x1a4438386a501aa 0x17c42de462b8cde) (w 0x3342a188d5050e 0x22c4217846d0df2 0x156441187bb0c4a 0x1e1c393878510da)) (q (w 0x38c22c88928c4b 0x1204471848f0896 0x170a22cc7bb08aa 0x131a352c8230f76) (w 0xfc48883df0f6a 0x235446781ad035e 0x1c9437c85430a82 0x36c458842f08da))) (q (q (w 0xa1c14280cd01c6 0x17b42f785f11376 0xc0c2ac84590d4a 0x1eec43682330582) (w 0xe9c48845599046 0xf742d246a5835a 0x129c1d0847a8d57 0x38c53b8a750daf)) (q (w 0x543a7476b8896 0xc6c1fe89fa9263 0x21b4312862b0632 0x1c7441087ed1046) (w 0x1e1c38985450a82 0x24443da833a8c4b 0x17c44dd8289035a 0x14fc10285bd0bde)))))) (q (q (q (q (q (w 0x138c26f8a988677 0x4f406782c90cd2 0x2354467833b0c4a 0x150c2a385410a8a) (w 0x11b4389846b019a 0x21b411982c1085e 0x1fb441187bb0f72 0x1bac3c387271042)) (q (w 0x22c2067c6310f0a 0x21b454480cf0ed6 0xe6400b8930819f 0xc6c23c847b0a26) (w 0x112c07188930632 0x1204471848f08b2 0x21b44118559019e 0x11541608291052e))) (q (q (w 0x33e0e5828f12ca 0x15ac419839b0ded 0x150441e8583035a 0x10bc23687250df2) (w 0x38c06d883709ee 0x17c41438285019a 0x8cc18182a10bda 0x20ca150c491051e)) (q (w 0x11e4253833b8b06 0x13dc41b844b01c6 0x38c36b445989de 0x10bc4c8846a89bf) (w 0x17bc26f88370ab3 0x20f441985c30bda 0x1e1c39385770b06 0x298c15084590c62)))) (q (q (q (w 0x1fdc3c988410922 0x33e4b281cb019e 0x161446e89691089 0x28c01180cf108a) (w 0x1ce43c7820c819f 0xc243b189290eda 0x1fc40c28207060e 0x182c3b286d11026)) (q (w 0x72e3de88250922 0x18c4103ca670f09 0x22cc27b842f152a 0x1ef441287f11402) (w 0xc14495886e841b 0x22ca150c5f10606 0xaf421784599496 0x12fc42181cb11b6))) (q (q (w 0x299c392846c8b7b 0xa1c27b8483019a 0xc14150886f1166 0x1ef441287f10606) (w 0x81c4be42a18be2 0x18c40668942840f 0x189636e878504f2 0x16f4150820708b1)) (q (w 0x1ef441287f1041a 0x210c0e588db057a 0x25cc50b41cb897e 0x1c5c49e87890e66) (w 0xa1c0ac80cd08da 0xc0c184830706a2 0x81e217848309ee 0x6bc0d683fd1221))))) (q (q (q (q (w 0x1c0c1bd8289041b 0x2a141bb80cd11a2 0x11ac23685410a8a 0x1c74393871308b6) (w 0x10bc103897d0f0e 0x26ec45984f70906 0x96449285f11332 0x1fc411982db05ba)) (q (w 0x209c3de87bf104a 0x236c148886f051e 0x81e42181cb052e 0x23ca12cc30914f5) (w 0x2c433288d1041a 0x9842a385410a8a 0x11b439286d10df2 0xc1c1428287019a))) (q (q (w 0x1fc411983030612 0x209c3de87bf104a 0x1ab4085420d885e 0x2cc0588669027a) (w 0x11b42a385450592 0x1c9c38986eb04c2 0x25f43c387850d1e 0x13dc241842f041a)) (q (w 0x26644dd88b3030a 0x236c10388d90be2 0xa3c148829710de 0x1fc411984bf0396) (w 0x7920e5c8430f7a 0x10d4332420782ee 0x72c46f420d8866 0x8e01180a3019e)))) (q (q (q (w 0x205c3d8894b1169 0x8e01188c91076 0x199a051c4f71385 0x161c53440cf8a8e) (w 0x20b453988590bf6 0xb2a011c02310b6 0x152c08581cb83a6 0x19a435f86a90d8e)) (q (w 0x2c422b86810d0a 0x1e3c12e83ed02fe 0x1bac30d8a7f13de 0x1d943b189530da2) (w 0xa8614b823305c2 0x112c44684df1185 0x182c47384930afe 0x219c46382970542))) (q (q (w 0x13843f287af102a 0xc141848455097e 0x138441d42a1860e 0x1d72150c2a105bb) (w 0x152e3bc84598d1e 0x25822bfc4810c29 0x291444645018a02 0x20ec43382a70b0e)) (q (w 0x8c18282a109c2 0x974058810a8543 0x9822dec2330f1e 0x248c367462b8166) (w 0x1c0e40981eb0ccf 0x13a42de86a90d01 0x1bac3c788130592 0x16f63c387850d1e))))))))) (q (q (q (q (q (q (q (q (w 0x60c08580b104c1 0x5b42c981d300a6 0x1c4c37482c9058e 0x8cc3bc87730d1e) (w 0x13ac2da868080a7 0x1b2c029861b09d2 0x1a1c037868d0d5e 0x2054170862f0812)) (q (w 0x74a029c7e50f5e 0x5b40f586890d96 0xb1c27484eb0b1e 0x1c4c4a986eb0c36) (w 0x14c037c7870f0a 0xb844cc88ab085e 0x20543d784bf0466 0x1bb2029c9851076))) (q (q (w 0xb8410582c708b2 0x16f431745938466 0x1ebc11982e10b26 0x10342ec45bd902a) (w 0x186c4dd85a71222 0x183c0d6877f0be2 0x15342b5856d0de2 0x82c46288c3058e)) (q (w 0x8cc17085cb0b9e 0x82e10288170f62 0x163c0e4859f1189 0x14fc30d82c70b4e) (w 0x1e1438989530dd6 0x10bc105862f0f0e 0xa4443389991156 0xb8402985bd051e)))) (q (q (q (w 0x261441d84bf0466 0x82e22c878680a7 0x1bc31845bd8c62 0x2664455842f0a06) (w 0x20544c2805300d6 0xb8415084e10f5e 0x232a029c2330046 0x14e011805309c2)) (q (w 0x1be200815b0a59 0x1a1c35882a189f2 0x1e1c39b86af0d52 0x23f449b8a7e8b9f) (w 0x13e44c088f31146 0x1c76183830909de 0x1cdc359806f11e5 0x271c165406f8f0e))) (q (q (w 0x1c7403788fd03d6 0xc1c18482330b9e 0xee4012476b8dda 0x66c36a86c50372) (w 0x17340c1881303da 0x1a54343866d0016 0x1ab4357867f0d86 0xc14184809f0216)) (q (w 0x2c220419b860e 0x19b436581d3000e 0x66c16581eb0d12 0x8cc295862d0b5e) (w 0x186c27383070612 0x1e1c37684e505c2 0x66e2c2886c8017 0x139c182800b0ed6))))) (q (q (q (q (w 0x2e27282e10c36 0x1bc0f6c5b511f9 0xb8430d84e50e3a 0x66c184830709ce) (w 0x1abc085419b860a 0x204c12e866d012e 0x155c35f43b98466 0x8cc17083b90d9e)) (q (w 0x255c3ae44418612 0x1a2436581d302da 0x16bc22082cb03d6 0x2c0cd852b0c5a) (w 0xc1c18484bf0466 0x1394170861b09ce 0x1ee2005c7870dda 0x16143f6419b8b0a))) (q (q (w 0x2e0cd800b0883 0x2e00585851161 0x26e21d809b08d9 0x1b3c165893d0216) (w 0x1bc47e881303d6 0xc1c18482330b9e 0x15b20cdc4f70dda 0x233c0c885578a9a)) (q (w 0x9404485cd0372 0x1b1433e86cd11e6 0x1d742da86d511fa 0x122c24488d5030a) (w 0xc2425f85af0336 0xb8430d84e7060e 0x1e1c25584f709ca 0x1fb42458a14804b)))) (q (q (q (w 0x24da044c03b006e 0x943dc89210916 0x2c11984f70112 0x962c288208017) (w 0x25424e846d1161 0x22645180b50132 0x152c01284590015 0x6e64cc88988017)) (q (w 0x66e25f87a30336 0xb8430d84e703d9 0x275c0cd45cf89ca 0x1394170861b09ce) (w 0x275c3ec419b8ef2 0x32a0cdc19b0cfb 0x167430a83ef077a 0x227c2a6856b0bb2))) (q (q (w 0x23ca33fc3fd0b9a 0x173e18383090b9e 0x218c45082a70cfd 0x163e2c781d28cff) (w 0x10042728a810a59 0x11640cd440189f2 0x202442787fc8337 0x19fa0cdc3050336)) (q (w 0xc242e785af129e 0xb8430d85a7060e 0x173e182867d0c5a 0x14ac2e789d70f45) (w 0x116424087790f0e 0x184222cc00b0336 0x20243fe82a70bfa 0x2c0cd848108b2)))))) (q (q (q (q (q (w 0x2604458419b860a 0x7b222cc4ef09ee 0x139c037861b09ca 0xc1c18482e10ef2) (w 0x116441087ed0f72 0x24422e7c30510da 0x17d4123859f042e 0x145428982870516)) (q (w 0x11c2308c98101c6 0x1a7c20380b5012a 0x98447e866d11e6 0x184445881850b6a) (w 0xc0c11985af11aa 0x1eec3dc83070612 0x116441087ed1046 0x1c9c347830510da))) (q (q (w 0x139427388a30b9e 0x1a56170861b0b4e 0x92422e83630081 0x252414585f1048e) (w 0x283a362c0e3050e 0x1a7c0ad80b50876 0x23f433686b311e6 0x22c40c285b504c2)) (q (w 0x1eec3dc828f0d8a 0x228c22288210fda 0x106c29646cd852e 0x1acc479815b0dab) (w 0x2240c182608e3b 0x224c38e869b11fa 0x228c366871d8962 0xa5c41087ed0f72)))) (q (q (q (w 0x24a434a862c8d9b 0x186c27286cd0e66 0xc0c11982e109ce 0x21b422c83070612) (w 0x173c393868f060a 0x1a5614782971146 0x158c06685e508d9 0x117c2f8836f050e)) (q (w 0x61413080af08c2 0x1eec14786c51162 0x1dae14b88a3088a 0x139427386cd0e3a) (w 0x1c9c34a877d0e72 0xb842e787410d1e 0xc1c18483030466 0x116441087ed0f72))) (q (q (w 0xa5c451830510da 0x1c7601180530336 0x84c11581ad03c9 0x15342ed856d0b3e) (w 0x72a0f2c5cd119e 0x98405a8007012e 0x1e1c3c2868f0dd6 0x23cc34f86c703ca)) (q (w 0x16d447e866d0d02 0x169c3e6818513ca 0xb04273861b09ca 0xc1c184823305c2) (w 0x116441087ed0f72 0x72e451830510da 0x5a0f2c5c7119d 0x6b40d487d10d56))))) (q (q (q (q (w 0xa1406d875f0e9e 0xdbc1bf89bb050e 0x118422f85ed0be2 0x224c0c28261015e) (w 0x1eec36288b10912 0x1204222886d1046 0x1de43a0868f0353 0x228c38e81cb0d57)) (q (w 0xc14181823305c2 0x14c0cd8297051e 0x16bc33f41cb8046 0x19fe40487a30c5a) (w 0xffc21d80d508e1 0x1ce41ffc52d141e 0x56c393867f0f12 0x1a8c359806f11e6))) (q (q (w 0x13942d385b511fa 0xc2417084e70c36 0x20243d1867d060e 0x23ca33fc4f7060a) (w 0x11b2200c8fd0802 0x11c204ac0950876 0x1a8434680d5080e 0x98404a80b50d32)) (q (w 0x139427384010306 0x1c9c49487390c5a 0x1de43b9877d0d1e 0xc2411982e10cfe) (w 0x1e8c182867d060e 0x22642bf84f71012 0x19f60cd828f1332 0x19fe13080950169)))) (q (q (q (w 0x72c33e85fd1525 0x66e02980230336 0x27bc27281ef0801 0x24a439c84e70c36) (w 0x1d8c3b689530da2 0x72e170860b0eca 0x38c4a4824f050d 0x93e3ef848b106e)) (q (w 0x1fd416082a50396 0xc0c3e387930f22 0xc1441783070612 0x13dc4c088368397) (w 0x27406a467d89de 0x1c9c203847108d6 0x1be351806f11e6 0x20fc308883703da))) (q (q (w 0x1e443fb87f50b5e 0x20bc33e87c70f26 0x1b120f6c5a709ce 0x56c1ff4611893a) (w 0xffe35186b311e6 0x1a6c47e81ef0cfd 0x1ce4308883707fe 0x1e1c3c4868f0e4e)) (q (w 0x186c27281ed0c5a 0x1fd411982e109ce 0x11143e387930f22 0x7b641a882f0cfa) (w 0x11c4235809d04b1 0x56c296841d0766 0x1a1c33786b70e22 0x27618383050612))))))) (q (q (q (q (q (q (w 0x1ac421d86a101a9 0x101c0ad847108d6 0x20dc04ec09d12ea 0x18b427284e70c22) (w 0x1df439389290e72 0xc0c0f687790ee6 0x1e4c3fa83070612 0x20bc33e84450f8e)) (q (w 0xa3c1278835060a 0x20d418182c10396 0x356182882f0f26 0x20bc06a884f1081) (w 0x8c182819b106a 0x13ec1dc40d580a6 0x139c164863109ca 0x1d8c36886eb1252))) (q (q (w 0x66e11982e10eca 0x1c0a127c4d70169 0xee416442598466 0x1e1c3c2868f0dd6) (w 0x23f447985930c5e 0xb8430d84e504b2 0xece27c84fb0466 0x6e6105897d0371)) (q (w 0x11c423683610cd1 0x42c130813d02fe 0x1a7c2bf809b016a 0x1a0433686850d52) (w 0x186c16484e50b6a 0x1c9c4a986eb09ce 0x25f43c387850d1e 0xa3c4cc889909ee)))) (q (q (q (w 0x20243ec8a870372 0x12fc11982e10f46 0xecc30587ec8137 0x1e9a0bfc52b0336) (w 0x13dc0bf819b9302 0x12fc01285bd09de 0x82e34e80b48373 0x18c404b84fb0ce1)) (q (w 0x1ba4494825d0592 0xd863bc87730d1e 0x12fc11982e10372 0xee610f87988373) (w 0x5fe0bf852b0f72 0xb2434280970415 0x1a3c375892104ba 0x5fc31887870f0a))) (q (q (w 0x186c2728259004a 0xd8425f823305c2 0x12fc11982e10372 0xecc4c087dc82ff) (w 0x6e627b84ef09ce 0x66c0dc89811019 0xb220cdc4f709de 0x9e408586dd0dd6)) (q (w 0xc01b87cf0d5e 0x139c11983b30cda 0xb8430d825909ca 0xadc3cc41b989f6) (w 0x241a105c6771242 0x126c1d68625015e 0x82c0dc87fd101a 0x8cc17084f70336))))) (q (q (q (q (w 0x2a3c127419b8c12 0x2bc04b84610902 0x1ce4490825d0592 0x1e143c4868f0dd6) (w 0x9640cd86310f0e 0x8cc170861b09ca 0x5fc2a585fd09ce 0x26c22284bf09ce)) (q (w 0x6e622c886c8337 0x6e4105c5fd1521 0xd8600b874e856f 0x1454289831913f5) (w 0x1eec22289810c22 0x25c05a43ad9046 0x1a1434e818504c2 0x82c1ffc7b91042))) (q (q (w 0x139c30d84e503d6 0xb1c4a9823305c2 0x1e1434786eb0592 0xa5c15b86310f0e) (w 0x26c0cd828f0522 0x29b204dc23305c2 0x27bc163862f03de 0x1d8c36886eb1252)) (q (w 0x21020cdc2330eca 0x14ac0cd860b129a 0x1fd4170861b09ca 0x13ec27387c70f22) (w 0x82e27b883709f2 0xb1c31780970f2d 0x1ba4494825d0592 0x82c3bc87730d1e)))) (q (q (q (w 0x8cc17084fb09f2 0x82e27387c70fea 0x42c4f2806b03a5 0x1a2433686cb0d5e) (w 0x7a40b5809709ca 0x27bc12e82c9058e 0x1e1434789530dd6 0x139c10586310f0e)) (q (w 0x1e443fa823305c2 0xade33e8a628417 0x20dc15b89511081 0x98220ec28f09ee) (w 0x126e04b84598abe 0x116624d80b508b1 0x116224dc0170ded 0x7ac22cc6850d3a))) (q (q (w 0x186c16482c709ca 0x1a3c4a986eb09ce 0x107431887870f0a 0x20d43fa87910416) (w 0x8c17080d50136 0x26e02984bf0466 0x356276866d0e5d 0x22742c2884f118d)) (q (w 0x1bb2105c30510ce 0x494164825d0d1e 0xfb412c80d50242 0x96611982e10c36) (w 0x25c2c9814112cd 0x18bc3188409023e 0x1ba4494825d0592 0x9643bc87730d1e)))))) (q (q (q (q (q (w 0x1ebc3f2823305c2 0x275c463411f902a 0x2274105811f052e 0x12fc011809b1076) (w 0xe341dd409b80a6 0x275c453411f8836 0x26c422858511ba 0x1384526405380a6)) (q (w 0x50626a8a7c8137 0x82e2fe84d514f1 0x50604d83050282 0x24a43bf83b30c61) (w 0x20443ae86cf0cf2 0x139c26a87ab0fc2 0x50602980230282 0x96626c884f1139))) (q (q (w 0x22dc1828867116a 0xb2426086308767 0x1d7436786e91252 0xb840a088b70766) (w 0x50602982330046 0x20ec1d9c4d51071 0x14c01181410837 0x8c0298a108283)) (q (w 0x26c1058141052e 0x50414880530046 0x107626c889c8417 0x22dc4338259118d) (w 0xa4402980230416 0x8c20d8141052e 0x8c02987db00a6 0x6400b873080a7)))) (q (q (q (w 0x32a0a0c7fb002a 0x1384429420b87de 0x106e2da861a84b3 0x23ca260c0531519) (w 0xb1a26bc309060e 0xb8e171861b03d6 0x96442689d70981 0x236a011c0530046)) (q (w 0xb7c52740538caa 0x1db439c8a8e8983 0x152e2c2883a89db 0x182a260c2330981) (w 0x6bc2b644ed89da 0x164e0a784cc8aff 0x210a2dec6550045 0x16f62de86718b0a))) (q (q (w 0x924123837f0e9d 0x14a33bc5f908ba 0x17e2029c0230b7a 0x17e22dec2470aaa) (w 0x5fa33ec4530492 0x2e27384550016 0x254c30d84e50335 0x5fe27382e10eca)) (q (w 0x13ec0bf852b0c15 0x1fd40e586310812 0x138441a87c70f22 0x186a0bfc0530b0a) (w 0x1a3c4a9870d0abe 0xb840bf87870f0a 0x1ce404e417f80a6 0x7b43bc877d0e4e))))) (q (q (q (q (w 0x139c30888370916 0x1f1c3c987f509ca 0xc0c316844508aa 0xa3c31883070612) (w 0xa5c15b829314c6 0x18444b181ec813b 0x1e4c1818309060e 0xb220cdc44508aa)) (q (w 0x13940cd82e308b2 0x254c37584e70c36 0x2743c387850d1e 0x298c14782e10466) (w 0xa5c3c887f50526 0xa5c02983b308aa 0x138441a409d82fe 0x5fc14b809d0337))) (q (q (w 0x284204ec54b00a6 0x2e46388410016 0x231c00584e11145 0x984044876a8017) (w 0x23f439c81830d9a 0x1d0434787270d36 0x1a542e7806f0efa 0x1fb43dc82e10466)) (q (w 0xc0c31684551042 0x6e431883070612 0x22c446384e709ca 0xa44436828f075a) (w 0x27402988410016 0x17c44dd891080df 0x19dc2cf8177035e 0x1734467854d0ada)))) (q (q (q (w 0x16d447e84d707fa 0x1ee430d87cd0b4e 0x20843f688230f76 0x122444986ab088a) (w 0xeb4458806f0902 0xb8411984e509ce 0x18c4181886d051e 0x2c14888c70372)) (q (w 0x1be04e884100a6 0x8cc18181a90d29 0x1e1c347874108aa 0x1e144a988c705c2) (w 0x2c148828f00de 0x2e04e80531082 0x2c17183ff0591 0x254c37584e709ca))) (q (q (w 0x1bc3c387850d1e 0x231c22a82e10466 0x284404e884100a6 0x231a005c09d00a6) (w 0x2c451806f89c2 0x131a005c053013a 0x196c00540538b26 0x17f44a2400b8046)) (q (w 0xab436940898966 0x5fe217846a813b 0x60e2fe84b30c25 0x10e423541a9857a) (w 0x110c2228a408397 0x5b60b6858e83db 0x237215bc38b0395 0x2c42285850cb6)))))))) (q (q (q (q (q (q (q (w 0xe12171ca8d0046 0xb8a183c36507e2 0x23da011c0230cb6 0xb7c31542e3893e) (w 0x110c23043658466 0x23c049853c8717 0x59c1528350875b 0xfc62a187128767)) (q (w 0xffe1b484110751 0x33e47980cf0d7d 0x20d222cc65d132d 0x193c30644d7885e) (w 0x14da2c7c4b90bf6 0x1bc43bf459382ce 0x173e1538a308b9b 0x18ae23686750c15))) (q (q (w 0x7a40e9464f885e 0x121c4e141e982d6 0x19d6213853c8cbb 0x14f408084290069) (w 0xd540fd83010262 0x21b201ac167054a 0x19de32983b38766 0x19fe21381670a79)) (q (w 0x236c329867705fa 0x8c2c287bb1046 0x29da33bc3050606 0x19dc343c585096e) (w 0x12e42e746778046 0x8c33b858f10de 0x16141d9458f860a 0x8c32f83050606)))) (q (q (q (w 0x161401a886c8767 0x197c1828303075a 0xb042c786170766 0x6401f40358046) (w 0x1a1c01a43b3802e 0x17d43d440358046 0x19de02483c68b1f 0x1a1e2a382350df1)) (q (w 0x132220dc2e50835 0xf9c02346958bde 0xb4c0fa82d88d37 0x1a861b183aa83eb) (w 0x1712354c61d0bd5 0xe2a355c05d00b6 0xdcc36d438b892e 0xc5c4f4437386f2))) (q (q (w 0xa06140857486f3 0x71a358c5b70b39 0x143c48746b3845a 0xb401886b28d8b) (w 0xc618e8636805b 0x167a359c5850ded 0x294c31746c783c2 0x61c12d46cd8616)) (q (w 0x68c18c828a830f 0x694110821c8d9f 0x1b4e35f8762843b 0x11621e7c35b079d) (w 0x121c30544598972 0x1ba615c802c8db7 0x18c2381c55b04bd 0x5161868279028a))))) (q (q (q (q (w 0x1aca388c5c90d19 0x4c008800f0dd2 0x460d8856c801f 0x1852009c2170ad9) (w 0xaf425d86b38cb6 0x161c01687928dd3 0x1eec15e86e90f42 0xaf44f9400f801e)) (q (w 0x18fc31c402d8ca2 0x1cbe0f082d88e3b 0x1be2398c1a50ae5 0xc211dc23b086a) (w 0x128c4b8474f8c92 0x4ec318475f81c6 0x10bc23741398272 0x11be1ee859c8277))) (q (q (w 0x11b236cc5fb0db1 0x18c23b5c43709e2 0x108c2ec477f89fa 0x10dc27e846c8f27) (w 0x1e6631f86368f2f 0xa2a363c54d0d8d 0x8d412f47a18546 0xc441e147a38302)) (q (w 0x8fc19847a78546 0x1ebe32986208f53 0x1ec600780831381 0x1823dac3f90709) (w 0x3c2e14061801e 0xbf600782fc8b87 0x25ba3ddc00f1381 0x3c52d47bd801e)))) (q (q (q (w 0x1d8600787608f7f 0x102021c00f0085 0x3c03d4041801e 0xfe007803e80f7) (w 0x1f1203bc00f00ed 0x3c03c47c5801e 0x1f36007890080f3 0x24423e4c00f0f91)) (q (w 0x3c35247d1801e 0x184600786108d4b 0x72a007c00f0765 0x267413b41cb86b2) (w 0x197c29e4359860a 0x181413443b38852 0x17c413247db818e 0xda42b5426584de))) (q (q (w 0x1d8411f858f04df 0x163e121854d0482 0x1f7e32a822d0bc5 0x18da3fdc64512a9) (w 0x213e3208813863e 0x15b245ac3210c71 0x154402048d9834a 0x25ec2b9878301ba)) (q (w 0x10fa473c3a11236 0x157437c443d887a 0x11ac203837a887f 0x168a203c4f70c5a) (w 0x8b42ed45a383c6 0xf2435083ca91ef 0x181406384608d43 0x71414b87f69203)))))) (q (q (q (q (q (w 0x31c04181ad0282 0x3fc08080a101d6 0x1cc0388075051e 0x241e048808f011a) (w 0x13bc27b8535102d 0x1fda488c093011e 0x50412f81850572 0x3e407f80af018e)) (q (w 0x234039807100ea 0x11c42f480cd011e 0x1d8c368893d08d6 0xcc483860b0eca) (w 0xf241e5838906c6 0x11a4049808d00b2 0x27442bb89111036 0x205c1d9880681f3))) (q (q (w 0x23c07c848b091a 0x241e1c4879c81f3 0x1ed2488ca3d0361 0xd9c1c247b586ce) (w 0x18362f6860c870b 0xca331c5f30cc5 0x15342cb492386ce 0x244498c05700b2)) (q (w 0xf2c40389dd0126 0x16422a89230c9a 0x24de3068093011a 0x2ec04185550b2d) (w 0x1184049809100ae 0x11741b3860d0c9a 0x1642f989371016 0xdac1e240838bda)))) (q (q (q (w 0x1e042cb436b8e36 0x24c048805700b2 0x12941b545978a9a 0x165c40d8579100e) (w 0x24c04680591246 0x165c40d436b8106 0xdac25788070af2 0x15344e940838106)) (q (w 0xa1a1b5c0831046 0x24c440d44a58546 0x208c04980910aee 0x2452257c6170106) (w 0xdac07945978106 0x17b42f9846508ba 0xdac258838486d7 0x3e430f445d80b2))) (q (q (w 0x20c41184af104e 0x27641e440f988ba 0x24c04680f9101e 0xdac1c280831046) (w 0x282207cc45d00b2 0x36c3ff436b8caa 0x23414786e301ee 0x209c0418823011e)) (q (w 0x165c40d8719095e 0x374327880e870b 0x202c0418823019a 0x165c40d871901f2) (w 0x12f421784a088bb 0x202c049808d101e 0x24f402c80f91246 0xe14240860b0ec6))))) (q (q (q (q (w 0x165c40d854d01e6 0x2742250c0831046 0x208c2f984a10dae 0x3cc1c2845d0106) (w 0x12042cb881b0a9a 0x24432985e081e7 0xe1625788270126 0x3cc277866313e1)) (q (w 0x12bc4138385102e 0x206c2a6854f07c6 0x19ec02c80750b2e 0x20c41180591246) (w 0x114c486405981f2 0x24f449485008107 0x3e61518a1e81e7 0x273a1c2c65f0759))) (q (q (w 0x11b21c2c3850972 0xe1a0a1c6310286 0x5c40c743ad86d2 0x7121f1c1c7038a) (w 0x24404681c702e2 0x12860b8818c88bb 0x63a051c4830145 0x13e436a445d88ba)) (q (w 0x24432d85e0895f 0x17f44f340918126 0x1c411e87a88127 0xe1449744bd80e6) (w 0x2752280c36b104e 0x165e047808d0902 0x15dc40d858f0bf1 0x1814048882300b2)))) (q (q (q (w 0x205c26a85ff088a 0x1d41b58827070a 0x1404405807100e6 0x1a5c25e85f88c1b) (w 0x279416d85850fee 0x164047860d103e 0x181404888230c52 0x13542ff844512a6)) (q (w 0xdac4138385102e 0x202c038807300ea 0x12c408040598a02 0x182c403828f018e) (w 0x165c02c87650b06 0x23c04685011016 0x12d202cc0911046 0x16143fb82b908ba))) (q (q (w 0x164048882300ae 0x166118827a80af 0x1c632483170c6d 0xad425880c70add) (w 0x15c324882a80e7 0x78c2cf4057939a 0x2360b9818c80eb 0x6c2047c64513ad)) (q (w 0xb8430d409182f2 0x5ce15a826a8203 0xa7c144427b818e 0x25f21c2c23d01c6) (w 0xa1222ec471123e 0x286a193c245064e 0xc7414244b5860a 0x5c3e844bd8536))))))) (q (q (q (q (q (q (w 0x165e02b89768a03 0x5400c80170ec1 0x15aa306c9a700ae 0x64396461f882a) (w 0x193602b8017002a 0x193e1e3840d0795 0x81a1d6c4110759 0x7ac0b64207842e)) (q (w 0x7ae1ad869a82db 0x168a1adc2a30d9d 0x15440d545a38aaa 0x47e244811e8357) (w 0x262a308c4430c21 0x17d43b846638f66 0x2e314800a8cf7 0x1dba01ac1b70069))) (q (q (w 0x94400541b78492 0xd612880348017 0x14021acc23906b1 0x1240e3450180ae) (w 0xf241fa80328d37 0x1b561d586cf878e 0x18d236bc5791129 0x136445b46e38a36)) (q (w 0x3a04dc09b113a 0x384007c057002a 0x1c6e0c288308e33 0x1dbe4248239108d) (w 0x176a3b8c31f0281 0x165c2b64781844a 0x15ac20a85968f53 0x1f460aa85ed0ada)))) (q (q (q (w 0x1fde37c87850c65 0x70a3ffc4290a65 0x55414348078342 0x23e2405c5f102a6) (w 0x102c105480f8f0a 0x39607280768417 0x176421382fd0c4d 0x160c425440b80ae)) (q (w 0x206e2bb8854902f 0xcda3b8c3210ee1 0x197c47b481f845a 0x209e208856a9047) (w 0x14d629b85d30a69 0x79a29bc0e70519 0x1aca2e9c01f07b6 0x17c0c746b38576))) (q (q (w 0x15c00c849a9057 0x153c2a886f68937 0x30c1588776908f 0x24361fc84648eef) (w 0x15c28b851913f5 0x15c00c8360922b 0x247e154892a86c3 0x15ca491c1fd031d)) (q (w 0x6400b892f8086 0x24c602b8501002a 0x1b6a49bc39f0ae5 0x182369c42f0da6) (w 0x15c2e1406180ae 0xbf602b82fc8b87 0x1ef23ddc0570f75 0x15c3df47bd80ae))))) (q (q (q (q (w 0x6602b80188f7f 0x5a00ac0570029 0x15c3e2401780ae 0x1f3602b87cc8f8b) (w 0x1a923e4c0570f91 0x15dc545405780ae 0x18bc20489c88d4b 0x251618882849287)) (q (w 0x29c24a4c0df001d 0x112422380210342 0x862218577115a 0xbce17a82f300c1) (w 0xbd617682eb00c1 0x15b20efc1df002d 0x15dc45685f30042 0x1d6410340218886))) (q (q (w 0x252e2f985a50eb3 0x253617c82f700c1 0x18da4a7c1a70511 0xa944ad49518642) (w 0x1c462e5871092af 0x3ea4adc42f0e45 0x3fa4b0c2b902ce 0x10341d449638dc2)) (q (w 0x15b40d7860c92cb 0x15442a7803e92cf 0xe9c00a804292d3 0xa7450f496f874a) (w 0xf7c2ce4971847a 0x25de324863a92e7 0xa224c2c01712dd 0x8f414d8319001e)))) (q (q (q (w 0xb4a4c5c31b0b2e 0xa8c4a749978622 0x26761d285749333 0xe9c18d83191309) (w 0x27062a88574930b 0x14dc4b4899d007d 0xe94021499d851a 0x27261cd88e8938f)) (q (w 0xb8408085cd0591 0x540d785368b9b 0x11d40d545378492 0x6ae0d7828d133a) (w 0x17d412389c70ae9 0x146c29b81af0356 0x161419d41ab8a3a 0x92412387b08677))) (q (q (w 0x1ec606e847e8a6f 0x11dc23c83a70e31 0x26760c582648e33 0x14ea480c49d1201) (w 0x624403453b8852 0x273618c8354900f 0xc0233ac65f0ce9 0x231a4e7c05d00be)) (q (w 0x22b24e8c8b109ee 0x23224e9c8c309ee 0x275646f88b309ee 0x1f6a0f2c1e511a9) (w 0x181413349d98562 0x15d40bc85f884cf 0x263e119898e82f3 0x224c4588489118d)))))) (q (q (q (w 0x8642cf49dd91ca 0x27a62bd883493cf 0xca6194832b002d 0x22aa195c29b0eb5) (w 0x150c43f49ef891e 0x21c4149885c93e3 0x1c6e38d884890bb 0x18ca438c23d04d5)) (q (w 0x8cc16449f38b8e 0x9b24fdc88110b2 0x121c443426d929a 0x12a423b448d891a) (w 0x173611985cc9403 0x280e464848b1165 0x9a2504c0810661 0x8f41954a0f929a))) (w 0x21c614f88708657 0x22ca504c07f1411 0x46a50ac8a5085e 0x11b802a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,1008898684031033397),(6,15089733908562725355524),(7,113261375897751),(8,8523413675636835025058),(9,127008761045163),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,117112149319766),(17,1144037462735388731),(18,16643334161),(22,2072825),(23,954862087519248530),(24,17181958327),(25,116561924366530),(26,76775939702581303783628841),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(35,11953868503918762827842),(37,12080996517),(41,120410617757855),(42,15089778950057228369924),(43,69823399079013472785457310),(44,11437233557519181594646),(48,13691617436),(55,1117015861279785045),(56,2089147),(57,959377233696596128),(58,1062978719843836067),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,122060489056403),(66,139100771770522),(68,16711852215),(70,94569476980901),(71,17114800341),(72,819753550150434983),(73,16711876821),(74,12617996333166656397331),(77,123159933780093),(78,136905573867703),(81,12618144956902162472982),(84,116560783286356),(85,837767947586076827),(90,1243039678521843730),(101,1008921229322191048),(103,68623058633117540774133881577303752708),(106,237711691473129644083082559492),(107,1252047977422446610),(114,968380583385489559),(117,963870386419851410),(121,15237582610421116452943),(124,1040435979809603753),(128,1711436585125765173),(141,7600896323567142273179),(143,99135496268606495168954376),(149,116560313409685),(156,210015244001311),(157,12617969311019002544150),(160,927840490963058740),(161,945889557857503962288917987359),(162,115463853326510728799469599),(173,158331889238044),(182,1342132618984276011),(183,93997598262078939068661795),(185,9002826357370692862100),(188,9003051563743092195491),(191,12617996333166656921670),(193,16711852216),(195,11363464596172608782381),(198,94569275629730),(199,98967590576290),(204,10847144907794660253730),(205,954855488368681000),(212,2040021),(213,77077544400615590856155311),(216,819750800968704162),(217,1035923583082487970),(218,1035927981531652258),(219,968378385838825619),(220,74961259701105538984828982),(229,12617996333166656790595),(239,1058459173606678686),(242,9150639029325103300719),(244,1342130966160039973),(245,1459212463790161989),(246,1144037464950333535),(250,855786745484386458),(259,102266125508775),(261,123159329726664),(262,14499523693536048365572),(270,1040435979272667305),(271,544983937114873861),(285,1878054926387961875),(295,207996897813956154959459385348),(300,1008905280966795316),(306,846777897163456660),(307,7859159753297432559780),(310,9002929941811993804948),(311,127008761274563),(317,9002970474208640180388),(319,73751227320066710067929236),(320,8523413684434069020851),(336,7748752065429939931806949448073244),(345,136901748498596),(347,12617996333166656823363),(366,1008898683897028648),(369,8523409194030192017609),(376,117571246064808974679588868),(377,139101912670395),(378,13691756731),(382,16980213949),(387,13624737989),(403,1148520721666203814),(404,1148531167496462499),(405,9002835366219147919508),(411,140752455327920),(413,13423149177),(418,7969898764534040232086),(428,767592648161838619138181234743),(429,100617059377302),(431,1878046129221296178),(432,9150512897751291936888),(434,11363577187812560371741),(437,2072757),(438,1008921229187940551),(441,1724175665335251888982071854546948),(444,140204444467387),(445,12027736546106405347394),(450,118209782390950),(451,1035941177416278210),(453,1099002018566676628),(458,129208120066218),(468,963883583378350274),(469,1035945575865442498),(470,126457461932231),(473,123709555286176),(476,819721658540924933),(480,1062968822561546416),(481,8523251548799699968169),(487,12175256455500821782597),(497,6789212563826609037448),(500,7343049350197241128486661276581930),(504,231454378967090),(507,17181548720),(511,117661368910023),(512,285878490688016073626979503225567601667645034423435268),(513,15503581347),(515,520008287764393775717213547592142184579138),(516,210015244378174),(517,140754468831457),(525,208915598319661),(526,1008922873152929883),(533,1067476271016558792),(542,14647124667723489001476),(543,1878060973500547109),(544,16643334151),(556,2040033),(558,314466089897996495039922421782),(567,1062978719844098255),(582,954873080286224471),(589,7600842277073078861864),(592,94569275646117),(594,855784546461098134),(597,1720444884026662999),(599,106390158035979637269012512),(602,11437553315291949621286),(606,1148518522441580710),(608,1387141124581662749),(617,228706942304350),(619,954855485818429480),(623,1040449725517078711),(630,4464548966684518973457),(640,113261375971486),(655,1144037465621479638),(657,1720444882952609847),(666,1067476821644869792),(667,1139527816733712563),(669,1153045214564786336),(676,4685954936513512489010),(677,123156577591392),(683,15772475558),(684,103371680990678046988755029),(688,579423041849166354041907200154),(695,7969898764534040232084),(703,127008761110703),(711,1058472918173245614),(713,140752589668568),(714,1630371791967707210),(715,113262516822174),(721,1062978718233223331),(727,4237314471934653280185028529401894961879760900),(734,1099007515789025443),(735,3383607),(737,2072820),(742,4612172441275964235802),(743,136904298922167),(745,7637866384454172639403),(757,237501088940082),(767,981897980142665818),(774,1040455772226830494),(776,968391030625206455),(782,3547447),(783,127008761438415),(786,8438017250203577189429330403844146),(789,36573474427592991398363158),(806,1035941175671111782),(807,972891332455989384),(814,12618117933655130808342),(816,14351864145614343290884),(817,569483248557709473859642834972),(818,14499438098204019703812),(819,11400367093718708535338),(820,14647012050793696116740),(821,14942159955973048942596),(822,14794631044877875544068),(823,15089787958356128956422),(824,138549740404857),(825,3449209),(826,123709555318944),(827,972888033719779497),(828,3547445),(829,8670951612625645363363),(830,1099002568590680211),(831,140752589619405),(832,14315015698961427202052),(833,116561655308372),(834,14610163604140780027908),(835,229253677752355),(836,14942204997467551956996),(837,130869835760325128897200163),(838,14351918195407746891782),(839,3449141),(840,14610172612439680614406),(841,127243058301481241373081635),(842,134705074364570),(843,855787295441494176),(845,905324691983769764),(846,3252501),(848,69521204585165703364550792),(850,15436415097),(851,193134968324319695793813585926),(852,170980635459634),(853,138554371817629),(856,139103993348298),(857,16711876777),(860,3318049),(861,117571356758811707972272146),(862,233103042428978),(863,227055728476210),(865,3252519),(866,140204712927439),(867,1062978720179380399),(870,115463853326510728799469615),(871,7969948313477736579208),(872,3416373),(873,4464553466435654320178),(874,569517707961695456360910045320),(875,138551887888487),(876,16980582584),(877,1693419986183954488),(879,3449143),(880,13423149193),(881,140754602877135),(884,2040009),(885,3416379),(888,3547451),(889,193137688850243785514731831302),(891,873790697559441448),(892,229254751731762),(893,2711877),(894,3252549),(896,3187015),(897,11363640236558076231700),(898,1008922878186037335),(901,3449161),(902,11363757331797856657444),(904,117572721930475793989894150),(905,231453774987314),(906,235302065684530),(907,3514711),(908,8523395679932775022766),(909,837768498012176421),(910,140204712902846),(911,17181909236),(912,3137917),(913,29622150964808873643917362),(915,3449175),(916,3514715),(918,1035934577795940454),(919,8670825501388973662362),(920,127006881996969),(924,3514721),(925,900826588974825544),(927,3416421),(928,3449189),(929,972895729294246024),(931,3416427),(933,3481963),(935,2089143),(937,873798394140835894),(938,954869784503271508),(939,15503909059),(940,8670987639222433046695),(941,73751264213560905136619668),(942,11363757331797856657449),(943,123709756727479),(944,1040455771756970130),(947,209465085984824),(948,1062978719843754157),(949,12618009845614873600022),(951,837769598329061427),(952,1148531167496405044),(954,4612231013361833705528),(955,9002857884217553256605),(959,1720444882751512638),(960,17181802671),(961,15503769795),(967,11363577187812761837597),(969,140753327890639),(971,12618144953603694714902),(972,17114833086),(973,1144042956669296749),(974,15772475590),(976,855784545857093782),(977,1387139475112747028),(978,116559507824724),(979,127006143865001),(980,1040455772562514078),(982,21103076649220553042591711637287256068),(983,139104597410017),(984,999917328870719635),(986,130307363242181),(989,2072789),(990,16980484252),(991,15906726044),(992,13909268418326325510214),(994,129207784521884),(996,1058470169796698268),(998,8670987632625430446243),(1000,134705678377151),(1003,139649252049017),(1005,959370087072440498),(1007,139104060309673),(1009,1053942376752324662),(1012,959367887847833757),(1015,126458199482454),(1019,38387453497865138430525490),(1021,140204444647593),(1023,1153045214564909257),(1025,127006882062499),(1027,8523224523902394065032),(1029,1103504516601798815),(1031,1873567271356948535),(1033,17181958319),(1035,109963243364404),(1037,126455917781044),(1039,140752455327913),(1041,15839535273),(1043,127008761307339),(1045,112712022794402),(1059,1040456319767822376),(1063,17114833071),(1070,9371765743541136859193),(1080,1098978926540390548),(1114,140754602934431),(1132,127008761045161),(1136,138555109474428),(1137,1117015867253227609),(1138,1008923977697927257),(1139,127008023158985),(1140,1040440377856123049),(1141,8523413693780588945577),(1142,972895731106496695),(1143,1040455772025462947),(1144,7969817691493806293128),(1145,14462598659850004201478),(1146,1582191371073917402547305542893572),(1147,17181802665),(1148,1720444884026351671),(1149,104466155479194),(1150,14499483139698522718212),(1151,1582216129875072045039775274549252),(1152,118211795894453),(1153,905324691983769766),(1154,1099007517198532786),(1155,15772475463),(1156,8265042121578645217351),(1157,3481957),(1158,9003078578194030895252),(1159,17114833118),(1160,57430913249739798144680103),(1161,1630363545428901930),(1162,9408956492909703970936),(1163,129206173786275),(1164,73752334156245677089636499),(1165,1040449725718405270),(1166,2039989),(1167,968378385771675817),(1168,1387139475112869893),(1169,103915929772194),(1170,140754200461495),(1171,16980582583),(1172,3383679),(1173,968378385838825650),(1174,3416405),(1175,1040438177691877522),(1176,127007418859678),(1177,1040432131384615062),(1178,210564597612600),(1179,127007486189734),(1180,101166412513416),(1181,136900540416136),(1182,3383639),(1183,1153024870847946912),(1184,104465887043734),(1185,7748194937405214223364851924860934),(1186,842274297670418598),(1187,1153058410180829385),(1188,113261980008599),(1189,1058461924466311335),(1190,13691756725),(1191,8523224525002509721750),(1192,17181958303),(1193,3416445),(1194,140754200461481),(1195,12550856854),(1196,118210252169394),(1197,29622150964808873845243954),(1198,1153025970560901280),(1199,227064117452862),(1200,1013428674756788372),(1201,7969894260934345752726),(1202,963885232645791938),(1203,1040455772226904222),(1204,127008827957394),(1205,8523395679932774949014),(1206,136905573990569),(1207,8523364145386782736542),(1208,1040435979809628329),(1209,1062978719844098243),(1210,115465402853035462605004832),(1211,17114579134),(1212,14130642861308324216864),(1213,127008761372873),(1214,1720444883154165822),(1215,127008761110697),(1216,122060220833975),(1217,140200014946454),(1218,1040449724778799287),(1219,140754468896949),(1220,8080529691030267969683),(1221,113262516953269),(1222,8707921653169563066538),(1223,11585118262331840045082),(1224,15503999047),(1225,14130629347210840129606),(1226,14093884482798926389303),(1227,846779546565230746),(1228,1040432131183288470),(1229,8523224525002509672598),(1230,6936804533563641110676),(1231,1013428674756788360),(1232,6789226075724801400982),(1233,6789190041979644567688),(1234,6789217066876279218312),(1235,127008761307337),(1236,140754602934455),(1237,140751381553328),(1238,8191322758109673889942),(1239,15436677288),(1240,93694038668630720082337819),(1241,7969952807730373984392),(1242,1004421478052601992),(1243,127008761372879),(1244,855784546461098150),(1245,12282380447),(1246,8523224525002375504008),(1247,1040432131049070728),(1248,127006881923235),(1249,12617996333166656921622),(1250,14228742341),(1251,1040449724778561682),(1252,8523301092793580413097),(1253,103366958029716727928602697),(1254,9445561728687853133984),(1255,1135019818724311220),(1256,9150593984532736573535),(1257,8486511197879192567903),(1258,9372081019710214209631),(1259,17181909205),(1260,117110606307506),(1261,1040453574143418569),(1262,1117015867253129305),(1263,1896074272699867186),(1264,127008760996003),(1265,999917878962176183),(1266,208915598762044),(1267,1062978719843868847),(1268,116559507677268),(1269,188574767890526),(1270,1099002567986733239),(1271,8265105164276175904841),(1272,128655343509562),(1273,14093884488297558556734),(1274,1693419986855043128),(1275,15705358435),(1276,8191322758108935610527),(1277,777501304935034428973220593690),(1278,1040435979809480854),(1279,102266795630643),(1280,1121518367436062918),(1281,9298167937122211668057),(1282,14351949740946371952644),(1283,140754602647727),(1284,1144028117624897718),(1285,8707827083075684679856),(1286,1157529020365422758),(1287,9002929943461462687892),(1288,1117015867520950392),(1289,1720444882482815007),(1290,1135024768069632083),(1292,16443564230),(1293,11437260581316170539046),(1294,11585127268431583174682),(1295,8523251547150365376681),(1296,972891882211819689),(1297,126458065264724),(1298,129208120033446),(1299,129207784546506),(1300,129756131041456),(1301,1153024871049330845),(1302,15101141168),(1303,981901272838471763),(1305,140754200305848),(1306,8670825501939333480611),(1307,1720444883825385566),(1308,127008761258179),(1309,1153060609204248764),(1310,855787295844130979),(1311,7416419872882147115156),(1312,1144037465285902431),(1313,12618469214426132832278),(1314,140754200109240),(1315,129208120172745),(1316,9445746380121671336093),(1320,1720444883153903647),(1321,11437481256048577101871),(1322,140754200109225),(1323,140754200305833),(1324,1153060608666992821),(1326,1153045214564819104),(1327,1040455773166624934),(1328,981902375034560607),(1329,819754099503210553),(1333,102265856663610),(1335,119858042708058),(1336,117659019452502),(1337,98967321780276),(1342,136354072313897),(1344,22971214034791723016781828),(1345,1878054926186668085),(1346,14499577737831759609860),(1351,1585320401457315857),(1355,140754468897003),(1357,999917328870744262),(1360,136355146301539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454326,get4 s2454326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285e439849510f5 0xfa3b7c9ff0edd 0xb8416549ff81b6 0x292e08088529463) (w 0x2342133c18b04cd 0x45403b4a4d8aee 0x296e2bb864c949f 0xfa532c4e11185)) (q (w 0x8e443640a18142 0x22ac270889894cf 0x29b6547881494d3 0x74a490c9210f29) (w 0x74e16582c90412 0x2372104c1fb0601 0x138443a49d193a2 0x17e253ac88310f6))) (q (q (w 0x299446845378a6e 0x299653488b291a3 0x2262534c8d1113d 0x1c16382888913de) (w 0x22824f7c1af0509 0xba44ec4a7789c2 0x78c16c4a79847e 0x29fe20a857494f7)) (q (w 0xa3c149828b0ea5 0x29ea3a9c03f0082 0x92c51a4a7b8496 0x281e3218a06946b) (w 0x233a2efc40f0bbd 0x272a543c8930af2 0x124c44649cb885e 0x2a2e30385f89513)))) (q (q (q (w 0x2a3644384951139 0x235a43fc5a910fd 0x8441a74a918a86 0x29dc462421185a2) (w 0x219c270886294ef 0x2a562c388429527 0x2a6628385090031 0x2a7628985150031)) (q (w 0x11f254fc2f505a9 0x198a551c043007e 0x12445444aa581e6 0xf6400c4a89951a) (w 0x2a36063846487b3 0x1821b0c01506c1 0x1324263811107a6 0x145c31a4aa788a2))) (q (q (w 0x221c270888c9553 0x265a556c8951557 0x7dc1684997848a 0xbd44cb41f785d6) (w 0xb8411982c6955f 0x213414988629563 0x212c14988609567 0x2ade0618264956b)) (q (w 0x189a55cc3990085 0x59c29d4abb85de 0x2360f9808c8a77 0x126a55ec02310f5) (w 0x92c3e6449b802a 0x59c1ab47cd8aaa 0x197c49f4abf8572 0x25ce2a98972927f))))) (q (q (q (q (w 0x2a3212ac25508b5 0x8cc429445b8c0a 0xc4c1a94a8d90f6 0x8cc35f4ac185ea) (w 0x2b0e10c82d28d7f 0xb5a1fdc40f07f5 0x59449f4ac58496 0xd5c0b187bc958f)) (q (w 0x2d2564c6550c4e 0x12c0df4acb8132 0x134e54184d2837f 0x2b3610b81770369) (w 0x14e2567c0dd007d 0xcb431b4ad182ca 0x46c00c856095a7 0x235e53b88d68ac3))) (q (q (w 0x46a53bc2970eb9 0x18ea08dc1470252 0x89c1a64129863e 0x283e1578a0e828f) (w 0x5260a4815101fd 0x2b5618f832106c1 0x20da56bc29110b1 0x5c402044d789ae)) (q (w 0x86e10d81b495b3 0x112c26383ad1401 0x17ec3288a96875b 0x225c2c388448bf7) (w 0x4ae09580f68ca3 0x185425d85791559 0x280615e8a690cb6 0x28ce50086591465)))) (q (q (q (w 0xafc4d786590ffd 0x1ffe5008a330972 0xbc230ac2bf0c29 0xb43ff42f18876) (w 0x25e04b81d28fff 0x2202500c4f7146d 0xae434d4a338aee 0x2aa456a871c8d37)) (q (w 0xf9c1e7471d8caa 0xf9e04085d2879f 0x1f22094c6490251 0x6bc02b45d38aaa) (w 0x6be1198a3080af 0x102a3e4c4851395 0x16c3bb440b8cbe 0x5e62a881788eef))) (q (q (w 0x84229bc6010a6d 0x18a401a42118626 0x101e2458406806b 0x180e3018653130d) (w 0x6aa329c2f90eed 0x172c2d741ab865a 0x134c2b3895a865b 0x8cc38e88dd13a2)) (q (w 0x22c421784e111b6 0xd52269c8cf118e 0x134c44045af82ba 0x15043ff88e31146) (w 0x2882269c7ff119e 0x224a38ec4b70852 0x233c32f85790a76 0xd1e1a385e28a77)))))) (q (q (q (q (q (w 0x134e26987ff0a75 0x10bc27089090e45 0xe3c4ad453b8466 0x1d5600b8754871f) (w 0x5400c80170e75 0x242632186368eef 0x1d5600a80190ea9 0x1d54484c31f1211)) (q (w 0x16ba3aac5170a32 0x8b419b852702aa 0x196c3aa8023066f 0xe3c44a45af857a) (w 0x1c1453282330a76 0xb427785af0dd2 0x134c0168a7504a2 0x227c01688d0871f))) (q (q (w 0x10ac2ed438f871e 0x17ec4fb442b8bc2 0x196c15d83368a77 0x14ec2a08a688577) (w 0x236a19bc459071e 0x2b543cc838f89c2 0xe3c463453b8a2e 0xc14252886c871f)) (q (w 0x15ec31988410606 0x3342e185f10ace 0x1c943c280a3071e 0x14ec46e8a8312b6) (w 0x10bc46784d309de 0x220411988a31162 0x150419b88e3118e 0x28b2051c337119e)))) (q (q (q (w 0x1c943e48893044a 0xd84277842f1506 0x22c446785090a0e 0x233c44080a30a82) (w 0x28e26983371146 0x145c28c89090281 0x50415d80228283 0x50648e87ff1092)) (q (w 0x50219bc65b1249 0x84c0da41418146 0x236a109c1c70386 0x2164451806f06d6) (w 0x237a037c1410146 0x28e45388cb09c2 0x158a0a0c1f503cd 0x35c13e41f583d6))) (q (q (w 0x9f637486d681af 0x9f2252c65b12a9 0x2a44f4427d89c2 0x15e4374888c89a7) (w 0x182403784d304fa 0x1be0168a69005a 0xa2213ec5ef0c1d 0x38c4d044d38b2e)) (q (w 0xf1c1b386ce8a77 0x186c2d488d686cf 0x16be2d488568acf 0xb5a2fdc5871129) (w 0x68c0e246d79586 0x134c49542238446 0x1aca269c0e3055a 0x1c9603787058952))))) (q (q (q (q (w 0x1d5637b85870e75 0x1f26021803f08fd 0x1edc3f5881d11fd 0xeb61d6806e8f6f) (w 0x1cec37b85810e59 0x1bde112842a8b03 0x5a396c65b002a 0x1cb42c0473b8dee)) (q (w 0x160437b8a9c8b03 0x144c28a865b0e76 0x1ba4392806f075a 0x1ddc2c3849a80df) (w 0xc5e18b8638875b 0x7740ea8aa700f1 0x196452b41dd8106 0x18c4390861a8937))) (q (q (w 0x178419e85388b03 0x196612689888c73 0xf0a037c45900dd 0xe6c3c143c38556) (w 0x11441ec84c68def 0x1f221ecc08100fe 0x10a390c54f0aa2 0x1144263856b06d2)) (q (w 0xda6041806f0ec2 0x5c08b86950e3d 0x1bc32d83690806 0x1544020892e8d2b) (w 0x9f426347258a9e 0x28f432d85e10686 0x15ac1d1840d00f6 0x1c9434a856d104e)))) (q (q (q (w 0xb5a13ec08300de 0xcf419c83330256 0x3ac159865b0bc2 0x5c40bb89650dc2) (w 0x18342b581a1035a 0x1a5403f89b70ada 0x6c00f824b0806 0x4ae037827d06d2)) (q (w 0x1bc09580830e49 0x4ae0bb856c8107 0x142454c80150ec1 0x5060a082d884fb) (w 0xace293896f0ad5 0x79a009c0130cb1 0x202c4f641f183e2 0x14c45604339854e))) (q (q (w 0xcf611285e107ee 0x187c19e801704f9 0xacc009875484fb 0xe8438283a50f52) (w 0x187c2b5827d0a4e 0x4e037865b0106 0x4c13ec403002d 0x4e03780830c3e)) (q (w 0x502159c01f0021 0xcf603e8077049a 0x5dc2b886e90751 0x187c19e824b05b2) (w 0x55415d83390566 0x20c2848515022e 0xace037801300fa 0xce41598a7b0021))))))) (q (q (q (q (q (q (w 0xaec0aa811700fa 0x4c284806f0a2a 0x17bc38f40118106 0x1c7a008c65b0022) (w 0x4600885ed0cb6 0x190c5038aa91261 0xde2009c01100de 0x4e00880130a32)) (q (w 0x168418387b50b49 0x153c2fc4083860e 0x23542d488da8567 0xd0e2c183608673) (w 0x204a1b4ca4b10f5 0x6f410143798c92 0x2ad20dec227069a 0x192431a42038b06))) (q (q (w 0x45608a84c88753 0x8261a8820906a9 0x8a40e381ff0bb9 0x15dc2c1888e8a63) (w 0x196606382648c87 0x8a6114818b038d 0x164a34ac5791125 0x1bec1e74593895a)) (q (w 0xae41a243cf83d6 0x1bee113869a868b 0x88a13dc60504f5 0x193238fc2a90092) (w 0x193648a85771262 0x146428b808f06f2 0x19de25886768e5b 0x158218bc649062d)))) (q (q (q (w 0x10842ee4115822a 0x1cb639683a88ac3 0x1cee4988a5b06c1 0x1b4a3aac58310e5) (w 0x4bc18047b58a86 0xd5417a894d0402 0x15dc461412f869e 0x20762a688d88fff)) (q (w 0xde428b85190c99 0x1934498806e8c9b 0x1cb428b851906f2 0x14662a187228a2f) (w 0x224a326c175031d 0x15444f0437786ee 0x13d627a817e8e5b 0xec01b813b0fb9))) (q (q (w 0x209e11886d28277 0x25a21c9c39309e9 0x15443ad44f581b6 0xa4c413475b8bda) (w 0xea2447c543104f 0x5c40da45178a2e 0x19244d4489f8d36 0x235e0bb81b0914f)) (q (w 0x74a47fc5a70ee9 0x1da42ed49098216 0xddc45145bb8b76 0x167c1f985a486ef) (w 0x176e0bd85f50cf6 0x3aa1c7c38f1145 0x70a1d5c3ab003a 0xfc0758189033e))))) (q (q (q (q (w 0x6d403e80ea8cf7 0xeaa3b4c243047a 0xeae0da808100fa 0x68c00783970cf5) (w 0x1da41d589bb01b6 0x8b40e2869b02e2 0x3a3b4c2b90092 0xe64070803f134a)) (q (w 0x1243b480dd073a 0x267403047698572 0x58c1fa8915929a 0x1242b783c9078e) (w 0x165c1a649258572 0x20403e8221038a 0xd3414181b4925f 0x1772141c92f038a))) (q (q (w 0xf141fc8931845a 0x253402484250ed2 0x240c34d81710506 0x3c415c8049045a) (w 0x25561fc85dc8ed3 0xf024adc22d0d35 0xf121e0c3f9045a 0x15c24c3c39f083e)) (q (w 0x25a41a6839b0376 0x3c06c815100ee 0x201c0788265125e 0x3bc3b482b90092) (w 0xe6c21283c481e3 0x7124c4c0d900ee 0x261a4cec1a50442 0x26863b480490782)))) (q (q (q (w 0x7401984210789 0x3c1cf89bf01d6 0x17d4507401d933a 0x9940dd85710bda) (w 0xe7c4d0894d003a 0x3bc25384b1001e 0x12415c8769133a 0x25341e08988803b)) (q (w 0x201c00e807f01e2 0x7615c80490ed2 0xfd44a6814700c1 0xe6c06183c9078e) (w 0x5440ae80770ade 0x124403801d01b2 0x25ec07540d98572 0x31c05c836712fe))) (q (q (w 0x364007839f124a 0x7415c8049133a 0x184113828281b3 0x3be050837d129a) (w 0x5c33d839d0d9d 0x3c600f81891346 0xe64007822301d5 0x28407783c7072e)) (q (w 0x2e406180ed01e2 0x7415c8049018e 0x11d43e440eb81b2 0xeac06e839908e6) (w 0x1a6c0e281890346 0x36415c80490442 0x24e2076c01d124a 0x19ec00d80db036a)))))) (q (q (q (q (q (w 0x3b4007839d072e 0xae402480eb124a 0x1a5a00dc0d9003a 0x37c109815104c6) (w 0x5742b7804901b2 0x3ae00d801d0572 0x1cc075801f0da9 0x6c03f80e102ba)) (q (w 0x6e06c801d0092 0x76218842f1151 0x30c039c1630add 0x62c37d407f8572) (w 0x148428b852681b3 0x3ac226847a81d7 0x3f406386ce81db 0x3be02482b90036))) (q (q (w 0x3c60c489a3002d 0x5744cf80ed01dd 0x2ae4024801b068a 0x2e44cf80eb01e2) (w 0x57402482b901fa 0x1244da801b068a 0x5c41cb804081db 0x10840e2869b0792)) (q (w 0x2e415c8049045a 0x6c02482b901fa 0x11f41cc8aa281df 0x62c21280608347) (w 0x641ad86a10426 0x3c40d180430736 0x1fc07680ef02ba 0x12415c80fd0172)))) (q (q (q (w 0x182021c01b068a 0x1a841e383f50452 0x267400c86ce8317 0x12415c80fd018e) (w 0x3bc00d834502ba 0x68c021818b0086 0x57407680ef01e2 0x3f403f83450172)) (q (w 0x10e00d82b90092 0x240c1e2837d0081 0xae4024822d084a 0xae4024822900c2) (w 0x12444f81c48083 0x58c51f407f8572 0x30e00d82b90186 0x12ec1c7857714d1))) (q (q (w 0x10e02184b1096e 0xbec15c822d1591 0x25544c340438086 0xe6c56c40ed884a) (w 0x57407b80b90082 0x24e434d80ed0a02 0x201c06c8061045a 0x6c0618043133a)) (q (w 0x63a00dc2b90092 0xae449c869b0342 0x106024801b045a 0x1c4c00e809b1149) (w 0x45452086310f0e 0x15ac3ce853f0146 0x10e3b781550606 0x29c02183bd0a61))))) (q (q (q (q (w 0x12c425380f7005e 0xc5419086550cbe 0x6f41ab814902a2 0x16c0ff81f303fa) (w 0x14040ae882b0082 0x24e44df869b0342 0xae44ce801b045a 0x89c0c7402f8092)) (q (w 0xdea020c1c50386 0x270c23586a70012 0x263378707085e 0x2292021c5ed12fd) (w 0x26c45f88c909a2 0x29e2c188dc80b7 0x28ba061c26700c1 0x16a445d40d9803a))) (q (q (w 0x1e6c46f40ed917e 0x3c63f1886e81df 0x7606c801d1131 0x114422989e10ec1) (w 0xe8c3c140d98be6 0x3e49b800e822b 0x52640885171051 0x251a0c5c40f07b1)) (q (w 0x15aa0c7c3a11432 0x1ec439041a388ea 0xfa0dac56b0be6 0xfe07080dd04fa) (w 0x25b20ddc49f12d5 0xd820dec4b30bfa 0x195451d41f38aee 0x24ec37483ac8427)))) (q (q (q (w 0x6400b8015007a 0x13bc29142218a02 0x1e5c27e89ea8453 0x1ddc110834284c7) (w 0x99e1168a2c84cb 0xae401e85010081 0x5600b8019002a 0x5600a801b04c9)) (q (w 0x1cea00bc22103e5 0xb9430d40198442 0xcbc00c403d8b62 0x88615c895c83e7) (w 0x83e316820f0c61 0xdc01c80590f9d 0x96c091824e8073 0x48e0c080070f46))) (q (q (w 0x93e27e89930efd 0x148a0b8c1710361 0x1cc400c4265926a 0xa0e28d851d0742) (w 0xe52197c54d0f89 0x1c42098a7f0eb2 0xd0e2a686490c6a 0xd1622f85ef08cd)) (q (w 0xd6e32b82fd06a1 0x225a1b0c1a70aad 0x109c2ec43678b06 0xfbc197437b8b72) (w 0xcbe02e85b90bba 0xd9c2a689a7005d 0x163c507437d91ba 0x5cc0c48760871f)))))))) (q (q (q (q (q (q (q (w 0x18142fb8449088e 0x2364486838e82e7 0x31c2a6860502e6 0x1ec03c801882e7) (w 0x1ee063891480f3 0x1ea1c7c5f708b5 0x1eec1c783f90d56 0x30a03dc2af02e6)) (q (w 0x30e15787e9129a 0x1ec30284470565 0x1de03b807882e7 0x262c4b8407982e6) (w 0x304224846482e7 0x8b40e042b38c0a 0x1e40d08189071f 0x30c1fc82b3055e))) (q (q (w 0x10dc127407980f6 0x93e0aa89f880f7 0xace229845100ed 0x271c2ba824f0b2d) (w 0xe5618a8018849f 0xe9423d81a308ed 0xc7c00b41a38a9e 0x197c56840178642)) (q (w 0xe8e0f18ac4873b 0xb4a1d5c2ef05a1 0x2fc03b43ad85ea 0xef628e8018817f) (w 0x253a1e0c6870cd1 0xc8c39743c591d2 0x113c22680768647 0xf6620885a4878f)))) (q (q (q (w 0x167c2d283f307c1 0x8e43548a1a87f3 0x11462a8856c889f 0x69c4a784f50ad9) (w 0x178222fc2a908a7 0x93403b446792ca 0x143c2888018849b 0x2f605e807688e7)) (q (w 0x906120824300ed 0x189a121c15501d5 0xad455b447d8cae 0x59c25b853c856b) (w 0x12ee11289cc893f 0x170429c880b0c41 0x59c18d835b084e 0x189c19985de89eb))) (q (q (w 0x8cc1f8883e8667 0x18c441885b70f0e 0x13bc18183110666 0xd6c2e0840a8667) (w 0x143c26b88450666 0x14f429c84a3095a 0x12ec27a80190846 0x136441c433382ce)) (q (w 0x14e42568507106a 0x210c0b384230a7a 0x59c1d9896286b7 0x4c44ab830087e3) (w 0xfc425b86e101ee 0x37c1a8835503f6 0xccc1ad80190636 0x197c0b384bb105a))))) (q (q (q (q (w 0x1d4a07bc28f14c6 0x56a0fdca3512e6 0xc3c37a86b909ce 0x13dc4be820f0272) (w 0xe041fd85268273 0x5a43a983d3154e 0x4d409b846d05e2 0x1a0433686b702b6)) (q (w 0x186c27385a70836 0x1e1c3c2872712a6 0x1e443fa87c70272 0xbd41f282eb09ee) (w 0xb6c17788430336 0x91449588370916 0x8c4188311051e 0x20ec28b884514c6))) (q (q (w 0x4de416829301ee 0x168409cc5a9107d 0x169c22284cd059e 0x56c1eb813882b7) (w 0x17741a485d882b7 0x3ac423861e82d3 0xfcc26380530d4a 0x1ce4296841902d2)) (q (w 0x4dc0ad861b0efa 0xbbc421819b088a 0x13dc24582db05ea 0xa3c122892b106e) (w 0x298c01188310622 0x3dc41d8517108a 0xa140d681e6826f 0x15dc41e415b93de)))) (q (q (q (w 0x9140fb87bf02b6 0x62c2ee419b8622 0x8ac0eb80190ea6 0x7ec35289ef02b6) (w 0xb4408881170336 0xa3c1228137132e 0x20b401188310622 0x4de07b851714c6)) (q (w 0x4dc06dc0db050d 0x8c41882450622 0x3dc531828f0a2e 0x105c1ed883e826f) (w 0x10841cb82630b8e 0x147c2be80191066 0xc9c06680df108a 0x20dc24581b30516))) (q (q (w 0x20ec41c82451256 0x171c131415b907a 0xc9c41f80cd108a 0x85c0f0818b8516) (w 0xa3c0ad87528337 0xc4409b80f7105a 0x5dc0c5415b94c6 0x20f40cd815b03c6)) (q (w 0x20dc24581371072 0x36c07b883b1256 0xa3c53182450622 0x6b408a875282b7) (w 0x27bc4dd82850032 0x20b412280db02b6 0x36e5318311051e 0x36c1d584d51085)))))) (q (q (q (q (q (w 0x20ec53182450622 0x36e09b883901ee 0x36c418874f0045 0xd5a06dc0f714c6) (w 0x27ca07bc1670cbe 0x2b403b4137860a 0x56e2a7826e815b 0x1b143cc8ad303e5)) (q (w 0x66e2c3882e8317 0x20ea0d9c2330e29 0x252c2b641d78b0e 0x10c30941e7922e) (w 0x53411041f38556 0x23644d5811b0032 0x3642f684c70992 0x129432d822d0576))) (q (q (w 0x1bc22c85170022 0x3660de80118e0a 0x46e2fa89190e49 0x27f20a6c1550f51) (w 0xd320fbc9c708ea 0x92412741fb85f2 0x278c0aa84d3048e 0x8ae25488ed074e)) (q (w 0x134a0dbc1b703ed 0x6dc0aa822b0bea 0x12a44f188ed074e 0x266c1e341b7855a) (w 0xab407181b70bee 0x37606e8968836f 0x1b6035806d0ba1 0xa820fbc0c710e1)))) (q (q (q (w 0x1a6434e868d0d6a 0x122c04a8125016a 0x92c1264095841e 0x10bc24380f28457) (w 0x121c3e086da8497 0x16f403b424d885e 0x124478424f8cfa 0x7ee15781fa84c7)) (q (w 0x1da124c24900ed 0x29403b426f8892 0x46608c8076814b 0x1da05cc0b900ed) (w 0x2dc03b40bb8176 0x39e0738076816f 0x1da089c11300ed 0x30403b410f821e))) (q (q (w 0x306123824880ef 0x302124c44704dd 0x914191426f9392 0x68e22681a28517) (w 0x14ea150c1130679 0x120c1c942ab848e 0xd630480348577 0x282167c4f708b9)) (q (w 0x1d52050c54f0aa2 0x3840dd42eb8036 0x24a450941bb8a1a 0x59c152835485f3) (w 0xc9e2c188808647 0xcce07380e904f9 0x29d219ec45910f5 0x115419e8529005a))))) (q (q (q (q (w 0xcf40498874867b 0x24e19e88750966 0x90a127c54d049d 0xc644f742438826) (w 0x17c422f8a6a867b 0xd2642f80931102 0x19241bc89510c19 0xbac42443558bda)) (q (w 0x161430588310526 0x97a175c0931102 0xa4c04a802f0e36 0x1814424876f134e) (w 0x1f4c44184e110ea 0x13dc13885ed1002 0x24f449487650da2 0x1db439c876305f2))) (q (q (w 0x122c1aa888505d6 0x21ec43b80931102 0x156443a40958692 0x1d8c49e80950c02) (w 0x21ec24584f705d6 0x21dc2f680931102 0x2561aa88850692 0xbae214865f093d)) (q (w 0x2562f6897b012a 0x25443e80931465 0x59c32f8220812b 0x177432f820a8693) (w 0x81a1aac22d11ee 0x512103c5570b76 0xc9a1abc2930462 0x25604a88730126)))) (q (q (q (w 0xc9e24b83a708ed 0x18c445e84f3118d 0x1dcc33989290c16 0x10842ec435b8ef2) (w 0xe06239863a86f3 0xc6e18c831b0031 0xe4e48e86710671 0xa5c19c86e90bf5)) (q (w 0xe4e421839310b6 0x22821cbc5a91121 0x1ba44d743d38b52 0x4e42d782970672) (w 0x103400c43db8726 0x26ec2ec857f0ad6 0xf6c30785ed0be2 0xa5c07883390cb6))) (q (q (w 0xa3c2d385af0522 0x24741edc3930272 0xfce2d488ae87e3 0x23120a1c5030285) (w 0x1a9419c43fb8b52 0x16241cb441787e2 0xcfc2b08139088f 0x3c41ed898b0b4e)) (q (w 0x4e41f88339052a 0xde422344498726 0xf6c2d3898b0892 0xfc419c829501e2) (w 0x27fa223c3930272 0x6408ac1ad022a 0x111c4a089ef050a 0x3c411e84171376))))))) (q (q (q (q (q (q (w 0xf6c1f88339052a 0xe4e14783930272 0x1eda1edc4f707f5 0x3021f8c5a90b6a) (w 0x38c1e2894f074a 0xe941d3803e882f 0x17cc47783c6807f 0x11ec06e856a888f)) (q (w 0xaa420b40dd888e 0xe941d38332882f 0x11263c080188667 0x1122226c75701cd) (w 0x24a224c65f0f26 0x247400980110046 0x169c47b445d8a2e 0x11b62d488cc88bf))) (q (q (w 0x6223ac583072d 0x177223bc5150a26 0x8541118731077e 0x287c4a781510032) (w 0xaa40d3893704de 0xcfc2ee41518b4e 0x200c1e384de867f 0x1e0c4ff43bf8742)) (q (w 0x9f44ff44979006 0x125c1cf839b01be 0x127e2c28338892f 0x127a252c5850271) (w 0x4e418d8287055a 0x125c060861702a2 0x125e19282a0855b 0xe5c37b82ad072d)))) (q (q (q (w 0x269c2f6809c855b 0xce204ec2ad072e 0xe5c0a8809d094a 0x162409c409d8c2e) (w 0xab62fa856a82a3 0xa9c24fc5890671 0xab44cc82870272 0xa02156c617013a)) (q (w 0x196c2ec42818bea 0x266409c85890672 0xab418d840f0502 0x2742d3861708fe) (w 0x200c2268803078e 0xab60d385728503 0x1136285850d0031 0x127a252c9850501))) (q (q (w 0xccc14644d38c2e 0xa041d280c100ae 0x6dc2694057894a 0xa340d38139013a) (w 0x304252805701d2 0x282a02bc281074a 0x25fc11682ad0a9e 0x6de4dd801881d3)) (q (w 0x17b42f8856b081a 0x169c32d83370bb2 0xa042f8833c8503 0x4e424f82a7066e) (w 0x2741d7805701d2 0x250a02bc5a70c2e 0xfc402685a90fd6 0x102431885b309f6))))) (q (q (q (q (w 0x4e608b88fa813b 0x1544140c9b704f9 0x772153c7570232 0x24420eec01901d6) (w 0xe5c49b84211262 0xa9c0ee80810b06 0x8fc17488fb05a2 0x7762d3844900ae)) (q (w 0xe454785b50801 0xbe439c84e7041e 0x1d8c3b689290b7e 0xf6c245821f0c16) (w 0xa4c07783fb0b66 0x133210fc61701e2 0xbd40b484250416 0x1d5c153822b05a6))) (q (q (w 0x16bc10f83f30896 0x169c224805703ba 0xcfc1bc41698a2e 0x642c183970842) (w 0x5a62d381690626 0x16bc1cb801b0725 0x122c10f858304ca 0x3bc1fd80f107b6)) (q (w 0x108400c41dd8c2e 0x8fe11687310bba 0x81436f87870139 0x8fc1c981b11436) (w 0x25ec2b985510322 0xc141fd85650742 0xfcc30b80f101de 0x145c0b4887f03ba)))) (q (q (q (w 0x11d402b85a70892 0x3c626a80ec813b 0x169c22483fb013a 0x103c0da409d8c2e) (w 0x11dc10f83f282d3 0x45c09c84c90b5e 0x14a09cc07d062a 0x276c1cb815106aa)) (q (w 0x21fc0ee83f30a2a 0x13841e984450272 0x185c31484d501da 0x14a404e80570b4e) (w 0x3bc28b80f080af 0x11d202bc61700ae 0xfec32f85d90852 0xce202bc5a700ae))) (q (q (w 0x27630b805708b2 0xf4c22e84d101d9 0xce404e83fb13ae 0xce432d861700ae) (w 0x117202bc61700ae 0x27632d845913ae 0x11b2076c5791199 0x10a42f140ef80ae)) (q (w 0x3ba078c65f045a 0x146c1de40ef8aee 0x278c4da80188273 0x1c7c3a183c702ba) (w 0xa8c25380490556 0xe641bf867682a3 0x77605d80fc8363 0x1ba41cb85a901d9)))))) (q (q (q (q (q (w 0x185c077833900ae 0x3b614f87da80af 0x21840c182bf0335 0xcb2044c6e90112) (w 0x60e3bc878714a2 0x18d2073c54f01cd 0x11ca0cdc6370fa2 0x18dc102c635063e)) (q (w 0x2d40038096843f 0x8fe0628344812f 0xf1a141c28313b5 0x15ca140c5f30502) (w 0x66c3fd42a7882a 0x1bdc120419b8c8a 0xafe37486508557 0x18218ac22b0bf1))) (q (q (w 0x118a098c1fd0262 0x252414343338176 0xd741af428793de 0xcf628b87e0866f) (w 0x1f0c3c685450781 0x6ba19fc2330df2 0x1ab4364810b02da 0x18c02686eb067e)) (q (w 0x1be44a9810100ca 0x1574130433f8466 0x1b4437c833f0162 0xb8426c89530202) (w 0xa4c3fe433f8466 0x115c406825d0ebe 0xb84119833f085e 0x204427088150da2)))) (q (q (q (w 0x173c3fe433f89b2 0x126c3fa875d0522 0xcfc41084b90da2 0x1c3219fc4e1102a) (w 0x15dc331435d8abe 0xa4c3fe824f06bf 0x18c028804d009e 0xd74222806700ca)) (q (w 0x254c08080ef12e6 0x93e19f88090da2 0x20321aec55d0201 0xd7437c84370716) (w 0xcfc40482330e1a 0x204426a88150da2 0x20121aec953049e 0x12b42b783798b06))) (q (q (w 0x20541ae828f02ce 0x2024127881109aa 0x1b4453b87f5067e 0x93c2d38100849f) (w 0x3c41bc424f92a6 0x12c34d80ca86bb 0x14c1eb859f0bba 0x14e237822d04a2)) (q (w 0xb1c4dc83050ff9 0x279c2cf81c9042e 0x5242378053002a 0xd7440a84d51022) (w 0x1b4453b87f50dd6 0x169c2f885ef0bda 0x8cc08082e101de 0x67c0e0401592a6))))) (q (q (q (q (w 0x74a029c9730176 0x2044261843d0d92 0x157437c822d00a6 0x4044f285a701de) (w 0x1f0c3c686eb12a6 0x29dc3fa833f1012 0x9840c0817d051e 0x97414987fd009e)) (q (w 0x8cc00a824f015e 0x2a00ac6d105c2 0x23c4148459037a 0xcfc40480151042) (w 0x562c580568017 0x167a029c4590135 0x4042b385a7040e 0x116417086170582))) (q (q (w 0x23e029806f12a6 0x185c047854d0acd 0x1164029806f05c2 0x42a047c65b12a6) (w 0x6a404740af80d6 0x3be30f814c811f 0x3ac0e484130b41 0x18dc18181551562)) (q (w 0x192422f414d8c6a 0x13545088a771076 0x23c36889530202 0x1b8c00b42078a2e) (w 0x167c2a6814d1172 0x18dc1818ab10392 0x40402b85a70dd6 0x192428b8953040e)))) (q (q (q (w 0x10f40b581ae802f 0x1e041c0414d8986 0x81600b8647040a 0x81e3f687b911e9) (w 0x564a980150201 0x254c08085a70409 0x7a60f48ab0840b 0x1bac119814d087d)) (q (w 0x5b20a6c9530202 0x4fc558898f015e 0x115c05886f90216 0x13ac08086eb0466) (w 0x25c0e984d912a6 0x1a24357869f0d96 0x8cc20d86870cda 0xfb4013800b0dd6))) (q (q (w 0x254c17081250202 0x162c36882e104c2 0x8cc4a9810100ae 0x1a7c20d866c812f) (w 0x254c08083ed0016 0x25c22b8099016a 0xb841308125004e 0xc8a04bc6d10466)) (q (w 0x2d611680af8cbe 0x36c149834910cd 0x1782092c251052e 0x534342416d8846) (w 0xfb4014800b09ba 0x25c4a9810103de 0xc8e3688a76849f 0x130c002801503a5))))))))) (q (q (q (q (q (q (q (q (w 0x97422b80d5049e 0x1b2c29486eb0da2 0x157437c81ef0d12 0x254c170810107da) (w 0x8cc00580970052 0x10ec21c866a802b 0x15740e986f90d96 0xa4375895313ca)) (q (w 0x1a4502433f83de 0x27c26180d50216 0xc0c558898f02d6 0x5437c80db0442) (w 0x197c0b383230aba 0x1bac11982510a52 0x2c33686af0d02 0x254c08083ed03de))) (q (q (w 0x242200ac0970052 0x143f284d513ca 0x7a2001c00300d2 0x27c085806b027e) (w 0x1bac11989e503a6 0x1a24365866d0d5e 0xb841f6800b0052 0x25c4a9810103de)) (q (w 0xb2c184810a800b 0x14003816b058e 0x157437c8003049e 0x1a2435786cb002a) (w 0x2c37582330cda 0xfb404b81ef0052 0xe4a9810105c2 0x2274308833f1155)))) (q (q (q (w 0x8b409280af0fca 0xa3c06d830302d6 0x130419182c9035e 0xc27384eb0242) (w 0xb8411982510202 0x25c37586d112a6 0x59c18182088007 0x231c164828f0cbe)) (q (w 0x47427381210982 0x185c11982510582 0x23c37586d105c2 0x1be422b8aca800f) (w 0x6142ae829904ba 0x1a7c3688233060a 0xc003866d0dce 0xb841f681ef0016))) (q (q (w 0x25c01489530202 0x53400286f8802b 0x23c3f682330aba 0x7bc014800b0d0a) (w 0x254c08083ed012e 0x1c00a8ab102d6 0xe00180970dd6 0x23c46e895b06cd)) (q (w 0x814001809702fa 0x2d40b6831a800b 0x1453b8844800f 0x23c102800311ba) (w 0xb405140058da2 0x1acc15f400b8966 0x2e15f849b0016 0x3da00ac897014e))))) (q (q (q (q (w 0x90406140298562 0x1ae1bf846280d3 0x17641f782fd0c4d 0x25e2a685b70b3a) (w 0x203204fc6e91009 0x20a453684f70952 0x2052051c481102a 0x161c04f40a788b2)) (q (w 0x8f425e4025804a 0x2d630281f6813f 0x92208ec2451289 0x1a090c27b0312) (w 0xde2003c22d0cbe 0x49601287f50036 0x201402489bd06bd 0x144026804f0b06))) (q (q (w 0xa3c033806500c6 0x1ff401287f5045a 0x13609287f90526 0x13e27884f70291) (w 0x13c026c04d09d9 0x18e087806080a3 0x19611682b91205 0x142033c0250fea)) (q (w 0x19c1bc40518916 0x17b42a8833280cf 0x4961778212821f 0x201401282670fe9) (w 0x126406e413f8b06 0x20341d080250fea 0x206409f881500a2 0x5262c188050aee)))) (q (q (q (w 0x124402684ef1535 0xf1c1d081491012 0x160c4028051101a 0x1fd42bb88190342) (w 0x4fc40a8067004a 0x940cd87f4809b 0x146414804d1042 0x208401281bd0fe9)) (q (w 0xb44104067809a 0x25e44be413f809a 0x13e043808b009e 0x208401286b30fe9) (w 0x13441084a9009a 0x11642688814810f 0x29a045c04d1042 0x20040478785132a))) (q (q (w 0x202404588110026 0x2094028804d1042 0x6f4043880d027e 0x943fa804d1042) (w 0x23c1e188008027 0x28c02787350606 0x4fc4128629102a 0x1204043880d00a2)) (q (w 0x1fd400987fd03e6 0x12e40268821004a 0x208400987fd03e6 0x4e01287f5009a) (w 0x2084009891d0ff1 0x13644084013809a 0x134410801300de 0x19c404813f104a)))))) (q (q (q (q (q (w 0x9609c87188027 0x7140e381a11245 0x13e01688bc809b 0x2962028c655012d) (w 0x1f7c420406785f6 0x109402888cf0af6 0x1be17e85b7005a 0x189a043c02d150d)) (q (w 0x1954028808700de 0xf5403040518b6e 0x78c0ed8113021a 0x2224249889880df) (w 0x2841344087891a 0x69c14e89330ada 0x9d4067408b847a 0x24a41258631041e))) (q (q (w 0x4c49e865d01a2 0x178410a8636811f 0x2862bb87ec812f 0x1f1a051c49b0f8d) (w 0x15e42bd87d514aa 0x33e14987ce814f 0x4e2086c65b0141 0x4fe31b863513ce)) (q (w 0x286050810d014d 0x12a430a85870f8d 0x1f9c32d818f0faa 0xcf43f940a78142) (w 0x52627087f0821b 0x28a0a6c7d9005a 0x6a40a687e50b0e 0x1dac27b810c8147)))) (q (q (q (w 0xde01b803b08e2 0xe2086c1490fb1 0x43436c8927051e 0x120c0bf872b0c3a) (w 0x13dc01d81a90fb2 0x29c3ee87e50fe6 0xe448e87ca8073 0x191415e8a448073)) (q (w 0x116405187d50072 0xee2c187d48073 0x372051c0390fda 0x28c053c3a1094e) (w 0xe8422382e2821b 0x53605387d48293 0x1f1c0b5c0390881 0x63e2c287c682ff))) (q (q (w 0x4ea0cdc9bb12cd 0xe43f687dd090e 0x1f2c4df80ce8277 0x1f7436d801b045a) (w 0xe43f680a70092 0x1f9c0b587c70fb2 0xe43f6803b0142 0x24f4086813a819f)) (q (w 0x1f6405087e70ec6 0x33e067816b0f8e 0x23ac1e2880301cd 0x1f9a073c3a10546) (w 0x2662086c0a1055a 0x4ee05087e704de 0xe6c09d845113fd 0x2843f381a7021a))))) (q (q (q (q (w 0x5fc01c87ed0076 0x1f7424a814c8077 0x4ee3dd80ce821b 0x2843f3848b0219) (w 0x62086c0390fda 0x434305414d8252 0x5ac3e380390fda 0x6be13380a2821b)) (q (w 0x5ac3e3810d0fca 0x5ae0d7817e821b 0xe43f6848b006d 0x1f940868763127a) (w 0x1cc40c7403782d6 0x1f9426a87e108ee 0x1fb409d87f102d6 0x1f744ed83a10072))) (q (q (w 0x2843f380a3006e 0x11440204037819e 0x1f1c3e78049034e 0x1f9c3e582970526) (w 0x28c01c87ed0142 0x1f1a020c037051e 0xec3e782950036 0x1fb405180370082)) (q (w 0xe0c1a240378072 0x12c406389d9129a 0x1384175883a8073 0xe601c801b106a) (w 0x6c01c836b1085 0x17c4063806a8073 0x1a9201dc2410bee 0x161400d80390556)))) (q (q (q (w 0x12c401d89d88073 0x11ec2a88ace8077 0x129c4bd83a10eae 0x1924371814c8083) (w 0x57407080fa80d7 0x28e2f9897a8143 0x33e0b384a70765 0x3862d2841307f1)) (q (w 0x225207dca671101 0xdc196410d8b06 0x4c340413b8026 0x5ae00988fc829b) (w 0x1520bfc0130d09 0x4c34440558026 0x6be009866c831f 0x74e00980370d19))) (q (q (w 0x7a601b80130d21 0x7be01b801311e5 0x19a20f9c0370cc1 0xdc33241f7806e) (w 0x3601b800c840b 0x82601b80130801 0x1eb206ac01301a9 0x2a12109c013006e)) (q (w 0xdc50242158026 0x83601b820c849f 0x97601b80130e21 0x9a600980371285) (w 0xdca13ac03705e1 0x2213dc0370026 0x48a004c0370026 0x4c37941238026))))))) (q (q (q (q (q (q (w 0x4c0c1429d806e 0x4c5404183806e 0x4e00982068557 0x53201bc037011d) (w 0x764030408f83e6 0x81e567847883b3 0x298c4208ad710d9 0x13c428b88bc857b)) (q (w 0xafe46388b113a2 0x21aa171c9e511b5 0xbc646a88570526 0x352184c5f51471) (w 0x40443940d5824e 0x31409943239096 0x4862fb8120865b 0x11f2076c23d01d9))) (q (q (w 0x1f4075433385fa 0x15dc45c433d8102 0x18dc121859c867f 0xd761c482ce8487) (w 0x13c0de849b00b5 0x1ba4445404f8c12 0x13e02788390b0e 0xd7e41c81bd94fa)) (q (w 0x298444d898110c9 0xf2a1b9c4f309de 0x7121bcc383083e 0x7720e1c1c303f2) (w 0xdfc0e1819f13fe 0xaa41bc80610c9e 0x37c131419f8092 0x67c11180188387)))) (q (q (q (w 0xf220cfc0490552 0x124017839f0842 0x120453887ef038b 0x7143ff41dd91ca) (w 0x122c41d848111ca 0x2b342cf41dd83ba 0x1ce15c807283f3 0x98e2f685f308c1)) (q (w 0x1ca0eec58503b9 0x2b3c07e4073818a 0xac432c40fd8176 0x2c4059808e86f3) (w 0x2ce10b88d68163 0x210a10bc25d0299 0x16a1bfc5fb0d66 0xdfc25c81a901b2))) (q (q (w 0xb4a06cc895152a 0x1ba406c41138226 0x26e22a809a81b3 0x223404d801103ad) (w 0x4627086e908aa 0x1ea204dc1ab0271 0x4203ec08100fa 0x37c07f401188b2)) (q (w 0x2e43ad408182be 0xd4205cc5510a9e 0x2afa06fc34d0baa 0xae451540ff845a) (w 0x13c2c188bc82bf 0x4404488628357 0x21b2008c02d10de 0x22643480110aee))))) (q (q (q (q (w 0x46008858310d9 0x1a20ebc58310c1 0xcfa034c0c30612 0x22f40de8839014e) (w 0x15dc45e40c3809e 0xc2645c81bd809e 0x15dc41c83611171 0x219402788bd0b0a)) (q (w 0x96c4f282311176 0xd462c1888a867f 0x20e21bfc22d01ed 0xa4c4328297000e) (w 0x22da003c04f117a 0x1e44d800709c2 0x22f21c0c3030691 0x70a1c1c04f06a2))) (q (q (w 0x12c4039819f02ba 0x1c432838300e7 0x214414b82931072 0x222a003c04f117a) (w 0x13c45e85830036 0x13c45e8a6f000e 0x67e01c8350800f 0x253449f803b0dc1)) (q (w 0x59c25686751366 0x87e325821e8387 0x2aba1c1c3130729 0x21941e883e700c6) (w 0x22f409a83570032 0x4d60f081db009e 0x641e883e700c5 0x18e0f081db00de)))) (q (q (q (w 0x197c313839d0f79 0x1ef42eb8a4880df 0x1be32f806f0816 0x109c2e083470a71) (w 0x1be32f806f05fa 0x161444582671071 0xe2e02788bd0b06 0xcca1c9c2310d99)) (q (w 0xa1a199c65f14ba 0x222a143c2a5048a 0x1e62061c1ab0186 0x3e41af41ab863a) (w 0x5c428823d063a 0x22fc003860b0eca 0x229c04d81dd0356 0x26e02788bd0716))) (q (q (w 0x26c0d5c07110f1 0x5dc53f81de8137 0xd420bbc0e102aa 0x13c45e81531236) (w 0x200c0d080b282a7 0x149420a8a7f01c2 0x147c2aa801f02a6 0x1b3413440b38716)) (q (w 0x13ec3b189290b7e 0xe2c45b82650c16 0xc14003804f117a 0x276c44541538472) (w 0x13c45e849503ba 0x21420efc38b116e 0x182c3b28005053e 0x8e6147804f117a)))))) (q (q (q (q (q (w 0x10b401081ed0c55 0x13c45e838b0a6e 0xe563e68878863b 0xa3c18e88bf0472) (w 0x27f40d680cd050a 0x77c2aa801f048e 0x54c1ca42398166 0x17e2123c5650b16)) (q (w 0x840c88a5f0bb6 0x16fc4ca84b51152 0xe2c45b85551252 0x1d8c18ec04f117a) (w 0x21e430088bd0c16 0x91c45f804f0f9a 0x2cc0ef823910ca 0x6241bc43959182))) (q (q (w 0xa4c41c885105f6 0x22fc1ca8295852a 0x77c11c8865048e 0x230402788bd0166) (w 0x13c14a88bc8167 0x21940d6856c8473 0xe2440142398472 0x10b401081ed08d6)) (q (w 0x82123c01f0a6e 0xc7443c402192fa 0x91c4328021062a 0x182c3b18929127a) (w 0x23042aa801f0472 0x13c45e838b116e 0x8630080b30606 0x84077c0ef03bd)))) (q (q (q (w 0x294a010c0b30aaa 0xc440f788650462 0x139c272887902d6 0x181442880030836) (w 0x1c1c588b70f56 0x21e40a983728473 0x13ec0f68239062a 0x16fc31786310812)) (q (w 0xd6c3b287631252 0x22fc00380ef0c16 0x230405983030042 0xe2c45b804f117a) (w 0x15542c58455003e 0xf642ed40218aca 0x1554482817902f6 0x6442088a248167))) (q (q (w 0x21e413b8329122e 0x1d943b180170b7e 0x2144003860b0462 0x22f43008605117e) (w 0x26c432838b009e 0x5e01081df0606 0xfe2077c5550ad5 0x155400f84110256)) (q (w 0x5c05980ef03ce 0x155400f81770aaa 0x18f409580e0802f 0x155400f8021002e) (w 0xd443c40178612 0x2504122883910a2 0x13c45e828d0f42 0x8f414240218606))))) (q (q (q (q (w 0x67c45e40358536 0x22d403540b3809e 0x204c09c406b8c92 0x29ba035c64900d6) (w 0x226a070c8650f4e 0x13c45e849103be 0x222a077c38b116e 0x161441c8583014e)) (q (w 0x243c0618a408257 0xda0a9c4ef0716 0x1eac3dd889b003a 0x182c3b182f902a6) (w 0x22f405988510526 0x3bc06188a9009e 0x6f445c890f1182 0x5de155852c803b))) (q (q (w 0x21200ec01d10c9 0x200c2cf887900c6 0xd842db86b10046 0x243c059838b0a9a) (w 0x5e600e81bd1172 0xe240bc87b51175 0x30c4548153049a 0x226a0bcc04f117a)) (q (w 0xa720bcc1790f76 0x25f4107814301e6 0x24f40bc85e90466 0x22dc30587631252) (w 0x22f405988510716 0x23040778153009e 0x22a40de88b9121e 0x3ce00e82710186)))) (q (q (q (w 0xc0c07c826f06a1 0x22dc02788bd12fa 0x5e60de88b90716 0x3e40668a4311d1) (w 0x22e40d383030042 0x5e43c38727037a 0x23a4066835c8043 0x5e60d380f90f42)) (q (w 0x5e418d893706a1 0xa5c41c81a70042 0x30c454801d01e6 0x22dc077890f1182) (w 0x22f405988510716 0x54c0de88b9009e 0xc8415380ea803b 0x16fc11882770322))) (q (q (w 0x122c149860b0ec6 0x22f40598851116e 0x147c04d8865009e 0x6f445c838b08d2) (w 0x11a428f86410c6e 0x18da010c38b003a 0x147c32080210606 0x8600e838b08d2)) (q (w 0xd4204dc84f0271 0x8841af40c3948e 0x195400e81550296 0x149440f8a6e81e7) (w 0x22f41c5865501e6 0x84454809b009e 0x140d5401d803a 0x77428f860b0eca)))))))) (q (q (q (q (q (q (q (w 0x1c45e80b310a2 0x13c1c5801d117e 0x6f445c88bd0256 0x4ec3164021809e) (w 0x1d943b189531252 0xe2c27288b68137 0x2902079c01d117e 0x1d8c494820f0186)) (q (w 0x1443c83171182 0x84077860b0eca 0x22f400381bd1172 0x7445f804f0716) (w 0x162061c0b310a2 0x6140c080cd0332 0x17fc0ac833f02ae 0xff44ba8303061e))) (q (q (w 0x1bd406181ef04d2 0x5fc0c7816b0d86 0x1db439c86d10f56 0x3cc4a984e70b16) (w 0x18c3638619116e 0x16c00b859f026a 0x16743b189290b7e 0xc5c460854d0b4e)) (q (w 0x182c3b2800510f2 0x6f445c802101de 0x13c1c588bd000e 0x2cc428801d117e) (w 0x182c3b289530836 0x6f445c802101de 0x22fc02788bd000e 0x5e00e80b310a2)))) (q (q (q (w 0x16627d806d0c59 0x1d4402c80c30411 0x5c30d82e5031e 0xc5c46084e701e6) (w 0x254c45b87ab0b16 0x1db439c87631252 0x182c3b2800510f2 0x6f445c802101de)) (q (w 0x13c1c588bd000e 0x2cc428801d117e 0x26c27c81ee802f 0x16452880e080b3) (w 0x1443c87631252 0x22ec272803d02d6 0x214400b84e70f56 0x182c3b289530166))) (q (q (w 0x6f445c802101de 0x7445f88bd000e 0x5e1c588b7009e 0x24a400b839301c1) (w 0x1443c87630b7e 0x84077860b0eca 0x22f400381bd1172 0x22fc0598851009e)) (q (w 0xea44604007803a 0x11a003c021000e 0x155403a401787d6 0x86c2fa82d0803b) (w 0x2c46e402183f2 0xf604988808017 0x13e3c381830955 0x1a02dc5f50171))))) (q (q (q (q (w 0x274029406d8a2e 0xb60d4802d01b2 0x8ac089405391c2 0x145c50888da80eb) (w 0xb434a4093805a 0xd0c4a880ea8137 0x1ac324821f0752 0x145c26a8006813b)) (q (w 0x1ffc04e8a4d0167 0x90a04ec21f013a 0x87c2f6890f027e 0x18fc54b85b70c7e) (w 0x27410f80928173 0x2f454540938172 0x27601680a5017e 0x2162052c02d119d))) (q (q (w 0xb445140b9805a 0x2fe01688e2817b 0x224a061c02d1161 0xb446d40d9805a) (w 0x3ae016860681c3 0x2352077c02d10d9 0xb43dc40f3805a 0x4ae01688c68227)) (q (w 0x6e209ac02d1081 0xb44ee4139805a 0x52e01689fa827f 0xdda0a9c02d0671) (w 0xb41be4157805a 0x5ee0168aa082f3 0x3ea009c02d0025 0xb417140fb805a)))) (q (q (q (w 0x67e01682be831f 0xbc20d4c02d0579 0xb40f241ab805a 0x148c0018784805b) (w 0x38c15482888007 0x10344d6838681c7 0x17d422941b988fe 0x133c00341bd92fe)) (q (w 0x253c111800e83bf 0x132c003400f84de 0x69c024800e83cb 0x3e02484b70102) (w 0xf206dc0db0269 0x217400541e7942e 0x8e655980bc8447 0x382121cab501b1))) (q (q (w 0x24c0bc42479406 0x62e31f818a82f3 0x18a126c3b90225 0xabc48a406383c6) (w 0x46e2f6811a83c7 0x1eba134c443064d 0xac40e1426f8c02 0xa1e18d82868387)) (q (w 0x43a015c02b04f5 0x9c058410f8be6 0x2c632f816c804f 0x48a0b6c2930725) (w 0x111400340018002 0x9ee22580068247 0x1a146c2b3000d 0xf7c003429587ae)))))) (q (q (q (q (q (w 0xa7628980068537 0x1a153c3dd000d 0x141c00342b38a0a 0xafe2848006857b) (w 0x1a171c515000d 0x4440034117822e 0x46608c80068223 0x1a178ca4f000d)) (q (w 0x131c00342fb8992 0x1e26680068613 0x1492187c4bf07c1 0x142c1344315897e) (w 0xc5e2fa875a84d3 0x2087c54f021d 0x108c31c4001846a 0xc7c23987710c96))) (q (q (w 0x25c23989768637 0x192c2c4884b0852 0x205a18dc0b90636 0x2e418d882d04ce) (w 0xc7626a88528637 0x216c3dd84d11099 0xc6c429806d063a 0x27fc4a7805a8637)) (q (w 0x15442a7823d053e 0xa7e2bd813480b7 0xc7609584d100d9 0xc7418fc7bb0179) (w 0x15e4052431d82a6 0x50419e82fa8643 0x27b42a8854f0232 0x3cc0618a01014a)))) (q (q (q (w 0x3620a0c2450256 0x164426243278642 0x161c09a43298596 0xb1c08382128673) (w 0x1bc416642cb8596 0xc7e18f8152867f 0x2e41a1c65500cd 0x38a1adc23306a3)) (q (w 0xb1c16d86230be2 0x18842f8891e81c7 0x38a1aec6550606 0x1e1434986eb0322) (w 0x19541ae86330f0e 0x150c0c0829f03a2 0x1a3c14c878e81c7 0x4d41ae86330f0e))) (q (q (w 0x93c372814d0af6 0x10bc06180e3041a 0x44c2d685ab0b4e 0x138c10940e384e2) (w 0x4ac08980c30576 0xa641ae829e8533 0x38c0d987f70e2e 0xb405283430172)) (q (w 0xc7c2d385ab06b6 0x150c2d6831d0016 0x1a2a071c15301e6 0x150c0e88181032e) (w 0x5342af8364832f 0x44c05c8197049e 0x1fdc3c585ad0b56 0x4dc3c3868f060a))))) (q (q (q (q (w 0x38c1a180ef0a86 0xd6c00580a5005a 0x3cc0a9831d063e 0x169c1a140e38b4e) (w 0x64c0b78a1a826f 0x5be07781350352 0x5bc0c9c65511ed 0xc142a181d10302)) (q (w 0x5320b7c0b901de 0x8ec0f982c705be 0x1e1c3c289df0dd6 0x18744d882cc832f) (w 0x93c38985eb0dda 0x7ce0b5814d03de 0x7cc16f866706c9 0x64c09a81a9030a))) (q (q (w 0x65c31985c90b96 0x3bc18285430226 0x35a0cbc16f0172 0x287414881050332) (w 0x1b7c37582df0f1e 0x1a8c360814d0d1e 0x83412787870f0a 0x1fdc3198435085e)) (q (w 0x5bc0cb81cf0b1a 0x3bc18281370172 0x16ac2a181130b4e 0x35e2b2800b0b5a) (w 0xd940c284170269 0x1e1c061814d0d1e 0x1fdc319842f049e 0x161c06c41058226)))) (q (q (q (w 0x3620b7c135026f 0x105c09a8587077e 0x16ac2a18104832f 0x163406b800b0b5a) (w 0xc0c4ac410583a2 0x66632a86210be2 0xe4401341f38b4e 0x19e427182610426)) (q (w 0x10bc28c81850bd6 0x3e406180bf026a 0x195431085f103e6 0x74408283030586) (w 0x150c09581130b4e 0x115400585ad0b56 0x101410940f981ae 0x1fdc3a4891309c6))) (q (q (w 0x2fc21785190e26 0x150c09581130186 0x16ac0cb84550016 0x41607c80d70b5a) (w 0x84c0f7813d0599 0x1c5c27189c302d6 0x10bc38981b30dda 0x172c0cb80c3017e)) (q (w 0x44c07c81050b92 0x16b42d585430256 0x35e06b84550016 0x3e6171829d0031) (w 0xd6c07180d706a1 0x3cc0a9831d063e 0x6041b240d78b4e 0x44c0f7801302d6))))))) (q (q (q (q (q (w 0x40c1e681de8027 0x3ba071c2cd0b36 0xbea082c3050332 0x5ac16f814b0206) (w 0x3cc08981cf03de 0x4f605c827b0582 0xb1c07182df042d 0x44c3768749027a)) (q (w 0x38e05c827b01e6 0x1c4c4ef84350025 0x4e34785430b96 0x343a5870f07d1) (w 0xd9416381810dde 0x10cc21a854305be 0x42c19f874c801b 0x6bc38786af07d2))) (q (q (w 0x10d4219800d00aa 0x7bc0e787130a86 0x38c3478013042a 0x13e41a180b9020a) (w 0x13bc0cf84f309f6 0x44c2d3835b01ae 0x16b42d585430256 0x3cc18e800b02a6)) (q (w 0x654349400d863e 0x4e2a181cd0302 0x4ac247804101b1 0x38e0c9813481af) (w 0x2aea082c0d90b0e 0x104082410b8caa 0x4160a9827b0b4e 0xe2432a8a190c41)))) (q (q (q (w 0x67c05f842f0e46 0x150c2d381050186 0xc7c22a80f302a6 0x414268812a820b) (w 0x15ec0714105863e 0x41405281530b4e 0xd3c51e81f081c7 0xc44168811d0422)) (q (w 0x8c407782a5020b 0x195403382ef0172 0x3401e80e3045e 0xb62006c5a702a6) (w 0xae41c740678232 0x169c137815281c7 0x13fc0e9413d801a 0x16340e7814d0c66))) (q (q (w 0xb241638109020e 0x23e2083c6ed0f0e 0x42638987870b1a 0x426084821f0015) (w 0x42416382db08f9 0x4262f586f10b4e 0xc0c18287990015 0x52c21881088297)) (q (w 0x1fdc27782fa8213 0xb1c50e858d0206 0x1ba0cac5eb0de2 0x30c1598333066a) (w 0x189c16d8195085e 0x1b4310800b0bde 0x169c0bd814b0212 0x4f405e80ef01e6))))) (q (q (q (w 0x3432f80fb007a 0xc2c0e9406f82a6 0x169c177847c81f7 0x1bc02b80e1001a) (w 0x108c15e853880df 0xc6411280ae8213 0xca209ec44d015f 0xaf41658107058a)) (q (w 0x2bc0db84ef07fa 0x1c4c39485f10de2 0x8cc0d986210bd6 0x11f416d82ef007a) (w 0x2e409e80c3085e 0x2c3dd8603017a 0x5ec0c585ab0b5a 0x3cc08985a702a6))) (w 0x1be006865f00de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93090387505635191219912739),(1,4686035996356653801525),(2,229256563482677),(3,115462278168666),(4,465523227511554482182720107717173505802270),(5,17046683768),(6,128657893818477),(7,8523409182483239329961),(8,12214411318),(9,127243390365398614401212451),(10,17047289982),(11,1459212463588810818),(12,13825851550),(13,13490364585),(14,129758144192675),(16,4787230567800429794666843515183266),(17,1144037462735388731),(18,9408879927867479834798),(19,25692477869176789232009237),(20,123707676074160),(21,3136257265096450080786),(22,1053968765165699183),(23,127007419080873),(24,17181958327),(25,116561924366530),(26,104465887043750),(27,68623971448025848174742170976536215556),(28,13490364537),(29,117111478780085),(30,12483231802),(31,127008023044247),(32,127008023134409),(33,134705678049449),(35,11953868503918762827842),(37,12080996517),(38,69822439780765996345008264),(39,8518926508086559967733601773461508),(40,16980467832),(41,16912810108),(42,1842014031989407748),(43,15704498285),(44,65139818576356007310426031131403206660),(45,127008828219573),(48,13691617436),(49,1058457525413044379),(50,13490266278),(51,58639912856328522865852506),(52,8523355140938119159977),(53,2089175),(54,2089050),(55,128657826709613),(56,2089147),(57,117111478739113),(58,7158192487895150117023),(59,959373385405841557),(60,1067480119575486633),(61,4685882870672667492414),(62,127008761176239),(63,8486407597498865926313),(64,8302007711856162234504),(65,129206039650474),(66,139100771770522),(67,963886881912594521),(68,15436529718),(69,9003051542850559189161),(70,11476992165),(71,22972025741072761161400324),(72,819753550150434983),(73,2089195),(74,16443195450),(75,140754602819759),(77,13422755943),(78,76170665509905539972440213),(79,140200014946470),(80,972895729361346708),(81,127008023142601),(82,15436021862),(83,127008023060649),(84,116560783286356),(85,837767947586076827),(86,63475763668198435427893396),(88,15101190320),(89,17113784417),(90,117110270763172),(91,106663500816533),(92,12080578612),(93,117111008805013),(94,14228062292),(95,123159665344601),(96,13020618931),(97,14362280022),(101,1008921229322191048),(103,15101255881),(106,29017540463028522147217412),(107,69823731192479233377771605),(108,13422755912),(109,98967321255976),(110,1040450275608412329),(111,1067457577909420192),(112,16912449656),(113,11342758052),(114,968380583385489559),(115,1040449724912951465),(116,8707903651965998391465),(117,138554908508340),(118,117110606323893),(119,12214796342),(120,129757473218729),(121,15704457322),(123,123707676098736),(124,122609976328282),(125,14352138889383889002526),(126,65289927318515056148496520),(127,140752589389993),(128,1711436585125765173),(130,77379886378342309883732146),(132,1153045213557817434),(133,16980476091),(134,138551887888505),(135,1040456322989596868),(136,102814874558554),(137,983045),(138,1040445325658349719),(139,102815008776282),(140,873801142919979098),(141,8523418196279832281269),(142,102816686727334),(143,99135496268606495168954376),(144,117112149811369),(145,14295916634),(146,139104597401787),(148,17114579119),(149,15033368672),(151,77380550681814691420242096),(152,112162870960277),(154,11275272232),(155,13422755881),(156,7858884998530153046070),(157,7707630123940640769769795095871492),(159,123159665246297),(160,4259774487393926522335482130581558593187676250),(161,115465033918149040544563231),(162,115463853326510728799469599),(163,7010609525906256240800),(164,8523409194030191943849),(166,1747438439814627332),(168,118210990366889),(169,138554169557101),(171,116561655300165),(173,15503810755),(175,1153024870512402589),(180,1040449725450019014),(181,1769956437951479812),(182,115463853326546462927396911),(183,13423149176),(184,819750800968704165),(185,1040444775902650537),(187,58487999441027179325302996615066517508),(188,129208119795838),(189,15704457315),(191,1783467236833591300),(193,8518926508086707586727685281718276),(195,11363464596172608782381),(198,94569275629730),(199,1711506404919828540),(201,16980476073),(205,1040455772226904242),(207,123159664590943),(209,127008090284227),(212,100067639099449),(213,1053942380443287609),(215,1805985234970443780),(216,968391031363494057),(218,127008492937414),(220,69521425950599287219437718),(221,1040455223410761887),(222,127005942538409),(223,55617229322867031479206024),(225,15101239477),(226,127008090169513),(229,12617996333166656790595),(233,213860246470686),(235,109963377582134),(236,1058458074095050908),(238,123159664599129),(239,999914579554418778),(241,918833841128571028),(242,122059347935322),(243,1008916280176746554),(244,217708537167902),(245,1459212463790161989),(246,1144037464950333535),(247,215509513912350),(250,881511234947517659560595226660),(251,1787965338231652356),(252,8707921675162345717927),(253,7010577996310549627037),(257,900819993112813625),(258,1769950939722170372),(259,8191327264458147381410),(260,4259921471596003675862841356181615615899041796),(261,123159329726664),(263,210015244501039),(269,1035932929870848162),(270,1040435979272667305),(271,2089185),(272,140750240424096),(273,1144014372990861369),(276,1720497661725335607),(277,13020651699),(284,954863188640956473),(285,1878054926387961875),(287,118761551593629),(288,13020602547),(289,900819993112412217),(291,1135030265761988697),(292,14295916706),(293,15237582628563058335823),(294,100061464141829),(298,841825826218405933860268695589),(300,1008905280966795316),(302,1751970081485447198),(305,124809067012244),(306,38387859308217061452742711),(307,15101141161),(308,1040455223410860239),(310,9002929941811993804948),(314,1751948089373245444),(317,14430134362),(318,127007418769566),(319,73751227320066710067929236),(320,127008023142558),(321,9408879927317589729449),(323,127007418966199),(325,1058448729051619482),(326,14161297498),(330,129206375243866),(333,129206240960602),(334,122609976598618),(335,11275272295),(336,8633950029289935356063),(339,129206509461594),(341,2804103275731411501060),(342,127006882062505),(345,123710025162842),(346,846776247090708637),(347,12617996333166656823363),(351,123710024704090),(359,38386973837479376612474902),(366,1008898683897028648),(373,1843401),(376,873787398823305306),(377,139101912670395),(378,13691756731),(380,1860056470931300383),(381,122059884806234),(382,16980213949),(387,13624737989),(388,122059885199450),(391,927853687049044059),(394,9371954918370355429467),(395,8523418180336443785364),(397,17114234932),(400,15436021833),(401,114855332398787750544638024),(403,15436677240),(405,9002835366219147919508),(406,959370085461631130),(407,129208120090800),(409,1139540463198126240),(411,229252805451826),(412,11275272265),(413,13423149177),(414,123160269340847),(418,118761551593620),(419,1153051260939116705),(420,15101051049),(426,129755996815529),(427,115463853326546462927396895),(428,767592648161838619138181234743),(432,129208119910569),(435,139651399532665),(436,114856217842503288603115616),(437,2072757),(438,1008921229187940551),(445,140753260781773),(447,123707676098729),(448,15100878911),(449,13825990843),(450,118209782390950),(455,101166412513444),(462,123709957996701),(465,1058449279075770522),(469,1139515171880190122),(470,918838790139035802),(483,14430134434),(487,3320792278522405650501),(497,6789212563826609037448),(507,17181548720),(511,117661368910023),(513,15503581347),(515,520008287764393781459795698734764506284098),(523,127008022913193),(525,208915598319661),(526,1008922873152929883),(533,1153044663735222448),(548,15839535262),(550,123710025162926),(551,29621708125842119395303462),(557,117112082825397),(563,9445696846024066744496),(569,140202833862830),(587,8633950027640399478943),(592,94569275646117),(599,106390158035979637269012512),(602,11437553315291949621286),(605,1153022671958958240),(664,936849889174036616),(666,1067476821644869792),(676,4685954936513512489010),(677,123156577591392),(683,15772475558),(688,129756265259184),(703,127008761110703),(704,4686036004055584063548),(713,140752589668565),(714,1630371791967707210),(715,113262516822174),(721,1062978718233223331),(733,140753260789933),(735,3383607),(737,2072820),(742,4612172441275964235802),(745,129205166956700),(774,1040455772226830494),(786,8438017250203577189429330403844146),(801,15436677241),(806,124806650757285),(809,134152566669469),(825,3449209),(826,123709555318944),(831,140752589619405),(833,116561655308372),(839,3449141),(845,110512731136164),(850,15436415097),(853,138554371817629),(856,139103993348298),(861,117571356758811707972272146),(862,233103042428978),(863,1860040527677186101),(867,1062978720179380399),(872,3416373),(873,4464553466435654320178),(875,846779546229661850),(879,3449143),(880,13423149193),(892,229254751731762),(894,3252549),(896,3187015),(897,11363640236558076231700),(901,3449161),(902,11363757331797856657444),(905,231453774987314),(910,123708548628649),(913,29622150964808873643917362),(915,3449175),(918,15503532195),(920,127006881996969),(924,3514721),(927,3416421),(928,3449189),(931,3416427),(933,3481963),(935,2089143),(939,15503909059),(942,11363757331797856657449),(947,209465085984824),(954,4612231013361833705528),(959,1720444882751512638),(974,15772475590),(977,1387139475112747028),(978,116559507824724),(979,127006143865001),(989,2072789),(990,16980484252),(991,15906726044),(1003,139649252049017),(1023,126458870571104),(1031,1873567271356948535),(1035,109963243364404),(1037,126455917781044),(1038,129208119845033),(1041,15839535273),(1043,4464553466435654311989),(1095,4464593998832300646453),(1128,1135033564967780437),(1132,127008761045161),(1139,127008023158985),(1147,17181802665),(1151,8744319707418108330040),(1152,118211795894453),(1154,1099007517198532786),(1155,15772475463),(1157,3481957),(1163,129206173786275),(1168,1387207645035118597),(1169,103915929772194),(1172,3383679),(1174,3416405),(1175,6936804530264837718152),(1179,127007486189734),(1182,3383639),(1190,13691756725),(1193,3416445),(1195,12550856854),(1199,227064117452862),(1200,1013428674756788372),(1207,8523364145386782736542),(1213,127008761372873),(1214,1720444883154165822),(1215,127008761110697),(1217,140200014946454),(1222,8707921653169563066538),(1224,15503999047),(1243,127008761372879),(1248,127006881923235),(1250,14228742341),(1255,1135019818724311220),(1257,8486511197879192567903),(1258,9372081019710214209631),(1260,117110606307506),(1261,1040453574143418569),(1272,128655343509562),(1274,1693419986855043128),(1279,106664910143639),(1280,14093884488297558581335),(1284,1144028117624897718),(1286,1157529020365422758),(1289,1720444882482815007),(1290,1135024768069632083),(1297,126458065264724),(1298,129208120033446),(1299,129207784546506),(1300,129756131041456),(1302,15101141168),(1315,129208120172745),(1318,138553901154425),(1320,1720444883153903647),(1330,1135030265762709590),(1333,102265856663610),(1337,98967321780276),(1338,1135030265628278842),(1340,14295720117),(1348,1008922878186299481),(1350,1008908583192756275),(1352,138554169589859),(1353,1008922876978372662),(1359,918838790138970266),(1362,4605416964377704398882368157083777097883959324),(1365,1008922878186332232),(1374,9371954898027645567072),(1375,1153045212282880169),(1379,1013413282399461533),(1381,1243039682212888597),(1382,126456052408487),(1383,118210520432791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbf41998427068d 0x3432f85a702a6 0x189c0a9406f80de 0x1bc2d3800d0cbe) (w 0x1be08c82fa801b 0x36a057c0711105 0x1a083c251052e 0x8b42b0413d8222)) (q (w 0x108401780888297 0x8b41f180490a62 0x2260d4828f0092 0x4604480110485) (w 0x1672044c4a30345 0x192447b4153854e 0x2f4088832c8317 0xb6c17084e1007a))) (q (q (w 0x656294819f0b02 0xc141a682f50079 0xbfc0af41978606 0x89c1008abe8333) (w 0x6de13d82fa8367 0x2dc0e6c29b000d 0x4441d18133051a 0x1bfc0238562816f)) (q (w 0x139c21c805504ae 0x1be420d861b09ca 0x11e270873f12a6 0x71a099c3b701b1) (w 0x73e02483e303fe 0xa3c0d4822d0266 0x1ef432a81988267 0xec42384199845a)))) (q (q (q (w 0x1de4139872703a3 0x169c16d861b0b02 0x4cc06c819901c2 0x6a4008822d039e) (w 0x67c0618223051e 0x12bc00981d283e3 0x1efc15581f70356 0x34c068817f029a)) (q (w 0xb941738787032a 0x16044be807b059e 0x44c2d380df0606 0xec4061837106ea) (w 0x8c4111819f03e2 0x38409581330022 0xa3c11681cf01b2 0x4e0d481990172))) (q (q (w 0x4c0ac83b50a59 0x73c099812b01b2 0x67c14781a9045a 0x7bc1c684708027) (w 0x25f4107816b04e6 0x24a417c841b09ce 0x1cd4399872712a6 0x30c0cf80130e6e)) (q (w 0xdd40cc80e10226 0x73c099812b01b2 0x6a400880b9045a 0x11e2009c223051e) (w 0x3e403dc0dd007e 0x29426a810f11b2 0x1274221836f0af2 0x3640cc80e10026))))) (q (q (q (q (w 0x8b40e781570256 0x4ac059828f0352 0x4e0d4819901c2 0x6cc33a823f00c1) (w 0x4c32f8167095a 0x8b40e7836f02ae 0x20a009c28f0352 0x87c19883450432)) (q (w 0x171417a8155018a 0x12b433a859300c2 0xc82041c1670cbe 0x704491817500fa) (w 0x108c10f83310b2e 0x14d429e82f502aa 0x59c0e780d90cea 0x8b407b865f0692))) (q (q (w 0x34629785e080fb 0x11405289070775 0x14e420c83e30af2 0xf4002870901a2) (w 0x38406c86ab05da 0x6cc03e848102ce 0x73c0cc80f70cbe 0x6a405c8013045a)) (q (w 0x1364084407d851e 0x8e403e83010706 0xd2407b81b30106 0x8b40e7865f02ce) (w 0x6a40cc80e1051e 0x1d0412b856280fb 0x1b4111804f0b02 0x1274061819f09aa)))) (q (q (q (w 0x4418184e1017a 0x38405c81130b4e 0x4ac00981a90332 0x20e0bd81ab00fa) (w 0x17e07a805f07c5 0x8b40418221025e 0x20e0d48199051e 0x135427781b7033d)) (q (w 0x4b40cb82db0b02 0x1efc111816302be 0xa3c04180930b72 0x38411685a70022) (w 0x1f409581a90332 0x65c26a81948107 0xa3c2dc87bf02c6 0x47c0f740d18b4e))) (q (q (w 0x814022830b061a 0x95c0c081c70b02 0x10ec2b180df82fa 0x1c4c3a0870b0872) (w 0x3440d5817b009e 0x2f424e80c3033e 0x20c324822309c2 0x2e411881130b4e)) (q (w 0x8b40e780d90022 0x6a40cc80e1051e 0x20e03e812b0026 0x158c15b843b01bd) (w 0x1d0438587270e26 0x30c0cf813f009e 0x3641188113051e 0x2ec05040d18256)))))) (q (q (q (q (q (w 0x6941d2896f0143 0x2940e080dd0342 0x37e2b1857902fa 0x18bc185830d0411) (w 0x106c27284e70a56 0x1ce43bd81830c5a 0x1d1448587411252 0x5ec06880df0e7a)) (q (w 0x44c2d380110356 0x8b40e780d90172 0x4ac00980e1051e 0x66403e82230106) (w 0xc1c1a240138352 0x13bc27981ed0612 0xf426a80b681bf 0x37c2c082db05c2))) (q (q (w 0x1efc0b180c5032e 0x169c00880130b72 0x2e4147822d039e 0x88c041812b01c2) (w 0x4e0d4819900fa 0x4c041c4e10471 0x4ac0d4819901c2 0x1f409580b300fa)) (q (w 0x80c0d4819901c2 0x6a4147822d039e 0x44149881a8027 0xbe0a5802e80fb) (w 0x6a403e80130406 0x2de2a6815280fb 0x6403ac2f500e9 0xa9c14d82950706)))) (q (q (q (w 0x1b1c2a6801d0b3a 0xf1c0448206803b 0xe0a044c4a3089a 0xa542ce40c5854e) (w 0x3d656681be81bf 0x6e2023c0470f09 0x1456787850452 0x263401e84d50536)) (q (w 0x203a07bc3c70b42 0x6c4041410f800a 0x43c01e82d50232 0x248c07b802d09aa) (w 0x192432a822301c2 0x1774566819d0436 0x23dc095807f0d36 0x44067802f00ca))) (q (q (w 0x8b403e80b90026 0x29404d80838352 0xd540f240cf80fa 0x13542c0810309de) (w 0x195407082e10b9a 0x23dc182812b0172 0x88c0418011007a 0x4c411807d001a)) (q (w 0x17c1b640f78352 0x177414081b500f6 0xc5408c82d280bf 0x8ac02f840f04fa) (w 0x17743ab834b0682 0x208c116815d11ee 0x248c0d2838e80bf 0xe0c13e8019069a))))) (q (q (q (q (w 0xe9c0b44103845a 0x40c39682a0823f 0x17743ab811f0706 0x33c07b805f045a) (w 0xa3c0d480130106 0xcbc1b685dc80bf 0x8b441180cf8f3a 0x2b3402581c081ef)) (q (w 0x1774116820b0b42 0x154c2ce404b845a 0x3dc19341038536 0x6a403e801300be) (w 0x6a4009818b0106 0x88c27e800280bf 0x4c00880b90316 0x1f402f80c30352))) (q (q (w 0x47e26a812a8107 0x47c1a480b10705 0x20c01e81a9045a 0x64c070408380fa) (w 0x1f40d480130106 0x273c08483828107 0x4c411411f8cbe 0xd542ce412d8352)) (q (w 0x4c0d4817b025f 0x3ca099c53f00fa 0x29456685490b3e 0x179429f802f00ca) (w 0x8c400981a90266 0x1b411180110172 0x17c096819f0106 0x1594025413380fa)))) (q (q (q (w 0x4b400981a9051e 0x12c07b80a48097 0x12e03e80130352 0xb94173873902ed) (w 0x34c4be85810f12 0x3441ba81d104e6 0x13c0cf80d90e4e 0x1064061812b0226)) (q (w 0x2e40c985dd01c2 0x12c0d5800d045a 0x88c00980110352 0x17c096808300da) (w 0x24ba025c07d0266 0x1ce417a852d02b2 0x18b40878789007a 0x14b40028734809f))) (q (q (w 0x51c4c68159007a 0xb40fc864d1246 0x106421280e1009e 0x2b340ce821b0caa) (w 0x1fc34d88f70bba 0x12c024802f00ca 0x2e40098011051e 0x1b411181a9045a)) (q (w 0x4b40cf812b0106 0x2802025c07d00be 0x840d5800d008e 0x7f40708003007a) (w 0x3d4052819d0caa 0x1fc34d88f707c6 0x4fc024802f00ca 0x67c099804b0912))))))) (q (q (q (q (q (q (w 0x1b4111812d0256 0x8b402f80c30106 0x1f408980b90462 0xa3c0d480110026) (w 0x40c2e981188023 0x53c05540138222 0xc3a010c0070612 0x7c2e9891700ba)) (q (w 0x6b41528284808f 0x7e00f822b0622 0x19d2025c2a70611 0x2402027c167095a) (w 0x160c446405d8886 0xa54009800680bf 0x1be146806e80fb 0x522041c2bf0031))) (q (q (w 0x2ae1d08731089a 0x15ac306839b092d 0x2ac44340d18afe 0x34e2c28583106a) (w 0x158a07ac54f08cd 0x1cfc49686f904aa 0x4ce1268794825b 0x6403082a70279)) (q (w 0xb5c146832503b6 0x91417983a305a6 0x168c146413d8516 0x4c09e829500fa) (w 0x29c3d2413d8b6e 0x9e0138702828f 0xd6427783ff0611 0x134443a414984ca)))) (q (q (q (w 0xbec08b80188297 0x294401b404b8096 0x12a01bc42f1252 0xeaa025c27b01f2) (w 0x44454f41178622 0x158c0be80e2829f 0x1af4227890b0322 0x5560cc819282a7)) (q (w 0x362082c2ef0209 0x15ec2c380a50336 0x17c42f68155026a 0xa9408241598b86) (w 0x8c04a4105848a 0x55409e85c302bb 0x8c0a5413d8126 0x52e0aa8abd02aa))) (q (q (w 0x49403185ed0d61 0x52c0428245022e 0x18e3dd8093027a 0xc40aa802314d5) (w 0x18c08281590caa 0x152a018c36b0caa 0x554352406382aa 0x55426887a4810b)) (q (w 0x16dc085406380c6 0xb4c08887bc820b 0xbbc2e185f10216 0x42c4db83828217) (w 0x17b40118095010a 0x554031806d0b86 0x20b44478836810b 0x5542c2883f105e))))) (q (q (q (q (w 0x5543d28031010a 0x214082815c810b 0x554031806d0b86 0x264439140638f76) (w 0x216061819f085e 0x161c04ac97b01b1 0x2942e185ed010a 0x55409a817b0af6)) (q (w 0x2e401880ef0462 0x18c0288063017a 0x29405180d68063 0x2fc0aa81350af6) (w 0x2f4018848f01b2 0xc63dd80630256 0xc2028c0391511 0x254052403186d6))) (q (q (w 0xcea031c57b0b0e 0xc40aa808585d6 0x28e17580d8812b 0x4d401880d78b0e) (w 0x6f2018c09502aa 0x42404140958546 0x8940308165073a 0x10a4516837b0b76)) (q (w 0x1e92030c65f0a9a 0x1d9400288750152 0x2a6018810c8107 0x13a43d18433011d) (w 0x8c4368823b0df2 0x3641b08338811f 0x160c175884a820b 0x6ec14080408213)))) (q (q (q (w 0x45e01880528217 0x209c43782a9001d 0xc408b810d0062 0x4404a8106801f) (w 0x22cc548800e824b 0xdfa007c0310212 0x15c3ba82db0572 0x3e00782eb0676)) (q (w 0x4f6159827b08f1 0xc408b80a70219 0xfc26c813c8297 0x128c042803f81ba) (w 0x424092800f0296 0x16140e28836801f 0x4262438481010e 0x22542c2803f1065))) (q (q (w 0x120424981090216 0x2412007c031001e 0xe6c0d680c1051a 0x3062a6856b0aae) (w 0x216c26c8061102d 0xca084c00f0062 0xf2c1cd89c5144e 0x10a408b80490e3a)) (q (w 0x434007854d096e 0x136403040338062 0x23fa030c033001e 0xcec07f88f705b6) (w 0xcc08481250cbe 0x1cb4044403380c2 0x99c41b4061903a 0xcc24380870b0a)))))) (q (q (q (q (q (w 0x1842c288328113 0xcc24980890216 0x20c305400f801e 0x229442681250067) (w 0x20d2030c031001e 0x21c2408585038a 0x3c0698061001e 0x25c2398532801f)) (q (w 0x18632384b70852 0x20e00289f10df1 0x65c17a81530079 0xae41a480ff023e) (w 0x136432f8167045a 0x4d404a80ef0462 0x3841758157026e 0x30c217800b0172))) (q (q (w 0x3c0bd800d017a 0x25419c40898062 0x22400882eb01b2 0x13640604089801e) (w 0x6441c48a24812f 0x1b7438482770776 0x106401e8045000a 0x65c2f08383009a)) (q (w 0xd2407f837b0162 0x197c0b3822d0572 0xc405c823101c2 0x440778137026a) (w 0xbac06c8157020a 0x116007800b0112 0x30c02284850145 0x5ba022c00f017a)))) (q (q (q (w 0x114251803f0216 0xc400780bd01c2 0xfc26c806c807f 0xc400780e1017a) (w 0xfe0188a4c801f 0x190c00782670d49 0x1efc0094045801e 0xae40e740138222)) (q (w 0x226078804d845a 0x294051c57b026a 0x29404d8045001e 0x216a007c045001e) (w 0xb72022c03104b2 0x2c601880530b0a 0xc444187a710dd 0x2a4c04b80568183))) (q (q (w 0x106c275802b025a 0x8d411b80b10182 0x179c2f482330462 0x1d944a9804501d6) (w 0xae018800f0c16 0x9e2a284e9004d 0x2204bc00f0161 0x83c01b824b0286)) (q (w 0x24a44ea8a151166 0x237c3058763127a 0xebc05380311192 0x1d9436889210aca) (w 0xac04b800f0c16 0xc43698a648013 0x9e2a38026806f 0x39c5498457011d))))) (q (q (q (q (w 0x106c01386f9006e 0x248404b800909d6 0x1d944a986d10056 0x2600780450c16) (w 0x23da013c4d11519 0x1614421802b809a 0xac41d40378062 0x20c3b2858513ea)) (q (w 0x1c42188027006e 0x2403680930c92 0x152a004c00f008a 0x2405f8491014e) (w 0x15dc4684009801e 0x2600780090062 0xc445280331099 0x51c05f40278012))) (q (q (w 0x3c00480271446 0x6f427087fe8013 0x1140088107051e 0x6f401f8009001e) (w 0xa3c0088045020e 0x288a013c00f0012 0x9c4268107037a 0x26004828f0022)) (q (w 0x17a013c031021a 0x3c004802709c2 0x17842078634804f 0xce324822d0856) (w 0x2601380090d05 0xba013c27b0081 0x1384095402f809a 0x2f401880e1006f)))) (q (q (q (w 0x212a004c009001e 0x3e5398583005e 0xcec17584d51075 0xfe01880530b0a) (w 0x19cc30588e703b9 0xbc44a40458ef2 0xc401f804d8b06 0x20e2d3882280a7)) (q (w 0x59441187bf1121 0xe0c316835304ba 0xd5c0f783fd09fe 0x21840b5814d02da) (w 0xb6c133879f0646 0x197c041861b09b6 0x23e26e8095045a 0x1d8c2df89290b06))) (q (q (w 0x25e3b289530836 0x29e2d380cf00ad 0x160c26a802f1119 0x14c007803f012e) (w 0x11340728478812f 0x1e7440e872d12de 0xb6c07f40b18346 0x1dfa060c65f0c36)) (q (w 0x24a413388890702 0x23a067c0c10ee6 0x23e2df89290836 0x23c4a983810c49) (w 0x110c04a88610462 0x1712047c0090156 0x641fb821d03aa 0xe0c1a981610892)))))))) (q (q (q (q (q (q (q (w 0x1dcc30d832305b6 0x2ac13480b1011e 0x197c04180cf0886 0xc42408009045a) (w 0xc52047c60b0b06 0x10541d2872d0142 0x120415c807b01ba 0x2404781dd0886)) (q (w 0x182c029803f001e 0x99c00a4053812e 0x237c26a88ca802b 0xfc02980150062) (w 0x15c00e8a6a802b 0x72c00b403f8b4e 0x3540bf84f70dfa 0x1be200bc12707d6))) (q (q (w 0x6042ad825304ea 0x17942a2840680a7 0x53438080530ac6 0x20dc41d801709ca) (w 0x24a439f85850f22 0x49c20d8763127a 0x182c3b289530c36 0x45c01f858303ba)) (q (w 0x3c2b2800908aa 0x5e0428023002a 0x1efc18981e1029d 0xfe00e804b0b72) (w 0x48c00b80410675 0x15a00bc009002a 0x43200ec5a7003a 0x257a020c03104ce)))) (q (q (q (w 0xd242c987730606 0x24041865f0182 0xc402640418082 0xe8439880f88097) (w 0x12c00b404d93b6 0x177401780ca8097 0x169c02b832f016e 0xbc02f4083845a)) (q (w 0x5b410440858082 0x139401781d714a2 0x20c30d82e7010a 0x24a42df87390836) (w 0x1d943b1876d12a6 0x1040ee860b0266 0xfc4484083812a 0x5ac02c85830646))) (q (q (w 0x8c4528816d1242 0x106c27284e703ae 0x254c36889290b7e 0x13404a87650ec6) (w 0x248c36b403f8012 0x79c07185f50232 0xc0d288d90806 0x37427780f9074a)) (q (w 0x160c240886100f6 0x29c02f803f0c16 0x8b404a8083009a 0x12c02080090246) (w 0x3e00b8015001e 0x3c1b3802f0fae 0x160c0308894801f 0x1afc05740158062))))) (q (q (q (q (w 0x91c21b860b0ec6 0x160c44a82831166 0x24c5488117002a 0x3c18d806d0012) (w 0x87c00740158062 0x13540388368802f 0xbe036809300ae 0x2400b833b008a)) (q (w 0x236201fc015001e 0x1d5c01280bb04c6 0x19cc305848103ba 0xbc39687790492) (w 0xfc00b800f0012 0x644071400f802a 0x5e00786a4802b 0x96018800f1499))) (q (q (w 0x5c00780890c85 0x3fc02782f4802f 0x50c552402f8cbe 0x9d201fc93d1252) (w 0x83c0a6803f0002 0x24a427384e50836 0x1d943b189530da2 0x274c0ee88ad0c16)) (q (w 0x3f2000c7b31186 0x6c4024807f033a 0x12640a882b900ca 0x1a94321803f845a) (w 0x115442a88d30002 0x9400b800f0012 0x5e15381de8003 0x2012c5b900f9)))) (q (q (q (w 0x192401540018aee 0x3c00086a50c86 0xb4c0e6822a8003 0x3e012801305ea) (w 0x4c00780c5000d 0xa7400b40078246 0x110c00780130706 0x4e01880e0801f)) (q (w 0x63a00bc03114e9 0xc404e40258062 0xc611680a68057 0x1ba020c7bf06a9) (w 0x68407c830902b6 0x61409a80e3034a 0x12d2022c44302fa 0x1436e810f0ad2))) (q (q (w 0x36401f81348093 0xfe2b285790af6 0x291c03180310269 0xc6009800d0a9a) (w 0x25407780150969 0x1c343ae817d026a 0x1b7408087790d1e 0x405c8013000a)) (q (w 0xcbc03a896e802b 0x11c09a822d103a 0x26dc03187570706 0x3e2a6879d001e) (w 0x18b431784f901f5 0x1aea023ca510276 0x158c12f8099066e 0x1e143a0868f0e26)))))) (q (q (q (q (q (w 0x53402280470f0e 0x115420d84e509ce 0x8c423480130226 0x4641f283ac808b) (w 0x1d5c396814d0456 0x18c4316830304ba 0x74c185862e808f 0x53427c804b84ba)) (q (w 0x139c0094047808e 0x11c1728186809b 0x24a40a284e5009a 0x1de43b9868f0dbe) (w 0x8c40098113008a 0x4c04a80ef09aa 0x3c0bd80f30172 0x2c0188015007a))) (q (q (w 0x2401f80a50256 0x239c06c400f8002 0x29400781350b0e 0x3e0008009007e) (w 0x3ba003c4d5000d 0x4c0018023012a 0x72001c00b0172 0x3ba00ac01309aa)) (q (w 0x2c009804900e6 0x15ec09a857901b2 0x1be4565825e803b 0x4a018c0ef0462) (w 0x7401e812b000e 0x14c37f81f4803b 0x106c2ca814d00aa 0x1d044a98747004a)))) (q (q (q (w 0x1e1c3c284e509ce 0x34079802d1402 0x2942a08579003a 0x4ac009811308aa) (w 0x36200ec0c30016 0x4d42f6858701a2 0x3bc04a8141003e 0x135409d81231426)) (q (w 0x3cc31883030226 0xc01e80b9000e 0x24009812b0186 0xb6005819f0c5a) (w 0x16642a781c900cd 0x135412283cf01a2 0x161c00f856301b2 0x115404a8135030a))) (q (q (w 0xf405c80130012 0x7e181817b01e6 0x1e8c12d82e71595 0x10ec34c81f70302) (w 0x1c4c02581e90872 0x7c07782311426 0x1dec3a0868f0e96 0x18b42e4802d0ef2)) (q (w 0x44c22a8631041e 0x54003817b01e6 0x2e400e8003007a 0x2c007819f0186) (w 0x400480130256 0x7240f58598803f 0x91409a82d10b0e 0x2422a80950622))))) (q (q (q (q (w 0x1a7c02985630062 0x1540d7814d0dfe 0x106c27284e705b6 0x1a3c4a98747004a) (w 0x7c3c387850e82 0x5400380f302f6 0x115400e8003007a 0x2e400981130012)) (q (w 0x3c061819f0256 0x4ac00980b30002 0x4c44b040078002 0x38c256804f157e) (w 0x9dc13c8191019a 0x4c00283050dba 0x1c0048231045a 0x362002c0010172))) (q (q (w 0x29400385790146 0x35c09a400f8002 0x1c32f8004802b 0x16000809501de) (w 0x54002802f0079 0x2c00380010012 0x1a000c00f0002 0x2a22000c001043e)) (q (w 0x190a002c0bf004e 0x41c008800900e6 0x36a003c81b0002 0x400880730af6) (w 0x1c052809b0012 0x153c0cd833a800f 0x4744ab81ad13fe 0xa3c0118849048a)))) (q (q (q (w 0x1c0088095020e 0x254083831b0002 0x3e00380010022 0xa1c08e811512ad) (w 0x2409c8003007a 0x440958271051e 0x3c0058001000e 0xe00080110e9e)) (q (w 0x20400c84230a79 0x12ec17584ad0dc2 0x197c14781670012 0x440038003012a) (w 0x135420e40018002 0x1e02e80008007 0x1a94000801b0c85 0x31c13f832a8013))) (q (q (w 0x27c4c180010c0a 0x8f402d819a801f 0xe400040118002 0x4021808a8033) (w 0x7e2a680de803b 0x2b40ef802b0081 0x25bc12080e505e2 0x1cb43ce875701f2)) (q (w 0x413d854d11b2 0x8e00c80090676 0x42a68079025d 0x3240ec8076804b) (w 0x40c046824104da 0x18142a6801f0b3e 0x194c3df401f8002 0x43028025003e))))))) (q (q (q (q (q (w 0x5c1468148804f 0xad401481891526 0x1d8c2df822d0012 0x400c80870c16) (w 0xcbc4a680f70f7e 0x15341b0822d02f2 0x8c00c8009004e 0x5e00c833b0002)) (q (w 0x6400480250675 0x6407b833a8047 0x2b1c00140258012 0x2534011833b0002) (w 0x6401285b90f7e 0x15aa00bc001002e 0x2764232824106c6 0x186c16d811b018e))) (q (q (w 0x181400b80570012 0x8e00082af0246 0x9600081c303b9 0x1c01287670045) (w 0x11941838020800f 0x1814063865313b2 0xcea010c0010246 0x1e00380238032)) (q (w 0x1c26a882300bd 0x4004801900f2 0x1ea003c0190676 0x9ec24080050566) (w 0x962c18aaa800b 0x9e3ba82db06fe 0x5c02b8019000a 0x400482af000e)))) (q (q (q (w 0x140438026800b 0x1c00b80570032 0x19fa002c001055e 0x1dd424080510cbe) (w 0xdfc00082db129a 0x140018001055e 0xcec003801700ae 0x1e40c540038032)) (q (w 0x87c01940058002 0x5e20b80e8800f 0xe00180190151 0x9e000827b1201) (w 0x5e0008079002d 0x105c014c0110675 0x24dc00b402b8012 0x5e00081a702e6))) (q (q (w 0x7449b8a0d01e9 0x25fc1168173055a 0xa4000823d034e 0xcea00ec0090056) (w 0x28a403440298072 0xae000822d00f2 0xb600083f508b5 0x32c0b18a0903f5)) (q (w 0x484063802d03c6 0x1e4016c5dd0002 0x740048019045a 0x9405440098002) (w 0x2532004c0190012 0x197c116837f07ee 0xa3c00480198002 0x1c00080290006))))) (q (q (q (q (w 0x2001c0010036 0xc0144007801e 0x6c01240038002 0xba4158837f14f2) (w 0x6c05480010006 0x2001c0230002 0xac400040098c0a 0x7617b8000801f)) (q (w 0x2011c26b0001 0x31c0004025847a 0xbe1c280008053 0x2018c32b0001) (w 0xc5c000403394f2 0x6e00d80008073 0x201fc0790001 0x3b40004041816a))) (q (q (w 0xee01d80008087 0x2022c1c30001 0x6b40c64001806a 0xbe020802f082e) (w 0x26a009c0030025 0xa7c00180a50036 0x4a200dc003014a 0x3341674035867a)) (q (w 0x30c09f83890606 0x270400082890016 0x742508007005e 0x10400b80110062) (w 0x2400d80250086 0x114095800f0052 0x8b401640018006 0xfc02280330056)))) (q (q (w 0x32003c0010036 0xc00d85a7003e 0xb6c01d8020801b 0x34013819f0b02) (w 0xf40058305008a 0x1c00080ef0066 0x4ac26a80030026 0x1e0018013008a)) (q (w 0x15b404881710045 0x140358039006a 0x1140078001000e 0x601480090036) (w 0x4c00080370179 0x6400a40018006 0x18001001e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454326 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1103 70),(R u7 Z1967 7),(R u121 Z2978 121)⟩,⟨⟨(R u71 Z313 71),Z4087,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1359,Z2223,Z3372⟩,⟨(R u76 Z579 76),Z1532,Z2399,Z3642⟩,⟨(R u50 Z854 50),Z1724,(R u52 Z2657 52),Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z1194 96),(R u120 Z2043 120),(R (R Z3205 u110 110) u125 125)⟩,⟨⟨(R u65 Z396 65),Z4118,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1405,Z2255,Z3422⟩,⟨(R u46 (R u6 Z642 6) 46),(R u96 Z1570 96),Z2430,Z3713⟩,⟨Z928,Z1780,(R (R Z2750 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1251 121),Z2086,(R u96 Z3294 96)⟩,⟨⟨Z457,Z4139,Z457,Z457⟩,Z1428,(R u46 Z2280 46),Z3500⟩,⟨(R u7 Z701 7),(R u96 Z1623 96),(R u57 (R u50 Z2490 50) 57),Z3778⟩,⟨(R Z999 u116 116),Z1836,(R u120 Z2793 120),Z3938⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4065,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1294 u58 58),(R Z2166 u110 110),Z3317⟩,⟨(R u76 Z507 76),Z1488,(R u46 Z2341 46),Z3577⟩,⟨(R u96 Z775 96),(R u1 Z1655 1),(R u52 (R u50 Z2557 50) 52),Z3854⟩,⟨Z1045,(R Z1900 u69 69),(R u120 (R (R Z2910 u116 116) u119 119) 120),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3993,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1124 7),(R u7 Z1978 7),Z3052⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4103,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1372 u123 123),Z2228,Z3378⟩,⟨Z596,Z1550,Z2412,Z3653⟩,⟨Z873,Z1746,(R u52 Z2667 52),Z3885⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4013,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u120 Z1202 120),(R u120 Z2054 120),Z3211⟩,⟨⟨(R u65 Z405 65),Z4123,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u76 Z1409 76),(R u76 Z2259 76),Z3441⟩,⟨(R u70 Z661 70),Z1575,Z2435,Z3722⟩,⟨Z935,Z1794,(R u50 Z2758 50),Z3920⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4049,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1258 121),(R u121 Z2100 121),(R u120 (R u96 Z3299 96) 120)⟩,⟨⟨Z466,Z4145,Z466,Z466⟩,(R Z1451 u61 61),(R (R Z2325 u110 110) u125 125),Z3521⟩,⟨(R u71 Z720 71),(R u96 Z1628 96),(R u57 Z2499 57),Z3805⟩,⟨Z1004,(R Z1850 u116 116),Z2820,Z3946⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4071,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1318,Z2170,Z3321⟩,⟨Z519,(R u96 Z1508 96),(R u46 Z2346 46),Z3589⟩,⟨Z792,(R u65 Z1679 65),(R u52 Z2601 52),Z3861⟩,⟨(R u6 Z1063 6),(R u6 Z1915 6),(R u57 Z2928 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1139 71),(R u71 Z1997 71),(R Z3101 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4108,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1377,Z2235,Z3385⟩,⟨Z616,(R u96 Z1561 96),Z2418,Z3696⟩,⟨Z898,Z1757,Z2710,Z3905⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4034,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1220 57),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z431,Z4129,Z431,Z431⟩,(R u96 (R u76 Z1413 76) 96),(R u76 Z2264 76),Z3469⟩,⟨(R u70 Z676 70),Z1586,Z2470,Z3756⟩,⟨Z945,(R u52 Z1802 52),Z2762,Z3924⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4054,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1269,(R u121 Z2107 121),(R u96 Z3303 96)⟩,⟨⟨Z490,Z4156,Z490,Z490⟩,(R Z1476 u125 125),(R u46 Z2330 46),Z3564⟩,⟨(R u71 Z729 71),(R u96 Z1636 96),(R u121 Z2529 121),Z3824⟩,⟨Z1022,Z1881,(R Z2829 u56 56),Z3950⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4076,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1322,(R Z2195 u59 59),Z3331⟩,⟨(R u76 Z560 76),Z1514,Z2383,Z3596⟩,⟨(R u65 Z821 65),(R u50 Z1696 50),(R (R Z2644 u116 116) u123 123),Z3868⟩,⟨(R u70 Z1086 70),(R u70 Z1938 70),(R u121 Z2934 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1150 71),Z2011,(R u46 Z3178 46)⟩,⟨⟨(R u1 Z377 1),Z4113,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1400 u12 12) u32 32),Z2251,Z3412⟩,⟨Z625,(R u96 Z1565 96),Z2424,Z3707⟩,⟨Z921,Z1774,(R Z2725 u61 61),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4039,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1229 57),(R u57 Z2078 57),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u76 Z450 76),Z4134,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u96 (R u76 Z1418 76) 96),(R u76 Z2268 76),Z3473⟩,⟨(R u7 Z694 7),(R u96 Z1618 96),(R Z2485 u110 110),Z3762⟩,⟨Z972,(R u52 Z1819 52),(R u120 Z2782 120),Z3933⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4060,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1281,Z2126,(R u120 Z3307 120)⟩,⟨⟨(R u76 Z501 76),Z4161,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1480 u125 125),(R u46 Z2335 46),Z3570⟩,⟨Z739,(R u1 Z1644 1),(R u52 (R u50 Z2544 50) 52),Z3837⟩,⟨Z1037,Z1889,(R u120 (R (R Z2906 u116 116) u119 119) 120),Z3957⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4081,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1345 u59 59),(R Z2219 u123 123),Z3339⟩,⟨(R u76 Z575 76),(R u96 Z1519 96),Z2390,Z3620⟩,⟨(R u65 Z832 65),(R u50 Z1710 50),(R u52 (R u50 Z2650 50) 52),Z3876⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),(R (R (R u121 Z2945 121) u123 123) u125 125),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1105,(R u7 Z1968 7),(R u121 Z2979 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4088,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1365,Z2224,Z3373⟩,⟨Z580,Z1534,Z2401,Z3644⟩,⟨Z856,Z1730,(R u52 (R u50 Z2661 50) 52),Z3881⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,(R u120 Z1196 120),(R u120 Z2045 120),(R Z3206 u125 125)⟩,⟨⟨(R u65 Z399 65),Z4120,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1406 96),(R u76 Z2256 76),Z3424⟩,⟨(R u6 Z650 6),Z1571,Z2431,Z3716⟩,⟨Z929,Z1784,(R Z2751 u125 125),Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4046,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1252 121),(R u121 Z2093 121),(R u120 Z3295 120)⟩,⟨⟨(R u76 Z459 76),Z4141,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1430,(R u46 Z2283 46),Z3501⟩,⟨(R u7 Z703 7),(R u96 Z1624 96),(R u57 (R u50 Z2493 50) 57),Z3780⟩,⟨(R Z1001 u116 116),(R Z1846 u116 116),(R u120 Z2794 120),Z3939⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4066,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1312,Z2167,Z3318⟩,⟨(R u76 Z510 76),Z1490,(R u46 Z2342 46),Z3579⟩,⟨(R u96 (R u76 Z777 76) 96),(R u65 Z1670 65),(R (R u50 Z2566 50) u58 58),Z3858⟩,⟨Z1048,(R Z1901 u69 69),(R u120 (R Z2911 u116 116) 120),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3994,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1126 7),(R u71 Z1988 71),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4104,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1373 u123 123),Z2229,Z3380⟩,⟨(R Z602 u5 5),Z1552,Z2413,Z3654⟩,⟨Z882,Z1748,Z2700,Z3886⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4014,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u120 (R u96 Z1204 96) 120),Z2059,Z3231⟩,⟨⟨(R u65 Z411 65),Z4124,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1410,Z2261,Z3443⟩,⟨(R u70 Z664 70),Z1576,(R u46 Z2436 46),Z3724⟩,⟨Z937,Z1795,(R u50 Z2759 50),Z3921⟩⟩,⟨⟨⟨Z190,Z4051,Z190,Z190⟩,(R u121 Z1260 121),(R u121 Z2102 121),(R u96 Z3300 96)⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,(R Z1453 u61 61),(R (R Z2326 u110 110) u125 125),Z3524⟩,⟨(R u71 Z721 71),(R u96 Z1629 96),(R u57 Z2505 57),Z3806⟩,⟨Z1009,(R Z1851 u116 116),Z2821,Z3947⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4072,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1319,(R Z2191 u59 59),Z3325⟩,⟨Z526,(R u96 Z1509 96),(R u46 Z2348 46),Z3591⟩,⟨(R u1 Z798 1),(R u65 Z1682 65),(R (R (R Z2641 u116 116) u119 119) u123 123),Z3862⟩,⟨(R u6 Z1067 6),(R u46 (R u6 Z1923 6) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1142 71),(R u71 Z1999 71),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4110,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1379,Z2237,Z3386⟩,⟨Z618,(R u96 Z1562 96),Z2419,Z3697⟩,⟨Z900,Z1763,Z2713,Z3906⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4036,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1223 57),(R u57 Z2072 57),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z440,Z4130,Z440,Z440⟩,(R u96 Z1414 96),(R u76 Z2265 76),Z3470⟩,⟨(R Z682 u110 110),(R u96 Z1615 96),(R Z2482 u110 110),Z3758⟩,⟨Z947,(R u52 Z1805 52),(R u50 Z2770 50),Z3927⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4055,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1274,(R u121 Z2109 121),(R u120 Z3304 120)⟩,⟨⟨Z493,Z4157,Z493,Z493⟩,(R Z1477 u125 125),(R u46 Z2331 46),Z3566⟩,⟨(R u71 Z730 71),(R u96 Z1637 96),(R u121 Z2531 121),Z3830⟩,⟨(R Z1027 u5 5),Z1883,(R u120 Z2899 120),Z3951⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4078,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1328,Z2211,Z3333⟩,⟨(R u76 Z569 76),Z1516,Z2385,Z3610⟩,⟨(R u65 Z824 65),(R u50 Z1701 50),(R (R (R Z2645 u116 116) u119 119) u123 123),Z3873⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),(R u121 Z2942 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),Z2016,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4114,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1402 96),Z2252,Z3413⟩,⟨(R Z627 u69 69),(R u96 Z1566 96),Z2425,Z3708⟩,⟨Z924,Z1775,(R Z2726 u61 61),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1232 57),(R u57 Z2080 57),(R (R Z3262 u119 119) u123 123)⟩,⟨⟨(R u76 Z451 76),Z4135,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u96 Z1419 96),(R u76 Z2269 76),Z3481⟩,⟨(R u7 Z695 7),(R u96 Z1620 96),Z2486,Z3763⟩,⟨Z978,Z1821,(R u120 Z2783 120),Z3934⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4061,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1291 u58 58),(R Z2141 u58 58),(R u120 (R u96 Z3308 96) 120)⟩,⟨⟨(R u76 Z503 76),Z4165,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1481,(R u46 Z2337 46),Z3572⟩,⟨(R (R Z760 u12 12) u32 32),(R u1 Z1647 1),(R u52 (R u50 Z2545 50) 52),Z3839⟩,⟨Z1039,Z1890,(R u120 (R (R Z2907 u116 116) u119 119) 120),Z3958⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4082,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1346 u59 59),(R Z2220 u123 123),Z3341⟩,⟨(R u76 Z576 76),(R u96 Z1520 96),Z2392,Z3632⟩,⟨(R u65 Z835 65),Z1715,(R u52 (R u50 Z2651 50) 52),Z3877⟩,⟨(R u70 Z1097 70),(R Z1952 u110 110),(R u121 Z2973 121),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3991,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1110,(R u7 Z1971 7),(R u121 Z2982 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4089,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1370 u123 123),Z2225,Z3375⟩,⟨Z583,Z1547,Z2409,Z3645⟩,⟨(R u50 Z860 50),(R Z1742 u114 114),(R u52 (R u50 Z2662 50) 52),Z3882⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4011,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u120 (R u96 Z1198 96) 120),(R u120 Z2049 120),(R (R Z3207 u110 110) u125 125)⟩,⟨⟨(R u65 Z402 65),Z4121,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 (R u76 Z1407 76) 96),Z2257,Z3425⟩,⟨(R u46 (R u6 Z651 6) 46),Z1572,Z2432,Z3718⟩,⟨Z931,Z1786,(R (R Z2752 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R u121 Z1255 121),(R u121 Z2096 121),(R u96 Z3297 96)⟩,⟨⟨(R u76 Z460 76),Z4142,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1442,(R Z2302 u61 61),Z3512⟩,⟨(R u7 Z704 7),(R u96 Z1626 96),(R u57 (R u50 Z2496 50) 57),Z3782⟩,⟨(R Z1002 u116 116),(R Z1848 u116 116),(R Z2804 u114 114),Z3942⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4068,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1316,(R Z2168 u110 110),Z3319⟩,⟨Z513,Z1499,(R u46 Z2343 46),Z3582⟩,⟨(R u96 Z781 96),(R u65 Z1673 65),Z2594,Z3859⟩,⟨(R Z1051 u69 69),Z1905,(R u57 Z2926 57),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1129 7),(R u71 Z1991 71),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4105,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1374 u123 123),Z2231,Z3382⟩,⟨Z609,Z1553,Z2415,Z3661⟩,⟨(R Z894 u114 114),Z1751,Z2704,Z3899⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4032,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u120 (R u96 Z1207 96) 120),Z2064,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z417,Z4126,Z417,Z417⟩,(R u76 Z1411 76),(R u76 Z2262 76),Z3445⟩,⟨(R u70 Z667 70),Z1578,(R Z2460 u64 64),Z3739⟩,⟨Z939,Z1798,(R u50 Z2760 50),Z3922⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4052,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1261 121),(R u121 Z2104 121),(R u120 Z3301 120)⟩,⟨⟨Z474,Z4153,Z474,Z474⟩,(R Z1454 u61 61),(R (R Z2327 u110 110) u125 125),Z3546⟩,⟨(R u71 Z726 71),(R u96 Z1634 96),(R u121 Z2525 121),Z3809⟩,⟨Z1017,Z1852,Z2823,Z3948⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4074,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1320,(R Z2193 u59 59),Z3327⟩,⟨(R u76 Z554 76),(R u96 Z1510 96),(R u46 Z2351 46),Z3593⟩,⟨(R u1 Z811 1),Z1687,(R (R (R Z2642 u116 116) u119 119) u123 123),Z3863⟩,⟨(R u6 Z1073 6),(R u46 (R u6 Z1925 6) 46),(R u121 Z2932 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u1 Z370 1),Z4111,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1384,Z2240,Z3388⟩,⟨Z619,(R u96 Z1563 96),Z2421,Z3701⟩,⟨Z909,Z1769,(R Z2721 u61 61),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1225 57),(R u57 Z2074 57),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨(R Z443 u12 12),Z4131,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u76 Z1415 76),Z2266,Z3471⟩,⟨Z686,(R u96 Z1616 96),(R Z2483 u110 110),Z3759⟩,⟨Z950,(R u52 Z1811 52),(R u50 Z2771 50),Z3928⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4057,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1277,Z2117,(R u120 (R u96 Z3305 96) 120)⟩,⟨⟨(R Z495 u12 12),Z4159,(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1478 u125 125),(R u46 Z2332 46),Z3568⟩,⟨(R u71 Z732 71),(R u96 Z1638 96),(R u121 Z2532 121),Z3833⟩,⟨Z1032,Z1884,(R u120 Z2900 120),Z3955⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4079,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1334,Z2214,Z3335⟩,⟨(R u76 Z571 76),Z1517,Z2387,Z3611⟩,⟨(R u65 Z828 65),(R u50 Z1705 50),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),(R u121 Z2943 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1158 u119 119),(R Z2034 u56 56),Z3197⟩,⟨⟨(R u1 Z383 1),Z4115,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1403,(R u76 Z2253 76),Z3415⟩,⟨Z633,(R u96 Z1567 96),Z2427,Z3710⟩,⟨Z925,Z1777,(R (R Z2747 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1246 121),(R u57 Z2081 57),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨Z453,Z4137,Z453,Z453⟩,(R u96 (R u76 Z1420 76) 96),Z2270,Z3483⟩,⟨(R u7 Z697 7),(R u96 Z1621 96),(R Z2487 u110 110),Z3775⟩,⟨Z979,Z1830,Z2787,Z3935⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4062,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1292 u58 58),(R Z2164 u110 110),(R u96 Z3309 96)⟩,⟨⟨(R u76 Z504 76),Z4166,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1486,(R u46 Z2339 46),Z3574⟩,⟨(R u96 (R u76 Z771 76) 96),(R u1 Z1649 1),(R u50 Z2548 50),Z3840⟩,⟨Z1041,Z1892,(R u120 (R (R Z2908 u116 116) u119 119) 120),Z3959⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4084,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1348 u59 59),(R Z2221 u123 123),Z3352⟩,⟨(R u76 Z577 76),(R u96 Z1522 96),Z2394,Z3635⟩,⟨Z845,Z1720,(R u52 Z2655 52),Z3878⟩,⟨(R u70 Z1100 70),Z1958,(R u121 Z2975 121),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),(R u7 Z1977 7),(R Z2998 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4102,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1371 u123 123),Z2226,Z3376⟩,⟨Z590,Z1549,Z2410,Z3651⟩,⟨(R u50 Z863 50),(R Z1744 u114 114),(R u52 (R u50 Z2663 50) 52),Z3883⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4012,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u96 Z1200 96),(R u120 Z2051 120),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u65 Z403 65),Z4122,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u96 Z1408 96),(R u76 Z2258 76),Z3427⟩,⟨(R u46 (R u6 Z653 6) 46),Z1573,Z2433,Z3719⟩,⟨Z933,Z1789,Z2753,Z3919⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4048,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u121 Z1257 121),(R u121 Z2098 121),(R u120 Z3298 120)⟩,⟨⟨(R u76 Z463 76),Z4144,(R u76 Z463 76),(R u76 Z463 76)⟩,(R Z1450 u61 61),(R (R Z2323 u110 110) u125 125),Z3517⟩,⟨(R u71 Z714 71),(R u96 Z1627 96),(R u57 (R u50 Z2497 50) 57),Z3803⟩,⟨(R Z1003 u116 116),(R Z1849 u116 116),Z2817,Z3945⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4069,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1317,(R Z2169 u110 110),Z3320⟩,⟨Z516,Z1500,(R u46 Z2345 46),Z3585⟩,⟨(R u96 (R u76 Z784 76) 96),(R u65 Z1676 65),(R u52 Z2600 52),Z3860⟩,⟨(R Z1053 u69 69),(R u6 Z1912 6),(R u57 Z2927 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1130 7),(R u71 Z1993 71),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4107,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1375,Z2234,Z3384⟩,⟨Z612,(R Z1555 u32 32),Z2416,Z3670⟩,⟨(R Z896 u114 114),Z1754,Z2707,Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4033,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1216,(R u57 Z2067 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z421,Z4127,Z421,Z421⟩,(R u96 Z1412 96),Z2263,Z3446⟩,⟨(R u70 Z673 70),Z1579,Z2466,Z3746⟩,⟨Z942,Z1799,Z2761,Z3923⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4053,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1263,(R u121 Z2106 121),Z3302⟩,⟨⟨Z487,Z4155,Z487,Z487⟩,Z1462,(R Z2328 u125 125),Z3563⟩,⟨(R u71 Z727 71),(R u96 Z1635 96),(R u121 Z2528 121),Z3823⟩,⟨Z1019,(R Z1874 u5 5),Z2824,Z3949⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4075,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1321,(R Z2194 u59 59),Z3328⟩,⟨(R u76 Z557 76),(R u96 Z1511 96),Z2382,Z3594⟩,⟨Z814,Z1693,(R (R Z2643 u116 116) u119 119),Z3866⟩,⟨(R u6 Z1076 6),(R u70 Z1935 70),(R u121 Z2933 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1148 71),(R Z2005 u119 119),Z3158⟩,⟨⟨(R u1 Z373 1),Z4112,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1390,Z2250,Z3390⟩,⟨Z622,(R u96 Z1564 96),Z2422,Z3703⟩,⟨Z913,Z1773,(R Z2722 u61 61),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1226 57),(R u57 Z2076 57),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨(R u76 Z448 76),Z4132,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u76 Z1417 76),(R u76 Z2267 76),Z3472⟩,⟨(R u7 Z691 7),(R u96 Z1617 96),(R Z2484 u110 110),Z3760⟩,⟨Z951,(R u52 Z1813 52),(R u120 Z2781 120),Z3929⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4058,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1280,(R u46 Z2124 46),(R u96 Z3306 96)⟩,⟨⟨(R Z496 u12 12),Z4160,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1479 u125 125),(R u46 Z2333 46),Z3569⟩,⟨Z735,(R u96 Z1639 96),(R u52 (R u50 Z2542 50) 52),Z3835⟩,⟨Z1035,Z1886,(R u120 Z2901 120),Z3956⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4080,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1344 u59 59),(R Z2217 u123 123),Z3337⟩,⟨(R u76 Z574 76),(R u96 Z1518 96),Z2388,Z3613⟩,⟨(R u65 Z830 65),(R u50 Z1707 50),(R u52 (R u50 Z2649 50) 52),Z3875⟩,⟨(R u70 Z1093 70),(R u70 Z1947 70),(R u121 Z2944 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4006,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1187 u32 32) u56 56),Z2038,Z3202⟩,⟨⟨(R u1 Z386 1),Z4117,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u76 Z1404 76),Z2254,Z3417⟩,⟨(R u6 Z638 6),(R u96 Z1569 96),Z2429,Z3712⟩,⟨Z926,Z1778,(R (R Z2748 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1249 121),(R u57 Z2083 57),(R u120 Z3292 120)⟩,⟨⟨Z454,Z4138,Z454,Z454⟩,(R u76 Z1421 76),Z2276,Z3486⟩,⟨(R u7 Z700 7),(R u96 Z1622 96),Z2488,Z3776⟩,⟨Z998,Z1832,Z2788,Z3936⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4063,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1293 u58 58),(R Z2165 u110 110),(R u120 (R u96 Z3310 96) 120)⟩,⟨⟨(R u76 Z506 76),Z4167,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1487,(R u46 Z2340 46),Z3575⟩,⟨(R u76 Z772 76),(R u1 Z1650 1),(R u52 (R u50 Z2554 50) 52),Z3841⟩,⟨Z1043,Z1895,(R u120 (R Z2909 u119 119) 120),Z3960⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4085,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1356,(R Z2222 u123 123),Z3353⟩,⟨(R u76 Z578 76),(R u96 Z1523 96),Z2396,Z3641⟩,⟨Z847,Z1721,(R u52 Z2656 52),Z3879⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),(R u121 Z2976 121),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
